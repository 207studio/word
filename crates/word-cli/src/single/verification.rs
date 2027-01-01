use std::path::Path;
use std::time::Instant;

use crate::trust::RootLocations;
use word_hash::{record, DomainHasher, DOMAIN_PROOF};
use word_pkg::resolve::{selected_sources, single_file_graph};
use word_pkg::WorkspaceGraph;

use super::{
    cache_root, check_file, check_std, dependencies, load, Failure, Request, Stats, Trust,
};

pub struct Verification {
    pub report: Stats,
    pub unverified: Vec<String>,
    pub std_used: Option<String>,
    pub parse_us: u128,
    pub verify_us: u128,
    pub trust: Trust,
}

fn graph_inputs(graph: &WorkspaceGraph, root: &Path) -> Option<DomainHasher> {
    let mut hash = DomainHasher::new("WORD_SINGLE_VERIFY_10");
    hash.write_str(&graph.target);
    hash.write_bytes(&std::fs::read(root.join("Word.toml")).ok()?);
    dependencies::hash_seed(&mut hash, graph, Some(root))?;
    hash.write_u64(graph.topo_order.len() as u64);
    for name in &graph.topo_order {
        let spec = &graph.crates[name];
        if !spec.supports_target(&graph.target) || spec.pal.is_some() {
            return None;
        }
        dependencies::hash_spec(&mut hash, graph, name);
        hash.write_str(&spec.ident);
        hash.write_bool(spec.entry.is_some());
        if name != "root" {
            hash.write_bytes(&std::fs::read(&spec.manifest_path).ok()?);
            if let Some(entry) = &spec.entry {
                dependencies::hash_path(&mut hash, entry);
            }
        }
    }
    Some(hash)
}

fn add_dependency(
    hash: &mut DomainHasher,
    locations: &mut Vec<Vec<word_ast::Span>>,
    spec: &word_pkg::CrateSpec,
    path: &Path,
    text: &str,
) -> Option<()> {
    hash.write_str(&spec.name);
    dependencies::hash_path(hash, path.strip_prefix(&spec.root_dir).ok()?);
    let id = u32::try_from(locations.len()).ok()?;
    locations.push(dependencies::hash_tokens(hash, text, id)?);
    Some(())
}

fn add_root(
    mut hash: DomainHasher,
    mut locations: Vec<Vec<word_ast::Span>>,
    id: u32,
    path: &Path,
    text: &str,
) -> Option<(String, RootLocations)> {
    hash.write_str("root");
    hash.write_u64(id.into());
    if locations.len() != id as usize {
        return None;
    }
    locations.push(dependencies::hash_tokens(&mut hash, text, id)?);
    let locations = RootLocations {
        id,
        file: crate::json::relative_file(&path.to_string_lossy()).to_owned(),
        tokens: locations,
    };
    Some((hash.finish_hex(), locations))
}

fn lookup(req: &Request, start: Instant) -> Option<Verification> {
    let entry = Path::new(req.file);
    if !entry.is_file() {
        return None;
    }
    let text = crate::source::read(entry).ok()?;
    let root = load::std_root(entry.parent()?, req.std_dir).ok()??;
    if !load::uses_std(&text, &root) {
        return None;
    }
    if record::ProofSource::open(&root).is_some() && dependencies::missing_target(&root, req.target)
    {
        crate::trust::warn_seed(req.target, None);
    }
    let graph = single_file_graph(entry, req.target, &root, &text).ok()?;
    let mut hash = graph_inputs(&graph, &root)?;
    let mut paths = selected_sources(&graph).ok()?;
    let main = paths.pop()?;
    let canonical = entry.canonicalize().ok()?;
    if main.canonicalize().ok()? != canonical {
        return None;
    }
    let (app, deps) = graph.topo_order.split_last()?;
    if app != "root" {
        return None;
    }
    let id = u32::try_from(paths.len()).ok()?;
    let mut paths = paths.into_iter().peekable();
    let mut locations = Vec::new();
    for name in deps {
        let spec = &graph.crates[name];
        while let Some(path) = paths.next_if(|p| p.starts_with(&spec.root_dir)) {
            if path.canonicalize().ok()? == canonical {
                return None;
            }
            add_dependency(
                &mut hash,
                &mut locations,
                spec,
                &path,
                &std::fs::read_to_string(&path).ok()?,
            )?;
        }
    }
    if paths.next().is_some() {
        return None;
    }
    let (key, locations) = add_root(hash, locations, id, &main, &text)?;
    let parse_us = start.elapsed().as_micros();
    let (report, trust) = read_summary(&cache_root(true)?, &key, &locations)?;
    Some(Verification {
        report,
        unverified: Vec::new(),
        std_used: Some(root.to_str()?.to_owned()),
        parse_us,
        verify_us: start.elapsed().as_micros() - parse_us,
        trust,
    })
}

pub(super) fn resolved_summary(
    ws: &word_pkg::ResolvedWorkspace,
    dir: &Path,
) -> Option<(Stats, Trust)> {
    let (key, source) = resolved_key(ws)?;
    read_summary(dir, &key, &source)
}

fn read_summary(dir: &Path, key: &str, locations: &RootLocations) -> Option<(Stats, Trust)> {
    let record = record::read(dir, DOMAIN_PROOF, key, b"verify")?;
    let [proven_obligations, eliminated_bounds_checks, eliminated_div_checks] = record.counts;
    let (count, payload) = record.payload.split_first_chunk::<4>()?;
    let (notice, payload) = payload.split_at_checked(payload.iter().position(|b| *b == 0)?)?;
    let trust = Trust::decode_strict(&payload[1..], locations)?;
    crate::trust::replay_seed(std::str::from_utf8(notice).ok()?);
    let total_functions = u32::from_le_bytes(*count) as usize;
    Some((
        Stats {
            total_functions,
            cached_hits: total_functions,
            proven_obligations,
            eliminated_bounds_checks,
            eliminated_div_checks,
            ..Stats::default()
        },
        trust,
    ))
}

fn resolved_key(ws: &word_pkg::ResolvedWorkspace) -> Option<(String, RootLocations)> {
    let first = ws.graph.topo_order.first()?;
    let std_root = ws.graph.crates[first].root_dir.parent()?.parent()?;
    let mut hash = graph_inputs(&ws.graph, std_root)?;
    let (root, deps) = ws.graph.topo_order.split_last()?;
    if root != "root" {
        return None;
    }
    let mut locations = Vec::new();
    for name in deps {
        for (id, path) in &ws.crates[name].source_files {
            add_dependency(
                &mut hash,
                &mut locations,
                &ws.graph.crates[name],
                path,
                ws.source_map.snapshot(*id)?.text(),
            )?;
        }
    }
    let [(id, path)] = ws.crates.get("root")?.source_files.as_slice() else {
        return None;
    };
    let text = ws.source_map.snapshot(*id)?.text();
    add_root(hash, locations, *id, path, text)
}

impl Verification {
    fn save(&self, key: &str, locations: RootLocations) -> Option<()> {
        let report = &self.report;
        if !self.unverified.is_empty() || report.hir_fallbacks != 0 {
            return None;
        }
        let mut payload = u32::try_from(report.total_functions)
            .ok()?
            .to_le_bytes()
            .to_vec();
        payload.extend_from_slice(crate::trust::seed_notice().as_bytes());
        payload.push(0);
        payload.extend(self.trust.encode_strict(&locations)?);
        let counts = [
            report.proven_obligations,
            report.eliminated_bounds_checks,
            report.eliminated_div_checks,
        ];
        record::write(
            &cache_root(true)?,
            DOMAIN_PROOF,
            key,
            b"verify",
            counts,
            &payload,
        )
        .ok()
    }
}

pub fn verify(req: &Request) -> Result<Verification, Failure> {
    let start = Instant::now();
    let reusable = req.cache_mode == super::CacheMode::All && req.proof.is_default();
    if reusable {
        if let Some(hit) = lookup(req, start) {
            return Ok(hit);
        }
    }
    let mut key = None;
    let checked = match super::imports::load_input(req, None)? {
        Some(loaded) => {
            if reusable {
                key = resolved_key(&loaded.ws);
            }
            check_std(req, loaded, start.elapsed().as_micros())?
        }
        None => check_file(req, None, start)?,
    };
    let result = Verification {
        report: checked.report,
        unverified: checked.unverified,
        std_used: checked.std_used,
        parse_us: checked.parse_us,
        verify_us: checked.verify_us,
        trust: checked
            .trust
            .with_proof(&req.proof, checked.unit.runtime_checks.len()),
    };
    if let Some((key, source)) = key {
        result.save(&key, source);
    }
    Ok(result)
}
