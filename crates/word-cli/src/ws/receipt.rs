use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};

use word_hash::{record, DomainHasher, DOMAIN_PROOF};
use word_pkg::{ResolvedWorkspace, WorkspaceGraph};
use word_verify::ProofOptions;

use super::{dependencies, CrateVerifyResult, WorkspaceVerifySummary};

pub(super) struct Receipt {
    dir: PathBuf,
    key: String,
    sources: Vec<(PathBuf, String)>,
}

pub(super) struct Conclusion {
    pub status: String,
    pub verdict: String,
    pub fields: String,
    pub unverified: Vec<String>,
}

fn inventory(dir: &Path, files: &mut BTreeSet<PathBuf>, all: bool) -> Option<()> {
    for entry in fs::read_dir(dir).ok()? {
        let entry = entry.ok()?;
        if matches!(
            entry.file_name().to_str(),
            Some(".git" | ".wordcache" | "target")
        ) {
            continue;
        }
        let kind = entry.file_type().ok()?;
        let path = entry.path();
        if kind.is_dir() {
            inventory(&path, files, all)?;
        } else if kind.is_file()
            && (all || path.ends_with("Word.toml") || path.extension().is_some_and(|e| e == "word"))
        {
            files.insert(path);
        } else if kind.is_symlink() {
            return None;
        }
    }
    Some(())
}

impl Receipt {
    pub fn new(
        graph: &WorkspaceGraph,
        std_root: Option<&Path>,
        proof: &ProofOptions,
        args: &[String],
    ) -> Option<Self> {
        let dir = crate::single::cache_root(true)?;
        let mut hash = DomainHasher::new("WORD_WS_VERIFY_1");
        hash.write_str(record::build_id());
        hash.write_str(&graph.target);
        hash.write_str(proof.solver_identity()?);
        hash.write_bool(proof.runtime_checks);
        hash.write_str(graph.root_dir.to_str()?);
        hash.write_str(std::env::current_dir().ok()?.to_str()?);
        hash.write_u64(args.len() as u64);
        for arg in args {
            hash.write_str(arg);
        }
        let mut files = BTreeSet::from([graph.root_dir.join("Word.toml")]);
        inventory(&graph.root_dir, &mut files, false)?;
        hash.write_bool(std_root.is_some());
        if let Some(root) = std_root {
            hash.write_str(root.to_str()?);
            inventory(root, &mut files, true)?;
        }
        hash.write_u64(graph.topo_order.len() as u64);
        for name in &graph.topo_order {
            let spec = &graph.crates[name];
            dependencies::hash_spec(&mut hash, graph, name);
            hash.write_str(&spec.ident);
            hash.write_str(spec.root_dir.to_str()?);
            hash.write_bool(spec.supports_target(&graph.target));
            files.insert(spec.manifest_path.clone());
        }
        let selected = word_pkg::resolve::selected_sources(graph).ok()?;
        hash.write_u64(selected.len() as u64);
        let mut sources = Vec::new();
        for path in selected {
            hash.write_str(path.to_str()?);
            let digest = word_hash::sha256_hex(&fs::read(&path).ok()?);
            hash.write_str(&digest);
            files.remove(&path);
            sources.push((path, digest));
        }
        for path in files {
            hash.write_str(path.to_str()?);
            hash.write_bytes(&fs::read(path).ok()?);
        }
        Some(Self {
            dir,
            key: hash.finish_hex(),
            sources,
        })
    }

    pub fn save(
        &self,
        ws: &ResolvedWorkspace,
        summary: &WorkspaceVerifySummary,
        result: &Conclusion,
    ) -> Option<()> {
        let mut sources = self.sources.iter();
        for name in &ws.graph.topo_order {
            for (id, path) in &ws.crates.get(name)?.source_files {
                let (expected, digest) = sources.next()?;
                if expected != path
                    || *digest
                        != word_hash::sha256_hex(ws.source_map.snapshot(*id)?.text().as_bytes())
                {
                    return None;
                }
            }
        }
        if sources.next().is_some() {
            return None;
        }
        let mut values = vec![
            result.status.clone(),
            result.verdict.clone(),
            result.fields.clone(),
        ];
        values.extend_from_slice(&result.unverified);
        for r in &summary.results {
            values.extend([
                r.crate_name.clone(),
                r.abi_hash.clone(),
                r.functions_verified.to_string(),
                r.proven_obligations.to_string(),
                r.eliminated_bounds_checks.to_string(),
                r.eliminated_div_checks.to_string(),
            ]);
        }
        if values.iter().any(|value| value.contains('\0')) {
            return None;
        }
        record::write(
            &self.dir,
            DOMAIN_PROOF,
            &self.key,
            b"workspace",
            [
                summary.results.len(),
                summary.total_functions(),
                result.unverified.len(),
            ],
            values.join("\0").as_bytes(),
        )
        .ok()
    }

    pub fn read(&self) -> Option<(WorkspaceVerifySummary, Conclusion)> {
        let record = record::read(&self.dir, DOMAIN_PROOF, &self.key, b"workspace")?;
        let [crates, functions, warnings] = record.counts;
        let mut fields = std::str::from_utf8(&record.payload).ok()?.split('\0');
        let result = Conclusion {
            status: fields.next()?.into(),
            verdict: fields.next()?.into(),
            fields: fields.next()?.into(),
            unverified: fields.by_ref().take(warnings).map(String::from).collect(),
        };
        let mut results = Vec::new();
        for _ in 0..crates {
            let crate_name = fields.next()?.to_owned();
            let abi_hash = fields.next()?.to_owned();
            let mut number = || fields.next()?.parse::<usize>().ok();
            let functions_verified = number()?;
            results.push(CrateVerifyResult {
                crate_name,
                abi_hash,
                functions_verified,
                cache_hits: functions_verified,
                proven_obligations: number()?,
                eliminated_bounds_checks: number()?,
                eliminated_div_checks: number()?,
                ..Default::default()
            });
        }
        let summary = WorkspaceVerifySummary {
            results,
            total_verify_us: 0,
        };
        (crates != 0 && fields.next().is_none() && functions == summary.total_functions())
            .then_some((summary, result))
    }
}
