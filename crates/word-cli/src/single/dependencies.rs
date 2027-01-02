use std::collections::{BTreeMap, BTreeSet};
use std::io;
use std::path::Path;

use word_hash::{cap_policy_hash, record, DomainHasher, DOMAIN_PROOF};
use word_pkg::resolve::ResolvedWorkspace;
use word_verify::{ProofOptions, Verifier};

use crate::pipeline::generic_templates;
use crate::scheduler::Scheduler;
use crate::ws::{verify_with_layers, CrateVerifyResult, ProofLayers};
use crate::{audit, pipeline, ws};

pub(super) fn hash_path(inputs: &mut DomainHasher, path: &Path) {
    inputs.write_str(&path.to_string_lossy().replace('\\', "/"));
}

pub(crate) fn hash_spec(inputs: &mut DomainHasher, graph: &word_pkg::WorkspaceGraph, name: &str) {
    let spec = &graph.crates[name];
    inputs.write_str(name);
    inputs.write_str(&cap_policy_hash(graph.model_sources.get(name)));
    inputs.write_bool(graph.is_kit(name));
    inputs.write_u64(spec.kind as u64);
    inputs.write_str(&cap_policy_hash(spec.allowed_effects.as_ref()));
    inputs.write_str(&cap_policy_hash(Some(&spec.sealed_effects)));
    inputs.write_u64(spec.deps.len() as u64);
    for dep in &spec.deps {
        inputs.write_str(dep);
    }
    let target_entry = spec.target_entries.get(&graph.target);
    inputs.write_bool(target_entry.is_some());
    if let Some(entry) = target_entry {
        hash_path(inputs, entry);
    }
}

pub(crate) fn hash_tokens(
    hash: &mut DomainHasher,
    text: &str,
    id: u32,
) -> Option<Vec<word_ast::Span>> {
    use std::hash::{DefaultHasher, Hash, Hasher};
    let (tokens, ranges) = word_parse::lexer::tokenize_with_ranges(text, id).ok()?;
    hash.write_u64(tokens.len() as u64);
    let mut previous = "";
    let mut end = 0;
    let mut kinds = DefaultHasher::new();
    let mut spans = Vec::with_capacity(tokens.len());
    for (token, range) in tokens.into_iter().zip(ranges) {
        let spelling = text.get(range.start..range.end)?;
        if matches!((previous, spelling), ("==", ">") | ("?", "?")) {
            hash.write_bool(end == range.start);
        }
        std::mem::discriminant(&token.kind).hash(&mut kinds);
        hash.write_str(spelling);
        previous = spelling;
        end = range.end;
        spans.push(token.span);
    }
    hash.write_u64(kinds.finish());
    Some(spans)
}

pub(crate) fn manifest_digest(bytes: &[u8]) -> Option<String> {
    let mut hash = DomainHasher::new("WORD_MANIFEST_TOKENS_1");
    let mut tokens: Vec<&[u8]> = Vec::new();
    let mut targets = None;
    let bare = |b: &u8| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-' | b'+');
    let mut i = 0;
    while i < bytes.len() {
        let start = i;
        let first = bytes[i];
        i += 1;
        match first {
            b' ' | b'\t' | b'\r' | b'\n' => continue,
            b'#' => {
                while i < bytes.len() && bytes[i] != b'\n' {
                    i += 1;
                }
                continue;
            }
            b'"' | b'\'' => loop {
                let b = *bytes.get(i)?;
                i += 1;
                if b == first {
                    break;
                }
                if first == b'"' && b == b'\\' {
                    i += 1;
                }
            },
            b if bare(&b) => {
                while bytes.get(i).is_some_and(bare) {
                    i += 1;
                }
            }
            _ => {}
        }
        let token = &bytes[start..i];
        if token == b"[" && tokens.ends_with(&[b"targets", b"="]) {
            targets = Some(tokens.len() + 1);
        } else if token == b"]" {
            if let Some(start) = targets.take() {
                let items = &mut tokens[start..];
                if items.iter().enumerate().all(|(i, t)| {
                    if i % 2 == 0 {
                        matches!(t[0], b'"' | b'\'')
                    } else {
                        *t == b","
                    }
                }) {
                    let mut values: Vec<_> = items.iter().step_by(2).copied().collect();
                    values.sort_unstable();
                    for (item, value) in items.iter_mut().step_by(2).zip(values) {
                        *item = value;
                    }
                }
            }
        }
        tokens.push(token);
    }
    for token in tokens {
        hash.write_bytes(token);
    }
    Some(hash.finish_hex())
}

pub(crate) fn source_digest(path: &Path, text: &str) -> Option<String> {
    if !path.extension().is_some_and(|ext| ext == "word") {
        return Some(word_hash::sha256_hex(text.as_bytes()));
    }
    let mut hash = DomainHasher::new("WORD_SOURCE_TOKENS_1");
    hash_tokens(&mut hash, text, 0)?;
    Some(hash.finish_hex())
}

struct Dependencies {
    inputs: String,
}

impl Dependencies {
    fn new(ws: &ResolvedWorkspace, names: &[String]) -> Option<Self> {
        if names.is_empty() {
            return None;
        }
        let mut inputs = DomainHasher::new("WORD_STD_INPUTS_5");
        for name in names {
            let spec = &ws.graph.crates[name];
            let unit = &ws.crates[name];
            hash_spec(&mut inputs, &ws.graph, name);
            if spec.manifest_path.ends_with("Word.toml") {
                inputs.write_str(&manifest_digest(&std::fs::read(&spec.manifest_path).ok()?)?);
            }
            inputs.write_str(&unit.crate_abi_hash);
            inputs.write_u64(unit.source_files.len() as u64);
            for (id, path) in &unit.source_files {
                let path = path.strip_prefix(&spec.root_dir).ok()?;
                hash_path(&mut inputs, path);
                inputs.write_str(&source_digest(path, ws.source_map.snapshot(*id)?.text())?);
            }
        }
        Some(Self {
            inputs: inputs.finish_hex(),
        })
    }

    fn library(ws: &ResolvedWorkspace, name: &str, target: &str) -> Option<(String, Self)> {
        let closure = ws.graph.transitive_closure(name).ok()?;
        let key = library_key(target, name);
        let root = ws.graph.crates[name].root_dir.parent()?.parent()?;
        let manifest = manifest_digest(&std::fs::read(root.join("Word.toml")).ok()?)?;
        let mut summary = Self::new(ws, &closure)?;
        summary.inputs = record::digest(
            "WORD_LIBRARY_INPUTS_2",
            &[manifest.as_bytes(), summary.inputs.as_bytes()],
        );
        Some((key, summary))
    }

    fn workspace(ws: &ResolvedWorkspace, name: &str, target: &str) -> Option<(String, Self)> {
        let closure = ws.graph.transitive_closure(name).ok()?;
        let mut scope = DomainHasher::new("WORD_WORKSPACE_CRATE_1");
        scope.write_str(target);
        scope.write_str(name);
        for dep in &closure {
            let spec = &ws.graph.crates[dep];
            if spec.pal.is_some() {
                return None;
            }
            scope.write_str(&spec.ident);
            scope.write_bool(spec.entry.is_some());
            if let Some(entry) = &spec.entry {
                hash_path(&mut scope, entry);
            }
        }
        for (owner, hash) in ws::proof_context(ws, name, target).ok()? {
            scope.write_str(&owner);
            scope.write_str(&hash);
        }
        Some((scope.finish_hex(), Self::new(ws, &closure)?))
    }

    fn for_crate(
        ws: &ResolvedWorkspace,
        name: &str,
        target: &str,
        cache: &ProofLayers,
    ) -> Option<(String, Self)> {
        if cache.excluded(name) {
            None
        } else if cache.is_library(name) {
            Self::library(ws, name, target)
        } else {
            Self::workspace(ws, name, target)
        }
    }

    fn key(&self, library: &str, options: &ProofOptions) -> Option<String> {
        Some(record::digest(
            "WORD_STD_SCOPE_3",
            &[
                library.as_bytes(),
                self.inputs.as_bytes(),
                options.solver_identity()?.as_bytes(),
                &[options.runtime_checks as u8],
            ],
        ))
    }

    fn load(
        &self,
        ws: &ResolvedWorkspace,
        name: &str,
        library: &str,
        cache: &ProofLayers,
        options: &ProofOptions,
    ) -> Option<CrateVerifyResult> {
        cache
            .dir
            .as_deref()
            .and_then(|dir| {
                record::read(
                    dir,
                    DOMAIN_PROOF,
                    &self.key(library, options)?,
                    self.inputs.as_bytes(),
                )
            })
            .and_then(|record| Self::decode(record, ws, name, options))
            .or_else(|| self.seeded(ws, name, library, cache.fallback(name)?))
    }

    fn seeded(
        &self,
        ws: &ResolvedWorkspace,
        name: &str,
        key: &str,
        source: &record::ProofSource,
    ) -> Option<CrateVerifyResult> {
        let record = source.read(key, self.inputs.as_bytes())?;
        Self::decode(record, ws, name, &ProofOptions::default())
    }

    fn decode(
        record: record::Record,
        ws: &ResolvedWorkspace,
        name: &str,
        proof: &ProofOptions,
    ) -> Option<CrateVerifyResult> {
        if record.counts != [0; 3] {
            return None;
        }
        let mut fields = std::str::from_utf8(&record.payload)
            .ok()?
            .split_terminator('\0');
        let used_z3 = match fields.next()? {
            "0" => false,
            "1" if proof.solver_stats().is_some() => true,
            _ => return None,
        };
        let unit = &ws.crates[name];
        let mut number = || fields.next()?.parse::<u32>().ok().map(|v| v as usize);
        let functions_verified = number()?;
        let runtime_checks = number()?;
        if runtime_checks != 0 && !proof.runtime_checks {
            return None;
        }
        let proven_obligations = number()?;
        let eliminated_bounds_checks = number()?;
        let eliminated_div_checks = number()?;
        let mut set = || {
            let mut entries = BTreeSet::new();
            loop {
                let item = fields.next()?;
                if item.is_empty() {
                    return Some(entries);
                }
                if !entries.insert(item.to_owned()) {
                    return None;
                }
            }
        };
        let instantiated = set()?;
        let checked = set()?;
        let instances = set()?;
        if fields.next().is_some() {
            return None;
        }
        let concrete_fns = unit
            .resolved_program
            .functions
            .iter()
            .filter(|f| f.type_params.is_empty())
            .count();
        if functions_verified < concrete_fns {
            return None;
        }
        let result = CrateVerifyResult {
            crate_name: name.to_owned(),
            abi_hash: unit.crate_abi_hash.clone(),
            functions_verified,
            cache_hits: functions_verified,
            fresh_queries: 0,
            verify_us: 0,
            runtime_checks,
            proven_obligations,
            eliminated_bounds_checks,
            eliminated_div_checks,
            diagnostics: Vec::new(),
            warnings: Vec::new(),
            templates: generic_templates(&unit.resolved_program),
            instantiated,
            checked,
            instances,
        };
        if used_z3 {
            proof.reuse_z3_proof();
        }
        Some(result)
    }

    fn encode(result: &CrateVerifyResult, used_z3: bool) -> Option<Vec<u8>> {
        let mut payload = vec![if used_z3 { b'1' } else { b'0' }, 0];
        if !result.diagnostics.is_empty() || !result.warnings.is_empty() {
            return None;
        }
        for n in [
            result.functions_verified,
            result.runtime_checks,
            result.proven_obligations,
            result.eliminated_bounds_checks,
            result.eliminated_div_checks,
        ] {
            payload.extend(n.to_string().bytes());
            payload.push(0);
        }
        for set in [&result.instantiated, &result.checked, &result.instances] {
            for item in set {
                if item.is_empty() || item.contains('\0') {
                    return None;
                }
                payload.extend(item.as_bytes());
                payload.push(0);
            }
            payload.push(0);
        }
        Some(payload)
    }
}

pub(crate) fn audited_templates(ws: &ResolvedWorkspace, cache: &ProofLayers) -> BTreeSet<String> {
    ws.graph
        .topo_order
        .iter()
        .filter(|name| cache.is_library(name))
        .filter_map(|name| {
            let (key, summary) = Dependencies::library(ws, name, &ws.graph.target)?;
            summary.load(ws, name, &key, cache, &ProofOptions::default())
        })
        .flat_map(|result| result.instantiated)
        .collect()
}

pub(crate) fn seeded(
    ws: &ResolvedWorkspace,
    name: &str,
    target: &str,
    source: &record::ProofSource,
) -> Option<CrateVerifyResult> {
    let (key, summary) = Dependencies::library(ws, name, target)?;
    summary.seeded(ws, name, &key, source)
}

fn target_key(target: &str) -> String {
    record::digest("WORD_SEEDED_TARGET_1", &[target.as_bytes()])
}

fn library_key(target: &str, name: &str) -> String {
    record::digest(
        "WORD_STRICT_LIBRARY_3",
        &[target.as_bytes(), name.as_bytes()],
    )
}

fn seed_file(root: &Path, key: &str) -> std::path::PathBuf {
    root.join(".wordcache")
        .join(DOMAIN_PROOF)
        .join(format!("{key}.v3"))
}

pub(crate) fn missing_target(root: &Path, target: &str) -> bool {
    let present = |name: &str| seed_file(root, &target_key(name)).is_file();
    !present(target)
        && word_manifest::manifest::TARGET_NAMES
            .iter()
            .any(|name| present(name))
}

pub(crate) fn hash_seed(
    hash: &mut DomainHasher,
    graph: &word_pkg::WorkspaceGraph,
    root: Option<&Path>,
) -> Option<()> {
    let Some(root) = root.filter(|root| record::ProofSource::open(root).is_some()) else {
        hash.write_bool(false);
        return Some(());
    };
    hash.write_bool(true);
    hash.write_bool(missing_target(root, &graph.target));
    let crates = root.join("crates");
    for name in &graph.topo_order {
        if graph.crates[name].root_dir.parent() != Some(&crates) {
            continue;
        }
        hash.write_str(name);
        let path = seed_file(root, &library_key(&graph.target, name));
        match std::fs::symlink_metadata(&path) {
            Ok(meta)
                if meta.is_file()
                    && meta.len() <= 32 * 1024 * 1024
                    && path.canonicalize().ok()? == path =>
            {
                hash.write_bool(true);
                hash.write_bytes(&std::fs::read(path).ok()?);
            }
            Err(e) if e.kind() == io::ErrorKind::NotFound => hash.write_bool(false),
            _ => return None,
        }
    }
    Some(())
}

fn bundle_deps(target: &str, name: &str) -> String {
    format!("{target}\0{name}")
}

fn bundle_key(target: &str, name: &str) -> String {
    record::digest(
        "WORD_LIBRARY_UNITS_3",
        &[target.as_bytes(), name.as_bytes()],
    )
}

pub(crate) fn limit_seeded_dependencies(
    ws: &mut ResolvedWorkspace,
    selected: &[String],
    layers: &mut ProofLayers,
) {
    let Some(root) = layers.seed_root() else {
        return;
    };
    let mut seeded = BTreeSet::new();
    let mut warned = false;
    for name in selected {
        let Some(source) = layers.fallback(name) else {
            continue;
        };
        if self::seeded(ws, name, &ws.graph.target, source).is_some() {
            seeded.insert(name);
        } else if !warned {
            let target = &ws.graph.target;
            crate::trust::warn_seed(target, (!missing_target(root, target)).then_some(name));
            warned = true;
        }
    }
    if seeded.is_empty() {
        return;
    }
    for name in selected {
        if layers.is_library(name) {
            continue;
        }
        let program = &mut ws.crates.get_mut(name).unwrap().verify_program;
        if !program
            .functions
            .iter()
            .any(|f| seeded.contains(&f.crate_name))
        {
            continue;
        }
        let mut roots = Vec::new();
        macro_rules! keep {
            ($($items:ident => $field:ident),*) => {
                $(roots.extend(program.$items.iter()
                    .filter(|item| !seeded.contains(&item.crate_name))
                    .map(|item| item.$field.clone()));)*
            };
        }
        keep!(
            functions => name,
            structs => name,
            enums => name,
            consts => name,
            type_aliases => name,
            resources => name,
            ifaces => name,
            extern_fns => name,
            iface_impls => iface_name,
            drops => type_name
        );
        let roots: Vec<_> = roots.iter().map(String::as_str).collect();
        word_pkg::eliminate_dead_code(program, &roots);
        layers.exclude(name);
    }
}

pub(crate) fn with_libraries(
    _ws: &ResolvedWorkspace,
    closure: &[String],
    target: &str,
    layers: &ProofLayers,
    proof: &ProofOptions,
) -> ProofOptions {
    let bundles = closure
        .iter()
        .filter_map(|name| {
            let source = layers.fallback(name)?;
            let bundle = record::ProofBundle::load(
                source,
                &bundle_key(target, name),
                bundle_deps(target, name).as_bytes(),
            )?;
            Some((name.clone(), bundle))
        })
        .collect();
    proof.clone().with_libraries(bundles)
}

fn checked_units(
    ws: &ResolvedWorkspace,
    target: &str,
    results: &[CrateVerifyResult],
    scheduler: &Scheduler,
) -> io::Result<BTreeMap<String, record::ProofBundle>> {
    let declarations = audit::declarations(ws, results.iter().map(|r| &r.crate_name));
    let mut policy = audit::workspace_policy(ws, ws::collect_all_budgets(ws));
    let program = pipeline::elaborate_checked(&declarations, &policy).map_err(io::Error::other)?;
    let mut bundles = BTreeMap::new();
    let capture = |bundles: &mut BTreeMap<String, record::ProofBundle>,
                   program: &word_ast::Program,
                   policy: word_cap::CrateCapPolicy,
                   context|
     -> io::Result<()> {
        let mut verifier = Verifier::new_for_target(program, target)
            .with_sourcemap(&ws.source_map)
            .with_cap_policy(policy)
            .with_dep_abi_hashes(context);
        let report = verifier.verify_library(bundles, scheduler);
        if let Some(d) = report.diagnostics.first() {
            return Err(io::Error::other(format!(
                "{} in {}: {}",
                d.code, d.function, d.message
            )));
        }
        pipeline::validate_hir(program, verifier.hir(), verifier.hir_fallbacks())
            .map_err(|error| io::Error::other(format!("{error:?}")))
    };
    capture(&mut bundles, &program, policy.clone(), BTreeMap::new())?;
    let mut context = BTreeMap::new();
    policy.crate_name = "root".to_string();
    context.extend(
        results
            .iter()
            .map(|r| (r.crate_name.clone(), r.abi_hash.clone())),
    );
    capture(&mut bundles, &program, policy.clone(), context)?;
    for result in results {
        let name = &result.crate_name;
        let closure = ws
            .graph
            .transitive_closure(name)
            .map_err(io::Error::other)?;
        let declarations = audit::declarations(ws, &closure);
        policy.crate_name.clone_from(name);
        policy
            .allowed_effects
            .clone_from(&ws.crates[name].allowed_effects);
        let program =
            pipeline::elaborate_checked(&declarations, &policy).map_err(io::Error::other)?;
        let context = ws::proof_context(ws, name, target).map_err(io::Error::other)?;
        if ws.crates[name]
            .resolved_program
            .functions
            .iter()
            .any(|f| !f.type_params.is_empty())
        {
            if let Ok(templates) = word_mono::elaborate_templates(&declarations) {
                let mut verifier = Verifier::new_for_target(&templates, target)
                    .with_sourcemap(&ws.source_map)
                    .with_cap_policy(policy.clone())
                    .with_dep_abi_hashes(context.clone());
                let (_, report) = bundles
                    .entry(name.clone())
                    .or_default()
                    .capture_crate(name, |cache| {
                        verifier.verify_modular_generics_with_crate_cache(cache, true)
                    });
                if let Some(d) = report.diagnostics.first() {
                    return Err(io::Error::other(format!(
                        "{} in {}: {}",
                        d.code, d.function, d.message
                    )));
                }
            }
        }
        capture(&mut bundles, &program, policy.clone(), context)?;
    }
    Ok(bundles)
}

pub(crate) fn seed(
    root: &Path,
    ws: &ResolvedWorkspace,
    target: &str,
    results: &[CrateVerifyResult],
    scheduler: &Scheduler,
) -> io::Result<()> {
    let mut bundles = checked_units(ws, target, results, scheduler)?;
    for result in results {
        let (key, summary) = Dependencies::library(ws, &result.crate_name, target)
            .ok_or(io::ErrorKind::InvalidData)?;
        let payload = Dependencies::encode(result, false)
            .filter(|_| result.runtime_checks == 0)
            .ok_or(io::ErrorKind::InvalidData)?;
        record::seed_proof(root, &key, summary.inputs.as_bytes(), &payload)?;
        if let Some(bundle) = bundles.get_mut(&result.crate_name) {
            bundle.seed(
                root,
                &bundle_key(target, &result.crate_name),
                bundle_deps(target, &result.crate_name).as_bytes(),
            )?;
        }
    }
    record::seed_proof(root, &target_key(target), target.as_bytes(), &[])?;
    record::clear_legacy_markers(root)
}

pub(super) fn verify(
    ws: &ResolvedWorkspace,
    closure: &[String],
    target: &str,
    scheduler: &Scheduler,
    cache: &ProofLayers,
) -> Result<Vec<CrateVerifyResult>, String> {
    let check =
        |selected| verify_with_layers(ws, selected, target, scheduler, cache).map(|s| s.results);
    let Some((root, deps)) = closure.split_last().filter(|(name, _)| *name == "root") else {
        return check(closure);
    };
    let root_results = check(std::slice::from_ref(root))?;
    if root_results.iter().any(|r| !r.diagnostics.is_empty()) || deps.is_empty() {
        return Ok(root_results);
    }
    let mut results = verify_selected(ws, deps, target, scheduler, cache)?;
    results.extend(root_results);
    Ok(results)
}

pub(crate) fn verify_selected(
    ws: &ResolvedWorkspace,
    selected: &[String],
    target: &str,
    scheduler: &Scheduler,
    cache: &ProofLayers,
) -> Result<Vec<CrateVerifyResult>, String> {
    let check = |names| verify_with_layers(ws, names, target, scheduler, cache).map(|s| s.results);
    let Some(dir) = cache.dir.as_deref() else {
        return check(selected);
    };
    let proof = &scheduler.proof;
    let mut cached = BTreeMap::new();
    let mut missing = Vec::new();
    let mut pending = BTreeMap::new();
    for name in selected {
        let entry = Dependencies::for_crate(ws, name, target, cache);
        let Some((library, summary)) = entry else {
            missing.push(name.clone());
            continue;
        };
        let hit = summary.load(ws, name, &library, cache, proof);
        if let Some(result) = hit {
            cached.insert(name.clone(), result);
        } else {
            if let Some(key) = summary.key(&library, proof) {
                pending.insert(name.clone(), (key, summary));
            }
            missing.push(name.clone());
        }
    }
    let verified = if missing.is_empty() {
        Vec::new()
    } else {
        check(&missing)?
    };
    for result in verified {
        if let Some((key, summary)) = pending.get(&result.crate_name) {
            if let Some(payload) = Dependencies::encode(&result, proof.used_z3()) {
                let _ = record::write(
                    dir,
                    DOMAIN_PROOF,
                    key,
                    summary.inputs.as_bytes(),
                    [0; 3],
                    &payload,
                );
            }
        }
        cached.insert(result.crate_name.clone(), result);
    }
    selected
        .iter()
        .map(|name| {
            cached
                .remove(name)
                .ok_or_else(|| format!("missing verification result for '{name}'"))
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_target_strings_are_order_independent() {
        let digest = |text: &str| manifest_digest(text.as_bytes()).unwrap();
        let a = digest("targets=['linux-x64', \"macos-arm64\"]");
        assert_eq!(
            a,
            digest("targets = [\"macos-arm64\", # note\n 'linux-x64']")
        );
        assert_ne!(a, digest("targets=['linux-x64']"));
        assert_ne!(
            a,
            digest("targets=['linux-x64', 'linux-x64', \"macos-arm64\"]")
        );
        for key in ["members", "deps", "other_targets"] {
            assert_ne!(
                digest(&format!("{key}=['a','b']")),
                digest(&format!("{key}=['b','a']"))
            );
        }
    }

    #[test]
    fn manifest_tokens_bind_policy_and_quoted_contents() {
        let digest = |src: &str| manifest_digest(src.as_bytes()).unwrap();
        let src = r##"[package]
name = "a\"# b"
entry = 'src/a # b.word'
allowed_effects = ["mem", "io"]
deps = ["std-core"]
"##;
        let key = digest(src);
        assert_eq!(
            key,
            digest(&format!(
                "# header\r\n{}\n# end",
                src.replace(" = ", "=")
                    .replace(", ", ", # comment\n\t")
                    .replace('\n', "  # tail\r\n")
            ))
        );
        for (from, to) in [
            ("# b", "# c"),
            ("a #", "a#"),
            ("mem", "io"),
            ("std-core", "std-alloc"),
            ("allowed_effects", "trusted_seals"),
            ("entry", "name"),
        ] {
            assert_ne!(key, digest(&src.replace(from, to)));
        }
        assert_ne!(digest("x=1\n2=3"), digest("x=12\n2=3"));
        assert_ne!(digest("x=1\n23=4"), digest("x=12\n3=4"));
        assert!(manifest_digest(b"name='unterminated").is_none());
    }

    #[test]
    fn tokens_bind_spelling_boundaries_and_literal_contents() {
        let digest = |text: &str| source_digest(Path::new("lib.word"), text).unwrap();
        let src = r#"fn f() { let s = "a // b"; ret 7 < 8; }"#;
        let key = digest(src);
        assert_eq!(key, digest(&format!("// first\n{src}\n// last\n")));
        for (before, after) in [
            ("a // b", "a // c"),
            ("7", "07"),
            ("<", ">"),
            ("ret 7", "ret7"),
            ("ret 7", "let n = 0; ret 7"),
        ] {
            assert_ne!(key, digest(&src.replace(before, after)));
        }
        assert_ne!(digest("x ==> y"), digest("x == > y"));
        assert_ne!(digest("x ?? y"), digest("x ? ? y"));
        assert!(source_digest(Path::new("lib.word"), "\"").is_none());
    }
}
