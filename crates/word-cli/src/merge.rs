use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process;
use std::time::Instant;

use word_ast::ast;
use word_hash::{contract_hash, proof_unit_hash};
use word_manifest::manifest::TARGET_NAMES;
use word_pkg::resolve::ResolvedWorkspace;
use word_pkg::{PkgError, PkgErrorCode};

use crate::fix::spec_lock;
use crate::json::{
    diagnostics_json, emit_error, emit_human_diag, emit_pkg_error, json_str, json_str_array,
};
use crate::link;
use crate::load;
use crate::single;
use crate::source;
use crate::trust::Trust;
use crate::units::{declarations, three_way_merge_word_source};
use crate::ws::{default_jobs, target_list, try_verify_workspace_crates, ProofLayers};
use crate::LoadError;

mod publication;
use publication::StagedMerge;

fn declaration_hashes(p: &ast::Program) -> (BTreeMap<String, String>, BTreeMap<String, String>) {
    let mut contracts = BTreeMap::new();
    let mut declarations = BTreeMap::new();
    let no_callee_contracts = BTreeMap::new();
    for f in &p.functions {
        contracts.insert(f.name.clone(), contract_hash(f));
        declarations.insert(f.name.clone(), proof_unit_hash(f, &no_callee_contracts));
    }
    (contracts, declarations)
}

pub fn handle_load_error(err: LoadError, agent_fmt: bool) -> ! {
    crate::json::Issue::load(&err).emit(agent_fmt);
    process::exit(if matches!(err, LoadError::Io { .. }) {
        4
    } else {
        2
    });
}

fn request<'a>(file: &'a str, target: &'a str, std_dir: Option<&'a Path>) -> single::Request<'a> {
    single::Request {
        proof: Default::default(),
        file,
        target,
        std_dir,
        use_cache: true,
        jobs: default_jobs(),
        artifact: crate::pipeline::ArtifactKind::CheckOnly,
    }
}

fn publish_verified(
    out: &str,
    content: &str,
    target: &str,
    std_dir: Option<&Path>,
) -> Result<(Trust, Vec<String>, single::Stats), single::Failure> {
    let dest = Path::new(out);
    let io = |error: std::io::Error| {
        single::Failure::Load(LoadError::Io {
            file: out.into(),
            message: format!("cannot publish '{out}': {error}"),
        })
    };
    if let Some(parent) = dest.parent().filter(|p| !p.as_os_str().is_empty()) {
        fs::create_dir_all(parent).map_err(io)?;
    }
    let (trust, unverified, report) =
        if let Some(root) = std_dir.filter(|root| load::uses_std(content, root)) {
            let scratch = link::TempDir::create().map_err(|e| io(std::io::Error::other(e)))?;
            let path = scratch.path.join(dest.file_name().unwrap_or_default());
            fs::write(&path, content).map_err(io)?;
            let file = path.to_string_lossy();
            let checked =
                single::verify(&request(&file, target, Some(root))).map_err(|mut failure| {
                    match &mut failure {
                        single::Failure::Rejected { diagnostics, .. } => {
                            for d in diagnostics.iter_mut().filter(|d| d.owner_crate == "root") {
                                d.file = out.to_owned();
                                d.edits.clear();
                            }
                        }
                        single::Failure::Load(LoadError::Pkg(error))
                            if error.crate_name.as_deref() == Some("root") =>
                        {
                            error.file = Some(out.to_owned());
                            error.edits.clear();
                        }
                        _ => {}
                    }
                    failure
                })?;
            (checked.trust, checked.unverified, checked.report)
        } else {
            let checked = single::check_input(&request(out, target, std_dir), Some(content), true)?;
            (checked.trust, checked.unverified, checked.report)
        };
    let tmp = dest.with_extension(format!("merge-{}.tmp", process::id()));
    let mut file = fs::File::create_new(&tmp).map_err(io)?;
    let publish = || {
        file.write_all(content.as_bytes())?;
        if let Ok(meta) = fs::symlink_metadata(dest) {
            if meta.is_file() {
                file.set_permissions(meta.permissions())?;
            }
        }
        drop(file);
        fs::rename(&tmp, dest)
    };
    if let Err(error) = publish() {
        let _ = fs::remove_file(&tmp);
        return Err(io(error));
    }
    source::written(dest, content);
    Ok((trust, unverified, report))
}

#[derive(Default)]
struct ContractChanges {
    all: Vec<String>,
    strengthened: Vec<String>,
    weakened: Vec<String>,
}

impl ContractChanges {
    fn record(&mut self, agent: &str, key: &str, weakened: bool) {
        let label = format!("{agent}:{key}");
        self.all.push(label.clone());
        if weakened {
            self.weakened.push(label);
        } else {
            self.strengthened.push(label);
        }
    }

    fn fields(&self, agent_fmt: bool) -> String {
        if agent_fmt {
            let all = json_str_array(self.all.iter().map(String::as_str));
            let weakened = json_str_array(self.weakened.iter().map(String::as_str));
            format!(
                r#""contract_breaks": {weakened}, "contract_changes": {all}, "contract_strengthenings": {}, "contract_weakenings": {weakened}"#,
                json_str_array(self.strengthened.iter().map(String::as_str)),
            )
        } else {
            format!(
                "contract_changes={:?} | contract_strengthened={:?} | contract_weakened={:?}",
                self.all, self.strengthened, self.weakened
            )
        }
    }
}

pub fn run_parallel_op(
    base_p: &str,
    a_p: &str,
    b_p: &str,
    merge_out: Option<&str>,
    std_dir: Option<&Path>,
    allow_contract_weakening: bool,
    agent_fmt: bool,
) {
    let t0 = Instant::now();
    let target = link::default_target();
    let read = |path: &str| {
        source::read(Path::new(path)).unwrap_or_else(|e| {
            handle_load_error(
                LoadError::Io {
                    file: path.into(),
                    message: format!("cannot read '{}': {}", path, e),
                },
                agent_fmt,
            )
        })
    };
    let (src_base, src_a, src_b) = (read(base_p), read(a_p), read(b_p));
    let parse = |path: &str, src: &str| {
        spec_lock::parse(src).unwrap_or_else(|message| {
            emit_error(
                agent_fmt,
                "E_PARSE",
                None,
                Some(path),
                None,
                None,
                None,
                &message,
                None,
            );
            process::exit(2);
        })
    };
    let base = parse(base_p, &src_base);
    let prog_a = parse(a_p, &src_a);
    let prog_b = parse(b_p, &src_b);
    let (base_c, base_decls) = declaration_hashes(&base);
    let (a_c, a_decls) = declaration_hashes(&prog_a);
    let (b_c, b_decls) = declaration_hashes(&prog_b);

    let mut all_fns = BTreeSet::new();
    for k in base_decls
        .keys()
        .chain(a_decls.keys())
        .chain(b_decls.keys())
    {
        all_fns.insert(k.clone());
    }

    let mut a_changed = Vec::new();
    let mut b_changed = Vec::new();
    let mut conflicts = Vec::new();
    let mut contracts = ContractChanges::default();

    for name in &all_fns {
        let original = base_decls.get(name);
        let a = a_decls.get(name);
        let b = b_decls.get(name);
        let a_mod = a != original;
        let b_mod = b != original;
        if a_mod && b_mod && a != b {
            conflicts.push(name.clone());
        } else if a_mod {
            a_changed.push(name.clone());
        } else if b_mod {
            b_changed.push(name.clone());
        }
    }

    let src_merge = three_way_merge_word_source(&src_base, &src_a, &src_b);
    let decls_base = declarations(&src_base);
    let weakenings = |program: &ast::Program, path: &str, input: &str| {
        spec_lock::compare(
            &base,
            program,
            path,
            Default::default(),
            Some(&request(input, target, std_dir)),
        )
        .into_iter()
        .filter(|d| d.code == "E_SPEC_WEAKENED")
        .map(|d| d.function.replace(' ', ":"))
        .collect::<BTreeSet<_>>()
    };
    for (agent, path, src, program, hashes, changed) in [
        ("agent_a", a_p, &src_a, &prog_a, &a_c, &mut a_changed),
        ("agent_b", b_p, &src_b, &prog_b, &b_c, &mut b_changed),
    ] {
        let mut weakened = weakenings(program, path, path);
        for name in &all_fns {
            let rejected = weakened.remove(name);
            if rejected || base_c.contains_key(name) && hashes.get(name) != base_c.get(name) {
                contracts.record(agent, name, rejected);
            }
        }
        let decls = declarations(src);
        let keys: BTreeSet<&String> = decls_base.keys().chain(decls.keys()).collect();
        for key in keys {
            let Some((kind, name)) = key.split_once(':') else {
                continue;
            };
            let modified = decls_base.get(key) != decls.get(key);
            if kind == "drop" {
                if weakened.remove(key) {
                    contracts.record(agent, key, true);
                }
                if modified && !changed.contains(key) {
                    changed.push(key.clone());
                }
                continue;
            }
            if !modified
                || !matches!(
                    kind,
                    "extern" | "const" | "type" | "struct" | "enum" | "resource" | "iface"
                )
            {
                continue;
            }
            let by_name = weakened.remove(name);
            let rejected = weakened.remove(key) || by_name;
            if !rejected && kind != "extern" {
                continue;
            }
            contracts.record(agent, key, rejected);
            if !changed.contains(key) {
                changed.push(key.clone());
            }
        }
        for key in weakened {
            contracts.record(agent, &key, true);
        }
    }
    if contracts.weakened.is_empty()
        && src_merge.conflicts.is_empty()
        && src_merge.merged != *src_a
        && src_merge.merged != *src_b
    {
        let path = merge_out.unwrap_or(base_p);
        let merged = parse(path, &src_merge.merged);
        for key in weakenings(&merged, path, base_p) {
            contracts.record("merged", &key, true);
        }
    }
    let contract_fields = contracts.fields(agent_fmt);

    for c in &src_merge.conflicts {
        if !conflicts.contains(c) {
            conflicts.push(c.clone());
        }
    }

    let mut hits = 0;
    let mut fresh = 0;
    let mut merged_trust = None;
    let mut input_trust = Trust::default();
    let mut input_unverified = BTreeSet::new();
    if let Some(out_file) = merge_out {
        if !allow_contract_weakening && !contracts.weakened.is_empty() {
            if agent_fmt {
                println!(
                    r#"{{"ok": false, "status": "contract_weakened", "parallel_safe": false, "merged_verified": false, "code": "E_SPEC_WEAKENED", {}, {contract_fields}}}"#,
                    Trust::default().report_fields(&[])
                );
            } else {
                eprintln!("[E_SPEC_WEAKENED] merge would weaken contracts. Use --allow-contract-weakening to permit this change | {contract_fields}");
            }
            process::exit(1);
        }
        if !conflicts.is_empty() {
            let msg = format!(
                "concurrent edits conflict on declarations: {}",
                conflicts.join(", ")
            );
            if agent_fmt {
                println!(
                    "{{\"ok\": false, \"status\": \"conflict\", {}, \"parallel_safe\": false, \"code\": \"E_MERGE_CONFLICT\", \"crate\": null, \"file\": {}, \"line\": null, \"col\": null, \"fn\": null, \"message\": {}, \"conflicts\": {}, {contract_fields}, \"counterexample\": null, \"fix_hint\": \"resolve conflicting edits on the same symbol before merging\"}}",
                    Trust::default().report_fields(&[]),
                    json_str(out_file),
                    json_str(&msg),
                    json_str_array(conflicts.iter().map(String::as_str)),
                );
            } else {
                eprintln!("[E_MERGE_CONFLICT] {msg} | {contract_fields}");
            }
            process::exit(1);
        }
    }
    if conflicts.is_empty() && (contracts.weakened.is_empty() || allow_contract_weakening) {
        let std_root = load::std_root(
            Path::new(base_p).parent().unwrap_or(Path::new(".")),
            std_dir,
        )
        .unwrap_or_else(|e| handle_load_error(LoadError::pkg(e), agent_fmt));
        let std_dir = std_root.as_deref();
        let mut seen = BTreeSet::new();
        for (path, src) in [(base_p, &src_base), (a_p, &src_a), (b_p, &src_b)] {
            if std_dir.is_some_and(|root| load::uses_std(src, root)) {
                if seen.insert(src.as_ref()) {
                    let req = request(path, target, std_dir);
                    let result =
                        crate::check_single(single::verify(&req), agent_fmt, &req.proof, path);
                    if merge_out.is_none() {
                        input_trust = input_trust.union(result.trust);
                        input_unverified.extend(result.unverified);
                    }
                    hits += result.report.cached_hits;
                    fresh += result.report.fresh_queries;
                }
            } else if merge_out.is_none() && agent_fmt {
                let (program, sources) = crate::load_program_with_imports(path)
                    .unwrap_or_else(|e| handle_load_error(e, agent_fmt));
                input_trust =
                    input_trust.union(Trust::of_program(&program).with_calls(&program, &sources));
            } else {
                load::declarations(path, target, std_dir)
                    .unwrap_or_else(|e| handle_load_error(e, agent_fmt));
            }
        }
        if let Some(out_file) = merge_out {
            match publish_verified(out_file, &src_merge.merged, target, std_dir) {
                Ok((trust, unverified, report)) => {
                    hits += report.cached_hits;
                    fresh += report.fresh_queries;
                    merged_trust = Some((trust, unverified));
                }
                Err(single::Failure::Load(e)) => handle_load_error(e, agent_fmt),
                Err(single::Failure::Rejected {
                    diagnostics,
                    trust,
                    unverified,
                    ..
                }) => {
                    let has_cap = diagnostics
                        .iter()
                        .any(|d| d.code == "E_CAP_BUDGET_EXCEEDED");
                    if agent_fmt {
                        let diags: Vec<String> = diagnostics_json(diagnostics.iter());
                        println!(
                            r#"{{"ok": false, "status": "merge_verify_failed", "parallel_safe": false, "merged_verified": false, {contract_fields}, "diagnostics": [{}], {}}}"#,
                            diags.join(", "),
                            trust.report_fields(&unverified)
                        );
                    } else {
                        eprintln!(
                            "MERGE VERIFICATION FAILED ({} error(s)) | {contract_fields}:",
                            diagnostics.len()
                        );
                        for d in &diagnostics {
                            emit_human_diag(d);
                        }
                    }
                    process::exit(if has_cap { 3 } else { 1 });
                }
            }
        }
    }
    let elapsed_us = t0.elapsed().as_micros();
    let mergeable = conflicts.is_empty() && contracts.weakened.is_empty();
    let merged_written = merged_trust.is_some();
    let ok = mergeable || merged_written;
    let status = if merged_written {
        "merged_and_proven"
    } else if !conflicts.is_empty() {
        "conflict"
    } else if mergeable {
        "auto_mergeable"
    } else {
        "contract_weakened"
    };

    if agent_fmt {
        let code = if status == "contract_weakened" {
            r#""code": "E_SPEC_WEAKENED", "#
        } else {
            ""
        };
        println!(
            "{{\"ok\": {}, \"status\": {}, \"parallel_safe\": {}, \"merged_verified\": {}, {code}\"agent_a_units\": {}, \"agent_b_units\": {}, \"conflicts\": {}, {contract_fields}, \"cache_hits\": {hits}, \"fresh_queries\": {fresh}, \"elapsed_us\": {}, {}}}",
            ok,
            json_str(status),
            mergeable,
            merged_written,
            json_str_array(a_changed.iter().map(String::as_str)),
            json_str_array(b_changed.iter().map(String::as_str)),
            json_str_array(conflicts.iter().map(String::as_str)),
            elapsed_us,
            merged_trust.map(|(t, unverified)| t.report_fields(&unverified)).unwrap_or_else(|| input_trust.report_fields(&input_unverified.into_iter().collect::<Vec<_>>()))
        );
    } else {
        if status == "contract_weakened" {
            eprintln!("[E_SPEC_WEAKENED] merge would weaken contracts");
        }
        let assumed = merged_trust
            .and_then(|(t, _)| t.qualifier().map(|_| format!(" | {}", t.proven())))
            .unwrap_or_default();
        println!(
            "PARALLEL {} ({}µs) | safe={} | merged_proven={} | agent_a={:?} | agent_b={:?} | conflicts={:?} | {contract_fields}{}",
            if merge_out.is_some() { "MERGE" } else { "CHECK" },
            elapsed_us,
            mergeable,
            merged_written,
            a_changed,
            b_changed,
            conflicts,
            assumed
        );
    }
    if !ok {
        process::exit(1);
    }
}

fn collect_workspace_rel_files(
    root: &Path,
    cur: &Path,
    out: &mut BTreeSet<PathBuf>,
) -> Result<(), String> {
    let rd = fs::read_dir(cur)
        .map_err(|e| format!("failed to read directory '{}': {}", cur.display(), e))?;
    let mut entries: Vec<PathBuf> = Vec::new();
    for entry_res in rd {
        let entry =
            entry_res.map_err(|e| format!("failed to read entry in '{}': {}", cur.display(), e))?;
        entries.push(entry.path());
    }
    entries.sort();
    for p in entries {
        if let Some(name) = p.file_name().and_then(|n| n.to_str()) {
            if matches!(name, ".wordcache" | "target" | ".git") {
                continue;
            }
        }
        let meta = fs::symlink_metadata(&p)
            .map_err(|e| format!("failed to inspect '{}': {}", p.display(), e))?;
        if meta.file_type().is_symlink() {
            return Err(format!(
                "refusing to follow symlink '{}' during workspace parallel-merge",
                p.display()
            ));
        }
        if meta.file_type().is_dir() {
            collect_workspace_rel_files(root, &p, out)?;
        } else if meta.file_type().is_file() {
            let is_word = p.extension().and_then(|e| e.to_str()) == Some("word");
            let is_manifest = p.file_name().and_then(|n| n.to_str()) == Some("Word.toml");
            if is_word || is_manifest {
                if let Ok(rel) = p.strip_prefix(root) {
                    out.insert(rel.to_path_buf());
                }
            }
        }
    }
    Ok(())
}

fn read_opt_file(root: &Path, rel: &Path) -> Result<Option<String>, String> {
    let full = root.join(rel);
    match fs::symlink_metadata(&full) {
        Ok(meta) => {
            if meta.file_type().is_symlink() {
                return Err(format!("refusing to read symlink '{}'", full.display()));
            }
            if !meta.file_type().is_file() {
                return Ok(None);
            }
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(format!("failed to inspect '{}': {}", full.display(), e)),
    }
    fs::read_to_string(&full)
        .map(Some)
        .map_err(|e| format!("failed to read {}: {}", full.display(), e))
}

pub(crate) struct MergeOptions<'a> {
    pub std_dir: Option<&'a Path>,
    pub targets: Option<&'a [&'static str]>,
    pub use_cache: bool,
}

/// Workspace-wide 3-way parallel merge (`wordc ws parallel-merge <base_dir> <a_dir> <b_dir> -o <out_dir>`).
pub fn run_ws_parallel_merge(
    base_dir: &Path,
    a_dir: &Path,
    b_dir: &Path,
    out_dir: &Path,
    agent_fmt: bool,
    options: MergeOptions,
) {
    let t0 = Instant::now();

    for (label, d) in [("base_dir", base_dir), ("a_dir", a_dir), ("b_dir", b_dir)] {
        match fs::symlink_metadata(d) {
            Ok(meta) if meta.file_type().is_symlink() => {
                emit_error(
                    agent_fmt,
                    "E_IO",
                    None,
                    Some(&d.display().to_string()),
                    None,
                    None,
                    None,
                    &format!(
                        "{} '{}' is a symlink; refusing to follow symlinks",
                        label,
                        d.display()
                    ),
                    Some("pass three real workspace directories without symlinks"),
                );
                process::exit(4);
            }
            Ok(meta) if meta.file_type().is_dir() => {}
            _ => {
                emit_error(
                    agent_fmt,
                    "E_IO",
                    None,
                    Some(&d.display().to_string()),
                    None,
                    None,
                    None,
                    &format!(
                        "{} '{}' does not exist or is not a directory",
                        label,
                        d.display()
                    ),
                    Some("pass three existing workspace directories: <base_dir> <a_dir> <b_dir>"),
                );
                process::exit(4);
            }
        }
    }

    let mut rel_paths: BTreeSet<PathBuf> = BTreeSet::new();
    for d in [base_dir, a_dir, b_dir] {
        if let Err(e) = collect_workspace_rel_files(d, d, &mut rel_paths) {
            emit_error(
                agent_fmt,
                "E_IO",
                None,
                Some(&d.display().to_string()),
                None,
                None,
                None,
                &e,
                Some("ensure all workspace directories are readable and contain no symlinks"),
            );
            process::exit(4);
        }
    }

    let mut merged_files: BTreeMap<PathBuf, String> = BTreeMap::new();
    let mut a_changed_files: Vec<String> = Vec::new();
    let mut b_changed_files: Vec<String> = Vec::new();
    let mut conflicts: Vec<String> = Vec::new();

    for rel in &rel_paths {
        let rel_str = rel.to_string_lossy().replace('\\', "/");
        let base_c = match read_opt_file(base_dir, rel) {
            Ok(v) => v,
            Err(e) => {
                emit_error(
                    agent_fmt,
                    "E_IO",
                    None,
                    Some(&rel_str),
                    None,
                    None,
                    None,
                    &e,
                    None,
                );
                process::exit(4);
            }
        };
        let a_c = match read_opt_file(a_dir, rel) {
            Ok(v) => v,
            Err(e) => {
                emit_error(
                    agent_fmt,
                    "E_IO",
                    None,
                    Some(&rel_str),
                    None,
                    None,
                    None,
                    &e,
                    None,
                );
                process::exit(4);
            }
        };
        let b_c = match read_opt_file(b_dir, rel) {
            Ok(v) => v,
            Err(e) => {
                emit_error(
                    agent_fmt,
                    "E_IO",
                    None,
                    Some(&rel_str),
                    None,
                    None,
                    None,
                    &e,
                    None,
                );
                process::exit(4);
            }
        };

        if a_c == b_c {
            if a_c != base_c {
                a_changed_files.push(rel_str.clone());
                b_changed_files.push(rel_str);
            }
            if let Some(content) = a_c {
                merged_files.insert(rel.clone(), content);
            }
            continue;
        }
        if a_c == base_c {
            b_changed_files.push(rel_str);
            if let Some(content) = b_c {
                merged_files.insert(rel.clone(), content);
            }
            continue;
        }
        if b_c == base_c {
            a_changed_files.push(rel_str);
            if let Some(content) = a_c {
                merged_files.insert(rel.clone(), content);
            }
            continue;
        }

        // Both A and B changed this file differently!
        let is_word = rel.extension().and_then(|e| e.to_str()) == Some("word");
        if is_word {
            match (&base_c, &a_c, &b_c) {
                (Some(bs), Some(asrc), Some(bsrc)) => {
                    let res = three_way_merge_word_source(bs, asrc, bsrc);
                    if !res.conflicts.is_empty() {
                        for sym in res.conflicts {
                            conflicts.push(format!("{}:{}", rel_str, sym));
                        }
                    } else {
                        a_changed_files.push(rel_str.clone());
                        b_changed_files.push(rel_str);
                        merged_files.insert(rel.clone(), res.merged);
                    }
                }
                (None, Some(asrc), Some(bsrc)) => {
                    let res = three_way_merge_word_source("", asrc, bsrc);
                    if !res.conflicts.is_empty() {
                        for sym in res.conflicts {
                            conflicts.push(format!("{}:{}", rel_str, sym));
                        }
                    } else {
                        a_changed_files.push(rel_str.clone());
                        b_changed_files.push(rel_str);
                        merged_files.insert(rel.clone(), res.merged);
                    }
                }
                _ => {
                    // One side deleted the file while the other modified it.
                    conflicts.push(format!("{}:<file>", rel_str));
                }
            }
        } else {
            // Conflicting Word.toml edits fail closed.
            conflicts.push(format!("{}:manifest", rel_str));
        }
    }

    if !conflicts.is_empty() {
        let msg = format!(
            "workspace parallel-merge conflict on: {}",
            conflicts.join(", ")
        );
        if agent_fmt {
            println!(
                "{{\"ok\": false, \"status\": \"conflict\", {}, \"parallel_safe\": false, \"code\": \"E_MERGE_CONFLICT\", \"crate\": null, \"file\": null, \"line\": null, \"col\": null, \"fn\": null, \"message\": {}, \"conflicts\": {}, \"counterexample\": null, \"fix_hint\": \"resolve conflicting edits on the reported file:symbol pairs before re-running ws parallel-merge\"}}",
                Trust::default().report_fields(&[]),
                json_str(&msg),
                json_str_array(conflicts.iter().map(String::as_str)),
            );
        } else {
            eprintln!("[E_MERGE_CONFLICT] {}", msg);
        }
        process::exit(1);
    }

    let MergeProof {
        crates_verified,
        total_fns,
        total_verify_us,
        skipped_targets,
        trust,
        uninstantiated,
    } = match verify_and_publish([base_dir, a_dir, b_dir], out_dir, &merged_files, options) {
        Ok(proof) => proof,
        Err(error) => process::exit(error.emit(out_dir, agent_fmt)),
    };
    let elapsed_us = t0.elapsed().as_micros();
    if agent_fmt {
        println!(
            "{{\"ok\": true, \"status\": \"merged_and_proven\", \"merged_verified\": true, \"output_dir\": {}, \"files_merged\": {}, \"crates_verified\": {}, \"functions_verified\": {}, \"targets_skipped\": {}, \"agent_a_files\": {}, \"agent_b_files\": {}, \"conflicts\": [], \"verify_us\": {}, \"elapsed_us\": {}, {}}}",
            json_str(&out_dir.display().to_string()),
            merged_files.len(),
            crates_verified,
            total_fns,
            json_str_array(skipped_targets.iter().copied()),
            json_str_array(a_changed_files.iter().map(String::as_str)),
            json_str_array(b_changed_files.iter().map(String::as_str)),
            total_verify_us,
            elapsed_us,
            trust.report_fields(&uninstantiated),
        );
    } else {
        let assumed = trust
            .qualifier()
            .map(|q| format!(" ({q})"))
            .unwrap_or_default();
        println!(
            "WS PARALLEL MERGE PROVEN{} ({}µs) | out={} | files={} | crates_verified={} | fns={} | verify={}µs",
            assumed,
            elapsed_us,
            out_dir.display(),
            merged_files.len(),
            crates_verified,
            total_fns,
            total_verify_us,
        );
        if !skipped_targets.is_empty() {
            println!(
                "  skipped targets (no crate supports them): {}",
                skipped_targets.join(", ")
            );
        }
    }
}

struct MergeProof {
    crates_verified: usize,
    total_fns: usize,
    total_verify_us: u128,
    skipped_targets: Vec<&'static str>,
    trust: Trust,
    uninstantiated: Vec<String>,
}

enum MergeFailure {
    Io(String),
    Package(PkgError),
    Diagnostics(Vec<word_verify::Diagnostic>),
}

impl MergeFailure {
    fn emit(self, out_dir: &Path, agent_fmt: bool) -> i32 {
        let out = out_dir.display().to_string();
        match self {
            Self::Io(message) => {
                emit_error(
                    agent_fmt,
                    "E_IO",
                    None,
                    Some(&out),
                    None,
                    None,
                    None,
                    &message,
                    None,
                );
                4
            }
            Self::Package(error) => {
                emit_pkg_error(&error, agent_fmt);
                2
            }
            Self::Diagnostics(diagnostics) => {
                if agent_fmt {
                    let diags: Vec<String> = diagnostics_json(diagnostics.iter());
                    println!(
                        r#"{{"ok": false, "status": "merge_verify_failed", {}, "output_dir": {}, "diagnostics": [{}]}}"#,
                        Trust::default().report_fields(&[]),
                        json_str(&out),
                        diags.join(", "),
                    );
                } else {
                    eprintln!(
                        "WS PARALLEL-MERGE VERIFICATION FAILED ({} error(s)):",
                        diagnostics.len()
                    );
                    for diagnostic in &diagnostics {
                        emit_human_diag(diagnostic);
                    }
                }
                if diagnostics
                    .iter()
                    .any(|d| d.code == "E_CAP_BUDGET_EXCEEDED")
                {
                    3
                } else {
                    1
                }
            }
        }
    }
}

fn limit_seeded_dependencies(
    ws: &mut ResolvedWorkspace,
    selected: &[String],
    layers: &mut ProofLayers,
) {
    let seeded: BTreeSet<_> = selected
        .iter()
        .filter(|name| {
            layers.fallback(name).is_some_and(|source| {
                single::dependencies::seeded(ws, name, &ws.graph.target, source).is_some()
            })
        })
        .collect();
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
        let mut roots: Vec<_> = program
            .functions
            .iter()
            .filter(|f| !seeded.contains(&f.crate_name))
            .map(|f| f.name.clone())
            .collect();
        macro_rules! keep {
            ($($items:ident),*) => {
                $(roots.extend(program.$items.iter().map(|item| item.name.clone()));)*
            };
        }
        keep!(
            structs,
            enums,
            consts,
            type_aliases,
            resources,
            ifaces,
            extern_fns
        );
        roots.extend(program.iface_impls.iter().map(|imp| imp.iface_name.clone()));
        roots.extend(program.drops.iter().map(|drop| drop.type_name.clone()));
        let roots: Vec<_> = roots.iter().map(String::as_str).collect();
        word_pkg::eliminate_dead_code(program, &roots);
        layers.exclude(name);
    }
}

fn verify_and_publish(
    inputs: [&Path; 3],
    out_dir: &Path,
    files: &BTreeMap<PathBuf, String>,
    options: MergeOptions,
) -> Result<MergeProof, MergeFailure> {
    let output = out_dir.display().to_string();
    let staged = StagedMerge::create(out_dir, inputs, files)
        .map_err(|e| MergeFailure::Io(format!("failed to stage merge for '{output}': {e}")))?;
    let staging = staged.path().display().to_string();
    let display = |text: &str| text.replace(&staging, &output);
    let package_error = |mut e: PkgError| {
        e.file = e.file.as_deref().map(display);
        for edit in &mut e.edits {
            edit.file = display(&edit.file);
        }
        e.message = display(&e.message);
        e.fix_hint = e.fix_hint.as_deref().map(display);
        MergeFailure::Package(e)
    };
    let std_root = load::std_root(staged.path(), options.std_dir).map_err(package_error)?;
    if let Some(root) = &std_root {
        staged
            .check_standard_library(root)
            .map_err(|e| MergeFailure::Io(e.to_string()))?;
    }
    let host = link::default_target();
    let first = options.targets.map_or(host, |targets| targets[0]);
    let graph =
        load::workspace_graph(staged.path(), first, std_root.as_deref()).map_err(package_error)?;
    let scheduler = crate::scheduler::Scheduler::new(default_jobs());
    let mut verified_crates: BTreeSet<String> = BTreeSet::new();
    let mut all_diagnostics: Vec<word_verify::Diagnostic> = Vec::new();
    let mut total_fns = 0usize;
    let mut total_verify_us = 0u128;
    let mut skipped_targets: Vec<&str> = Vec::new();
    let mut trust = Trust::default();
    let mut uninstantiated: BTreeSet<String> = BTreeSet::new();

    let fallback = std::iter::once(host)
        .chain(TARGET_NAMES.into_iter().filter(|&t| t != host))
        .collect::<Vec<_>>();
    for &target in options.targets.unwrap_or(&fallback) {
        if options.targets.is_none() && verified_crates.len() == graph.topo_order.len() {
            break;
        }
        let mut to_verify = Vec::new();
        for cname in &graph.topo_order {
            let spec = &graph.crates[cname];
            if !spec.supports_target(target) {
                continue;
            }
            let closure = graph
                .transitive_closure(cname)
                .map_err(|e| package_error(e.into()))?;
            if closure
                .iter()
                .all(|c| graph.crate_supports_target(c, target))
            {
                to_verify.push(cname.clone());
            } else if spec.targets.is_some() {
                let bad_dep = closure
                    .iter()
                    .find(|c| !graph.crate_supports_target(c, target))
                    .cloned()
                    .unwrap_or_else(|| cname.clone());
                let dep_spec = &graph.crates[&bad_dep];
                let supported = dep_spec
                    .targets
                    .as_ref()
                    .map(|t| t.iter().cloned().collect::<Vec<_>>().join(", "))
                    .unwrap_or_else(|| "all".to_string());
                return Err(MergeFailure::Package(
                    PkgError::new(
                        PkgErrorCode::TargetUnsupported,
                        format!("crate '{cname}' declares target '{target}' but depends on '{bad_dep}' which only supports [{supported}]"),
                    )
                    .with_crate(cname)
                    .with_file(display(&spec.manifest_path.display().to_string()))
                    .with_hint(format!(
                        r#"either remove "{target}" from `{cname}` targets or add "{target}" to `{bad_dep}` targets"#
                    )),
                ));
            }
        }
        if to_verify.is_empty() {
            skipped_targets.push(target);
            continue;
        }
        if options.targets.is_none() && to_verify.iter().all(|c| verified_crates.contains(c)) {
            continue;
        }
        let selected = if target == graph.target {
            graph.clone()
        } else {
            load::workspace_graph(staged.path(), target, std_root.as_deref())
                .map_err(package_error)?
        };
        let mut ws = ResolvedWorkspace::from_graph(selected).map_err(package_error)?;
        crate::ws::prepare_verification(&mut ws);
        let mut layers = ProofLayers::new(
            &ws,
            options.use_cache,
            std_root.as_deref().and_then(Path::to_str),
        );
        limit_seeded_dependencies(&mut ws, &to_verify, &mut layers);
        let summary = try_verify_workspace_crates(&ws, &to_verify, target, &scheduler, &layers)
            .map_err(MergeFailure::Io)?;
        total_verify_us += summary.total_verify_us;
        trust = trust.union(Trust::of_workspace(&ws, &to_verify, std_root.as_deref()));
        uninstantiated.extend(summary.unverified_generics());
        for r in summary.results {
            verified_crates.insert(r.crate_name);
            total_fns += r.functions_verified;
            all_diagnostics.extend(r.diagnostics);
        }
    }

    if !all_diagnostics.is_empty() {
        for diag in &mut all_diagnostics {
            diag.file = display(&diag.file);
            for edit in &mut diag.edits {
                edit.file = display(&edit.file);
            }
            diag.message = display(&diag.message);
        }
        return Err(MergeFailure::Diagnostics(all_diagnostics));
    }
    if graph.topo_order.is_empty() {
        return Err(MergeFailure::Package(
            PkgError::new(
                PkgErrorCode::ManifestParse,
                "the merged workspace has no crates: nothing was checked",
            )
            .with_file(&output)
            .with_hint("list at least one crate directory in `members` of the workspace Word.toml"),
        ));
    }
    let unverified: Vec<String> = graph
        .topo_order
        .iter()
        .filter(|c| !verified_crates.contains(*c))
        .cloned()
        .collect();
    if !unverified.is_empty() {
        let msg = format!(
            "workspace crate(s) had 0 verifiable targets: {}",
            unverified.join(", ")
        );
        return Err(MergeFailure::Package(
            PkgError::new(PkgErrorCode::TargetUnsupported, msg)
                .with_crate(&unverified[0])
                .with_hint(format!("ensure every crate and its dependency closure share at least one supported target ({})", target_list())),
        ));
    }

    skipped_targets.sort_by_key(|target| TARGET_NAMES.iter().position(|t| t == target));
    let uninstantiated: Vec<String> = uninstantiated.into_iter().collect();
    let trust = trust.with_unverified(&uninstantiated);
    staged
        .publish(files)
        .map_err(|e| MergeFailure::Io(format!("failed to publish merge to '{output}': {e}")))?;
    Ok(MergeProof {
        crates_verified: verified_crates.len(),
        total_fns,
        total_verify_us,
        skipped_targets,
        trust,
        uninstantiated,
    })
}
