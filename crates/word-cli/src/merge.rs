use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process;
use std::time::Instant;

use word_ast::ast;
use word_hash::{contract_hash, proof_unit_hash};
use word_manifest::manifest::TARGET_NAMES;
use word_pkg::graph::WorkspaceGraph;
use word_pkg::resolve::ResolvedWorkspace;

use crate::json::{
    diag_to_json, emit_error, emit_human_diag, emit_pkg_error, extract_line_col, json_str,
    json_str_array,
};
use crate::link;
use crate::load;
use crate::single;
use crate::source;
use crate::trust::Trust;
use crate::units::{declarations, three_way_merge_word_source};
use crate::ws::{default_jobs, target_list, verify_workspace_crates};
use crate::LoadError;

fn map_program_hashes(p: &ast::Program) -> (BTreeMap<String, String>, BTreeMap<String, String>) {
    let mut ch_b = BTreeMap::new();
    for f in &p.functions {
        ch_b.insert(f.name.clone(), contract_hash(f));
    }
    let mut ph = BTreeMap::new();
    for f in &p.functions {
        ph.insert(f.name.clone(), proof_unit_hash(f, p));
    }
    (ch_b, ph)
}

pub fn handle_load_error(err: LoadError, agent_fmt: bool) -> ! {
    match err {
        LoadError::Io { file, message } => {
            emit_error(
                agent_fmt,
                "E_IO",
                None,
                Some(&file),
                None,
                None,
                None,
                &message,
                Some("verify the file path exists and is readable"),
            );
            process::exit(4);
        }
        LoadError::Parse { file, message } => {
            let (line, col) = extract_line_col(&message);
            emit_error(
                agent_fmt,
                "E_PARSE",
                None,
                Some(&file),
                line,
                col,
                None,
                &message,
                Some(
                    "fix the syntax error in the WORD source file at the reported line and column",
                ),
            );
            process::exit(2);
        }
        LoadError::Pkg(e) => {
            emit_pkg_error(&e, agent_fmt);
            process::exit(2);
        }
    }
}

fn publish_verified(out: &str, content: &str, target: &str) -> Result<Trust, single::Failure> {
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
    let checked = single::check_input(
        &single::Request {
            file: out,
            target,
            std_dir: None,
            use_cache: false,
            link: false,
            export_pub: false,
        },
        Some(content),
    )?;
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
    Ok(checked.trust)
}

pub fn run_parallel_op(
    base_p: &str,
    a_p: &str,
    b_p: &str,
    merge_out: Option<&str>,
    agent_fmt: bool,
) {
    let t0 = Instant::now();
    let target = link::host_target().unwrap_or("linux-x64");
    let load = |file| {
        load::declarations(file, target, None).unwrap_or_else(|e| handle_load_error(e, agent_fmt))
    };
    let base = load(base_p);
    let prog_a = load(a_p);
    let prog_b = load(b_p);

    let (base_c, base_p_h) = map_program_hashes(&base);
    let (a_c, a_p_h) = map_program_hashes(&prog_a);
    let (b_c, b_p_h) = map_program_hashes(&prog_b);

    let mut all_fns = BTreeSet::new();
    for k in base_p_h.keys().chain(a_p_h.keys()).chain(b_p_h.keys()) {
        all_fns.insert(k.clone());
    }

    let mut a_changed = Vec::new();
    let mut b_changed = Vec::new();
    let mut conflicts = Vec::new();
    let mut contract_changes = Vec::new();

    for name in &all_fns {
        let b_ph = base_p_h.get(name);
        let a_ph = a_p_h.get(name);
        let bb_ph = b_p_h.get(name);
        let a_mod = a_ph != b_ph;
        let b_mod = bb_ph != b_ph;
        if a_mod && b_mod && a_ph != bb_ph {
            conflicts.push(name.clone());
        } else if a_mod {
            a_changed.push(name.clone());
            if a_c.get(name) != base_c.get(name) {
                contract_changes.push(format!("agent_a:{}", name));
            }
        } else if b_mod {
            b_changed.push(name.clone());
            if b_c.get(name) != base_c.get(name) {
                contract_changes.push(format!("agent_b:{}", name));
            }
        }
    }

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
    let src_merge = three_way_merge_word_source(&src_base, &src_a, &src_b);
    let decls_base = declarations(&src_base);
    for (agent, src, changed) in [
        ("agent_a", &src_a, &mut a_changed),
        ("agent_b", &src_b, &mut b_changed),
    ] {
        let decls = declarations(src);
        let keys: BTreeSet<&String> = decls_base.keys().chain(decls.keys()).collect();
        for key in keys {
            let is_item = key.starts_with("drop:") || key.starts_with("extern:");
            if is_item && decls_base.get(key) != decls.get(key) && !changed.contains(key) {
                changed.push(key.clone());
                if key.starts_with("extern:") {
                    contract_changes.push(format!("{}:{}", agent, key));
                }
            }
        }
    }

    for c in &src_merge.conflicts {
        if !conflicts.contains(c) {
            conflicts.push(c.clone());
        }
    }

    let mut merged_trust: Option<Trust> = None;
    if let Some(out_file) = merge_out {
        if !conflicts.is_empty() {
            let msg = format!(
                "concurrent edits conflict on declarations: {}",
                conflicts.join(", ")
            );
            if agent_fmt {
                println!(
                    "{{\"ok\": false, \"status\": \"conflict\", \"code\": \"E_MERGE_CONFLICT\", \"crate\": null, \"file\": {}, \"line\": null, \"col\": null, \"fn\": null, \"message\": {}, \"conflicts\": {}, \"counterexample\": null, \"fix_hint\": \"resolve conflicting edits on the same symbol before merging\"}}",
                    json_str(out_file),
                    json_str(&msg),
                    json_str_array(conflicts.iter().map(String::as_str)),
                );
            } else {
                eprintln!("[E_MERGE_CONFLICT] {}", msg);
            }
            process::exit(1);
        }

        match publish_verified(out_file, &src_merge.merged, target) {
            Ok(trust) => {
                merged_trust = Some(trust);
            }
            Err(single::Failure::Load(e)) => handle_load_error(e, agent_fmt),
            Err(single::Failure::Rejected { diagnostics, .. }) => {
                let has_cap = diagnostics
                    .iter()
                    .any(|d| d.code == "E_CAP_BUDGET_EXCEEDED");
                if agent_fmt {
                    let diags: Vec<String> = diagnostics.iter().map(diag_to_json).collect();
                    println!(
                        "{{\"ok\": false, \"status\": \"merge_verify_failed\", \"diagnostics\": [{}]}}",
                        diags.join(", ")
                    );
                } else {
                    eprintln!(
                        "MERGE VERIFICATION FAILED ({} error(s)):",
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

    let elapsed_us = t0.elapsed().as_micros();
    let mergeable = conflicts.is_empty() && contract_changes.is_empty();
    let ok = conflicts.is_empty();
    let merged_written = merged_trust.is_some();
    let status = if merged_written {
        "merged_and_proven"
    } else if !conflicts.is_empty() {
        "conflict"
    } else if mergeable {
        "auto_mergeable"
    } else {
        "needs_reverify"
    };

    if agent_fmt {
        println!(
            "{{\"ok\": {}, \"status\": {}, \"parallel_safe\": {}, \"merged_verified\": {}, \"agent_a_units\": {}, \"agent_b_units\": {}, \"conflicts\": {}, \"contract_breaks\": {}, \"elapsed_us\": {}{}}}",
            ok,
            json_str(status),
            mergeable,
            merged_written,
            json_str_array(a_changed.iter().map(String::as_str)),
            json_str_array(b_changed.iter().map(String::as_str)),
            json_str_array(conflicts.iter().map(String::as_str)),
            json_str_array(contract_changes.iter().map(String::as_str)),
            elapsed_us,
            merged_trust.map(|t| format!(", {}", t.json_field())).unwrap_or_default()
        );
    } else {
        let assumed = merged_trust
            .and_then(|t| t.qualifier().map(|_| format!(" | {}", t.proven())))
            .unwrap_or_default();
        println!(
            "PARALLEL {} ({}µs) | safe={} | merged_proven={} | agent_a={:?} | agent_b={:?} | conflicts={:?} | contract_changes={:?}{}",
            if merge_out.is_some() { "MERGE" } else { "CHECK" },
            elapsed_us,
            mergeable,
            merged_written,
            a_changed,
            b_changed,
            conflicts,
            contract_changes,
            assumed
        );
    }
    if !conflicts.is_empty() {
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

fn stale_workspace_files(
    root: &Path,
    cur: &Path,
    keep: &BTreeMap<PathBuf, String>,
    out: &mut BTreeSet<PathBuf>,
) -> Result<(), String> {
    let inspect =
        |p: &Path, e: std::io::Error| format!("failed to inspect '{}': {}", p.display(), e);
    for entry in fs::read_dir(cur).map_err(|e| inspect(cur, e))? {
        let path = entry.map_err(|e| inspect(cur, e))?.path();
        let name = path.file_name().and_then(|n| n.to_str()).unwrap_or("");
        if matches!(name, ".wordcache" | "target" | ".git") {
            continue;
        }
        let meta = fs::symlink_metadata(&path).map_err(|e| inspect(&path, e))?;
        if meta.is_dir() {
            stale_workspace_files(root, &path, keep, out)?;
        } else if meta.is_file()
            && (name == "Word.toml" || path.extension().is_some_and(|e| e == "word"))
        {
            if let Ok(rel) = path.strip_prefix(root) {
                if !keep.contains_key(rel) {
                    out.insert(rel.to_path_buf());
                }
            }
        }
    }
    Ok(())
}

fn remove_stale(root: &Path, rel: &Path) -> Result<(), String> {
    let path = root.join(rel);
    fs::remove_file(&path).map_err(|e| format!("failed to remove '{}': {}", path.display(), e))?;
    let mut parent = rel.parent();
    while let Some(dir) = parent.filter(|d| !d.as_os_str().is_empty()) {
        if fs::remove_dir(root.join(dir)).is_err() {
            break;
        }
        parent = dir.parent();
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

/// Workspace-wide 3-way parallel merge (`wordc ws parallel-merge <base_dir> <a_dir> <b_dir> -o <out_dir>`).
pub fn run_ws_parallel_merge(
    base_dir: &Path,
    a_dir: &Path,
    b_dir: &Path,
    out_dir: &Path,
    agent_fmt: bool,
    std_dir: Option<&Path>,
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
                "{{\"ok\": false, \"status\": \"conflict\", \"code\": \"E_MERGE_CONFLICT\", \"crate\": null, \"file\": null, \"line\": null, \"col\": null, \"fn\": null, \"message\": {}, \"conflicts\": {}, \"counterexample\": null, \"fix_hint\": \"resolve conflicting edits on the reported file:symbol pairs before re-running ws parallel-merge\"}}",
                json_str(&msg),
                json_str_array(conflicts.iter().map(String::as_str)),
            );
        } else {
            eprintln!("[E_MERGE_CONFLICT] {}", msg);
        }
        process::exit(1);
    }

    // Write merged workspace to `out_dir`, rejecting any symlinks fail-closed.
    match fs::symlink_metadata(out_dir) {
        Ok(meta) if meta.file_type().is_symlink() => {
            emit_error(
                agent_fmt,
                "E_IO",
                None,
                Some(&out_dir.display().to_string()),
                None,
                None,
                None,
                &format!(
                    "refusing to write to symlink output directory '{}'",
                    out_dir.display()
                ),
                Some("specify a non-symlink output directory for ws parallel-merge"),
            );
            process::exit(4);
        }
        Ok(_) => {}
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
        Err(e) => {
            emit_error(
                agent_fmt,
                "E_IO",
                None,
                Some(&out_dir.display().to_string()),
                None,
                None,
                None,
                &format!("failed to inspect out_dir: {}", e),
                None,
            );
            process::exit(4);
        }
    }
    let in_place = fs::canonicalize(out_dir).is_ok_and(|out| {
        [base_dir, a_dir, b_dir]
            .iter()
            .any(|d| fs::canonicalize(d).is_ok_and(|input| input == out))
    });
    let mut stale = BTreeSet::new();
    let scanned = if out_dir.is_dir() {
        stale_workspace_files(out_dir, out_dir, &merged_files, &mut stale)
    } else {
        Ok(())
    };
    let refusal = match (scanned, stale.iter().next()) {
        (Err(e), _) => Some(e),
        (Ok(()), Some(first)) if !in_place => Some(format!(
            "output directory '{}' already holds '{}', which is not part of the merge result",
            out_dir.display(),
            first.display()
        )),
        _ => None,
    };
    if let Some(message) = refusal {
        emit_error(
            agent_fmt,
            "E_IO",
            None,
            Some(&out_dir.display().to_string()),
            None,
            None,
            None,
            &message,
            Some("pass an empty or new directory, or one of the input directories, to `-o`"),
        );
        process::exit(4);
    }
    if let Err(e) = fs::create_dir_all(out_dir) {
        emit_error(
            agent_fmt,
            "E_IO",
            None,
            Some(&out_dir.display().to_string()),
            None,
            None,
            None,
            &format!("failed to create out_dir: {}", e),
            None,
        );
        process::exit(4);
    }
    for (rel, content) in &merged_files {
        let mut cur = out_dir.to_path_buf();
        for comp in rel.components() {
            cur.push(comp);
            match fs::symlink_metadata(&cur) {
                Ok(meta) if meta.file_type().is_symlink() => {
                    emit_error(
                        agent_fmt,
                        "E_IO",
                        None,
                        Some(&cur.display().to_string()),
                        None,
                        None,
                        None,
                        &format!(
                            "refusing to write through symlink '{}' in output directory",
                            cur.display()
                        ),
                        Some("remove symlinks from the output directory before running ws parallel-merge"),
                    );
                    process::exit(4);
                }
                Ok(_) => {}
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => break,
                Err(e) => {
                    emit_error(
                        agent_fmt,
                        "E_IO",
                        None,
                        Some(&cur.display().to_string()),
                        None,
                        None,
                        None,
                        &format!("failed to inspect output path '{}': {}", cur.display(), e),
                        None,
                    );
                    process::exit(4);
                }
            }
        }
        let dst = out_dir.join(rel);
        if let Some(parent) = dst.parent() {
            if let Err(e) = fs::create_dir_all(parent) {
                emit_error(
                    agent_fmt,
                    "E_IO",
                    None,
                    Some(&dst.display().to_string()),
                    None,
                    None,
                    None,
                    &format!("failed to create directory: {}", e),
                    None,
                );
                process::exit(4);
            }
        }
        if let Ok(meta) = fs::symlink_metadata(&dst) {
            if meta.file_type().is_symlink() {
                emit_error(
                    agent_fmt,
                    "E_IO",
                    None,
                    Some(&dst.display().to_string()),
                    None,
                    None,
                    None,
                    &format!("refusing to overwrite symlink '{}'", dst.display()),
                    Some("remove symlinks from the output directory before running ws parallel-merge"),
                );
                process::exit(4);
            }
        }
        if let Err(e) = fs::write(&dst, content) {
            emit_error(
                agent_fmt,
                "E_IO",
                None,
                Some(&dst.display().to_string()),
                None,
                None,
                None,
                &format!("failed to write merged file: {}", e),
                None,
            );
            process::exit(4);
        }
    }

    for rel in &stale {
        if let Err(e) = remove_stale(out_dir, rel) {
            emit_error(
                agent_fmt,
                "E_IO",
                None,
                Some(&rel.display().to_string()),
                None,
                None,
                None,
                &e,
                None,
            );
            process::exit(4);
        }
    }

    // Immediately verify the merged workspace with `ws verify` to prove `"merged_and_proven"`!
    let std_root = match load::std_root(base_dir, std_dir) {
        Ok(r) => r,
        Err(e) => {
            emit_pkg_error(&e, agent_fmt);
            process::exit(2);
        }
    };
    let graph = match WorkspaceGraph::load_for_target(out_dir, "linux-x64", std_root.as_deref()) {
        Ok(g) => g,
        Err(e) => {
            emit_pkg_error(&e, agent_fmt);
            process::exit(2);
        }
    };

    let jobs = default_jobs();
    let mut verified_crates: BTreeSet<String> = BTreeSet::new();
    let mut all_diagnostics: Vec<word_verify::Diagnostic> = Vec::new();
    let mut total_fns = 0usize;
    let mut total_verify_us = 0u128;
    let mut skipped_targets: Vec<&str> = Vec::new();
    let mut trust = Trust::default();
    let mut uninstantiated: BTreeSet<String> = BTreeSet::new();

    // Verify EVERY crate on EVERY declared target it supports across all 8 WORD v2.0 targets
    // (using CrateProofCache per (crate, target) so repeated proofs stay fast and target-isolated).
    for target in TARGET_NAMES {
        let mut to_verify = Vec::new();
        for cname in &graph.topo_order {
            let spec = &graph.crates[cname];
            if !spec.supports_target(target) {
                continue;
            }
            match graph.transitive_closure(cname) {
                Ok(closure) => {
                    if closure
                        .iter()
                        .all(|c| graph.crate_supports_target(c, target))
                    {
                        to_verify.push(cname.clone());
                    } else if spec.targets.is_some() {
                        // Crate explicitly declares `target`, yet a dependency does not support it -> fail-closed!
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
                        emit_error(
                            agent_fmt,
                            "E_TARGET_UNSUPPORTED",
                            Some(cname),
                            Some(&spec.manifest_path.display().to_string()),
                            None,
                            None,
                            None,
                            &format!(
                                "crate '{}' declares target '{}' but depends on '{}' which only supports [{}]",
                                cname, target, bad_dep, supported
                            ),
                            Some(&format!(
                                "either remove \"{}\" from `{}` targets or add \"{}\" to `{}` targets",
                                target, cname, target, bad_dep
                            )),
                        );
                        process::exit(2);
                    }
                }
                Err(e) => {
                    emit_pkg_error(&e, agent_fmt);
                    process::exit(2);
                }
            }
        }
        if to_verify.is_empty() {
            skipped_targets.push(target);
            continue;
        }
        let ws = match ResolvedWorkspace::load_for_target(out_dir, target, std_root.as_deref()) {
            Ok(w) => w,
            Err(e) => {
                emit_pkg_error(&e, agent_fmt);
                process::exit(2);
            }
        };
        let summary = verify_workspace_crates(&ws, &to_verify, target, jobs, true);
        total_verify_us += summary.total_verify_us;
        trust = trust.union(Trust::of_crates(
            &ws,
            summary.results.iter().map(|r| &r.crate_name),
        ));
        uninstantiated.extend(summary.unverified_generics());
        for r in summary.results {
            verified_crates.insert(r.crate_name);
            total_fns += r.functions_verified;
            all_diagnostics.extend(r.diagnostics);
        }
    }

    if !all_diagnostics.is_empty() {
        let has_cap = all_diagnostics
            .iter()
            .any(|d| d.code == "E_CAP_BUDGET_EXCEEDED");
        if agent_fmt {
            let diags: Vec<String> = all_diagnostics.iter().map(diag_to_json).collect();
            println!(
                "{{\"ok\": false, \"status\": \"merge_verify_failed\", \"output_dir\": {}, \"diagnostics\": [{}]}}",
                json_str(&out_dir.display().to_string()),
                diags.join(", "),
            );
        } else {
            eprintln!(
                "WS PARALLEL-MERGE VERIFICATION FAILED ({} error(s)):",
                all_diagnostics.len()
            );
            for d in &all_diagnostics {
                emit_human_diag(d);
            }
        }
        process::exit(if has_cap { 3 } else { 1 });
    }

    if graph.topo_order.is_empty() {
        emit_error(
            agent_fmt,
            "E_MANIFEST_PARSE",
            None,
            Some(&out_dir.display().to_string()),
            None,
            None,
            None,
            "the merged workspace has no crates: nothing was checked",
            Some("list at least one crate directory in `members` of the workspace Word.toml"),
        );
        process::exit(2);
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
        emit_error(
            agent_fmt,
            "E_TARGET_UNSUPPORTED",
            Some(&unverified[0]),
            None,
            None,
            None,
            None,
            &msg,
            Some(&format!(
                "ensure every crate and its dependency closure share at least one supported target ({})",
                target_list()
            )),
        );
        process::exit(2);
    }

    let uninstantiated: Vec<String> = uninstantiated.into_iter().collect();
    let trust = trust.with_unverified(&uninstantiated);
    let elapsed_us = t0.elapsed().as_micros();
    if agent_fmt {
        println!(
            "{{\"ok\": true, \"status\": \"merged_and_proven\", \"merged_verified\": true, \"output_dir\": {}, \"files_merged\": {}, \"crates_verified\": {}, \"functions_verified\": {}, \"targets_skipped\": {}, \"agent_a_files\": {}, \"agent_b_files\": {}, \"conflicts\": [], \"verify_us\": {}, \"elapsed_us\": {}, {}}}",
            json_str(&out_dir.display().to_string()),
            merged_files.len(),
            verified_crates.len(),
            total_fns,
            json_str_array(skipped_targets.iter().copied()),
            json_str_array(a_changed_files.iter().map(String::as_str)),
            json_str_array(b_changed_files.iter().map(String::as_str)),
            total_verify_us,
            elapsed_us,
            trust.json_field(),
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
            verified_crates.len(),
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
