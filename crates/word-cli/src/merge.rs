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
use crate::ws::{default_jobs, target_list, ProofLayers};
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

fn workspace_hashes(p: &ast::Program) -> (BTreeMap<String, String>, BTreeMap<String, String>) {
    let (mut contracts, mut declarations) = declaration_hashes(p);
    for item in &p.structs {
        let invariants = item
            .invariants
            .iter()
            .map(|e| e.to_source())
            .collect::<Vec<_>>()
            .join("\n");
        contracts.insert(item.name.clone(), invariants.clone());
        declarations.insert(item.name.clone(), invariants);
    }
    (contracts, declarations)
}

pub fn handle_load_error(err: LoadError, agent_fmt: bool) -> ! {
    crate::json::Issue::load(&err).emit(agent_fmt);
    process::exit(match err {
        LoadError::Io { .. } => 4,
        LoadError::Pkg(error) => match error.code {
            PkgErrorCode::TypeMismatch
            | PkgErrorCode::AliasConflict
            | PkgErrorCode::ClosureEffect => 1,
            _ => 2,
        },
        LoadError::Parse { .. } => 2,
    });
}

fn request<'a>(file: &'a str, target: &'a str, std_dir: Option<&'a Path>) -> single::Request<'a> {
    single::Request {
        proof: Default::default(),
        file,
        target,
        std_dir,
        cache_mode: single::CacheMode::All,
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
    test_break: bool,
    tests: BTreeSet<String>,
    all: Vec<String>,
    strengthened: Vec<String>,
    breaks: Vec<String>,
    weakened: Vec<String>,
}

impl ContractChanges {
    fn tests_changed(
        &mut self,
        agent: &str,
        original: &ast::Program,
        branch: &ast::Program,
        reached: &BTreeSet<String>,
    ) {
        let tests = |f: &&ast::FnDecl| f.name.starts_with("test_") || reached.contains(&f.name);
        let current: BTreeMap<_, _> = branch
            .functions
            .iter()
            .filter(tests)
            .map(|f| (&f.name, f))
            .collect();
        for f in original.functions.iter().filter(tests) {
            if current.get(&f.name).is_none_or(|next| {
                contract_hash(f) != contract_hash(next)
                    || spec_lock::body_source(f) != spec_lock::body_source(next)
            }) {
                self.tests.insert(format!("{agent}:{}", f.name));
            }
        }
        for d in &original.drops {
            if reached.contains(&format!("drop {}", d.type_name))
                && branch
                    .drops
                    .iter()
                    .find(|next| next.type_name == d.type_name)
                    .is_none_or(|next| {
                        spec_lock::drop_changed(d, next) || d.effects != next.effects
                    })
            {
                self.tests.insert(format!("{agent}:drop:{}", d.type_name));
            }
        }
    }

    fn record(&mut self, agent: &str, key: &str, weakened: bool) {
        self.classify(agent, key, weakened, false);
    }

    fn classify(&mut self, agent: &str, key: &str, rejected: bool, tightened: bool) {
        let label = format!("{agent}:{key}");
        if !self.all.contains(&label) {
            self.all.push(label.clone());
        }
        if rejected && !self.breaks.contains(&label) {
            self.breaks.push(label.clone());
        }
        if rejected && !tightened {
            self.strengthened.retain(|item| item != &label);
            if !self.weakened.contains(&label) {
                self.weakened.push(label);
            }
        } else if !self.weakened.contains(&label) && !self.strengthened.contains(&label) {
            self.strengthened.push(label);
        }
    }

    fn fields(&self, agent_fmt: bool) -> String {
        if agent_fmt {
            let all = json_str_array(self.all.iter().map(String::as_str));
            let breaks = json_str_array(self.breaks.iter().map(String::as_str));
            let weakened = json_str_array(self.weakened.iter().map(String::as_str));
            format!(
                r#""contract_breaks": {breaks}, "contract_changes": {all}, "contract_strengthenings": {}, "contract_weakenings": {weakened}, "test_changes": {}"#,
                json_str_array(self.strengthened.iter().map(String::as_str)),
                json_str_array(self.tests.iter().map(String::as_str)),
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
    policy: crate::ws::ContractPolicy,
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
    let reached = spec_lock::test_bodies(&base);
    contracts.tests_changed("agent_a", &base, &prog_a, &reached);
    contracts.tests_changed("agent_b", &base, &prog_b, &reached);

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
    let mut diagnostics = Vec::new();
    let mut test_break = false;
    let mut weakenings = |agent: &str,
                          program: &ast::Program,
                          path: &str,
                          input: &str,
                          contracts: &mut ContractChanges| {
        let comparison = spec_lock::compare_single(
            &base,
            program,
            path,
            policy.lock,
            Some(&request(input, target, std_dir)),
        );
        test_break |= comparison.test_break;
        let weakened = comparison
            .diagnostics
            .iter()
            .filter(|d| d.code == "E_SPEC_WEAKENED")
            .map(|d| {
                let key = d.function.replace(' ', ":");
                if d.message.contains("locked test") {
                    contracts.tests.insert(format!("{agent}:{key}"));
                }
                key
            })
            .collect::<BTreeSet<_>>();
        diagnostics.extend(comparison.diagnostics);
        weakened
    };
    for (agent, path, src, program, hashes, changed) in [
        ("agent_a", a_p, &src_a, &prog_a, &a_c, &mut a_changed),
        ("agent_b", b_p, &src_b, &prog_b, &b_c, &mut b_changed),
    ] {
        let mut weakened = weakenings(agent, program, path, path, &mut contracts);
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
    if contracts.breaks.is_empty()
        && src_merge.conflicts.is_empty()
        && src_merge.merged != *src_a
        && src_merge.merged != *src_b
    {
        let path = merge_out.unwrap_or(base_p);
        let merged = parse(path, &src_merge.merged);
        for key in weakenings("merged", &merged, path, base_p, &mut contracts) {
            contracts.record("merged", &key, true);
        }
    }
    let contract_fields = contracts.fields(agent_fmt);

    for c in &src_merge.conflicts {
        if !conflicts.contains(c) {
            conflicts.push(c.clone());
        }
    }

    let mut functions = 0;
    let mut hits = 0;
    let mut fresh = 0;
    let mut merged_trust = None;
    let mut input_trust = Trust::default();
    let mut input_unverified = BTreeSet::new();
    if let Some(out_file) = merge_out {
        if test_break || !policy.allow_weakening && !contracts.breaks.is_empty() {
            if agent_fmt {
                println!(
                    r#"{{"ok": false, "status": "contract_weakened", "parallel_safe": false, "merged_verified": false, "code": "E_SPEC_WEAKENED", "diagnostics": [{}], {}, {contract_fields}}}"#,
                    diagnostics_json(&diagnostics).join(", "),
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
    if conflicts.is_empty() && (contracts.breaks.is_empty() || policy.allow_weakening) {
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
                    functions += result.report.total_functions;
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
                    functions += report.total_functions;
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
    let mergeable = conflicts.is_empty() && contracts.breaks.is_empty();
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
            "{{\"ok\": {}, \"status\": {}, \"parallel_safe\": {}, \"merged_verified\": {}, {code}\"agent_a_units\": {}, \"agent_b_units\": {}, \"conflicts\": {}, {contract_fields}, \"functions\": {functions}, \"cache_hits\": {hits}, \"fresh_queries\": {fresh}, \"elapsed_us\": {}, {}}}",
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

struct WorkspaceFile {
    bytes: Vec<u8>,
    permissions: fs::Permissions,
    in_base: bool,
}

type FileSet = BTreeMap<PathBuf, WorkspaceFile>;

fn collect_workspace_files(root: &Path, dir: &Path, out: &mut FileSet) -> std::io::Result<()> {
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        let path = entry.path();
        let kind = entry.file_type()?;
        if kind.is_symlink() {
            return Err(std::io::Error::other(format!(
                "refusing to follow symlink '{}'",
                path.display()
            )));
        }
        if matches!(
            entry.file_name().to_str(),
            Some(".wordcache" | "target" | ".git")
        ) {
            continue;
        }
        if kind.is_dir() {
            collect_workspace_files(root, &path, out)?;
        } else if kind.is_file() {
            let rel = path.strip_prefix(root).unwrap();
            let mut file = fs::File::open(&path)?;
            let permissions = file.metadata()?.permissions();
            let mut bytes = Vec::new();
            std::io::Read::read_to_end(&mut file, &mut bytes)?;
            out.insert(
                rel.to_owned(),
                WorkspaceFile {
                    bytes,
                    permissions,
                    in_base: false,
                },
            );
        }
    }
    Ok(())
}

pub(crate) struct MergeOptions<'a> {
    pub std_dir: Option<&'a Path>,
    pub targets: Option<&'a [&'static str]>,
    pub use_cache: bool,
    pub contracts: crate::ws::ContractPolicy,
}

#[derive(Default)]
struct WorkspaceChanges {
    cache_hits: usize,
    fresh_queries: usize,
    sources: BTreeMap<PathBuf, [Option<String>; 3]>,
    manifests: BTreeMap<PathBuf, Vec<&'static str>>,
    contracts: ContractChanges,
    diagnostics: Vec<word_verify::Diagnostic>,
}

impl WorkspaceChanges {
    fn report_source_tests(&mut self) {
        for (path, [base, a, b]) in &self.sources {
            let Some(old) = base.as_deref().and_then(|src| spec_lock::parse(src).ok()) else {
                continue;
            };
            for (agent, source) in [("agent_a", a), ("agent_b", b)] {
                if source != base {
                    if let Ok(branch) = spec_lock::parse(source.as_deref().unwrap_or("")) {
                        self.contracts.tests_changed(
                            &format!("{agent}:{}", path.display()),
                            &old,
                            &branch,
                            &spec_lock::test_bodies(&old),
                        );
                    }
                }
            }
        }
    }

    fn check_removed(
        &mut self,
        baseline: &ResolvedWorkspace,
        ws: &ResolvedWorkspace,
        policy: crate::ws::ContractPolicy,
        tests: &BTreeMap<&str, BTreeSet<String>>,
    ) -> Result<(), PkgError> {
        let empty = BTreeMap::new();
        let issues = crate::ws::workspace_contracts(
            baseline,
            ws,
            crate::ws::ContractScope::RemovedSources(if policy.lock.tests {
                tests
            } else {
                &empty
            }),
            policy.lock,
        )
        .map_err(|message| PkgError::new(PkgErrorCode::ParseError, message))?;
        for d in issues {
            let owner = &d.crate_name;
            let reached = tests
                .get(owner.as_str())
                .is_some_and(|names| names.contains(&d.function));
            self.contracts.test_break |= policy.lock.tests && reached;
            let spec = &baseline.graph.crates[owner];
            let local = spec
                .manifest_path
                .strip_prefix(&baseline.graph.root_dir)
                .ok()
                .and_then(|path| self.manifests.get(path));
            let root = self.manifests.get(Path::new("Word.toml"));
            let agents = if ws.crates.contains_key(owner) {
                local.or(root)
            } else {
                root.or(local)
            };
            let key = format!("{owner}:{}", d.function.replace(' ', ":"));
            for agent in agents.map_or(&["merged"][..], Vec::as_slice) {
                self.contracts.record(agent, &key, true);
                if reached || d.function.starts_with("test_") {
                    self.contracts.tests.insert(format!("{agent}:{key}"));
                }
            }
            Self::push_diagnostic(&mut self.diagnostics, d);
        }
        Ok(())
    }

    fn push_diagnostic(diagnostics: &mut Vec<word_verify::Diagnostic>, d: word_verify::Diagnostic) {
        if !diagnostics.iter().any(|prior| {
            prior.crate_name == d.crate_name
                && prior.file == d.file
                && prior.span == d.span
                && prior.function == d.function
        }) {
            diagnostics.push(d);
        }
    }

    fn check(
        &mut self,
        baseline: Option<&ResolvedWorkspace>,
        ws: &ResolvedWorkspace,
        files: &FileSet,
        policy: crate::ws::ContractPolicy,
    ) -> Result<(), PkgError> {
        let restored = (baseline.is_none() && !self.sources.is_empty())
            .then(|| spec_lock::merge_baseline(ws, &self.sources))
            .transpose()?;
        let helpers = baseline
            .or(restored.as_ref())
            .map(spec_lock::workspace_trap_bodies)
            .unwrap_or_default();
        let tests = baseline
            .or(restored.as_ref())
            .map(spec_lock::workspace_test_bodies)
            .unwrap_or_default();
        if let Some(base) = baseline {
            self.check_removed(base, ws, policy, &tests)?;
        }
        let moves = baseline
            .map(|base| crate::ws::entry_moves(&base.graph, &ws.graph))
            .unwrap_or_default();
        for (rel, [base, a, b]) in &self.sources {
            if moves.contains_key(rel) || moves.values().any(|path| path == rel) {
                continue;
            }
            let path = ws.graph.root_dir.join(rel);
            let unit = ws
                .crates
                .values()
                .filter(|unit| path.starts_with(&ws.graph.crates[&unit.name].root_dir))
                .max_by_key(|unit| ws.graph.crates[&unit.name].root_dir.components().count());
            let owner = unit
                .or_else(|| {
                    let base = baseline?;
                    let path = base.graph.root_dir.join(rel);
                    base.crates
                        .values()
                        .find(|unit| unit.source_files.iter().any(|(_, p)| *p == path))
                })
                .map(|u| u.name.as_str())
                .unwrap_or_else(|| {
                    rel.iter()
                        .next()
                        .and_then(|p| p.to_str())
                        .unwrap_or("workspace")
                });
            let file = path.display().to_string();
            let locked = spec_lock::WorkspaceLocks {
                tests: tests.get(owner).filter(|_| policy.lock.tests),
                helpers: helpers.get(owner),
            };
            let parse = |text: Option<&str>| {
                spec_lock::parse(text.unwrap_or(""))
                    .map_err(|e| PkgError::new(PkgErrorCode::ParseError, e).with_file(&file))
            };
            let old = parse(base.as_deref())?;
            let (before, original) = workspace_hashes(&old);
            let mut origins = BTreeMap::<String, Vec<&str>>::new();
            let merged = files
                .get(rel)
                .and_then(|f| std::str::from_utf8(&f.bytes).ok());
            let mut branch_issues = BTreeMap::new();
            let empty = BTreeSet::new();
            let reached = tests.get(owner).unwrap_or(&empty);
            for (agent, source) in [("agent_a", a), ("agent_b", b)] {
                if source == base {
                    continue;
                }
                let program = parse(source.as_deref())?;
                let (_, hashes) = workspace_hashes(&program);
                self.contracts
                    .tests_changed(&format!("{agent}:{owner}"), &old, &program, reached);
                for key in original
                    .keys()
                    .chain(hashes.keys())
                    .collect::<BTreeSet<_>>()
                {
                    if hashes.get(key) != original.get(key) {
                        origins.entry(key.clone()).or_default().push(agent);
                    }
                }
                if source.as_deref() != merged {
                    let branch = spec_lock::compare_workspace(
                        &old,
                        &program,
                        &file,
                        policy.lock,
                        unit,
                        locked,
                    );
                    self.contracts.test_break |= branch.test_break;
                    for d in branch.diagnostics {
                        self.contracts.classify(
                            agent,
                            &format!("{owner}:{}", d.function.replace(' ', ":")),
                            true,
                            branch.strengthened_invariants.contains(&d.function),
                        );
                        branch_issues.insert(d.function.clone(), d);
                    }
                }
            }
            let new = parse(merged)?;
            let (after, _) = workspace_hashes(&new);
            let mut changes: BTreeMap<_, _> = before
                .iter()
                .filter(|(name, hash)| after.get(*name) != Some(*hash))
                .map(|(name, _)| (name.clone(), false))
                .collect();
            let comparison =
                spec_lock::compare_workspace(&old, &new, &file, policy.lock, unit, locked);
            self.contracts.test_break |= comparison.test_break;
            for d in comparison.diagnostics {
                changes.insert(d.function.clone(), true);
                branch_issues.insert(d.function.clone(), d);
            }
            for mut d in branch_issues.into_values() {
                d.crate_name = owner.into();
                d.owner_crate = owner.into();
                Self::push_diagnostic(&mut self.diagnostics, d);
            }
            for (name, rejected) in changes {
                let agents = origins.remove(&name).unwrap_or_else(|| {
                    [("agent_a", a), ("agent_b", b)]
                        .into_iter()
                        .filter_map(|(agent, source)| (source != base).then_some(agent))
                        .collect()
                });
                for agent in agents {
                    self.contracts.classify(
                        agent,
                        &format!("{owner}:{}", name.replace(' ', ":")),
                        rejected,
                        comparison.strengthened_invariants.contains(&name),
                    );
                }
            }
        }
        Ok(())
    }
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

    let mut inputs = [base_dir, a_dir, b_dir].map(|dir| {
        let mut files = FileSet::new();
        collect_workspace_files(dir, dir, &mut files).unwrap_or_else(|e| {
            emit_error(
                agent_fmt,
                "E_IO",
                None,
                Some(&dir.display().to_string()),
                None,
                None,
                None,
                &e.to_string(),
                None,
            );
            process::exit(4);
        });
        files
    });
    let rel_paths: BTreeSet<_> = inputs
        .iter()
        .flat_map(|files| files.keys().cloned())
        .collect();
    let mut merged_files = FileSet::new();
    let mut a_changed_files = Vec::new();
    let mut b_changed_files = Vec::new();
    let mut conflicts = Vec::new();
    let mut diagnostics = Vec::new();
    let mut conflict = |file: &str, symbol: Option<&str>| {
        let item = symbol.map_or_else(|| file.to_owned(), |name| format!("{file}:{name}"));
        diagnostics.push(
            crate::json::Issue {
                code: "E_MERGE_CONFLICT",
                file: Some(file),
                message: &format!("workspace parallel-merge conflict on: {item}"),
                ..Default::default()
            }
            .json(),
        );
        conflicts.push(item);
    };
    let mut changes = WorkspaceChanges::default();
    for rel in rel_paths {
        let rel_str = rel.to_string_lossy().replace('\\', "/");
        let mut versions = inputs.each_mut().map(|files| files.remove(&rel));
        let [base, a, b] = versions
            .each_ref()
            .map(|v| v.as_ref().map(|f| f.bytes.as_slice()));
        let manifest = rel.ends_with("Word.toml");
        let source = rel.extension().is_some_and(|ext| ext == "word");
        if a != base {
            a_changed_files.push(rel_str.clone());
        }
        if b != base {
            b_changed_files.push(rel_str.clone());
        }
        if a != base || b != base {
            if manifest {
                let agents = [("agent_a", a), ("agent_b", b)]
                    .into_iter()
                    .filter_map(|(agent, bytes)| (bytes != base).then_some(agent))
                    .collect();
                changes.manifests.insert(rel.clone(), agents);
            } else if source {
                let texts = [base, a, b].map(|bytes| {
                    bytes.map(|data| {
                        std::str::from_utf8(data)
                            .unwrap_or_else(|e| {
                                emit_error(
                                    agent_fmt,
                                    "E_IO",
                                    None,
                                    Some(&rel_str),
                                    None,
                                    None,
                                    None,
                                    &e.to_string(),
                                    None,
                                );
                                process::exit(4);
                            })
                            .to_owned()
                    })
                });
                changes.sources.insert(rel.clone(), texts);
            }
        }
        let in_base = base.is_some();
        let chosen = if a == b || b == base {
            versions[1].take()
        } else if a == base {
            versions[2].take()
        } else if source {
            let [old, Some(left), Some(right)] = &changes.sources[&rel] else {
                conflict(&rel_str, Some("<file>"));
                continue;
            };
            let result = three_way_merge_word_source(old.as_deref().unwrap_or(""), left, right);
            for symbol in result.conflicts {
                conflict(&rel_str, Some(&symbol));
            }
            versions[1].take().map(|mut file| {
                file.bytes = result.merged.into_bytes();
                file
            })
        } else {
            conflict(&rel_str, manifest.then_some("manifest"));
            continue;
        };
        if let Some(mut file) = chosen {
            file.in_base = in_base;
            merged_files.insert(rel, file);
        }
    }

    if !conflicts.is_empty() {
        changes.report_source_tests();
        let msg = format!(
            "workspace parallel-merge conflict on: {}",
            conflicts.join(", ")
        );
        if agent_fmt {
            println!(
                "{{\"ok\": false, \"status\": \"conflict\", \"diagnostics\": [{}], \"functions\": 0, \"cache_hits\": 0, \"fresh_queries\": 0, {}, {}, \"parallel_safe\": false, \"code\": \"E_MERGE_CONFLICT\", \"crate\": null, \"file\": null, \"line\": null, \"col\": null, \"fn\": null, \"message\": {}, \"conflicts\": {}, \"counterexample\": null, \"fix_hint\": \"resolve conflicting edits on the reported file:symbol pairs before re-running ws parallel-merge\"}}",
                diagnostics.join(", "),
                Trust::default().report_fields(&[]),
                changes.contracts.fields(true),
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
    } = match verify_and_publish(
        [base_dir, a_dir, b_dir],
        out_dir,
        &merged_files,
        options,
        &mut changes,
    ) {
        Ok(proof) => proof,
        Err(error) => process::exit(error.emit(out_dir, agent_fmt, &changes)),
    };
    let elapsed_us = t0.elapsed().as_micros();
    let contract_fields = changes.contracts.fields(agent_fmt);
    if agent_fmt {
        println!(
            "{{\"ok\": true, \"status\": \"merged_and_proven\", {contract_fields}, \"merged_verified\": true, \"output_dir\": {}, \"files_merged\": {}, \"crates_verified\": {}, \"functions_verified\": {total_fns}, \"functions\": {}, \"cache_hits\": {}, \"fresh_queries\": {}, \"targets_skipped\": {}, \"agent_a_files\": {}, \"agent_b_files\": {}, \"conflicts\": [], \"verify_us\": {}, \"elapsed_us\": {}, {}}}",
            json_str(&out_dir.display().to_string()),
            merged_files.len(),
            crates_verified,
            total_fns,
            changes.cache_hits,
            changes.fresh_queries,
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
    fn emit(self, out_dir: &Path, agent_fmt: bool, changes: &WorkspaceChanges) -> i32 {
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
                let weakened = diagnostics.iter().all(|d| d.code == "E_SPEC_WEAKENED");
                let status = if weakened {
                    "contract_weakened"
                } else {
                    "merge_verify_failed"
                };
                let code = if weakened {
                    r#""code": "E_SPEC_WEAKENED", "#
                } else {
                    ""
                };
                let fields = changes.contracts.fields(agent_fmt);
                if agent_fmt {
                    let diags: Vec<String> = diagnostics_json(diagnostics.iter());
                    println!(
                        r#"{{"ok": false, "status": "{status}", {code}"parallel_safe": false, "merged_verified": false, {fields}, "functions_verified": 0, "functions": 0, "cache_hits": 0, "fresh_queries": 0, {}, "output_dir": {}, "diagnostics": [{}]}}"#,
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

fn verify_and_publish(
    inputs: [&Path; 3],
    out_dir: &Path,
    files: &FileSet,
    options: MergeOptions,
    changes: &mut WorkspaceChanges,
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
    let targets = options.targets.unwrap_or(&fallback);
    let mut baseline_targets = BTreeSet::<&str>::new();
    let base_graph = if changes.manifests.is_empty() && !options.contracts.lock.tests {
        None
    } else {
        let root = load::std_root(inputs[0], options.std_dir).map_err(package_error)?;
        let base =
            load::workspace_graph(inputs[0], first, root.as_deref()).map_err(package_error)?;
        let mut issues = crate::ws::manifest_contracts(&base, &graph).map_err(package_error)?;
        for d in &mut issues {
            let agents = Path::new(&d.file)
                .strip_prefix(&graph.root_dir)
                .ok()
                .and_then(|path| changes.manifests.get(path))
                .or_else(|| changes.manifests.get(Path::new("Word.toml")));
            let key = format!("{}:{}", d.crate_name, d.function);
            for agent in agents.map_or(&["merged"][..], Vec::as_slice) {
                changes.contracts.record(agent, &key, true);
            }
            d.file = display(&d.file);
        }
        if !options.contracts.allow_weakening && !issues.is_empty() {
            changes.report_source_tests();
            return Err(MergeFailure::Diagnostics(issues));
        }
        if options.targets.is_some() {
            baseline_targets.extend(targets.iter().copied().filter(|target| {
                base.crates
                    .values()
                    .any(|spec| spec.supports_target(target))
            }));
        } else {
            baseline_targets.extend(base.crates.values().filter_map(|spec| {
                targets
                    .iter()
                    .copied()
                    .find(|target| spec.supports_target(target))
            }));
        }
        Some(base)
    };
    for &target in targets {
        if options.targets.is_none()
            && verified_crates.len() == graph.topo_order.len()
            && baseline_targets.is_empty()
        {
            break;
        }
        let check_baseline = baseline_targets.remove(target);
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
        }
        let verify = !to_verify.is_empty()
            && (options.targets.is_some()
                || to_verify.iter().any(|c| !verified_crates.contains(c)));
        if !verify && !check_baseline {
            continue;
        }
        let selected = if target == graph.target {
            graph.clone()
        } else {
            load::workspace_graph(staged.path(), target, std_root.as_deref())
                .map_err(package_error)?
        };
        let mut ws = ResolvedWorkspace::from_graph(selected).map_err(package_error)?;
        let baseline = match &base_graph {
            Some(base) if target == base.target => {
                Some(ResolvedWorkspace::from_graph(base.clone()).map_err(package_error)?)
            }
            Some(_) => Some(
                load::workspace(inputs[0], target, options.std_dir)
                    .map_err(package_error)?
                    .ws,
            ),
            None => None,
        };
        changes
            .check(baseline.as_ref(), &ws, files, options.contracts)
            .map_err(package_error)?;
        drop(baseline);
        if !verify {
            continue;
        }
        crate::ws::prepare_verification(&mut ws);
        let (layers, proof) = ProofLayers::prepare(
            &mut ws,
            &to_verify,
            options.use_cache.into(),
            std_root.as_deref().and_then(Path::to_str),
            &scheduler.proof,
        );
        let scheduler = scheduler.with_proof(&proof);
        let mut summary = layers
            .verify(&ws, &to_verify, target, &scheduler)
            .map_err(MergeFailure::Io)?;
        crate::ws::release_verification(&mut ws);
        if summary.is_ok() {
            summary
                .verify_binaries(&ws, target, &scheduler, &layers, None)
                .map_err(package_error)?;
        }
        total_verify_us += summary.total_verify_us;
        trust = trust.union(Trust::of_workspace(&ws, &to_verify, std_root.as_deref()));
        uninstantiated.extend(summary.unverified_generics());
        for r in summary.results {
            verified_crates.insert(r.crate_name);
            total_fns += r.functions_verified;
            changes.cache_hits += r.cache_hits;
            changes.fresh_queries += r.fresh_queries;
            all_diagnostics.extend(r.diagnostics);
        }
    }

    if changes.contracts.test_break
        || !options.contracts.allow_weakening && !changes.contracts.breaks.is_empty()
    {
        all_diagnostics.append(&mut changes.diagnostics);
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
    let trust = trust
        .with_unverified(&uninstantiated)
        .relocate_calls(staged.path(), out_dir);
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
