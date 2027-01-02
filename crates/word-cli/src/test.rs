mod harness;

use std::borrow::Cow;
use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::process;
use std::time::{Duration, Instant};

use word_ir_lower::OptLevel;
use word_pkg::ManifestFile;
use word_verify::{Diagnostic, ProofOptions};

use crate::json::{
    diagnostics_json, emit_error, emit_human_diag, json_opt_str, json_str, json_str_array,
    wants_agent_format, Issue,
};
use crate::link::{check_linked, host_target, take_std_flag, LinkError};
use crate::trust::Trust;
use crate::{load, load_program_with_imports, single, ws, LoadError};
pub(crate) use harness::DISPATCH;
use harness::{Inputs, Suite};

pub const USAGE: &str =
    "<file.word|dir> [--filter=<substr>] [--timeout=<secs>] [--target=<host>] [--release] [--std=DIR] [--no-user-cache|--no-cache] [--solver=z3] [--runtime-checks] [--format=agent|human]";

struct Options<'a> {
    cache_mode: single::CacheMode,
    proof: ProofOptions,
    target: &'static str,
    std: Option<&'a Path>,
    filter: Option<&'a str>,
    timeout: Duration,
    opt: OptLevel,
}

pub(crate) fn verify_roots(
    workspace: &word_pkg::ResolvedWorkspace,
    name: &str,
    scheduler: &crate::scheduler::Scheduler,
    layers: &ws::ProofLayers,
) -> std::result::Result<usize, LinkError> {
    let target = &workspace.graph.target;
    let unit = &workspace.crates[name];
    let prefix = format!("{}__", unit.ident);
    let tests: Vec<_> = unit
        .resolved_program
        .functions
        .iter()
        .filter(|f| harness::test_name(f, &prefix).is_some())
        .collect();
    if tests.is_empty() {
        return Ok(0);
    }
    let mut linked = workspace
        .linked_program(name, target)
        .map_err(LinkError::Pkg)?;
    if tests.iter().all(|f| f.requires.is_empty()) {
        let suite = Suite::discover(
            &unit.resolved_program,
            &workspace.source_map,
            &prefix,
            "",
            |_| true,
        )
        .map_err(|message| {
            LinkError::Pkg(word_pkg::PkgError::new(
                word_pkg::PkgErrorCode::ParseError,
                message,
            ))
        })?;
        if let Some(suite) = suite {
            suite.attach(&mut linked);
        }
    } else {
        let roots: Vec<_> = tests.iter().map(|f| f.name.as_str()).collect();
        word_pkg::eliminate_dead_code(&mut linked, &roots);
    }
    let (_, report) = check_linked(workspace, linked, name, target, scheduler, layers)?;
    Ok(report.fresh_queries)
}

pub fn command(args: &[String]) {
    let start = Instant::now();
    let agent = wants_agent_format(args, false);
    let usage = |message: &str| -> ! {
        emit_error(
            agent,
            "E_CLI_USAGE",
            None,
            None,
            None,
            None,
            None,
            message,
            Some(&format!("wordc test {USAGE}")),
        );
        process::exit(2)
    };
    let (args, std) = take_std_flag(args);
    let (args, requested) = crate::link::take_target_flag(&args, agent);
    let mut path = None;
    let mut filter = None;
    let mut timeout = Duration::from_secs(60);
    let mut opt = OptLevel::Fast;
    let mut cache_mode = crate::single::CacheMode::All;
    let mut proof = ProofOptions::default();
    let mut args = args.iter();
    while let Some(arg) = args.next() {
        match arg.as_str() {
            value if crate::trust::proof_flag(value, &mut proof) => (),
            "--release" => opt = OptLevel::Release,
            value if cache_mode.flag(value) => (),
            "--format=agent" | "--json" | "--format=human" => (),
            "--format" if matches!(args.next().map(String::as_str), Some("agent" | "human")) => (),
            value if value.starts_with("--filter=") => filter = value.strip_prefix("--filter="),
            value if value.starts_with("--timeout=") => {
                let secs = &value["--timeout=".len()..];
                let Ok(seconds) = secs.parse::<std::num::NonZeroU64>() else {
                    usage("--timeout must be a positive integer in seconds")
                };
                timeout = Duration::from_secs(seconds.get());
            }
            value if !value.starts_with('-') && path.is_none() => path = Some(Path::new(value)),
            _ => usage(&format!("unexpected argument '{arg}'")),
        }
    }
    let Some(path) = path else {
        usage("missing test file or directory")
    };
    let Some(target) = host_target() else {
        usage("native tests are unsupported on this host")
    };
    if requested != target {
        usage("native tests require the host target");
    }
    let options = Options {
        cache_mode,
        proof,
        target,
        filter,
        timeout,
        opt,
        std: std.as_deref(),
    };
    let mut report = Report::default();
    if let Err(e) = options.run(path, &mut report) {
        report.errors.push(format!("{}: {e}", path.display()));
    }
    if let Some(filter) = filter {
        if report.tests.is_empty() && report.errors.is_empty() && report.diagnostics.is_empty() {
            report
                .errors
                .push(format!("no tests matched --filter={filter}"));
        }
    }
    report.trust = report
        .trust
        .with_proof(&options.proof, report.runtime_checks);
    let save = Instant::now();
    if let Some(receipt) = report.receipt.take() {
        receipt.save(&report);
    }
    report.times.cache += save.elapsed();
    report.times.total = start.elapsed();
    process::exit(report.print(agent, &options.proof));
}

type Result<T> = std::result::Result<T, String>;

fn project_root(path: &Path, report: &mut Report) -> Result<Option<PathBuf>> {
    let mut package = None;
    for dir in path.ancestors().skip(usize::from(path.is_file())) {
        let manifest = dir.join("Word.toml");
        match fs::symlink_metadata(&manifest) {
            Ok(_) => {
                let parsed =
                    ManifestFile::load(&manifest).map_err(|e| report.package(&e.into()))?;
                if parsed.workspace.is_some() {
                    return Ok(Some(dir.to_owned()));
                }
                package.get_or_insert_with(|| dir.to_owned());
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => (),
            Err(e) => return Err(e.to_string()),
        }
    }
    Ok(package)
}

fn directory_entries(dir: &Path) -> Result<BTreeSet<PathBuf>> {
    let mut entries = BTreeSet::new();
    for entry in fs::read_dir(dir).map_err(|e| e.to_string())? {
        let entry = entry.map_err(|e| e.to_string())?;
        let kind = entry.file_type().map_err(|e| e.to_string())?;
        if kind.is_dir()
            && !matches!(
                entry.file_name().to_str(),
                Some("target" | ".git" | ".wordcache")
            )
            || kind.is_file() && entry.path().extension().is_some_and(|x| x == "word")
        {
            entries.insert(entry.path());
        }
    }
    Ok(entries)
}

impl Options<'_> {
    fn run(&self, path: &Path, report: &mut Report) -> Result<()> {
        if path.is_symlink() {
            return Err("test input must not be a symlink".into());
        }
        let path = path.canonicalize().map_err(|e| e.to_string())?;
        if !path.is_dir() && !(path.is_file() && path.extension().is_some_and(|x| x == "word")) {
            return Err("expected a regular .word file or directory".into());
        }
        let start = Instant::now();
        let project = project_root(&path, report)?;
        if let Some(receipt) = harness::Receipt::open(&path, project.as_deref(), self) {
            if receipt.replay(self, report).is_some() {
                report.times.cache += start.elapsed().saturating_sub(report.times.exec);
                return Ok(());
            }
            report.receipt = Some(receipt);
        }
        report.times.cache += start.elapsed();
        match project {
            Some(root) => self.project(&root, &path, report),
            None if path.is_dir() => self.directory(&path, report),
            None => self.file(&path, report),
        }
    }

    fn directory(&self, dir: &Path, report: &mut Report) -> Result<()> {
        for path in directory_entries(dir)? {
            let result = if path.is_file() {
                self.file(&path, report)
            } else {
                match fs::symlink_metadata(path.join("Word.toml")) {
                    Ok(_) => self.project(&path, &path, report),
                    Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                        self.directory(&path, report)
                    }
                    Err(e) => Err(e.to_string()),
                }
            };
            if let Err(e) = result {
                report.errors.push(format!("{}: {e}", path.display()));
            }
        }
        Ok(())
    }

    fn project(&self, root: &Path, path: &Path, report: &mut Report) -> Result<()> {
        let loaded =
            load::workspace(root, self.target, self.std).map_err(|e| report.package(&e))?;
        self.workspace(loaded, path, report)
    }

    fn file(&self, path: &Path, report: &mut Report) -> Result<()> {
        let file = path.to_str().ok_or("non-UTF-8 source path")?;
        let start = Instant::now();
        if let Some(loaded) =
            load::single_file(file, self.target, self.std).map_err(|e| report.package(&e))?
        {
            return self.workspace(loaded, path, report);
        }
        let (mut program, map) =
            load_program_with_imports(file).map_err(|e| report.load_error(e))?;
        report.observe(&map, true);
        let suite = Suite::discover(&program, &map, "", self.filter.unwrap_or_default(), |id| {
            id == 0
        })?;
        if let Some(suite) = &suite {
            program.functions.push(suite.dispatch.clone());
        }
        let req = single::Request {
            proof: self.proof.clone(),
            file,
            target: self.target,
            std_dir: self.std,
            cache_mode: self.cache_mode,
            jobs: crate::ws::default_jobs(),
            artifact: if suite.is_some() {
                crate::pipeline::ArtifactKind::TestHarness
            } else {
                crate::pipeline::ArtifactKind::CheckOnly
            },
        };
        let checked = match single::check_plain(&req, program, map, start) {
            Ok(checked) => checked,
            Err(single::Failure::Load(e)) => return Err(report.load_error(e)),
            Err(single::Failure::Rejected {
                diagnostics,
                trust,
                unverified,
                ..
            }) => {
                report.trust = report.trust.union(*trust);
                report.unverified.extend(unverified);
                report.diagnostics.extend(diagnostics);
                return Ok(());
            }
        };
        report.proofs.record(
            checked.report.total_functions,
            checked.report.cached_hits,
            checked.report.fresh_queries,
        );
        report.trust = report.trust.union(checked.trust);
        report.runtime_checks += checked.unit.runtime_checks.len();
        report.unverified.extend(checked.unverified);
        if let Some(suite) = suite {
            let inputs = Inputs {
                sources: &checked.source_map,
                workspace: None,
                warm: checked.report.cached_hits == checked.report.total_functions,
            };
            suite.run(&checked.unit, self, report, inputs)?;
        }
        Ok(())
    }

    fn workspace(
        &self,
        loaded: load::LoadedWorkspace,
        path: &Path,
        report: &mut Report,
    ) -> Result<()> {
        let load::LoadedWorkspace {
            ws: mut workspace,
            std_used,
        } = loaded;
        report.observe(&workspace.source_map, false);
        let mut suites = Vec::new();
        let mut selected = BTreeSet::new();
        for (name, krate) in &workspace.crates {
            let mut files = BTreeSet::new();
            for (id, file) in &krate.source_files {
                let file = file.canonicalize().map_err(|e| e.to_string())?;
                if file.starts_with(path) {
                    files.insert(*id);
                }
            }
            if files.is_empty() || !workspace.graph.crate_supports_target(name, self.target) {
                continue;
            }
            let deps = workspace
                .graph
                .transitive_closure(name)
                .map_err(|e| report.package(&e.into()))?;
            if let Some(dep) = deps
                .iter()
                .find(|d| !workspace.graph.crate_supports_target(d, self.target))
            {
                return Err(format!("crate '{dep}' does not support {}", self.target));
            }
            selected.extend(deps.iter().cloned());
            let prefix = format!("{}__", krate.ident);
            if let Some(suite) = Suite::discover(
                &krate.own_program,
                &workspace.source_map,
                &prefix,
                self.filter.unwrap_or_default(),
                |id| files.contains(&id),
            )? {
                suites.push((name.clone(), deps, suite));
            }
        }
        if selected.is_empty() {
            return Err(format!("no project sources selected for {}", self.target));
        }
        let order: Vec<_> = workspace
            .graph
            .topo_order
            .iter()
            .filter(|k| selected.contains(*k))
            .cloned()
            .collect();
        ws::prepare_verification(&mut workspace);
        let (layers, proof) = ws::ProofLayers::prepare(
            &mut workspace,
            &order,
            self.cache_mode,
            std_used.as_deref(),
            &self.proof,
        );
        let scheduler = crate::scheduler::Scheduler::new(ws::default_jobs()).with_proof(&proof);
        let mut summary = layers.verify(&workspace, &order, self.target, &scheduler)?;
        ws::release_verification(&mut workspace);
        for result in &summary.results {
            report.proofs.record(
                result.functions_verified,
                result.cache_hits,
                result.fresh_queries,
            );
        }
        let mut rejected = BTreeSet::new();
        summary.results.retain_mut(|result| {
            if result.diagnostics.is_empty() {
                return true;
            }
            rejected.insert(result.crate_name.clone());
            report.diagnostics.append(&mut result.diagnostics);
            false
        });
        let verified = summary.results.iter().map(|result| &result.crate_name);
        let unverified = summary.unverified_generics();
        report.trust = report.trust.union(
            Trust::of_workspace(&workspace, verified, std_used.as_deref().map(Path::new))
                .with_unverified(&unverified)
                .with_check_origins(&summary.results)
                .with_crate_checks(summary.results.iter().map(|r| r.runtime_checks).sum()),
        );
        for result in &summary.results {
            report.trust = std::mem::take(&mut report.trust).with_warnings(&result.warnings);
        }
        report.unverified.extend(unverified);
        for (name, deps, suite) in suites {
            if deps.iter().any(|dep| rejected.contains(dep)) {
                continue;
            }
            let mut linked = workspace
                .linked_program(&name, self.target)
                .map_err(|e| report.package(&e))?;
            suite.attach(&mut linked);
            let mut warm = summary
                .results
                .iter()
                .all(|r| !deps.contains(&r.crate_name) || r.cache_hits == r.functions_verified);
            let unit =
                match check_linked(&workspace, linked, &name, self.target, &scheduler, &layers)
                    .and_then(|(unit, linked_report)| {
                        warm &= linked_report.cached_hits == linked_report.total_functions;
                        report.proofs.record(
                            linked_report.total_functions,
                            linked_report.cached_hits,
                            linked_report.fresh_queries,
                        );
                        unit.select(
                            crate::pipeline::ArtifactKind::TestHarness,
                            &workspace.source_map,
                        )
                        .map_err(LinkError::Rejected)
                    }) {
                    Ok(unit) => unit,
                    Err(LinkError::Rejected(diagnostics)) => {
                        report.diagnostics.extend(diagnostics);
                        continue;
                    }
                    Err(LinkError::Pkg(e)) => return Err(report.package(&e)),
                };
            report.runtime_checks += unit.runtime_checks.len();
            let inputs = Inputs {
                sources: &workspace.source_map,
                workspace: Some((&workspace, &name, std_used.as_deref())),
                warm,
            };
            if let Err(e) = suite.run(&unit, self, report, inputs) {
                report
                    .errors
                    .push(format!("{}::{name}: {e}", path.display()));
            }
        }
        Ok(())
    }
}

#[derive(Default)]
struct Captured {
    bytes: Vec<u8>,
    truncated: bool,
}

impl Captured {
    fn text(&self) -> Cow<'_, str> {
        String::from_utf8_lossy(&self.bytes)
    }
}

struct Outcome {
    source: String,
    name: String,
    duration_us: u128,
    stdout: Captured,
    stderr: Captured,
    error: Option<String>,
}

#[derive(Default)]
struct Timings {
    cache: Duration,
    build: Duration,
    exec: Duration,
    total: Duration,
}

impl Timings {
    fn json(&self, replayed: bool) -> String {
        let other = self
            .total
            .saturating_sub(self.cache + self.build + self.exec);
        let verify = if replayed { Duration::ZERO } else { other };
        let cache = if replayed {
            self.cache + other
        } else {
            self.cache
        };
        let ms = |duration: Duration| duration.as_micros() as f64 / 1000.0;
        format!(
            r#"{{"cache": {}, "verify": {}, "build": {}, "exec": {}, "total": {}}}"#,
            ms(cache),
            ms(verify),
            ms(self.build),
            ms(self.exec),
            ms(self.total)
        )
    }
}

#[derive(Default)]
struct Report {
    receipt: Option<harness::Receipt>,
    replayed: Option<(String, String)>,
    times: Timings,
    binary_miss: bool,
    stale_receipt: bool,
    proofs: harness::ProofCounts,
    trust: Trust,
    runtime_checks: usize,
    unverified: Vec<String>,
    tests: Vec<Outcome>,
    captured_bytes: usize,
    diagnostics: Vec<Diagnostic>,
    issues: Vec<String>,
    errors: Vec<String>,
}

impl Report {
    fn observe(&mut self, sources: &word_ast::SourceMap, plain: bool) {
        let start = Instant::now();
        if self
            .receipt
            .as_mut()
            .is_some_and(|r| r.observe(sources, plain).is_none())
        {
            self.receipt = None;
        }
        self.times.cache += start.elapsed();
    }

    fn package(&mut self, error: &word_pkg::PkgError) -> String {
        if error.code == word_pkg::PkgErrorCode::UnresolvedSymbol
            && error.message.contains(": E_TYPE_MISMATCH: tuple arity ")
        {
            let mut issue = Issue::package(error);
            issue.code = "E_TYPE_MISMATCH";
            issue.fix_hint = Some("match the number of elements in the declared tuple or variant");
            self.issues.push(issue.json());
            return error.message.clone();
        }
        self.issues.push(Issue::package(error).json());
        error.to_string()
    }

    fn load_error(&mut self, error: LoadError) -> String {
        self.issues.push(Issue::load(&error).json());
        match error {
            LoadError::Io { message, .. } => message,
            LoadError::Parse { file, issue } => format!("[E_PARSE] {file}: {}", issue.message),
            LoadError::Pkg(e) => e.to_string(),
        }
    }

    fn print(&self, agent: bool, proof: &ProofOptions) -> i32 {
        let failed = self
            .tests
            .iter()
            .filter(|test| test.error.is_some())
            .count();
        let passed = self.tests.len() - failed;
        let rejected = !self.diagnostics.is_empty() || !self.errors.is_empty();
        let ok = failed == 0 && !rejected;
        if agent {
            let diagnostics: Vec<_> = diagnostics_json(&self.diagnostics)
                .into_iter()
                .chain(self.issues.iter().cloned())
                .collect();
            let status = if rejected {
                "rejected"
            } else if ok {
                "passed"
            } else {
                "failed"
            };
            print!(
                r#"{{"ok": {ok}, "status": "{status}", "passed": {passed}, "failed": {failed}, "tests": ["#
            );
            for (i, test) in self.tests.iter().enumerate() {
                let separator = if i == 0 { "" } else { ", " };
                let status = if test.error.is_none() {
                    "passed"
                } else {
                    "failed"
                };
                print!(
                    r#"{separator}{{"source": {}, "name": {}, "status": "{status}", "duration_us": {}, "stdout": {}, "stderr": {}, "stdout_truncated": {}, "stderr_truncated": {}, "error": {}}}"#,
                    json_str(&test.source),
                    json_str(&test.name),
                    test.duration_us,
                    json_str(&test.stdout.text()),
                    json_str(&test.stderr.text()),
                    test.stdout.truncated,
                    test.stderr.truncated,
                    json_opt_str(test.error.as_deref())
                );
            }
            let (fresh, other) = self.proofs.queries();
            let additional = if other == 0 {
                String::new()
            } else {
                format!(r#""other_queries": {other}, "#)
            };
            println!(
                r#"], "functions": {}, "cache_hits": {}, "fresh_queries": {fresh}, {additional}"binary_cache_hit": {}, "timings_ms": {}, "diagnostics": [{}], "errors": {}, {}{}}}"#,
                self.proofs.functions,
                self.proofs.hits,
                !self.binary_miss && !self.tests.is_empty(),
                self.times.json(self.replayed.is_some()),
                diagnostics.join(", "),
                json_str_array(self.errors.iter().map(String::as_str)),
                crate::trust::solver_stats_field(proof),
                self.replayed.as_ref().map_or_else(
                    || self.trust.report_fields(&self.unverified),
                    |(fields, _)| fields.clone()
                )
            );
        } else {
            if !rejected {
                if let Some((_, proven)) = &self.replayed {
                    if !proof.is_default() {
                        eprintln!("[wordc] {proven}");
                    }
                } else {
                    self.trust.print_proof(proof, agent);
                }
            }
            for test in &self.tests {
                let status = if test.error.is_none() { "PASS" } else { "FAIL" };
                println!(
                    "{status} {}::{} ({}µs)",
                    test.source, test.name, test.duration_us
                );
                if !test.stdout.bytes.is_empty() {
                    println!("{}", test.stdout.text().trim_end_matches('\n'));
                }
                if !test.stderr.bytes.is_empty() {
                    eprintln!("{}", test.stderr.text().trim_end_matches('\n'));
                }
                for (label, stream) in [("stdout", &test.stdout), ("stderr", &test.stderr)] {
                    if stream.truncated {
                        eprintln!("{}: {label} truncated", test.name);
                    }
                }
                if let Some(error) = &test.error {
                    eprintln!("{}: {error}", test.name);
                }
            }
            for d in &self.diagnostics {
                emit_human_diag(d);
            }
            for error in &self.errors {
                eprintln!("error: {error}");
            }
            if !self.diagnostics.is_empty() {
                println!("Verification failed");
            } else if !self.errors.is_empty() {
                println!("Test run rejected");
            }
            if !rejected || !self.tests.is_empty() {
                println!("{passed} passed, {failed} failed");
            }
        }
        if self
            .diagnostics
            .iter()
            .any(|d| d.code == "E_CAP_BUDGET_EXCEEDED")
        {
            3
        } else {
            i32::from(!ok)
        }
    }
}
