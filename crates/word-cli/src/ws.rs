mod receipt;

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
#[cfg(unix)]
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process;
use std::time::Instant;

use word_ast::ast;
use word_codegen::{
    aarch64, c_header,
    macho64::{self, ApplePlatform},
    pe64,
    wasm::CodegenWasm,
    x64::CodegenX64,
    Artifact,
};
use word_hash::{contract_hash, record::ProofSource, sha256_hex, CrateProofCache};
use word_manifest::manifest::{CrateKind, TARGET_NAMES};
use word_pkg::resolve::ResolvedWorkspace;
use word_pkg::{ManifestFile, PkgError, PkgErrorCode, WorkspaceGraph};
use word_verify::{CrateCapPolicy, Diagnostic, Verifier};

use crate::audit;
use crate::fix::spec_lock;
use crate::json::{
    diagnostics_json, emit_error, emit_human_diag, emit_pkg_error, generic_suffix, json_opt_str,
    json_str, json_str_array, ownership_prefix, wants_agent_format,
};
use crate::link::{
    check_system_linker, link_debug_executable_with_flags, link_executable_with_flags,
    linked_target_program, take_link_flags, take_linker_flag, take_std_flag, take_target_flag,
    LinkError, LinkFlags, Linker, LINK_HINT, OBJ_WORKFLOW_HINT,
};
use crate::load::{self, LoadedWorkspace};
use crate::merge;
use crate::pipeline::{self, ArtifactKind, CheckedUnit};
use crate::run;
use crate::scheduler::{Phase, Scheduler};
use crate::single::{dependencies, CacheMode};
use crate::trust::{TrapSites, Trust};

pub fn target_list() -> String {
    TARGET_NAMES.join(", ")
}

pub fn is_valid_target(target: &str) -> bool {
    TARGET_NAMES.contains(&target)
}

pub fn is_elf_exec_target(target: &str) -> bool {
    matches!(target, "linux-x64" | "linux-arm64" | "android-arm64")
}

pub fn is_apple_object_target(target: &str) -> bool {
    matches!(target, "macos-arm64" | "ios-arm64")
}

pub fn lower_unit(
    unit: &CheckedUnit,
    opt: word_ir_lower::OptLevel,
) -> Result<(word_ir::IrModule, word_ir_lower::CacheStats), String> {
    lower_with_lines(unit, opt, false)
}

fn lower_with_lines(
    unit: &CheckedUnit,
    opt: word_ir_lower::OptLevel,
    track_lines: bool,
) -> Result<(word_ir::IrModule, word_ir_lower::CacheStats), String> {
    unit.emit(
        word_ir_lower::LowerOptions {
            keep_pub_exports: unit.kind.keep_public(),
        },
        opt,
        track_lines,
    )
}

pub fn compile_module_bytes(
    unit: &CheckedUnit,
    module: &word_ir::IrModule,
) -> Result<Vec<u8>, String> {
    let target = unit.target();
    match target {
        "linux-x64" => CodegenX64::compile_ir_to_elf_bytes(module),
        "baremetal-x64" => {
            CodegenX64::compile_ir_to_baremetal_bytes_for_program(module, unit.program())
        }
        "wasm32" => CodegenWasm::compile_ir_to_wasm_bytes(module),
        "windows-x64" => pe64::compile_ir_to_pe64_bytes(module),
        "linux-arm64" | "android-arm64" => aarch64::compile_ir_to_elf_arm64_bytes(module),
        "macos-arm64" => macho64::compile_ir_to_macho_arm64_bytes(module, ApplePlatform::MacOS),
        "ios-arm64" => macho64::compile_ir_to_macho_arm64_bytes(module, ApplePlatform::IOS),
        other => Err(format!("unknown target '{}'", other)),
    }
}

pub fn write_sibling_c_header(
    out_path: &Path,
    unit: &CheckedUnit,
    stem: &str,
) -> Result<(), String> {
    write_header(out_path, c_header_source(unit, stem))
}

fn c_header_source(unit: &CheckedUnit, stem: &str) -> String {
    let guard: String = stem
        .chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() {
                c.to_ascii_uppercase()
            } else {
                '_'
            }
        })
        .collect();
    c_header::generate_c_header_for(
        unit.program(),
        &format!("WORD_{}_H", guard),
        &unit.roots.expose,
        &unit.roots.abi_types,
    )
}

fn write_header(out_path: &Path, header_src: String) -> Result<(), String> {
    let mut header_path = out_path.to_path_buf();
    header_path.set_extension("h");
    if header_path == out_path {
        let mut os = out_path.as_os_str().to_os_string();
        os.push(".h");
        header_path = PathBuf::from(os);
    }
    fs::write(&header_path, header_src).map_err(|e| {
        format!(
            "failed to write C ABI header '{}': {}",
            header_path.display(),
            e
        )
    })
}

pub fn default_jobs() -> usize {
    std::thread::available_parallelism()
        .map(|n| n.get().min(2))
        .unwrap_or(1)
}

#[derive(Debug, Clone, Default)]
pub struct CrateVerifyResult {
    pub runtime_checks: usize,
    pub crate_name: String,
    pub abi_hash: String,
    pub functions_verified: usize,
    pub cache_hits: usize,
    pub fresh_queries: usize,
    pub proven_obligations: usize,
    pub eliminated_bounds_checks: usize,
    pub eliminated_div_checks: usize,
    pub verify_us: u128,
    pub diagnostics: Vec<Diagnostic>,
    pub warnings: Vec<Diagnostic>,
    pub templates: BTreeSet<String>,
    pub instantiated: BTreeSet<String>,
    pub checked: BTreeSet<String>,
    pub instances: BTreeSet<String>,
}

#[derive(Debug, Clone)]
pub struct WorkspaceVerifySummary {
    pub results: Vec<CrateVerifyResult>,
    pub total_verify_us: u128,
}

impl WorkspaceVerifySummary {
    pub(crate) fn verify_binaries(
        &mut self,
        ws: &ResolvedWorkspace,
        target: &str,
        scheduler: &Scheduler,
        layers: &ProofLayers,
        filter: Option<&str>,
    ) -> Result<Option<TrapSites>, PkgError> {
        let start = Instant::now();
        let requested = filter.and_then(|name| ws.graph.resolve_crate_name(name));
        let mut sites = Vec::new();
        for result in &mut self.results {
            let name = &result.crate_name;
            if requested.is_some_and(|bin| bin != name) {
                continue;
            }
            #[cfg(unix)]
            if !layers.is_library(name) {
                match crate::test::verify_roots(ws, name, scheduler, layers) {
                    Ok(fresh) => result.fresh_queries += fresh,
                    Err(LinkError::Rejected(diagnostics)) => result.diagnostics.extend(diagnostics),
                    Err(LinkError::Pkg(e)) => return Err(e),
                }
            }
            if ws.crates[name].kind != CrateKind::Bin {
                sites.push(None);
                continue;
            }
            let kind = ArtifactKind::build(target, false);
            match linked_target_program(ws, name, target, kind, scheduler, layers) {
                Ok((unit, stats)) => {
                    result.fresh_queries += stats.fresh_queries;
                    sites.push(TrapSites::for_unit(&unit));
                }
                Err(LinkError::Rejected(diagnostics)) => result.diagnostics.extend(diagnostics),
                Err(LinkError::Pkg(e)) => return Err(e),
            }
        }
        self.total_verify_us += start.elapsed().as_micros();
        Ok(TrapSites::combine(sites.into_iter()))
    }

    fn trust(&self, ws: &ResolvedWorkspace, std_used: Option<&str>) -> Trust {
        let trust = Trust::of_workspace(
            ws,
            self.results.iter().map(|r| &r.crate_name),
            std_used.map(Path::new),
        )
        .with_check_origins(&self.results);
        self.add_warnings(trust)
    }

    fn add_warnings(&self, mut trust: Trust) -> Trust {
        for r in &self.results {
            trust = trust.with_warnings(&r.warnings);
        }
        trust
    }

    pub(crate) fn rejection_fields(
        &self,
        ws: &ResolvedWorkspace,
        std_used: Option<&str>,
        proof: &word_verify::ProofOptions,
    ) -> String {
        let unverified = self.unverified_generics();
        self.trust(ws, std_used)
            .with_unverified(&unverified)
            .with_proof(proof, self.results.iter().map(|r| r.runtime_checks).sum())
            .report_fields(&unverified)
    }

    pub fn is_ok(&self) -> bool {
        self.results.iter().all(|r| r.diagnostics.is_empty())
    }

    pub fn has_cap_violation(&self) -> bool {
        self.results
            .iter()
            .flat_map(|r| r.diagnostics.iter())
            .any(|d| d.code == "E_CAP_BUDGET_EXCEEDED")
    }

    pub fn failure_exit_code(&self) -> i32 {
        if self.has_cap_violation() {
            3
        } else {
            1
        }
    }

    pub fn total_functions(&self) -> usize {
        self.results.iter().map(|r| r.functions_verified).sum()
    }

    pub fn total_cache_hits(&self) -> usize {
        self.results.iter().map(|r| r.cache_hits).sum()
    }

    pub fn unverified_generics(&self) -> Vec<String> {
        let instantiated: BTreeSet<&String> =
            self.results.iter().flat_map(|r| &r.instantiated).collect();
        let templates: BTreeSet<&String> = self.results.iter().flat_map(|r| &r.templates).collect();
        templates
            .difference(&instantiated)
            .map(|t| (*t).clone())
            .collect()
    }

    pub fn total_eliminated_bounds(&self) -> usize {
        self.results
            .iter()
            .map(|r| r.eliminated_bounds_checks)
            .sum()
    }
}

pub fn dispatch_ws(args: &[String]) {
    let agent_fmt = wants_agent_format(args, false);
    if args.is_empty() {
        emit_error(
            agent_fmt,
            "E_CLI_USAGE",
            None,
            None,
            None,
            None,
            None,
            "missing workspace subcommand (expected: verify, build, run, inspect, audit, parallel-merge)",
            Some("run `wordc ws verify`, `wordc ws build`, `wordc ws inspect`, `wordc ws audit`, or `wordc ws parallel-merge`"),
        );
        process::exit(2);
    }

    let sub = args[0].as_str();
    let rest = load::take_kit_flags(&args[1..]).unwrap_or_else(|message| {
        emit_error(
            agent_fmt,
            "E_CLI_USAGE",
            None,
            None,
            None,
            None,
            None,
            &message,
            Some("pass `--pal=DIR` or `--ui=DIR`"),
        );
        process::exit(2);
    });
    let rest = rest.as_slice();
    if crate::wants_help(rest) {
        if let Some((_, usage)) = COMMANDS.iter().find(|(name, _)| *name == sub) {
            println!("Usage: {usage}");
            if matches!(sub, "audit" | "verify" | "build" | "run") {
                println!("{}", CacheMode::HELP);
            }
            match sub {
                "audit" => println!("{AUDIT_HELP}"),
                "verify" => println!("Proof options: --solver=z3 --runtime-checks\nSeeding writes strict proofs to <std_root>/.wordcache and ignores WORD_CACHE_DIR."),
                "parallel-merge" => println!("Defaults to the host with fallback for unsupported crates. Use --target=all to check every supported target."),
                _ => (),
            }
            return;
        }
    }
    match sub {
        "verify" => cmd_ws_verify(rest),
        "run" => run::cmd_ws_run(rest),
        "build" => cmd_ws_build(rest),
        "inspect" => cmd_ws_inspect(rest),
        "audit" => cmd_ws_audit(rest),
        "parallel-merge" => cmd_ws_parallel_merge(rest),
        "-h" | "--help" => {
            print!("{}", ws_usage());
            process::exit(0);
        }
        other => {
            emit_error(
                agent_fmt,
                "E_CLI_USAGE",
                None,
                None,
                None,
                None,
                None,
                &format!("unknown workspace subcommand '{}'", other),
                Some("supported workspace subcommands: verify, build, run, inspect, audit, parallel-merge"),
            );
            process::exit(2);
        }
    }
}

pub const AUDIT_HELP: &str =
    "--verify checks workspace proofs before auditing capabilities and trust.";

const COMMANDS: &[(&str, &str)] = &[
    ("verify", "wordc ws verify [dir] [--spec-lock=<base_dir> [--lock-tests]] [--allow-contract-weakening] [--allow-safe-effects] [--deny-warnings] [--crate=<name>] [--target=<t>] [--std=DIR] [--jobs=N] [--format=agent|human] [--no-user-cache|--no-cache]\n       wordc ws verify --seed-std-cache std/word-std [--target=<t>] [--jobs=N] [--format=agent|human]"),
    ("build", "wordc ws build [dir] [--crate=<name>] [--release] [--target=<t1,t2,...>] [-o <out_or_dir>] [--linker=system|none] [--link-lib=<name>] [--link-search=<dir>] [--debug] [--size-report] [--std=DIR] [--jobs=N] [--format=agent|human] [--no-user-cache|--no-cache]"),
    ("run", "wordc ws run [dir] --crate=<bin> [--std=DIR] [--jobs=N] [--no-user-cache|--no-cache] [-- args]"),
    ("inspect", "wordc ws inspect [dir] [--compact] [--target=<t>] [--std=DIR] [--format=agent|human]"),
    ("audit", "wordc ws audit [dir] [--verify] [--target=<t>] [--std=DIR] [--format=agent|human] [--no-user-cache|--no-cache]"),
    ("parallel-merge", MERGE_USAGE),
];

pub fn ws_usage() -> String {
    let mut text = format!("WORD v{} Workspace Commands\n", env!("CARGO_PKG_VERSION"));
    for (_, usage) in COMMANDS {
        text.push_str(&format!("  {usage}\n"));
    }
    text.push_str(CacheMode::HELP);
    text.push('\n');
    text.push_str(
        "  Kit directories: --std=DIR (WORD_STD), --pal=DIR (WORD_PAL), --ui=DIR (WORD_UI)\n",
    );
    text.push_str(&format!("  Targets: {}\n", target_list()));
    text
}

pub fn parse_jobs(raw: &str, agent_fmt: bool) -> usize {
    match raw.parse::<usize>() {
        Ok(n) if n >= 1 => n,
        _ => {
            emit_error(
                agent_fmt,
                "E_CLI_USAGE",
                None,
                None,
                None,
                None,
                None,
                &format!(
                    "invalid --jobs value '{}' (expected positive integer >= 1)",
                    raw
                ),
                Some("pass `--jobs=1` or a positive integer such as `--jobs=4`"),
            );
            process::exit(2);
        }
    }
}

fn load_or_exit(
    dir: &Path,
    target: &str,
    std_dir: Option<&Path>,
    agent_fmt: bool,
) -> LoadedWorkspace {
    match load::workspace(dir, target, std_dir) {
        Ok(w) => w,
        Err(e) => {
            emit_pkg_error(&e, agent_fmt);
            process::exit(2);
        }
    }
}

fn require_crates(ws: &ResolvedWorkspace, dir: &str, target: &str) -> Result<(), PkgError> {
    let crates = &ws.graph.crates;
    if crates.values().any(|spec| spec.supports_target(target)) {
        return Ok(());
    }
    let (code, message, hint) = if crates.is_empty() {
        (
            PkgErrorCode::ManifestParse,
            format!("workspace '{}' has no crates: nothing was checked", dir),
            "list at least one crate directory in `members` of the workspace Word.toml".to_string(),
        )
    } else {
        (
            PkgErrorCode::TargetUnsupported,
            format!("none of the {} workspace crate(s) supports target '{}': nothing was checked", crates.len(), target),
            format!("pass a `--target` that a crate supports, or add \"{}\" to the `targets` of a crate", target),
        )
    };
    Err(PkgError::new(code, message).with_hint(hint))
}

pub fn std_root_field(std_used: Option<&str>) -> String {
    std_used
        .map(|p| format!("\"std_root\": {}, ", json_str(p)))
        .unwrap_or_default()
}

pub fn print_std_root(std_used: Option<&str>) {
    if let Some(p) = std_used {
        println!("std_root: {}", p);
    }
}

fn validate_target_or_exit(target: &str, agent_fmt: bool) -> &'static str {
    TARGET_NAMES
        .into_iter()
        .find(|t| *t == target)
        .unwrap_or_else(|| {
            emit_error(
                agent_fmt,
                "E_CLI_USAGE",
                None,
                None,
                None,
                None,
                None,
                &format!(
                    "unknown target '{}' (supported targets: {})",
                    target,
                    target_list()
                ),
                Some(&format!(
                    "pass `--target=<t>` where `<t>` is one of: {}",
                    target_list()
                )),
            );
            process::exit(2);
        })
}

pub(crate) fn collect_all_budgets(ws: &ResolvedWorkspace) -> BTreeMap<String, BTreeSet<String>> {
    let mut budgets = BTreeMap::new();
    for (cname, rc) in &ws.crates {
        if let Some(ref allowed) = rc.allowed_effects {
            budgets.insert(cname.clone(), allowed.clone());
        }
    }
    budgets
}

/// Groups `selected` crates into deterministic parallelizable DAG waves.
/// Dependencies are guaranteed to appear in strictly earlier waves than dependents.
pub fn build_dag_waves(selected: &[String], ws: &ResolvedWorkspace) -> Vec<Vec<String>> {
    let sel_set: BTreeSet<&str> = selected.iter().map(String::as_str).collect();
    let mut in_deg: BTreeMap<String, usize> = BTreeMap::new();
    let mut dependents: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();

    for cname in selected {
        let mut deg = 0usize;
        if let Some(spec) = ws.graph.crates.get(cname) {
            for dep in &spec.deps {
                if sel_set.contains(dep.as_str()) {
                    deg += 1;
                    dependents
                        .entry(dep.clone())
                        .or_default()
                        .insert(cname.clone());
                }
            }
        }
        in_deg.insert(cname.clone(), deg);
        dependents.entry(cname.clone()).or_default();
    }

    let mut ready: BTreeSet<String> = in_deg
        .iter()
        .filter(|(_, &deg)| deg == 0)
        .map(|(k, _)| k.clone())
        .collect();

    let mut waves = Vec::new();
    while !ready.is_empty() {
        let wave: Vec<String> = ready.iter().cloned().collect();
        ready.clear();
        for u in &wave {
            if let Some(children) = dependents.get(u) {
                for v in children {
                    if let Some(d) = in_deg.get_mut(v) {
                        *d = d.saturating_sub(1);
                        if *d == 0 {
                            ready.insert(v.clone());
                        }
                    }
                }
            }
        }
        waves.push(wave);
    }

    waves
}

pub(crate) fn prepare_verification(ws: &mut ResolvedWorkspace) {
    for unit in ws.crates.values_mut() {
        if !unit.has_stored_functions() {
            unit.own_program = ast::Program::default();
        }
    }
}

pub(crate) fn release_verification(ws: &mut ResolvedWorkspace) {
    for unit in ws.crates.values_mut() {
        unit.verify_program = ast::Program::default();
    }
}

fn verify_single_crate(
    ws: &ResolvedWorkspace,
    cname: &str,
    target: &str,
    all_budgets: &BTreeMap<String, BTreeSet<String>>,
    layers: &ProofLayers,
    scheduler: &Scheduler,
) -> Result<CrateVerifyResult, String> {
    let t0 = Instant::now();
    let rc = &ws.crates[cname];
    let fallback = layers.fallback(&rc.name);
    if let Some(source) = fallback {
        if let Some(hit) = dependencies::seeded(ws, &rc.name, target, source) {
            return Ok(hit);
        }
    }
    let use_cache = layers.dir.is_some() || layers.source.is_some();
    let cache = CrateProofCache::new(
        layers.dir.as_deref().unwrap_or_else(|| Path::new("")),
        cname,
    )
    .with_fallback(fallback);

    let mut policy = match &rc.allowed_effects {
        Some(allowed) => CrateCapPolicy::for_crate(&rc.name, allowed.clone()),
        None => {
            let mut p = CrateCapPolicy::unrestricted();
            p.crate_name = rc.name.clone();
            p
        }
    };
    policy.crate_budgets = all_budgets.clone();
    policy.sealed = load::sealed_sets(ws);
    policy.model_sources = ws.graph.model_sources.clone();
    policy.pal_constructors = load::pal_constructors(ws);

    let proof_context = proof_context(ws, cname, target)?;

    let templates = pipeline::generic_templates(&rc.resolved_program);
    let mut modular_verified = BTreeSet::new();
    let mut modular_queries = 0;
    let mut modular_functions = 0;
    let mut modular_hits = 0;
    if rc
        .resolved_program
        .functions
        .iter()
        .any(|f| !f.type_params.is_empty())
        || rc
            .resolved_program
            .structs
            .iter()
            .any(|s| !s.type_params.is_empty())
        || rc
            .resolved_program
            .enums
            .iter()
            .any(|e| !e.type_params.is_empty())
        || rc
            .resolved_program
            .drops
            .iter()
            .any(|d| !d.type_params.is_empty())
        || !rc.resolved_program.iface_impls.is_empty()
        || !rc.resolved_program.ifaces.is_empty()
    {
        if let Ok(raw_resolved) = word_mono::elaborate_templates(&rc.verify_program) {
            let (verified_fns, mut mod_report) = Verifier::new_for_target(&raw_resolved, target)
                .with_options(&scheduler.proof)
                .with_sourcemap(&ws.source_map)
                .with_cap_policy(policy.clone())
                .with_crate_budgets(all_budgets.clone())
                .with_dep_abi_hashes(proof_context.clone())
                .verify_modular_generics_with_crate_cache(&cache, use_cache);
            modular_queries = mod_report.fresh_queries;
            modular_functions = mod_report.total_functions;
            modular_hits = mod_report.cached_hits;
            if !mod_report.diagnostics.is_empty() {
                pipeline::order_diagnostics(
                    &mut mod_report.diagnostics,
                    &raw_resolved,
                    &ws.source_map,
                );
                return Ok(CrateVerifyResult {
                    runtime_checks: 0,
                    crate_name: rc.name.clone(),
                    abi_hash: rc.crate_abi_hash.clone(),
                    functions_verified: mod_report.total_functions,
                    cache_hits: mod_report.cached_hits,
                    fresh_queries: modular_queries,
                    proven_obligations: mod_report.proven_obligations,
                    eliminated_bounds_checks: mod_report.eliminated_bounds_checks,
                    eliminated_div_checks: mod_report.eliminated_div_checks,
                    verify_us: t0.elapsed().as_micros(),
                    diagnostics: mod_report.diagnostics,
                    warnings: mod_report.warnings,
                    templates,
                    instantiated: BTreeSet::new(),
                    checked: BTreeSet::new(),
                    instances: BTreeSet::new(),
                });
            }
            modular_verified =
                pipeline::modular_templates(&rc.resolved_program, verified_fns, &rc.name);
        }
    }

    let pipeline::Expansion { program } = match pipeline::monomorphize(
        &rc.verify_program,
        "",
        &rc.name,
        &ws.source_map,
        &policy,
        &scheduler.proof,
    ) {
        Ok(p) => p,
        Err(d) => {
            return Ok(CrateVerifyResult {
                runtime_checks: 0,
                crate_name: rc.name.clone(),
                abi_hash: rc.crate_abi_hash.clone(),
                functions_verified: 0,
                cache_hits: 0,
                fresh_queries: modular_queries,
                proven_obligations: 0,
                eliminated_bounds_checks: 0,
                eliminated_div_checks: 0,
                verify_us: t0.elapsed().as_micros(),
                diagnostics: d,
                warnings: Vec::new(),
                templates: BTreeSet::new(),
                instantiated: BTreeSet::new(),
                checked: BTreeSet::new(),
                instances: BTreeSet::new(),
            });
        }
    };

    let mut verifier = Verifier::new_for_target(&program, target)
        .with_options(&scheduler.proof)
        .with_sourcemap(&ws.source_map)
        .with_cap_policy(policy)
        .with_crate_budgets(all_budgets.clone())
        .with_dep_abi_hashes(proof_context);

    let report = verifier.verify_crate_scheduled(&cache, use_cache, scheduler);

    // Filter out diagnostics emitted only for upstream empty-body pub fn stubs (which were
    // already verified in full in their own earlier DAG wave).
    let mut own_diags: Vec<Diagnostic> = report
        .diagnostics
        .into_iter()
        .filter(|d| {
            d.owner_crate.is_empty()
                || d.owner_crate == rc.name
                || d.code == "E_IFACE_DUPLICATE_IMPL"
                || program
                    .functions
                    .iter()
                    .any(|f| f.mono_origin.is_some() && f.name == d.function)
                || program
                    .structs
                    .iter()
                    .any(|s| s.mono_origin.is_some() && s.name == d.function)
                || program
                    .enums
                    .iter()
                    .any(|e| e.mono_origin.is_some() && e.name == d.function)
                || program
                    .drops
                    .iter()
                    .any(|x| x.mono_origin.is_some() && d.function.ends_with(&x.type_name))
        })
        .collect();
    if own_diags.is_empty() {
        if let Err(error) =
            pipeline::validate_hir(&program, verifier.hir(), verifier.hir_fallbacks())
        {
            own_diags.push(pipeline::hir_diagnostic(error, &ws.source_map));
        }
    }
    let mut instantiated = pipeline::instantiated_templates(&program);
    let mut checked: BTreeSet<_> = report
        .proof_hashes
        .keys()
        .filter(|k| k.contains("::"))
        .cloned()
        .collect();
    checked.extend(modular_verified.iter().cloned());
    instantiated.extend(modular_verified);
    pipeline::order_diagnostics(&mut own_diags, &program, &ws.source_map);
    let result = CrateVerifyResult {
        runtime_checks: report.runtime_checks.len(),
        crate_name: rc.name.clone(),
        abi_hash: rc.crate_abi_hash.clone(),
        functions_verified: modular_functions + report.total_functions,
        cache_hits: modular_hits + report.cached_hits,
        fresh_queries: modular_queries + report.fresh_queries,
        proven_obligations: report.proven_obligations,
        eliminated_bounds_checks: report.eliminated_bounds_checks,
        eliminated_div_checks: report.eliminated_div_checks,
        verify_us: t0.elapsed().as_micros(),
        diagnostics: own_diags,
        warnings: report.warnings,
        templates,
        instantiated,
        checked,
        instances: pipeline::concrete_instances(&program),
    };
    Ok(result)
}

fn verification_io_error<T>(message: String) -> T {
    eprintln!("error: {message}");
    process::exit(4);
}

pub(crate) fn proof_context(
    ws: &ResolvedWorkspace,
    cname: &str,
    target: &str,
) -> Result<BTreeMap<String, String>, String> {
    let mut context = ws.crates[cname].dep_abi_hashes.clone();
    for name in ws
        .graph
        .transitive_closure(cname)
        .map_err(|e| e.to_string())?
    {
        if name != cname {
            context.insert(name.clone(), ws.crates[&name].crate_abi_hash.clone());
        }
    }
    context.extend(target_source_hashes(ws, cname, target));
    Ok(context)
}

fn target_source_hashes(
    ws: &ResolvedWorkspace,
    cname: &str,
    target: &str,
) -> BTreeMap<String, String> {
    ws.graph
        .transitive_closure(cname)
        .unwrap_or_default()
        .iter()
        .filter_map(|dep| {
            let spec = ws.graph.crates.get(dep)?;
            let path = spec.root_dir.join(spec.target_entries.get(target)?);
            let (id, _) = ws
                .crates
                .get(dep)?
                .source_files
                .iter()
                .find(|(_, p)| *p == path)?;
            let digest = dependencies::source_digest(&path, ws.source_map.snapshot(*id)?.text())?;
            Some((format!("target-source:{}", dep), digest))
        })
        .collect()
}

#[derive(Default)]
pub(crate) struct ProofLayers {
    pub dir: Option<PathBuf>,
    source: Option<(PathBuf, ProofSource)>,
    eligible: BTreeSet<String>,
    excluded: BTreeSet<String>,
    external_std: BTreeSet<String>,
}

impl ProofLayers {
    pub fn new(ws: &ResolvedWorkspace, mode: CacheMode, std_used: Option<&str>) -> Self {
        let mut layers = Self {
            dir: crate::single::cache_root(mode == CacheMode::All),
            ..Self::default()
        };
        let root = std_used
            .and_then(|path| fs::canonicalize(path).ok())
            .or_else(|| {
                ws.graph.crates.values().find_map(|spec| {
                    let dir = fs::canonicalize(&spec.root_dir).ok()?;
                    let crates = dir.parent()?;
                    let root = crates.parent()?;
                    (crates.ends_with("word-std/crates") && root.join("Word.toml").is_file())
                        .then(|| root.to_owned())
                })
            });
        if let Some(root) = root {
            let libraries = Self::libraries(ws, &root);
            if !ws
                .graph
                .root_dir
                .canonicalize()
                .is_ok_and(|dir| dir.starts_with(&root))
            {
                layers.external_std.extend(
                    libraries
                        .iter()
                        .filter(|name| name.starts_with("std-"))
                        .cloned(),
                );
            }
            if mode != CacheMode::Off {
                layers.eligible = libraries;
                layers.source = ProofSource::open(&root).map(|source| (root, source));
            }
        }
        layers
    }

    pub fn prepare(
        ws: &mut ResolvedWorkspace,
        selected: &[String],
        mode: CacheMode,
        std_used: Option<&str>,
        proof: &word_verify::ProofOptions,
    ) -> (Self, word_verify::ProofOptions) {
        let mut layers = Self::new(ws, mode, std_used);
        dependencies::limit_seeded_dependencies(ws, selected, &mut layers);
        let proof = dependencies::with_libraries(ws, selected, &ws.graph.target, &layers, proof);
        (layers, proof)
    }

    pub fn flat_cache(&self) -> Option<word_hash::ProofCache> {
        self.dir
            .as_deref()
            .and_then(Path::to_str)
            .or_else(|| self.source.as_ref().map(|_| ""))
            .map(word_hash::ProofCache::load)
    }

    pub fn excluded(&self, name: &str) -> bool {
        self.excluded.contains(name)
    }

    pub fn is_library(&self, name: &str) -> bool {
        self.eligible.contains(name)
    }

    pub fn exclude(&mut self, name: &str) {
        self.eligible.remove(name);
        self.excluded.insert(name.to_owned());
    }

    pub fn verify(
        &self,
        ws: &ResolvedWorkspace,
        selected: &[String],
        target: &str,
        scheduler: &Scheduler,
    ) -> Result<WorkspaceVerifySummary, String> {
        let start = Instant::now();
        let mut results = dependencies::verify_selected(ws, selected, target, scheduler, self)?;
        for result in &mut results {
            if self.external_std.contains(&result.crate_name) {
                result.templates.clear();
            }
        }
        Ok(WorkspaceVerifySummary {
            results,
            total_verify_us: start.elapsed().as_micros(),
        })
    }

    fn libraries(ws: &ResolvedWorkspace, root: &Path) -> BTreeSet<String> {
        let mut eligible = BTreeSet::new();
        let crates = root.join("crates");
        for name in &ws.graph.topo_order {
            let spec = &ws.graph.crates[name];
            let Ok(dir) = fs::canonicalize(&spec.root_dir) else {
                continue;
            };
            if spec.kind == CrateKind::Lib
                && dir.parent() == Some(crates.as_path())
                && fs::canonicalize(&spec.manifest_path).is_ok_and(|p| p == dir.join("Word.toml"))
                && spec.deps.iter().all(|dep| eligible.contains(dep))
                && ws.crates.get(name).is_some_and(|unit| {
                    unit.source_files
                        .iter()
                        .all(|(_, path)| fs::canonicalize(path).is_ok_and(|p| p.starts_with(&dir)))
                })
            {
                eligible.insert(name.clone());
            }
        }
        eligible
    }

    pub fn seed_root(&self) -> Option<&Path> {
        self.source.as_ref().map(|(root, _)| root.as_path())
    }

    pub fn fallback(&self, name: &str) -> Option<&ProofSource> {
        self.source
            .as_ref()
            .map(|(_, source)| source)
            .filter(|_| self.is_library(name))
    }
}

pub fn verify_workspace_crates(
    ws: &ResolvedWorkspace,
    selected: &[String],
    target: &str,
    scheduler: &Scheduler,
    layers: &ProofLayers,
) -> WorkspaceVerifySummary {
    layers
        .verify(ws, selected, target, scheduler)
        .unwrap_or_else(verification_io_error)
}

pub(crate) fn verify_with_layers(
    ws: &ResolvedWorkspace,
    selected: &[String],
    target: &str,
    scheduler: &Scheduler,
    layers: &ProofLayers,
) -> Result<WorkspaceVerifySummary, String> {
    let t_total = Instant::now();
    let all_budgets = collect_all_budgets(ws);
    let waves = build_dag_waves(selected, ws);
    let mut by_name: BTreeMap<String, CrateVerifyResult> = BTreeMap::new();
    for wave in waves {
        let weights: Vec<_> = wave
            .iter()
            .map(|name| ws.crates[name].verify_program.functions.len())
            .collect();
        for result in scheduler.batch(Phase::Crate, &weights, |i, worker| {
            verify_single_crate(ws, &wave[i], target, &all_budgets, layers, worker)
        }) {
            let res = result?;
            by_name.insert(res.crate_name.clone(), res);
        }
    }

    let mut ordered = Vec::with_capacity(selected.len());
    for cname in selected {
        let res = by_name
            .remove(cname)
            .ok_or_else(|| format!("missing verification result for '{cname}' on '{target}'"))?;
        ordered.push(res);
    }

    Ok(WorkspaceVerifySummary {
        results: ordered,
        total_verify_us: t_total.elapsed().as_micros(),
    })
}

fn select_crates_for_verify(
    ws: &ResolvedWorkspace,
    crate_filter: Option<&str>,
    target: &str,
) -> Result<Vec<String>, PkgError> {
    if let Some(name) = crate_filter {
        let closure = ws.graph.transitive_closure(name)?;
        for cname in &closure {
            let spec = &ws.graph.crates[cname];
            if !spec.supports_target(target) {
                let supported = spec
                    .targets
                    .as_ref()
                    .map(|t| t.iter().cloned().collect::<Vec<_>>().join(", "))
                    .unwrap_or_else(|| "all".to_string());
                return Err(PkgError::new(
                    PkgErrorCode::TargetUnsupported,
                    format!(
                        "crate '{}' (required by '{}') does not support target '{}' (supports [{}])",
                        cname, name, target, supported
                    ),
                )
                .with_crate(cname)
                .with_file(spec.manifest_path.display().to_string())
                .with_hint(format!(
                    "add \"{}\" to `targets` in {} or verify with a supported --target",
                    target,
                    spec.manifest_path.display()
                )));
            }
        }
        Ok(closure)
    } else {
        Ok(ws.graph.filter_for_target(target)?)
    }
}

fn workspace_json(summary: &WorkspaceVerifySummary) -> (Vec<String>, Vec<String>) {
    let mut diagnostics = Vec::new();
    let mut indices = BTreeMap::new();
    let mut crates = Vec::new();
    for result in &summary.results {
        let mut local = Vec::new();
        for diagnostic in diagnostics_json(&result.diagnostics) {
            let index = indices.entry(diagnostic.clone()).or_insert_with(|| {
                diagnostics.push(diagnostic);
                diagnostics.len() - 1
            });
            local.push(*index);
        }
        crates.push(crate_verify_result_to_json(result, &local));
    }
    (crates, diagnostics)
}

fn crate_verify_result_to_json(r: &CrateVerifyResult, indices: &[usize]) -> String {
    format!(
        "{{\"crate\": {}, \"abi_hash\": {}, \"functions_verified\": {}, \"functions\": {}, \"cache_hits\": {}, \"fresh_queries\": {}, \"proven_obligations\": {}, \"eliminated_bounds_checks\": {}, \"eliminated_div_checks\": {}, \"verify_us\": {}, \"diagnostic_indices\": {indices:?}}}",
        json_str(&r.crate_name),
        json_str(&r.abi_hash),
        r.functions_verified,
        r.functions_verified,
        r.cache_hits,
        r.fresh_queries,
        r.proven_obligations,
        r.eliminated_bounds_checks,
        r.eliminated_div_checks,
        r.verify_us,
    )
}

#[derive(Default, Clone, Copy)]
pub(crate) struct ContractPolicy {
    pub allow_weakening: bool,
    pub lock: spec_lock::LockOptions,
}

impl ContractPolicy {
    fn take_flag(&mut self, arg: &str) -> bool {
        match arg {
            "--allow-contract-weakening" => self.allow_weakening = true,
            "--allow-safe-effects" => self.lock.allow_safe_effects = true,
            _ => return false,
        }
        true
    }
}

pub(crate) enum ContractScope<'a> {
    Verify {
        selected: &'a [String],
        filtered: bool,
    },
    RemovedSources(&'a BTreeMap<&'a str, BTreeSet<String>>),
}

fn trusted_seals(graph: &WorkspaceGraph) -> Result<BTreeSet<String>, PkgError> {
    let manifest = ManifestFile::load(&graph.root_dir.join("Word.toml"))?;
    Ok(manifest
        .workspace
        .into_iter()
        .flat_map(|ws| ws.trusted_seals)
        .map(|name| graph.resolve_crate_name(&name).unwrap_or(&name).to_owned())
        .collect())
}

fn added_effects(old: &BTreeSet<String>, new: &BTreeSet<String>) -> Option<String> {
    let added = new.difference(old).collect::<Vec<_>>();
    (!added.is_empty()).then(|| format!("added effects {added:?}"))
}

fn link_entries(
    spec: Option<&word_pkg::CrateSpec>,
) -> Result<(Vec<String>, Vec<PathBuf>), PkgError> {
    let Some(spec) = spec.filter(|spec| spec.link.is_some()) else {
        return Ok(Default::default());
    };
    let path = &spec.manifest_path;
    let source = fs::read_to_string(path).map_err(|error| {
        PkgError::new(PkgErrorCode::ManifestIo, error.to_string())
            .with_file(path.display().to_string())
    })?;
    let manifest = word_manifest::manifest::parse_manifest(&source, None, Some(path))?;
    Ok(manifest
        .package
        .and_then(|pkg| pkg.link)
        .map(|link| (link.libs, link.search))
        .unwrap_or_default())
}

pub(crate) fn manifest_contracts(
    baseline: &WorkspaceGraph,
    ws: &WorkspaceGraph,
) -> Result<Vec<Diagnostic>, PkgError> {
    let mut issues = Vec::new();
    let mut reject = |name: &str, path: &Path, field: &str, reason: String| {
        let mut d = spec_lock::weakened(
            &path.display().to_string(),
            field,
            ast::Span::new(1, 1),
            reason,
        );
        d.crate_name = name.into();
        d.owner_crate = name.into();
        issues.push(d);
    };
    let root = ws.root_dir.join("Word.toml");
    for name in trusted_seals(ws)?.difference(&trusted_seals(baseline)?) {
        reject(
            name,
            &root,
            "trusted_seals",
            format!("added trusted crate `{name}`"),
        );
    }
    let empty = BTreeSet::new();
    for (name, spec) in &ws.crates {
        let old = baseline.crates.get(name);
        let path = &spec.manifest_path;
        let (libs, search) = link_entries(Some(spec))?;
        let (old_libs, old_search) = link_entries(old)?;
        if old_libs != libs {
            reject(
                name,
                path,
                "link.libs",
                format!("changed from {old_libs:?} to {libs:?}"),
            );
        }
        if old_search != search {
            reject(
                name,
                path,
                "link.search",
                format!("changed from {old_search:?} to {search:?}"),
            );
        }
        if let Some(old) = old {
            if old.kind != spec.kind {
                reject(
                    name,
                    path,
                    "kind",
                    format!("changed from {:?} to {:?}", old.kind, spec.kind),
                );
            }
            let removed: Vec<_> = TARGET_NAMES
                .into_iter()
                .filter(|target| old.supports_target(target) && !spec.supports_target(target))
                .collect();
            if !removed.is_empty() {
                reject(
                    name,
                    path,
                    "targets",
                    format!("removed targets {removed:?}"),
                );
            }
        }
        if let Some(budget) = old.and_then(|c| c.allowed_effects.as_ref()) {
            let reason = match &spec.allowed_effects {
                None => Some(format!("removed explicit budget {budget:?}")),
                Some(new) => added_effects(budget, new),
            };
            if let Some(reason) = reason {
                reject(name, path, "allowed_effects", reason);
            }
        }
        let seals = old.map_or(&empty, |c| &c.sealed_effects);
        if let Some(reason) = added_effects(seals, &spec.sealed_effects) {
            reject(name, path, "sealed_effects", reason);
        }
    }
    Ok(issues)
}

pub(crate) fn entry_moves(
    baseline: &WorkspaceGraph,
    ws: &WorkspaceGraph,
) -> BTreeMap<PathBuf, PathBuf> {
    let relative = |graph: &WorkspaceGraph, name: &str| {
        let spec = graph.crates.get(name)?;
        Some(
            spec.root_dir
                .strip_prefix(&graph.root_dir)
                .ok()?
                .join(spec.entry.as_ref()?),
        )
    };
    baseline
        .crates
        .keys()
        .filter_map(|name| {
            let old = relative(baseline, name)?;
            let new = relative(ws, name)?;
            (old != new).then_some((old, new))
        })
        .collect()
}

pub(crate) fn workspace_contracts(
    baseline: &ResolvedWorkspace,
    ws: &ResolvedWorkspace,
    scope: ContractScope<'_>,
    options: spec_lock::LockOptions,
) -> Result<Vec<Diagnostic>, String> {
    let moves = entry_moves(&baseline.graph, &ws.graph);
    let mut files = BTreeMap::new();
    for (index, workspace) in [baseline, ws].into_iter().enumerate() {
        for (name, unit) in &workspace.crates {
            let supported = workspace
                .graph
                .crate_supports_target(name, &workspace.graph.target);
            let included = match scope {
                ContractScope::Verify { selected, filtered } => {
                    selected.contains(name) || !filtered && supported
                }
                ContractScope::RemovedSources(_) => supported,
            };
            if !included {
                continue;
            }
            for (id, path) in &unit.source_files {
                let Ok(relative) = path.strip_prefix(&workspace.graph.root_dir) else {
                    continue;
                };
                let source = workspace
                    .source_map
                    .snapshot(*id)
                    .ok_or_else(|| format!("missing source for {}", path.display()))?;
                let entry = if index == 0 {
                    moves.contains_key(relative)
                } else {
                    moves.values().any(|p| p == relative)
                };
                files
                    .entry((name, (!entry).then_some(relative)))
                    .or_insert([None, None])[index] = Some((relative, source.text().as_ref()));
            }
        }
    }
    let mut diagnostics = Vec::new();
    let tests = std::cell::OnceCell::new();
    let helpers = std::cell::OnceCell::new();
    for ((name, key), [before, after]) in files {
        if matches!(scope, ContractScope::RemovedSources(_)) && key.is_some() && after.is_some() {
            continue;
        }
        let (relative, _) = after.or(before).unwrap();
        let (previous, before) = before.unwrap_or((relative, ""));
        let (_, after) = after.unwrap_or((relative, ""));
        if before == after {
            continue;
        }
        let file = ws.graph.root_dir.join(relative).display().to_string();
        let old = spec_lock::parse(before)
            .map_err(|e| format!("{}: {e}", baseline.graph.root_dir.join(previous).display()))?;
        let new = spec_lock::parse(after).map_err(|e| format!("{file}: {e}"))?;
        let tests = match scope {
            ContractScope::RemovedSources(locked) => locked.get(name.as_str()),
            ContractScope::Verify { .. } if options.tests => tests
                .get_or_init(|| spec_lock::workspace_test_bodies(baseline))
                .get(name.as_str()),
            _ => None,
        };
        let locked = spec_lock::WorkspaceLocks {
            tests,
            helpers: helpers
                .get_or_init(|| spec_lock::workspace_trap_bodies(baseline))
                .get(name.as_str()),
        };
        let mut issues =
            spec_lock::compare_workspace(&old, &new, &file, options, ws.crates.get(name), locked)
                .diagnostics;
        for d in &mut issues {
            d.crate_name.clone_from(name);
            d.owner_crate.clone_from(name);
        }
        diagnostics.extend(issues);
    }
    Ok(diagnostics)
}

fn verify_full(
    ws: &mut ResolvedWorkspace,
    selected: &[String],
    scheduler: &Scheduler,
    layers: &ProofLayers,
    filter: Option<&str>,
    agent: bool,
) -> (WorkspaceVerifySummary, Option<TrapSites>) {
    let mut summary = verify_workspace_crates(ws, selected, &ws.graph.target, scheduler, layers);
    release_verification(ws);
    let sites = if summary.is_ok() {
        summary
            .verify_binaries(ws, &ws.graph.target, scheduler, layers, filter)
            .unwrap_or_else(|error| {
                emit_pkg_error(&error, agent);
                process::exit(2);
            })
    } else {
        None
    };
    (summary, sites)
}

fn cmd_ws_verify(original_args: &[String]) {
    let args = original_args;
    let mut proof = word_verify::ProofOptions::default();
    let agent_fmt_early = wants_agent_format(args, false);
    let mut dir: Option<String> = None;
    let mut crate_filter: Option<String> = None;
    let mut target = crate::link::default_target().to_owned();
    let mut jobs = default_jobs();
    let mut agent_fmt = false;
    let mut cache_mode = CacheMode::All;

    let (args, std_dir) = take_std_flag(args);
    let (args, baseline) = spec_lock::take_spec_lock_flag(&args).unwrap_or_else(|message| {
        emit_error(
            agent_fmt_early,
            "E_CLI_USAGE",
            None,
            None,
            None,
            None,
            None,
            &message,
            Some("use --spec-lock=<base_dir>"),
        );
        process::exit(2);
    });
    let mut contracts = ContractPolicy::default();
    let args = args.as_slice();
    let mut deny_warnings = false;
    let seed = args.iter().any(|arg| arg == "--seed-std-cache");
    let seed_usage = |message: &str| -> ! {
        emit_error(
            agent_fmt_early,
            "E_CLI_USAGE",
            None,
            None,
            None,
            None,
            None,
            message,
            Some("use `wordc ws verify --seed-std-cache std/word-std [--target=<t>] [--jobs=N]`"),
        );
        process::exit(2);
    };

    let mut i = 0;
    while i < args.len() {
        let arg = args[i].as_str();
        if contracts.take_flag(arg) {
            i += 1;
            continue;
        }
        if arg == "--lock-tests" {
            if baseline.is_none() || contracts.lock.tests {
                crate::link::usage_exit(
                    agent_fmt_early,
                    "expected --lock-tests once with --spec-lock",
                    "pass --spec-lock=<base_dir> --lock-tests",
                );
            }
            contracts.lock.tests = true;
        } else if arg == "--format=agent" || arg == "--json" {
            agent_fmt = true;
        } else if arg == "--format=human" {
            agent_fmt = false;
        } else if arg == "--format" {
            if i + 1 >= args.len() {
                emit_error(
                    agent_fmt_early,
                    "E_CLI_USAGE",
                    None,
                    None,
                    None,
                    None,
                    None,
                    "missing value for `--format` (expected `agent` or `human`)",
                    Some("pass `--format=agent` or `--format=human`"),
                );
                process::exit(2);
            }
            i += 1;
            match args[i].as_str() {
                "agent" => agent_fmt = true,
                "human" => agent_fmt = false,
                other => {
                    emit_error(
                        agent_fmt_early,
                        "E_CLI_USAGE",
                        None,
                        None,
                        None,
                        None,
                        None,
                        &format!("unknown --format value '{}'", other),
                        Some("use `--format=agent` or `--format=human`"),
                    );
                    process::exit(2);
                }
            }
        } else if arg == "--deny-warnings" {
            deny_warnings = true;
        } else if arg == "--seed-std-cache" {
            cache_mode = CacheMode::Off;
        } else if seed
            && (matches!(arg, "--no-cache" | "--runtime-checks" | "--solver")
                || arg.starts_with("--solver="))
        {
            seed_usage("--seed-std-cache requires strict verification and cannot be combined with --runtime-checks, --solver or --no-cache");
        } else if cache_mode.flag(arg) || crate::trust::proof_flag(arg, &mut proof) {
        } else if let Some(c) = arg.strip_prefix("--crate=") {
            crate_filter = Some(c.to_string());
        } else if arg == "--crate" {
            if i + 1 >= args.len() {
                emit_error(
                    agent_fmt_early,
                    "E_CLI_USAGE",
                    None,
                    None,
                    None,
                    None,
                    None,
                    "missing value for `--crate`",
                    Some("pass `--crate=<crate_name>`"),
                );
                process::exit(2);
            }
            i += 1;
            crate_filter = Some(args[i].clone());
        } else if let Some(t) = arg.strip_prefix("--target=") {
            target = t.to_string();
        } else if arg == "--target" {
            if i + 1 >= args.len() {
                emit_error(
                    agent_fmt_early,
                    "E_CLI_USAGE",
                    None,
                    None,
                    None,
                    None,
                    None,
                    "missing value for `--target`",
                    Some(&format!(
                        "pass `--target=<t>` where `<t>` is one of: {}",
                        target_list()
                    )),
                );
                process::exit(2);
            }
            i += 1;
            target = args[i].clone();
        } else if let Some(j) = arg.strip_prefix("--jobs=") {
            jobs = parse_jobs(j, agent_fmt_early);
        } else if arg == "--jobs" {
            if i + 1 >= args.len() {
                emit_error(
                    agent_fmt_early,
                    "E_CLI_USAGE",
                    None,
                    None,
                    None,
                    None,
                    None,
                    "missing value for `--jobs`",
                    Some("pass `--jobs=N`"),
                );
                process::exit(2);
            }
            i += 1;
            jobs = parse_jobs(&args[i], agent_fmt_early);
        } else if arg.starts_with('-') {
            emit_error(
                agent_fmt_early,
                "E_CLI_USAGE",
                None,
                None,
                None,
                None,
                None,
                &format!("unknown flag '{}' for `ws verify`", arg),
                Some("supported flags: --spec-lock=<base_dir>, --lock-tests, --allow-contract-weakening, --allow-safe-effects, --crate=<name>, --target=<t>, --std=DIR, --jobs=N, --format=agent|human, --no-user-cache, --no-cache, --deny-warnings, --seed-std-cache"),
            );
            process::exit(2);
        } else if dir.is_none() {
            dir = Some(arg.to_string());
        } else {
            emit_error(
                agent_fmt_early,
                "E_CLI_USAGE",
                None,
                None,
                None,
                None,
                None,
                &format!("unexpected positional argument '{}' for `ws verify`", arg),
                Some("usage: wordc ws verify [dir] [--spec-lock=<base_dir> [--lock-tests]] [--deny-warnings] [--crate=<name>] [--target=<t>] [--jobs=N] [--format=agent] [--no-user-cache|--no-cache]"),
            );
            process::exit(2);
        }
        i += 1;
    }

    validate_target_or_exit(&target, agent_fmt);

    let ws_dir = dir.as_deref().unwrap_or(".");
    if Path::new(ws_dir).is_file() && ws_dir.ends_with(".word") && !seed && crate_filter.is_none() {
        return crate::cmd_single_file("verify", original_args);
    }
    let t0 = Instant::now();
    let t_parse = Instant::now();
    let output = |summary: &WorkspaceVerifySummary,
                  result: receipt::Conclusion,
                  std_used: Option<&str>,
                  parse_us: u128,
                  denial: Option<crate::json::Issue>| {
        let ok = summary.is_ok() && denial.is_none();
        let total_us = t0.elapsed().as_micros();

        if !agent_fmt {
            eprint!("{}", result.human_warnings);
        }
        if agent_fmt {
            let (crates_json, mut all_diags) = workspace_json(summary);
            all_diags.extend(denial.iter().map(crate::json::Issue::json));
            println!(
            "{{{}{}\"ok\": {}, \"status\": {}, \"target\": {}, \"jobs\": {}, \"crates_verified\": {}, \"functions_verified\": {}, \"functions\": {}, \"cache_hits\": {}, \"fresh_queries\": {}, \"eliminated_bounds_checks\": {}, \"parse_us\": {}, \"verify_us\": {}, \"total_us\": {}, \"crates\": [{}], \"diagnostics\": [{}], {}}}",
            crate::trust::solver_stats_field(&proof),
            std_root_field(std_used),
            ok,
            json_str(if ok { &result.status } else { "rejected" }),
            json_str(&target),
            jobs,
            summary.results.len(),
            summary.total_functions(),
            summary.total_functions(),
            summary.total_cache_hits(),
            summary.results.iter().map(|r| r.fresh_queries).sum::<usize>(),
            summary.total_eliminated_bounds(),
            parse_us,
            summary.total_verify_us,
            total_us,
            crates_json.join(", "),
            all_diags.join(", "),
            result.fields,
        );
        } else if ok {
            print_std_root(std_used);
            pipeline::print_unverified_warning(&result.unverified);
            println!(
            "WS {} [{}] | crates={} fns={} (cached={}) | bounds_eliminated={} | parse={}µs verify={}µs total={}µs",
            result.verdict,
            target,
            summary.results.len(),
            summary.total_functions(),
            summary.total_cache_hits(),
            summary.total_eliminated_bounds(),
            parse_us,
            summary.total_verify_us,
            total_us,
        );
            for r in &summary.results {
                let short_abi = &r.abi_hash[..r.abi_hash.len().min(12)];
                println!(
                    "  crate {:<20} abi={} fns={} cached={} bounds_elim={} ({}µs)",
                    r.crate_name,
                    short_abi,
                    r.functions_verified,
                    r.cache_hits,
                    r.eliminated_bounds_checks,
                    r.verify_us,
                );
            }
        } else {
            let total_errs = summary
                .results
                .iter()
                .map(|r| r.diagnostics.len())
                .sum::<usize>()
                + usize::from(denial.is_some());
            if let Some(issue) = &denial {
                issue.emit(false);
            }
            eprintln!(
                "WS VERIFICATION FAILED [{}] ({} error(s), parse={}µs, verify={}µs):",
                target, total_errs, parse_us, summary.total_verify_us
            );
            for r in &summary.results {
                for d in &r.diagnostics {
                    emit_human_diag(d);
                }
            }
        }
    };
    let fail = |error: PkgError| -> ! {
        emit_pkg_error(&error, agent_fmt);
        process::exit(2);
    };
    let input = |path: &Path| {
        receipt::Input::load(path, &target, std_dir.as_deref()).unwrap_or_else(|e| fail(e))
    };
    let baseline_input = baseline.as_deref().map(input);
    let mut receipt = None;
    let loaded = if seed {
        let Some(dir) = dir.as_deref() else {
            seed_usage(
                "--seed-std-cache requires an explicit standard library workspace directory",
            );
        };
        let root = fs::canonicalize(dir)
            .unwrap_or_else(|e| seed_usage(&format!("cannot open '{dir}': {e}")));
        if std_dir
            .as_ref()
            .is_some_and(|p| fs::canonicalize(p).as_ref().ok() != Some(&root))
        {
            seed_usage("--std must match the --seed-std-cache workspace");
        }
        let ws = ResolvedWorkspace::load_for_target(&root, &target, None).unwrap_or_else(|e| {
            emit_pkg_error(&e, agent_fmt);
            process::exit(2);
        });
        LoadedWorkspace {
            ws,
            std_used: Some(root.display().to_string()),
        }
    } else if cache_mode == CacheMode::All {
        let candidate = input(Path::new(ws_dir));
        receipt = receipt::Receipt::new(
            receipt::Mode::Verify {
                contracts,
                deny_warnings,
                filter: crate_filter.as_deref(),
            },
            &candidate,
            baseline_input.as_ref(),
            &proof,
        );
        if let Some((summary, result)) = receipt.as_ref().and_then(receipt::Receipt::read) {
            output(
                &summary,
                result,
                candidate.std_used().as_deref(),
                t_parse.elapsed().as_micros(),
                None,
            );
            return;
        }
        candidate.resolve().unwrap_or_else(|e| fail(e))
    } else {
        load_or_exit(Path::new(ws_dir), &target, std_dir.as_deref(), agent_fmt)
    };
    let mut ws = loaded.ws;
    prepare_verification(&mut ws);
    let std_used = loaded.std_used;
    let parse_us = t_parse.elapsed().as_micros();

    let reject_weakening = |issues: &[Diagnostic]| {
        if !contracts.allow_weakening && !issues.is_empty() {
            if agent_fmt {
                println!(
                    r#"{{"ok": false, "status": "rejected", "code": "E_SPEC_WEAKENED", "functions_verified": 0, "functions": 0, "cache_hits": 0, "fresh_queries": 0, "diagnostics": [{}], {}}}"#,
                    diagnostics_json(issues.iter()).join(", "),
                    Trust::default().report_fields(&[])
                );
            } else {
                for d in issues {
                    emit_human_diag(d);
                }
            }
            process::exit(1);
        }
    };
    let base = baseline_input.map(|input| {
        let base = input.resolve().unwrap_or_else(|e| fail(e));
        receipt = receipt.take().filter(|r| r.matches_baseline(&base.ws));
        let issues = manifest_contracts(&base.ws.graph, &ws.graph).unwrap_or_else(|error| {
            emit_pkg_error(&error, agent_fmt);
            process::exit(2);
        });
        reject_weakening(&issues);
        base
    });
    require_crates(&ws, ws_dir, &target).unwrap_or_else(|e| fail(e));
    let selected = match select_crates_for_verify(&ws, crate_filter.as_deref(), &target) {
        Ok(list) => list,
        Err(e) => {
            emit_pkg_error(&e, agent_fmt);
            process::exit(2);
        }
    };

    if seed && ProofLayers::libraries(&ws, &ws.graph.root_dir).len() != ws.graph.crates.len() {
        seed_usage("--seed-std-cache requires a workspace containing only libraries under <std_root>/crates with local sources and dependencies");
    }
    if let Some(base) = base {
        let scope = ContractScope::Verify {
            selected: &selected,
            filtered: crate_filter.is_some(),
        };
        let issues =
            workspace_contracts(&base.ws, &ws, scope, contracts.lock).unwrap_or_else(|message| {
                emit_error(
                    agent_fmt, "E_PARSE", None, None, None, None, None, &message, None,
                );
                process::exit(2);
            });
        reject_weakening(&issues);
    }
    let (layers, proof) =
        ProofLayers::prepare(&mut ws, &selected, cache_mode, std_used.as_deref(), &proof);
    let scheduler = Scheduler::new(jobs).with_proof(&proof);
    let (mut summary, linked_sites) = verify_full(
        &mut ws,
        &selected,
        &scheduler,
        &layers,
        crate_filter.as_deref(),
        agent_fmt,
    );
    if baseline.is_some() {
        for result in &mut summary.results {
            crate::qualify_locked_hints(&mut result.diagnostics);
        }
    }
    let unverified = summary.unverified_generics();
    let mut trust = summary
        .trust(&ws, std_used.as_deref())
        .with_unverified(&unverified)
        .with_proof(
            &proof,
            summary.results.iter().map(|r| r.runtime_checks).sum(),
        );
    if summary.is_ok() {
        trust = trust.with_traps(linked_sites);
    }
    let denial = trust.warning_denial(deny_warnings, &unverified);
    let ok = summary.is_ok() && denial.is_none();
    if seed && ok {
        if let Err(error) = dependencies::seed(
            &ws.graph.root_dir,
            &ws,
            &target,
            &summary.results,
            &scheduler,
        ) {
            emit_error(
                agent_fmt,
                "E_CACHE_IO",
                None,
                Some(ws_dir),
                None,
                None,
                None,
                &format!("cannot seed '{ws_dir}/.wordcache': {error}"),
                Some(
                    "use a writable, private .wordcache directory under the standard library root",
                ),
            );
            process::exit(4);
        }
    }
    let result = receipt::Conclusion {
        human_warnings: trust.human_warnings(),
        status: trust.status().into(),
        verdict: trust.verdict(),
        fields: trust.report_fields(&unverified),
        unverified,
    };
    if let Some(receipt) = receipt.filter(|_| ok) {
        if receipt.save(&ws, &summary, &result).is_some()
            && baseline.is_none()
            && crate_filter.is_none()
            && proof.is_default()
            && std_used.is_some()
        {
            cache_verified_audits(&receipt, &ws, std_used.as_deref(), &summary, &result);
        }
    }
    output(&summary, result, std_used.as_deref(), parse_us, denial);
    if !ok {
        process::exit(summary.failure_exit_code());
    }
}

struct Assembled {
    traps: Option<TrapSites>,
    runtime_checks: usize,
    pal_fields: String,
    plan: Option<word_ir::live::RuntimePlan>,
    roots: pipeline::Roots,
    kind: ArtifactKind,
    artifact: Artifact,
    header: Option<String>,
    link_stats: crate::link::LinkStats,
    link_flags: Option<LinkFlags>,
    ir: word_ir_lower::CacheStats,
    elapsed: u128,
}

enum AssemblyError {
    Link(LinkError),
    Linker(String),
    Codegen(String),
}

impl AssemblyError {
    fn exit(self, name: &str, agent_fmt: bool, proof: &word_verify::ProofOptions) -> ! {
        let (status, code, message, hint) = match self {
            Self::Link(LinkError::Pkg(e)) => {
                emit_pkg_error(&e, agent_fmt);
                process::exit(2);
            }
            Self::Link(LinkError::Rejected(diagnostics)) => {
                crate::link::reject_link(&diagnostics, agent_fmt, proof)
            }
            Self::Linker(message) => (2, "E_LINKER", message, OBJ_WORKFLOW_HINT),
            Self::Codegen(message) => (
                4,
                "E_CODEGEN",
                message,
                "ensure all linked functions are supported by the selected target backend",
            ),
        };
        emit_error(
            agent_fmt,
            code,
            Some(name),
            None,
            None,
            None,
            None,
            &message,
            Some(hint),
        );
        process::exit(status);
    }
}

struct BuildArtifactTelemetry {
    pal_fields: String,
    size_fields: String,
    crate_name: String,
    target: String,
    output: String,
    bytes: usize,
    sha256: String,
    dce_removed_fns: usize,
    eliminated_bounds_checks: usize,
    functions: usize,
    linked_functions: usize,
    linked_cache_hits: usize,
    cache_hits: usize,
    fresh_queries: usize,
    ir: word_ir_lower::CacheStats,
    parse_us: u128,
    verify_us: u128,
    codegen_us: u128,
}

fn artifact_filename(bin_crate: &str, target: &str) -> String {
    match target {
        "linux-x64" => bin_crate.to_string(),
        "wasm32" => format!("{}.wasm", bin_crate),
        "baremetal-x64" => format!("{}.bin", bin_crate),
        "windows-x64" => format!("{}.exe", bin_crate),
        "linux-arm64" => format!("{}.arm64", bin_crate),
        "android-arm64" => format!("{}.android.arm64", bin_crate),
        "macos-arm64" => format!("{}.macos.arm64.o", bin_crate),
        "ios-arm64" => format!("{}.ios.arm64.o", bin_crate),
        _ => bin_crate.to_string(),
    }
}

fn resolve_artifact_output_path(
    ws_root: &Path,
    out_opt: Option<&str>,
    release: bool,
    bin_crate: &str,
    target: &str,
    total_artifacts: usize,
) -> PathBuf {
    let fname = artifact_filename(bin_crate, target);
    if let Some(out) = out_opt {
        let p = Path::new(out);
        let treat_as_dir = total_artifacts > 1 || out.ends_with('/') || p.is_dir();
        if treat_as_dir {
            p.join(fname)
        } else {
            p.to_path_buf()
        }
    } else {
        let profile = if release { "release" } else { "debug" };
        ws_root
            .join("target")
            .join(profile)
            .join(target)
            .join(fname)
    }
}

fn cmd_ws_build(args: &[String]) {
    let mut proof = word_verify::ProofOptions::default();
    let agent_fmt_early = wants_agent_format(args, false);
    let mut dir: Option<String> = None;
    let mut crate_filter: Option<String> = None;
    let mut release = false;
    let mut debug = false;
    let mut size_report = false;
    let mut out_opt: Option<String> = None;
    let mut jobs = default_jobs();
    let mut agent_fmt = false;
    let mut cache_mode = CacheMode::All;

    let (args, std_dir) = take_std_flag(args);
    let (args, cli_flags) = take_link_flags(&args);
    let (args, linker) = take_linker_flag(&args);
    let mut target_raw = None;
    let args = args.as_slice();

    let mut i = 0;
    while i < args.len() {
        let arg = args[i].as_str();
        if arg == "--format=agent" || arg == "--json" {
            agent_fmt = true;
        } else if arg == "--format=human" {
            agent_fmt = false;
        } else if arg == "--format" {
            if i + 1 >= args.len() {
                emit_error(
                    agent_fmt_early,
                    "E_CLI_USAGE",
                    None,
                    None,
                    None,
                    None,
                    None,
                    "missing value for `--format`",
                    Some("use `--format=agent` or `--format=human`"),
                );
                process::exit(2);
            }
            i += 1;
            match args[i].as_str() {
                "agent" => agent_fmt = true,
                "human" => agent_fmt = false,
                other => {
                    emit_error(
                        agent_fmt_early,
                        "E_CLI_USAGE",
                        None,
                        None,
                        None,
                        None,
                        None,
                        &format!("unknown --format value '{}'", other),
                        Some("use `--format=agent` or `--format=human`"),
                    );
                    process::exit(2);
                }
            }
        } else if arg == "--release" {
            release = true;
        } else if arg == "--debug" {
            debug = true;
        } else if arg == "--size-report" {
            size_report = true;
        } else if cache_mode.flag(arg) || crate::trust::proof_flag(arg, &mut proof) {
        } else if let Some(c) = arg.strip_prefix("--crate=") {
            crate_filter = Some(c.to_string());
        } else if arg == "--crate" {
            if i + 1 >= args.len() {
                emit_error(
                    agent_fmt_early,
                    "E_CLI_USAGE",
                    None,
                    None,
                    None,
                    None,
                    None,
                    "missing value for `--crate`",
                    Some("pass `--crate=<bin_crate>`"),
                );
                process::exit(2);
            }
            i += 1;
            crate_filter = Some(args[i].clone());
        } else if let Some(t) = arg.strip_prefix("--target=") {
            target_raw = Some(t.to_string());
        } else if arg == "--target" {
            if i + 1 >= args.len() {
                emit_error(
                    agent_fmt_early,
                    "E_CLI_USAGE",
                    None,
                    None,
                    None,
                    None,
                    None,
                    "missing value for `--target`",
                    Some(&format!(
                        "pass comma-separated `--target=<t1,t2,...>` from: {}",
                        target_list()
                    )),
                );
                process::exit(2);
            }
            i += 1;
            target_raw = Some(args[i].clone());
        } else if let Some(o) = arg.strip_prefix("-o=") {
            out_opt = Some(o.to_string());
        } else if arg == "-o" {
            if i + 1 >= args.len() {
                emit_error(
                    agent_fmt_early,
                    "E_CLI_USAGE",
                    None,
                    None,
                    None,
                    None,
                    None,
                    "missing path after `-o`",
                    Some("pass `-o <output_path_or_dir>`"),
                );
                process::exit(2);
            }
            i += 1;
            out_opt = Some(args[i].clone());
        } else if let Some(j) = arg.strip_prefix("--jobs=") {
            jobs = parse_jobs(j, agent_fmt_early);
        } else if arg == "--jobs" {
            if i + 1 >= args.len() {
                emit_error(
                    agent_fmt_early,
                    "E_CLI_USAGE",
                    None,
                    None,
                    None,
                    None,
                    None,
                    "missing value for `--jobs`",
                    Some("pass `--jobs=N`"),
                );
                process::exit(2);
            }
            i += 1;
            jobs = parse_jobs(&args[i], agent_fmt_early);
        } else if arg.starts_with('-') {
            emit_error(
                agent_fmt_early,
                "E_CLI_USAGE",
                None,
                None,
                None,
                None,
                None,
                &format!("unknown flag '{}' for `ws build`", arg),
                Some("supported flags: --crate=<name>, --release, --target=<t1,t2>, -o <out>, --linker=system|none, --link-lib, --link-search, --debug, --jobs=N, --format=agent|human, --no-user-cache, --no-cache"),
            );
            process::exit(2);
        } else if dir.is_none() {
            dir = Some(arg.to_string());
        } else {
            emit_error(
                agent_fmt_early,
                "E_CLI_USAGE",
                None,
                None,
                None,
                None,
                None,
                &format!("unexpected positional argument '{}' for `ws build`", arg),
                Some("usage: wordc ws build [dir] [--crate=<name>] [--release] [--target=...] [-o <out>] [--jobs=N] [--format=agent] [--no-user-cache|--no-cache]"),
            );
            process::exit(2);
        }
        i += 1;
    }

    // Parse comma-separated targets preserving order without duplicates.
    let mut targets: Vec<String> = Vec::new();
    let mut seen_targets: BTreeSet<String> = BTreeSet::new();
    let default_target = target_raw.is_none();
    let target_raw = target_raw.unwrap_or_else(|| crate::link::default_target().to_owned());
    for raw in target_raw.split(',') {
        let t = raw.trim();
        if t.is_empty() {
            emit_error(
                agent_fmt,
                "E_CLI_USAGE",
                None,
                None,
                None,
                None,
                None,
                "empty target in `--target` list",
                Some(&format!(
                    "use comma-separated targets from: {}",
                    target_list()
                )),
            );
            process::exit(2);
        }
        validate_target_or_exit(t, agent_fmt);
        if seen_targets.insert(t.to_string()) {
            targets.push(t.to_string());
        }
    }

    let ws_dir = dir.as_deref().unwrap_or(".");
    let t0 = Instant::now();
    let t_parse = Instant::now();
    let scheduler = Scheduler::new(jobs).with_proof(&proof);
    let prepared = scheduler.batch(Phase::Prepare, &vec![1; targets.len()], |i, _| {
        load::workspace(Path::new(ws_dir), &targets[i], std_dir.as_deref())
    });
    let mut loads = BTreeMap::new();
    for (target, result) in targets.iter().zip(prepared) {
        let mut loaded = result.unwrap_or_else(|e| {
            emit_pkg_error(&e, agent_fmt);
            process::exit(2);
        });
        prepare_verification(&mut loaded.ws);
        loads.insert(target.clone(), loaded);
    }
    let parse_us = t_parse.elapsed().as_micros();
    let std_used = loads.values().find_map(|l| l.std_used.clone());

    // Build `(bin_crate, target)` plan.
    let mut plan: Vec<(String, String)> = Vec::new();
    if let Some(ref requested) = crate_filter {
        let ws = &loads[&targets[0]].ws;
        let canon = match ws.graph.resolve_crate_name(requested) {
            Some(c) => c.to_string(),
            None => {
                let err = PkgError::new(
                    PkgErrorCode::UnknownCrate,
                    format!("unknown crate '{}'", requested),
                )
                .with_hint(format!(
                    "available crates: {}",
                    ws.graph
                        .crates
                        .keys()
                        .cloned()
                        .collect::<Vec<_>>()
                        .join(", ")
                ));
                emit_pkg_error(&err, agent_fmt);
                process::exit(2);
            }
        };
        let spec = &ws.graph.crates[&canon];
        let can_emit_library = targets
            .iter()
            .all(|t| is_apple_object_target(t) || t == "wasm32" && spec.pal.is_some());
        if spec.kind != CrateKind::Bin && !can_emit_library {
            let err = PkgError::new(
                PkgErrorCode::InvalidEntry,
                format!(
                    "crate '{}' is a library. Building a library requires an Apple object target or a PAL app targeting wasm32",
                    canon
                ),
            )
            .with_crate(&canon)
            .with_file(spec.manifest_path.display().to_string())
            .with_hint("specify a `bin` crate via `--crate=<bin>`, set `kind = \"bin\"` in Word.toml, or target `macos-arm64`/`ios-arm64`");
            emit_pkg_error(&err, agent_fmt);
            process::exit(2);
        }
        for target in &targets {
            if let Err(e) = select_crates_for_verify(&loads[target].ws, Some(&canon), target) {
                emit_pkg_error(&e, agent_fmt);
                process::exit(2);
            }
            plan.push((canon.clone(), target.clone()));
        }
    } else {
        for target in &targets {
            let ws = &loads[target].ws;
            let mut matched_any = false;
            for cname in &ws.graph.topo_order {
                let spec = &ws.graph.crates[cname];
                if (spec.kind == CrateKind::Bin
                    || spec.pal.is_some() && (is_apple_object_target(target) || target == "wasm32"))
                    && spec.supports_target(target)
                {
                    // Validate dependency closure supports `target` (fail-closed if broken).
                    if let Err(e) = select_crates_for_verify(ws, Some(cname), target) {
                        emit_pkg_error(&e, agent_fmt);
                        process::exit(2);
                    }
                    plan.push((cname.clone(), target.clone()));
                    matched_any = true;
                }
            }
            if !matched_any && is_apple_object_target(target) {
                for cname in &ws.graph.topo_order {
                    let spec = &ws.graph.crates[cname];
                    if spec.kind == CrateKind::Lib && spec.supports_target(target) {
                        if let Err(e) = select_crates_for_verify(ws, Some(cname), target) {
                            emit_pkg_error(&e, agent_fmt);
                            process::exit(2);
                        }
                        plan.push((cname.clone(), target.clone()));
                        matched_any = true;
                    }
                }
            }
            if !matched_any {
                let err = PkgError::new(
                    PkgErrorCode::TargetUnsupported,
                    if is_apple_object_target(target) {
                        format!(
                            "no `bin` or `lib` crate in workspace supports target '{}'",
                            target
                        )
                    } else {
                        format!("no `bin` crate in workspace supports target '{}'", target)
                    },
                )
                .with_hint(format!(
                    "add a crate supporting this target or pass `--target=<t>` from: {}",
                    target_list()
                ));
                emit_pkg_error(&err, agent_fmt);
                process::exit(2);
            }
        }
    }

    // Verify all crates required for each target first (reusing CrateProofCache).
    let mut target_summaries: BTreeMap<String, WorkspaceVerifySummary> = BTreeMap::new();
    let mut target_proofs = BTreeMap::new();
    for target in &targets {
        let load = loads.get_mut(target).expect("loaded target");
        let ws = &mut load.ws;
        let mut needed_set: BTreeSet<String> = BTreeSet::new();
        for (bin_crate, t) in &plan {
            if t == target {
                match ws.graph.transitive_closure(bin_crate) {
                    Ok(closure) => needed_set.extend(closure),
                    Err(e) => {
                        emit_pkg_error(&e.into(), agent_fmt);
                        process::exit(2);
                    }
                }
            }
        }
        let ordered_needed: Vec<String> = ws
            .graph
            .topo_order
            .iter()
            .filter(|c| needed_set.contains(*c))
            .cloned()
            .collect();
        let (layers, proof) = ProofLayers::prepare(
            ws,
            &ordered_needed,
            cache_mode,
            load.std_used.as_deref(),
            &proof,
        );
        let summary = verify_workspace_crates(
            ws,
            &ordered_needed,
            target,
            &scheduler.with_proof(&proof),
            &layers,
        );
        if !summary.is_ok() {
            if agent_fmt {
                let (crates_json, all_diags) = workspace_json(&summary);
                println!(
                    "{{{}\"ok\": false, \"status\": \"rejected\", \"target\": {}, \"parse_us\": {}, \"verify_us\": {}, \"crates\": [{}], \"diagnostics\": [{}], {}}}",
                    crate::trust::solver_stats_field(&proof),
                    json_str(target),
                    parse_us,
                    summary.total_verify_us,
                    crates_json.join(", "),
                    all_diags.join(", "),
                    summary.rejection_fields(ws, load.std_used.as_deref(), &proof),
                );
            } else {
                eprintln!("WS BUILD ABORTED — VERIFICATION FAILED [{}]:", target);
                for r in &summary.results {
                    for d in &r.diagnostics {
                        emit_human_diag(d);
                    }
                }
            }
            process::exit(summary.failure_exit_code());
        }
        release_verification(ws);
        target_proofs.insert(target.clone(), (layers, proof));
        target_summaries.insert(target.clone(), summary);
    }

    // Link, DCE, codegen, write, and SHA-256 hash every `(bin_crate, target)` artifact.
    let mut artifacts: Vec<BuildArtifactTelemetry> = Vec::with_capacity(plan.len());
    let total_artifacts = plan.len();
    let functions_total = target_summaries
        .values()
        .map(WorkspaceVerifySummary::total_functions)
        .sum::<usize>();
    let hits_total = target_summaries
        .values()
        .map(WorkspaceVerifySummary::total_cache_hits)
        .sum::<usize>();
    let mut fresh_total = target_summaries
        .values()
        .flat_map(|s| &s.results)
        .map(|r| r.fresh_queries)
        .sum::<usize>();

    let mut unverified: BTreeSet<String> = BTreeSet::new();
    for summary in target_summaries.values() {
        unverified.extend(summary.unverified_generics());
    }
    let unverified: Vec<String> = unverified.into_iter().collect();
    let trust = target_summaries
        .iter()
        .map(|(target, summary)| {
            summary
                .trust(&loads[target].ws, loads[target].std_used.as_deref())
                .with_crate_checks(summary.results.iter().map(|r| r.runtime_checks).sum())
        })
        .fold(Trust::default(), |a, b| a.union(b))
        .with_unverified(&unverified);

    let weights: Vec<_> = plan
        .iter()
        .map(|(name, target)| {
            let ws = &loads[target].ws;
            ws.graph
                .transitive_closure(name)
                .expect("validated closure")
                .iter()
                .map(|dep| ws.crates[dep].resolved_program.functions.len())
                .sum()
        })
        .collect();
    let assembled: Vec<Result<Assembled, AssemblyError>> =
        scheduler.batch(Phase::Assemble, &weights, |i, worker| {
            let (bin_crate, target) = &plan[i];
            let ws = &loads[target].ws;
            let t_cg = Instant::now();
            let bin = ws.graph.crates[bin_crate].kind == CrateKind::Bin;
            let linker = linker.or_else(|| {
                (default_target && bin && check_system_linker(target, true).is_ok())
                    .then_some(Linker::System)
            });
            let system = linker == Some(Linker::System) && bin;
            if !system && !cli_flags.is_empty() {
                return Err(AssemblyError::Linker(
                    "native library flags require a binary with --linker=system".into(),
                ));
            }
            if debug && !(system && crate::link::can_link_apple(target)) {
                return Err(AssemblyError::Linker(
                    "ws build --debug requires a native macos-arm64 binary with --linker=system"
                        .into(),
                ));
            }
            let kind = if ws.graph.crates[bin_crate].pal.is_some() {
                ArtifactKind::Pal
            } else {
                ArtifactKind::build(target, is_apple_object_target(target) && !system)
            };
            let (layers, proof) = &target_proofs[target];
            let worker = worker.with_proof(proof);
            let (mut linked, link_stats) =
                linked_target_program(ws, bin_crate, target, kind, &worker, layers)
                    .map_err(AssemblyError::Link)?;
            let pal_fields = audit::checked_pal(ws, bin_crate, linked.program())
                .map_err(AssemblyError::Codegen)?;
            let opt = if release {
                word_ir_lower::OptLevel::Release
            } else {
                word_ir_lower::OptLevel::Fast
            };
            let (module, ir) =
                lower_with_lines(&linked, opt, debug).map_err(AssemblyError::Codegen)?;
            let flags = system.then(|| cli_flags.for_binary(ws, bin_crate));
            let native =
                !module.externs.is_empty() || flags.as_ref().is_some_and(|f| !f.is_empty());
            if linker == Some(Linker::System) {
                check_system_linker(target, native).map_err(AssemblyError::Linker)?;
            }
            let link_flags = flags.filter(|_| is_apple_object_target(target) || native);
            if size_report {
                let closure = ws
                    .graph
                    .transitive_closure(bin_crate)
                    .expect("validated closure");
                for r in &target_summaries[target].results {
                    if closure.contains(&r.crate_name) {
                        linked
                            .roots
                            .record_crate(&ws.crates[&r.crate_name].resolved_program, r);
                    }
                }
                linked.roots.record_module(&module);
            }
            let (artifact, plan) = word_ir::live::capture(size_report, || {
                if debug {
                    let info = word_ir::debug::DebugInfo::for_module(
                        linked.program(),
                        &ws.source_map,
                        &module,
                    );
                    word_codegen::compile_ir_with_debug(&module, target, &info)
                } else if target == "linux-x64" && link_flags.is_some() {
                    CodegenX64::compile_ir_to_elf_object_bytes(&module).map(Artifact::Bytes)
                } else {
                    compile_module_bytes(&linked, &module).map(Artifact::Bytes)
                }
            });
            let header =
                is_apple_object_target(target).then(|| c_header_source(&linked, bin_crate));
            Ok(Assembled {
                traps: TrapSites::for_unit(&linked),
                runtime_checks: linked.runtime_checks.len(),
                pal_fields,
                plan,
                kind: linked.kind,
                roots: linked.roots,
                artifact: artifact.map_err(AssemblyError::Codegen)?,
                header,
                link_stats,
                link_flags,
                ir,
                elapsed: t_cg.elapsed().as_micros(),
            })
        });
    let mut ready: Vec<_> = assembled
        .into_iter()
        .zip(&plan)
        .map(|(result, (name, _))| result.unwrap_or_else(|err| err.exit(name, agent_fmt, &proof)))
        .collect();
    let trust = trust
        .with_traps(TrapSites::combine(ready.iter_mut().map(|a| a.traps.take())))
        .with_proof(&proof, ready.iter().map(|a| a.runtime_checks).sum());
    for ((bin_crate, target), artifact) in plan.iter().zip(ready) {
        let Assembled {
            traps: _,
            runtime_checks: _,
            pal_fields,
            plan,
            roots,
            kind,
            artifact,
            header,
            link_stats,
            link_flags,
            ir,
            elapsed,
        } = artifact;
        let ws = &loads[target].ws;
        let t_cg = Instant::now();
        let mut out_path = resolve_artifact_output_path(
            &ws.graph.root_dir,
            out_opt.as_deref(),
            release,
            bin_crate,
            target,
            total_artifacts,
        );
        if let Some(parent) = out_path.parent() {
            if !parent.as_os_str().is_empty() {
                if let Err(e) = fs::create_dir_all(parent) {
                    emit_error(
                        agent_fmt,
                        "E_IO",
                        Some(bin_crate),
                        Some(&out_path.display().to_string()),
                        None,
                        None,
                        None,
                        &format!("failed to create output directory: {}", e),
                        Some("check directory permissions and `-o` output path"),
                    );
                    process::exit(4);
                }
            }
        }
        let mut header_base = out_path.clone();
        let mut object_bytes = None;
        let written = if let Some(flags) = link_flags {
            if is_apple_object_target(target)
                && out_opt.as_deref().map(Path::new) != Some(out_path.as_path())
            {
                out_path.set_extension("");
            }
            header_base = PathBuf::from(format!("{}.o", out_path.display()));
            let result = match &artifact {
                Artifact::Bytes(bytes) => link_executable_with_flags(bytes, &out_path, &flags),
                Artifact::MachODebug(object) => {
                    link_debug_executable_with_flags(object, &out_path, &flags)
                }
            }
            .map_err(|e| ("E_LINK", e, LINK_HINT));
            if size_report {
                object_bytes = Some(artifact.into_bytes());
            }
            result
        } else {
            let bytes = artifact.into_bytes();
            fs::write(&out_path, &bytes).map(|()| bytes).map_err(|e| {
                (
                    "E_IO",
                    format!("failed to write artifact: {}", e),
                    "check filesystem permissions and disk space",
                )
            })
        };
        let bytes = match written {
            Ok(b) => b,
            Err((code, msg, hint)) => {
                emit_error(
                    agent_fmt,
                    code,
                    Some(bin_crate),
                    Some(&out_path.display().to_string()),
                    None,
                    None,
                    None,
                    &msg,
                    Some(hint),
                );
                process::exit(4);
            }
        };
        if let Some(header) = header {
            if let Err(e) = write_header(&header_base, header) {
                emit_error(
                    agent_fmt,
                    "E_IO",
                    Some(bin_crate),
                    Some(&out_path.display().to_string()),
                    None,
                    None,
                    None,
                    &e,
                    None,
                );
                process::exit(4);
            }
        }
        #[cfg(unix)]
        if is_elf_exec_target(target) {
            if let Ok(meta) = fs::metadata(&out_path) {
                let mut perms = meta.permissions();
                perms.set_mode(0o755);
                if let Err(e) = fs::set_permissions(&out_path, perms) {
                    emit_error(
                        agent_fmt,
                        "E_IO",
                        Some(bin_crate),
                        Some(&out_path.display().to_string()),
                        None,
                        None,
                        None,
                        &format!("failed to chmod +x artifact: {}", e),
                        None,
                    );
                    process::exit(4);
                }
            }
        }

        let size_fields = if size_report {
            roots
                .report_fields(
                    plan.as_ref(),
                    target,
                    kind,
                    &bytes,
                    object_bytes.as_deref(),
                    agent_fmt,
                )
                .unwrap_or_else(|e| {
                    emit_error(
                        agent_fmt,
                        "E_SIZE_REPORT",
                        Some(bin_crate),
                        Some(&out_path.display().to_string()),
                        None,
                        None,
                        None,
                        &e,
                        None,
                    );
                    process::exit(4)
                })
        } else {
            String::new()
        };
        let sha256 = sha256_hex(&bytes);
        let link_and_codegen_us = elapsed + t_cg.elapsed().as_micros();

        // Aggregate verification stats for this binary's dependency closure.
        let closure: BTreeSet<String> = ws
            .graph
            .transitive_closure(bin_crate)
            .unwrap_or_default()
            .into_iter()
            .collect();
        let (eliminated_bounds_checks, functions, cache_hits, fresh_queries, crate_verify_us) =
            target_summaries
                .get(target)
                .map(|s| {
                    let mut b = 0usize;
                    let mut f = 0usize;
                    let mut h = 0usize;
                    let mut v = 0u128;
                    let mut q = 0usize;
                    for r in &s.results {
                        if closure.contains(&r.crate_name) {
                            b += r.eliminated_bounds_checks;
                            f += r.functions_verified;
                            h += r.cache_hits;
                            q += r.fresh_queries;
                            v += r.verify_us;
                        }
                    }
                    (b, f, h, q, v)
                })
                .unwrap_or_default();

        let (verify_us, codegen_us) = link_stats.timings(crate_verify_us, link_and_codegen_us);
        fresh_total += link_stats.fresh_queries;
        artifacts.push(BuildArtifactTelemetry {
            pal_fields,
            size_fields,
            crate_name: bin_crate.clone(),
            target: target.clone(),
            output: out_path.display().to_string(),
            bytes: bytes.len(),
            sha256,
            dce_removed_fns: link_stats.functions_removed,
            eliminated_bounds_checks,
            functions,
            cache_hits,
            linked_functions: link_stats.functions,
            linked_cache_hits: link_stats.cache_hits,
            fresh_queries: fresh_queries + link_stats.fresh_queries,
            ir,
            parse_us,
            verify_us,
            codegen_us,
        });
    }

    let total_us = t0.elapsed().as_micros();
    if agent_fmt {
        let items: Vec<String> = artifacts
            .iter()
            .map(|a| {
                format!(
                    "{{{}{}\"crate\": {}, \"target\": {}, \"output\": {}, \"bytes\": {}, \"sha256\": {}, \"dce_removed_fns\": {}, \"eliminated_bounds_checks\": {}, \"functions\": {}, \"cache_hits\": {}, \"fresh_queries\": {}, \"linked_functions\": {}, \"linked_cache_hits\": {}, \"lower_hits\": {}, \"lower_runs\": {}, \"opt_hits\": {}, \"opt_runs\": {}, \"parse_us\": {}, \"verify_us\": {}, \"codegen_us\": {}}}",
                    a.pal_fields,
                    a.size_fields,
                    json_str(&a.crate_name),
                    json_str(&a.target),
                    json_str(&a.output),
                    a.bytes,
                    json_str(&a.sha256),
                    a.dce_removed_fns,
                    a.eliminated_bounds_checks,
                    a.functions,
                    a.cache_hits,
                    a.fresh_queries,
                    a.linked_functions,
                    a.linked_cache_hits,
                    a.ir.lower_hits, a.ir.lower_runs, a.ir.opt_hits, a.ir.opt_runs,
                    a.parse_us,
                    a.verify_us,
                    a.codegen_us,
                )
            })
            .collect();
        println!(
            "{{{}{}\"ok\": true, \"status\": \"built\", \"diagnostics\": [], \"release\": {}, \"parse_us\": {}, \"total_us\": {}, \"functions\": {functions_total}, \"cache_hits\": {hits_total}, \"fresh_queries\": {fresh_total}, \"artifacts\": [{}], {}}}",
            crate::trust::solver_stats_field(&proof),
            std_root_field(std_used.as_deref()),
            release,
            parse_us,
            total_us,
            items.join(", "),
            trust.report_fields(&unverified),
        );
    } else {
        print_std_root(std_used.as_deref());
        pipeline::print_unverified_warning(&unverified);
        let assumed = trust
            .qualifier()
            .map(|q| format!(" {q}"))
            .unwrap_or_default();
        println!(
            "WS BUILT {} artifact(s) in {}µs ({}{}):",
            artifacts.len(),
            total_us,
            if trust.has_guards() {
                "RUNTIME CHECKED"
            } else {
                "PROVEN"
            },
            assumed
        );
        for a in &artifacts {
            println!(
                "  [{}] {} -> {} ({} bytes, sha256={}) | dce_removed={} bounds_elim={} cached={} | parse={}µs verify={}µs codegen={}µs",
                a.target,
                a.crate_name,
                a.output,
                a.bytes,
                &a.sha256[..16],
                a.dce_removed_fns,
                a.eliminated_bounds_checks,
                a.cache_hits,
                a.parse_us,
                a.verify_us,
                a.codegen_us,
            );
            if size_report {
                println!("  {}", a.size_fields);
            }
        }
    }
}

pub(crate) fn demangle_local<'a>(ident: &str, name: &'a str) -> &'a str {
    let prefix = format!("{}__", ident);
    name.strip_prefix(&prefix).unwrap_or(name)
}

fn format_demangled_symbol(own_ident: &str, sym: &str) -> String {
    let own_prefix = format!("{}__", own_ident);
    if let Some(local) = sym.strip_prefix(&own_prefix) {
        return local.to_string();
    }
    if let Some((crate_ident, rest)) = sym.split_once("__") {
        return format!("{}::{}", crate_ident, rest);
    }
    sym.to_string()
}

fn format_demangled_type(own_ident: &str, ty: &ast::Type) -> String {
    match ty {
        ast::Type::Array(elem, n) => format!("[{}; {}]", format_demangled_type(own_ident, elem), n),
        ast::Type::NamedArray(elem, name) => format!(
            "[{}; {}]",
            format_demangled_type(own_ident, elem),
            format_demangled_symbol(own_ident, name)
        ),
        ast::Type::Slice(elem) => format!("Slice<{}>", format_demangled_type(own_ident, elem)),
        ast::Type::Struct(name) | ast::Type::Enum(name) => format_demangled_symbol(own_ident, name),
        ast::Type::Generic { name, args } => {
            let args: Vec<String> = args
                .iter()
                .map(|a| format_demangled_type(own_ident, a))
                .collect();
            format!(
                "{}<{}>",
                format_demangled_symbol(own_ident, name),
                args.join(", ")
            )
        }
        ast::Type::Resource { name, state } => {
            format!("{}@{}", format_demangled_symbol(own_ident, name), state)
        }
        ast::Type::I8
        | ast::Type::I16
        | ast::Type::I32
        | ast::Type::I64
        | ast::Type::U8
        | ast::Type::U16
        | ast::Type::U32
        | ast::Type::U64
        | ast::Type::Usize
        | ast::Type::F32
        | ast::Type::F64
        | ast::Type::Bool
        | ast::Type::Unit
        | ast::Type::TypeParam(_)
        | ast::Type::Infer => ty.display(),
    }
}

fn format_compact_drop(own_ident: &str, d: &ast::DropDecl) -> String {
    let mut sig = format!(
        "drop {}{}({})",
        demangle_local(own_ident, &d.type_name),
        generic_suffix(&d.type_params),
        d.self_name
    );
    if !d.effects.is_empty() {
        sig.push_str(&format!(" eff {{{}}}", d.effects.join(", ")));
    }
    sig
}

fn format_compact_extern(own_ident: &str, x: &ast::ExternFnDecl) -> String {
    let params: Vec<String> = x
        .params
        .iter()
        .map(|p| {
            format!(
                "{}{}: {}",
                ownership_prefix(p.ownership),
                p.name,
                format_demangled_type(own_ident, &p.ty)
            )
        })
        .collect();
    let vis = if x.is_pub { "pub " } else { "" };
    let sig = format!(
        "{}extern \"C\" fn {}({}) -> {} eff {{{}}}",
        vis,
        x.name,
        params.join(", "),
        format_demangled_type(own_ident, &x.ret_ty),
        x.effects.join(", ")
    );
    compact_clauses(sig, &x.requires, &x.ensures)
}

fn format_compact_fn(own_ident: &str, f: &ast::FnDecl) -> String {
    let name = demangle_local(own_ident, &f.name);
    let params: Vec<String> = f
        .params
        .iter()
        .map(|p| {
            let own = ownership_prefix(p.ownership);
            let rf = p
                .refinement
                .as_ref()
                .map(|r| format!("{{{}}}", r.to_source()))
                .unwrap_or_default();
            format!(
                "{}{}: {}{}",
                own,
                p.name,
                format_demangled_type(own_ident, &p.ty),
                rf
            )
        })
        .collect();
    let abi = if f.is_extern_c { "extern \"C\" " } else { "" };
    let mut sig = format!(
        "pub {}fn {}{}({}) -> {}",
        abi,
        name,
        generic_suffix(&f.type_params),
        params.join(", "),
        format_demangled_type(own_ident, &f.ret_ty)
    );
    if let Some(ref rr) = f.ret_refinement {
        sig.push_str(&format!(" {{{}}}", rr.to_source()));
    }
    if !f.effects.is_empty() {
        sig.push_str(&format!(" eff {{{}}}", f.effects.join(", ")));
    }
    compact_clauses(sig, &f.requires, &f.ensures)
}

fn compact_clauses(mut sig: String, requires: &[ast::Expr], ensures: &[ast::Expr]) -> String {
    for req in requires {
        sig.push_str(&format!(" req {}", req.to_source()));
    }
    for ens in ensures {
        sig.push_str(&format!(" ens {}", ens.to_source()));
    }
    sig
}

fn cmd_ws_inspect(args: &[String]) {
    let agent_fmt_early = wants_agent_format(args, true);
    let mut dir: Option<String> = None;
    let mut compact = false;
    let mut human_fmt = false;

    let (args, std_dir) = take_std_flag(args);
    let (args, target) = take_target_flag(&args, agent_fmt_early);
    let args = args.as_slice();

    let mut i = 0;
    while i < args.len() {
        let arg = args[i].as_str();
        if arg == "--compact" {
            compact = true;
        } else if arg == "--format=agent" || arg == "--json" {
            human_fmt = false;
        } else if arg == "--format=human" {
            human_fmt = true;
        } else if arg == "--format" {
            if i + 1 >= args.len() {
                emit_error(
                    agent_fmt_early,
                    "E_CLI_USAGE",
                    None,
                    None,
                    None,
                    None,
                    None,
                    "missing value for `--format`",
                    Some("use `--format=agent` or `--format=human`"),
                );
                process::exit(2);
            }
            i += 1;
            match args[i].as_str() {
                "agent" => human_fmt = false,
                "human" => human_fmt = true,
                other => {
                    emit_error(
                        agent_fmt_early,
                        "E_CLI_USAGE",
                        None,
                        None,
                        None,
                        None,
                        None,
                        &format!("unknown --format value '{}'", other),
                        Some("use `--format=agent` or `--format=human`"),
                    );
                    process::exit(2);
                }
            }
        } else if arg.starts_with('-') {
            emit_error(
                agent_fmt_early,
                "E_CLI_USAGE",
                None,
                None,
                None,
                None,
                None,
                &format!("unknown flag '{}' for `ws inspect`", arg),
                Some("supported flags: --compact, --format=agent|human"),
            );
            process::exit(2);
        } else if dir.is_none() {
            dir = Some(arg.to_string());
        } else {
            emit_error(
                agent_fmt_early,
                "E_CLI_USAGE",
                None,
                None,
                None,
                None,
                None,
                &format!("unexpected positional argument '{}' for `ws inspect`", arg),
                Some("usage: wordc ws inspect [dir] [--compact] [--format=agent|human]"),
            );
            process::exit(2);
        }
        i += 1;
    }

    let ws_dir = dir.as_deref().unwrap_or(".");
    let t0 = Instant::now();
    let ws = load_or_exit(Path::new(ws_dir), &target, std_dir.as_deref(), !human_fmt).ws;
    let parse_us = t0.elapsed().as_micros();

    if human_fmt {
        println!(
            "WORKSPACE DAG ({} crates, {}µs):",
            ws.graph.topo_order.len(),
            parse_us
        );
        for cname in &ws.graph.topo_order {
            let rc = &ws.crates[cname];
            let kind_str = match rc.kind {
                CrateKind::Lib => "lib",
                CrateKind::Bin => "bin",
            };
            let deps: Vec<&str> = rc.deps.iter().map(String::as_str).collect();
            let targets_str = match &rc.targets {
                Some(ts) => ts.iter().cloned().collect::<Vec<_>>().join(","),
                None => "all".to_string(),
            };
            let eff_str = match &rc.allowed_effects {
                Some(es) if es.is_empty() => "pure".to_string(),
                Some(es) => es.iter().cloned().collect::<Vec<_>>().join(","),
                None => "unrestricted".to_string(),
            };
            let short_abi = &rc.crate_abi_hash[..rc.crate_abi_hash.len().min(12)];
            println!(
                "  {} [{}] abi={} deps=[{}] targets=[{}] allowed_effects=[{}]",
                rc.name,
                kind_str,
                short_abi,
                deps.join(", "),
                targets_str,
                eff_str
            );
            for c in &rc.own_program.consts {
                if c.is_pub {
                    println!(
                        "    pub const {}: {} = {}",
                        demangle_local(&rc.ident, &c.name),
                        format_demangled_type(&rc.ident, &c.ty),
                        c.value.to_source()
                    );
                }
            }
            for s in &rc.own_program.structs {
                if s.is_pub {
                    let fs: Vec<String> = s
                        .fields
                        .iter()
                        .map(|(k, t)| format!("{}: {}", k, format_demangled_type(&rc.ident, t)))
                        .collect();
                    println!(
                        "    pub struct {}{} {{ {} }}",
                        demangle_local(&rc.ident, &s.name),
                        generic_suffix(&s.type_params),
                        fs.join(", ")
                    );
                }
            }
            for e in &rc.own_program.enums {
                if e.is_pub {
                    let vs: Vec<String> = e
                        .variants
                        .iter()
                        .map(|v| match &v.payload {
                            Some(ty) => format!(
                                "{}({})={}",
                                v.name,
                                format_demangled_type(&rc.ident, ty),
                                v.discriminant
                            ),
                            None => format!("{}={}", v.name, v.discriminant),
                        })
                        .collect();
                    println!(
                        "    pub enum {}{} {{ {} }}",
                        demangle_local(&rc.ident, &e.name),
                        generic_suffix(&e.type_params),
                        vs.join(", ")
                    );
                }
            }
            for r in &rc.own_program.resources {
                if r.is_pub {
                    println!(
                        "    pub resource {} [{}]",
                        demangle_local(&rc.ident, &r.name),
                        r.states.join(", ")
                    );
                }
            }
            for d in &rc.own_program.drops {
                println!("    {}", format_compact_drop(&rc.ident, d));
            }
            for x in &rc.own_program.extern_fns {
                println!("    {}", format_compact_extern(&rc.ident, x));
            }
            for f in &rc.own_program.functions {
                if f.is_pub {
                    println!("    {}", format_compact_fn(&rc.ident, f));
                }
            }
        }
        return;
    }

    let mut crates_json = Vec::with_capacity(ws.graph.topo_order.len());
    for cname in &ws.graph.topo_order {
        let rc = &ws.crates[cname];
        let kind_str = match rc.kind {
            CrateKind::Lib => "lib",
            CrateKind::Bin => "bin",
        };
        let deps_j = json_str_array(rc.deps.iter().map(String::as_str));
        let targets_j = match &rc.targets {
            Some(ts) => json_str_array(ts.iter().map(String::as_str)),
            None => "null".to_string(),
        };
        let allowed_j = match &rc.allowed_effects {
            Some(es) => json_str_array(es.iter().map(String::as_str)),
            None => "null".to_string(),
        };

        if compact {
            let pub_consts: Vec<String> = rc
                .own_program
                .consts
                .iter()
                .filter(|c| c.is_pub)
                .map(|c| {
                    json_str(&format!(
                        "pub const {}: {} = {}",
                        demangle_local(&rc.ident, &c.name),
                        format_demangled_type(&rc.ident, &c.ty),
                        c.value.to_source()
                    ))
                })
                .collect();
            let pub_structs: Vec<String> = rc
                .own_program
                .structs
                .iter()
                .filter(|s| s.is_pub)
                .map(|s| {
                    let fs: Vec<String> = s
                        .fields
                        .iter()
                        .map(|(k, t)| format!("{}: {}", k, format_demangled_type(&rc.ident, t)))
                        .collect();
                    json_str(&format!(
                        "pub struct {}{} {{ {} }}",
                        demangle_local(&rc.ident, &s.name),
                        generic_suffix(&s.type_params),
                        fs.join(", ")
                    ))
                })
                .collect();
            let pub_enums: Vec<String> = rc
                .own_program
                .enums
                .iter()
                .filter(|e| e.is_pub)
                .map(|e| {
                    let vs: Vec<String> = e
                        .variants
                        .iter()
                        .map(|v| match &v.payload {
                            Some(ty) => format!(
                                "{}({})={}",
                                v.name,
                                format_demangled_type(&rc.ident, ty),
                                v.discriminant
                            ),
                            None => format!("{}={}", v.name, v.discriminant),
                        })
                        .collect();
                    json_str(&format!(
                        "pub enum {}{} {{ {} }}",
                        demangle_local(&rc.ident, &e.name),
                        generic_suffix(&e.type_params),
                        vs.join(", ")
                    ))
                })
                .collect();
            let pub_resources: Vec<String> = rc
                .own_program
                .resources
                .iter()
                .filter(|r| r.is_pub)
                .map(|r| {
                    json_str(&format!(
                        "pub resource {} [{}]",
                        demangle_local(&rc.ident, &r.name),
                        r.states.join(", ")
                    ))
                })
                .collect();
            let pub_fns: Vec<String> = rc
                .own_program
                .functions
                .iter()
                .filter(|f| f.is_pub)
                .map(|f| json_str(&format_compact_fn(&rc.ident, f)))
                .collect();

            crates_json.push(format!(
                "{{\"name\": {}, \"kind\": {}, \"deps\": {}, \"targets\": {}, \"allowed_effects\": {}, \"abi_hash\": {}, \"declaration_counts\": {}, \"pub_consts\": [{}], \"pub_structs\": [{}], \"pub_enums\": [{}], \"pub_resources\": [{}], \"pub_functions\": [{}], \"drops\": [{}], \"extern_fns\": [{}]}}",
                json_str(&rc.name),
                json_str(kind_str),
                deps_j,
                targets_j,
                allowed_j,
                json_str(&rc.crate_abi_hash),
                crate::trust::declaration_counts(&rc.resolved_program),
                pub_consts.join(", "),
                pub_structs.join(", "),
                pub_enums.join(", "),
                pub_resources.join(", "),
                pub_fns.join(", "),
                rc.own_program
                    .drops
                    .iter()
                    .map(|d| json_str(&format_compact_drop(&rc.ident, d)))
                    .collect::<Vec<_>>()
                    .join(", "),
                rc.own_program
                    .extern_fns
                    .iter()
                    .map(|x| json_str(&format_compact_extern(&rc.ident, x)))
                    .collect::<Vec<_>>()
                    .join(", "),
            ));
        } else {
            let pub_consts: Vec<String> = rc
                .own_program
                .consts
                .iter()
                .filter(|c| c.is_pub)
                .map(|c| {
                    format!(
                        "{{\"name\": {}, \"type\": {}, \"value\": {}}}",
                        json_str(demangle_local(&rc.ident, &c.name)),
                        json_str(&format_demangled_type(&rc.ident, &c.ty)),
                        json_str(&c.value.to_source()),
                    )
                })
                .collect();
            let pub_structs: Vec<String> = rc
                .own_program
                .structs
                .iter()
                .filter(|s| s.is_pub)
                .map(|s| {
                    let fs: Vec<String> = s
                        .fields
                        .iter()
                        .map(|(k, t)| {
                            json_str(&format!("{}: {}", k, format_demangled_type(&rc.ident, t)))
                        })
                        .collect();
                    format!(
                        "{{\"name\": {}, \"fields\": [{}]}}",
                        json_str(demangle_local(&rc.ident, &s.name)),
                        fs.join(", "),
                    )
                })
                .collect();
            let pub_enums: Vec<String> = rc
                .own_program
                .enums
                .iter()
                .filter(|e| e.is_pub)
                .map(|e| {
                    let vs: Vec<String> = e
                        .variants
                        .iter()
                        .map(|v| match &v.payload {
                            Some(ty) => json_str(&format!(
                                "{}({})={}",
                                v.name,
                                format_demangled_type(&rc.ident, ty),
                                v.discriminant
                            )),
                            None => json_str(&format!("{}={}", v.name, v.discriminant)),
                        })
                        .collect();
                    format!(
                        "{{\"name\": {}, \"variants\": [{}]}}",
                        json_str(demangle_local(&rc.ident, &e.name)),
                        vs.join(", "),
                    )
                })
                .collect();
            let pub_resources: Vec<String> = rc
                .own_program
                .resources
                .iter()
                .filter(|r| r.is_pub)
                .map(|r| {
                    format!(
                        "{{\"name\": {}, \"states\": {}}}",
                        json_str(demangle_local(&rc.ident, &r.name)),
                        json_str_array(r.states.iter().map(String::as_str)),
                    )
                })
                .collect();
            let pub_fns: Vec<String> = rc
                .own_program
                .functions
                .iter()
                .filter(|f| f.is_pub)
                .map(|f| {
                    let ch = contract_hash(f);
                    let params: Vec<String> = f
                        .params
                        .iter()
                        .map(|p| {
                            let own = ownership_prefix(p.ownership);
                            let rf = p
                                .refinement
                                .as_ref()
                                .map(|r| format!("{{{}}}", r.to_source()))
                                .unwrap_or_default();
                            json_str(&format!(
                                "{}{}: {}{}",
                                own,
                                p.name,
                                format_demangled_type(&rc.ident, &p.ty),
                                rf
                            ))
                        })
                        .collect();
                    let reqs: Vec<String> =
                        f.requires.iter().map(|r| json_str(&r.to_source())).collect();
                    let enss: Vec<String> =
                        f.ensures.iter().map(|e| json_str(&e.to_source())).collect();
                    let ret_ref = f
                        .ret_refinement
                        .as_ref()
                        .map(|r| json_str(&r.to_source()))
                        .unwrap_or_else(|| "null".to_string());
                    let effs = json_str_array(f.effects.iter().map(String::as_str));
                    format!(
                        "{{\"name\": {}, \"contract_hash\": {}, \"params\": [{}], \"ret\": {}, \"ret_refinement\": {}, \"eff\": {}, \"req\": [{}], \"ens\": [{}]}}",
                        json_str(demangle_local(&rc.ident, &f.name)),
                        json_str(&ch),
                        params.join(", "),
                        json_str(&format_demangled_type(&rc.ident, &f.ret_ty)),
                        ret_ref,
                        effs,
                        reqs.join(", "),
                        enss.join(", "),
                    )
                })
                .collect();

            crates_json.push(format!(
                "{{\"name\": {}, \"kind\": {}, \"deps\": {}, \"targets\": {}, \"allowed_effects\": {}, \"abi_hash\": {}, \"pub_consts\": [{}], \"pub_structs\": [{}], \"pub_enums\": [{}], \"pub_resources\": [{}], \"pub_functions\": [{}], \"drops\": [{}], \"extern_fns\": [{}]}}",
                json_str(&rc.name),
                json_str(kind_str),
                deps_j,
                targets_j,
                allowed_j,
                json_str(&rc.crate_abi_hash),
                pub_consts.join(", "),
                pub_structs.join(", "),
                pub_enums.join(", "),
                pub_resources.join(", "),
                pub_fns.join(", "),
                rc.own_program
                    .drops
                    .iter()
                    .map(|d| json_str(&format_compact_drop(&rc.ident, d)))
                    .collect::<Vec<_>>()
                    .join(", "),
                rc.own_program
                    .extern_fns
                    .iter()
                    .map(|x| json_str(&format_compact_extern(&rc.ident, x)))
                    .collect::<Vec<_>>()
                    .join(", "),
            ));
        }
    }

    println!(
        "{{\"ok\": true, \"mode\": {}, \"compact\": {}, \"parse_us\": {}, \"topo_order\": {}, \"crates\": [{}]}}",
        json_str(if compact {
            "workspace_dag_compact"
        } else {
            "workspace_dag"
        }),
        compact,
        parse_us,
        json_str_array(ws.graph.topo_order.iter().map(String::as_str)),
        crates_json.join(", "),
    );
}

fn cmd_ws_audit(args: &[String]) {
    let agent_fmt_early = wants_agent_format(args, false);
    let mut dir: Option<String> = None;
    let mut agent_fmt = false;
    let mut cache_mode = CacheMode::All;
    let mut verify = false;

    let mut std_dir = None;
    let mut target = crate::link::default_target();

    let usage = |message: &str, hint: &str| -> ! {
        crate::json::Issue {
            code: "E_CLI_USAGE",
            message,
            fix_hint: Some(hint),
            ..Default::default()
        }
        .emit_with_fields(agent_fmt_early, r#""proofs_checked": false, "#);
        process::exit(2);
    };
    let mut flags = args.iter().map(String::as_str);
    while let Some(arg) = flags.next() {
        match arg {
            "--std" | "--target" => {
                let value = flags.next().unwrap_or_else(|| usage(&format!("missing value for `{arg}`"), "run `wordc ws audit --help` for usage"));
                if arg == "--std" {
                    std_dir = Some(PathBuf::from(value));
                } else {
                    target = value;
                }
            }
            _ if arg.starts_with("--std=") => std_dir = Some(PathBuf::from(&arg[6..])),
            _ if arg.starts_with("--target=") => target = &arg[9..],
            "--verify" => verify = true,
            value if cache_mode.flag(value) => (),
            "--format=agent" | "--json" => agent_fmt = true,
            "--format=human" => agent_fmt = false,
            "--format" => {
                let hint = "use `--format=agent` or `--format=human`";
                agent_fmt = match flags.next() {
                    Some("agent") => true,
                    Some("human") => false,
                    Some(other) => usage(&format!("unknown --format value '{other}'"), hint),
                    None => usage("missing value for `--format`", hint),
                };
            }
            _ if arg.starts_with('-') => usage(
                &format!("unknown flag '{arg}' for `ws audit`"),
                "supported flags: --verify, --target=<t>, --std=DIR, --format=agent|human, --no-user-cache, --no-cache",
            ),
            _ if dir.is_none() => dir = Some(arg.to_owned()),
            _ => usage(
                &format!("unexpected positional argument '{arg}' for `ws audit`"),
                "usage: wordc ws audit [dir] [--verify] [--format=agent|human] [--no-user-cache|--no-cache]",
            ),
        }
    }

    if !is_valid_target(target) {
        usage(
            &format!(
                "unknown target '{target}' (supported targets: {})",
                target_list()
            ),
            "pass a supported `--target=<t>`",
        );
    }
    let ws_dir = dir.as_deref().unwrap_or(".");
    let t0 = Instant::now();
    if !agent_fmt && !verify {
        eprintln!("note: audit checks capabilities and trust surface only; run ws verify or ws audit --verify to check proofs");
    }
    let fail = |error: PkgError| -> ! {
        crate::json::Issue::package(&error)
            .emit_with_fields(agent_fmt, r#""proofs_checked": false, "#);
        process::exit(2);
    };
    let input = receipt::Input::load(Path::new(ws_dir), target, std_dir.as_deref())
        .unwrap_or_else(|e| fail(e));
    let receipt = if cache_mode == CacheMode::All {
        receipt::Receipt::new(
            receipt::Mode::Audit { verify, agent_fmt },
            &input,
            None,
            &Default::default(),
        )
    } else {
        None
    };
    let output = |ok: bool,
                  crates: usize,
                  functions: usize,
                  hits: usize,
                  fresh: usize,
                  fields: &str| {
        let elapsed = t0.elapsed().as_micros();
        if agent_fmt {
            println!(
                r#"{{"proofs_checked": {verify}, "functions": {functions}, "cache_hits": {hits}, "fresh_queries": {fresh}, "elapsed_us": {elapsed}, {fields}}}"#
            );
        } else {
            println!(
                "WS CAPABILITY AUDIT ({crates} crates, {elapsed}µs) | status={}\n{fields}",
                if ok { "CLEAN" } else { "VIOLATION" }
            );
        }
    };
    if let Some((crates, functions, fields, warnings)) =
        receipt.as_ref().and_then(receipt::Receipt::read_audit)
    {
        if !agent_fmt {
            eprint!("{warnings}");
        }
        output(true, crates, functions, functions, 0, &fields);
        return;
    }
    let loaded = input.resolve().unwrap_or_else(|e| fail(e));
    let mut ws = loaded.ws;
    let std_used = loaded.std_used;

    require_crates(&ws, ws_dir, target).unwrap_or_else(|e| fail(e));
    let mut fresh = 0;
    let mut trust = Trust::of_workspace(
        &ws,
        &ws.graph.topo_order,
        std_used.as_deref().map(Path::new),
    );
    let mut unverified = Vec::new();
    let mut warnings = String::new();
    let verified = receipt.as_ref().and_then(|r| r.verified(&ws));
    let mut covered_names: BTreeSet<String> = verified
        .as_ref()
        .map(|(summary, _)| {
            summary
                .results
                .iter()
                .map(|r| r.crate_name.clone())
                .collect()
        })
        .unwrap_or_default();
    if verify {
        let selected = select_crates_for_verify(&ws, None, target).unwrap_or_else(|e| fail(e));
        if let Some((_, result)) = verified.as_ref().filter(|(_, result)| {
            result.human_warnings.is_empty()
                && selected.iter().all(|name| covered_names.contains(name))
        }) {
            unverified = result.unverified.clone();
            trust = trust.with_unverified(&unverified);
        } else {
            prepare_verification(&mut ws);
            let (layers, proof) = ProofLayers::prepare(
                &mut ws,
                &selected,
                cache_mode,
                std_used.as_deref(),
                &Default::default(),
            );
            let scheduler = Scheduler::new(default_jobs()).with_proof(&proof);
            let (summary, _) =
                verify_full(&mut ws, &selected, &scheduler, &layers, None, agent_fmt);
            fresh = summary.results.iter().map(|r| r.fresh_queries).sum();
            unverified = summary.unverified_generics();
            trust = summary.add_warnings(trust).with_unverified(&unverified);
            if !summary.is_ok() {
                let diagnostics = summary.results.iter().flat_map(|r| &r.diagnostics);
                if agent_fmt {
                    let fields = format!(
                        r#""ok": false, "status": "rejected", "target": {}, "diagnostics": [{}], {}"#,
                        json_str(target),
                        diagnostics_json(diagnostics).join(", "),
                        summary.rejection_fields(&ws, std_used.as_deref(), &proof)
                    );
                    output(
                        false,
                        summary.results.len(),
                        summary.total_functions(),
                        summary.total_cache_hits(),
                        fresh,
                        &fields,
                    );
                } else {
                    for diagnostic in diagnostics {
                        emit_human_diag(diagnostic);
                    }
                }
                process::exit(summary.failure_exit_code());
            }
            for result in &summary.results {
                if result.cache_hits > 0 && result.cache_hits == result.functions_verified {
                    covered_names.insert(result.crate_name.clone());
                }
            }
        }
        if !agent_fmt {
            warnings = trust.human_warnings();
            warnings.push_str(&pipeline::unverified_warning(&unverified));
            eprint!("{warnings}");
        }
    }
    let budgets = collect_all_budgets(&ws);
    let cache = ProofLayers::new(&ws, cache_mode, std_used.as_deref());
    let covered: BTreeSet<&str> = covered_names.iter().map(String::as_str).collect();
    let (report, functions, cache_hits) = match audit::report(&ws, &budgets, &cache, &covered) {
        Ok(report) => report,
        Err(e) => {
            let diagnostic = pipeline::mono_diagnostic(
                &audit::declarations(&ws, &ws.graph.topo_order),
                "",
                "",
                &ws.source_map,
                e,
            );
            if agent_fmt {
                println!(
                    r#"{{"command": "ws audit", "ok": false, "proofs_checked": {verify}, "functions": 0, "cache_hits": 0, "fresh_queries": {fresh}, "diagnostics": [{}], {}}}"#,
                    crate::json::diag_to_json(&diagnostic),
                    trust.report_fields(&unverified),
                );
            } else {
                emit_human_diag(&diagnostic);
            }
            process::exit(2);
        }
    };

    let ok = report.is_clean();
    let fields = audit_fields(
        &ws,
        &report,
        std_used.as_deref(),
        agent_fmt,
        &trust,
        &unverified,
    );
    if let Some(receipt) = receipt.filter(|_| ok) {
        receipt.save_audit(&ws, functions, &fields, &warnings);
    }
    output(ok, ws.crates.len(), functions, cache_hits, fresh, &fields);
    if !ok {
        if !agent_fmt {
            eprintln!(
                "CAPABILITY POLICY VIOLATIONS ({}):",
                report.violations.len()
            );
            for v in &report.violations {
                let file_str = ws
                    .source_map
                    .get(v.span.file_id)
                    .map(|(_, p)| format!("{}:", p))
                    .unwrap_or_default();
                eprintln!(
                    "  [E_CAP_BUDGET_EXCEEDED] ({}) {}{}:{} in fn `{}`: disallowed effect '{}'{}",
                    v.crate_name,
                    file_str,
                    v.span.line,
                    v.span.col,
                    v.fn_name,
                    v.effect,
                    v.via_callee
                        .as_ref()
                        .map(|c| format!(" (via `{}`)", c))
                        .unwrap_or_default()
                );
                eprintln!("    fix hint: {}", v.fix_hint);
            }
        }
        process::exit(3);
    }
}

fn audit_fields(
    ws: &ResolvedWorkspace,
    report: &word_verify::EffectAuditReport,
    std_used: Option<&str>,
    agent_fmt: bool,
    trust: &Trust,
    unverified: &[String],
) -> String {
    let target = &ws.graph.target;
    let raw_mem_crates: Vec<&str> = report.raw_mem_crates.iter().map(String::as_str).collect();
    let ok = report.is_clean();

    if agent_fmt {
        let violation = |v: &word_cap::EffectBudgetViolation| {
            let message = format!(
                "crate '{}' fn '{}' uses disallowed effect '{}'{}",
                v.crate_name,
                v.fn_name,
                v.effect,
                v.via_callee
                    .as_ref()
                    .map(|c| format!(" (transitively via `{}`)", c))
                    .unwrap_or_default()
            );
            let issue = crate::json::Issue {
                code: "E_CAP_BUDGET_EXCEEDED",
                crate_name: Some(&v.crate_name),
                file: ws.source_map.get(v.span.file_id).map(|(_, p)| p),
                line: Some(v.span.line),
                col: Some(v.span.col),
                fn_name: Some(&v.fn_name),
                message: &message,
                fix_hint: Some(&v.fix_hint),
                ..Default::default()
            };
            format!(
                r#"{{{}, "effect": {}, "via_callee": {}}}"#,
                issue.fields(),
                json_str(&v.effect),
                json_opt_str(v.via_callee.as_deref())
            )
        };
        let mut crates_json = Vec::with_capacity(ws.graph.topo_order.len());
        for cname in &ws.graph.topo_order {
            let rc = &ws.crates[cname];
            let kind_str = match rc.kind {
                CrateKind::Lib => "lib",
                CrateKind::Bin => "bin",
            };
            let direct: BTreeSet<String> = report
                .crates
                .get(cname)
                .map(|c| c.direct_effects.clone())
                .unwrap_or_default();
            let transitive: BTreeSet<String> = report
                .crates
                .get(cname)
                .map(|c| c.transitive_effects.clone())
                .unwrap_or_default();
            let pure = direct.is_empty() && transitive.is_empty();
            let touches: Vec<String> = if pure {
                vec!["pure".to_string()]
            } else {
                transitive.iter().cloned().collect()
            };
            let allowed_j = match &rc.allowed_effects {
                Some(es) => json_str_array(es.iter().map(String::as_str)),
                None => "null".to_string(),
            };
            let crate_viols: Vec<String> = report
                .crates
                .get(cname)
                .map(|c| c.violations.iter().map(violation).collect())
                .unwrap_or_default();

            let pal_fields = ws.graph.crates[cname]
                .pal
                .as_ref()
                .zip(report.pal.get(cname))
                .map(|(manifest, entry)| audit::pal_json(manifest, entry, ok))
                .unwrap_or_default();
            crates_json.push(format!(
                "{{{}\"crate\": {}, \"kind\": {}, \"pure\": {}, \"allowed_effects\": {}, \"direct_effects\": {}, \"transitive_effects\": {}, \"sealed\": {}, \"touches\": {}, \"violations\": [{}]}}",
                pal_fields,
                json_str(cname),
                json_str(kind_str),
                pure,
                allowed_j,
                json_str_array(direct.iter().map(String::as_str)),
                json_str_array(transitive.iter().map(String::as_str)),
                json_str_array(ws.graph.crates[cname].sealed_effects.iter().map(String::as_str)),
                json_str_array(touches.iter().map(String::as_str)),
                crate_viols.join(", "),
            ));
        }

        let all_viols: Vec<String> = report.violations.iter().map(violation).collect();

        format!(
            r#"{}"ok": {}, "status": {}, "target": {}, "raw_mem_crates": {}, "code": {}, "crates": [{}], "violations": [{}], "diagnostics": [{}], {}"#,
            std_root_field(std_used),
            ok,
            json_str(if ok { "audit_ok" } else { "audit_failed" }),
            json_str(target),
            json_str_array(raw_mem_crates.iter().copied()),
            if ok {
                "null".to_string()
            } else {
                json_str("E_CAP_BUDGET_EXCEEDED")
            },
            crates_json.join(", "),
            all_viols.join(", "),
            all_viols.join(", "),
            trust.report_fields(unverified),
        )
    } else {
        let mut lines = Vec::new();
        if let Some(root) = std_used {
            lines.push(format!("std_root: {root}"));
        }
        lines.push(format!(
            "raw_mem crates: {}",
            if raw_mem_crates.is_empty() {
                "none".to_string()
            } else {
                raw_mem_crates.join(", ")
            }
        ));
        for cname in &ws.graph.topo_order {
            let rc = &ws.crates[cname];
            let sealed_str = ws.graph.crates[cname]
                .sealed_effects
                .iter()
                .cloned()
                .collect::<Vec<_>>()
                .join(", ");
            let direct: Vec<String> = report
                .crates
                .get(cname)
                .map(|c| c.direct_effects.iter().cloned().collect())
                .unwrap_or_default();
            let transitive: Vec<String> = report
                .crates
                .get(cname)
                .map(|c| c.transitive_effects.iter().cloned().collect())
                .unwrap_or_default();
            let touches = if direct.is_empty() && transitive.is_empty() {
                "pure".to_string()
            } else {
                transitive.join(", ")
            };
            let budget_str = match &rc.allowed_effects {
                Some(es) if es.is_empty() => "pure".to_string(),
                Some(es) => es.iter().cloned().collect::<Vec<_>>().join(", "),
                None => "unrestricted".to_string(),
            };
            let viol_count = report
                .crates
                .get(cname)
                .map(|c| c.violations.len())
                .unwrap_or(0);
            lines.push(format!(
                "  {:<20} touches=[{:<24}] direct=[{}] budget=[{}] sealed=[{}]{}",
                cname,
                touches,
                if direct.is_empty() {
                    "pure".to_string()
                } else {
                    direct.join(", ")
                },
                budget_str,
                sealed_str,
                if viol_count > 0 {
                    format!("  !! {} VIOLATION(S)", viol_count)
                } else {
                    String::new()
                }
            ));
        }
        lines.join("\n")
    }
}

fn cache_verified_audits(
    receipt: &receipt::Receipt,
    ws: &ResolvedWorkspace,
    std_used: Option<&str>,
    summary: &WorkspaceVerifySummary,
    result: &receipt::Conclusion,
) {
    let cache = ProofLayers::new(ws, CacheMode::All, std_used);
    let Ok((report, functions, _)) =
        audit::report(ws, &collect_all_budgets(ws), &cache, &BTreeSet::new())
    else {
        return;
    };
    if !report.is_clean() {
        return;
    }
    let plain = Trust::of_workspace(ws, &ws.graph.topo_order, std_used.map(Path::new));
    let checked = summary
        .add_warnings(plain.clone())
        .with_unverified(&result.unverified);
    let warnings = format!(
        "{}{}",
        result.human_warnings,
        pipeline::unverified_warning(&result.unverified)
    );
    for agent_fmt in [false, true] {
        for verify in [false, true] {
            let (trust, unverified, human) = if verify {
                (&checked, result.unverified.as_slice(), warnings.as_str())
            } else {
                (&plain, &[][..], "")
            };
            let fields = audit_fields(ws, &report, std_used, agent_fmt, trust, unverified);
            receipt.write_audit(
                verify,
                agent_fmt,
                ws.crates.len(),
                functions,
                &fields,
                human,
            );
        }
    }
}

const MERGE_USAGE: &str = "wordc ws parallel-merge <base_dir> <a_dir> <b_dir> -o <out_dir> [--lock-tests] [--allow-contract-weakening] [--allow-safe-effects] [--target=<t1,t2,...>|--target=all] [--std=DIR] [--no-cache] [--format=agent|human]";

fn cmd_ws_parallel_merge(args: &[String]) {
    let mut contracts = ContractPolicy::default();
    let mut targets = None;
    let mut use_cache = true;
    let agent_fmt_early = wants_agent_format(args, false);
    let mut positional: Vec<String> = Vec::new();
    let mut out_dir: Option<String> = None;
    let mut agent_fmt = false;

    let (args, std_dir) = take_std_flag(args);
    let args = args.as_slice();

    let mut i = 0;
    while i < args.len() {
        let arg = args[i].as_str();
        if contracts.take_flag(arg) {
            i += 1;
            continue;
        }
        if arg == "--lock-tests" && !contracts.lock.tests {
            contracts.lock.tests = true;
        } else if arg == "--format=agent" || arg == "--json" {
            agent_fmt = true;
        } else if arg == "--format=human" {
            agent_fmt = false;
        } else if arg == "--format" {
            if i + 1 >= args.len() {
                emit_error(
                    agent_fmt_early,
                    "E_CLI_USAGE",
                    None,
                    None,
                    None,
                    None,
                    None,
                    "missing value for `--format`",
                    Some("use `--format=agent` or `--format=human`"),
                );
                process::exit(2);
            }
            i += 1;
            match args[i].as_str() {
                "agent" => agent_fmt = true,
                "human" => agent_fmt = false,
                other => {
                    emit_error(
                        agent_fmt_early,
                        "E_CLI_USAGE",
                        None,
                        None,
                        None,
                        None,
                        None,
                        &format!("unknown --format value '{}'", other),
                        Some("use `--format=agent` or `--format=human`"),
                    );
                    process::exit(2);
                }
            }
        } else if arg == "--no-cache" {
            use_cache = false;
        } else if targets.is_none() && (arg == "--target" || arg.starts_with("--target=")) {
            let raw = arg.strip_prefix("--target=").unwrap_or_else(|| {
                i += 1;
                args.get(i).map_or("", String::as_str)
            });
            let mut selected = Vec::new();
            if raw == "all" {
                selected.extend(TARGET_NAMES);
            } else {
                for name in raw.split(',').map(str::trim) {
                    let target = validate_target_or_exit(name, agent_fmt_early);
                    if !selected.contains(&target) {
                        selected.push(target);
                    }
                }
            }
            targets = Some(selected);
        } else if let Some(o) = arg.strip_prefix("-o=") {
            out_dir = Some(o.to_string());
        } else if arg == "-o" {
            if i + 1 >= args.len() {
                emit_error(
                    agent_fmt_early,
                    "E_CLI_USAGE",
                    None,
                    None,
                    None,
                    None,
                    None,
                    "missing output directory after `-o`",
                    Some("pass `-o <out_dir>`"),
                );
                process::exit(2);
            }
            i += 1;
            out_dir = Some(args[i].clone());
        } else if arg.starts_with('-') {
            emit_error(
                agent_fmt_early,
                "E_CLI_USAGE",
                None,
                None,
                None,
                None,
                None,
                &format!("unknown flag '{}' for `ws parallel-merge`", arg),
                Some(MERGE_USAGE),
            );
            process::exit(2);
        } else {
            positional.push(arg.to_string());
        }
        i += 1;
    }

    if positional.len() != 3 {
        emit_error(
            agent_fmt,
            "E_CLI_USAGE",
            None,
            None,
            None,
            None,
            None,
            "expected exactly 3 directory arguments: <base_dir> <a_dir> <b_dir>",
            Some(MERGE_USAGE),
        );
        process::exit(2);
    }

    let out_dir = match out_dir {
        Some(d) => d,
        None => {
            emit_error(
                agent_fmt,
                "E_CLI_USAGE",
                None,
                None,
                None,
                None,
                None,
                "missing required `-o <out_dir>` for `ws parallel-merge`",
                Some("pass `-o <out_dir>`"),
            );
            process::exit(2);
        }
    };

    merge::run_ws_parallel_merge(
        Path::new(&positional[0]),
        Path::new(&positional[1]),
        Path::new(&positional[2]),
        Path::new(&out_dir),
        agent_fmt,
        merge::MergeOptions {
            contracts,
            std_dir: std_dir.as_deref(),
            targets: targets.as_deref(),
            use_cache,
        },
    );
}
