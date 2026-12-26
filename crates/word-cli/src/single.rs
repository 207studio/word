use std::path::Path;
use std::time::Instant;

use word_ast::ast;
use word_hash::ProofCache;
use word_pkg::PkgError;
use word_verify::{Diagnostic, Verifier};

use crate::link::{linked_target_program, LinkError};
use crate::load::{self, LoadedWorkspace};
use crate::scheduler::Scheduler;
use crate::trust::Trust;
use crate::ws::try_verify_workspace_crates;
use crate::{load_source_with_imports, pipeline, LoadError};

pub struct Request<'a> {
    pub file: &'a str,
    pub target: &'a str,
    pub std_dir: Option<&'a Path>,
    pub use_cache: bool,
    pub jobs: usize,
    pub artifact: pipeline::ArtifactKind,
}

#[derive(Default)]
pub struct Stats {
    pub hir_fallbacks: usize,
    pub total_functions: usize,
    pub cached_hits: usize,
    pub fresh_queries: usize,
    pub proven_obligations: usize,
    pub eliminated_bounds_checks: usize,
    pub eliminated_div_checks: usize,
}

pub struct Checked {
    pub unit: Option<pipeline::CheckedUnit>,
    pub source_map: word_ast::SourceMap,
    pub report: Stats,
    pub unverified: Vec<String>,
    pub std_used: Option<String>,
    pub parse_us: u128,
    pub verify_us: u128,
    pub trust: Trust,
}

pub enum Failure {
    Load(LoadError),
    Rejected {
        diagnostics: Vec<Diagnostic>,
        unverified: Vec<String>,
        parse_us: u128,
        verify_us: u128,
        std_used: Option<String>,
    },
}

impl From<PkgError> for Failure {
    fn from(error: PkgError) -> Self {
        Self::Load(LoadError::pkg(error))
    }
}

pub fn cache_root(enabled: bool) -> Option<std::path::PathBuf> {
    enabled.then(word_hash::record::root).flatten()
}

pub fn inspect(req: Request) -> Result<Checked, Failure> {
    let t_parse = Instant::now();
    match load::single_input(req.file, req.target, req.std_dir, None)? {
        Some(loaded) => check_std(&req, loaded, t_parse.elapsed().as_micros()),
        None => check_file(
            &Request {
                artifact: pipeline::ArtifactKind::Object,
                ..req
            },
            None,
            t_parse,
        ),
    }
}

pub fn check_input(req: &Request, replacement: Option<&str>) -> Result<Checked, Failure> {
    let t_parse = Instant::now();
    match load::single_input(req.file, req.target, req.std_dir, replacement)? {
        Some(loaded) => check_std(req, loaded, t_parse.elapsed().as_micros()),
        None => check_file(req, replacement, t_parse),
    }
}

fn check_file(
    req: &Request,
    replacement: Option<&str>,
    t_parse: Instant,
) -> Result<Checked, Failure> {
    let (program, source_map) =
        load_source_with_imports(req.file, replacement).map_err(Failure::Load)?;
    check_plain(req, program, source_map, t_parse)
}

pub fn check_plain(
    req: &Request,
    program: ast::Program,
    source_map: word_ast::SourceMap,
    t_parse: Instant,
) -> Result<Checked, Failure> {
    let parse_us = t_parse.elapsed().as_micros();

    let t_ver = Instant::now();
    let rejected = |diagnostics: Vec<Diagnostic>, unverified| Failure::Rejected {
        diagnostics,
        unverified,
        parse_us,
        verify_us: t_ver.elapsed().as_micros(),
        std_used: None,
    };
    let templates = pipeline::generic_templates(&program);
    let mut cache = cache_root(req.use_cache).and_then(|path| path.to_str().map(ProofCache::load));
    let mut modular_queries = 0;
    let mut modular_verified = std::collections::BTreeSet::new();
    if program.functions.iter().any(|f| !f.type_params.is_empty())
        || program.structs.iter().any(|s| !s.type_params.is_empty())
        || program.enums.iter().any(|e| !e.type_params.is_empty())
        || program.drops.iter().any(|d| !d.type_params.is_empty())
        || !program.iface_impls.is_empty()
        || !program.ifaces.is_empty()
    {
        if let Ok(raw_resolved) = word_mono::elaborate_templates(&program) {
            let mut verifier =
                Verifier::new_for_target(&raw_resolved, req.target).with_sourcemap(&source_map);
            let (verified_fns, mut mod_report) = match cache.as_mut() {
                Some(cache) => verifier.verify_modular_generics(cache, true),
                None => verifier.verify_modular_generics_uncached(),
            };
            modular_queries = mod_report.fresh_queries;
            if !mod_report.diagnostics.is_empty() {
                pipeline::order_diagnostics(&mut mod_report.diagnostics);
                return Err(rejected(mod_report.diagnostics, Vec::new()));
            }
            modular_verified = pipeline::modular_templates(&program, verified_fns, "");
        }
    }
    let declared = program;
    let policy = word_verify::CrateCapPolicy::unrestricted();
    let program = pipeline::monomorphize(
        &declared,
        pipeline::diag_file(&declared, req.file),
        "",
        &source_map,
        &policy,
    )
    .map_err(|d| rejected(vec![*d], Vec::new()))?;
    let mut covered = pipeline::instantiated_templates(&program);
    covered.extend(modular_verified.iter().cloned());
    let unverified: Vec<String> = templates.difference(&covered).cloned().collect();
    let (unit, report) = pipeline::CheckedUnit::verify(
        program,
        req.target,
        &source_map,
        policy,
        cache.as_mut(),
        &Scheduler::new(req.jobs),
    )
    .map_err(|diagnostics| rejected(diagnostics, unverified.clone()))?;
    if let Some(cache) = cache {
        let _ = cache.save();
    }
    let mut unit = unit
        .select(req.artifact, &source_map)
        .map_err(|diagnostics| rejected(diagnostics, unverified.clone()))?;
    unit.roots.record_declarations(&declared);
    unit.roots.check.extend(modular_verified);
    let trust = Trust::of_program(&declared)
        .union(Trust::of_program(unit.program()))
        .with_unverified(&unverified);
    Ok(Checked {
        trust,
        verify_us: t_ver.elapsed().as_micros(),
        report: Stats {
            hir_fallbacks: unit.hir_fallbacks(),
            total_functions: report.total_functions,
            cached_hits: report.cached_hits,
            fresh_queries: modular_queries + report.fresh_queries,
            proven_obligations: report.proven_obligations,
            eliminated_bounds_checks: report.eliminated_bounds_checks,
            eliminated_div_checks: report.eliminated_div_checks,
        },
        unit: Some(unit),
        source_map,
        unverified,
        std_used: None,
        parse_us,
    })
}

pub(crate) fn check_std(
    req: &Request,
    loaded: LoadedWorkspace,
    parse_us: u128,
) -> Result<Checked, Failure> {
    let LoadedWorkspace { mut ws, std_used } = loaded;
    crate::ws::prepare_verification(&mut ws);
    let t_ver = Instant::now();
    let closure = ws
        .graph
        .transitive_closure("root")
        .map_err(PkgError::from)?;
    if let Some(dep) = closure
        .iter()
        .find(|c| !ws.graph.crate_supports_target(c, req.target))
    {
        return Err(PkgError::new(
            word_pkg::PkgErrorCode::TargetUnsupported,
            format!(
                "std crate '{}' does not support target '{}'",
                dep, req.target
            ),
        )
        .with_crate(dep)
        .into());
    }
    let cache = cache_root(req.use_cache);
    let scheduler = Scheduler::new(req.jobs);
    let results =
        try_verify_workspace_crates(&ws, &closure, req.target, &scheduler, cache.as_deref())
            .map_err(|message| {
                Failure::Load(LoadError::Io {
                    file: req.file.into(),
                    message,
                })
            })?
            .results;
    let unverified: Vec<String> = results
        .iter()
        .find(|r| r.crate_name == "root")
        .map(|root| {
            root.templates
                .iter()
                .filter(|t| results.iter().all(|r| !r.instantiated.contains(*t)))
                .cloned()
                .collect()
        })
        .unwrap_or_default();
    let rejected = |diagnostics| Failure::Rejected {
        diagnostics,
        unverified: unverified.clone(),
        parse_us,
        verify_us: t_ver.elapsed().as_micros(),
        std_used: std_used.clone(),
    };
    if results.iter().any(|result| !result.diagnostics.is_empty()) {
        return Err(rejected(
            results.into_iter().flat_map(|r| r.diagnostics).collect(),
        ));
    }
    crate::ws::release_verification(&mut ws);
    let mut linked_queries = 0;
    let unit = if req.artifact != pipeline::ArtifactKind::CheckOnly {
        match linked_target_program(
            &ws,
            "root",
            req.target,
            req.artifact,
            &scheduler,
            req.use_cache,
        ) {
            Ok((mut unit, stats)) => {
                for r in &results {
                    unit.roots
                        .record_crate(&ws.crates[&r.crate_name].resolved_program, r);
                }
                linked_queries = stats.fresh_queries;
                Some(unit)
            }
            Err(LinkError::Pkg(e)) => return Err(e.into()),
            Err(LinkError::Rejected(diagnostics)) => return Err(rejected(diagnostics)),
        }
    } else {
        None
    };
    let verify_us = t_ver.elapsed().as_micros();
    let mut report = Stats {
        fresh_queries: linked_queries,
        hir_fallbacks: unit
            .as_ref()
            .map_or(0, pipeline::CheckedUnit::hir_fallbacks),
        ..Stats::default()
    };
    for r in &results {
        report.total_functions += r.functions_verified;
        report.cached_hits += r.cache_hits;
        report.fresh_queries += r.fresh_queries;
        report.proven_obligations += r.proven_obligations;
        report.eliminated_bounds_checks += r.eliminated_bounds_checks;
        report.eliminated_div_checks += r.eliminated_div_checks;
    }
    let trust = Trust::of_crates(&ws, &closure).with_unverified(&unverified);
    Ok(Checked {
        trust,
        unit,
        source_map: ws.source_map,
        report,
        unverified,
        std_used,
        parse_us,
        verify_us,
    })
}
