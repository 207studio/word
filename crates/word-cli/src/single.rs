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
use crate::{load_source_with_imports, pipeline, LoadError};

pub(crate) mod dependencies;
mod imports;
mod verification;
pub use verification::{verify, Verification};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum CacheMode {
    All,
    SeedOnly,
    Off,
}

impl CacheMode {
    pub const HELP: &str = "--no-user-cache skips user cache reads and writes while retaining read-only seeded stdlib proofs.
--no-cache disables both caches.";

    pub fn flag(&mut self, arg: &str) -> bool {
        match arg {
            "--no-cache" => *self = Self::Off,
            "--no-user-cache" => {
                if *self == Self::All {
                    *self = Self::SeedOnly;
                }
            }
            _ => return false,
        }
        true
    }
}

impl From<bool> for CacheMode {
    fn from(enabled: bool) -> Self {
        if enabled {
            Self::All
        } else {
            Self::Off
        }
    }
}

pub struct Request<'a> {
    pub proof: word_verify::ProofOptions,
    pub file: &'a str,
    pub target: &'a str,
    pub std_dir: Option<&'a Path>,
    pub cache_mode: CacheMode,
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
    pub unit: pipeline::CheckedUnit,
    pub source_map: word_ast::SourceMap,
    pub report: Stats,
    pub unverified: Vec<String>,
    pub std_used: Option<String>,
    pub parse_us: u128,
    pub verify_us: u128,
    pub trust: Trust,
}

pub struct RejectionStats {
    pub parse_us: u128,
    pub verify_us: u128,
    pub counts: Option<[usize; 3]>,
}

pub enum Failure {
    Load(LoadError),
    Rejected {
        trust: Box<Trust>,
        stats: Box<RejectionStats>,
        diagnostics: Vec<Diagnostic>,
        unverified: Vec<String>,
        std_used: Option<String>,
    },
}

impl From<PkgError> for Failure {
    fn from(error: PkgError) -> Self {
        Self::Load(LoadError::pkg(error))
    }
}

pub fn cache_root(enabled: bool) -> Option<std::path::PathBuf> {
    if !enabled {
        return None;
    }
    word_hash::record::root()
        .inspect_err(|error| {
            static WARN: std::sync::Once = std::sync::Once::new();
            WARN.call_once(|| {
                let path = std::env::var_os("WORD_CACHE_DIR")
                    .map_or_else(|| "default".into(), |p| p.to_string_lossy().into_owned());
                eprintln!("warning: cannot use WORD_CACHE_DIR '{path}' ({error}), continuing without cache");
            });
        })
        .ok()
}

pub fn inspect(req: Request) -> Result<Checked, Failure> {
    let t_parse = Instant::now();
    match imports::load_input(&req, None)? {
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

pub fn check_input(
    req: &Request,
    replacement: Option<&str>,
    reuse_summary: bool,
) -> Result<Checked, Failure> {
    let t_parse = Instant::now();
    match imports::load_input(req, replacement)? {
        Some(loaded) => check_std_input(req, loaded, t_parse.elapsed().as_micros(), reuse_summary),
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
    let trust = Trust::of_program(&program)
        .with_calls(&program, &source_map)
        .with_input(req.file, &program);
    let rejected = |diagnostics: Vec<Diagnostic>,
                    unverified: Vec<String>,
                    report: Option<&word_verify::VerifyReport>,
                    prior_queries: usize| Failure::Rejected {
        stats: Box::new(RejectionStats {
            parse_us,
            verify_us: t_ver.elapsed().as_micros(),
            counts: report.map(|r| {
                [
                    r.total_functions,
                    r.cached_hits,
                    r.fresh_queries + prior_queries,
                ]
            }),
        }),
        trust: Box::new(
            trust
                .clone()
                .with_warnings(report.map_or(&[], |r| r.warnings.as_slice()))
                .with_unverified(&unverified)
                .with_proof(&req.proof, 0),
        ),
        diagnostics,
        unverified,
        std_used: None,
    };
    let templates = pipeline::generic_templates(&program);
    let mut cache = cache_root(req.cache_mode == CacheMode::All)
        .and_then(|path| path.to_str().map(ProofCache::load));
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
            let mut verifier = Verifier::new_for_target(&raw_resolved, req.target)
                .with_options(&req.proof)
                .with_sourcemap(&source_map);
            let (verified_fns, mut mod_report) = match cache.as_mut() {
                Some(cache) => verifier.verify_modular_generics(cache, true),
                None => verifier.verify_modular_generics_uncached(),
            };
            modular_queries = mod_report.fresh_queries;
            if !mod_report.diagnostics.is_empty() {
                pipeline::order_diagnostics(
                    &mut mod_report.diagnostics,
                    &raw_resolved,
                    &source_map,
                );
                return Err(rejected(
                    std::mem::take(&mut mod_report.diagnostics),
                    Vec::new(),
                    Some(&mod_report),
                    0,
                ));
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
        &req.proof,
    )
    .map_err(|d| rejected(d, Vec::new(), None, 0))?;
    let mut covered = pipeline::instantiated_templates(&program.program);
    covered.extend(modular_verified.iter().cloned());
    let unverified: Vec<String> = templates.difference(&covered).cloned().collect();
    let (unit, report) = pipeline::CheckedUnit::verify(
        program,
        req.target,
        &source_map,
        policy,
        cache.as_mut(),
        &Scheduler::new(req.jobs).with_proof(&req.proof),
    )
    .map_err(|mut report| {
        rejected(
            std::mem::take(&mut report.diagnostics),
            unverified.clone(),
            Some(&report),
            modular_queries,
        )
    })?;
    let mut unit = unit
        .select(req.artifact, &source_map)
        .map_err(|diagnostics| {
            rejected(
                diagnostics,
                unverified.clone(),
                Some(&report),
                modular_queries,
            )
        })?;
    unit.roots.record_declarations(&declared);
    unit.roots.check.extend(modular_verified);
    let trust = trust
        .union(Trust::of_program(unit.program()))
        .for_unit(&unit)
        .with_warnings(&report.warnings)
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
        unit,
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
    check_std_input(req, loaded, parse_us, false)
}

fn check_std_input(
    req: &Request,
    loaded: LoadedWorkspace,
    parse_us: u128,
    reuse_summary: bool,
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
    let (cache, proof) = crate::ws::ProofLayers::prepare(
        &mut ws,
        &closure,
        req.cache_mode,
        std_used.as_deref(),
        &req.proof,
    );
    let scheduler = Scheduler::new(req.jobs).with_proof(&proof);
    let artifact = match req.artifact {
        pipeline::ArtifactKind::CheckOnly => pipeline::ArtifactKind::build(req.target, false),
        kind => kind,
    };
    let linked = linked_target_program(&ws, "root", req.target, artifact, &scheduler, &cache);
    let cached = cache
        .dir
        .as_deref()
        .filter(|_| {
            reuse_summary
                && linked.is_ok()
                && req.proof.is_default()
                && artifact == pipeline::ArtifactKind::build(req.target, false)
        })
        .and_then(|dir| verification::resolved_summary(&ws, dir));
    let linked = match (linked, cached) {
        (Ok((unit, stats)), Some((mut report, trust))) => {
            report.fresh_queries = stats.fresh_queries;
            report.hir_fallbacks = unit.hir_fallbacks();
            return Ok(Checked {
                trust,
                unit,
                source_map: ws.source_map,
                report,
                unverified: Vec::new(),
                std_used,
                parse_us,
                verify_us: t_ver.elapsed().as_micros(),
            });
        }
        (linked, _) => linked,
    };
    let root_error = matches!(&linked, Err(LinkError::Rejected(diagnostics))
        if diagnostics.iter().any(|d| d.owner_crate == "root" && d.cause == word_verify::DiagCause::Semantic));
    let results = if root_error {
        Vec::new()
    } else {
        dependencies::verify(&ws, &closure, req.target, &scheduler, &cache).map_err(|message| {
            Failure::Load(LoadError::Io {
                file: req.file.into(),
                message,
            })
        })?
    };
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
    let trust = Trust::of_workspace(&ws, &closure, std_used.as_deref().map(Path::new))
        .with_unverified(&unverified)
        .with_check_origins(&results)
        .with_crate_checks(results.iter().map(|r| r.runtime_checks).sum());
    let trust = results
        .iter()
        .fold(trust, |t, r| t.with_warnings(&r.warnings));
    let counts = (!results.is_empty()).then(|| {
        [
            results.iter().map(|r| r.functions_verified).sum(),
            results.iter().map(|r| r.cache_hits).sum(),
            results.iter().map(|r| r.fresh_queries).sum(),
        ]
    });
    let rejected = |diagnostics| Failure::Rejected {
        stats: Box::new(RejectionStats {
            counts,
            parse_us,
            verify_us: t_ver.elapsed().as_micros(),
        }),
        trust: Box::new(trust.clone().with_proof(&proof, 0)),
        diagnostics,
        unverified: unverified.clone(),
        std_used: std_used.clone(),
    };
    if results.iter().any(|result| !result.diagnostics.is_empty()) {
        return Err(rejected(
            results.into_iter().flat_map(|r| r.diagnostics).collect(),
        ));
    }
    crate::ws::release_verification(&mut ws);
    let failure = |error| match error {
        LinkError::Pkg(e) => e.into(),
        LinkError::Rejected(diagnostics) => rejected(diagnostics),
    };
    let (mut unit, stats) = linked.map_err(failure)?;
    for r in &results {
        unit.roots
            .record_crate(&ws.crates[&r.crate_name].resolved_program, r);
    }
    let mut report = Stats {
        fresh_queries: stats.fresh_queries,
        hir_fallbacks: unit.hir_fallbacks(),
        ..Stats::default()
    };
    #[cfg(unix)]
    if req.artifact == pipeline::ArtifactKind::CheckOnly {
        report.fresh_queries +=
            crate::test::verify_roots(&ws, "root", &scheduler, &cache).map_err(failure)?;
    }
    for r in &results {
        report.total_functions += r.functions_verified;
        report.cached_hits += r.cache_hits;
        report.fresh_queries += r.fresh_queries;
        report.proven_obligations += r.proven_obligations;
        report.eliminated_bounds_checks += r.eliminated_bounds_checks;
        report.eliminated_div_checks += r.eliminated_div_checks;
    }
    let verify_us = t_ver.elapsed().as_micros();
    let trust = trust.for_unit(&unit);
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
