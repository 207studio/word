use std::path::Path;
use std::process;
use std::time::Instant;

use word_ast::ast;
use word_hash::ProofCache;
use word_hir::HirProgram;
use word_pkg::PkgError;
use word_verify::{Diagnostic, Verifier};

use crate::json::{emit_human_diag, emit_pkg_error};
use crate::link::{linked_target_program, LinkError};
use crate::link::CacheDir;
use crate::load::{self, LoadedWorkspace};
use crate::trust::Trust;
use crate::ws::{default_jobs, verify_workspace_crates};
use crate::{load_program_with_imports, pipeline, LoadError};

pub struct Request<'a> {
    pub file: &'a str,
    pub target: &'a str,
    pub std_dir: Option<&'a Path>,
    pub use_cache: bool,
    pub link: bool,
    pub export_pub: bool,
}

#[derive(Default)]
pub struct Stats {
    pub total_functions: usize,
    pub cached_hits: usize,
    pub proven_obligations: usize,
    pub eliminated_bounds_checks: usize,
    pub eliminated_div_checks: usize,
}

pub struct Checked {
    pub program: ast::Program,
    pub source_map: word_ast::SourceMap,
    pub hir: Option<HirProgram>,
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

pub fn check(req: &Request) -> Result<Checked, Failure> {
    let t_parse = Instant::now();
    match load::single_file(req.file, req.target, req.std_dir)? {
        Some(loaded) => check_std(req, loaded, t_parse.elapsed().as_micros()),
        None => {
            let (program, source_map) = load_program_with_imports(req.file).map_err(Failure::Load)?;
            check_plain(req, program, source_map, t_parse)
        }
    }
}

pub fn check_plain(
    req: &Request,
    program: ast::Program,
    source_map: word_ast::SourceMap,
    t_parse: Instant,
) -> Result<Checked, Failure> {
    let parse_us = t_parse.elapsed().as_micros();

    let t_ver = Instant::now();
    let rejected = |diagnostics: Vec<Diagnostic>| Failure::Rejected {
        diagnostics,
        parse_us,
        verify_us: t_ver.elapsed().as_micros(),
        std_used: None,
    };
    let templates = pipeline::generic_templates(&program);
    let cache_dir = CacheDir::new(req.use_cache, Path::new(".wordcache"))
        .map_err(|message| Failure::Load(LoadError::Io { file: req.file.into(), message }))?;
    let mut cache = ProofCache::load(&cache_dir.path().to_string_lossy());
    let mut modular_verified = std::collections::BTreeSet::new();
    if program.functions.iter().any(|f| !f.type_params.is_empty())
        || program.structs.iter().any(|s| !s.type_params.is_empty())
        || program.enums.iter().any(|e| !e.type_params.is_empty())
        || program.drops.iter().any(|d| !d.type_params.is_empty())
        || !program.iface_impls.is_empty()
        || !program.ifaces.is_empty()
    {
        let mut raw_resolved = program.clone();
        if word_surface::resolve_surface(&mut raw_resolved).is_ok() {
            let (verified_fns, mod_report) = Verifier::new_for_target(&raw_resolved, req.target)
                .with_sourcemap(&source_map)
                .verify_modular_generics(&mut cache, req.use_cache);
            if !mod_report.diagnostics.is_empty() {
                return Err(rejected(mod_report.diagnostics));
            }
            for name in verified_fns {
                let bare = name.rsplit("::").next().unwrap_or(&name);
                modular_verified.insert(format!("fn {}", bare));
            }
        }
    }
    let declared = program;
    let program =
        pipeline::monomorphize(&declared, pipeline::diag_file(&declared, req.file), "")
            .map_err(|d| rejected(vec![*d]))?;
    let mut covered = pipeline::instantiated_templates(&program);
    covered.extend(modular_verified);
    let unverified: Vec<String> = templates.difference(&covered).cloned().collect();
    let hir = word_hir::build_hir(&program);
    let report = Verifier::new_with_hir(&program, &hir, req.target)
        .with_sourcemap(&source_map)
        .verify_program(&mut cache, req.use_cache);
    if !report.diagnostics.is_empty() {
        return Err(rejected(report.diagnostics));
    }
    if req.use_cache {
        let _ = cache.save();
    }
    let trust = Trust::of_program(&declared)
        .union(Trust::of_program(&program))
        .with_unverified(&unverified);
    Ok(Checked {
        trust,
        verify_us: t_ver.elapsed().as_micros(),
        report: Stats {
            total_functions: report.total_functions,
            cached_hits: report.cached_hits,
            proven_obligations: report.proven_obligations,
            eliminated_bounds_checks: report.eliminated_bounds_checks,
            eliminated_div_checks: report.eliminated_div_checks,
        },
        program,
        source_map,
        hir: Some(hir),
        unverified,
        std_used: None,
        parse_us,
    })
}

fn check_std(req: &Request, loaded: LoadedWorkspace, parse_us: u128) -> Result<Checked, Failure> {
    let LoadedWorkspace { ws, std_used } = loaded;
    let t_ver = Instant::now();
    let closure = ws.graph.transitive_closure("root")?;
    if let Some(dep) = closure
        .iter()
        .find(|c| !ws.graph.crate_supports_target(c, req.target))
    {
        return Err(PkgError::new(
            word_pkg::PkgErrorCode::TargetUnsupported,
            format!("std crate '{}' does not support target '{}'", dep, req.target),
        )
        .with_crate(dep)
        .into());
    }
    let summary = verify_workspace_crates(&ws, &closure, req.target, default_jobs(), req.use_cache);
    let verify_us = t_ver.elapsed().as_micros();
    if !summary.is_ok() {
        return Err(Failure::Rejected {
            diagnostics: summary.results.into_iter().flat_map(|r| r.diagnostics).collect(),
            parse_us,
            verify_us,
            std_used,
        });
    }
    let mut report = Stats::default();
    for r in &summary.results {
        report.total_functions += r.functions_verified;
        report.cached_hits += r.cache_hits;
        report.proven_obligations += r.proven_obligations;
        report.eliminated_bounds_checks += r.eliminated_bounds_checks;
        report.eliminated_div_checks += r.eliminated_div_checks;
    }
    let unverified: Vec<String> = summary
        .results
        .iter()
        .find(|r| r.crate_name == "root")
        .map(|root| {
            root.templates
                .iter()
                .filter(|t| summary.results.iter().all(|r| !r.instantiated.contains(*t)))
                .cloned()
                .collect()
        })
        .unwrap_or_default();
    let program = if req.link {
        match linked_target_program(&ws, "root", req.target, req.export_pub) {
            Ok((p, _)) => p,
            Err(LinkError::Pkg(e)) => return Err(e.into()),
            Err(LinkError::Mono(d)) => {
                return Err(Failure::Rejected {
                    diagnostics: vec![*d],
                    parse_us,
                    verify_us,
                    std_used,
                })
            }
        }
    } else {
        ast::Program::default()
    };
    let trust = Trust::of_crates(&ws, &closure).with_unverified(&unverified);
    Ok(Checked {
        trust,
        program,
        source_map: ws.source_map,
        hir: None,
        report,
        unverified,
        std_used,
        parse_us,
        verify_us,
    })
}

pub fn std_program(
    file: &str,
    target: &str,
    std_dir: Option<&Path>,
    agent_fmt: bool,
) -> Option<ast::Program> {
    let exit_pkg = |e: PkgError| -> ! {
        emit_pkg_error(&e, agent_fmt);
        process::exit(2);
    };
    let loaded = match load::single_file(file, target, std_dir) {
        Ok(l) => l?,
        Err(e) => exit_pkg(e),
    };
    match linked_target_program(&loaded.ws, "root", target, false) {
        Ok((p, _)) => Some(p),
        Err(LinkError::Pkg(e)) => exit_pkg(e),
        Err(LinkError::Mono(d)) => {
            emit_human_diag(&d);
            process::exit(1);
        }
    }
}
