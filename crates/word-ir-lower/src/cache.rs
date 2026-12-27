use crate::nodes::Origin;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use word_ast::{Program, Span};
use word_hir::HirProgram;
use word_ir::debug::SourceLocation;
use word_ir::reloc::{visit_origins, Fragment, OriginTable, RelocFunc};
use word_ir::{verify_module, FuncId, IrFunc, IrModule, StrId};

use crate::lower::{self, Helper, ModuleLowerCtx};
use crate::{LowerOptions, OptLevel};

pub use word_ir::reloc::FragmentCache;

mod keys;

const LOWER: &str = "WORD_LOWER_3";

#[derive(Debug, Default, Clone, Copy)]
pub struct CacheStats {
    pub lower_hits: usize,
    pub lower_runs: usize,
    pub opt_hits: usize,
    pub opt_runs: usize,
}

pub struct CompileOptions<'a> {
    pub runtime_checks: word_hir::RuntimeChecks,
    pub opts: LowerOptions,
    pub opt_level: OptLevel,
    pub track_lines: bool,
    pub contract_only: &'a BTreeSet<String>,
}

#[derive(Default)]
pub(crate) struct Origins {
    pub(crate) enabled: bool,
    pub(crate) table: OriginTable,
    pub(crate) markers: HashMap<Origin, SourceLocation>,
}

impl Origins {
    fn add(&mut self, name: String, spans: Vec<Origin>, positions: Vec<Span>) {
        let file_id = self.table.names.len() as u32;
        for (ordinal, span) in spans.into_iter().enumerate() {
            self.markers.insert(
                span,
                SourceLocation {
                    file_id,
                    line: ordinal as u32 + 1,
                },
            );
        }
        self.table.insert(name, positions);
    }

    pub(crate) fn marker(&self, id: Origin, span: &Span) -> Result<SourceLocation, String> {
        if self.enabled {
            return self
                .markers
                .get(&id)
                .copied()
                .ok_or_else(|| "lower: missing debug origin".into());
        }
        location(span).ok_or_else(|| "source line overflow".into())
    }
}

fn location(span: &Span) -> Option<SourceLocation> {
    Some(SourceLocation {
        file_id: span.file_id,
        line: u32::try_from(span.line).ok()?,
    })
}

#[derive(Default)]
pub(crate) struct Session<'a> {
    pub(crate) runtime_checks: word_hir::RuntimeChecks,
    pub(crate) expose: Option<&'a BTreeMap<String, String>>,
    pub(crate) cache: Option<&'a dyn FragmentCache>,
    pub(crate) names: Vec<String>,
    pub(crate) helpers: BTreeMap<String, Helper>,
    keys: BTreeMap<String, String>,
    layout: Option<String>,
    signatures: BTreeMap<String, Vec<u8>>,
    stats: CacheStats,
    pub(crate) origins: OriginTable,
    pending: Vec<(String, Vec<u8>)>,
}

impl Session<'_> {
    pub(crate) fn helper_key(&mut self, name: &str, target: Option<&str>) {
        if let Some(target) = target {
            if let Some(key) = self.keys.get(target).cloned() {
                self.derive(name, key.as_bytes());
            }
        } else if !self.keys.is_empty() {
            self.derive(name, b"glue");
        }
    }

    fn restore(
        &self,
        module: &mut ModuleLowerCtx,
        name: &str,
        id: FuncId,
        key: &str,
    ) -> Option<IrFunc> {
        let entry = Fragment::load(self.cache?, LOWER, key)?;
        if entry.optimization.is_some() {
            return None;
        }
        let mut reloc = entry.function;
        let externs = std::mem::take(&mut reloc.extern_sigs);
        for sig in &externs {
            if module
                .ir_externs
                .get(&sig.name)
                .is_some_and(|other| other != sig)
            {
                return None;
            }
        }
        let mut helpers = Vec::new();
        let mut functions = BTreeMap::new();
        for symbol in reloc.helpers.iter().cloned() {
            let helper = *self.helpers.get(&symbol)?;
            let idx = module
                .helpers
                .iter()
                .position(|&h| h == helper)
                .unwrap_or_else(|| {
                    helpers.push(helper);
                    module.helpers.len() + helpers.len() - 1
                });
            if functions
                .insert(symbol, FuncId(module.helper_base + idx as u32))
                .is_some()
            {
                return None;
            }
        }
        let mut strings = BTreeMap::new();
        let mut new = Vec::new();
        for literal in &reloc.literals {
            if !module.string_map.contains_key(literal) {
                strings.insert(
                    literal.clone(),
                    StrId((module.strings.len() + new.len()) as u32),
                );
                new.push(literal.clone());
            }
        }
        let f = reloc.resolve(
            name,
            id,
            |s| functions.get(s).or_else(|| module.fn_index.get(s)).copied(),
            |s| module.string_map.get(s).or_else(|| strings.get(s)).copied(),
            |s, i| module.origins.table.lookup(s, i),
        )?;
        if f.leaf_const_ret.is_some() {
            return None;
        }
        for sig in externs {
            module.ir_externs.insert(sig.name.clone(), sig);
        }
        module.helpers.extend(helpers);
        module.strings.extend(new);
        module.string_map.extend(strings);
        Some(f)
    }

    pub(crate) fn lower(
        &mut self,
        module: &mut ModuleLowerCtx,
        id: FuncId,
        make: impl FnOnce(&mut ModuleLowerCtx) -> Result<IrFunc, String>,
    ) -> Result<IrFunc, String> {
        if self.cache.is_none() {
            self.stats.lower_runs += 1;
            return make(module);
        }
        let name = &self.names[id.0 as usize];
        let key = self.keys.get(name);
        if let Some(f) = key.and_then(|key| self.restore(module, name, id, key)) {
            self.stats.lower_hits += 1;
            self.sync_helpers(module);
            return Ok(f);
        }
        self.stats.lower_runs += 1;
        module.literal_order.clear();
        module.helper_order.clear();
        let f = make(module)?;
        self.sync_helpers(module);
        if let (Some(key), Some(cache)) = (self.keys.get(&f.name), self.cache) {
            let helpers = module
                .helper_order
                .iter()
                .map(|i| self.names[i.0 as usize].clone())
                .collect();
            let function = RelocFunc::capture(
                &f,
                &self.names,
                &module.strings,
                &module.origins.table.names,
                &module.literal_order,
                helpers,
            );
            if let Some(bytes) = (Fragment {
                function,
                optimization: None,
            })
            .encode(cache, LOWER, key)
            {
                self.pending.push((key.clone(), bytes));
            }
        }
        Ok(f)
    }

    fn sync_helpers(&mut self, module: &ModuleLowerCtx) {
        while self.names.len() < module.helper_base as usize + module.helpers.len() {
            let helper = module.helpers[self.names.len() - module.helper_base as usize];
            let name = self
                .helpers
                .iter()
                .find(|(_, h)| **h == helper)
                .expect("known helper")
                .0;
            self.names.push(name.clone());
        }
    }
}

pub fn compile_cached(
    hir: &HirProgram,
    program: &Program,
    plans: &word_own::ExitPlans,
    options: CompileOptions<'_>,
    cache: &dyn FragmentCache,
) -> Result<(IrModule, CacheStats), String> {
    compile_selected(hir, program, plans, options, cache, None)
}

pub fn compile_selected(
    hir: &HirProgram,
    program: &Program,
    plans: &word_own::ExitPlans,
    options: CompileOptions<'_>,
    cache: &dyn FragmentCache,
    expose: Option<&BTreeMap<String, String>>,
) -> Result<(IrModule, CacheStats), String> {
    let mut session = Session {
        expose,
        cache: (options.runtime_checks.is_empty() && cache.enabled()).then_some(cache),
        runtime_checks: options.runtime_checks,
        ..Session::default()
    };
    let mut module = lower::assemble(
        hir,
        program,
        plans,
        options.opts,
        options.track_lines,
        options.contract_only,
        &mut session,
    )?;
    if session.cache.is_none() {
        if options.opt_level == OptLevel::Release {
            session.stats.opt_runs = module.functions.len();
        }
        return Ok((
            crate::verified(module, options.opt_level, options.contract_only)?,
            session.stats,
        ));
    }
    verify_module(&module)
        .map_err(|errs| format!("word-ir pre-opt verify failed:\n{}", errs.join("\n")))?;
    let mut optimized = Vec::new();
    if options.opt_level == OptLevel::Release {
        let candidates = module.functions.len();
        let report = word_ir_opt::opt::optimize_cached_selected(
            &mut module,
            cache,
            &session.keys,
            &session.origins,
            options.contract_only,
        )?;
        session.stats.opt_hits = report.hits;
        session.stats.opt_runs = candidates - report.hits;
        optimized = report.pending;
    }
    if options.track_lines {
        for f in &mut module.functions {
            visit_origins(f, |loc| {
                let span = session.origins.span(*loc)?;
                *loc = location(span)?;
                Some(())
            })
            .ok_or("lower: unresolved debug origin")?;
        }
    }
    verify_module(&module)
        .map_err(|errs| format!("word-ir post-opt verify failed:\n{}", errs.join("\n")))?;
    for (key, bytes) in session.pending {
        cache.store(LOWER, &key, &bytes);
    }
    for (key, bytes) in optimized {
        cache.store(word_ir::reloc::OPTIMIZATION_DOMAIN, &key, &bytes);
    }
    Ok((module, session.stats))
}
