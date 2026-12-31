use super::*;
use crate::keys::{ProofGroup, ProofKey};
use word_hir::{HirExprId, HirNodeIndex, RuntimeCheck, RuntimeChecks};

pub trait UnitScheduler {
    fn map<T: Send>(&self, weights: &[usize], run: impl Fn(usize) -> T + Sync) -> Vec<T>;
}

struct Serial;

impl UnitScheduler for Serial {
    fn map<T: Send>(&self, weights: &[usize], run: impl Fn(usize) -> T + Sync) -> Vec<T> {
        (0..weights.len()).map(run).collect()
    }
}

enum Cache<'c> {
    File(Option<&'c ProofCache>),
    Crate(&'c CrateProofCache),
    Capture(&'c mut BTreeMap<String, ProofBundle>),
}

use word_hash::record::{digest, ProofBundle, Store};

impl Cache<'_> {
    fn store(
        &self,
        frozen: &Frozen<'_>,
        options: &ProofOptions,
        modular: bool,
        count: usize,
    ) -> Option<Store> {
        let (root, owner, fallback) = match self {
            Self::File(c) => (c.as_ref()?.record_root(), "", None),
            Self::Crate(c) => (c.record_root()?, c.crate_name(), c.fallback()),
            Self::Capture(_) => return None,
        };
        let owners: BTreeSet<_> = frozen
            .program
            .functions
            .iter()
            .map(|f| f.crate_name.as_bytes())
            .collect();
        let scope = digest(
            "WORD_PROOF_SCOPE_3",
            &[
                frozen.target.as_bytes(),
                options.solver_identity()?.as_bytes(),
                owner.as_bytes(),
                &[modular as u8, options.runtime_checks as u8],
                digest("WORD_OWNERS_3", &owners.into_iter().collect::<Vec<_>>()).as_bytes(),
            ],
        );
        Some(Store::new(root, word_hash::DOMAIN_PROOF, &scope, count).with_fallback(fallback))
    }
}

#[derive(Clone, Copy)]
enum UnitSelection<'a> {
    File(&'a str),
    Crate(&'a str),
    Modular(&'a str),
}

#[derive(Clone, Copy)]
pub(super) enum UnitId {
    Function(usize),
    Drop { index: usize, instance: bool },
    Modular(usize),
}

impl UnitId {
    pub(super) fn declaration<'s>(self, frozen: &'s Frozen<'_>) -> &'s FnDecl {
        match self {
            Self::Function(i) | Self::Modular(i) => &frozen.program.functions[i],
            Self::Drop { index, .. } => &frozen.items.units[index].function,
        }
    }
}

impl UnitSelection<'_> {
    fn select(self, cx: &mut UnitCx<'_, '_>) -> Vec<UnitId> {
        let mut units = Vec::new();
        let local = |root: &str, f: &FnDecl| {
            root.is_empty() || f.crate_name.is_empty() || root == f.crate_name
        };
        for (i, f) in cx.frozen.program.functions.iter().enumerate() {
            match self {
                Self::Modular(root) => {
                    if !f.type_params.is_empty() && local(root, f) {
                        if cx.can_verify_generic_modular(f) {
                            units.push(UnitId::Modular(i));
                        } else {
                            cx.check_transitive_budget(f);
                        }
                    }
                }
                Self::Crate(root) if !local(root, f) && f.mono_origin.is_none() => {}
                _ => units.push(UnitId::Function(i)),
            }
        }
        if matches!(self, Self::Modular(_)) {
            return units;
        }
        for (index, u) in cx.items.units.iter().enumerate() {
            let f = &u.function;
            let instance = matches!(self, Self::Crate(_))
                && cx.program.drops.iter().any(|d| {
                    d.mono_origin.is_some()
                        && d.type_name == u.type_name
                        && d.crate_name == f.crate_name
                });
            match self {
                Self::File(root) if f.body.is_empty() && !local(root, f) => continue,
                Self::Crate(root) if !local(root, f) && !instance && f.mono_origin.is_none() => {
                    continue
                }
                _ => units.push(UnitId::Drop { index, instance }),
            }
        }
        units
    }
}

struct Outcome {
    runtime_checks: word_hir::RuntimeChecks,
    key: ProofKey,
    cached: bool,
    counts: [usize; 3],
    fresh_queries: usize,
    diagnostics: Vec<Diagnostic>,
    fallbacks: usize,
    plan: Option<String>,
}

struct CachedPlan {
    checks: RuntimeChecks,
    used_z3: bool,
}

struct ProofMode {
    options: ProofOptions,
    environment: String,
    store: Option<Store>,
    capture: bool,
}

impl Frozen<'_> {
    fn encode_plan(
        &self,
        unit: UnitId,
        mut plan: String,
        checks: &RuntimeChecks,
        used_z3: bool,
    ) -> Option<String> {
        use std::fmt::Write;
        if self.options.z3_enabled() {
            write!(plan, " {}", u8::from(used_z3)).ok()?;
        }
        if !self.options.runtime_checks {
            return checks.is_empty().then_some(plan);
        }
        write!(plan, " {}", checks.len()).ok()?;
        for &(owner, id, check) in checks.keys() {
            let UnitId::Function(i) = unit else {
                return None;
            };
            if self.view.program.fns.get(i)?.def_id != owner {
                return None;
            }
            write!(plan, "\n{} ", id.0).ok()?;
            match check {
                RuntimeCheck::Arithmetic => plan.push('a'),
                RuntimeCheck::Index => plan.push('i'),
                RuntimeCheck::VecIndex => plan.push('v'),
                RuntimeCheck::SliceRange => plan.push('s'),
                RuntimeCheck::Narrow { min, max } => write!(plan, "n {min} {max}").ok()?,
            }
        }
        Some(plan)
    }

    fn decode_plan(
        &self,
        options: &ProofOptions,
        unit: UnitId,
        payload: &[u8],
    ) -> Option<CachedPlan> {
        let mut checks = RuntimeChecks::new();
        let mut lines = std::str::from_utf8(payload).ok()?.split('\n');
        let mut header = lines.next()?.split(' ');
        let hash = header.next()?;
        if hash.len() != 64 || !hash.bytes().all(|b| b.is_ascii_hexdigit()) {
            return None;
        }
        let used_z3 = if options.z3_enabled() {
            match header.next()? {
                "0" => false,
                "1" => true,
                _ => return None,
            }
        } else {
            false
        };
        let count = if options.runtime_checks {
            header.next()?.parse::<usize>().ok()?
        } else {
            0
        };
        if header.next().is_some() || lines.clone().count() != count {
            return None;
        }
        if count == 0 {
            return Some(CachedPlan { checks, used_z3 });
        }
        let UnitId::Function(i) = unit else {
            return None;
        };
        let typed = self.view.program.fns.get(i)?;
        let index = HirNodeIndex::for_fn(unit.declaration(self), typed).ok()?;
        for line in lines {
            let mut parts = line.split(' ');
            let id = HirExprId(parts.next()?.parse().ok()?);
            let expr = index.expr(id)?;
            let check = match parts.next()? {
                "a" => RuntimeCheck::Arithmetic,
                "i" => RuntimeCheck::Index,
                "v" => RuntimeCheck::VecIndex,
                "s" => RuntimeCheck::SliceRange,
                "n" => RuntimeCheck::Narrow {
                    min: parts.next()?.parse().ok()?,
                    max: parts.next()?.parse().ok()?,
                },
                _ => return None,
            };
            if parts.next().is_some()
                || checks
                    .insert(
                        (typed.def_id, id, check),
                        self.check_file(expr.span.file_id),
                    )
                    .is_some()
            {
                return None;
            }
        }
        Some(CachedPlan { checks, used_z3 })
    }

    fn verify_group(
        &self,
        group: &ProofGroup<'_>,
        mode: &ProofMode,
        strict: Option<&ProofMode>,
    ) -> Vec<Outcome> {
        let lookup = |source: &ProofMode, keys: &[ProofKey]| {
            let store = source.store.as_ref().filter(|_| group.reusable)?;
            keys.iter()
                .map(|key| {
                    let deps = key.dependencies.as_bytes();
                    let entry = store.get(&key.digest, deps).or_else(|| {
                        if !source.options.is_default() {
                            return None;
                        }
                        let owner = &key.unit.declaration(self).crate_name;
                        self.options.libraries.get(owner)?.get(&key.digest, deps)
                    })?;
                    let plan = self.decode_plan(&source.options, key.unit, &entry.payload)?;
                    Some((entry.counts, plan))
                })
                .collect::<Option<Vec<_>>>()
        };
        let (keys, mut hits) = strict
            .filter(|_| group.reusable)
            .and_then(|source| {
                let keys = group.keys(&source.environment);
                let hits = lookup(source, &keys)?;
                Some((keys, Some(hits)))
            })
            .unwrap_or_else(|| {
                let keys = group.keys(&mode.environment);
                let hits = lookup(mode, &keys);
                (keys, hits)
            });
        let reusable = (mode.store.is_some() || mode.capture) && group.reusable;
        keys.into_iter()
            .enumerate()
            .map(|(i, key)| {
                let mut cx = UnitCx::new(self);
                if let UnitId::Drop {
                    index,
                    instance: true,
                } = key.unit
                {
                    cx.instance_drop = Some(&self.items.units[index].type_name);
                }
                let counts = if let Some(hits) = &mut hits {
                    if hits[i].1.used_z3 {
                        self.options.reuse_z3_proof();
                    }
                    cx.runtime_checks = std::mem::take(&mut hits[i].1.checks);
                    hits[i].0
                } else {
                    cx.written_first = !crate::loop_replay::enabled();
                    let mut result = cx.verify_with_aliases(key.unit, key.aliases.clone());
                    if cx.work.exhausted().is_none()
                        && cx.deferred_discovery
                        && (!cx.diagnostics.is_empty()
                            || !cx.runtime_checks.is_empty()
                            || cx.unmodeled_assumption)
                    {
                        cx = UnitCx {
                            work: cx.work,
                            fresh_queries: cx.fresh_queries,
                            used_z3: cx.used_z3,
                            instance_drop: cx.instance_drop,
                            ..UnitCx::new(self)
                        };
                        result = cx.verify_with_aliases(key.unit, key.aliases.clone());
                    }
                    let (obligations, bounds, divisions) = result;
                    [obligations, bounds, divisions]
                };
                let plan = if reusable && hits.is_none() && cx.diagnostics.is_empty() {
                    let mut h = word_hash::DomainHasher::new("WORD_SYNTHESIS_3");
                    h.write_u64(cx.accepted_plans.len() as u64);
                    for plan in cx.accepted_plans {
                        h.write_str(&plan);
                    }
                    self.encode_plan(
                        key.unit,
                        h.finish_hex(),
                        &cx.runtime_checks,
                        cx.used_z3.get(),
                    )
                } else {
                    None
                };
                Outcome {
                    runtime_checks: cx.runtime_checks,
                    key,
                    cached: hits.is_some(),
                    counts,
                    fresh_queries: cx.fresh_queries.get(),
                    diagnostics: cx.diagnostics,
                    fallbacks: cx.fallbacks,
                    plan,
                }
            })
            .collect()
    }
}

impl Verifier<'_> {
    pub fn verify_library(
        &mut self,
        bundles: &mut BTreeMap<String, ProofBundle>,
        scheduler: &impl UnitScheduler,
    ) -> VerifyReport {
        self.verify_selected(Cache::Capture(bundles), true, false, scheduler)
            .1
    }

    pub fn verify_scheduled(
        &mut self,
        cache: Option<&mut ProofCache>,
        scheduler: &impl UnitScheduler,
    ) -> VerifyReport {
        self.verify_selected(
            Cache::File(cache.as_deref()),
            cache.is_some(),
            false,
            scheduler,
        )
        .1
    }

    pub fn verify_crate_scheduled(
        &mut self,
        cache: &CrateProofCache,
        use_cache: bool,
        scheduler: &impl UnitScheduler,
    ) -> VerifyReport {
        self.verify_selected(Cache::Crate(cache), use_cache, false, scheduler)
            .1
    }

    pub fn verify_uncached(&mut self) -> VerifyReport {
        self.verify_scheduled(None, &Serial)
    }

    pub fn verify_modular_generics_uncached(&mut self) -> (Vec<String>, VerifyReport) {
        self.verify_selected(Cache::File(None), false, true, &Serial)
    }

    pub fn verify_program(&mut self, cache: &mut ProofCache, use_cache: bool) -> VerifyReport {
        self.verify_scheduled(use_cache.then_some(cache), &Serial)
    }

    pub fn verify_program_with_crate_cache(
        &mut self,
        cache: &CrateProofCache,
        use_cache: bool,
    ) -> VerifyReport {
        self.verify_crate_scheduled(cache, use_cache, &Serial)
    }

    pub fn verify_modular_generics(
        &mut self,
        cache: &mut ProofCache,
        use_cache: bool,
    ) -> (Vec<String>, VerifyReport) {
        self.verify_selected(Cache::File(Some(cache)), use_cache, true, &Serial)
    }

    pub fn verify_modular_generics_with_crate_cache(
        &mut self,
        cache: &CrateProofCache,
        use_cache: bool,
    ) -> (Vec<String>, VerifyReport) {
        self.verify_selected(Cache::Crate(cache), use_cache, true, &Serial)
    }

    fn verify_selected(
        &mut self,
        mut cache: Cache<'_>,
        use_cache: bool,
        modular: bool,
        scheduler: &impl UnitScheduler,
    ) -> (Vec<String>, VerifyReport) {
        let view = &self.frozen.view;
        let mut errors = view
            .program
            .errors
            .iter()
            .filter(|e| e.code == "E_OPAQUE_FIELD_IN_CONTRACT")
            .chain(view.contracts.as_ref().err())
            .peekable();
        if errors.peek().is_some() {
            let mut cx = UnitCx::new(&self.frozen);
            for error in errors {
                let owner = Owner {
                    function: &error.function,
                    crate_hint: &error.owner_crate,
                };
                let hint = match error.code {
                    "E_OPAQUE_FIELD_IN_CONTRACT" => {
                        "expose a `model` property on the opaque struct instead of accessing private fields"
                    }
                    "E_OLD_POSITION" => "use old on a parameter value in a postcondition",
                    "E_CONTRACT_UNDECIDABLE" => "use a defined, well-typed specification expression",
                    "E_POSTCOND_UNPROVEN" => "use ret and the function's parameters in postconditions",
                    "E_TYPE_MISMATCH" => "use operands of compatible types",
                    "E_PROOF_PURITY" => "use a pure non-recursive single-return function or mark helper as `ghost fn`",
                    code if code.starts_with("E_PROOF") => {
                        "keep proof expressions pure and separate from runtime code"
                    }
                    code if code.starts_with("E_RANGE_") => {
                        "use a fixed-width integer and bounds visible before the binding"
                    }
                    _ => {
                        cx.report_hir_disagreement(owner, &error.span, error.message.clone());
                        continue;
                    }
                };
                cx.emit_diag(
                    error.code,
                    owner,
                    &error.span,
                    error.message.clone(),
                    None,
                    hint.into(),
                );
            }
            return (
                Vec::new(),
                VerifyReport {
                    diagnostics: cx.diagnostics,
                    ..VerifyReport::default()
                },
            );
        }
        self.prepare();
        let root = &self.frozen.cap_policy.crate_name;
        let filter = match &cache {
            Cache::File(_) if !modular => "",
            Cache::File(_) => root,
            Cache::Crate(c) => c.crate_name(),
            Cache::Capture(_) => root,
        };
        let selection = match (&cache, modular) {
            (_, true) => UnitSelection::Modular(filter),
            (Cache::File(_), _) => UnitSelection::File(root),
            (Cache::Crate(_), _) => UnitSelection::Crate(filter),
            (Cache::Capture(_), _) if root.is_empty() => UnitSelection::File(root),
            (Cache::Capture(_), _) => UnitSelection::Crate(root),
        };
        let frozen = &self.frozen;
        let reusable = use_cache
            && matches!(frozen.view.program, Cow::Owned(_))
            && !crate::loop_replay::enabled();
        let mut declarations = (reusable
            && (!frozen.program.ifaces.is_empty()
                || !frozen.program.iface_impls.is_empty()
                || !frozen.program.extern_fns.is_empty()))
        .then(|| cache.store(frozen, &frozen.options, modular, 1))
        .flatten()
        .map(|store| {
            let (key, context) = frozen.declaration_key(filter, modular);
            (store, key, context)
        });
        let mut cx = UnitCx::new(&self.frozen);
        cx.diagnostics = self.preparation_diags.clone();
        cx.emit_item_diags(filter);
        let units = if cx.diagnostics.iter().any(|d| {
            matches!(
                d.code,
                "E_RECURSIVE_TYPE" | "E_HIR_DISAGREE" | "E_VERIFY_BUDGET"
            )
        }) {
            Vec::new()
        } else {
            let hit = declarations.as_ref().is_some_and(|(store, key, context)| {
                store
                    .get(key, context.as_bytes())
                    .is_some_and(|entry| entry.payload == b"checked")
            });
            if modular {
                cx.check_callback_effects(filter);
            }
            if !hit {
                cx.verify_iface_decls_and_bounds(filter);
                cx.verify_iface_impls_inner(filter, modular);
                cx.verify_extern_contracts(filter);
                if cx.diagnostics.is_empty()
                    && cx.warnings.is_empty()
                    && !frozen.options.used_z3()
                    && cx.fresh_queries.get() > 0
                {
                    if let Some((store, key, context)) = &mut declarations {
                        store.put(key, context.as_bytes(), [0; 3], b"checked");
                        store.commit();
                    }
                }
            }
            selection.select(&mut cx)
        };
        if !frozen.call_graph.recursive_sccs.is_empty() {
            let unbounded = frozen.call_graph.stack_assumptions(&frozen.items);
            for unit in &units {
                let f = unit.declaration(frozen);
                if unbounded.contains(&fn_canonical_key(f)) {
                    cx.emit_fn_diag(
                        f,
                        "W_STACK_BOUND",
                        &f.span,
                        format!(
                            "recursion in `{}` relies on the runtime stack bound",
                            f.name
                        ),
                        None,
                        "bound the decreasing measure to 256 or less, or use iteration".into(),
                    );
                }
            }
        }
        let mut names = Vec::new();
        let mut report = VerifyReport {
            total_functions: units.len(),
            fresh_queries: cx.fresh_queries.get(),
            diagnostics: cx.diagnostics,
            warnings: cx.warnings,
            ..VerifyReport::default()
        };
        let mode = |options: ProofOptions| ProofMode {
            store: reusable
                .then(|| cache.store(frozen, &options, modular, units.len()))
                .flatten(),
            environment: frozen.environment(&options),
            capture: reusable && matches!(cache, Cache::Capture(_)) && options.is_default(),
            options,
        };
        let strict =
            (reusable && !frozen.options.is_default()).then(|| mode(ProofOptions::default()));
        let mut requested = mode(frozen.options.clone());
        let groups = frozen.proof_groups(units);
        let weights: Vec<_> = groups.iter().map(|group| group.weight).collect();
        let mut outcomes: Vec<_> = scheduler
            .map(&weights, |i| {
                frozen.verify_group(&groups[i], &requested, strict.as_ref())
            })
            .into_iter()
            .flatten()
            .collect();
        outcomes.sort_by_key(|outcome| outcome.key.order);
        assert_eq!(outcomes.len(), report.total_functions);
        for (index, outcome) in outcomes.into_iter().enumerate() {
            assert_eq!(index, outcome.key.order);
            let f = outcome.key.unit.declaration(frozen);
            if let (Cache::Capture(bundles), Some(plan)) = (&mut cache, &outcome.plan) {
                bundles.entry(f.crate_name.clone()).or_default().put(
                    &outcome.key.digest,
                    outcome.key.dependencies.as_bytes(),
                    outcome.counts,
                    plan.as_bytes(),
                );
            }
            if let (Some(store), Some(plan)) = (&mut requested.store, &outcome.plan) {
                store.put(
                    &outcome.key.digest,
                    outcome.key.dependencies.as_bytes(),
                    outcome.counts,
                    plan.as_bytes(),
                );
            }
            report
                .proof_hashes
                .insert(fn_canonical_key(f), outcome.key.digest.clone());
            if !modular && !f.crate_name.is_empty() {
                report
                    .proof_hashes
                    .entry(f.name.clone())
                    .or_insert(outcome.key.digest);
            }
            self.fallbacks += outcome.fallbacks;
            report.runtime_checks.extend(outcome.runtime_checks);
            report.proven_obligations += outcome.counts[0];
            report.eliminated_bounds_checks += outcome.counts[1];
            report.eliminated_div_checks += outcome.counts[2];
            report.fresh_queries += outcome.fresh_queries;
            report.cached_hits += usize::from(outcome.cached);
            if modular && outcome.diagnostics.is_empty() {
                names.push(f.name.clone());
            }
            report.diagnostics.extend(outcome.diagnostics);
        }
        if let Some(store) = &mut requested.store {
            store.commit();
            if let Cache::File(Some(file)) = cache {
                let _ = file.save();
            }
        }
        let mut effects = BTreeSet::new();
        let mut seen = BTreeSet::new();
        report.diagnostics.retain(|d| {
            if let Some(effect) = d.effect() {
                return effects.insert((
                    d.owner_crate.clone(),
                    d.function.clone(),
                    effect.to_owned(),
                ));
            }
            d.code != "E_PRECOND_FAIL"
                || seen.insert((
                    d.code,
                    d.owner_crate.clone(),
                    d.function.clone(),
                    d.span.file_id,
                    d.line,
                    d.col,
                    d.message.clone(),
                ))
        });
        (names, report)
    }
}

#[test]
fn frozen_is_sync_and_outcomes_are_send() {
    fn assert_sync<T: Sync>() {}
    fn assert_send<T: Send>() {}
    assert_sync::<Frozen<'_>>();
    assert_send::<Outcome>();
}
