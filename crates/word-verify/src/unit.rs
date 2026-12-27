use super::*;
use crate::keys::ProofKey;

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
}

use word_hash::record::{digest, Store};

impl Cache<'_> {
    fn store(&self, frozen: &Frozen<'_>, modular: bool, count: usize) -> Option<Store> {
        let (root, owner) = match self {
            Self::File(c) => (c.as_ref()?.record_root(), ""),
            Self::Crate(c) => (c.record_root()?, c.crate_name()),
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
                owner.as_bytes(),
                &[modular as u8],
                digest("WORD_OWNERS_3", &owners.into_iter().collect::<Vec<_>>()).as_bytes(),
            ],
        );
        Some(Store::new(root, word_hash::DOMAIN_PROOF, &scope, count))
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

impl Frozen<'_> {
    fn verify_group(&self, group: &[ProofKey], store: Option<&Store>) -> Vec<Outcome> {
        let reusable = store.is_some() && group.iter().all(|key| key.reusable);
        let hits = if reusable {
            group
                .iter()
                .map(|key| {
                    let entry = store?.get(&key.digest, key.dependencies.as_bytes())?;
                    (entry.payload.len() == 64 && entry.payload.iter().all(u8::is_ascii_hexdigit))
                        .then_some(entry.counts)
                })
                .collect::<Option<Vec<_>>>()
        } else {
            None
        };
        group
            .iter()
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
                let counts = if let Some(hits) = &hits {
                    hits[i]
                } else {
                    let (obligations, bounds, divisions) = cx.verify_fn(key.unit);
                    [obligations, bounds, divisions]
                };
                let plan = (reusable && hits.is_none() && cx.diagnostics.is_empty()).then(|| {
                    let mut h = word_hash::DomainHasher::new("WORD_SYNTHESIS_3");
                    h.write_u64(cx.accepted_plans.len() as u64);
                    for plan in cx.accepted_plans {
                        h.write_str(&plan);
                    }
                    h.finish_hex()
                });
                Outcome {
                    runtime_checks: cx.runtime_checks,
                    key: key.clone(),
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
        cache: Cache<'_>,
        use_cache: bool,
        modular: bool,
        scheduler: &impl UnitScheduler,
    ) -> (Vec<String>, VerifyReport) {
        if let Err(error) = &self.frozen.view.contracts {
            let mut cx = UnitCx::new(&self.frozen);
            let owner = Owner {
                function: &error.function,
                crate_hint: &error.owner_crate,
            };
            if error.code.starts_with("E_RANGE_") || error.code.starts_with("E_PROOF") {
                cx.emit_diag(
                    error.code,
                    owner,
                    &error.span,
                    error.message.clone(),
                    None,
                    if error.code.starts_with("E_PROOF") {
                        "keep proof expressions pure and separate from runtime code".into()
                    } else {
                        "use a fixed-width integer and bounds visible before the binding".into()
                    },
                );
            } else {
                cx.report_hir_disagreement(owner, &error.span, error.message.clone());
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
        };
        let selection = match (&cache, modular) {
            (_, true) => UnitSelection::Modular(filter),
            (Cache::File(_), _) => UnitSelection::File(root),
            (Cache::Crate(_), _) => UnitSelection::Crate(filter),
        };
        let mut cx = UnitCx::new(&self.frozen);
        cx.diagnostics = self.preparation_diags.clone();
        cx.emit_item_diags(filter);
        let units = if cx
            .diagnostics
            .iter()
            .any(|d| matches!(d.code, "E_RECURSIVE_TYPE" | "E_HIR_DISAGREE"))
        {
            Vec::new()
        } else {
            cx.verify_iface_decls_and_bounds(filter);
            cx.verify_iface_impls_inner(filter, modular);
            selection.select(&mut cx)
        };
        let mut names = Vec::new();
        let mut report = VerifyReport {
            total_functions: units.len(),
            fresh_queries: cx.fresh_queries.get(),
            diagnostics: cx.diagnostics,
            ..VerifyReport::default()
        };
        let frozen = &self.frozen;
        let reusable = use_cache
            && frozen.options.is_default()
            && matches!(frozen.view.program, Cow::Owned(_))
            && !crate::loop_replay::enabled();
        let mut store = reusable
            .then(|| cache.store(frozen, modular, units.len()))
            .flatten();
        let groups = frozen.proof_groups(units);
        let weights: Vec<_> = groups
            .iter()
            .map(|group| {
                group
                    .iter()
                    .map(|key| key.unit.declaration(frozen).body.len().max(1))
                    .sum()
            })
            .collect();
        let mut outcomes: Vec<_> = scheduler
            .map(&weights, |i| {
                frozen.verify_group(&groups[i], store.as_ref())
            })
            .into_iter()
            .flatten()
            .collect();
        outcomes.sort_by_key(|outcome| outcome.key.order);
        assert_eq!(outcomes.len(), report.total_functions);
        let publish =
            report.diagnostics.is_empty() && outcomes.iter().all(|o| o.diagnostics.is_empty());
        for (index, outcome) in outcomes.into_iter().enumerate() {
            assert_eq!(index, outcome.key.order);
            let f = outcome.key.unit.declaration(frozen);
            if publish {
                if let (Some(store), Some(plan)) = (&mut store, &outcome.plan) {
                    store.put(
                        &outcome.key.digest,
                        outcome.key.dependencies.as_bytes(),
                        outcome.counts,
                        plan.as_bytes(),
                    );
                }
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
        if let Some(store) = &mut store {
            store.commit();
        }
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
