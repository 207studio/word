use super::*;

enum Cache<'c> {
    File(Option<&'c mut word_hash::ProofCache>),
    Crate(&'c word_hash::CrateProofCache),
}

impl Cache<'_> {
    fn is_verified(&self, hash: &str) -> bool {
        match self {
            Self::File(c) => c.as_ref().is_some_and(|c| c.is_verified(hash)),
            Self::Crate(c) => c.is_verified(hash),
        }
    }

    fn mark_verified(&mut self, hash: String) {
        match self {
            Self::File(Some(c)) => c.mark_verified(hash),
            Self::File(None) => {}
            Self::Crate(c) => {
                let _ = c.mark_verified(&hash);
            }
        }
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

enum Verdict {
    Cached,
    Proven,
    Failed,
}

struct Outcome {
    unit: UnitId,
    verdict: Verdict,
    proof_digest: String,
    counts: (usize, usize, usize),
    diagnostics: Vec<Diagnostic>,
    fallbacks: usize,
}

impl Frozen<'_> {
    fn verify_unit(&self, unit: UnitId, cache: &Cache<'_>, use_cache: bool) -> Outcome {
        let f = unit.declaration(self);
        let mut cx = UnitCx::new(self);
        if let UnitId::Drop {
            index,
            instance: true,
        } = unit
        {
            cx.instance_drop = Some(&self.items.units[index].type_name);
        }
        let proof_digest = cx.proof_hash_for_fn(f);
        let (counts, verdict) = if use_cache && cache.is_verified(&proof_digest) {
            ((0, 0, 0), Verdict::Cached)
        } else {
            let counts = cx.verify_fn(unit);
            (
                counts,
                if cx.diagnostics.is_empty() {
                    Verdict::Proven
                } else {
                    Verdict::Failed
                },
            )
        };
        Outcome {
            unit,
            verdict,
            proof_digest,
            counts,
            diagnostics: cx.diagnostics,
            fallbacks: cx.fallbacks,
        }
    }
}

impl Verifier<'_> {
    pub fn verify_uncached(&mut self) -> VerifyReport {
        self.verify_selected(Cache::File(None), false, false).1
    }

    pub fn verify_modular_generics_uncached(&mut self) -> (Vec<String>, VerifyReport) {
        self.verify_selected(Cache::File(None), false, true)
    }

    pub fn verify_program(&mut self, cache: &mut ProofCache, use_cache: bool) -> VerifyReport {
        self.verify_selected(Cache::File(Some(cache)), use_cache, false)
            .1
    }

    pub fn verify_program_with_crate_cache(
        &mut self,
        cache: &CrateProofCache,
        use_cache: bool,
    ) -> VerifyReport {
        self.verify_selected(Cache::Crate(cache), use_cache, false)
            .1
    }

    pub fn verify_modular_generics(
        &mut self,
        cache: &mut ProofCache,
        use_cache: bool,
    ) -> (Vec<String>, VerifyReport) {
        self.verify_selected(Cache::File(Some(cache)), use_cache, true)
    }

    pub fn verify_modular_generics_with_crate_cache(
        &mut self,
        cache: &CrateProofCache,
        use_cache: bool,
    ) -> (Vec<String>, VerifyReport) {
        self.verify_selected(Cache::Crate(cache), use_cache, true)
    }

    fn verify_selected(
        &mut self,
        mut cache: Cache<'_>,
        use_cache: bool,
        modular: bool,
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
            cached_hits: 0,
            proven_obligations: 0,
            eliminated_bounds_checks: 0,
            eliminated_div_checks: 0,
            proof_hashes: BTreeMap::new(),
            diagnostics: cx.diagnostics,
        };
        let canonical_hir =
            matches!(self.frozen.view.program, Cow::Owned(_)) && !crate::loop_replay::enabled();
        for unit in units {
            let outcome = self
                .frozen
                .verify_unit(unit, &cache, use_cache && canonical_hir);
            let f = outcome.unit.declaration(&self.frozen);
            report
                .proof_hashes
                .insert(fn_canonical_key(f), outcome.proof_digest.clone());
            if !modular && !f.crate_name.is_empty() {
                report
                    .proof_hashes
                    .entry(f.name.clone())
                    .or_insert_with(|| outcome.proof_digest.clone());
            }
            self.fallbacks += outcome.fallbacks;
            report.proven_obligations += outcome.counts.0;
            report.eliminated_bounds_checks += outcome.counts.1;
            report.eliminated_div_checks += outcome.counts.2;
            report.diagnostics.extend(outcome.diagnostics);
            match outcome.verdict {
                Verdict::Failed => continue,
                Verdict::Cached => report.cached_hits += 1,
                Verdict::Proven if use_cache && canonical_hir => {
                    cache.mark_verified(outcome.proof_digest)
                }
                Verdict::Proven => {}
            }
            if modular {
                names.push(f.name.clone());
            }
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
