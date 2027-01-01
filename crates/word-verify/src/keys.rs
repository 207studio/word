use crate::unit::UnitId;
use crate::{
    cap_policy_hash, fn_canonical_key, loop_plan, CallGraph, Frozen, ProofOptions, UnitCx,
    RULES_VERSION,
};
use std::collections::{BTreeMap, BTreeSet};
use word_ast::{FnDecl, NodeKey, Type};
use word_hash::{
    proof_name, record, target_data_model, DependencyKind, DomainHasher, ProofBody, ProofTypes,
    DOMAIN_PROOF, SCHEMA_VERSION,
};
use word_hir::{DefId, HirCallTarget, HirExprKind, HirFn, HirTy};

mod captures;
mod opaque;

pub(crate) struct ProofKey {
    pub unit: UnitId,
    pub aliases: ProofTypes,
    pub order: usize,
    pub digest: String,
    pub dependencies: String,
}

pub(crate) struct ProofGroup<'a> {
    members: Vec<(usize, Member<'a>)>,
    pub weight: usize,
    pub reusable: bool,
}

type ProjectedBorrows = (crate::prov::Placement, BTreeSet<String>);

#[derive(Default)]
struct ProofReads {
    summaries: BTreeMap<(String, Option<String>), String>,
    spec_calls: BTreeSet<String>,
    projections: BTreeMap<DefId, Projection>,
    projected: BTreeMap<String, ProjectedBorrows>,
}

enum Projection {
    Unused,
    Body(String),
    Incomplete,
}

struct Member<'a> {
    unit: UnitId,
    aliases: ProofTypes,
    name: String,
    identity: String,
    body: String,
    interface: String,
    kind: &'static str,
    owner: &'a str,
    budget: String,
    dependencies: String,
    calls: BTreeSet<String>,
    reusable: bool,
}

fn node(h: &mut DomainHasher, node: &NodeKey) {
    h.write_u64(node.expansion_role.clone() as u64);
    let path = node.lexical_child_path.get(1..).unwrap_or_default();
    h.write_u64(path.len() as u64);
    for &part in path {
        h.write_u64(part.into());
    }
}

fn exits(
    h: &mut DomainHasher,
    f: &FnDecl,
    plans: &word_own::BodyPlan,
    aliases: &ProofTypes,
    exchange: bool,
) {
    h.write_tag("ExitPlan");
    h.write_u64(plans.len() as u64);
    for plan in plans.values() {
        node(h, &plan.edge);
        h.write_u64(plan.kind as u64);
        let flags = if exchange {
            &[][..]
        } else {
            plan.live_flags.as_slice()
        };
        for nodes in [plan.transfer.as_slice(), flags] {
            h.write_u64(nodes.len() as u64);
            for n in nodes {
                node(h, n);
            }
        }
        h.write_u64(plan.cleanup_lifo.len() as u64);
        for action in &plan.cleanup_lifo {
            node(h, &action.binding);
            h.write_str(aliases.ty(&action.type_key));
        }
        h.write_u64(plan.writebacks.len() as u64);
        for name in &plan.writebacks {
            let param = f.params.iter().position(|p| p.name == *name);
            h.write_u64(param.map_or(u64::MAX, |i| i as u64));
        }
    }
}

fn optional(h: &mut DomainHasher, value: Option<&str>) {
    h.write_bool(value.is_some());
    if let Some(s) = value {
        h.write_str(s);
    }
}

impl UnitCx<'_, '_> {
    fn projection_digest(&self, id: DefId) -> Projection {
        let hir = &self.view.program;
        let Ok(i) = hir.fns.binary_search_by_key(&id, |f| f.def_id) else {
            return if hir.extern_by_def(id).is_some() {
                Projection::Unused
            } else {
                Projection::Incomplete
            };
        };
        let getter = &hir.fns[i];
        if !self.owned_projection(getter) {
            return Projection::Unused;
        }
        let Some(f) = self.program.functions.get(i) else {
            return Projection::Incomplete;
        };
        let mut input = ProofBody::new(f, f.mono_origin.as_deref(), &hir.defs);
        if f.name != getter.name
            || f.crate_name != getter.crate_name
            || self.typed_body(UnitId::Function(i), &mut input).is_none()
        {
            return Projection::Incomplete;
        }
        let inputs = self.program_index.proof_inputs(input, &BTreeSet::new());
        if inputs.complete {
            Projection::Body(record::digest(
                "WORD_PROJECTION_3",
                &[inputs.body.as_bytes(), inputs.dependencies.as_bytes()],
            ))
        } else {
            Projection::Incomplete
        }
    }

    fn descent_dependencies(
        &self,
        unit: UnitId,
        name: &str,
        deps: &mut DomainHasher,
        reads: &mut ProofReads,
    ) -> bool {
        let f = unit.declaration(self);
        match unit {
            UnitId::Drop { .. } => {
                deps.write_bool(self.has_structural_drop(f, name));
                true
            }
            UnitId::Function(i) | UnitId::Modular(i) => {
                if !self.structural_measure(f) {
                    return true;
                }
                let hir = &self.view.program;
                let Some(caller) = hir.fns.get(i) else {
                    return false;
                };
                let mut complete = true;
                caller.visit_proof_expressions(|expr| {
                    let target = match &expr.kind {
                        HirExprKind::Call { target, .. }
                        | HirExprKind::MethodCall { target, .. } => target,
                        _ => return,
                    };
                    let HirCallTarget::Direct(id, _) = target else {
                        return;
                    };
                    match reads
                        .projections
                        .entry(*id)
                        .or_insert_with(|| self.projection_digest(*id))
                    {
                        Projection::Unused => {}
                        Projection::Incomplete => complete = false,
                        Projection::Body(body) => {
                            deps.write_tag("Projection");
                            deps.write_str(body);
                        }
                    }
                });
                complete
            }
        }
    }
}

fn clean_borrows(report: &crate::borrow::BorrowReport) -> bool {
    report.diags.is_empty() && report.exhausted.is_none() && report.untracked.is_empty()
}

impl Frozen<'_> {
    fn projection_analyzer(
        &self,
    ) -> impl Fn(&FnDecl, &crate::prov::Placements) -> Option<ProjectedBorrows> + '_ {
        let drops = self
            .items
            .units
            .iter()
            .map(|u| (u.key.clone(), fn_canonical_key(&u.function)))
            .collect();
        move |f, placements| {
            let cx = crate::borrow::Context {
                table: &self.types,
                callee_keys: &self.view.program.summaries.name_to_key,
                derefs: &BTreeMap::new(),
                frees: &self.fn_frees_params,
                returns: &self.fn_returns_params,
                explicit: &self.fn_fallback_frees,
                placements,
                drops: &drops,
                element_sweeps: &BTreeSet::new(),
                track: true,
                track_fresh_cells: false,
            };
            let (report, placement, mut asked) = crate::borrow::analyze(cx, f, false);
            asked.retain(|k| self.placed.placements.contains_key(k));
            clean_borrows(&report).then_some((placement, asked))
        }
    }

    fn mem_effects(&self, decl: &FnDecl) -> Option<&word_cap::FnEffects> {
        if decl.effects.is_empty() || decl.effects.iter().any(|e| e != "mem") {
            return None;
        }
        let effects = self.fn_effects.get(&fn_canonical_key(decl))?;
        let permits = |owner: &str| {
            let owner = if owner.is_empty() {
                &self.cap_policy.crate_name
            } else {
                owner
            };
            !self
                .cap_policy
                .sealed
                .get(owner)
                .is_some_and(|s| s.contains("mem"))
                && self
                    .cap_policy
                    .budget_for_crate(owner)
                    .is_none_or(|s| s.contains("mem"))
        };
        (!effects.is_empty()
            && permits(&decl.crate_name)
            && effects
                .keys()
                .all(|s| s.effect == "mem" && s.via_type.is_none() && permits(&s.origin)))
        .then_some(effects)
    }

    fn callback_effects_fit(&self, root: &FnDecl, caller: &HirFn, callback: &FnDecl) -> bool {
        if callback.effects.is_empty() {
            return self
                .fn_effects
                .get(&fn_canonical_key(callback))
                .is_some_and(BTreeMap::is_empty);
        }
        let Some(required) = self.mem_effects(callback) else {
            return false;
        };
        let Some(summary) = self
            .view
            .program
            .summaries
            .by_key
            .get(&fn_canonical_key(callback))
        else {
            return false;
        };
        if summary.direct_effects.iter().any(|e| e != "mem")
            || summary.transitive_effects.iter().any(|e| {
                e != "mem"
                    && !(e == "raw_mem"
                        && required
                            .keys()
                            .any(|s| self.cap_policy.hides(&callback.crate_name, &s.origin, e)))
            })
        {
            return false;
        }
        let Some(caller) = self
            .view
            .contracts()
            .function(&caller.crate_name, &caller.name)
        else {
            return false;
        };
        [caller, root].into_iter().all(|f| {
            self.mem_effects(f)
                .is_some_and(|effects| required.keys().all(|s| effects.contains_key(s)))
        })
    }

    fn erased_callback(
        &self,
        root: &FnDecl,
        caller: &HirFn,
        callback: &HirFn,
        specs: &BTreeSet<String>,
    ) -> bool {
        let Some(decl) = self
            .view
            .contracts()
            .function(&callback.crate_name, &callback.name)
        else {
            return false;
        };
        if !word_ast::is_static_instance_name(&caller.name)
            || specs.contains(&callback.name)
            || specs.contains(&caller.name)
            || callback.ret_ownership != word_ast::Ownership::Copy
            || !self.callback_effects_fit(root, caller, decl)
        {
            return false;
        }
        if let HirTy::Enum(id, _) = callback.ret_ty {
            return self.view.program.enum_by_def(id).is_some_and(|e| {
                e.drop.is_none() && e.variants.iter().all(|v| v.payload.is_none())
            });
        }
        root.name == caller.name
            && root.crate_name == caller.crate_name
            && crate::summary::forwarded_callback(root) == Some(&callback.name)
            && crate::summary::wrapping_callback(decl)
    }

    pub(crate) fn environment(&self, options: &ProofOptions) -> String {
        let mut env = DomainHasher::new("WORD_ENV_3");
        for version in [
            record::build_id(),
            SCHEMA_VERSION,
            RULES_VERSION,
            "solver:bounded-v2",
            options.solver_identity().unwrap_or("z3-unavailable"),
            "synthesis:cfg-v3",
            "intrinsics:checked-v4",
            "captures:forwarding-v4",
            "layout:proof-reads-v2",
            "loans:last-use-v2",
            "abi:word-v3",
            &self.target,
            target_data_model(&self.target),
        ] {
            env.write_str(version);
        }
        let word_smt::SolverConfig {
            dpll_budget,
            max_dpll_depth,
            fm_work_budget,
            max_fm_ineqs,
            max_bb_depth,
            coi_dead_branch_limit,
        } = word_smt::SolverConfig::default();
        for limit in [
            dpll_budget,
            max_dpll_depth,
            fm_work_budget,
            max_fm_ineqs,
            max_bb_depth,
            coi_dead_branch_limit,
            crate::array_ssa::MAX_PER_KEY_LEN,
            crate::array_ssa::MAX_ELEMENT_JOINS,
            loop_plan::ATOMS,
            loop_plan::RANKS,
            loop_plan::REMOVALS,
            loop_plan::LOOP_QUERIES,
            loop_plan::FUNCTION_QUERIES,
            crate::budget::PROOF_LIMITS.function,
            crate::budget::PROOF_LIMITS.obligation,
            crate::borrow::PLACEMENT_LIMITS.function,
            crate::borrow::PLACEMENT_LIMITS.obligation,
            crate::borrow::RECURSIVE_ROUND_WORK,
        ] {
            env.write_u64(limit as u64);
        }
        env.write_bool(self.cap_policy.crate_name.is_empty());
        env.write_bool(options.runtime_checks);
        env.write_bool(crate::loop_replay::enabled());
        env.write_bool(crate::loop_replay::written_only());
        env.write_bool(crate::loop_replay::force_unknown());
        env.write_bool(
            self.program
                .functions
                .iter()
                .filter(|f| {
                    !f.is_extern_c
                        && (!f.body.is_empty()
                            || self.cap_policy.crate_name.is_empty()
                            || f.crate_name.is_empty()
                            || f.crate_name == self.cap_policy.crate_name)
                })
                .chain(self.items.units.iter().map(|unit| &unit.function))
                .any(|f| f.effects.iter().any(|e| e == "raw_mem")),
        );
        env.write_dependency(DependencyKind::EffectPolicy);
        if !self.cap_policy.pal_constructors.is_empty() {
            env.write_str("PAL_V1");
            env.write_u64(self.cap_policy.pal_constructors.len() as u64);
            for (key, op) in &self.cap_policy.pal_constructors {
                env.write_str(key);
                env.write_str(op.effect());
            }
        }
        env.finish_hex()
    }

    pub(crate) fn declaration_key(&self, filter: &str, modular: bool) -> (String, String) {
        let context = self.program_index.declaration_context();
        let mut h = DomainHasher::new("WORD_DECLARATION_PROOFS_1");
        h.write_str(&self.environment(&self.options));
        h.write_str(&self.cap_policy.crate_name);
        h.write_str(filter);
        h.write_bool(modular);
        h.write_str(&context);
        h.write_str(&cap_policy_hash(self.cap_policy.allowed_effects.as_ref()));
        for policies in [
            &self.cap_policy.crate_budgets,
            &self.cap_policy.sealed,
            &self.cap_policy.model_sources,
        ] {
            h.write_u64(policies.len() as u64);
            for (name, budget) in policies {
                h.write_str(name);
                h.write_str(&cap_policy_hash(Some(budget)));
            }
        }
        for (owner, abi) in &self.dep_abi_hashes {
            h.write_str(owner);
            h.write_str(abi);
        }
        (h.finish_hex(), context)
    }

    fn summary(
        &self,
        key: &str,
        spec_calls: &BTreeSet<String>,
        forwarded: Option<&str>,
        (aliases, signature): (&ProofTypes, &ProofTypes),
        projection: Option<&crate::prov::Placement>,
        borrowed: Option<&opaque::Borrowed>,
    ) -> String {
        let mut h = DomainHasher::new("WORD_SUMMARY_3");
        h.write_str(&aliases.function(key));
        let summary = self.view.program.summaries.by_key.get(key);
        h.write_bool(summary.is_some());
        if let Some(summary) = summary {
            h.write_bytes(&signature.summary(summary));
        }
        if let Some(facts) = self.capture_facts(key, aliases) {
            facts.hash(&mut h);
        }
        if let Some(bounds) = self.payload_bounds.get(key) {
            h.write_tag("PayloadBounds");
            h.write_u64(bounds.len() as u64);
            for (&tag, &(lo, hi)) in bounds {
                h.write_i64(tag);
                h.write_bytes(&lo.to_le_bytes());
                h.write_bytes(&hi.to_le_bytes());
            }
        }
        let (owner, name) = key.split_once("::").unwrap_or(("", key));
        let mut pending = vec![(owner.to_owned(), name.to_owned())];
        let mut seen = BTreeSet::new();
        while let Some((owner, name)) = pending.pop() {
            let Some(f) = self.view.contracts().function(&owner, &name) else {
                continue;
            };
            if word_ast::is_closure_body_name(&f.name) {
                h.write_tag("Callback");
                h.write_bool(crate::summary::wrapping_callback(f));
                h.write_bool(spec_calls.contains(&f.name));
            }
            if forwarded == Some(&f.name)
                && !spec_calls.contains(&f.name)
                && crate::summary::wrapping_callback(f)
            {
                continue;
            }
            let slice = matches!(f.ret_ty, word_ast::Type::Slice(_)) && f.body.len() == 1;
            let callee = fn_canonical_key(f);
            if !slice && self.call_graph.is_recursive(&callee) {
                continue;
            }
            let inline = if seen.is_empty() && !spec_calls.contains(&f.name) {
                crate::summary::returned_expression(f)
            } else {
                crate::summary::pure_return(f)
            };
            if f.is_ghost
                || !slice
                    && (inline.is_none()
                        || !(f.ret_ty.is_integer() || f.ret_ty == word_ast::Type::Bool))
                || !seen.insert(callee)
            {
                continue;
            }
            let body = ProofBody::with_types(
                f,
                f.mono_origin.as_deref(),
                &self.view.program.defs,
                aliases,
            );
            let inputs = self.program_index.proof_inputs(body, &BTreeSet::new());
            h.write_tag("InlineDefinition");
            h.write_str(&inputs.body);
            h.write_str(&inputs.dependencies);
            for (_, callee) in inputs.ordered(&inputs.calls) {
                let (owner, name) = callee.split_once("::").unwrap_or(("", callee));
                pending.push((owner.to_owned(), name.to_owned()));
            }
        }
        if let Some(getter) = self
            .view
            .program
            .fn_by_name(owner, name)
            .filter(|f| f.ret_ownership != word_ast::Ownership::Copy)
        {
            h.write_tag("IndexedExtent");
            optional(&mut h, self.indexed_extent(getter.def_id).as_deref());
        }
        let skip = aliases.forwarded_captures(key);
        let callback = !skip.is_empty() && word_ast::is_closure_body_name(name);
        let comparator = !owner.is_empty()
            && word_ast::is_closure_body_name(name)
            && aliases.function(key) == "$closure";
        let empty = crate::prov::Placement::default();
        let placement = if callback {
            Some(&empty)
        } else {
            projection
                .or_else(|| borrowed?.placements.get(key))
                .or_else(|| self.placed.placements.get(key))
        };
        h.write_bool(placement.is_some());
        if let Some(placement) = placement {
            h.write_bytes(&placement.canonical_bytes());
        }
        let writes = self.param_writes.get(key);
        h.write_bool(writes.is_some());
        if let Some(writes) = writes {
            h.write_u64((writes.bits.len() - skip.len()) as u64);
            for (i, &bit) in writes.bits.iter().enumerate() {
                if !skip.contains(&i) {
                    h.write_bool(bit);
                }
            }
        }
        let effects = self.fn_effects.get(key);
        h.write_bool(effects.is_some());
        if let Some(effects) = effects {
            let mut entries: Vec<_> = effects
                .iter()
                .filter(|(source, via)| {
                    !callback
                        && !(comparator && source.effect == "mem")
                        && !self.forwarded_memory(key, source, aliases, spec_calls)
                        && !(projection.is_some()
                            && source.effect == "mem"
                            && source.via_type.is_none()
                            && via
                                .as_ref()
                                .is_some_and(|k| !aliases.forwarded_captures(k).is_empty())
                            && aliases.forwarded_callback_owner(&source.origin))
                })
                .map(|(source, via)| {
                    let origin = if source.origin.is_empty() {
                        &self.cap_policy.crate_name
                    } else {
                        &source.origin
                    };
                    let sealed = self
                        .cap_policy
                        .sealed
                        .get(origin)
                        .is_some_and(|set| set.contains(&source.effect));
                    (
                        &source.effect,
                        if source.origin == owner && via.is_none() {
                            aliases.owner(owner, name)
                        } else {
                            source.origin.as_str()
                        },
                        sealed,
                        source.via_type.as_deref().map(|ty| aliases.ty(ty)),
                        via.as_ref().map(|s| aliases.function(s)),
                    )
                })
                .collect();
            entries.sort_unstable();
            h.write_u64(entries.len() as u64);
            for (effect, origin, sealed, ty, via) in entries {
                h.write_str(effect);
                h.write_str(origin);
                h.write_bool(sealed);
                optional(&mut h, ty);
                optional(&mut h, via.as_deref());
            }
        }
        let generics = &self.items.generics;
        let drop = generics.drop_types.get(key);
        let instance = generics.instances.get(key).map(|s| {
            if drop.is_some() {
                aliases.ty(s).into()
            } else {
                aliases.function(s)
            }
        });
        optional(&mut h, instance.as_deref());
        optional(&mut h, drop.map(|s| aliases.ty(s)));
        h.finish_hex()
    }

    fn member(
        &self,
        unit: UnitId,
        reads: &mut ProofReads,
        borrowed: Option<&opaque::Borrowed>,
    ) -> Member<'_> {
        let f = unit.declaration(self);
        let name = fn_canonical_key(f);
        let owner = if f.crate_name.is_empty() {
            &self.cap_policy.crate_name
        } else {
            &f.crate_name
        };
        let budget = cap_policy_hash(self.cap_policy.budget_for_crate(owner));
        let (kind, origin) = match unit {
            UnitId::Function(_) => ("function", f.mono_origin.as_deref()),
            UnitId::Modular(_) => ("modular", f.mono_origin.as_deref()),
            UnitId::Drop {
                index,
                instance: true,
            } => (
                "drop-instance",
                Some(self.items.units[index].type_name.as_str()),
            ),
            UnitId::Drop { .. } => ("drop", f.mono_origin.as_deref()),
        };
        let exposes_layout = f.mono_origin.is_some()
            && crate::summary::returned_expression(f).is_some_and(|expr| {
                matches!(
                    &expr.kind,
                    word_ast::ExprKind::Call { callee, .. }
                        if matches!(callee.as_str(), "mem.size_of" | "mem.align_of")
                )
            });
        let index = borrowed.map_or(&self.program_index, |b| &b.index);
        let hir = borrowed.map_or(&*self.view.program, |b| b.hir);
        let aliases = index.proof_types_with_callbacks(
            hir,
            borrowed.map_or(&self.drop_info, |b| &b.drops),
            f,
            |ty| {
                if exposes_layout {
                    return None;
                }
                let Type::Struct(name) = ty else { return None };
                if borrowed.is_some_and(|b| b.scalar.is_some() && b.name == name) {
                    let (size, align) = self
                        .layouts
                        .as_ref()?
                        .type_size_align(if name == "f64" {
                            &Type::F64
                        } else {
                            &Type::I64
                        })
                        .ok()?;
                    return Some((size.try_into().ok()?, align.try_into().ok()?));
                }
                let layout = self.layouts.as_ref()?.structs.get(name)?;
                Some((layout.size.try_into().ok()?, layout.align.try_into().ok()?))
            },
            |caller, callback| self.erased_callback(f, caller, callback, &reads.spec_calls),
        );
        if borrowed.is_some_and(|b| aliases.ty(b.name) == b.name) {
            return self.member(unit, reads, None);
        }
        let local = !f.crate_name.is_empty()
            && f.crate_name == self.cap_policy.crate_name
            && !f.is_extern_c
            && !f.is_proof()
            && !f.body.is_empty()
            && f.effects.iter().all(|e| e == "mem")
            && !self.cap_policy.sealed.contains_key(owner)
            && !self.cap_policy.model_sources.contains_key(owner)
            && self.cap_policy.pal_constructors.is_empty()
            && !self.call_graph.is_recursive(&name)
            && (word_ast::is_closure_body_name(&f.name)
                || f.mono_origin.is_none()
                    && self.call_graph.edges.get(&name).is_some_and(|edges| {
                        edges
                            .iter()
                            .any(|key| word_ast::is_static_instance_name(key))
                    }));
        let aliases = if local {
            aliases.with_local_owner(f)
        } else {
            aliases
        };
        let slots = self
            .forwarded_captures(f, &reads.spec_calls)
            .filter(|slots| {
                let has_memory = slots.keys().any(|key| {
                    word_ast::is_closure_body_name(key.rsplit("::").next().unwrap())
                        && self
                            .fn_effects
                            .get(key)
                            .is_some_and(|effects| !effects.is_empty())
                });
                !has_memory
                    || slots.iter().all(|(key, range)| {
                        if !word_ast::is_static_instance_name(key)
                            || reads.projected.contains_key(key)
                        {
                            return true;
                        }
                        let Some(projected) = self.projected_borrows(key, range.clone()) else {
                            return false;
                        };
                        reads.projected.insert(key.clone(), projected);
                        true
                    })
            });
        let slots = slots.unwrap_or_default();
        let mut signature_slots = None;
        if let Some(b) = borrowed.filter(|b| !b.comparator_captures.is_empty()) {
            for key in self.call_graph.edges.get(&name).into_iter().flatten() {
                if let Some(&count) = b.comparator_captures.get(key) {
                    if slots.get(key) != Some(&(0..count)) {
                        return self.member(unit, reads, None);
                    }
                    signature_slots
                        .get_or_insert_with(|| slots.clone())
                        .remove(key);
                }
            }
        }
        let signature = signature_slots.map(|slots| aliases.clone().with_forwarded_captures(slots));
        let aliases = aliases.with_forwarded_captures(slots);
        let signature = signature.as_ref().unwrap_or(&aliases);
        let container = self
            .borrowed_container(f)
            .filter(|s| aliases.ty(&s.name) != s.name);
        let projected = opaque::declaration(f, unit, borrowed, container);
        let mut input = ProofBody::with_types(&projected, origin, &hir.defs, signature);
        let typed = match (borrowed, unit) {
            (Some(b), UnitId::Function(i)) if b.scalar.is_some() => b.typed_body(i, &mut input),
            _ => self.typed_body(unit, &mut input).is_some(),
        };
        let mut edges = self
            .call_graph
            .edges
            .get(&name)
            .cloned()
            .unwrap_or_default();
        let mut deps = DomainHasher::new("WORD_READS_3");
        deps.write_tag("Termination");
        let recursive = self.call_graph.is_recursive(&name);
        deps.write_bool(recursive);
        let descent_complete =
            !recursive || UnitCx::new(self).descent_dependencies(unit, &name, &mut deps, reads);
        let projection = |key: &str| {
            reads
                .projected
                .get(key)
                .filter(|_| !aliases.forwarded_captures(key).is_empty())
        };
        let direct = edges.clone();
        let queries = [
            projection(&name)
                .map(|(_, asked)| asked)
                .or_else(|| self.placed.asked.get(&name)),
            self.param_writes.get(&name).map(|w| &w.callees),
        ];
        for asked in queries.into_iter().flatten() {
            edges.extend(asked.iter().cloned());
        }
        if let Some(sum) = self.view.program.summaries.by_key.get(&name) {
            edges.extend(sum.scc_members.iter().cloned());
        }
        let inputs = index.proof_inputs(input, &edges);
        let instance =
            f.mono_origin.is_some() || matches!(unit, UnitId::Drop { instance: true, .. });
        if !instance
            || word_ast::is_closure_body_name(&f.name)
            || f.body.is_empty()
            || inputs.owners.contains("")
        {
            deps.write_tag("RootCrate");
            deps.write_str(if local && !inputs.owners.contains(owner) {
                aliases.owner(owner, &f.name)
            } else {
                &self.cap_policy.crate_name
            });
        }
        deps.write_tag("Edges");
        deps.write_u64(direct.len() as u64);
        for (id, target) in inputs.ordered(&direct) {
            deps.write_str(&id);
            deps.write_bool(self.call_graph.in_same_recursive_scc(&name, target));
        }
        for asked in queries {
            deps.write_u64(asked.map_or(0, BTreeSet::len) as u64);
            if let Some(keys) = asked {
                for (id, _) in inputs.ordered(keys) {
                    deps.write_str(&id);
                }
            }
        }
        deps.write_dependency(DependencyKind::EffectPolicy);
        let relevant = |key: &str| {
            key == owner
                || inputs.owners.contains(key)
                || (inputs.owners.contains("") && key == self.cap_policy.crate_name)
        };
        let seals = self
            .cap_policy
            .sealed
            .iter()
            .filter(|(key, _)| relevant(key));
        deps.write_u64(seals.clone().count() as u64);
        for (key, effects) in seals {
            deps.write_str(key);
            deps.write_str(&cap_policy_hash(Some(effects)));
        }
        for (key, sources) in &self.cap_policy.model_sources {
            if key == owner || inputs.owners.contains(key) {
                deps.write_tag("ModelSources");
                deps.write_str(key);
                deps.write_str(&cap_policy_hash(Some(sources)));
            }
        }
        for key in &inputs.owners {
            if key != owner {
                if let Some(budget) = self.cap_policy.crate_budgets.get(key) {
                    deps.write_tag("DependencyBudget");
                    deps.write_str(key);
                    deps.write_str(&cap_policy_hash(Some(budget)));
                }
            }
        }
        let selected = self.dep_abi_hashes.iter().filter(|(key, _)| {
            !inputs.complete || key.strip_prefix("target-source:").is_some_and(relevant)
        });
        deps.write_u64(selected.clone().count() as u64);
        for (owner, hash) in selected {
            deps.write_dependency(if owner.starts_with("target-source:") {
                DependencyKind::TargetSource
            } else {
                DependencyKind::DependencyAbi
            });
            deps.write_str(owner);
            deps.write_str(hash);
        }
        let valid_ownership = self
            .items
            .own
            .get(&name)
            .is_none_or(|report| report.diags.is_empty())
            && self
                .placed
                .reports
                .get(&name)
                .is_none_or(|report| report.diags.is_empty());
        let mut body = DomainHasher::new("WORD_HIR_3");
        body.write_str(&inputs.body);
        if let Some(own) = self.items.own.get(&name) {
            let exchange = borrowed.is_some()
                && !word_ast::is_static_instance_name(&f.name)
                && f.ret_ty == Type::Unit;
            exits(&mut body, f, &own.exits, &aliases, exchange);
        }
        let forwarded = crate::summary::forwarded_callback(f);
        let mut leaf = |key: &str| {
            if !aliases.is_empty() {
                return self.summary(
                    key,
                    &reads.spec_calls,
                    forwarded,
                    (&aliases, signature),
                    projection(key).map(|(p, _)| p),
                    borrowed
                        .filter(|_| key != name || f.ret_ownership != word_ast::Ownership::View),
                );
            }
            reads
                .summaries
                .entry((key.to_owned(), forwarded.map(str::to_owned)))
                .or_insert_with(|| {
                    self.summary(
                        key,
                        &reads.spec_calls,
                        forwarded,
                        (&aliases, signature),
                        None,
                        None,
                    )
                })
                .clone()
        };
        let interface = record::digest(
            "WORD_INTERFACE_3",
            &[inputs.contract.as_bytes(), leaf(&name).as_bytes()],
        );
        deps.write_str(&inputs.dependencies);
        deps.write_dependency(DependencyKind::Summary);
        deps.write_u64(inputs.calls.len() as u64);
        for (id, key) in inputs.ordered(&inputs.calls) {
            deps.write_str(&id);
            if !direct.contains(key)
                && container.is_some_and(|s| {
                    self.items.generics.drop_types.get(key)
                        == Some(&word_hir::canonical_key(&s.crate_name, &s.name))
                })
            {
                deps.write_tag("BorrowedDrop");
            } else {
                deps.write_str(&leaf(key));
            }
        }
        let proof_owner = aliases.owner(owner, &f.name);
        Member {
            unit,
            identity: if aliases.is_empty() {
                name.clone()
            } else {
                aliases.function(&name).into_owned()
            },
            aliases: if aliases.forwarded_captures(&name).is_empty() {
                ProofTypes::default()
            } else {
                aliases
            },
            name,
            body: body.finish_hex(),
            interface,
            kind,
            owner: proof_owner,
            budget,
            dependencies: deps.finish_hex(),
            calls: inputs.calls,
            reusable: typed && descent_complete && inputs.resolved && valid_ownership,
        }
    }

    pub(crate) fn proof_groups(&self, units: Vec<UnitId>) -> Vec<ProofGroup<'_>> {
        let mut reads = ProofReads {
            spec_calls: word_verify_contracts::specification_callees(self.program),
            ..ProofReads::default()
        };
        let mut members = self.members(units, &mut reads);
        let graph: BTreeMap<_, _> = members
            .iter_mut()
            .map(|m| (m.name.clone(), std::mem::take(&mut m.calls)))
            .collect();
        let (components, _) = CallGraph::components(&graph);
        let mut groups = BTreeMap::<usize, Vec<_>>::new();
        for (i, member) in members.into_iter().enumerate() {
            groups
                .entry(components[&member.name])
                .or_default()
                .push((i, member));
        }
        groups
            .into_values()
            .map(|mut members| {
                members.sort_by(|a, b| {
                    a.1.identity
                        .cmp(&b.1.identity)
                        .then_with(|| a.1.name.cmp(&b.1.name))
                });
                ProofGroup {
                    weight: members
                        .iter()
                        .map(|(_, m)| m.unit.declaration(self).body.len().max(1))
                        .sum(),
                    reusable: members.iter().all(|(_, m)| m.reusable),
                    members,
                }
            })
            .collect()
    }
}

impl ProofGroup<'_> {
    pub(crate) fn keys(&self, base: &str) -> Vec<ProofKey> {
        let mut group = DomainHasher::new("WORD_SCC_3");
        group.write_u64(self.members.len() as u64);
        let mut environments = Vec::with_capacity(self.members.len());
        for (_, m) in &self.members {
            let env = record::digest(
                "WORD_ENV_3",
                &[
                    base.as_bytes(),
                    m.kind.as_bytes(),
                    m.owner.as_bytes(),
                    m.budget.as_bytes(),
                ],
            );
            let identity = if word_ast::is_static_instance_name(&m.name) && self.members.len() == 1
            {
                proof_name(&m.name)
            } else {
                m.identity.as_str().into()
            };
            group.write_str(&identity);
            group.write_str(&m.body);
            group.write_str(&m.interface);
            group.write_str(&env);
            group.write_str(&m.dependencies);
            environments.push((env, identity));
        }
        let group = group.finish_hex();
        self.members
            .iter()
            .zip(environments)
            .map(|((order, m), (env, identity))| ProofKey {
                order: *order,
                unit: m.unit,
                aliases: m.aliases.clone(),
                digest: record::digest(
                    DOMAIN_PROOF,
                    &[
                        env.as_bytes(),
                        identity.as_bytes(),
                        m.body.as_bytes(),
                        m.interface.as_bytes(),
                        group.as_bytes(),
                        m.dependencies.as_bytes(),
                    ],
                ),
                dependencies: m.dependencies.clone(),
            })
            .collect()
    }
}

#[cfg(test)]
mod tests;
