use super::*;
use std::ops::Range;
use word_ast::{is_closure_body_name, is_static_instance_name, Ownership};
use word_hir::{HirNodeIndex, HirParam, HirStmtKind, HirVarRef};
use word_smt::{Formula, LinExpr};

fn environment_param(name: &str) -> bool {
    name.starts_with("__env_") || name.contains("$slice")
}

fn capture_slots(f: &HirFn, count: usize) -> Option<Range<usize>> {
    let callback = is_closure_body_name(&f.name);
    let slots = if callback {
        0..count
    } else if is_static_instance_name(&f.name) {
        f.params.len().checked_sub(count)?..f.params.len()
    } else {
        return None;
    };
    for (i, p) in f.params.get(slots.clone())?.iter().enumerate() {
        let named = if matches!(p.ty, HirTy::Slice(_)) {
            callback || p.name.ends_with(&format!("$slice{i}"))
        } else if callback {
            p.name == format!("__capture_{i}")
        } else {
            p.name == format!("__env_{}_{i}", slots.start)
        };
        if !named
            || !matches!(p.ownership, Ownership::Copy | Ownership::View)
            || p.refinement.is_some()
            || f.locals.get(slots.start + i)?.id != p.local
        {
            return None;
        }
    }
    Some(slots)
}

impl Frozen<'_> {
    pub(super) fn projected_borrows(
        &self,
        key: &str,
        params: Range<usize>,
    ) -> Option<(crate::prov::Placement, BTreeSet<String>)> {
        let (owner, name) = key.split_once("::").unwrap_or(("", key));
        let f = self.view.contracts().function(owner, name)?;
        let drops = self
            .items
            .units
            .iter()
            .map(|u| (u.key.clone(), fn_canonical_key(&u.function)))
            .collect();
        let cx = crate::borrow::Context {
            table: &self.types,
            callee_keys: &self.view.program.summaries.name_to_key,
            derefs: &BTreeMap::new(),
            frees: &self.fn_frees_params,
            returns: &self.fn_returns_params,
            explicit: &self.fn_fallback_frees,
            placements: &self.placed.placements,
            drops: &drops,
            element_sweeps: &BTreeSet::new(),
            track: true,
            track_fresh_cells: false,
        };
        let analyze = |f| {
            let (report, placement, mut asked) = crate::borrow::analyze(cx, f, false);
            asked.retain(|k| self.placed.placements.contains_key(k));
            (report.diags.is_empty() && report.exhausted.is_none() && report.untracked.is_empty())
                .then_some((placement, asked))
        };
        let (original, asked) = analyze(f)?;
        if &original != self.placed.placements.get(key)?
            || &asked != self.placed.asked.get(key)?
            || !self.placed.reports.get(key)?.untracked.is_empty()
        {
            return None;
        }
        let mut projected = f.clone();
        for param in projected.params.get_mut(params)? {
            param.ty = Type::Unit;
        }
        analyze(&projected)
    }

    pub(crate) fn capture_facts(
        &self,
        key: &str,
        aliases: &ProofTypes,
    ) -> Option<&crate::closures::lengths::Facts> {
        self.capture_lengths
            .get(key)
            .filter(|_| aliases.forwarded_captures(key).is_empty())
    }

    fn forwarded_facts(&self, key: &str, params: &[HirParam]) -> Option<Vec<Formula>> {
        let Some(facts) = self.capture_lengths.get(key) else {
            return Some(Vec::new());
        };
        let formulas = facts.formulas(|name| {
            let (base, suffix) = match name.find('.') {
                Some(dot) => (&name[..dot], &name[dot..]),
                None => (name, ""),
            };
            let slot = params.iter().position(|p| p.name == base)?;
            let expects_field = matches!(params[slot].ty, HirTy::Slice(_))
                || params[slot].ownership == Ownership::View;
            if expects_field == suffix.is_empty() {
                return None;
            }
            Some(LinExpr::var(format!("{slot}{suffix}")))
        });
        (!formulas.contains(&Formula::False)).then_some(formulas)
    }

    pub(crate) fn forwarded_captures(
        &self,
        root: &FnDecl,
        specs: &BTreeSet<String>,
    ) -> Option<BTreeMap<String, Range<usize>>> {
        if self.options.runtime_checks
            || !is_static_instance_name(&root.name)
            || !environment_param(&root.params.last()?.name)
        {
            return None;
        }
        let start = root
            .params
            .iter()
            .position(|p| environment_param(&p.name))?;
        let count = root.params.len() - start;
        let hir = &self.view.program;
        let mut pending = vec![hir.fn_by_name(&root.crate_name, &root.name)?];
        let mut slots = BTreeMap::new();
        while let Some(f) = pending.pop() {
            let key = word_hir::canonical_key(&f.crate_name, &f.name);
            if slots.contains_key(&key) {
                continue;
            }
            let decl = self.view.contracts().function(&f.crate_name, &f.name)?;
            let range = capture_slots(f, count)?;
            let params = &f.params[range.clone()];
            if specs.contains(&f.name)
                || decl.mono_origin.is_none()
                || self.call_graph.is_recursive(&key)
                || self
                    .param_writes
                    .get(&key)?
                    .bits
                    .get(range.clone())?
                    .contains(&true)
                || decl
                    .params
                    .get(range.clone())?
                    .iter()
                    .zip(params)
                    .any(|(p, hir)| {
                        p.ownership != hir.ownership
                            || p.refinement.is_some()
                            || match p.ownership {
                                Ownership::Copy => {
                                    matches!(p.ty, Type::Slice(_))
                                        || self.drop_info.is_move_only(&p.ty)
                                }
                                Ownership::View => {
                                    !matches!(p.ty, Type::Slice(_) | Type::Struct(_))
                                }
                                _ => true,
                            }
                    })
                || f.is_proof()
            {
                return None;
            }
            let nodes = HirNodeIndex::for_fn(decl, f).ok()?;
            let captured = |var: HirVarRef| params.iter().any(|p| var == HirVarRef::Local(p.local));
            if nodes.statements().any(|(_, stmt)| match &stmt.kind {
                HirStmtKind::Assign { target: root, .. }
                | HirStmtKind::FieldAssign { root, .. }
                | HirStmtKind::ElemStore { root, .. }
                | HirStmtKind::Consume { root, .. }
                | HirStmtKind::Transition { root, .. } => captured(*root),
                _ => false,
            }) {
                return None;
            }
            if is_closure_body_name(&f.name) {
                let mut summary = hir.summaries.by_key.get(&key)?.clone();
                summary.canonical_key.clear();
                let placement = self.placed.placements.get(&key)?;
                if !decl.effects.is_empty() {
                    let read = |i: usize| {
                        params
                            .get(i)
                            .is_some_and(|p| p.ownership == Ownership::View)
                    };
                    if !placement.only_reads(read) {
                        return None;
                    }
                    summary.derefs_params.retain(|&i| !read(i));
                    summary.derefs_param_fields.retain(|&i, _| !read(i));
                    summary.direct_effects.clear();
                    summary.transitive_effects.clear();
                } else if placement != &Default::default() {
                    return None;
                }
                if summary != word_hir::FnSummary::default()
                    || !f.requires.is_empty()
                    || !f.ensures.is_empty()
                    || f.decreases.is_some()
                    || f.ret_refinement.is_some()
                    || f.params.iter().any(|p| p.refinement.is_some())
                {
                    return None;
                }
                slots.insert(key, range);
                continue;
            }
            let facts = self.forwarded_facts(&key, params)?;
            slots.insert(key, range);
            let mut uses = 0;
            let mut forwarded = 0;
            for (_, expr) in nodes.expressions() {
                if matches!(expr.kind, HirExprKind::Var { res, .. } if captured(res)) {
                    uses += 1;
                }
                let HirExprKind::Call {
                    target: HirCallTarget::Direct(id, _),
                    args,
                } = &expr.kind
                else {
                    continue;
                };
                let Some(target) = hir.fn_by_def(*id) else {
                    continue;
                };
                if is_closure_body_name(&target.name) {
                    if !self.erased_callback(root, f, target, specs) {
                        return None;
                    }
                } else if !is_static_instance_name(&target.name) {
                    continue;
                }
                let dest = capture_slots(target, count)?;
                let inputs = &target.params[dest.clone()];
                if args.len() != target.params.len() || inputs.len() != params.len() {
                    return None;
                }
                for ((arg, input), param) in args[dest].iter().zip(inputs).zip(params) {
                    if input.ty != param.ty
                        || input.ownership != param.ownership
                        || !matches!(arg.kind, HirExprKind::Var { res, .. } if res == HirVarRef::Local(param.local))
                    {
                        return None;
                    }
                }
                let target_key = word_hir::canonical_key(&target.crate_name, &target.name);
                if self.forwarded_facts(&target_key, inputs)? != facts {
                    return None;
                }
                forwarded += params.len();
                pending.push(target);
            }
            if uses == 0 || uses != forwarded {
                return None;
            }
        }
        Some(slots)
    }
}
