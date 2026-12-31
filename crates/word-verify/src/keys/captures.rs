use super::*;
use std::ops::Range;
use word_ast::{is_closure_body_name, is_static_instance_name, Ownership};
use word_hir::{HirNodeIndex, HirParam, HirStmtKind, HirVarRef};
use word_smt::{Formula, LinExpr};

fn capture_slots(f: &HirFn) -> Option<Range<usize>> {
    let callback = is_closure_body_name(&f.name);
    let slots = if callback {
        0..f.params
            .iter()
            .take_while(|p| p.name.starts_with("__capture_"))
            .count()
    } else if is_static_instance_name(&f.name) {
        f.params.iter().position(|p| p.name.starts_with("__env_"))?..f.params.len()
    } else {
        return None;
    };
    if slots.is_empty() {
        return None;
    }
    for (i, p) in f.params[slots.clone()].iter().enumerate() {
        let name = if callback {
            format!("__capture_{i}")
        } else {
            format!("__env_{}_{i}", slots.start)
        };
        if p.name != name
            || p.ownership != Ownership::Copy
            || p.refinement.is_some()
            || f.locals.get(slots.start + i)?.id != p.local
        {
            return None;
        }
    }
    Some(slots)
}

impl Frozen<'_> {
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
            let slot = params.iter().position(|p| p.name == name)?;
            Some(LinExpr::var(slot.to_string()))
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
            || !root.params.last()?.name.starts_with("__env_")
        {
            return None;
        }
        let hir = &self.view.program;
        let mut pending = vec![hir.fn_by_name(&root.crate_name, &root.name)?];
        let mut slots = BTreeMap::new();
        while let Some(f) = pending.pop() {
            let key = word_hir::canonical_key(&f.crate_name, &f.name);
            if slots.contains_key(&key) {
                continue;
            }
            let decl = self.view.contracts().function(&f.crate_name, &f.name)?;
            let range = capture_slots(f)?;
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
                || decl.params.get(range.clone())?.iter().any(|p| {
                    p.ownership != Ownership::Copy
                        || p.refinement.is_some()
                        || matches!(p.ty, Type::Slice(_))
                        || self.drop_info.is_move_only(&p.ty)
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
                if summary != word_hir::FnSummary::default()
                    || self.placed.placements.get(&key)? != &Default::default()
                    || !decl.effects.is_empty()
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
                let dest = capture_slots(target)?;
                let inputs = &target.params[dest.clone()];
                if args.len() != target.params.len() || inputs.len() != params.len() {
                    return None;
                }
                for ((arg, input), param) in args[dest].iter().zip(inputs).zip(params) {
                    if input.ty != param.ty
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
