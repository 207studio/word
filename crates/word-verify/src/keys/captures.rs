use super::*;
use word_ast::{is_closure_body_name, is_static_instance_name, Ownership};
use word_hir::{HirExpr, HirNodeIndex, HirStmtKind, HirVarRef};

impl Frozen<'_> {
    pub(super) fn forwarded_scalars(
        &self,
        root: &FnDecl,
        specs: &BTreeSet<String>,
    ) -> Option<BTreeMap<String, usize>> {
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
            let callback = is_closure_body_name(&f.name);
            let index = if callback {
                0
            } else {
                f.params.len().checked_sub(1)?
            };
            let decl = self.view.contracts().function(&f.crate_name, &f.name)?;
            let param = f.params.get(index)?;
            if specs.contains(&f.name)
                || self.capture_lengths.contains_key(&key)
                || self.call_graph.is_recursive(&key)
                || self.param_writes.get(&key)?.bits.get(index).copied()?
                || param.ownership != Ownership::Copy
                || param.refinement.is_some()
                || f.locals.get(index)?.id != param.local
                || !crate::closures::lengths::scalar_capture(decl, decl.params.get(index)?)
                || f.is_proof()
            {
                return None;
            }
            if callback {
                let mut summary = hir.summaries.by_key.get(&key)?.clone();
                summary.canonical_key.clear();
                if param.name != "__capture_0"
                    || summary != word_hir::FnSummary::default()
                    || self.placed.placements.get(&key)? != &Default::default()
                    || !f.requires.is_empty()
                    || !f.ensures.is_empty()
                    || f.decreases.is_some()
                    || f.ret_refinement.is_some()
                    || f.params.iter().any(|p| p.refinement.is_some())
                {
                    return None;
                }
                slots.insert(key, index);
                continue;
            }
            slots.insert(key, index);
            if !is_static_instance_name(&f.name) || param.name != format!("__env_{index}_0") {
                return None;
            }
            let nodes = HirNodeIndex::for_fn(decl, f).ok()?;
            let local = HirVarRef::Local(param.local);
            if nodes.statements().any(|(_, stmt)| match &stmt.kind {
                HirStmtKind::Assign { target: root, .. }
                | HirStmtKind::FieldAssign { root, .. }
                | HirStmtKind::ElemStore { root, .. }
                | HirStmtKind::Consume { root, .. }
                | HirStmtKind::Transition { root, .. } => *root == local,
                _ => false,
            }) {
                return None;
            }
            let captured =
                |arg: &HirExpr| matches!(&arg.kind, HirExprKind::Var { res, .. } if *res == local);
            let mut uses = 0;
            let mut forwarded = 0;
            for (_, expr) in nodes.expressions() {
                uses += usize::from(captured(expr));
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
                let arg = if is_closure_body_name(&target.name) {
                    if !self.erased_callback(root, f, target, specs) {
                        return None;
                    }
                    args.first()?
                } else if is_static_instance_name(&target.name) {
                    args.last()?
                } else {
                    continue;
                };
                if !captured(arg) || args.len() != target.params.len() {
                    return None;
                }
                forwarded += 1;
                pending.push(target);
            }
            if uses == 0 || uses != forwarded {
                return None;
            }
        }
        Some(slots)
    }
}
