use crate::cap::fn_canonical_key;
use crate::UnitCx;
use word_ast::{BinOp, EditCandidate, Expr, ExprKind, FnDecl};
use word_hir::{HirCallTarget, HirExprKind as E, HirNodeIndex, HirVarRef};

impl UnitCx<'_, '_> {
    pub(crate) fn recursive_measure_edit(&self, f: &FnDecl) -> Option<EditCandidate> {
        let map = self.sourcemap.as_ref()?;
        if f.is_proof()
            || f.mono_origin.is_some()
            || self.options.runtime_checks
            || crate::loop_replay::enabled()
        {
            return None;
        }
        let key = fn_canonical_key(f);
        let edges = self.call_graph.edges.get(&key)?;
        if edges
            .iter()
            .any(|other| other != &key && self.call_graph.in_same_recursive_scc(&key, other))
        {
            return None;
        }
        let typed = self.view.program.fn_by_name(&f.crate_name, &f.name)?;
        let index = HirNodeIndex::for_fn(f, typed).ok()?;
        let calls: Vec<_> = index
            .expressions()
            .filter_map(|(_, e)| match &e.kind {
                E::Call {
                    target: HirCallTarget::Direct(id, _),
                    args,
                } if *id == typed.def_id => Some(args),
                _ => None,
            })
            .collect();
        if calls.is_empty() {
            return None;
        }
        for (i, p) in f.params.iter().enumerate() {
            if !p.ty.is_integer() || !calls.iter().all(|args| {
                matches!(args.get(i).map(|arg| &arg.kind), Some(E::BinOp(BinOp::Sub, x, k))
                    if matches!(x.kind, E::Var { res: HirVarRef::Local(id), .. } if id == typed.params[i].local)
                    && matches!(k.kind, E::Int(n) if n > 0))
            }) {
                continue;
            }
            let edit = crate::edits::Written::recursive_measure(map, f, &p.name)?;
            let replay = self.replay_edit(f, |decl| {
                decl.decreases = Some(Expr {
                    kind: ExprKind::Var(p.name.clone()),
                    span: p.span,
                })
            });
            if replay.is_some_and(|errors| {
                errors.iter().all(|error| {
                    error.code == "E_INT_OVERFLOW"
                        && self.diagnostics.iter().any(|old| {
                            old.code == error.code
                                && old.span == error.span
                                && old.message == error.message
                        })
                })
            }) {
                return Some(edit);
            }
        }
        None
    }
}
