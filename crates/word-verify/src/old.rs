use std::collections::HashMap;
use word_ast::ast::*;
use word_smt::LinExpr;

use crate::state::VerifyState;
use crate::summary::field_path;
use crate::UnitCx;

pub(crate) use word_verify_contracts::old::{bind_old, old_path, rewrite_old, uses};

pub(crate) fn bind_entry(
    ens: &Expr,
    entry: &HashMap<String, LinExpr>,
    subst: &mut HashMap<String, LinExpr>,
) {
    let mut uses = Vec::new();
    word_verify_contracts::old::find_old(ens, &mut uses);
    if !uses.is_empty() {
        for (name, value) in entry {
            bind_old(subst, name, value.clone());
        }
    }
}

fn aggregate_argument(f: &FnDecl, expression: &Expr, comparable: bool) -> bool {
    let mut pending: Vec<_> = f.ensures.iter().collect();
    while let Some(parent) = pending.pop() {
        let direct = |arg: &Expr| std::ptr::eq(arg, expression);
        match &parent.kind {
            ExprKind::Call { callee, args, .. }
                if word_ast::is_proof_collection_call(callee) && args.iter().any(direct) =>
            {
                return true;
            }
            ExprKind::BinOp(BinOp::Eq | BinOp::Ne, l, r)
                if comparable && (direct(l) || direct(r)) =>
            {
                return true;
            }
            _ => {}
        }
        pending.extend(crate::own::children(parent));
    }
    false
}

impl<'a> UnitCx<'_, 'a> {
    fn old_position(&mut self, f: &FnDecl, span: &Span, message: String) {
        self.emit_fn_diag(
            f,
            "E_OLD_POSITION",
            span,
            message,
            None,
            "use an entry value such as `old(param)`, `old(param.field)` or `old(xs[i])` in `ens`"
                .into(),
        );
    }

    pub(crate) fn check_old_uses(&mut self, f: &FnDecl, st: &VerifyState) {
        let (misplaced, inside) = uses(f);
        if !misplaced.is_empty() && self.resolve_callee_sig(f, "old").is_none() {
            for e in misplaced {
                self.old_position(
                    f,
                    &e.span,
                    format!("`{}` is only allowed in `ens`", e.to_source()),
                );
            }
        }
        for e in inside {
            let ExprKind::Call { args, .. } = &e.kind else {
                continue;
            };
            let valid = match args.as_slice() {
                [Expr {
                    kind: ExprKind::Index(base, _),
                    ..
                }] => field_path(base).is_some_and(|name| {
                    f.params.iter().any(|p| Some(p.name.as_str()) == name.split('.').next())
                        && matches!(
                            self.resolve_ssa_key_type(st, &name),
                            Some(Type::Slice(_) | Type::Array(..))
                        )
                }),
                [arg] if crate::content::access(arg).is_some() => crate::content::access(arg)
                    .and_then(|(_, receiver, _)| field_path(receiver))
                    .is_some_and(|path| f.params.iter().any(|p| Some(p.name.as_str()) == path.split('.').next())),
                [arg] => field_path(arg).is_some_and(|path| {
                    let root = path.split('.').next().unwrap_or_default();
                    let ty = self.resolve_ssa_key_type(st, &path).or_else(|| {
                        self.resolve_model_path(st, None, &path, arg.span)
                            .map(|(t, _)| t)
                    });
                    f.params.iter().any(|p| p.name == root)
                        && (ty
                            .as_ref()
                            .is_some_and(|t| t.is_integer() || *t == Type::Bool || matches!(t, Type::Generic {name, ..} if matches!(name.as_str(), "Seq" | "Map")))
                            || aggregate_argument(
                                f,
                                e,
                                ty.is_some_and(|t| {
                                    self.equality_fields(&st.crate_name, &t).is_some()
                                }),
                            ))
                }),
                _ => false,
            };
            if !valid {
                self.old_position(
                    f,
                    &e.span,
                    format!(
                        "`{}` needs a scalar, comparable struct, indexed element or sequence rooted in a parameter",
                        e.to_source()
                    ),
                );
            }
        }
    }
}
