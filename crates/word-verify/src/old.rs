use word_ast::ast::*;

use crate::state::VerifyState;
use crate::summary::field_path;
use crate::UnitCx;

pub(crate) use word_verify_contracts::old::{bind_old, old_path, rewrite_old, uses};

impl<'a> UnitCx<'_, 'a> {
    fn old_position(&mut self, f: &FnDecl, span: &Span, message: String) {
        self.emit_fn_diag(
            f,
            "E_OLD_POSITION",
            span,
            message,
            None,
            "write `old(param)` or `old(param.field)` inside an `ens` clause".to_string(),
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
                [arg] if crate::content::access(arg).is_some() => crate::content::access(arg)
                    .and_then(|(_, receiver, _)| field_path(receiver))
                    .is_some_and(|path| f.params.iter().any(|p| p.name == path)),
                [arg] => field_path(arg).is_some_and(|path| {
                    let root = path.split('.').next().unwrap_or_default();
                    let ty = self.resolve_ssa_key_type(st, &path).or_else(|| {
                        self.resolve_model_path(st, None, &path, arg.span)
                            .map(|(t, _)| t)
                    });
                    f.params.iter().any(|p| p.name == root)
                        && ty.is_some_and(|t| t.is_integer() || t == Type::Bool)
                }),
                _ => false,
            };
            if !valid {
                self.old_position(
                    f,
                    &e.span,
                    format!(
                        "`{}` needs one integer or bool path rooted in a parameter",
                        e.to_source()
                    ),
                );
            }
        }
    }
}
