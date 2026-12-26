use word_ast::ast::*;

use super::{expr_has_control, is_place_expr, needs_value_hoist, ControlDesugar};

impl<'a> ControlDesugar<'a> {
    fn projection(&self, expr: &Expr) -> bool {
        matches!(&expr.kind, ExprKind::Call { callee, .. }
            if callee == "mem.place" || self.places.types.fn_sigs.get(callee).is_some_and(|sig| matches!(sig.ret_mode, Ownership::Inout | Ownership::View)))
    }

    pub(super) fn desugar_call(
        &mut self,
        callee: String,
        args: Vec<Expr>,
        type_args: Vec<Type>,
        span: Span,
        out: &mut Vec<Stmt>,
    ) -> Result<Expr, String> {
        if callee == "assert"
            || self
                .places
                .types
                .fn_sigs
                .get(&callee)
                .is_some_and(|sig| sig.is_lemma)
        {
            if args.iter().any(expr_has_control) {
                return Err(format!(
                    "line {}:{}: E_PROOF: control flow in a proof argument cannot be hoisted",
                    span.line, span.col
                ));
            }
            return Ok(Expr {
                kind: ExprKind::Call {
                    callee,
                    args,
                    type_args,
                },
                span,
            });
        }
        let last_ctrl = args
            .iter()
            .rposition(expr_has_control)
            .max(super::control_exprs::snapshot_boundary(&callee, &args));
        let mut new_args = Vec::with_capacity(args.len());
        let sig = self.places.types.fn_sigs.get(&callee);
        let mut remaining = args.into_iter();
        while let Some(a) = remaining.next() {
            let i = new_args.len();
            let before_control = last_ctrl.is_some_and(|lc| i < lc);
            let later = &remaining.as_slice()[..last_ctrl.unwrap_or(0).saturating_sub(i)];
            let mode = sig.and_then(|sig| sig.param_modes.get(i)).copied();
            if self.expansions.is_some() {
                let projection = self.projection(&a);
                if (before_control && projection)
                    || (mode == Some(Ownership::Inout) && !is_place_expr(&a) && !projection)
                {
                    return Err(format!("line {}:{}: E_TYPE_MISMATCH: cannot turn a borrowed or inout argument into a temporary value [file_id={}]", a.span.line, a.span.col, a.span.file_id));
                }
                if mode == Some(Ownership::Inout)
                    && is_place_expr(&a)
                    && (before_control || expr_has_control(&a))
                {
                    self.require_stable_place(&a, later)?;
                    new_args.push(self.hoist_place_indices(a, out)?);
                    continue;
                }
            }
            let mut d = self.desugar_expr(a, out)?;
            if before_control {
                if is_place_expr(&d) {
                    let takes_owner = matches!(mode, Some(Ownership::Copy | Ownership::Own))
                        && self.temporary_type(&d).0 == Ownership::Own;
                    if takes_owner
                        || (self.places.fn_arg_is_not_inout(&callee, i)
                            && self.caller_place_is_scalar(&d))
                        || self.places.fn_arg_is_copy_scalar(&callee, i)
                        || self.places.iface_arg_is_hoistable_copy(
                            &callee,
                            i,
                            &type_args,
                            &self.copy_tps,
                        )
                        || (self.places.fn_arg_is_not_inout(&callee, i)
                            && self.caller_place_is_pure_pod(&d))
                        || (self.places.fn_arg_is_non_mutated(&callee, i)
                            && self.caller_place_is_pod(&d))
                        || (self.places.fn_arg_is_owned_non_mutated(&callee, i)
                            && self.caller_place_is_type_param(&d))
                    {
                        d = self.hoist_expr(d, out);
                    } else {
                        self.require_stable_place(&d, later)?;
                        d = self.hoist_place_indices(d, out)?;
                    }
                } else if needs_value_hoist(&d) {
                    d = self.hoist_expr(d, out);
                }
            }
            new_args.push(d);
        }
        Ok(Expr {
            kind: ExprKind::Call {
                callee,
                args: new_args,
                type_args,
            },
            span,
        })
    }

    pub(super) fn desugar_method_call(
        &mut self,
        receiver: Expr,
        method: String,
        args: Vec<Expr>,
        type_args: Vec<Type>,
        span: Span,
        out: &mut Vec<Stmt>,
    ) -> Result<Expr, String> {
        let last_ctrl = args.iter().rposition(expr_has_control);
        let mut receiver = self.desugar_expr(receiver, out)?;
        if last_ctrl.is_some() {
            if is_place_expr(&receiver) {
                if self.places.method_arg_is_not_inout(&method, 0)
                    && self.caller_place_is_scalar(&receiver)
                {
                    receiver = self.hoist_expr(receiver, out);
                } else {
                    receiver = self.hoist_place_indices(receiver, out)?;
                }
            } else if needs_value_hoist(&receiver) {
                receiver = self.hoist_expr(receiver, out);
            }
        }
        let mut new_args = Vec::with_capacity(args.len());
        for (i, a) in args.into_iter().enumerate() {
            let mut d = self.desugar_expr(a, out)?;
            if last_ctrl.is_some_and(|lc| i < lc) {
                if is_place_expr(&d) {
                    if self.places.method_arg_is_not_inout(&method, i + 1)
                        && self.caller_place_is_scalar(&d)
                    {
                        d = self.hoist_expr(d, out);
                    } else {
                        d = self.hoist_place_indices(d, out)?;
                    }
                } else if needs_value_hoist(&d) {
                    d = self.hoist_expr(d, out);
                }
            }
            new_args.push(d);
        }
        Ok(Expr {
            kind: ExprKind::MethodCall {
                receiver: Box::new(receiver),
                method,
                args: new_args,
                type_args,
            },
            span,
        })
    }
}
