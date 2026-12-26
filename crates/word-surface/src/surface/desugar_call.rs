use word_ast::ast::*;

use super::{expr_has_control, is_place_expr, needs_value_hoist, ControlDesugar};

impl<'a> ControlDesugar<'a> {
    pub(super) fn desugar_call(
        &mut self,
        callee: String,
        args: Vec<Expr>,
        type_args: Vec<Type>,
        span: Span,
        out: &mut Vec<Stmt>,
    ) -> Result<Expr, String> {
        let last_ctrl = args.iter().rposition(expr_has_control);
        let mut new_args = Vec::with_capacity(args.len());
        for (i, a) in args.into_iter().enumerate() {
            let mut d = self.desugar_expr(a, out)?;
            if last_ctrl.is_some_and(|lc| i < lc) {
                if is_place_expr(&d) {
                    if (self.places.fn_arg_is_not_inout(&callee, i)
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
                        d = self.hoist_place_indices(d, out);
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
                    receiver = self.hoist_place_indices(receiver, out);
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
                        d = self.hoist_place_indices(d, out);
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
