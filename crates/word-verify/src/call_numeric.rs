use crate::call::CallCx;
use crate::numeric::{fixed_int, fold_builtin};
use crate::smt_bridge::Obligation;
use crate::state::{ExprInfo, VerifyState};
use crate::UnitCx;
use word_ast::ast::*;
use word_smt::{Formula, LinExpr};

impl<'a> UnitCx<'_, 'a> {
    pub(crate) fn judge_numeric_call(&mut self, cx: &CallCx<'_>, st: &mut VerifyState) -> ExprInfo {
        let CallCx {
            f,
            expr,
            callee,
            args,
            arg_infos,
            arg_lins,
            ..
        } = *cx;
        for (info, a) in arg_infos.iter().zip(args) {
            self.require_numeric(f, info, a);
            if info.ty.as_ref().is_some_and(Type::is_float) {
                self.type_mismatch(
                    f,
                    &a.span,
                    format!("`{}` does not accept the float `{}`", callee, a.to_source()),
                );
            }
        }
        let byte_literal = |i: usize| {
            word_ir::is_numeric_literal(&args[i])
                && arg_lins[i]
                    .as_ref()
                    .and_then(LinExpr::as_const)
                    .is_some_and(|v| (0..=255).contains(&v))
        };
        let byte_wrapping = crate::numeric::wrapping_op(callee).is_some()
            && match (&arg_infos[0].ty, &arg_infos[1].ty) {
                (Some(Type::U8), Some(Type::U8)) => true,
                (Some(Type::U8), _) => byte_literal(1),
                (_, Some(Type::U8)) => byte_literal(0),
                _ => false,
            };
        let ty = if byte_wrapping {
            Type::U8
        } else {
            self.common_int_type(
                f,
                (&arg_infos[0], &args[0]),
                (&arg_infos[1], &args[1]),
                &expr.span,
            )
        };
        let constant = |i: usize| fixed_int(st, arg_lins[i].as_ref()?);
        if let Some(value) = constant(0)
            .zip(constant(1))
            .and_then(|(a, b)| fold_builtin(callee, a, b, &ty))
        {
            return ExprInfo::with_lin(LinExpr::constant(value), ty);
        }
        if let (Some(op), Some(a), Some(b)) = (
            crate::numeric::wrapping_op(callee),
            &arg_lins[0],
            &arg_lins[1],
        ) {
            let exact = match op {
                BinOp::Add => a.checked_add(b),
                BinOp::Sub => a.checked_sub(b),
                BinOp::Mul => constant(0)
                    .and_then(|k| b.checked_scale(k))
                    .or_else(|| constant(1).and_then(|k| a.checked_scale(k)))
                    .or_else(|| {
                        if !Self::bounded_product(st, &ty, a, b) {
                            return None;
                        }
                        self.contract_product(st, &ty, a, b);
                        crate::nonlinear::find_product(st, a, b).map(LinExpr::var)
                    }),
                _ => None,
            };
            if let Some(value) = exact.filter(|v| self.in_type_range(st, v, &ty)) {
                return ExprInfo::with_lin(value, ty);
            }
            let operands = vec![a.clone(), b.clone()];
            if let Some(value) = self.find_op(st, op, &ty, &operands) {
                return ExprInfo::with_lin(value, ty);
            }
            let value = LinExpr::var(self.fresh_op(st, "wrap", &ty, None));
            self.record_op(st, op, &ty, operands, &value);
            return ExprInfo::with_lin(value, ty);
        }
        let r = st.fresh(match callee {
            "min" => "min",
            "max" => "max",
            "sat_sub" => "satsub",
            _ => "wrap",
        });
        self.assume_range_for_type(st, &ty, &r);
        let result = LinExpr::var(&r);
        if let (Some(a), Some(b)) = (&arg_lins[0], &arg_lins[1]) {
            let pick = |first: Formula, x: &LinExpr, second: Formula, y: &LinExpr| {
                Formula::Or(vec![
                    Formula::And(vec![first, Formula::eq(result.clone(), x.clone())]),
                    Formula::And(vec![second, Formula::eq(result.clone(), y.clone())]),
                ])
            };
            match callee {
                "min" => st.path_conds.push(pick(
                    Formula::le(a.clone(), b.clone()),
                    a,
                    Formula::gt(a.clone(), b.clone()),
                    b,
                )),
                "max" => st.path_conds.push(pick(
                    Formula::ge(a.clone(), b.clone()),
                    a,
                    Formula::lt(a.clone(), b.clone()),
                    b,
                )),
                "sat_sub" => {
                    if let Some(diff) = a.checked_sub(b) {
                        let max = ty.int_bounds().map_or(i64::MAX as i128, |(_, hi)| hi);
                        let no_ovf = Formula::Or(vec![
                            Formula::lt(a.clone(), b.clone()),
                            Formula::le(diff.clone(), LinExpr::constant(max)),
                        ]);
                        self.check_obligation(
                            f,
                            st,
                            &no_ovf,
                            Obligation {
                                code: "E_INT_OVERFLOW",
                                msg: &format!("`{}` overflow possible in `sat_sub({}, {})`", ty.display(), args[0].to_source(), args[1].to_source()),
                                violated: Some(format!("{} < {} || {} - {} <= {}", args[0].to_source(), args[1].to_source(), args[0].to_source(), args[1].to_source(), max)),
                                span: &expr.span,
                                hint: "ensure second argument to `sat_sub` is non-negative (`req b >= 0`)",
                            },
                        );
                        st.path_conds.push(pick(
                            Formula::ge(a.clone(), b.clone()),
                            &diff,
                            Formula::lt(a.clone(), b.clone()),
                            &LinExpr::constant(0),
                        ));
                    }
                }
                _ => {}
            }
        }
        ExprInfo::with_lin(result, ty)
    }
}
