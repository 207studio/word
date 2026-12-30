use crate::call::CallCx;
use crate::numeric::{fixed_int, fold_builtin};
use crate::smt_bridge::Obligation;
use crate::state::{ExprInfo, VerifyState};
use crate::UnitCx;
use word_ast::ast::*;
use word_smt::{Formula, LinExpr};

fn linear_wrapping_term(st: &VerifyState, op: BinOp, a: &LinExpr, b: &LinExpr) -> Option<LinExpr> {
    match op {
        BinOp::Add => a.checked_add(b),
        BinOp::Sub => a.checked_sub(b),
        BinOp::Mul => fixed_int(st, a)
            .and_then(|k| b.checked_scale(k))
            .or_else(|| fixed_int(st, b).and_then(|k| a.checked_scale(k)))
            .or_else(|| crate::nonlinear::find_product(st, a, b).map(LinExpr::var)),
        _ => None,
    }
}

fn wrapping_alternatives(st: &VerifyState, exact: &LinExpr, ty: &Type) -> Option<Vec<LinExpr>> {
    let (lo, hi) = ty.int_bounds()?;
    let width = hi - lo + 1;
    let (min, max) = crate::interval::extract_lin_bounds(&st.path_conds, exact)?;
    let first = min.checked_sub(lo)?.div_euclid(width);
    let last = max.checked_sub(lo)?.div_euclid(width);
    if first > last || last.checked_sub(first)? > 2 {
        return None;
    }
    (first..=last)
        .map(|q| exact.checked_sub(&LinExpr::constant(q.checked_mul(width)?)))
        .collect()
}

impl<'a> UnitCx<'_, 'a> {
    pub(crate) fn wrapping_value(
        &self,
        st: &VerifyState,
        op: BinOp,
        ty: &Type,
        a: &LinExpr,
        b: &LinExpr,
    ) -> Option<LinExpr> {
        let (x, y) = (fixed_int(st, a), fixed_int(st, b));
        if let (Some(x), Some(y)) = (x, y) {
            return crate::numeric::fixed_width(op, x, y, ty).map(LinExpr::constant);
        }
        if let Some(value) = self.find_op(st, op, ty, &[a.clone(), b.clone()]) {
            return Some(value);
        }
        let exact = linear_wrapping_term(st, op, a, b)?;
        if self.in_type_range(st, &exact, ty) {
            return Some(exact);
        }
        let mut cases = wrapping_alternatives(st, &exact, ty)?;
        (cases.len() == 1).then(|| cases.remove(0))
    }

    pub(crate) fn materialise_wrapping(
        &self,
        st: &mut VerifyState,
        op: BinOp,
        ty: &Type,
        a: &LinExpr,
        b: &LinExpr,
    ) -> LinExpr {
        if op == BinOp::Mul && Self::bounded_product(st, ty, a, b) {
            self.contract_product(st, ty, a, b);
            if let Some(name) = crate::nonlinear::find_product(st, a, b) {
                return LinExpr::var(name);
            }
        }
        let operands = vec![a.clone(), b.clone()];
        if let Some(value) = self.find_op(st, op, ty, &operands) {
            return value;
        }
        let name = self.theory.borrow_mut().scalar();
        self.assume_range_for_type(st, ty, &name);
        let value = LinExpr::var(name);
        if let Some(cases) =
            linear_wrapping_term(st, op, a, b).and_then(|term| wrapping_alternatives(st, &term, ty))
        {
            st.path_conds.push(Formula::Or(
                cases
                    .into_iter()
                    .map(|case| Formula::eq(value.clone(), case))
                    .collect(),
            ));
        }
        self.record_op(st, op, ty, operands, &value);
        value
    }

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
        let wrapping = crate::numeric::wrapping_op(callee);
        let ty = wrapping
            .and_then(|_| {
                crate::numeric::wrapping_type(
                    (&args[0], arg_infos[0].ty.clone()?),
                    (&args[1], arg_infos[1].ty.clone()?),
                )
            })
            .unwrap_or_else(|| {
                self.common_int_type(
                    f,
                    (&arg_infos[0], &args[0]),
                    (&arg_infos[1], &args[1]),
                    &expr.span,
                )
            });
        if let (Some(op), Some(a), Some(b)) = (wrapping, &arg_lins[0], &arg_lins[1]) {
            let value = self
                .wrapping_value(st, op, &ty, a, b)
                .unwrap_or_else(|| self.materialise_wrapping(st, op, &ty, a, b));
            return ExprInfo::with_lin(value, ty);
        }
        let constant = |i: usize| fixed_int(st, arg_lins[i].as_ref()?);
        if let Some(value) = constant(0)
            .zip(constant(1))
            .and_then(|(a, b)| fold_builtin(callee, a, b, &ty))
        {
            return ExprInfo::with_lin(LinExpr::constant(value), ty);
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
