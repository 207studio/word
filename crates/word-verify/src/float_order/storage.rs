use super::{FloatValue, Width};
use crate::state::VerifyState;
use crate::summary::field_path;
use crate::UnitCx;
use std::collections::HashMap;
use word_ast::{BinOp, Expr, ExprKind, Type, UnOp};
use word_smt::{Formula, LinExpr};

type Subst = HashMap<String, LinExpr>;

pub(crate) fn storage_term(value: &FloatValue, width: Option<Width>) -> Option<LinExpr> {
    if matches!(value, FloatValue::Symbol(_, None)) {
        return None;
    }
    let width = width.or(value.width()).unwrap_or(Width::Double);
    match value.widen_to(width)? {
        FloatValue::Symbol(key, Some(_)) => Some(LinExpr::var(key)),
        FloatValue::Constant(n, _) if !n.is_nan() => Some(LinExpr::constant(n.to_bits().into())),
        _ => None,
    }
}

impl UnitCx<'_, '_> {
    pub(super) fn read_width(&self, e: &Expr, st: &VerifyState, subst: &Subst) -> Option<Width> {
        Width::of(&self.content_type(e, st, subst)?)
    }

    pub(crate) fn float_operand(&self, e: &Expr, st: &VerifyState, subst: &Subst) -> bool {
        match &e.kind {
            ExprKind::FieldAccess(..) if field_path(e).is_none() => {
                return self
                    .record_field(e, st, subst)
                    .is_some_and(|(ty, _)| ty.is_float());
            }
            ExprKind::UnOp(UnOp::Neg, arg) => return self.float_operand(arg, st, subst),
            ExprKind::BinOp(op, a, b) if !crate::numeric::is_comparison(*op) => {
                return self.float_operand(a, st, subst) || self.float_operand(b, st, subst);
            }
            _ => {}
        }
        self.is_float_expr(e, st, subst)
            || self.read_width(e, st, subst).is_some()
            || field_path(e).is_some_and(|key| {
                self.resolve_ssa_key_type(st, crate::old::old_path(&key).unwrap_or(&key))
                    .is_some_and(|t| t.is_float())
            })
    }

    pub(crate) fn float_storage(
        &self,
        e: &Expr,
        st: &VerifyState,
        subst: &Subst,
        width: Option<Width>,
    ) -> Option<LinExpr> {
        if self.read_width(e, st, subst).is_some() {
            return self.content_lin(e, st, subst);
        }
        storage_term(&self.float_value(e, st, subst)?, width)
    }

    pub(crate) fn same_value(
        &self,
        a: &Expr,
        b: &Expr,
        st: &VerifyState,
        subst: &Subst,
    ) -> Option<Formula> {
        if self.float_operand(a, st, subst) || self.float_operand(b, st, subst) {
            let a = self.float_value(a, st, subst)?;
            let b = self.float_value(b, st, subst)?;
            let width = a.width().or(b.width());
            return Some(Formula::eq(
                storage_term(&a, width)?,
                storage_term(&b, width)?,
            ));
        }
        if let Some(result) = self.record_identity(a, b, st, subst) {
            return result;
        }
        if matches!(self.place_type(st, a), Some(Type::Array(..)))
            || matches!(self.place_type(st, b), Some(Type::Array(..)))
        {
            return self.sequence_equality(a, b, st, subst);
        }
        if let Some(ty @ Type::Slice(_)) = self
            .content_type(a, st, subst)
            .or_else(|| self.content_type(b, st, subst))
        {
            return Some(Formula::eq(
                self.model_value(a, st, subst, Some(&ty))?,
                self.model_value(b, st, subst, Some(&ty))?,
            ));
        }
        if let Some(result) = self.enum_identity(a, b, st, subst) {
            return Some(result?.0);
        }
        if self.is_bool_expr(a, st, subst) || self.is_bool_expr(b, st, subst) {
            return Some(
                crate::smt_bridge::bool_equality(
                    BinOp::Eq,
                    self.bool_meaning_of(a, st, subst)?,
                    self.bool_meaning_of(b, st, subst)?,
                )
                .0,
            );
        }
        for e in [a, b] {
            if let Some(ty) = self
                .content_type(e, st, subst)
                .or_else(|| self.place_type(st, e))
            {
                if !ty.is_integer() && !matches!(ty, Type::Enum(_) | Type::TypeParam(_)) {
                    return None;
                }
            }
        }
        Some(Formula::eq(
            self.expr_to_lin(a, st, subst)?,
            self.expr_to_lin(b, st, subst)?,
        ))
    }
}
