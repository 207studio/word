use std::collections::{BTreeMap, HashMap};
use word_ast::ast::*;
use word_smt::{Formula, LinExpr};

use crate::state::{single_var, ConstVal, ExprInfo, VerifyState};
use crate::summary::field_path;
use crate::UnitCx;
#[cfg(test)]
pub(crate) use word_verify_logic::float::ordinal;
pub(crate) use word_verify_logic::float::{arithmetic, compare, FloatValue};
use word_verify_logic::float::{Numeral, Width};

const MAX_MODEL_DEPTH: usize = 32;

mod storage;
pub(crate) use storage::storage_term;

impl VerifyState {
    fn bind_float(&mut self, ssa: &str, mut value: FloatValue) {
        if let FloatValue::Constant(n, width) = value {
            if n.is_nan() {
                value = FloatValue::Symbol(ssa.to_owned(), Some(width));
                if let Some(unordered) = compare(BinOp::Ne, &value, &value) {
                    self.path_conds.push(unordered);
                }
            }
        }
        self.floats.insert(ssa.to_owned(), value);
    }

    pub(crate) fn declare_float(&mut self, ssa: &str, ty: &Type) {
        self.floats.insert(
            ssa.to_string(),
            FloatValue::Symbol(ssa.to_string(), Width::of(ty)),
        );
    }

    pub(crate) fn assign_float(&mut self, ssa: &str, value: Option<&FloatValue>) {
        let Some(width) = self.floats.get(ssa).and_then(FloatValue::width) else {
            return;
        };
        if let Some(bound) = value.and_then(|v| v.widen_to(width)) {
            self.bind_float(ssa, bound);
        }
    }

    pub(crate) fn copy_float(&mut self, ssa: &str, value: &LinExpr) {
        if let Some(source) = single_var(value).and_then(|v| self.floats.get(v)).cloned() {
            self.assign_float(ssa, Some(&source));
        }
    }

    pub(crate) fn bind_float_fields(
        &self,
        prefix: &str,
        fields: &BTreeMap<String, String>,
        subst: &mut HashMap<String, LinExpr>,
    ) {
        for (rel, ssa) in fields {
            if self.floats.contains_key(ssa) {
                subst.insert(format!("{prefix}.{rel}"), LinExpr::var(ssa));
            }
        }
    }

    pub(crate) fn float_input(
        &mut self,
        base: &str,
        ty: &Type,
        value: &FloatValue,
    ) -> Option<LinExpr> {
        let bound = value.widen_to(Width::of(ty)?)?;
        let name = self.fresh(base);
        self.bind_float(&name, bound);
        Some(LinExpr::var(name))
    }
}

impl<'a> UnitCx<'_, 'a> {
    pub(crate) fn declare_value(
        &self,
        st: &mut VerifyState,
        ty: &Type,
        ssa: &str,
        value: &ExprInfo,
    ) {
        self.assume_range_for_type(st, ty, ssa);
        st.assign_float(ssa, value.float_value.as_ref());
    }

    pub(crate) fn float_value(
        &self,
        e: &Expr,
        st: &VerifyState,
        subst: &HashMap<String, LinExpr>,
    ) -> Option<FloatValue> {
        self.float_value_at(e, st, subst, 0)
    }

    fn float_value_at(
        &self,
        e: &Expr,
        st: &VerifyState,
        subst: &HashMap<String, LinExpr>,
        models: usize,
    ) -> Option<FloatValue> {
        match &e.kind {
            ExprKind::Float(bits) => {
                Some(FloatValue::Literal(Numeral::Real(f64::from_bits(*bits))))
            }
            ExprKind::Int(n) => Some(FloatValue::Literal(Numeral::Int(*n))),
            ExprKind::FieldAccess(..) if field_path(e).is_none() => {
                let (ty, value) = self.record_field(e, st, subst)?;
                Some(FloatValue::Symbol(
                    single_var(&value)?.to_owned(),
                    Some(Width::of(&ty)?),
                ))
            }
            ExprKind::Call { .. } => {
                let width = self.read_width(e, st, subst)?;
                let value = self.content_lin(e, st, subst)?;
                if let Some(bits) = value.as_const() {
                    let number = f64::from_bits(bits.try_into().ok()?);
                    return Some(FloatValue::Constant(number, width));
                }
                Some(FloatValue::Symbol(
                    single_var(&value)?.to_owned(),
                    Some(width),
                ))
            }
            ExprKind::Var(_) | ExprKind::FieldAccess(..) => self.float_place(e, st, subst, models),
            ExprKind::UnOp(UnOp::Neg, x) => self.float_value_at(x, st, subst, models)?.negated(),
            ExprKind::BinOp(op, l, r) if !crate::numeric::is_comparison(*op) => arithmetic(
                *op,
                &self.float_value_at(l, st, subst, models)?,
                &self.float_value_at(r, st, subst, models)?,
            ),
            ExprKind::Cast(x, ty) => self.float_value_at(x, st, subst, models)?.cast(ty),
            _ => None,
        }
    }

    fn float_place(
        &self,
        e: &Expr,
        st: &VerifyState,
        subst: &HashMap<String, LinExpr>,
        models: usize,
    ) -> Option<FloatValue> {
        let key = field_path(e)?;
        if let Some(lin) = subst.get(&key) {
            return Some(match single_var(lin) {
                Some(name) => st
                    .floats
                    .get(name)
                    .cloned()
                    .unwrap_or_else(|| FloatValue::Symbol(name.to_string(), None)),
                None => FloatValue::Symbol(format!("{lin:?}"), None),
            });
        }
        if crate::old::old_path(&key).is_some() || subst.contains_key(crate::content::ENTRY_ONLY) {
            return None;
        }
        if matches!(e.kind, ExprKind::FieldAccess(..)) {
            if crate::shapes::hidden_by_truncation(subst, &key) {
                return None;
            }
            if let Some((_, expanded)) =
                self.resolve_model_path(st, st.var_types.get("ret"), &key, e.span)
            {
                if models >= MAX_MODEL_DEPTH {
                    return None;
                }
                return self.float_value_at(&expanded, st, subst, models + 1);
            }
        }
        if !st.var_types.contains_key(&key) && !st.ssa_map.contains_key(&key) {
            if let Some(ConstVal::Float(bits)) = self.const_value(&st.crate_name, &key) {
                let slot = self.const_slot(&st.crate_name, &key);
                if let Some(width) = self.const_types.get(&slot).and_then(Width::of) {
                    return Some(FloatValue::Constant(f64::from_bits(bits), width));
                }
            }
        }
        let ssa = st.current_ssa(&key);
        if !st.ssa_map.contains_key(&key)
            && ssa == key
            && self
                .resolve_ssa_key_type(st, &key)
                .is_some_and(|t| t.is_float())
        {
            return None;
        }
        Some(st.floats.get(&ssa).cloned().unwrap_or_else(|| {
            let width = self
                .resolve_ssa_key_type(st, &key)
                .as_ref()
                .and_then(Width::of);
            FloatValue::Symbol(ssa, width)
        }))
    }

    pub(crate) fn float_atom(
        &self,
        op: BinOp,
        l: &Expr,
        r: &Expr,
        st: &VerifyState,
        subst: &HashMap<String, LinExpr>,
    ) -> Option<Formula> {
        compare(
            op,
            &self.float_value(l, st, subst)?,
            &self.float_value(r, st, subst)?,
        )
    }
}

#[cfg(test)]
mod tests;
