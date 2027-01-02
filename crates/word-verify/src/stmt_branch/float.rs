use crate::interval::extract_lin_bounds;
use crate::state::VerifyState;
use crate::UnitCx;
use word_ast::BinOp;
use word_smt::{Formula, LinExpr};
use word_verify_logic::float::{compare, ordinal, settle_ordered, FloatValue, Width, FLOAT_ATOM};

impl UnitCx<'_, '_> {
    fn arm_float_bounds(&self, arm: &VerifyState, key: &str, width: Width) -> Option<(i128, i128)> {
        let value = arm.floats.get(&arm.current_ssa(key))?.widen_to(width)?;
        match &value {
            FloatValue::Constant(n, _) if !n.is_nan() => Some((ordinal(*n), ordinal(*n))),
            FloatValue::Symbol(symbol, _) => {
                let ordered = compare(BinOp::Eq, &value, &value)?;
                self.prove_internal(&arm.path_conds, &ordered).ok()?;
                let ord = LinExpr::var(format!("{FLOAT_ATOM}ord:{symbol}"));
                let mut facts = arm.path_conds.to_vec();
                facts.push(ordered);
                let mut settled = crate::facts::Facts::default();
                settled.extend(settle_ordered(&facts, &Formula::True)?);
                let limit = ordinal(f64::INFINITY);
                settled.push(Formula::ge(ord.clone(), LinExpr::constant(-limit)));
                settled.push(Formula::le(ord.clone(), LinExpr::constant(limit)));
                extract_lin_bounds(&settled, &ord)
            }
            _ => None,
        }
    }

    pub(super) fn join_float_bounds(&self, st: &mut VerifyState, key: &str, arms: &[&VerifyState]) {
        let name = st.current_ssa(key);
        let Some(value) = st.floats.get(&name) else {
            return;
        };
        let Some(width) = value.width() else { return };
        let bounds = arms
            .iter()
            .try_fold((i128::MAX, i128::MIN), |(lo, hi), arm| {
                let (l, h) = self.arm_float_bounds(arm, key, width)?;
                Some((lo.min(l), hi.max(h)))
            });
        if let Some((lo, hi)) = bounds.filter(|(lo, hi)| lo <= hi) {
            if let Some(ordered) = compare(BinOp::Eq, value, value) {
                let ord = LinExpr::var(format!("{FLOAT_ATOM}ord:{name}"));
                st.path_conds.push(ordered);
                st.path_conds
                    .push(Formula::ge(ord.clone(), LinExpr::constant(lo)));
                st.path_conds.push(Formula::le(ord, LinExpr::constant(hi)));
            }
        }
    }
}
