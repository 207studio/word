use std::collections::{BTreeMap, BTreeSet, HashMap};
use word_ast::ast::*;
use word_smt::{Formula, LinExpr};

use crate::smt_bridge::comparison;
use crate::state::{single_var, ConstVal, ExprInfo, VerifyState};
use crate::summary::field_path;
use crate::Verifier;

pub(crate) const FLOAT_ATOM: &str = "?cmp:";

const MAX_MODEL_DEPTH: usize = 32;
const MAX_KEY_LEN: usize = 4096;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Width {
    Single,
    Double,
}

impl Width {
    pub(crate) fn of(ty: &Type) -> Option<Self> {
        match ty {
            Type::F32 => Some(Self::Single),
            Type::F64 => Some(Self::Double),
            _ => None,
        }
    }

    fn name(self) -> &'static str {
        match self {
            Self::Single => "f32",
            Self::Double => "f64",
        }
    }
}

#[derive(Debug, Clone, Copy)]
pub(crate) enum Numeral {
    Int(i64),
    Real(f64),
}

impl Numeral {
    fn round(self, width: Width) -> f64 {
        match (self, width) {
            (Self::Int(n), Width::Single) => f64::from(n as f32),
            (Self::Int(n), Width::Double) => n as f64,
            (Self::Real(x), Width::Single) => f64::from(x as f32),
            (Self::Real(x), Width::Double) => x,
        }
    }

    fn settled(self) -> Option<f64> {
        let (narrow, wide) = (self.round(Width::Single), self.round(Width::Double));
        (narrow.to_bits() == wide.to_bits() || wide.is_nan()).then_some(wide)
    }
}

#[derive(Debug, Clone)]
pub(crate) enum FloatValue {
    Literal(Numeral),
    Constant(f64, Width),
    Symbol(String, Option<Width>),
}

impl FloatValue {
    fn width(&self) -> Option<Width> {
        match self {
            Self::Literal(_) => None,
            Self::Constant(_, width) => Some(*width),
            Self::Symbol(_, width) => *width,
        }
    }

    fn widen_to(&self, target: Width) -> Option<Self> {
        match self {
            Self::Literal(n) => Some(Self::Constant(n.round(target), target)),
            Self::Constant(value, width) => {
                (*width <= target).then_some(Self::Constant(*value, target))
            }
            Self::Symbol(key, width) => (target == Width::Double || *width == Some(Width::Single))
                .then(|| Self::Symbol(key.clone(), Some(target))),
        }
    }

    pub(crate) fn negated(&self) -> Option<Self> {
        match self {
            Self::Literal(Numeral::Int(n)) => {
                n.checked_neg().map(|n| Self::Literal(Numeral::Int(n)))
            }
            Self::Literal(Numeral::Real(x)) => Some(Self::Literal(Numeral::Real(-x))),
            Self::Constant(value, width) => Some(Self::Constant(-value, *width)),
            Self::Symbol(key, width) => Some(Self::Symbol(format!("-({key})"), *width)),
        }
    }

    fn key(&self, width: Option<Width>) -> Option<String> {
        let literal = |value: f64| format!("?L{}", value.to_bits());
        match self {
            Self::Literal(n) => width
                .map(|w| n.round(w))
                .or_else(|| n.settled())
                .map(literal),
            Self::Constant(value, _) => Some(literal(*value)),
            Self::Symbol(key, _) => Some(key.clone()),
        }
    }

    fn cast(&self, ty: &Type) -> Option<Self> {
        let target = Width::of(ty);
        match (self, target) {
            (Self::Literal(n), Some(width)) => Some(Self::Constant(n.round(width), width)),
            (Self::Constant(value, _), Some(width)) => {
                Some(Self::Constant(Numeral::Real(*value).round(width), width))
            }
            (Self::Literal(Numeral::Int(n)), None) => {
                Some(Self::Symbol(format!("(?I{n} as {})", ty.display()), None))
            }
            _ => {
                let key = self.key(Some(self.width().unwrap_or(Width::Double)))?;
                (key.len() <= MAX_KEY_LEN)
                    .then(|| Self::Symbol(format!("({key} as {})", ty.display()), target))
            }
        }
    }
}

fn fold(op: BinOp, a: Numeral, b: Numeral) -> Option<Numeral> {
    match (a, b) {
        (Numeral::Int(a), Numeral::Int(b)) => match op {
            BinOp::Add => a.checked_add(b),
            BinOp::Sub => a.checked_sub(b),
            BinOp::Mul => a.checked_mul(b),
            BinOp::Div => a.checked_div(b),
            _ => None,
        }
        .map(Numeral::Int),
        (Numeral::Real(a), Numeral::Real(b)) => match op {
            BinOp::Add => Some(a + b),
            BinOp::Sub => Some(a - b),
            BinOp::Mul => Some(a * b),
            BinOp::Div => Some(a / b),
            _ => None,
        }
        .map(Numeral::Real),
        _ => None,
    }
}

pub(crate) fn arithmetic(op: BinOp, a: &FloatValue, b: &FloatValue) -> Option<FloatValue> {
    if let (FloatValue::Literal(a), FloatValue::Literal(b)) = (a, b) {
        return fold(op, *a, *b).map(FloatValue::Literal);
    }
    let width = a.width().max(b.width());
    let (a, b) = (a.key(width)?, b.key(width)?);
    (a.len() + b.len() <= MAX_KEY_LEN).then(|| {
        let key = format!("({a}{}{b}){}", op.sym(), width.map_or("", Width::name));
        FloatValue::Symbol(key, width)
    })
}

pub(crate) fn ordinal(value: f64) -> i128 {
    let bits = value.to_bits();
    let magnitude = i128::from(bits & !(1u64 << 63));
    if bits >> 63 == 0 {
        magnitude
    } else {
        -magnitude
    }
}

struct Side {
    ord: LinExpr,
    ordered: Formula,
}

impl Side {
    fn constant(value: f64) -> Self {
        if value.is_nan() {
            Self {
                ord: LinExpr::constant(0),
                ordered: Formula::False,
            }
        } else {
            Self {
                ord: LinExpr::constant(ordinal(value)),
                ordered: Formula::True,
            }
        }
    }

    fn symbol(key: &str) -> Self {
        let nan = LinExpr::var(format!("{FLOAT_ATOM}nan:{key}"));
        Self {
            ord: LinExpr::var(format!("{FLOAT_ATOM}ord:{key}")),
            ordered: Formula::le(nan, LinExpr::constant(0)),
        }
    }

    fn of(value: &FloatValue, other: &FloatValue) -> Self {
        match value {
            FloatValue::Constant(value, _) => Self::constant(*value),
            FloatValue::Symbol(key, _) => Self::symbol(key),
            FloatValue::Literal(n) => {
                let exact = match other.width() {
                    Some(width) => Some(n.round(width)),
                    None if matches!(other, FloatValue::Literal(_)) => Some(n.round(Width::Double)),
                    None => n.settled(),
                };
                exact.map_or_else(
                    || {
                        let bits = n.round(Width::Double).to_bits();
                        let against = other.key(None).unwrap_or_default();
                        let opaque = Self::symbol(&format!("?U{bits}@{against}"));
                        Self {
                            ord: opaque.ord,
                            ordered: Formula::True,
                        }
                    },
                    Self::constant,
                )
            }
        }
    }
}

fn conjunction(parts: [Formula; 3]) -> Formula {
    if parts.iter().any(|p| matches!(p, Formula::False)) {
        return Formula::False;
    }
    let mut kept: Vec<Formula> = parts
        .into_iter()
        .filter(|p| !matches!(p, Formula::True))
        .collect();
    match kept.len() {
        0 => Formula::True,
        1 => kept.remove(0),
        _ => Formula::And(kept),
    }
}

pub(crate) fn compare(op: BinOp, l: &FloatValue, r: &FloatValue) -> Option<Formula> {
    let base = match op {
        BinOp::Ne => BinOp::Eq,
        BinOp::Eq | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => op,
        _ => return None,
    };
    let (a, b) = (Side::of(l, r), Side::of(r, l));
    let order = match (a.ord.as_const(), b.ord.as_const()) {
        (Some(x), Some(y)) => {
            let holds = match base {
                BinOp::Eq => x == y,
                BinOp::Lt => x < y,
                BinOp::Le => x <= y,
                BinOp::Gt => x > y,
                _ => x >= y,
            };
            if holds {
                Formula::True
            } else {
                Formula::False
            }
        }
        _ => comparison(base, a.ord, b.ord)?,
    };
    let positive = conjunction([a.ordered, b.ordered, order]);
    Some(if op == BinOp::Ne {
        Formula::negation(positive)
    } else {
        positive
    })
}

fn mentions_float(f: &Formula) -> bool {
    match f {
        Formula::Le(e) => e.coeffs.keys().any(|v| v.starts_with(FLOAT_ATOM)),
        Formula::And(fs) | Formula::Or(fs) => fs.iter().any(mentions_float),
        Formula::Not(g) => mentions_float(g),
        Formula::True | Formula::False | Formula::Unknown(_) => false,
    }
}

fn holds_trivially(f: &Formula) -> bool {
    match f {
        Formula::True => true,
        Formula::And(fs) => fs.iter().all(holds_trivially),
        _ => false,
    }
}

fn relaxed(f: &Formula) -> Formula {
    match f {
        Formula::Le(_) if mentions_float(f) => Formula::True,
        Formula::And(fs) => Formula::And(fs.iter().map(relaxed).collect()),
        Formula::Or(fs) => {
            let parts: Vec<Formula> = fs.iter().map(relaxed).collect();
            if parts.iter().any(holds_trivially) {
                Formula::True
            } else {
                Formula::Or(parts)
            }
        }
        other => other.clone(),
    }
}

fn nan_flag(e: &LinExpr, constant: i128, coefficient: i128) -> Option<&str> {
    let (name, found) = e.coeffs.iter().next()?;
    (e.constant == constant
        && e.coeffs.len() == 1
        && *found == coefficient
        && name.starts_with(FLOAT_ATOM))
    .then_some(name.as_str())
    .filter(|name| name[FLOAT_ATOM.len()..].starts_with("nan:"))
}

fn ordered_units(f: &Formula, out: &mut BTreeSet<String>) {
    match f {
        Formula::And(fs) => fs.iter().for_each(|g| ordered_units(g, out)),
        Formula::Le(e) => out.extend(nan_flag(e, 0, 1).map(str::to_string)),
        _ => {}
    }
}

fn settled(f: &Formula, ordered: &BTreeSet<String>) -> Formula {
    let refuted = |g: &Formula| matches!(g, Formula::Le(e) if nan_flag(e, 1, -1).is_some_and(|v| ordered.contains(v)));
    match f {
        Formula::And(fs) => Formula::And(fs.iter().map(|g| settled(g, ordered)).collect()),
        Formula::Or(fs) => {
            let mut parts: Vec<Formula> = fs
                .iter()
                .filter(|g| !refuted(g))
                .map(|g| settled(g, ordered))
                .collect();
            if parts.len() == 1 {
                parts.remove(0)
            } else {
                Formula::Or(parts)
            }
        }
        other => other.clone(),
    }
}

pub(crate) fn settle_ordered(facts: &[Formula], goal: &Formula) -> Option<Vec<Formula>> {
    if !facts.iter().any(mentions_float) {
        return None;
    }
    let mut ordered = BTreeSet::new();
    facts.iter().for_each(|f| ordered_units(f, &mut ordered));
    ordered_units(&Formula::negation(goal.clone()).to_nnf(), &mut ordered);
    (!ordered.is_empty()).then(|| {
        facts
            .iter()
            .map(|f| settled(&f.to_nnf(), &ordered))
            .collect()
    })
}

pub(crate) fn without_float_constraints(facts: &[Formula], goal: &Formula) -> Option<Vec<Formula>> {
    if mentions_float(goal) || !facts.iter().any(mentions_float) {
        return None;
    }
    Some(facts.iter().map(|f| relaxed(&f.to_nnf())).collect())
}

impl VerifyState {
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
            self.floats.insert(ssa.to_string(), bound);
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
        self.floats.insert(name.clone(), bound);
        Some(LinExpr::var(name))
    }
}

impl<'a> Verifier<'a> {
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
