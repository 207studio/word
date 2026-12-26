use crate::prove::comparison;
use std::collections::BTreeSet;
use word_ast::ast::{BinOp, Type};
use word_smt::{Formula, LinExpr};

pub const FLOAT_ATOM: &str = "?cmp:";

const MAX_KEY_LEN: usize = 4096;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Width {
    Single,
    Double,
}

impl Width {
    pub fn of(ty: &Type) -> Option<Self> {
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
pub enum Numeral {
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
pub enum FloatValue {
    Literal(Numeral),
    Constant(f64, Width),
    Symbol(String, Option<Width>),
}

impl FloatValue {
    pub fn width(&self) -> Option<Width> {
        match self {
            Self::Literal(_) => None,
            Self::Constant(_, width) => Some(*width),
            Self::Symbol(_, width) => *width,
        }
    }

    pub fn widen_to(&self, target: Width) -> Option<Self> {
        match self {
            Self::Literal(n) => Some(Self::Constant(n.round(target), target)),
            Self::Constant(value, width) => {
                (*width <= target).then_some(Self::Constant(*value, target))
            }
            Self::Symbol(key, width) => (target == Width::Double || *width == Some(Width::Single))
                .then(|| Self::Symbol(key.clone(), Some(target))),
        }
    }

    pub fn negated(&self) -> Option<Self> {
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

    pub fn cast(&self, ty: &Type) -> Option<Self> {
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

pub fn arithmetic(op: BinOp, a: &FloatValue, b: &FloatValue) -> Option<FloatValue> {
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

pub fn ordinal(value: f64) -> i128 {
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

pub fn compare(op: BinOp, l: &FloatValue, r: &FloatValue) -> Option<Formula> {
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

pub fn settle_ordered(facts: &[Formula], goal: &Formula) -> Option<Vec<Formula>> {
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

pub fn without_float_constraints(facts: &[Formula], goal: &Formula) -> Option<Vec<Formula>> {
    if mentions_float(goal) || !facts.iter().any(mentions_float) {
        return None;
    }
    Some(facts.iter().map(|f| relaxed(&f.to_nnf())).collect())
}
