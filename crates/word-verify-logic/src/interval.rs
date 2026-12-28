use std::collections::BTreeMap;
use word_smt::{Formula, LinExpr};

use crate::facts::Facts;

fn checked_i128_div_floor(a: i128, b: i128) -> Option<i128> {
    if b <= 0 {
        return None;
    }
    let q = a.checked_div(b)?;
    let r = a.checked_rem(b)?;
    if r < 0 {
        q.checked_sub(1)
    } else {
        Some(q)
    }
}

fn checked_i128_div_ceil(a: i128, b: i128) -> Option<i128> {
    if b <= 0 {
        return None;
    }
    let q = a.checked_div(b)?;
    let r = a.checked_rem(b)?;
    if r > 0 {
        q.checked_add(1)
    } else {
        Some(q)
    }
}

#[derive(Default)]
struct Bounds<'a> {
    lo: BTreeMap<&'a str, i128>,
    hi: BTreeMap<&'a str, i128>,
}

impl Bounds<'_> {
    fn join(&mut self, other: &Self) {
        self.lo.retain(|v, lo| {
            let Some(&n) = other.lo.get(v) else {
                return false;
            };
            *lo = (*lo).min(n);
            true
        });
        self.hi.retain(|v, hi| {
            let Some(&n) = other.hi.get(v) else {
                return false;
            };
            *hi = (*hi).max(n);
            true
        });
    }
}

#[derive(PartialEq, Eq, PartialOrd, Ord)]
enum Coefficients<'a> {
    Single(&'a str, i128),
    Multiple(Vec<(&'a str, i128)>),
}

impl<'a> Coefficients<'a> {
    fn new(lin: &'a LinExpr, skip: Option<&str>) -> Self {
        let mut terms = lin
            .coeffs
            .iter()
            .filter(|(v, _)| Some(v.as_str()) != skip)
            .map(|(v, &c)| (v.as_str(), c));
        if lin.coeffs.len() == 1 + usize::from(skip.is_some()) {
            if let Some((v, c)) = terms.next() {
                return Self::Single(v, c);
            }
        }
        Self::Multiple(terms.collect())
    }

    fn negated(mut self) -> Option<Self> {
        match &mut self {
            Self::Single(_, c) => *c = c.checked_neg()?,
            Self::Multiple(terms) => {
                for (_, c) in terms {
                    *c = c.checked_neg()?;
                }
            }
        }
        Some(self)
    }
}

#[derive(Clone, Copy)]
enum Side {
    Lower,
    Upper,
}

#[derive(Default)]
struct IntervalEnv<'a, 'p> {
    parent: Option<&'p Self>,
    bounds: Bounds<'a>,
    direct_le: BTreeMap<Coefficients<'a>, i128>,
    inconsistent: bool,
}

impl<'a> IntervalEnv<'a, '_> {
    fn lower(&self, var: &str) -> Option<i128> {
        self.bounds
            .lo
            .get(var)
            .copied()
            .or_else(|| self.parent?.lower(var))
    }

    fn upper(&self, var: &str) -> Option<i128> {
        self.bounds
            .hi
            .get(var)
            .copied()
            .or_else(|| self.parent?.upper(var))
    }

    fn direct(&self, coeffs: &Coefficients<'_>) -> Option<i128> {
        self.direct_le
            .get(coeffs)
            .copied()
            .or_else(|| self.parent?.direct(coeffs))
    }

    fn tighten_lo(&mut self, var: &'a str, v: i128) -> bool {
        let previous = self.lower(var);
        if previous.is_some_and(|lo| lo >= v) {
            return false;
        }
        self.bounds.lo.insert(var, v);
        self.inconsistent |= self.upper(var).is_some_and(|hi| v > hi);
        previous.is_some()
    }

    fn tighten_hi(&mut self, var: &'a str, v: i128) -> bool {
        let previous = self.upper(var);
        if previous.is_some_and(|hi| hi <= v) {
            return false;
        }
        self.bounds.hi.insert(var, v);
        self.inconsistent |= self.lower(var).is_some_and(|lo| lo > v);
        previous.is_some()
    }

    fn record_direct_le(&mut self, lin: &'a LinExpr) {
        if lin.coeffs.is_empty() {
            if lin.constant > 0 {
                self.inconsistent = true;
            }
            return;
        }
        if let Some(bound) = lin.constant.checked_neg() {
            let key = Coefficients::new(lin, None);
            if self.direct(&key).is_none_or(|old| bound < old) {
                self.direct_le.insert(key, bound);
            }
        }
    }

    fn eval_bound(&self, lin: &LinExpr, skip: Option<&str>, side: Side) -> Option<i128> {
        let inferred = lin.coeffs.iter().try_fold(lin.constant, |acc, (var, &c)| {
            if c == 0 || Some(var.as_str()) == skip {
                return Some(acc);
            }
            let value = match (side, c > 0) {
                (Side::Upper, true) | (Side::Lower, false) => self.upper(var)?,
                _ => self.lower(var)?,
            };
            acc.checked_add(c.checked_mul(value)?)
        });
        let key = Coefficients::new(lin, skip);
        let bound = match side {
            Side::Upper => self.direct(&key),
            Side::Lower => key
                .negated()
                .and_then(|neg| self.direct(&neg))
                .and_then(i128::checked_neg),
        };
        let direct = bound.and_then(|v| v.checked_add(lin.constant));
        match (side, inferred, direct) {
            (Side::Upper, Some(a), Some(b)) => Some(a.min(b)),
            (Side::Lower, Some(a), Some(b)) => Some(a.max(b)),
            _ => inferred.or(direct),
        }
    }

    fn apply_le(&mut self, lin: &'a LinExpr) -> bool {
        self.record_direct_le(lin);
        let mut changed = false;
        for (v, &c) in &lin.coeffs {
            let rest_lo = if lin.coeffs.len() == 1 {
                lin.constant
            } else if let Some(lo) = self.eval_bound(lin, Some(v), Side::Lower) {
                lo
            } else {
                continue;
            };
            if c > 0 {
                if let Some(ub) = rest_lo
                    .checked_neg()
                    .and_then(|n| checked_i128_div_floor(n, c))
                {
                    changed |= self.tighten_hi(v, ub);
                }
            } else if c < 0 {
                if let Some(lb) = c
                    .checked_neg()
                    .and_then(|d| checked_i128_div_ceil(rest_lo, d))
                {
                    changed |= self.tighten_lo(v, lb);
                }
            }
        }
        changed
    }

    fn apply_nnf(&mut self, f: &'a Formula, depth: usize) -> bool {
        if self.inconsistent || depth > 8 {
            return false;
        }
        match f {
            Formula::True | Formula::Unknown(_) => false,
            Formula::False => {
                self.inconsistent = true;
                false
            }
            Formula::Le(lin) => self.apply_le(lin),
            Formula::And(fs) => {
                let mut changed = false;
                for sub in fs {
                    changed |= self.apply_nnf(sub, depth);
                }
                changed
            }
            Formula::Or(fs) => {
                let mut common: Option<Bounds> = None;
                for sub in fs {
                    let mut branch = IntervalEnv {
                        parent: Some(self),
                        ..IntervalEnv::default()
                    };
                    for _ in 0..4 {
                        if !branch.apply_nnf(sub, depth + 1) || branch.inconsistent {
                            break;
                        }
                    }
                    if branch.inconsistent {
                        continue;
                    }
                    if let Some(bounds) = &mut common {
                        bounds.join(&branch.bounds);
                    } else {
                        common = Some(branch.bounds);
                    }
                }
                let Some(bounds) = common else {
                    self.inconsistent = true;
                    return false;
                };
                let mut changed = false;
                for (v, lo) in bounds.lo {
                    changed |= self.tighten_lo(v, lo);
                }
                for (v, hi) in bounds.hi {
                    changed |= self.tighten_hi(v, hi);
                }
                changed
            }
            Formula::Not(_) => false,
        }
    }
}

fn normalize_negations(f: &mut Formula) {
    match f {
        Formula::And(fs) | Formula::Or(fs) => fs.iter_mut().for_each(normalize_negations),
        Formula::Not(_) => *f = f.to_nnf(),
        _ => {}
    }
}

pub fn extract_lin_bounds(path_conds: &Facts, expr: &LinExpr) -> Option<(i128, i128)> {
    if let Some(c) = expr.as_const() {
        return Some((c, c));
    }
    let mut nnfs = path_conds.cone_of_value(expr).facts;
    nnfs.iter_mut().for_each(normalize_negations);
    let mut env = IntervalEnv::default();
    for _ in 0..12 {
        let mut changed = false;
        for f in &nnfs {
            if env.apply_nnf(f, 0) {
                changed = true;
            }
            if env.inconsistent {
                return None;
            }
        }
        if !changed {
            break;
        }
    }
    let lo = env.eval_bound(expr, None, Side::Lower);
    let hi = env.eval_bound(expr, None, Side::Upper);
    match (lo, hi) {
        (Some(l), Some(h)) if l <= h => Some((l, h)),
        _ => None,
    }
}
