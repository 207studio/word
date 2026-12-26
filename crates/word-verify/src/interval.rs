use std::collections::{BTreeMap, BTreeSet};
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

/// Exact checked ceiling division `ceil(a / b)` for `b > 0`.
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

#[derive(Clone, Default)]
struct IntervalEnv {
    lo: BTreeMap<String, i128>,
    hi: BTreeMap<String, i128>,
    /// Direct upper bounds `coeffs <= bound` (from `Formula::Le(coeffs + c)` => `coeffs <= -c`).
    direct_le: BTreeMap<BTreeMap<String, i128>, i128>,
    inconsistent: bool,
}

impl IntervalEnv {
    fn tighten_lo(&mut self, var: &str, v: i128) -> bool {
        let entry = self.lo.entry(var.to_string()).or_insert(v);
        let changed = if v > *entry {
            *entry = v;
            true
        } else {
            false
        };
        if let Some(&h) = self.hi.get(var) {
            if *entry > h {
                self.inconsistent = true;
            }
        }
        changed
    }

    fn tighten_hi(&mut self, var: &str, v: i128) -> bool {
        let entry = self.hi.entry(var.to_string()).or_insert(v);
        let changed = if v < *entry {
            *entry = v;
            true
        } else {
            false
        };
        if let Some(&l) = self.lo.get(var) {
            if l > *entry {
                self.inconsistent = true;
            }
        }
        changed
    }

    fn record_direct_le(&mut self, lin: &LinExpr) {
        if lin.coeffs.is_empty() {
            if lin.constant > 0 {
                self.inconsistent = true;
            }
            return;
        }
        if let Some(bound) = lin.constant.checked_neg() {
            let entry = self.direct_le.entry(lin.coeffs.clone()).or_insert(bound);
            if bound < *entry {
                *entry = bound;
            }
        }
    }

    fn eval_lin_bounds(&self, lin: &LinExpr) -> (Option<i128>, Option<i128>) {
        let mut lo_acc: Option<i128> = Some(lin.constant);
        let mut hi_acc: Option<i128> = Some(lin.constant);
        for (v, &c) in &lin.coeffs {
            if c > 0 {
                lo_acc = lo_acc.and_then(|acc| {
                    self.lo
                        .get(v)
                        .and_then(|&vl| c.checked_mul(vl))
                        .and_then(|t| acc.checked_add(t))
                });
                hi_acc = hi_acc.and_then(|acc| {
                    self.hi
                        .get(v)
                        .and_then(|&vh| c.checked_mul(vh))
                        .and_then(|t| acc.checked_add(t))
                });
            } else if c < 0 {
                lo_acc = lo_acc.and_then(|acc| {
                    self.hi
                        .get(v)
                        .and_then(|&vh| c.checked_mul(vh))
                        .and_then(|t| acc.checked_add(t))
                });
                hi_acc = hi_acc.and_then(|acc| {
                    self.lo
                        .get(v)
                        .and_then(|&vl| c.checked_mul(vl))
                        .and_then(|t| acc.checked_add(t))
                });
            }
        }
        if !lin.coeffs.is_empty() {
            if let Some(&ub) = self.direct_le.get(&lin.coeffs) {
                if let Some(direct_hi) = ub.checked_add(lin.constant) {
                    hi_acc = Some(match hi_acc {
                        Some(prev) => prev.min(direct_hi),
                        None => direct_hi,
                    });
                }
            }
            let mut neg_coeffs = BTreeMap::new();
            let mut neg_ok = true;
            for (v, &c) in &lin.coeffs {
                if let Some(nc) = c.checked_neg() {
                    neg_coeffs.insert(v.clone(), nc);
                } else {
                    neg_ok = false;
                    break;
                }
            }
            if neg_ok {
                if let Some(&neg_ub) = self.direct_le.get(&neg_coeffs) {
                    if let Some(direct_lo) = neg_ub
                        .checked_neg()
                        .and_then(|x| x.checked_add(lin.constant))
                    {
                        lo_acc = Some(match lo_acc {
                            Some(prev) => prev.max(direct_lo),
                            None => direct_lo,
                        });
                    }
                }
            }
        }
        (lo_acc, hi_acc)
    }

    fn apply_le(&mut self, lin: &LinExpr) -> bool {
        self.record_direct_le(lin);
        if lin.coeffs.is_empty() {
            if lin.constant > 0 {
                self.inconsistent = true;
            }
            return false;
        }
        let mut changed = false;
        for (v, &c) in &lin.coeffs {
            // Compute lower bound on `rest = lin - c * v`:
            let mut rest_coeffs = lin.coeffs.clone();
            rest_coeffs.remove(v);
            let rest = LinExpr {
                coeffs: rest_coeffs,
                constant: lin.constant,
            };
            let (rest_lo_opt, _) = self.eval_lin_bounds(&rest);
            if let Some(rest_lo) = rest_lo_opt {
                if c > 0 {
                    // c * v <= -rest_lo => v <= floor(-rest_lo / c)
                    if let Some(ub) = rest_lo
                        .checked_neg()
                        .and_then(|n| checked_i128_div_floor(n, c))
                    {
                        if self.tighten_hi(v, ub) {
                            changed = true;
                        }
                    }
                } else if c < 0 {
                    // (-c) * v >= rest_lo => v >= ceil(rest_lo / (-c))
                    if let Some(lb) = c
                        .checked_neg()
                        .and_then(|d| checked_i128_div_ceil(rest_lo, d))
                    {
                        if self.tighten_lo(v, lb) {
                            changed = true;
                        }
                    }
                }
            }
        }
        changed
    }

    fn apply_nnf(&mut self, f: &Formula, depth: usize) -> bool {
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
                    if self.apply_nnf(sub, depth) {
                        changed = true;
                    }
                }
                changed
            }
            Formula::Or(fs) => {
                if fs.is_empty() {
                    self.inconsistent = true;
                    return false;
                }
                let mut branches: Vec<IntervalEnv> = Vec::with_capacity(fs.len());
                for sub in fs {
                    let mut b = self.clone();
                    for _ in 0..4 {
                        if !b.apply_nnf(sub, depth + 1) || b.inconsistent {
                            break;
                        }
                    }
                    if !b.inconsistent {
                        branches.push(b);
                    }
                }
                if branches.is_empty() {
                    self.inconsistent = true;
                    return false;
                }
                let mut changed = false;
                let mut all_vars: BTreeSet<String> = BTreeSet::new();
                for b in &branches {
                    for k in b.lo.keys().chain(b.hi.keys()) {
                        all_vars.insert(k.clone());
                    }
                }
                for v in all_vars {
                    let mut merged_lo: Option<i128> = None;
                    let mut all_have_lo = true;
                    for b in &branches {
                        if let Some(&bl) = b.lo.get(&v) {
                            merged_lo = Some(match merged_lo {
                                Some(prev) => prev.min(bl),
                                None => bl,
                            });
                        } else {
                            all_have_lo = false;
                            break;
                        }
                    }
                    if all_have_lo {
                        if let Some(ml) = merged_lo {
                            if self.tighten_lo(&v, ml) {
                                changed = true;
                            }
                        }
                    }
                    let mut merged_hi: Option<i128> = None;
                    let mut all_have_hi = true;
                    for b in &branches {
                        if let Some(&bh) = b.hi.get(&v) {
                            merged_hi = Some(match merged_hi {
                                Some(prev) => prev.max(bh),
                                None => bh,
                            });
                        } else {
                            all_have_hi = false;
                            break;
                        }
                    }
                    if all_have_hi {
                        if let Some(mh) = merged_hi {
                            if self.tighten_hi(&v, mh) {
                                changed = true;
                            }
                        }
                    }
                }
                changed
            }
            Formula::Not(_) => false,
        }
    }
}

/// Soundly extracts finite constant bounds `[lo, hi]` for `expr` implied by `path_conds`
/// using checked `i128` interval propagation (DX #4).
pub(crate) fn extract_lin_bounds(path_conds: &Facts, expr: &LinExpr) -> Option<(i128, i128)> {
    if let Some(c) = expr.as_const() {
        return Some((c, c));
    }
    let nnfs: Vec<Formula> = path_conds
        .cone_of_value(expr)
        .facts
        .iter()
        .map(|f| f.to_nnf())
        .collect();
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
    let (lo, hi) = env.eval_lin_bounds(expr);
    match (lo, hi) {
        (Some(l), Some(h)) if l <= h => Some((l, h)),
        _ => None,
    }
}
