use word_ast::ast::{BinOp, Type};
use word_smt::{Formula, LinExpr};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BitRewrite {
    Left,
    Right,
    Constant(i128),
}

pub fn all_ones(ty: &Type) -> i128 {
    match ty.int_bounds() {
        Some((0, max)) => max,
        _ => -1,
    }
}

pub fn bit_identity(
    op: BinOp,
    same: bool,
    left: Option<i128>,
    right: Option<i128>,
    ones: i128,
) -> Option<BitRewrite> {
    use BitRewrite::{Constant, Left, Right};
    match (op, left, right) {
        (BinOp::BitAnd, Some(a), Some(b)) => Some(Constant(a & b)),
        (BinOp::BitOr, Some(a), Some(b)) => Some(Constant(a | b)),
        (BinOp::BitAnd | BinOp::BitOr, ..) if same => Some(Left),
        (BinOp::BitAnd, Some(0), _) | (BinOp::BitAnd, _, Some(0)) => Some(Constant(0)),
        (BinOp::BitAnd, Some(a), _) if a == ones => Some(Right),
        (BinOp::BitAnd, _, Some(b)) if b == ones => Some(Left),
        (BinOp::BitOr, Some(0), _) => Some(Right),
        (BinOp::BitOr, _, Some(0)) => Some(Left),
        (BinOp::BitOr, Some(a), _) if a == ones => Some(Constant(ones)),
        (BinOp::BitOr, _, Some(b)) if b == ones => Some(Constant(ones)),
        _ => None,
    }
}

pub fn is_low_mask(mask: i128) -> bool {
    if mask < 0 {
        return false;
    }
    let u = mask as u128;
    u.wrapping_add(1) & u == 0
}

pub fn order(a: &LinExpr, b: &LinExpr) -> std::cmp::Ordering {
    (&a.coeffs, a.constant).cmp(&(&b.coeffs, b.constant))
}

pub fn cancel_xor(leaves: Vec<LinExpr>) -> (Vec<LinExpr>, i128) {
    let mut constant = 0i128;
    let mut vars = Vec::new();
    for leaf in leaves {
        match leaf.as_const() {
            Some(c) => constant ^= c,
            None => vars.push(leaf),
        }
    }
    vars.sort_by(order);
    let mut kept: Vec<LinExpr> = Vec::new();
    for leaf in vars {
        if kept.last() == Some(&leaf) {
            kept.pop();
        } else {
            kept.push(leaf);
        }
    }
    (kept, constant)
}

pub fn bit_bounds(
    op: BinOp,
    t: &LinExpr,
    (a, a_nonneg): (Option<&LinExpr>, bool),
    (b, b_nonneg): (Option<&LinExpr>, bool),
) -> Option<Vec<Formula>> {
    let a = a.filter(|_| a_nonneg);
    let b = b.filter(|_| b_nonneg);
    if op == BinOp::BitAnd {
        let bounds: Vec<Formula> = [b, a]
            .into_iter()
            .flatten()
            .map(|side| Formula::le(t.clone(), side.clone()))
            .collect();
        return (!bounds.is_empty()).then_some(bounds);
    }
    let (a, b) = a.zip(b)?;
    let mut bounds = Vec::new();
    if op == BinOp::BitOr {
        bounds.push(Formula::ge(t.clone(), a.clone()));
        bounds.push(Formula::ge(t.clone(), b.clone()));
    }
    if let Some(sum) = a.checked_add(b) {
        bounds.push(Formula::le(t.clone(), sum));
    }
    Some(bounds)
}

pub fn shr_bounds(t: &LinExpr, x: &LinExpr, amount: Option<u32>) -> Vec<Formula> {
    let mut bounds = vec![Formula::le(t.clone(), x.clone())];
    let Some(k) = amount.filter(|k| *k < 64) else {
        return bounds;
    };
    let unit = 1i128 << k;
    let scaled = t.checked_scale(unit);
    let top = scaled
        .as_ref()
        .and_then(|s| s.checked_add(&LinExpr::constant(unit - 1)));
    if let (Some(scaled), Some(top)) = (scaled, top) {
        bounds.push(Formula::le(scaled, x.clone()));
        bounds.push(Formula::le(x.clone(), top));
    }
    bounds
}
