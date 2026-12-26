use std::collections::HashMap;
use word_ast::ast::*;
use word_smt::{Formula, LinExpr};

use crate::confirm::Term;
use crate::nonlinear::Wanted;
use crate::smt_bridge::Obligation;
use crate::state::{single_var, OpTerm, VerifyState};
use crate::Verifier;

const MAX_ALIAS_HOPS: usize = 8;
const MAX_XOR_DEPTH: usize = 8;
const MAX_XOR_LEAVES: usize = 16;
const MAX_OP_TERMS: usize = 256;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum BitRewrite {
    Left,
    Right,
    Constant(i128),
}

enum Simplified {
    Value(LinExpr),
    Operands(Vec<LinExpr>),
}

pub(crate) struct ShiftSyntax<'a> {
    pub(crate) op: BinOp,
    pub(crate) expr: &'a Expr,
    pub(crate) r: &'a Expr,
}

pub(crate) fn all_ones(ty: &Type) -> i128 {
    match ty.int_bounds() {
        Some((0, max)) => max,
        _ => -1,
    }
}

pub(crate) fn bit_identity(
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

pub(crate) fn is_low_mask(mask: i128) -> bool {
    if mask < 0 {
        return false;
    }
    let u = mask as u128;
    u.wrapping_add(1) & u == 0
}

fn order(a: &LinExpr, b: &LinExpr) -> std::cmp::Ordering {
    (&a.coeffs, a.constant).cmp(&(&b.coeffs, b.constant))
}

pub(crate) fn cancel_xor(leaves: Vec<LinExpr>) -> (Vec<LinExpr>, i128) {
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

pub(crate) fn bit_bounds(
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

pub(crate) fn shr_bounds(t: &LinExpr, x: &LinExpr, amount: Option<u32>) -> Vec<Formula> {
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

impl<'a> Verifier<'a> {
    pub(crate) fn resolve_operand(&self, st: &VerifyState, value: &LinExpr) -> LinExpr {
        let mut current = value.clone();
        for _ in 0..MAX_ALIAS_HOPS {
            let alias = single_var(&current).and_then(|v| st.terms.borrow().alias_of(v));
            match alias {
                Some(next)
                    if self
                        .prove(&st.path_conds, &Formula::eq(current.clone(), next.clone()))
                        .is_ok() =>
                {
                    current = next;
                }
                _ => break,
            }
        }
        crate::numeric::pinned(st, current)
    }

    fn xor_leaves(
        &self,
        st: &VerifyState,
        value: &LinExpr,
        ty: &Type,
        depth: usize,
        out: &mut Vec<LinExpr>,
    ) -> bool {
        let value = self.resolve_operand(st, value);
        let parts = single_var(&value)
            .filter(|_| depth < MAX_XOR_DEPTH)
            .and_then(|v| st.terms.borrow().binary_of(v))
            .filter(|(op, _, _, at)| *op == BinOp::BitXor && at == ty);
        if let Some((_, lhs, rhs, _)) = parts {
            return self.xor_leaves(st, &lhs, ty, depth + 1, out)
                && self.xor_leaves(st, &rhs, ty, depth + 1, out);
        }
        out.push(value);
        out.len() <= MAX_XOR_LEAVES
    }

    fn absorbed(
        &self,
        st: &VerifyState,
        op: BinOp,
        ty: &Type,
        kept: &LinExpr,
        other: &LinExpr,
    ) -> bool {
        let dual = if op == BinOp::BitAnd {
            BinOp::BitOr
        } else {
            BinOp::BitAnd
        };
        single_var(other)
            .and_then(|v| st.terms.borrow().binary_of(v))
            .filter(|(inner, _, _, at)| *inner == dual && at == ty)
            .is_some_and(|(_, lhs, rhs, _)| {
                self.resolve_operand(st, &lhs) == *kept || self.resolve_operand(st, &rhs) == *kept
            })
    }

    fn within_mask(&self, st: &VerifyState, value: &LinExpr, mask: Option<i128>) -> bool {
        mask.filter(|m| is_low_mask(*m)).is_some_and(|m| {
            let range = Formula::And(vec![
                Formula::ge(value.clone(), LinExpr::constant(0)),
                Formula::le(value.clone(), LinExpr::constant(m)),
            ]);
            self.prove(&st.path_conds, &range).is_ok()
        })
    }

    fn simplify_bits(
        &self,
        st: &VerifyState,
        op: BinOp,
        ty: &Type,
        le: Option<&LinExpr>,
        re: Option<&LinExpr>,
    ) -> Option<Simplified> {
        let a = le.map(|x| self.resolve_operand(st, x));
        let b = re.map(|x| self.resolve_operand(st, x));
        if op == BinOp::BitXor {
            let (a, b) = (a?, b?);
            let mut leaves = Vec::new();
            if !(self.xor_leaves(st, &a, ty, 0, &mut leaves)
                && self.xor_leaves(st, &b, ty, 0, &mut leaves))
            {
                leaves = vec![a, b];
            }
            let (mut kept, constant) = cancel_xor(leaves);
            return Some(match (kept.len(), constant) {
                (0, c) => Simplified::Value(LinExpr::constant(c)),
                (1, 0) => Simplified::Value(kept.remove(0)),
                (_, c) => {
                    if c != 0 {
                        kept.push(LinExpr::constant(c));
                    }
                    Simplified::Operands(kept)
                }
            });
        }
        let consts = (
            a.as_ref().and_then(LinExpr::as_const),
            b.as_ref().and_then(LinExpr::as_const),
        );
        let same = a.is_some() && a == b;
        let rewritten = match bit_identity(op, same, consts.0, consts.1, all_ones(ty)) {
            Some(BitRewrite::Constant(c)) => Some(LinExpr::constant(c)),
            Some(BitRewrite::Left) => a.clone(),
            Some(BitRewrite::Right) => b.clone(),
            None => None,
        };
        if let Some(value) = rewritten {
            return Some(Simplified::Value(value));
        }
        let (a, b) = (a?, b?);
        for (kept, other, mask) in [(&a, &b, consts.1), (&b, &a, consts.0)] {
            let masked = op == BinOp::BitAnd && self.within_mask(st, kept, mask);
            if masked || self.absorbed(st, op, ty, kept, other) {
                return Some(Simplified::Value(kept.clone()));
            }
        }
        let mut operands = vec![a, b];
        operands.sort_by(order);
        Some(Simplified::Operands(operands))
    }

    pub(crate) fn find_op(
        &self,
        st: &VerifyState,
        op: BinOp,
        ty: &Type,
        operands: &[LinExpr],
    ) -> Option<LinExpr> {
        let typed = matches!(op, BinOp::Shl | BinOp::Shr);
        st.op_terms
            .iter()
            .find(|t| t.op == op && (!typed || t.ty == *ty) && t.operands == operands)
            .map(|t| t.value.clone())
    }

    pub(crate) fn record_op(
        &self,
        st: &mut VerifyState,
        op: BinOp,
        ty: &Type,
        operands: Vec<LinExpr>,
        value: &LinExpr,
    ) {
        if st.op_terms.len() < MAX_OP_TERMS && self.find_op(st, op, ty, &operands).is_none() {
            st.op_terms.push(OpTerm {
                op,
                ty: ty.clone(),
                operands,
                value: value.clone(),
            });
        }
    }

    pub(crate) fn fresh_op(
        &self,
        st: &mut VerifyState,
        base: &str,
        ty: &Type,
        term: Option<Term>,
    ) -> String {
        let name = st.fresh(base);
        if let Some(term) = term {
            st.define(&name, term);
        }
        self.assume_range_for_type(st, ty, &name);
        name
    }

    pub(crate) fn bit_value(
        &self,
        st: &mut VerifyState,
        op: BinOp,
        ty: &Type,
        le: Option<LinExpr>,
        re: Option<LinExpr>,
    ) -> LinExpr {
        let operands = match self.simplify_bits(st, op, ty, le.as_ref(), re.as_ref()) {
            Some(Simplified::Value(value)) => return value,
            Some(Simplified::Operands(operands)) => Some(operands),
            None => None,
        };
        let defined = match operands.as_deref() {
            Some([a, b]) => Some((a.clone(), b.clone())),
            _ => le.clone().zip(re.clone()),
        };
        let known = operands.as_ref().and_then(|o| self.find_op(st, op, ty, o));
        let name = match known.as_ref().and_then(single_var) {
            Some(name) => {
                let name = name.to_string();
                self.assume_range_for_type(st, ty, &name);
                name
            }
            None => {
                let base = if op == BinOp::BitAnd { "band" } else { "bit" };
                let term = defined.clone().map(|(lhs, rhs)| Term::Binary {
                    op,
                    lhs,
                    rhs,
                    ty: ty.clone(),
                });
                self.fresh_op(st, base, ty, term)
            }
        };
        let tv = LinExpr::var(&name);
        let mut pairs = vec![(le, re)];
        if let Some((a, b)) = defined {
            let same = |x: &LinExpr, y: &LinExpr| pairs[0] == (Some(x.clone()), Some(y.clone()));
            if !same(&a, &b) && !same(&b, &a) {
                pairs.push((Some(a), Some(b)));
            }
        }
        for (a, b) in pairs {
            let a_nonneg = a.as_ref().is_some_and(|x| self.is_nonneg(st, x));
            let b_nonneg = b.as_ref().is_some_and(|x| self.is_nonneg(st, x));
            if let Some(bounds) =
                bit_bounds(op, &tv, (a.as_ref(), a_nonneg), (b.as_ref(), b_nonneg))
            {
                st.assume_nonneg(&name);
                st.path_conds.extend(bounds);
            }
        }
        if let Some(operands) = operands {
            self.record_op(st, op, ty, operands, &tv);
        }
        tv
    }

    pub(crate) fn shift_value(
        &self,
        st: &mut VerifyState,
        op: BinOp,
        ty: &Type,
        x: Option<LinExpr>,
        amount: Option<LinExpr>,
    ) -> LinExpr {
        let operands = x
            .as_ref()
            .zip(amount.as_ref())
            .map(|(x, k)| vec![self.resolve_operand(st, x), self.resolve_operand(st, k)]);
        let known = operands.as_ref().and_then(|o| self.find_op(st, op, ty, o));
        let name = match known.as_ref().and_then(single_var) {
            Some(name) => {
                let name = name.to_string();
                self.assume_range_for_type(st, ty, &name);
                name
            }
            None => {
                let term = x
                    .clone()
                    .zip(amount.clone())
                    .map(|(lhs, rhs)| Term::Binary {
                        op,
                        lhs,
                        rhs,
                        ty: ty.clone(),
                    });
                self.fresh_op(st, "bit", ty, term)
            }
        };
        let tv = LinExpr::var(&name);
        if let (BinOp::Shr, Some(x)) = (op, &x) {
            if self.is_nonneg(st, x) {
                let width = ty.bit_width().unwrap_or(64);
                let k = operands
                    .as_ref()
                    .and_then(|o| o[1].as_const())
                    .and_then(|k| u32::try_from(k).ok())
                    .filter(|k| *k < width);
                st.assume_nonneg(&name);
                st.path_conds.extend(shr_bounds(&tv, x, k));
            }
        }
        if let Some(operands) = operands {
            self.record_op(st, op, ty, operands, &tv);
        }
        tv
    }

    fn scaled_shift(&self, st: &VerifyState, ty: &Type, x: &LinExpr, k: i128) -> Option<LinExpr> {
        let width = i128::from(ty.bit_width().unwrap_or(64));
        if !(0..width).contains(&k) {
            return None;
        }
        let scaled = x.checked_scale(1i128 << k)?;
        let (lo, hi) = ty.int_bounds()?;
        let fits = Formula::And(vec![
            Formula::ge(x.clone(), LinExpr::constant(0)),
            Formula::ge(scaled.clone(), LinExpr::constant(lo)),
            Formula::le(scaled.clone(), LinExpr::constant(hi)),
        ]);
        self.prove(&st.path_conds, &fits).is_ok().then_some(scaled)
    }

    pub(crate) fn shift_binop(
        &mut self,
        f: &FnDecl,
        st: &mut VerifyState,
        ty: &Type,
        syntax: ShiftSyntax<'_>,
        (le, re): (Option<LinExpr>, Option<LinExpr>),
    ) -> LinExpr {
        let ShiftSyntax { op, expr, r } = syntax;
        let width = ty.bit_width().unwrap_or(64) as i128;
        if let Some(ref amt) = re {
            let goal = Formula::And(vec![
                Formula::ge(amt.clone(), LinExpr::constant(0)),
                Formula::lt(amt.clone(), LinExpr::constant(width)),
            ]);
            self.check_obligation(
                f,
                st,
                &goal,
                Obligation {
                    code: "E_SHIFT_OVERFLOW",
                    msg: &format!(
                        "shift amount `{}` out of bounds [0, {}) in `{}`",
                        r.to_source(),
                        width,
                        expr.to_source()
                    ),
                    violated: Some(format!(
                        "0 <= {} && {} < {}",
                        r.to_source(),
                        r.to_source(),
                        width
                    )),
                    span: &expr.span,
                    hint: &format!(
                        "add `req {0} >= 0 && {0} < {1}` or mask shift amount with `({0} & {2})`",
                        r.to_source(),
                        width,
                        width - 1
                    ),
                },
            );
        } else {
            self.emit_fn_diag(
                f,
                "E_SHIFT_OVERFLOW",
                &expr.span,
                format!(
                    "cannot prove non-linear shift amount `{}` is in [0, {})",
                    r.to_source(),
                    width
                ),
                Some(format!(
                    "0 <= {} && {} < {}",
                    r.to_source(),
                    r.to_source(),
                    width
                )),
                format!(
                    "mask shift amount with `({} & {})`",
                    r.to_source(),
                    width - 1
                ),
            );
        }
        let le = le.map(|a| crate::numeric::pinned(st, a));
        if let (BinOp::Shl, Some(a), Some(k)) = (op, &le, re.as_ref().and_then(LinExpr::as_const)) {
            if let Some(scaled) = self.scaled_shift(st, ty, a, k) {
                return scaled;
            }
        }
        self.shift_value(st, op, ty, le, re)
    }

    pub(crate) fn theory_lin(
        &self,
        st: &VerifyState,
        ty: &Type,
        op: BinOp,
        a: LinExpr,
        b: LinExpr,
    ) -> Option<LinExpr> {
        let (lookup, wanted) = match op {
            BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => {
                if !(self.in_type_range(st, &a, ty) && self.in_type_range(st, &b, ty)) {
                    return None;
                }
                match self.simplify_bits(st, op, ty, Some(&a), Some(&b))? {
                    Simplified::Value(value) => return Some(value),
                    Simplified::Operands(operands) => (operands, (a, b)),
                }
            }
            BinOp::Shl | BinOp::Shr => {
                let (x, k) = (self.resolve_operand(st, &a), self.resolve_operand(st, &b));
                if !self.in_type_range(st, &x, ty) {
                    return None;
                }
                if let (BinOp::Shl, Some(c)) = (op, k.as_const()) {
                    if let Some(scaled) = self.scaled_shift(st, ty, &x, c) {
                        return Some(scaled);
                    }
                }
                (vec![x.clone(), k.clone()], (x, k))
            }
            BinOp::Div | BinOp::Mod => {
                let (x, c) = (self.resolve_operand(st, &a), self.resolve_operand(st, &b));
                let (_, hi) = ty.int_bounds()?;
                if !c.as_const().is_some_and(|c| c > 0 && c <= hi)
                    || !self.in_type_range(st, &x, ty)
                {
                    return None;
                }
                (vec![x.clone(), c.clone()], (x, c))
            }
            _ => return None,
        };
        let found = self.find_op(st, op, ty, &lookup);
        if found.is_none() {
            self.want(Wanted {
                op,
                ty: ty.clone(),
                a: wanted.0,
                b: wanted.1,
            });
        }
        found
    }

    pub(crate) fn contract_bit_lin(
        &self,
        op: BinOp,
        (l, r): (&Expr, &Expr),
        st: &VerifyState,
        subst: &HashMap<String, LinExpr>,
        (a, b): (LinExpr, LinExpr),
    ) -> Option<LinExpr> {
        let ty = self.contract_op_ty(op, l, r, st, subst)?;
        self.theory_lin(st, &ty, op, a, b)
    }
}
