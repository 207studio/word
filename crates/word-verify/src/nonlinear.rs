use std::collections::HashMap;
use word_ast::ast::*;
use word_ir::layout::is_numeric_literal;
use word_smt::{Formula, LinExpr};

use crate::confirm::Term;
use crate::interval::extract_lin_bounds;
use crate::state::{ConstVal, VerifyState};
use crate::summary::field_path;
use crate::Verifier;

const MAX_PRODUCTS: usize = 64;
const MAX_CONTRACT_PASSES: usize = 64;
const MAX_TYPE_DEPTH: usize = 32;
const MAX_MODELLED_DIVISOR: i128 = 1_000_000_000;

pub(crate) struct Wanted {
    pub(crate) op: BinOp,
    pub(crate) ty: Type,
    pub(crate) a: LinExpr,
    pub(crate) b: LinExpr,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Sign {
    pub(crate) direction: i128,
    pub(crate) strict: bool,
}

#[derive(Debug, PartialEq)]
enum OperandTy {
    Literal,
    Typed(Type),
}

pub(crate) struct ProductFacts {
    pub(crate) nonneg: bool,
    pub(crate) facts: Vec<Formula>,
}

pub(crate) fn product_facts(
    t: &LinExpr,
    (a, sa): (&LinExpr, Option<Sign>),
    (b, sb): (&LinExpr, Option<Sign>),
) -> ProductFacts {
    let zero = LinExpr::constant(0);
    let mut out = ProductFacts {
        nonneg: a == b,
        facts: Vec::new(),
    };
    if a.checked_scale(-1).as_ref() == Some(b) {
        out.facts.push(Formula::le(t.clone(), zero.clone()));
    }
    let (Some(sa), Some(sb)) = (sa, sb) else {
        return out;
    };
    let direction = sa.direction * sb.direction;
    let Some(signed) = t.checked_scale(direction) else {
        return out;
    };
    if direction > 0 {
        out.nonneg = true;
    } else {
        out.facts.push(Formula::ge(signed.clone(), zero));
    }
    if sa.strict && sb.strict {
        for (side, sign) in [(a, sa), (b, sb)] {
            if let Some(magnitude) = side.checked_scale(sign.direction) {
                out.facts.push(Formula::ge(signed.clone(), magnitude));
            }
        }
    }
    out
}

fn isqrt(n: i128) -> i128 {
    let (mut lo, mut hi) = (0i128, i128::from(u64::MAX));
    while lo < hi {
        let mid = lo + (hi - lo + 1) / 2;
        if mid.checked_mul(mid).is_some_and(|sq| sq <= n) {
            lo = mid;
        } else {
            hi = mid - 1;
        }
    }
    lo
}

fn bounds_of(ty: &Type) -> (i128, i128) {
    ty.int_bounds()
        .unwrap_or((i64::MIN as i128, i64::MAX as i128))
}

fn product_range(a: (i128, i128), b: (i128, i128)) -> Option<(i128, i128)> {
    let corners = [
        a.0.checked_mul(b.0)?,
        a.0.checked_mul(b.1)?,
        a.1.checked_mul(b.0)?,
        a.1.checked_mul(b.1)?,
    ];
    Some((*corners.iter().min()?, *corners.iter().max()?))
}

pub(crate) fn find_product<'s>(
    st: &'s VerifyState,
    a: &LinExpr,
    b: &LinExpr,
) -> Option<&'s String> {
    st.mul_terms
        .iter()
        .find(|(a2, b2, _)| (a2 == a && b2 == b) || (a2 == b && b2 == a))
        .map(|(_, _, tmp)| tmp)
}

impl<'a> Verifier<'a> {
    fn sign_of(&self, st: &mut VerifyState, e: &LinExpr) -> Option<Sign> {
        let holds = |st: &VerifyState, goal: Formula| self.prove(&st.path_conds, &goal).is_ok();
        if self.is_nonneg(st, e) {
            let strict = holds(st, Formula::ge(e.clone(), LinExpr::constant(1)));
            return Some(Sign {
                direction: 1,
                strict,
            });
        }
        if holds(st, Formula::le(e.clone(), LinExpr::constant(0))) {
            let strict = holds(st, Formula::le(e.clone(), LinExpr::constant(-1)));
            return Some(Sign {
                direction: -1,
                strict,
            });
        }
        None
    }

    fn product_lemmas(&self, st: &mut VerifyState, a: &LinExpr, b: &LinExpr, tmp: &str) {
        let tv = LinExpr::var(tmp);
        let zero = LinExpr::constant(0);
        let sa = self.sign_of(st, a);
        let sb = if a == b { sa } else { self.sign_of(st, b) };
        let signs = product_facts(&tv, (a, sa), (b, sb));
        if signs.nonneg {
            st.assume_nonneg(tmp);
        }
        st.path_conds.extend(signs.facts);

        // Product monotonicity instantiation against previously seen products sharing a
        // non-negative factor (closes 2D indexing `y * w + x < w * h`).
        let existing = st.mul_terms.clone();
        for (a2, b2, tmp2) in existing.into_inner() {
            if tmp2 == tmp {
                continue;
            }
            let tv2 = LinExpr::var(&tmp2);
            let pairs = [
                (a, b, &a2, &b2),
                (a, b, &b2, &a2),
                (b, a, &a2, &b2),
                (b, a, &b2, &a2),
            ];
            for (common1, other1, common2, other2) in pairs {
                if common1 != common2 {
                    continue;
                }
                if self
                    .prove(&st.path_conds, &Formula::ge(common1.clone(), zero.clone()))
                    .is_err()
                {
                    continue;
                }
                if let Some(o1_plus_1) = other1.checked_add(&LinExpr::constant(1)) {
                    if self
                        .prove(&st.path_conds, &Formula::le(o1_plus_1, other2.clone()))
                        .is_ok()
                    {
                        if let Some(lhs) = tv.checked_add(common1) {
                            st.path_conds.push(Formula::le(lhs, tv2.clone()));
                        }
                        continue;
                    }
                }
                if self
                    .prove(&st.path_conds, &Formula::le(other1.clone(), other2.clone()))
                    .is_ok()
                {
                    st.path_conds.push(Formula::le(tv.clone(), tv2.clone()));
                }
                if let Some(o2_plus_1) = other2.checked_add(&LinExpr::constant(1)) {
                    if self
                        .prove(&st.path_conds, &Formula::le(o2_plus_1, other1.clone()))
                        .is_ok()
                    {
                        if let Some(lhs) = tv2.checked_add(common1) {
                            st.path_conds.push(Formula::le(lhs, tv.clone()));
                        }
                        continue;
                    }
                }
                if self
                    .prove(&st.path_conds, &Formula::le(other2.clone(), other1.clone()))
                    .is_ok()
                {
                    st.path_conds.push(Formula::le(tv2.clone(), tv.clone()));
                }
            }
        }
    }

    fn instantiate_product(
        &self,
        st: &mut VerifyState,
        ty: &Type,
        a: &LinExpr,
        b: &LinExpr,
        tmp: &str,
    ) -> bool {
        self.product_lemmas(st, a, b, tmp);
        if find_product(st, a, b).is_none() && st.mul_terms.len() < MAX_PRODUCTS {
            st.mul_terms.push((a.clone(), b.clone(), tmp.to_string()));
        }
        let (lo, hi) = bounds_of(ty);
        let range = extract_lin_bounds(&st.path_conds, a)
            .zip(extract_lin_bounds(&st.path_conds, b))
            .and_then(|(a, b)| product_range(a, b))
            .filter(|(min, max)| *min >= lo && *max <= hi);
        if let Some((min, max)) = range {
            st.path_conds
                .push(Formula::ge(LinExpr::var(tmp), LinExpr::constant(min)));
            st.path_conds
                .push(Formula::le(LinExpr::var(tmp), LinExpr::constant(max)));
        }
        range.is_some()
    }

    pub(crate) fn nonlinear_mul(
        &mut self,
        f: &FnDecl,
        st: &mut VerifyState,
        ty: &Type,
        a: LinExpr,
        b: LinExpr,
        expr: &Expr,
    ) -> LinExpr {
        let (_, hi) = bounds_of(ty);
        let tmp = match find_product(st, &a, &b) {
            Some(tmp) => tmp.clone(),
            None => {
                let tmp = st.fresh("mul");
                st.define(
                    &tmp,
                    Term::Binary {
                        op: BinOp::Mul,
                        lhs: a.clone(),
                        rhs: b.clone(),
                        ty: ty.clone(),
                    },
                );
                tmp
            }
        };
        let tv = LinExpr::var(&tmp);
        if self.instantiate_product(st, ty, &a, &b, &tmp) {
            self.assume_range_for_type(st, ty, &tmp);
            return tv;
        }
        let safe_max = isqrt(hi);
        let bounded = |x: &LinExpr| {
            self.prove(
                &st.path_conds,
                &Formula::And(vec![
                    Formula::ge(x.clone(), LinExpr::constant(0)),
                    Formula::le(x.clone(), LinExpr::constant(safe_max)),
                ]),
            )
            .is_ok()
        };
        if bounded(&a) && bounded(&b) {
            st.path_conds
                .push(Formula::ge(tv.clone(), LinExpr::constant(0)));
        } else {
            let fits = if *ty == Type::I64 {
                "i64".to_string()
            } else {
                ty.display()
            };
            self.emit_fn_diag(
                f,
                "E_INT_OVERFLOW",
                &expr.span,
                format!(
                    "potential integer overflow in nonlinear multiplication `{}`",
                    expr.to_source()
                ),
                Some(format!("operands bounded so product fits in {}", fits)),
                format!(
                    "add `req` / `inv` bounds on both operands so their product fits in {}",
                    fits
                ),
            );
        }
        self.assume_range_for_type(st, ty, &tmp);
        tv
    }

    fn contract_product(&self, st: &mut VerifyState, ty: &Type, a: &LinExpr, b: &LinExpr) -> bool {
        if find_product(st, a, b).is_some() || st.mul_terms.len() >= MAX_PRODUCTS {
            return false;
        }
        let (lo, hi) = bounds_of(ty);
        let within = |(min, max): &(i128, i128)| *min >= lo && *max <= hi;
        let fits = extract_lin_bounds(&st.path_conds, a)
            .filter(within)
            .zip(extract_lin_bounds(&st.path_conds, b).filter(within))
            .and_then(|(a, b)| product_range(a, b))
            .is_some_and(|range| within(&range));
        if !fits {
            return false;
        }
        let tmp = st.fresh("mul");
        st.define(
            &tmp,
            Term::Binary {
                op: BinOp::Mul,
                lhs: a.clone(),
                rhs: b.clone(),
                ty: ty.clone(),
            },
        );
        self.instantiate_product(st, ty, a, b, &tmp);
        true
    }

    pub(crate) fn quotient_value(
        &self,
        st: &mut VerifyState,
        ty: &Type,
        op: BinOp,
        num: LinExpr,
        denom: LinExpr,
    ) -> LinExpr {
        let divisor = crate::numeric::pinned(st, denom.clone());
        let operands = vec![
            self.resolve_operand(st, &num),
            self.resolve_operand(st, &divisor),
        ];
        let modelled = operands[1].as_const().is_some_and(|c| c > 0);
        let known = self.find_op(st, op, ty, &operands).filter(|_| modelled);
        let name = match known.as_ref().and_then(crate::state::single_var) {
            Some(name) => {
                let name = name.to_string();
                self.assume_range_for_type(st, ty, &name);
                name
            }
            None => {
                let term = Term::Binary {
                    op,
                    lhs: num.clone(),
                    rhs: denom.clone(),
                    ty: ty.clone(),
                };
                self.fresh_op(st, "div", ty, Some(term))
            }
        };
        self.quotient_facts(st, ty, op, num, divisor, &name);
        let value = LinExpr::var(name);
        if modelled {
            self.record_op(st, op, ty, operands, &value);
        }
        value
    }

    fn quotient_facts(
        &self,
        st: &mut VerifyState,
        ty: &Type,
        op: BinOp,
        num: LinExpr,
        denom: LinExpr,
        tmp: &str,
    ) {
        let zero = || LinExpr::constant(0);
        let q = LinExpr::var(tmp);
        let num_nn = self.is_nonneg(st, &num);
        let holds = |st: &VerifyState, goal: Formula| self.prove(&st.path_conds, &goal).is_ok();
        let num_np = !num_nn && holds(st, Formula::le(num.clone(), zero()));
        let assume_sign = |st: &mut VerifyState| {
            if num_nn {
                st.assume_nonneg(tmp);
            }
        };
        if op == BinOp::Mod {
            if let Some(c) = denom.as_const() {
                if c > 0 && c <= MAX_MODELLED_DIVISOR {
                    let quotient = st.fresh("mod_q");
                    st.define(
                        &quotient,
                        Term::Binary {
                            op: BinOp::Div,
                            lhs: num.clone(),
                            rhs: denom.clone(),
                            ty: ty.clone(),
                        },
                    );
                    let mq = LinExpr::var(quotient);
                    if let Some(cmq) = mq.checked_scale(c) {
                        if let Some(sum) = cmq.checked_add(&q) {
                            st.path_conds.push(Formula::eq(num.clone(), sum));
                        }
                    }
                    if num_nn {
                        assume_sign(st);
                        st.path_conds
                            .push(Formula::lt(q.clone(), LinExpr::constant(c)));
                        st.path_conds.push(Formula::le(q.clone(), num));
                    } else if num_np {
                        st.path_conds.push(Formula::le(q.clone(), zero()));
                        st.path_conds
                            .push(Formula::gt(q.clone(), LinExpr::constant(-c)));
                        st.path_conds.push(Formula::ge(q.clone(), num));
                    } else {
                        st.path_conds.push(Formula::Or(vec![
                            Formula::And(vec![
                                Formula::ge(num.clone(), zero()),
                                Formula::ge(q.clone(), zero()),
                                Formula::lt(q.clone(), LinExpr::constant(c)),
                            ]),
                            Formula::And(vec![
                                Formula::lt(num, zero()),
                                Formula::le(q.clone(), zero()),
                                Formula::gt(q.clone(), LinExpr::constant(-c)),
                            ]),
                        ]));
                    }
                } else if c > 0 && num_nn {
                    assume_sign(st);
                    st.path_conds
                        .push(Formula::lt(q.clone(), LinExpr::constant(c)));
                    st.path_conds.push(Formula::le(q.clone(), num));
                }
            } else if holds(st, Formula::gt(denom.clone(), zero())) {
                if num_nn {
                    assume_sign(st);
                    st.path_conds.push(Formula::lt(q.clone(), denom));
                } else if num_np {
                    st.path_conds.push(Formula::le(q.clone(), zero()));
                    if let Some(neg_d) = denom.checked_scale(-1) {
                        st.path_conds.push(Formula::gt(q.clone(), neg_d));
                    }
                } else {
                    st.path_conds.push(Formula::lt(q.clone(), denom.clone()));
                    if let Some(neg_d) = denom.checked_scale(-1) {
                        st.path_conds.push(Formula::gt(q.clone(), neg_d));
                    }
                }
            }
            return;
        }
        if let Some(c) = denom.as_const() {
            if c > 0 && c <= MAX_MODELLED_DIVISOR {
                if let (Some(cq), Some(cq_plus), Some(cq_minus)) = (
                    q.checked_scale(c),
                    q.checked_scale(c)
                        .and_then(|e| e.checked_add(&LinExpr::constant(c - 1))),
                    q.checked_scale(c)
                        .and_then(|e| e.checked_sub(&LinExpr::constant(c - 1))),
                ) {
                    let mut non_neg = vec![
                        Formula::le(cq.clone(), num.clone()),
                        Formula::le(num.clone(), cq_plus),
                    ];
                    let non_pos = vec![
                        Formula::ge(cq, num.clone()),
                        Formula::ge(num.clone(), cq_minus),
                        Formula::le(q.clone(), zero()),
                    ];
                    if num_nn {
                        assume_sign(st);
                        st.path_conds.extend(non_neg);
                    } else if num_np {
                        st.path_conds.extend(non_pos);
                    } else {
                        non_neg.push(Formula::ge(q.clone(), zero()));
                        let mut a = vec![Formula::ge(num.clone(), zero())];
                        a.extend(non_neg);
                        let mut b = vec![Formula::lt(num, zero())];
                        b.extend(non_pos);
                        st.path_conds
                            .push(Formula::Or(vec![Formula::And(a), Formula::And(b)]));
                    }
                    return;
                }
            }
        }
        if num_nn && holds(st, Formula::gt(denom, zero())) {
            assume_sign(st);
            st.path_conds.push(Formula::le(q.clone(), num));
        }
    }

    pub(crate) fn in_type_range(&self, st: &VerifyState, value: &LinExpr, ty: &Type) -> bool {
        let (lo, hi) = bounds_of(ty);
        if extract_lin_bounds(&st.path_conds, value)
            .is_some_and(|(min, max)| min >= lo && max <= hi)
        {
            return true;
        }
        let range = Formula::And(vec![
            Formula::ge(value.clone(), LinExpr::constant(lo)),
            Formula::le(value.clone(), LinExpr::constant(hi)),
        ]);
        self.prove(&st.path_conds, &range).is_ok()
    }

    fn named_ty(
        &self,
        name: &str,
        st: &VerifyState,
        subst: &HashMap<String, LinExpr>,
    ) -> Option<Type> {
        if let Some(ty) = self.resolve_ssa_key_type(st, name) {
            return Some(ty);
        }
        if let Some(path) = crate::old::old_path(name) {
            return self.resolve_ssa_key_type(st, path);
        }
        if let Some((root, "len")) = name.rsplit_once('.') {
            if matches!(self.resolve_ssa_key_type(st, root), Some(Type::Slice(_))) {
                return Some(Type::I64);
            }
        }
        let bound = subst.get(name)?;
        let mut aliased = subst
            .iter()
            .filter(|(_, value)| *value == bound)
            .filter_map(|(key, _)| self.resolve_ssa_key_type(st, key));
        let first = aliased.next()?;
        aliased.all(|other| other == first).then_some(first)
    }

    fn operand_ty(
        &self,
        e: &Expr,
        st: &VerifyState,
        subst: &HashMap<String, LinExpr>,
        depth: usize,
    ) -> Option<OperandTy> {
        if depth > MAX_TYPE_DEPTH {
            return None;
        }
        if is_numeric_literal(e) {
            return Some(OperandTy::Literal);
        }
        let typed = |ty: Type| ty.is_integer().then_some(OperandTy::Typed(ty));
        match &e.kind {
            ExprKind::Var(name) => {
                if let Some(ty) = self.named_ty(name, st, subst) {
                    return typed(ty);
                }
                match self.const_value(&st.crate_name, name)? {
                    ConstVal::Int(_) => {
                        match self.const_types.get(&self.const_slot(&st.crate_name, name)) {
                            Some(ty) => typed(ty.clone()),
                            None => Some(OperandTy::Literal),
                        }
                    }
                    _ => None,
                }
            }
            ExprKind::FieldAccess(..) => {
                let key = field_path(e)?;
                if let Some(ty) = self.named_ty(&key, st, subst) {
                    return typed(ty);
                }
                let (ty, _) = self.resolve_model_path(st, st.var_types.get("ret"), &key, e.span)?;
                typed(ty)
            }
            ExprKind::Cast(_, to) => typed(to.clone()),
            ExprKind::UnOp(UnOp::Neg, x) => self.operand_ty(x, st, subst, depth + 1),
            ExprKind::Call { callee, args, .. } => {
                if (callee == "slice.len" || callee == "str.len") && args.len() == 1 {
                    return typed(Type::I64);
                }
                let definition = self.definition_of(&st.crate_name, callee, args, 0)?;
                self.operand_ty(&definition, st, subst, depth + 1)
            }
            ExprKind::BinOp(op @ (BinOp::Shl | BinOp::Shr), l, _) => {
                let left = self.operand_ty(l, st, subst, depth + 1)?;
                typed(match (op, left) {
                    (_, OperandTy::Typed(ty)) if ty != Type::U8 => ty,
                    _ => Type::I64,
                })
            }
            ExprKind::BinOp(_, l, r) => self.joined_ty((l, r), st, subst, depth + 1),
            _ => None,
        }
    }

    fn joined_ty(
        &self,
        (l, r): (&Expr, &Expr),
        st: &VerifyState,
        subst: &HashMap<String, LinExpr>,
        depth: usize,
    ) -> Option<OperandTy> {
        let legacy = |t: Type| if t == Type::U8 { Type::I64 } else { t };
        let left = self.operand_ty(l, st, subst, depth)?;
        let right = self.operand_ty(r, st, subst, depth)?;
        let ty = match (left, right) {
            (OperandTy::Literal, OperandTy::Literal) => return Some(OperandTy::Literal),
            (OperandTy::Typed(t), OperandTy::Literal) => {
                self.literal_fits(r, &t, st, subst).then(|| legacy(t))?
            }
            (OperandTy::Literal, OperandTy::Typed(t)) => {
                self.literal_fits(l, &t, st, subst).then(|| legacy(t))?
            }
            (OperandTy::Typed(a), OperandTy::Typed(b)) => {
                if a == b {
                    legacy(a)
                } else if a.can_widen_to(&b) {
                    b
                } else if b.can_widen_to(&a) {
                    a
                } else {
                    return None;
                }
            }
        };
        Some(OperandTy::Typed(ty))
    }

    fn literal_fits(
        &self,
        e: &Expr,
        ty: &Type,
        st: &VerifyState,
        subst: &HashMap<String, LinExpr>,
    ) -> bool {
        let (lo, hi) = bounds_of(ty);
        *ty == Type::U8
            || self
                .expr_to_lin(e, st, subst)
                .and_then(|v| v.as_const())
                .is_some_and(|c| c >= lo && c <= hi)
    }

    pub(crate) fn contract_op_ty(
        &self,
        op: BinOp,
        l: &Expr,
        r: &Expr,
        st: &VerifyState,
        subst: &HashMap<String, LinExpr>,
    ) -> Option<Type> {
        if matches!(op, BinOp::Shl | BinOp::Shr) {
            return Some(match self.operand_ty(l, st, subst, 0)? {
                OperandTy::Typed(ty) if ty != Type::U8 => ty,
                _ => Type::I64,
            });
        }
        Some(match self.joined_ty((l, r), st, subst, 0)? {
            OperandTy::Typed(ty) => ty,
            OperandTy::Literal => Type::I64,
        })
    }

    pub(crate) fn contract_mul_lin(
        &self,
        (l, r): (&Expr, &Expr),
        st: &VerifyState,
        subst: &HashMap<String, LinExpr>,
        (a, b): (LinExpr, LinExpr),
    ) -> Option<LinExpr> {
        if let Some(tmp) = find_product(st, &a, &b) {
            return Some(LinExpr::var(tmp));
        }
        let (a, b) = (crate::numeric::pinned(st, a), crate::numeric::pinned(st, b));
        if let Some(c) = a.as_const() {
            return b.checked_scale(c);
        }
        if let Some(c) = b.as_const() {
            return a.checked_scale(c);
        }
        if let Some(tmp) = find_product(st, &a, &b) {
            return Some(LinExpr::var(tmp));
        }
        let ty = self.contract_op_ty(BinOp::Mul, l, r, st, subst)?;
        self.want(Wanted {
            op: BinOp::Mul,
            ty,
            a,
            b,
        });
        None
    }

    pub(crate) fn want(&self, wanted: Wanted) {
        if let Some(list) = self.wanted.borrow_mut().as_mut() {
            list.push(wanted);
        }
    }

    fn materialise_one(&self, st: &mut VerifyState, wanted: Wanted) -> bool {
        let Wanted { op, ty, a, b } = wanted;
        if op == BinOp::Mul {
            return self.contract_product(st, &ty, &a, &b);
        }
        let before = st.op_terms.len();
        match op {
            BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => {
                self.bit_value(st, op, &ty, Some(a), Some(b));
            }
            BinOp::Shr => {
                let width = i128::from(ty.bit_width().unwrap_or(64));
                let amount = Formula::And(vec![
                    Formula::ge(a.clone(), LinExpr::constant(0)),
                    Formula::ge(b.clone(), LinExpr::constant(0)),
                    Formula::lt(b.clone(), LinExpr::constant(width)),
                ]);
                if self.prove(&st.path_conds, &amount).is_ok() {
                    self.shift_value(st, op, &ty, Some(a), Some(b));
                }
            }
            BinOp::Div | BinOp::Mod if b.as_const().is_some_and(|c| c > 0) => {
                self.quotient_value(st, &ty, op, a, b);
            }
            _ => {}
        }
        st.op_terms.len() > before
    }

    fn materialise(
        &self,
        st: &mut VerifyState,
        mut view: Option<&mut VerifyState>,
        e: &Expr,
        subst: &HashMap<String, LinExpr>,
    ) {
        for _ in 0..MAX_CONTRACT_PASSES {
            *self.wanted.borrow_mut() = Some(Vec::new());
            let _ = self.bool_meaning_of(e, view.as_deref().unwrap_or(st), subst);
            let wanted = self.wanted.borrow_mut().take().unwrap_or_default();
            let mut progressed = false;
            for item in wanted {
                progressed |= self.materialise_one(st, item);
            }
            if !progressed {
                return;
            }
            if let Some(view) = view.as_deref_mut() {
                view.mul_terms = st.mul_terms.clone();
                view.op_terms = st.op_terms.clone();
                view.path_conds = st.path_conds.clone();
            }
        }
    }

    pub(crate) fn contract_measure_on(
        &self,
        e: &Expr,
        st: &mut VerifyState,
        subst: &HashMap<String, LinExpr>,
    ) -> Option<LinExpr> {
        self.materialise(st, None, &nonnegative(e), subst);
        self.expr_to_lin(e, st, subst)
    }

    pub(crate) fn contract_measure(
        &self,
        e: &Expr,
        st: &mut VerifyState,
        view: &mut VerifyState,
        subst: &HashMap<String, LinExpr>,
    ) -> Option<LinExpr> {
        self.materialise(st, Some(view), &nonnegative(e), subst);
        self.expr_to_lin(e, view, subst)
    }

    pub(crate) fn contract_formula(
        &self,
        e: &Expr,
        st: &mut VerifyState,
        subst: &HashMap<String, LinExpr>,
    ) -> Option<Formula> {
        self.materialise(st, None, e, subst);
        self.expr_to_formula(e, st, subst)
    }

    pub(crate) fn contract_formula_in(
        &self,
        e: &Expr,
        st: &mut VerifyState,
        view: &mut VerifyState,
        subst: &HashMap<String, LinExpr>,
    ) -> Option<Formula> {
        self.materialise(st, Some(view), e, subst);
        self.expr_to_formula(e, view, subst)
    }
}

fn nonnegative(e: &Expr) -> Expr {
    let zero = Expr {
        kind: ExprKind::Int(0),
        span: e.span,
    };
    Expr {
        kind: ExprKind::BinOp(BinOp::Ge, Box::new(e.clone()), Box::new(zero)),
        span: e.span,
    }
}
