use std::collections::{BTreeMap, HashMap};
use word_ast::ast::*;
use word_ir::layout::is_numeric_literal;
use word_smt::{Formula, LinExpr};

use crate::confirm::Term;
use crate::interval::extract_lin_bounds;
use crate::state::{ConstVal, VerifyState};
use crate::summary::field_path;
use crate::UnitCx;

const MAX_PRODUCTS: usize = 64;
const MAX_CONTRACT_PASSES: usize = 64;
const MAX_TYPE_DEPTH: usize = 32;
const MAX_MODELLED_DIVISOR: i128 = 1_000_000_000;

pub(crate) struct Wanted {
    pub(crate) wrapping: bool,
    pub(crate) op: BinOp,
    pub(crate) ty: Type,
    pub(crate) a: LinExpr,
    pub(crate) b: LinExpr,
}

use word_verify_logic::integer::{bounds_of, isqrt, product_delta, product_range};
pub(crate) use word_verify_logic::integer::{product_facts, Sign};

#[derive(Clone, Copy, PartialEq, Eq)]
enum ProductUse {
    Equality,
    Checked,
}

#[derive(Debug, PartialEq)]
enum OperandTy {
    Literal,
    Typed(Type),
}

impl OperandTy {
    fn integer(self) -> Type {
        match self {
            Self::Typed(ty) => ty,
            Self::Literal => Type::I64,
        }
    }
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

type Monomial = Vec<String>;

#[derive(Default)]
struct Polynomial(BTreeMap<Monomial, i128>);

impl Polynomial {
    fn add(&mut self, term: Monomial, amount: i128) -> Option<()> {
        let sum = self
            .0
            .get(&term)
            .copied()
            .unwrap_or(0)
            .checked_add(amount)?;
        if sum == 0 {
            self.0.remove(&term);
        } else {
            self.0.insert(term, sum);
        }
        (self.0.len() <= 128).then_some(())
    }

    fn accumulate(&mut self, other: &Self, scale: i128) -> Option<()> {
        for (term, n) in &other.0 {
            self.add(term.clone(), n.checked_mul(scale)?)?;
        }
        Some(())
    }

    fn expand(value: &LinExpr, products: &HashMap<&str, Self>) -> Option<Self> {
        let mut out = Self::default();
        out.add(Vec::new(), value.constant)?;
        for (var, k) in &value.coeffs {
            if let Some(p) = products.get(var.as_str()) {
                out.accumulate(p, *k)?;
            } else {
                out.add(vec![var.clone()], *k)?;
            }
        }
        Some(out)
    }

    fn multiply(&self, other: &Self) -> Option<Self> {
        if self.0.len() * other.0.len() > 512 {
            return None;
        }
        let mut out = Self::default();
        for (a, n) in &self.0 {
            for (b, m) in &other.0 {
                if a.len() + b.len() > 8 {
                    return None;
                }
                let mut term = a.clone();
                term.extend_from_slice(b);
                term.sort_unstable();
                out.add(term, n.checked_mul(*m)?)?;
            }
        }
        Some(out)
    }
}

fn polynomial_link(st: &VerifyState) -> Option<Formula> {
    let mut expanded = HashMap::new();
    let mut basis = BTreeMap::<Monomial, (Polynomial, LinExpr)>::new();
    for (a, b, name) in st.mul_terms.iter() {
        let full =
            Polynomial::expand(a, &expanded)?.multiply(&Polynomial::expand(b, &expanded)?)?;
        let mut nonlinear = Polynomial::default();
        let mut linear = LinExpr::var(name);
        for (term, k) in &full.0 {
            match term.as_slice() {
                [] => linear = linear.checked_sub(&LinExpr::constant(*k))?,
                [v] => linear = linear.checked_sub(&LinExpr::var(v).checked_scale(*k)?)?,
                _ => nonlinear.add(term.clone(), *k)?,
            }
        }
        expanded.insert(name.as_str(), full);
        loop {
            let Some((term, &coefficient)) = nonlinear.0.last_key_value() else {
                if st.mul_terms.last()?.2 == *name {
                    return Some(Formula::eq(linear, LinExpr::constant(0)));
                }
                break;
            };
            let Some((prior, value)) = basis.get(term) else {
                basis.insert(term.clone(), (nonlinear, linear));
                break;
            };
            let pivot = prior.0[term];
            let factor = if coefficient.checked_rem(pivot)? == 0 {
                coefficient.checked_div(pivot)?
            } else {
                linear = linear.checked_scale(pivot)?;
                for n in nonlinear.0.values_mut() {
                    *n = n.checked_mul(pivot)?;
                }
                coefficient
            };
            nonlinear.accumulate(prior, factor.checked_neg()?)?;
            linear = linear.checked_sub(&value.checked_scale(factor)?)?;
        }
    }
    None
}

fn link_product(
    st: &mut VerifyState,
    (a, b, tmp): (&LinExpr, &LinExpr, &str),
    (x, y, other): (&LinExpr, &LinExpr, &str),
) -> bool {
    let delta = product_delta(&st.path_conds, (a, b), (x, y))
        .or_else(|| product_delta(&st.path_conds, (a, b), (y, x)));
    let Some(next) = delta.and_then(|diff| LinExpr::var(other).checked_add(&diff)) else {
        return false;
    };
    let link = Formula::eq(LinExpr::var(tmp), next);
    if matches!(link, Formula::Unknown(_))
        || st
            .path_conds
            .iter()
            .any(|fact| crate::prove::same_formula(fact, &link))
    {
        return false;
    }
    st.path_conds.push(link);
    true
}

impl<'a> UnitCx<'_, 'a> {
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
        if [(a, sa), (b, sb)].into_iter().any(|(factor, sign)| {
            sign.is_some_and(|sign| !sign.strict)
                && self
                    .prove_internal(&st.path_conds, &Formula::eq(factor.clone(), zero.clone()))
                    .is_ok()
        }) {
            st.path_conds.push(Formula::eq(tv.clone(), zero.clone()));
        }
        let signs = product_facts(&tv, (a, sa), (b, sb));
        if signs.nonneg {
            st.assume_nonneg(tmp);
        }
        st.path_conds.extend(signs.facts);
        if a == b && sa.is_some_and(|sign| sign.direction > 0) {
            st.path_conds.push(Formula::ge(tv.clone(), a.clone()));
        }

        let existing = st.mul_terms.clone();
        for (a2, b2, tmp2) in existing.into_inner() {
            if tmp2 == tmp {
                continue;
            }
            let tv2 = LinExpr::var(&tmp2);
            link_product(st, (a, b, tmp), (&a2, &b2, &tmp2));
            if a != &a2 && a != &b2 && b != &a2 && b != &b2 {
                for (u, v, uv, x, y, xy) in
                    [(a, b, &tv, &a2, &b2, &tv2), (&a2, &b2, &tv2, a, b, &tv)]
                {
                    let ordered = |x: &LinExpr, y: &LinExpr| {
                        Formula::And(vec![
                            Formula::le(u.clone(), x.clone()),
                            Formula::le(v.clone(), y.clone()),
                        ])
                    };
                    let guard = Formula::And(vec![
                        Formula::ge(u.clone(), zero.clone()),
                        Formula::ge(v.clone(), zero.clone()),
                        Formula::Or(vec![ordered(x, y), ordered(y, x)]),
                    ]);
                    if self.prove_internal(&st.path_conds, &guard).is_ok() {
                        st.path_conds.push(Formula::le(uv.clone(), xy.clone()));
                    }
                }
            }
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
            if st.mul_terms.len() > 1 {
                if let Some(link) = polynomial_link(st) {
                    if !matches!(link, Formula::Unknown(_))
                        && !st
                            .path_conds
                            .iter()
                            .any(|f| crate::prove::same_formula(f, &link))
                    {
                        st.path_conds.push(link);
                    }
                }
            }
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
        if let Some((num, denom)) = self.division_product(st, ty, &a, &b) {
            let remainder = self.quotient_value(st, ty, BinOp::Mod, num.clone(), denom);
            if let Some(value) = num.checked_sub(&remainder) {
                return value;
            }
        }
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
        let input_facts = st.path_conds.len();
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
        } else if !self.in_type_range(st, &tv, ty)
            && !self.defer_check(crate::hir_view::CheckAt::Arithmetic, &expr.span)
        {
            let fits = if *ty == Type::I64 {
                "i64".to_string()
            } else {
                ty.display()
            };
            let mut before = st.clone();
            before.path_conds.truncate(input_facts);
            let counterexample = self.product_overflow_witness(f, &before, ty, &a, &b);
            self.emit_diag_structured(crate::Report {
                code: "E_INT_OVERFLOW",
                cause: if counterexample.is_some() {
                    crate::DiagCause::RealCounterexample
                } else {
                    crate::DiagCause::UnconfirmedCounterexample
                },
                owner: crate::Owner {
                    function: &f.name,
                    crate_hint: &f.crate_name,
                },
                span: &expr.span,
                message: format!(
                    "potential integer overflow in nonlinear multiplication `{}`",
                    expr.to_source()
                ),
                violated_contract: Some(format!("operands bounded so product fits in {}", fits)),
                counterexample,
                known: Vec::new(),
                missing: None,
                hint: format!(
                    "add `req` / `inv` bounds on both operands so their product fits in {}",
                    fits
                ),
            });
            self.suggest_nonlinear_solver(st, &Formula::Le(tv.clone()));
        }
        self.assume_range_for_type(st, ty, &tmp);
        tv
    }

    pub(crate) fn contract_product(
        &self,
        st: &mut VerifyState,
        ty: &Type,
        a: &LinExpr,
        b: &LinExpr,
    ) -> bool {
        if let Some(tmp) = find_product(st, a, b).cloned() {
            let mut changed = false;
            for (x, y, other) in st.mul_terms.clone().into_inner() {
                if other != tmp {
                    changed |= link_product(st, (a, b, &tmp), (&x, &y, &other));
                }
            }
            return changed;
        }
        if st.mul_terms.len() >= MAX_PRODUCTS {
            return false;
        }
        let tmp = self.theory.borrow_mut().scalar();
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

    pub(crate) fn bounded_product(st: &VerifyState, ty: &Type, a: &LinExpr, b: &LinExpr) -> bool {
        let (lo, hi) = bounds_of(ty);
        let within = |(min, max): &(i128, i128)| *min >= lo && *max <= hi;
        extract_lin_bounds(&st.path_conds, a)
            .filter(within)
            .zip(extract_lin_bounds(&st.path_conds, b).filter(within))
            .and_then(|(a, b)| product_range(a, b))
            .is_some_and(|range| within(&range))
    }

    fn division_product(
        &self,
        st: &VerifyState,
        ty: &Type,
        a: &LinExpr,
        b: &LinExpr,
    ) -> Option<(LinExpr, LinExpr)> {
        if !st
            .op_terms
            .iter()
            .any(|t| t.op == BinOp::Div && &t.ty == ty)
        {
            return None;
        }
        let a = self.resolve_operand(st, a);
        let b = self.resolve_operand(st, b);
        let (num, denom) = st.op_terms.iter().find_map(|term| {
            let [n, d] = term.operands.as_slice() else {
                return None;
            };
            (term.op == BinOp::Div
                && &term.ty == ty
                && ((term.value == a && *d == b) || (term.value == b && *d == a)))
                .then_some((n, d))
        })?;
        self.division_defined(st, ty, num, denom, false)
            .then(|| (num.clone(), denom.clone()))
    }

    pub(crate) fn division_defined(
        &self,
        st: &VerifyState,
        ty: &Type,
        a: &LinExpr,
        b: &LinExpr,
        allow_fallback: bool,
    ) -> bool {
        if !self.check_type_range(st, a, ty, allow_fallback)
            || !self.check_type_range(st, b, ty, allow_fallback)
        {
            return false;
        }
        if let Some(c) = b.as_const() {
            if c != -1 {
                return c != 0;
            }
        }
        let (lo, _) = bounds_of(ty);
        let mut checks = vec![Formula::ne(b.clone(), LinExpr::constant(0))];
        if lo < 0 {
            checks.push(Formula::Or(vec![
                Formula::ne(b.clone(), LinExpr::constant(-1)),
                Formula::gt(a.clone(), LinExpr::constant(lo)),
            ]));
        }
        let goal = Formula::And(checks);
        self.prove_internal(&st.path_conds, &goal).is_ok()
            || allow_fallback
                && self.options.z3_enabled()
                && self
                    .fallback(&st.path_conds, &goal, "division safety".into())
                    .is_ok()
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
        if let Some(value) = operands[0]
            .as_const()
            .zip(operands[1].as_const())
            .and_then(|(a, b)| crate::confirm::apply(op, a, b, ty))
        {
            let result = LinExpr::constant(value);
            self.record_op(st, op, ty, operands, &result);
            return result;
        }
        let known = self.find_op(st, op, ty, &operands);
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
        self.record_op(st, op, ty, operands, &value);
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
            if let Some(divisor) = denom.as_const() {
                let Some(c) = divisor.checked_abs() else {
                    return;
                };
                if c > 0 && c <= MAX_MODELLED_DIVISOR {
                    let operands = vec![
                        self.resolve_operand(st, &num),
                        self.resolve_operand(st, &denom),
                    ];
                    let mq = self
                        .find_op(st, BinOp::Div, ty, &operands)
                        .unwrap_or_else(|| {
                            let quotient = self.theory.borrow_mut().scalar();
                            st.define(
                                &quotient,
                                Term::Binary {
                                    op: BinOp::Div,
                                    lhs: num.clone(),
                                    rhs: denom.clone(),
                                    ty: ty.clone(),
                                },
                            );
                            let value = LinExpr::var(quotient);
                            self.record_op(st, BinOp::Div, ty, operands, &value);
                            value
                        });
                    if let Some(cmq) = mq.checked_scale(divisor) {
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
        if let Some((lo, hi)) = extract_lin_bounds(&st.path_conds, &num) {
            let (min, max) = bounds_of(ty);
            let magnitude = lo.unsigned_abs().max(hi.unsigned_abs());
            if magnitude <= max as u128 {
                let limit = magnitude as i128;
                if min < 0 {
                    st.path_conds
                        .push(Formula::ge(q.clone(), LinExpr::constant(-limit)));
                }
                st.path_conds
                    .push(Formula::le(q.clone(), LinExpr::constant(limit)));
            }
        }
        if num_nn && holds(st, Formula::gt(denom.clone(), zero())) {
            assume_sign(st);
            self.quotient_bounds(st, &self.resolve_operand(st, &num), &denom, &q);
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
                }
            }
        }
    }

    fn quotient_bounds(&self, st: &mut VerifyState, num: &LinExpr, denom: &LinExpr, q: &LinExpr) {
        if let Some((name, &factor)) = num
            .coeffs
            .iter()
            .next()
            .filter(|_| num.constant == 0 && num.coeffs.len() == 1)
        {
            if factor > 1
                && self
                    .prove_internal(
                        &st.path_conds,
                        &Formula::le(LinExpr::var(name), denom.clone()),
                    )
                    .is_ok()
            {
                st.path_conds
                    .push(Formula::le(q.clone(), LinExpr::constant(factor)));
            }
            if let Some((a, b, _)) = st
                .mul_terms
                .iter()
                .find(|(_, _, v)| factor == 1 && v == name)
            {
                for (part, scale) in [(a, b), (b, a)] {
                    let guard = Formula::And(vec![
                        Formula::le(part.clone(), denom.clone()),
                        Formula::ge(scale.clone(), LinExpr::constant(0)),
                    ]);
                    if self.prove_internal(&st.path_conds, &guard).is_ok() {
                        st.path_conds.push(Formula::le(q.clone(), scale.clone()));
                    }
                }
            }
        }
        if let Some(name) = crate::state::single_var(denom) {
            let mut pending: Vec<_> = st.path_conds.iter().collect();
            let mut lower = 0;
            let mut upper = None;
            while let Some(fact) = pending.pop() {
                match fact {
                    Formula::And(parts) => pending.extend(parts),
                    Formula::Le(diff) => {
                        if let Some(bound) = num
                            .checked_sub(diff)
                            .filter(|b| b.constant <= 0 && b.coeffs.len() == 1)
                        {
                            if let Some(&k) = bound.coeffs.get(name).filter(|&&k| k >= 0) {
                                upper = Some(upper.unwrap_or(k).min(k));
                            }
                        }
                        if let Some(bound) = num
                            .checked_add(diff)
                            .filter(|b| b.constant >= 0 && b.coeffs.len() == 1)
                        {
                            if let Some(&k) = bound.coeffs.get(name) {
                                lower = lower.max(k);
                            }
                        }
                    }
                    _ => {}
                }
            }
            if lower > 0 {
                st.path_conds
                    .push(Formula::ge(q.clone(), LinExpr::constant(lower)));
            }
            if let Some(upper) = upper {
                st.path_conds
                    .push(Formula::le(q.clone(), LinExpr::constant(upper)));
            }
        }
        st.path_conds.push(Formula::le(q.clone(), num.clone()));
    }

    fn square_inequalities(
        st: &VerifyState,
        vars: &std::collections::BTreeSet<String>,
        facts: &mut crate::facts::Facts,
    ) {
        for (a, b, cross) in st
            .mul_terms
            .iter()
            .filter(|(_, _, name)| vars.contains(name))
        {
            for (x, y) in [(a, b), (b, a)] {
                let Some(yy) = find_product(st, y, y) else {
                    continue;
                };
                for (base, _, xx) in st.mul_terms.iter().filter(|(u, v, _)| u == v) {
                    let twice = if base == x {
                        LinExpr::var(cross).checked_scale(2)
                    } else if base.checked_scale(2).as_ref() == Some(x) {
                        Some(LinExpr::var(cross))
                    } else {
                        continue;
                    };
                    if let Some((sum, rhs)) =
                        LinExpr::var(xx).checked_add(&LinExpr::var(yy)).zip(twice)
                    {
                        facts.push(Formula::ge(sum, rhs));
                    }
                }
            }
        }
    }

    pub(crate) fn nonlinear_scope(
        &mut self,
        st: &VerifyState,
        goal: &Formula,
        implication: bool,
    ) -> Option<VerifyState> {
        let assumption = match goal {
            Formula::Or(parts) if implication && parts.len() == 2 => {
                Some(Formula::negation(parts[0].clone()).to_nnf())
            }
            _ => None,
        };
        if (assumption.is_none() && st.mul_terms.len() < 3 || st.mul_terms.is_empty())
            && !st.op_terms.iter().any(|t| t.op == BinOp::Div)
        {
            return None;
        }
        let mut vars = goal.vars();
        for term in st.op_terms.iter().filter(|t| t.op == BinOp::Div) {
            if implication || term.value.coeffs.keys().any(|name| vars.contains(name)) {
                for operand in &term.operands {
                    vars.extend(operand.coeffs.keys().cloned());
                }
            }
        }
        let relevant = |value: &LinExpr| value.coeffs.keys().any(|name| vars.contains(name));
        let mut scoped = st.clone();
        if let Some(guard) = assumption {
            match guard {
                Formula::And(parts) => scoped.path_conds.extend(parts),
                other => scoped.path_conds.push(other),
            }
            for (a, b, name) in st
                .mul_terms
                .iter()
                .filter(|(_, _, name)| vars.contains(name))
            {
                let binary = st.terms.borrow().binary_of(name);
                if let Some((BinOp::Mul, _, _, ty)) = binary {
                    self.instantiate_product(&mut scoped, &ty, a, b, name);
                }
            }
        }
        for (a, b, name) in st
            .mul_terms
            .iter()
            .filter(|(_, _, name)| vars.contains(name))
        {
            for (nested, outer) in [(a, b), (b, a)] {
                let Some(inner) = crate::state::single_var(nested) else {
                    continue;
                };
                let Some((x, y, _)) = st.mul_terms.iter().find(|(_, _, v)| v == inner) else {
                    continue;
                };
                for (common, factor) in [(x, y), (y, x)] {
                    if !st
                        .mul_terms
                        .iter()
                        .any(|(l, r, v)| v != inner && (l == common || r == common))
                    {
                        continue;
                    }
                    let Some((_, _, _, ty)) = st.terms.borrow().binary_of(name) else {
                        continue;
                    };
                    if ty != Type::I64 && !Self::bounded_product(&scoped, &ty, factor, outer) {
                        continue;
                    }
                    self.contract_product(&mut scoped, &ty, factor, outer);
                    if let Some(product) = find_product(&scoped, factor, outer).cloned() {
                        self.product_lemmas(&mut scoped, common, &LinExpr::var(product), name);
                    }
                }
            }
        }
        Self::square_inequalities(st, &vars, &mut scoped.path_conds);
        let mut positive = Vec::new();
        for term in st
            .op_terms
            .iter()
            .filter(|t| t.op == BinOp::Div && (implication || relevant(&t.value)))
        {
            let [num, denom] = term.operands.as_slice() else {
                continue;
            };
            let zero = LinExpr::constant(0);
            if self
                .prove_internal(&scoped.path_conds, &Formula::eq(num.clone(), zero.clone()))
                .is_ok()
                && self
                    .prove_internal(
                        &scoped.path_conds,
                        &Formula::ne(denom.clone(), zero.clone()),
                    )
                    .is_ok()
            {
                scoped
                    .path_conds
                    .push(Formula::eq(term.value.clone(), zero));
                continue;
            }
            if !self.is_nonneg(&mut scoped, num) {
                continue;
            }
            let q = &term.value;
            if self
                .prove(
                    &scoped.path_conds,
                    &Formula::gt(denom.clone(), zero.clone()),
                )
                .is_ok()
            {
                scoped.path_conds.push(Formula::ge(q.clone(), zero));
                self.quotient_bounds(&mut scoped, num, denom, q);
                positive.push((num, denom, q));
            } else if self
                .prove(&scoped.path_conds, &Formula::ne(denom.clone(), zero))
                .is_ok()
            {
                scoped.path_conds.push(Formula::le(q.clone(), num.clone()));
                if let Some(lower) = num.checked_scale(-1) {
                    scoped.path_conds.push(Formula::ge(q.clone(), lower));
                }
            }
        }
        for &(a, d, qa) in &positive {
            for &(b, e, qb) in &positive {
                if d == e
                    && qa != qb
                    && self
                        .prove(&scoped.path_conds, &Formula::le(a.clone(), b.clone()))
                        .is_ok()
                {
                    scoped.path_conds.push(Formula::le(qa.clone(), qb.clone()));
                }
            }
        }
        Some(scoped)
    }

    pub(crate) fn in_type_range(&self, st: &VerifyState, value: &LinExpr, ty: &Type) -> bool {
        for term in st
            .op_terms
            .iter()
            .filter(|term| term.op == BinOp::Mod && &term.ty == ty)
        {
            if let [n, d] = term.operands.as_slice() {
                if n.checked_sub(&term.value).as_ref() == Some(value)
                    && self.division_defined(st, ty, n, d, false)
                {
                    return true;
                }
            }
        }
        if let Some(name) = crate::state::single_var(value) {
            if let Some((a, b, _)) = st.mul_terms.iter().find(|(_, _, n)| n == name) {
                if Self::bounded_product(st, ty, a, b) {
                    return true;
                }
            }
            if let Some(term) = st.op_terms.iter().find(|t| {
                matches!(t.op, BinOp::Div | BinOp::Mod) && &t.ty == ty && &t.value == value
            }) {
                if let [num, denom] = term.operands.as_slice() {
                    return self.division_defined(st, ty, num, denom, true);
                }
            }
        }
        self.check_type_range(st, value, ty, true)
    }

    fn product_sum_bounds(st: &VerifyState, value: &LinExpr) -> Option<(i128, i128)> {
        value.coeffs.iter().try_fold(
            (value.constant, value.constant),
            |(lo, hi), (name, &coefficient)| {
                let (a, b, _) = st.mul_terms.iter().find(|(_, _, n)| n == name)?;
                let range = product_range(
                    extract_lin_bounds(&st.path_conds, a)?,
                    extract_lin_bounds(&st.path_conds, b)?,
                )?;
                let (min, max) = product_range(range, (coefficient, coefficient))?;
                Some((lo.checked_add(min)?, hi.checked_add(max)?))
            },
        )
    }

    fn check_type_range(
        &self,
        st: &VerifyState,
        value: &LinExpr,
        ty: &Type,
        recheck: bool,
    ) -> bool {
        let (lo, hi) = bounds_of(ty);
        if extract_lin_bounds(&st.path_conds, value)
            .is_some_and(|(min, max)| min >= lo && max <= hi)
        {
            return true;
        }
        if !st.mul_terms.is_empty()
            && Self::product_sum_bounds(st, value).is_some_and(|(min, max)| min >= lo && max <= hi)
        {
            return true;
        }
        let range = Formula::And(vec![
            Formula::ge(value.clone(), LinExpr::constant(lo)),
            Formula::le(value.clone(), LinExpr::constant(hi)),
        ]);
        match self.prove(&st.path_conds, &range) {
            Ok(()) => true,
            Err(word_smt::ProveErr::Counterexample(_))
                if recheck && self.options.z3_enabled() && value.as_const().is_none() =>
            {
                self.fallback(&st.path_conds, &range, "arithmetic operand range".into())
                    .is_ok()
            }
            _ => false,
        }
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
            if matches!(
                self.resolve_ssa_key_type(st, root),
                Some(Type::Slice(_) | Type::Array(..))
            ) {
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
            ExprKind::SpecInt(BoundLit(n)) if *n > i64::MAX as i128 && *n <= u64::MAX as i128 => {
                typed(Type::U64)
            }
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
            ExprKind::Index(base, _) => match self.resolve_ssa_key_type(st, &field_path(base)?)? {
                Type::Array(elem, _) | Type::Slice(elem) => typed(*elem),
                _ => None,
            },
            ExprKind::Cast(_, to) => typed(to.clone()),
            ExprKind::UnOp(UnOp::Neg, x) => match self.operand_ty(x, st, subst, depth + 1)? {
                OperandTy::Typed(Type::U8) => typed(Type::I64),
                other => Some(other),
            },
            ExprKind::Call { callee, args, .. } => {
                if let [l, r] = args.as_slice() {
                    if crate::numeric::wrapping_op(callee).is_some()
                        && self.view.sig_named(&st.crate_name, callee).is_none()
                    {
                        let operand = |x| {
                            self.operand_ty(x, st, subst, depth + 1)
                                .map(OperandTy::integer)
                        };
                        return typed(crate::numeric::wrapping_type(
                            (l, operand(l)?),
                            (r, operand(r)?),
                        )?);
                    }
                }
                if let ("min" | "max", [l, r]) = (callee.as_str(), args.as_slice()) {
                    if self.view.sig_named(&st.crate_name, callee).is_none() {
                        return self.joined_ty((l, r), st, subst, depth + 1);
                    }
                }
                if (callee == "slice.len" || callee == "str.len") && args.len() == 1
                    || matches!(callee.as_str(), "mem.size_of" | "mem.align_of") && args.is_empty()
                {
                    return typed(Type::I64);
                }
                if let ("old", [inner]) = (callee.as_str(), args.as_slice()) {
                    return self.operand_ty(inner, st, subst, depth + 1);
                }
                typed(
                    self.content_type(e, st, subst)
                        .or_else(|| self.place_type(st, e))?,
                )
            }
            ExprKind::BinOp(op @ (BinOp::Shl | BinOp::Shr), l, _) => {
                let left = self.operand_ty(l, st, subst, depth + 1)?;
                typed(match (op, left) {
                    (BinOp::Shr, OperandTy::Typed(ty)) => ty,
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
        let left = self.operand_ty(l, st, subst, depth)?;
        let right = self.operand_ty(r, st, subst, depth)?;
        let ty = match (left, right) {
            (OperandTy::Literal, OperandTy::Literal) => return Some(OperandTy::Literal),
            (OperandTy::Typed(t), OperandTy::Literal) => self.literal_type(r, t, st, subst)?,
            (OperandTy::Literal, OperandTy::Typed(t)) => self.literal_type(l, t, st, subst)?,
            (OperandTy::Typed(a), OperandTy::Typed(b)) => {
                if a == b {
                    a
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

    fn literal_type(
        &self,
        e: &Expr,
        ty: Type,
        st: &VerifyState,
        subst: &HashMap<String, LinExpr>,
    ) -> Option<Type> {
        let (lo, hi) = bounds_of(&ty);
        let c = self.expr_to_lin(e, st, subst)?.as_const()?;
        if (lo..=hi).contains(&c) {
            Some(ty)
        } else {
            (ty == Type::U8).then_some(Type::I64)
        }
    }

    pub(crate) fn contract_integer_ty(
        &self,
        e: &Expr,
        st: &VerifyState,
        subst: &HashMap<String, LinExpr>,
    ) -> Option<Type> {
        self.operand_ty(e, st, subst, 0).map(OperandTy::integer)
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
                OperandTy::Typed(ty) if op == BinOp::Shr || ty != Type::U8 => ty,
                _ => Type::I64,
            });
        }
        let ty = self.joined_integer_ty((l, r), st, subst)?;
        Some(match (op, ty) {
            (
                BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor,
                Type::U8,
            ) => Type::I64,
            (_, ty) => ty,
        })
    }

    pub(crate) fn joined_integer_ty(
        &self,
        operands: (&Expr, &Expr),
        st: &VerifyState,
        subst: &HashMap<String, LinExpr>,
    ) -> Option<Type> {
        self.joined_ty(operands, st, subst, 0)
            .map(OperandTy::integer)
    }

    fn nonnegative_product_sum(
        &self,
        e: &Expr,
        st: &VerifyState,
        subst: &HashMap<String, LinExpr>,
    ) -> bool {
        let mut pending = vec![e];
        let mut factors = Vec::new();
        let mut products = 0;
        while let Some(part) = pending.pop() {
            match &part.kind {
                ExprKind::BinOp(op @ (BinOp::Mul | BinOp::Add), a, b) => {
                    products += usize::from(*op == BinOp::Mul);
                    pending.extend([a.as_ref(), b.as_ref()]);
                }
                ExprKind::Var(_) | ExprKind::FieldAccess(..) | ExprKind::Int(_) => {
                    factors.push(part)
                }
                _ => return false,
            }
        }
        products >= 2
            && factors.into_iter().all(|part| {
                self.contract_integer_ty(part, st, subst) == Some(Type::I64)
                    && self.expr_to_lin(part, st, subst).is_some_and(|v| {
                        self.prove_internal(&st.path_conds, &Formula::ge(v, LinExpr::constant(0)))
                            .is_ok()
                    })
            })
    }

    pub(crate) fn comparison_operand(
        &self,
        op: BinOp,
        e: &Expr,
        st: &VerifyState,
        subst: &HashMap<String, LinExpr>,
    ) -> Option<LinExpr> {
        if matches!(op, BinOp::Eq | BinOp::Ne) {
            return self.equality_operand(e, st, subst, 0);
        }
        if let ExprKind::BinOp(BinOp::Mul | BinOp::Add, l, r) = &e.kind {
            if [l, r]
                .iter()
                .any(|part| matches!(part.kind, ExprKind::BinOp(BinOp::Mul | BinOp::Add, ..)))
                && self.nonnegative_product_sum(e, st, subst)
            {
                return self.equality_operand(e, st, subst, 0);
            }
        }
        if let (BinOp::Le | BinOp::Ge, ExprKind::BinOp(BinOp::Mul, l, r)) = (op, &e.kind) {
            let ty = self.contract_op_ty(BinOp::Mul, l, r, st, subst)?;
            if ty == Type::I64 && !is_numeric_literal(l) && !is_numeric_literal(r) {
                let a = self.expr_to_lin(l, st, subst)?;
                let b = self.expr_to_lin(r, st, subst)?;
                let nonnegative = Formula::And(vec![
                    Formula::ge(a.clone(), LinExpr::constant(0)),
                    Formula::ge(b.clone(), LinExpr::constant(0)),
                ]);
                if self.prove_internal(&st.path_conds, &nonnegative).is_ok() {
                    return self.product_value(st, ty, a, b, ProductUse::Equality);
                }
            }
        }
        self.expr_to_lin(e, st, subst)
    }

    fn equality_operand(
        &self,
        e: &Expr,
        st: &VerifyState,
        subst: &HashMap<String, LinExpr>,
        depth: usize,
    ) -> Option<LinExpr> {
        if depth >= MAX_TYPE_DEPTH {
            return self.expr_to_lin(e, st, subst);
        }
        let operand = |x| self.equality_operand(x, st, subst, depth + 1);
        match &e.kind {
            ExprKind::Cast(x, to) if to.is_integer() => {
                if let ExprKind::Cast(source, Type::F64) = &x.kind {
                    if matches!(to, Type::I64 | Type::U64)
                        && self.contract_integer_ty(source, st, subst).as_ref() == Some(to)
                    {
                        let value = self.expr_to_lin(source, st, subst)?;
                        if crate::numeric::exact_f64(st, &value, to) {
                            return Some(value);
                        }
                    }
                }
                self.expr_to_lin(e, st, subst).or_else(|| {
                    let from = self.place_type(st, x)?;
                    let value = self.expr_to_lin(x, st, subst)?;
                    (from.can_widen_to(to) && self.in_type_range(st, &value, &from))
                        .then_some(value)
                })
            }
            ExprKind::Call { callee, args, .. }
                if self
                    .view
                    .sig_named(&st.crate_name, callee)
                    .is_some_and(|sig| {
                        crate::invariant::has_definition(&sig) && sig.ret_ty == Type::I64
                    }) =>
            {
                for arg in args {
                    self.proof_arithmetic(arg, st, subst)?;
                }
                let body = self.definition_of(st, subst, callee, args, 0)?;
                self.equality_operand(&body, st, subst, depth + 1)
            }
            ExprKind::UnOp(UnOp::Neg, x) => operand(x)?.checked_scale(-1),
            ExprKind::BinOp(BinOp::Add, l, r) => operand(l)?.checked_add(&operand(r)?),
            ExprKind::BinOp(BinOp::Sub, l, r) => operand(l)?.checked_sub(&operand(r)?),
            ExprKind::BinOp(BinOp::Mul, l, r) => {
                let (a, b) = (operand(l)?, operand(r)?);
                if is_numeric_literal(l) {
                    return b.checked_scale(a.as_const()?);
                }
                if is_numeric_literal(r) {
                    return a.checked_scale(b.as_const()?);
                }
                let ty = self.contract_op_ty(BinOp::Mul, l, r, st, subst)?;
                self.product_value(st, ty, a, b, ProductUse::Equality)
            }
            _ => self.expr_to_lin(e, st, subst),
        }
    }

    pub(crate) fn contract_mul_lin(
        &self,
        (l, r): (&Expr, &Expr),
        st: &VerifyState,
        subst: &HashMap<String, LinExpr>,
        (a, b): (LinExpr, LinExpr),
    ) -> Option<LinExpr> {
        let ty = self.contract_op_ty(BinOp::Mul, l, r, st, subst)?;
        self.product_value(st, ty, a, b, ProductUse::Checked)
    }

    fn product_value(
        &self,
        st: &VerifyState,
        ty: Type,
        a: LinExpr,
        b: LinExpr,
        usage: ProductUse,
    ) -> Option<LinExpr> {
        let mathematical = usage == ProductUse::Equality && ty == Type::I64;
        if let Some((num, denom)) = self.division_product(st, &ty, &a, &b) {
            let rem = self.theory_lin(st, &ty, BinOp::Mod, num.clone(), denom)?;
            return num.checked_sub(&rem);
        }
        let (a, b) = if find_product(st, &a, &b).is_some() {
            (a, b)
        } else {
            (crate::numeric::pinned(st, a), crate::numeric::pinned(st, b))
        };
        if let Some((factor, operand)) = a
            .as_const()
            .map(|c| (c, &b))
            .or_else(|| b.as_const().map(|c| (c, &a)))
        {
            let value = operand.checked_scale(factor)?;
            if ty.is_signed_int() {
                return Some(value);
            }
            return (self.in_type_range(st, &a, &ty)
                && self.in_type_range(st, &b, &ty)
                && self.in_type_range(st, &value, &ty))
            .then_some(value);
        }
        let known = find_product(st, &a, &b).map(LinExpr::var);
        if let Some(value) = &known {
            if !mathematical
                && !Self::bounded_product(st, &ty, &a, &b)
                && !(self.in_type_range(st, &a, &ty)
                    && self.in_type_range(st, &b, &ty)
                    && self.in_type_range(st, value, &ty))
            {
                return None;
            }
        }
        if known.is_none() || st.mul_terms.len() > 1 && self.wanted.borrow().is_some() {
            self.want(Wanted {
                wrapping: false,
                op: BinOp::Mul,
                ty,
                a,
                b,
            });
        }
        known
    }

    pub(crate) fn request_payload_terms(&self, outer: &VerifyState, inner: &VerifyState) {
        for t in inner.op_terms.iter().skip(outer.op_terms.len()) {
            if let [a, b] = t.operands.as_slice() {
                let wrapping = matches!(t.op, BinOp::Add | BinOp::Sub | BinOp::Mul);
                if wrapping
                    || matches!(t.op, BinOp::Div | BinOp::Mod)
                        && self.division_defined(outer, &t.ty, a, b, false)
                {
                    self.want(Wanted {
                        wrapping,
                        op: t.op,
                        ty: t.ty.clone(),
                        a: a.clone(),
                        b: b.clone(),
                    });
                }
            }
        }
        for (a, b, id) in inner.mul_terms.iter().skip(outer.mul_terms.len()) {
            if let Some((op, _, _, ty)) = inner.terms.borrow().binary_of(id) {
                self.want(Wanted {
                    wrapping: false,
                    op,
                    ty,
                    a: a.clone(),
                    b: b.clone(),
                });
            }
        }
    }

    pub(crate) fn want(&self, wanted: Wanted) {
        if let Some(list) = self.wanted.borrow_mut().as_mut() {
            list.push(wanted);
        }
    }

    fn materialise_one(&self, st: &mut VerifyState, wanted: Wanted) -> bool {
        let Wanted {
            op,
            ty,
            a,
            b,
            wrapping,
        } = wanted;
        if wrapping {
            let before = st.op_terms.len() + st.mul_terms.len();
            self.materialise_wrapping(st, op, &ty, &a, &b);
            return st.op_terms.len() + st.mul_terms.len() > before;
        }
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
                    Formula::ge(b.clone(), LinExpr::constant(0)),
                    Formula::lt(b.clone(), LinExpr::constant(width)),
                ]);
                if self.prove(&st.path_conds, &amount).is_ok() {
                    self.shift_value(st, op, &ty, Some(a), Some(b));
                }
            }
            BinOp::Div | BinOp::Mod => {
                if self.division_defined(st, &ty, &a, &b, false) {
                    self.quotient_value(st, &ty, op, a, b);
                } else {
                    let name = self.theory.borrow_mut().scalar();
                    st.define(
                        &name,
                        Term::Binary {
                            op,
                            lhs: a.clone(),
                            rhs: b.clone(),
                            ty: ty.clone(),
                        },
                    );
                    self.record_op(st, op, &ty, vec![a, b], &LinExpr::var(name));
                }
            }
            _ => {}
        }
        st.op_terms.len() > before
    }

    pub(crate) fn materialise<T>(
        &self,
        st: &mut VerifyState,
        mut view: Option<&mut VerifyState>,
        translate: impl Fn(&VerifyState) -> Option<T>,
    ) -> Option<T> {
        for pass in 0..=MAX_CONTRACT_PASSES {
            let outer = self.wanted.replace(Some(Vec::new()));
            let result = translate(view.as_deref().unwrap_or(st));
            let wanted = self.wanted.replace(outer).unwrap_or_default();
            if pass == MAX_CONTRACT_PASSES {
                return result;
            }
            let mut progressed = false;
            for item in wanted {
                progressed |= self.materialise_one(st, item);
            }
            if !progressed {
                return result;
            }
            if let Some(view) = view.as_deref_mut() {
                view.mul_terms = st.mul_terms.clone();
                view.op_terms = st.op_terms.clone();
                view.path_conds = st.path_conds.clone();
            }
        }
        None
    }

    pub(crate) fn checked_proof_arguments(
        &self,
        e: &Expr,
        st: &mut VerifyState,
        subst: &HashMap<String, LinExpr>,
    ) -> Option<()> {
        self.materialise(st, None, |scope| self.proof_arithmetic(e, scope, subst))
    }

    pub(crate) fn scoped_formula(
        &self,
        e: &Expr,
        st: &mut VerifyState,
        subst: &HashMap<String, LinExpr>,
    ) -> Option<Formula> {
        let formula = self.materialise(st, None, |scope| self.expr_to_formula(e, scope, subst))?;
        self.checked_proof_arguments(e, st, subst)?;
        Some(formula)
    }

    pub(crate) fn contract_measure_on(
        &self,
        e: &Expr,
        st: &mut VerifyState,
        subst: &HashMap<String, LinExpr>,
    ) -> Option<LinExpr> {
        self.materialise(st, None, |scope| self.expr_to_lin(e, scope, subst))
    }

    pub(crate) fn contract_measure(
        &self,
        e: &Expr,
        st: &mut VerifyState,
        view: &mut VerifyState,
        subst: &HashMap<String, LinExpr>,
    ) -> Option<LinExpr> {
        self.materialise(st, Some(view), |scope| self.expr_to_lin(e, scope, subst))
    }

    pub(crate) fn contract_formula(
        &self,
        e: &Expr,
        st: &mut VerifyState,
        subst: &HashMap<String, LinExpr>,
    ) -> Option<Formula> {
        if !self.lemma
            && matches!(self.facts.stmt(&self.facts.path),Some(word_hir::HirStmtKind::Expr(word_hir::HirExpr{
            kind:word_hir::HirExprKind::Call{target:word_hir::HirCallTarget::Intrinsic(_,name,_)|word_hir::HirCallTarget::Unresolved(name,_),..},..
        })) if name=="assert")
        {
            if let ExprKind::BinOp(_, l, r) = &e.kind {
                if [l, r].iter().any(|v| {
                    matches!(v.kind, ExprKind::BinOp(..)) && self.is_float_expr(v, st, subst)
                }) {
                    return None;
                }
            }
        }
        if self.lemma {
            return self.scoped_formula(e, st, subst);
        }
        self.materialise(st, None, |scope| self.expr_to_formula(e, scope, subst))
    }

    pub(crate) fn contract_formula_in(
        &self,
        e: &Expr,
        st: &mut VerifyState,
        view: &mut VerifyState,
        subst: &HashMap<String, LinExpr>,
    ) -> Option<Formula> {
        let formula = self.materialise(st, Some(view), |scope| {
            self.expr_to_formula(e, scope, subst)
        })?;
        if self.lemma {
            self.proof_arithmetic(e, view, subst)?;
        }
        Some(formula)
    }
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod lemma_tests {
    use crate::tests_wave314::{passes, verify};

    #[test]
    fn ordered_dimensions_compare_products() {
        let src="fn f(w:i64,h:i64,mw:i64,mh:i64) req 0<=w && w<=mw && 0<=h && h<=mh && mw<=1000 && mh<=1000 ens w*h<=mw*mh {}";
        passes(src);
        passes(&src.replace("mw*mh", "mh*mw"));
        passes(&src.replace(" && mw<=1000 && mh<=1000", ""));
        passes("fn f(w:i64,h:i64,mw:i64,mh:i64) ens (0<=w && w<=mw && 0<=h && h<=mh) ==> w*h<=mw*mh {}");
        passes("fn f(rows:i64,cols:i64,r:i64,c:i64) req rows<=1000 && cols<=1000 && 0<=r && r<rows && 0<=c && c<cols ens r*cols+c<rows*cols {}");
        for guard in ["0<=w && ", "h<=mh && "] {
            assert!(!verify(&src.replace(guard, "")).diagnostics.is_empty());
        }
    }

    #[test]
    fn zero_factor_under_implication() {
        let src="fn f(x:i64,p:i64,d:i64)->i64 req -1000<=x && x<=1000 && 0<=p && p<=100 && d!=0 ens p==0 ==> ret==0 {ret x*p/d;}";
        passes(src);
        passes(&src.replace("p/d", "p/100"));
        passes("fn f(x:i64,p:i64,d:i64) ens (p==0 && d!=0) ==> x*p/d==0 {}");
        passes("fn f(x:i64,p:i64) ens p==0 ==> x*p/100==0 {}");
        assert!(!verify(&src.replace("p==0", "p==1")).diagnostics.is_empty());
        assert!(!verify(&src.replace(" && d!=0", "")).diagnostics.is_empty());
    }
}
