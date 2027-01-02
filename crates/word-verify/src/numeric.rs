use crate::array_ssa::element_of;
use crate::bitwise::ShiftSyntax;
use crate::smt_bridge::Obligation;
use std::collections::HashMap;
use word_ast::ast::*;
use word_hir::const_eval::{fold_integer_literal as fold_literal, literal_integer};
use word_ir::layout::is_numeric_literal;
use word_smt::{Formula, LinExpr};

use crate::diag::FloatWitness;
use crate::enum_eq::PayloadValue;
use crate::float_order::{arithmetic, compare, FloatValue};
use crate::interval::extract_lin_bounds;
use crate::smt_bridge::{bool_equality, comparison, formula_size};
use crate::state::{ConstVal, ExprInfo, VerifyState};
use crate::summary::field_path;
use crate::UnitCx;
use word_verify_logic::float::{ordinal, settle_ordered, Width, FLOAT_ATOM};

pub(crate) fn is_comparison(op: BinOp) -> bool {
    matches!(
        op,
        BinOp::Eq
            | BinOp::Ne
            | BinOp::Lt
            | BinOp::Le
            | BinOp::Gt
            | BinOp::Ge
            | BinOp::And
            | BinOp::Or
    )
}

pub(crate) fn checked_float_integer(value: f64, to: &Type) -> Option<i128> {
    let (lo, hi) = to.int_bounds()?;
    let n = value.trunc();
    (value.is_finite() && n >= lo as f64 && n < (hi + 1) as f64).then_some(n as i128)
}

fn float_integer_range(value: &FloatValue, to: &Type) -> Option<Formula> {
    let (lo, hi) = to.int_bounds()?;
    let bound = |op, n: i128| compare(op, value, &FloatValue::Constant(n as f64, Width::Double));
    let lower = if lo == i128::from(i64::MIN) {
        bound(BinOp::Ge, lo)?
    } else {
        bound(BinOp::Gt, lo - 1)?
    };
    Some(Formula::And(vec![lower, bound(BinOp::Lt, hi + 1)?]))
}

#[derive(Clone, Copy)]
struct FloatInterval {
    lo: f64,
    hi: f64,
}

impl FloatInterval {
    fn new(lo: f64, hi: f64) -> Option<Self> {
        (lo <= hi).then_some(Self { lo, hi })
    }

    fn from_ordinals((lo, hi): (i128, i128)) -> Option<Self> {
        let decode = |n: i128| {
            let magnitude = u64::try_from(n.unsigned_abs()).ok()?;
            (magnitude <= f64::INFINITY.to_bits())
                .then(|| f64::from_bits(magnitude | (u64::from(n < 0) << 63)))
        };
        Self::new(decode(lo)?, decode(hi)?)
    }

    fn representable(self, width: Width) -> Option<Self> {
        if width == Width::Double {
            return Some(self);
        }
        let mut lo = self.lo as f32;
        let mut hi = self.hi as f32;
        if f64::from(lo) < self.lo {
            lo = lo.next_up();
        }
        if f64::from(hi) > self.hi {
            hi = hi.next_down();
        }
        Self::new(f64::from(lo), f64::from(hi))
    }

    fn from_integers((lo, hi): (i128, i128), width: Width) -> Option<Self> {
        let round = |n: i128| match width {
            Width::Single => f64::from(n as f32),
            Width::Double => n as f64,
        };
        Self::new(round(lo), round(hi))
    }

    fn contains_zero(self) -> bool {
        self.lo <= 0.0 && self.hi >= 0.0
    }

    fn finite(self) -> bool {
        self.lo.is_finite() && self.hi.is_finite()
    }

    fn binary(self, op: BinOp, rhs: Self, width: Width, same: bool) -> Option<Self> {
        let apply = |a, b| float_operation(op, a, b, width);
        if same && op == BinOp::Sub && self.finite() {
            return Self::new(0.0, 0.0);
        }
        if same && op == BinOp::Mul {
            let a = apply(self.lo, self.lo)?;
            let b = apply(self.hi, self.hi)?;
            return Self::new(if self.contains_zero() { 0.0 } else { a.min(b) }, a.max(b));
        }
        if (op == BinOp::Div && rhs.contains_zero())
            || (op == BinOp::Mul
                && (self.contains_zero() && !rhs.finite() || rhs.contains_zero() && !self.finite()))
        {
            return None;
        }
        let mut lo = f64::INFINITY;
        let mut hi = f64::NEG_INFINITY;
        for a in [self.lo, self.hi] {
            for b in [rhs.lo, rhs.hi] {
                let value = apply(a, b)?;
                if value.is_nan() {
                    return None;
                }
                lo = lo.min(value);
                hi = hi.max(value);
            }
        }
        Self::new(lo, hi)
    }

    fn assume(self, st: &mut VerifyState, value: &FloatValue) {
        for (op, bound) in [(BinOp::Ge, self.lo), (BinOp::Le, self.hi)] {
            if let Some(fact) = compare(op, value, &FloatValue::Constant(bound, Width::Double)) {
                st.path_conds.push(fact);
            }
        }
    }

    fn truncated(self, to: &Type) -> Option<(i128, i128)> {
        Some((
            checked_float_integer(self.lo, to)?,
            checked_float_integer(self.hi, to)?,
        ))
    }
}

fn float_operation(op: BinOp, a: f64, b: f64, width: Width) -> Option<f64> {
    Some(match width {
        Width::Double => match op {
            BinOp::Add => a + b,
            BinOp::Sub => a - b,
            BinOp::Mul => a * b,
            BinOp::Div => a / b,
            _ => return None,
        },
        Width::Single => {
            let (a, b) = (a as f32, b as f32);
            f64::from(match op {
                BinOp::Add => a + b,
                BinOp::Sub => a - b,
                BinOp::Mul => a * b,
                BinOp::Div => a / b,
                _ => return None,
            })
        }
    })
}

const FLOAT_ARM: &str = "?cmp:ordered-arm";

fn joined_float(st: &VerifyState, key: &str) -> Option<FloatInterval> {
    let arm = |branch: &Formula| {
        let Formula::And(facts) = branch else {
            return None;
        };
        let marker = facts.iter().find_map(|fact| {
            let Formula::And(pair) = fact else {
                return None;
            };
            let [Formula::Le(diff), Formula::Le(reverse)] = pair.as_slice() else {
                return None;
            };
            if diff.coeffs.get(key) != Some(&1) || diff.checked_scale(-1)? != *reverse {
                return None;
            }
            let incoming = LinExpr::var(key).checked_sub(diff)?;
            let value = st
                .terms
                .borrow()
                .alias_of(crate::state::single_var(&incoming)?)?;
            (crate::state::single_var(&value)?.starts_with(FLOAT_ARM)
                && facts.contains(&Formula::eq(incoming, value.clone())))
            .then_some(value)
        })?;
        let mut local = crate::facts::Facts::default();
        local.push(branch.clone());
        let ord = LinExpr::var(format!(
            "{FLOAT_ATOM}ord:{}",
            crate::state::single_var(&marker)?
        ));
        FloatInterval::from_ordinals(extract_lin_bounds(&local, &ord)?)
    };
    st.path_conds.iter().find_map(|fact| {
        let Formula::Or(branches) = fact else {
            return None;
        };
        let (first, rest) = branches.split_first()?;
        rest.iter().try_fold(arm(first)?, |range, branch| {
            let next = arm(branch)?;
            FloatInterval::new(range.lo.min(next.lo), range.hi.max(next.hi))
        })
    })
}

fn is_arithmetic(op: BinOp) -> bool {
    matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div)
}

pub(crate) fn wrapping_type((l, a): (&Expr, Type), (r, b): (&Expr, Type)) -> Option<Type> {
    if !a.is_integer() || !b.is_integer() {
        return None;
    }
    match (is_numeric_literal(l), is_numeric_literal(r)) {
        (true, true) => Some(Type::I64),
        (true, false) | (false, true) => {
            let (literal, ty) = if is_numeric_literal(l) {
                (l, b)
            } else {
                (r, a)
            };
            let value = literal_integer(literal)?;
            if within(value, &ty) {
                Some(ty)
            } else {
                (ty == Type::U8).then_some(Type::I64)
            }
        }
        _ if a == b || b.can_widen_to(&a) => Some(a),
        _ if a.can_widen_to(&b) => Some(b),
        _ => None,
    }
}

pub(crate) fn wrapping_op(callee: &str) -> Option<BinOp> {
    match callee {
        "wrapping_add" => Some(BinOp::Add),
        "wrapping_sub" => Some(BinOp::Sub),
        "wrapping_mul" => Some(BinOp::Mul),
        _ => None,
    }
}

pub(crate) fn fixed_width(op: BinOp, a: i128, b: i128, ty: &Type) -> Option<i128> {
    let (lo, hi) = ty.int_bounds()?;
    if !(lo..=hi).contains(&a) || (op != BinOp::Shl && !(lo..=hi).contains(&b)) {
        return None;
    }
    let value = match op {
        BinOp::Add => a.wrapping_add(b),
        BinOp::Sub => a.wrapping_sub(b),
        BinOp::Mul => a.wrapping_mul(b),
        BinOp::Shl if (0..i128::from(ty.bit_width()?)).contains(&b) => a.wrapping_shl(b as u32),
        _ => return None,
    };
    Some(value.wrapping_sub(lo).rem_euclid(hi - lo + 1) + lo)
}

pub(crate) fn fold_builtin(callee: &str, a: i128, b: i128, ty: &Type) -> Option<i128> {
    let (_, hi) = bounds_of(ty);
    match callee {
        "min" => Some(a.min(b)),
        "max" => Some(a.max(b)),
        "sat_sub" => Some((a - b).max(0)).filter(|v| *v <= hi),
        _ => None,
    }
}

pub(crate) fn exact_f64(st: &VerifyState, value: &LinExpr, ty: &Type) -> bool {
    const EXACT: i128 = 1 << f64::MANTISSA_DIGITS;
    let min = if ty.is_signed_int() { -EXACT } else { 0 };
    extract_lin_bounds(&st.path_conds, value).is_some_and(|(lo, hi)| lo >= min && hi <= EXACT)
}

struct ExactIntFloat {
    source: LinExpr,
    signed: bool,
    bits: u32,
}

impl ExactIntFloat {
    fn key(&self) -> String {
        format!(
            "$exact_{}{}",
            if self.signed { "i" } else { "u" },
            self.bits
        )
    }

    fn capture(st: &mut VerifyState, info: &ExprInfo, width: Width) -> Option<FloatValue> {
        let ty = info.ty.as_ref()?;
        if width != Width::Double || !matches!(ty, Type::I64 | Type::U64) {
            return None;
        }
        let origin = Self {
            source: info.lin.clone()?,
            signed: ty.is_signed_int(),
            bits: 64,
        };
        if !exact_f64(st, &origin.source, ty) {
            return None;
        }
        let key = st.fresh(&origin.key());
        st.define(&key, crate::confirm::Term::Linear(origin.source));
        Some(FloatValue::Symbol(key, Some(width)))
    }

    fn recover(st: &VerifyState, value: Option<&FloatValue>, to: &Type) -> Option<Self> {
        let FloatValue::Symbol(key, Some(Width::Double)) = value? else {
            return None;
        };
        if !matches!(to, Type::I64 | Type::U64) {
            return None;
        }
        let origin = Self {
            source: st.terms.borrow().alias_of(key)?,
            signed: to.is_signed_int(),
            bits: 64,
        };
        (key.split_once('#')?.0 == origin.key()).then_some(origin)
    }
}

struct Narrowing<'a> {
    ty: &'a Type,
    expr: &'a Expr,
    span: &'a Span,
    code: &'static str,
}

struct DivOperands {
    op: BinOp,
    le: Option<LinExpr>,
    re: Option<LinExpr>,
}

struct DivSyntax<'a> {
    expr: &'a Expr,
    l: &'a Expr,
    r: &'a Expr,
}

fn bounds_of(ty: &Type) -> (i128, i128) {
    ty.int_bounds()
        .unwrap_or((i64::MIN as i128, i64::MAX as i128))
}

pub(crate) fn fixed_int(st: &VerifyState, value: &LinExpr) -> Option<i128> {
    value.as_const().or_else(|| {
        let (lo, hi) = extract_lin_bounds(&st.path_conds, value)?;
        (lo == hi).then_some(lo)
    })
}

pub(crate) fn pinned(st: &VerifyState, value: LinExpr) -> LinExpr {
    fixed_int(st, &value).map_or(value, LinExpr::constant)
}

fn within(c: i128, ty: &Type) -> bool {
    let (lo, hi) = bounds_of(ty);
    c >= lo && c <= hi
}

fn element(ty: &Type) -> Option<&Type> {
    match ty {
        Type::Array(e, _) | Type::NamedArray(e, _) | Type::Slice(e) => Some(e),
        _ => None,
    }
}

fn element_conflict<'t>(target: &'t Type, value: &'t Type) -> Option<(&'t Type, &'t Type)> {
    let (mut a, mut b) = (element(target)?, element(value)?);
    while let (Some(x), Some(y)) = (element(a), element(b)) {
        (a, b) = (x, y);
    }
    let differs = a != b && a.is_numeric() && b.is_numeric();
    let discriminant = a.is_numeric() && *a != Type::I64 && matches!(b, Type::Enum(_));
    (differs || discriminant).then_some((a, b))
}

impl<'a> UnitCx<'_, 'a> {
    fn float_interval(
        &self,
        st: &VerifyState,
        value: &FloatValue,
        width: Width,
    ) -> Option<FloatInterval> {
        match value.widen_to(width)? {
            FloatValue::Constant(v, _) => FloatInterval::new(v, v),
            FloatValue::Symbol(key, _) => {
                let ord = LinExpr::var(format!("{FLOAT_ATOM}ord:{key}"));
                let ordered = compare(BinOp::Eq, value, value)?;
                if self.prove_internal(&st.path_conds, &ordered).is_ok() {
                    let bounds = extract_lin_bounds(&st.path_conds, &ord).or_else(|| {
                        let mut facts = st.path_conds.to_vec();
                        facts.extend(word_verify_logic::prove::referenced_definitions(
                            &st.path_conds,
                            &self.definitions,
                            &ordered,
                        ));
                        facts.push(ordered);
                        let mut settled = crate::facts::Facts::default();
                        settled.extend(settle_ordered(&facts, &Formula::True)?);
                        let limit = ordinal(f64::INFINITY);
                        settled.push(Formula::ge(ord.clone(), LinExpr::constant(-limit)));
                        settled.push(Formula::le(ord.clone(), LinExpr::constant(limit)));
                        extract_lin_bounds(&settled, &ord)
                    });
                    if let Some(range) = bounds.and_then(FloatInterval::from_ordinals) {
                        return range.representable(width);
                    }
                }
                joined_float(st, &key)?.representable(width)
            }
            FloatValue::Literal(_) => None,
        }
    }

    fn float_arm(&self, st: &mut VerifyState, info: &ExprInfo) -> Option<LinExpr> {
        let value = info.float_value.as_ref()?;
        let word_hir::HirStmtKind::LetMatch { arms, ty, .. } = self.facts.stmt(&self.facts.path)?
        else {
            return None;
        };
        let node = self.facts.expr?;
        if !arms.iter().any(|arm| {
            matches!(arm.body.last().map(|s| &s.kind),
            Some(word_hir::HirStmtKind::Expr(e)) if std::ptr::eq(e, node))
        }) {
            return None;
        }
        let width = match ty {
            word_hir::HirTy::F32 => Width::Single,
            word_hir::HirTy::F64 => Width::Double,
            _ => return None,
        };
        let range = self.float_interval(st, value, width)?;
        let marker = st.fresh(FLOAT_ARM);
        let ord = LinExpr::var(format!("{FLOAT_ATOM}ord:{marker}"));
        st.path_conds.push(Formula::ge(
            ord.clone(),
            LinExpr::constant(ordinal(range.lo)),
        ));
        st.path_conds
            .push(Formula::le(ord, LinExpr::constant(ordinal(range.hi))));
        Some(LinExpr::var(marker))
    }

    pub(crate) fn type_mismatch(&mut self, f: &FnDecl, span: &Span, message: String) {
        self.emit_fn_diag(
            f,
            "E_TYPE_MISMATCH",
            span,
            message,
            None,
            "use a value of the expected type".to_string(),
        );
    }

    fn prove_range(
        &mut self,
        f: &FnDecl,
        st: &mut VerifyState,
        info: &ExprInfo,
        narrowing: Narrowing<'_>,
    ) {
        let Narrowing {
            ty,
            expr,
            span,
            code,
        } = narrowing;
        let (lo, hi) = bounds_of(ty);
        let src = expr.to_source();
        let name = ty.display();
        let violated = format!("{} <= {} && {} <= {}", lo, src, src, hi);
        let site = crate::hir_view::CheckAt::Narrow {
            id: info.hir_id.filter(|_| {
                info.ty.as_ref().is_some_and(Type::is_integer)
                    && !is_numeric_literal(expr)
                    && !matches!(expr.kind, ExprKind::SpecInt(_))
            }),
            min: lo as i64,
            max: hi as u64,
        };
        let Some(lin) = info.lin.as_ref() else {
            if self.defer_check(site, span) {
                return;
            }
            self.emit_fn_diag(
                f,
                code,
                span,
                format!(
                    "cannot prove non-linear expression `{}` fits in `{}` [{}, {}]",
                    src, name, lo, hi
                ),
                Some(violated),
                format!("bind a proven `{}` value before converting `{}`", name, src),
            );
            return;
        };
        if extract_lin_bounds(&st.path_conds, lin)
            .is_some_and(|(lower, upper)| lower >= lo && upper <= hi)
        {
            st.proven_obligations += 1;
            return;
        }
        let goal = Formula::And(vec![
            Formula::ge(lin.clone(), LinExpr::constant(lo)),
            Formula::le(lin.clone(), LinExpr::constant(hi)),
        ]);
        self.check_with_fallback(
            f,
            st,
            &goal,
            Obligation {
                code,
                msg: &format!(
                    "narrowing `{}` to `{}` requires proof of `{} <= val && val <= {}`",
                    src, name, lo, hi
                ),
                violated: Some(violated),
                span,
                hint: &format!(
                    "guard `{} <= {1} && {1} <= {2}` via `req`/`if`",
                    lo, src, hi
                ),
            },
            Some(site),
            Some(crate::smt_bridge::WitnessBinding::Operand(&src, lin)),
        );
        st.ranges.push((lin.clone(), lo, hi));
    }

    pub(crate) fn check_flow(
        &mut self,
        f: &FnDecl,
        st: &mut VerifyState,
        target: &Type,
        info: &ExprInfo,
        expr: &Expr,
        span: &Span,
    ) {
        self.stage_capture_update(st, expr, info);
        let src = info.ty.as_ref();
        let payload_as_number = target.is_numeric()
            && matches!(src, Some(Type::Enum(n)) if self.enums.get(n).is_some_and(|v| v.values().any(|d| d.payload.is_some())));
        if payload_as_number
            || self.known_type(f, info, expr).is_some_and(|v| {
                *target != Type::Infer && !self.assignable_in_crate(&f.crate_name, target, &v)
            })
        {
            let message = match src {
                Some(Type::Unit) => format!("`{}` has no value", expr.to_source()),
                _ => format!(
                    "`{}` cannot be used as `{}`",
                    expr.to_source(),
                    target.display()
                ),
            };
            self.type_mismatch(f, span, message);
            return;
        }
        if matches!(target, Type::Slice(_))
            && matches!(src, Some(Type::Array(..)))
            && !matches!(&expr.kind, ExprKind::ArrayLit(es) if es.is_empty())
        {
            self.type_mismatch(
                f,
                span,
                format!(
                    "array `{}` is not a `{}`; take a slice with `slice.from_array`",
                    expr.to_source(),
                    target.display()
                ),
            );
            return;
        }
        if let (
            Type::Array(..) | Type::Slice(_),
            Some(value @ (Type::Array(..) | Type::Slice(_))),
        ) = (target, src)
        {
            if let Some((a, b)) = element_conflict(target, value) {
                self.type_mismatch(
                    f,
                    span,
                    format!(
                        "`{}` has element type `{}`, expected `{}`",
                        expr.to_source(),
                        b.display(),
                        a.display()
                    ),
                );
            }
            return;
        }
        let base = |n: &str| n.rsplit("::").next().unwrap_or(n).to_string();
        let wrong_nominal = match (target, src) {
            (Type::Struct(a) | Type::Enum(a), Some(Type::Struct(b) | Type::Enum(b))) => {
                base(a) != base(b)
            }
            (
                Type::Struct(_) | Type::Enum(_) | Type::Resource { .. } | Type::Unit | Type::Infer,
                _,
            ) => false,
            (_, Some(s @ (Type::Struct(_) | Type::Enum(_)))) => self.drop_info.is_move_only(s),
            _ => false,
        };
        if wrong_nominal {
            self.type_mismatch(
                f,
                span,
                format!(
                    "`{}` cannot be used as `{}`",
                    expr.to_source(),
                    target.display()
                ),
            );
            return;
        }
        let src_is_float = src.is_some_and(Type::is_float);
        if target.is_float() {
            let ok = src.is_some_and(|s| {
                s.is_float() && (s.can_widen_to(target) || is_numeric_literal(expr))
            });
            if !ok {
                self.type_mismatch(
                    f,
                    span,
                    format!(
                        "`{}` cannot be used as `{}` without `as`",
                        expr.to_source(),
                        target.display()
                    ),
                );
            }
            return;
        }
        if src_is_float {
            if !matches!(target, Type::Unit | Type::Infer) {
                self.type_mismatch(
                    f,
                    span,
                    format!(
                        "float `{}` cannot be used as `{}` without `as`",
                        expr.to_source(),
                        target.display()
                    ),
                );
            }
            return;
        }
        if !target.is_integer() {
            return;
        }
        let widens = src.is_some_and(|s| s.is_integer() && s.can_widen_to(target));
        if *target == Type::I64 {
            if src.is_some_and(|s| s.is_integer() && !widens) {
                self.prove_range(
                    f,
                    st,
                    info,
                    Narrowing {
                        ty: target,
                        expr,
                        span,
                        code: "E_INT_OVERFLOW",
                    },
                );
            }
            return;
        }
        if widens {
            st.proven_obligations += 1;
            return;
        }
        if *target != Type::U8 && src.is_some_and(|s| !s.is_integer()) {
            self.type_mismatch(
                f,
                span,
                format!(
                    "`{}` cannot be used as `{}`",
                    expr.to_source(),
                    target.display()
                ),
            );
            return;
        }
        self.prove_range(
            f,
            st,
            info,
            Narrowing {
                ty: target,
                expr,
                span,
                code: "E_INT_OVERFLOW",
            },
        );
    }

    pub(crate) fn check_element(
        &mut self,
        f: &FnDecl,
        st: &mut VerifyState,
        target: &Type,
        info: &ExprInfo,
        expr: &Expr,
    ) {
        let leaves: Vec<&Expr> = match (&expr.kind, target) {
            (ExprKind::ArrayLit(leaves), Type::Array(..)) => leaves.iter().collect(),
            (
                ExprKind::ArrayRepeat(leaf, _) | ExprKind::ArrayRepeatConst(leaf, _),
                Type::Array(..),
            ) => vec![&**leaf],
            _ => return self.check_flow(f, st, target, info, expr, &expr.span),
        };
        let Type::Array(elem, _) = target else { return };
        for leaf in leaves {
            if is_numeric_literal(leaf) {
                let value = self.with_expr(None, |cx| cx.verify_expr_info(f, leaf, st));
                self.check_flow(f, st, elem, &value, leaf, &leaf.span);
            } else if element(elem).is_some() {
                self.check_element(f, st, elem, &ExprInfo::with_ty((**elem).clone()), leaf);
            }
        }
    }

    pub(crate) fn verify_value(
        &mut self,
        f: &FnDecl,
        expr: &Expr,
        expected: &Type,
        st: &mut VerifyState,
    ) -> ExprInfo {
        if let (
            Type::Generic { name, args },
            ExprKind::StructLit {
                name: actual,
                fields,
                type_args,
            },
        ) = (expected, &expr.kind)
        {
            if name == actual && type_args.is_empty() && tuple_arity(name) == Some(args.len()) {
                return self.struct_lit(f, expr, st, name, fields, args);
            }
        }
        let Type::Array(elem, declared) = expected else {
            let mut info = self.verify_expr_info(f, expr, st);
            if info.ty.as_ref().is_some_and(Type::is_float) {
                info.lin = self.float_arm(st, &info);
            } else if let ExprKind::Call { .. } = expr.kind {
                self.bind_capture_return(st, expr, &info);
            }
            return info;
        };
        let (values, len): (Vec<&Expr>, usize) = match &expr.kind {
            ExprKind::ArrayLit(es) => (es.iter().collect(), es.len()),
            ExprKind::ArrayRepeat(v, n) => (vec![&**v], *n),
            ExprKind::ArrayRepeatConst(v, c) => match self.const_value(&f.crate_name, c) {
                Some(ConstVal::Int(n)) if (0..=crate::MAX_SLICE_LEN).contains(&n) => {
                    (vec![&**v], n as usize)
                }
                _ => return self.verify_expr_info(f, expr, st),
            },
            _ => return self.verify_expr_info(f, expr, st),
        };
        if len != *declared {
            self.type_mismatch(
                f,
                &expr.span,
                format!("array has {} element(s), the type needs {}", len, declared),
            );
        }
        let mut any_view = false;
        let mut any_stack = false;
        let mut any_freed = false;
        let mut buf_origins = std::collections::BTreeSet::new();
        let mut held = Vec::new();
        for (i, v) in values.into_iter().enumerate() {
            let mut info = self.with_child(i, |cx| cx.verify_value(f, v, elem, st));
            if let (Type::Slice(ref se), ExprKind::Str(lit)) = (elem.as_ref(), &v.kind) {
                if **se == Type::U8 {
                    info.ty = Some(Type::Slice(Box::new(Type::U8)));
                    info.slice_len = Some(LinExpr::constant(lit.len() as i128));
                    info.is_view = true;
                }
            }
            any_view |= info.is_view || !info.ro_struct_fields.is_empty();
            any_stack |= info.is_stack_slice || !info.stack_struct_fields.is_empty();
            any_freed |= info.is_freed_slice;
            buf_origins.extend(info.buf_origins.iter().cloned());
            self.check_flow(f, st, elem, &info, v, &v.span);
            held.push(element_of(&info));
        }
        ExprInfo {
            elements: Some(std::rc::Rc::new(held)),
            ty: Some(Type::Array(elem.clone(), len)),
            is_view: any_view,
            buf_origins,
            is_freed_slice: any_freed,
            is_stack_slice: any_stack,
            ..ExprInfo::none()
        }
    }

    pub(crate) fn check_int_overflow(
        &mut self,
        f: &FnDecl,
        st: &mut VerifyState,
        ty: &Type,
        res: Option<LinExpr>,
        expr: &Expr,
    ) -> Option<LinExpr> {
        let (lo, hi) = bounds_of(ty);
        let (label, range) = if *ty == Type::I64 {
            (
                "64-bit signed integer".to_string(),
                format!("INT64_MIN <= {} <= INT64_MAX", expr.to_source()),
            )
        } else {
            (
                format!("`{}` integer", ty.display()),
                format!("{} <= {} <= {}", lo, expr.to_source(), hi),
            )
        };
        let Some(e) = res else {
            if self.defer_check(crate::hir_view::CheckAt::Arithmetic, &expr.span) {
                return Some(LinExpr::var(self.fresh_op(st, "checked", ty, None)));
            }
            self.emit_fn_diag(
                f,
                "E_INT_OVERFLOW",
                &expr.span,
                format!(
                    "{} overflow in `{}` (exceeds i128 linear range)",
                    label,
                    expr.to_source()
                ),
                Some(range),
                "add range preconditions or use `+%`/`-%`/`*%`".to_string(),
            );
            return None;
        };
        if e.as_const().is_some_and(|c| c >= lo && c <= hi)
            || !st.slice_len_keys.is_empty()
                && crate::interval::extract_lin_bounds(&st.path_conds, &e)
                    .is_some_and(|(min, max)| lo <= min && max <= hi)
        {
            st.proven_obligations += 1;
            return Some(e);
        }
        let goal = Formula::And(vec![
            Formula::ge(e.clone(), LinExpr::constant(lo)),
            Formula::le(e.clone(), LinExpr::constant(hi)),
        ]);
        self.check_with_fallback(
            f,
            st,
            &goal,
            Obligation {
                code: "E_INT_OVERFLOW",
                msg: &format!("{} overflow possible in `{}`", label, expr.to_source()),
                violated: Some(range),
                span: &expr.span,
                hint: "constrain operands via `req`/`inv` or use explicit `+%`/`-%`/`*%`",
            },
            Some(crate::hir_view::CheckAt::Arithmetic),
            Some(crate::smt_bridge::WitnessBinding::Bounded(
                "result", &e, lo, hi,
            )),
        );
        st.ranges.push((e.clone(), lo, hi));
        Some(e)
    }

    pub(crate) fn common_int_type(
        &mut self,
        f: &FnDecl,
        (li, l): (&ExprInfo, &Expr),
        (ri, r): (&ExprInfo, &Expr),
        span: &Span,
    ) -> Type {
        let int = |i: &ExprInfo| i.ty.clone().filter(Type::is_integer);
        match (int(li), int(ri)) {
            (Some(mut a), Some(mut b)) => {
                let (llit, rlit) = (is_numeric_literal(l), is_numeric_literal(r));
                if llit != rlit {
                    let (lit, lit_expr, other) = if llit {
                        (li, l, b.clone())
                    } else {
                        (ri, r, a.clone())
                    };
                    let value = lit.lin.as_ref().and_then(LinExpr::as_const);
                    if value.is_some_and(|c| within(c, &other)) {
                        a = other.clone();
                        b = other;
                    } else if other != Type::U8 {
                        self.emit_fn_diag(
                            f,
                            "E_INT_OVERFLOW",
                            &lit_expr.span,
                            format!(
                                "literal `{}` does not fit in `{}`",
                                lit_expr.to_source(),
                                other.display()
                            ),
                            None,
                            format!(
                                "use a value of type `{}` or widen with `as`",
                                other.display()
                            ),
                        );
                        return other;
                    }
                }
                if a == b {
                    a
                } else if a.can_widen_to(&b) {
                    b
                } else if b.can_widen_to(&a) {
                    a
                } else {
                    self.type_mismatch(
                        f,
                        span,
                        format!(
                            "mixed integer types `{}` and `{}` need an explicit `as`",
                            a.display(),
                            b.display()
                        ),
                    );
                    Type::I64
                }
            }
            (Some(a), None) | (None, Some(a)) => {
                let other = if int(li).is_none() { &li.ty } else { &ri.ty };
                if other.is_some() && !matches!(a, Type::I64 | Type::U8) {
                    self.type_mismatch(
                        f,
                        span,
                        format!("`{}` cannot be combined with a non-integer", a.display()),
                    );
                }
                a
            }
            (None, None) => Type::I64,
        }
    }

    pub(crate) fn assume_joined_float(&self, st: &mut VerifyState, value: &FloatValue) {
        if let FloatValue::Symbol(key, Some(_)) = value {
            if let Some(range) = joined_float(st, key) {
                range.assume(st, value);
            }
        }
    }

    pub(crate) fn float_negation(
        &self,
        st: &mut VerifyState,
        value: &FloatValue,
    ) -> Option<FloatValue> {
        let result = value.negated()?;
        if let FloatValue::Symbol(_, Some(width)) = value {
            if let Some(range) = self.float_interval(st, value, *width) {
                FloatInterval {
                    lo: -range.hi,
                    hi: -range.lo,
                }
                .assume(st, &result);
            }
        }
        Some(result)
    }

    fn float_arithmetic(
        &self,
        st: &mut VerifyState,
        op: BinOp,
        a: &FloatValue,
        b: &FloatValue,
    ) -> Option<FloatValue> {
        let result = arithmetic(op, a, b)?;
        if let FloatValue::Symbol(_, Some(width)) = &result {
            let same =
                matches!((a, b), (FloatValue::Symbol(x, _), FloatValue::Symbol(y, _)) if x == y);
            let left = self.float_interval(st, a, *width);
            let right = if same {
                left
            } else {
                self.float_interval(st, b, *width)
            };
            if let Some(range) = left
                .zip(right)
                .and_then(|(l, r)| l.binary(op, r, *width, same))
            {
                range.assume(st, &result);
            }
            if op == BinOp::Sub && !same && left.is_some() && right.is_some() {
                for order in [BinOp::Gt, BinOp::Lt] {
                    let ordered = compare(order, a, b)?;
                    if self.prove_internal(&st.path_conds, &ordered).is_ok() {
                        let zero = FloatValue::Constant(0.0, *width);
                        st.path_conds.push(compare(order, &result, &zero)?);
                        break;
                    }
                }
            }
        }
        Some(result)
    }

    fn bound_float_postcondition(&self, st: &mut VerifyState, predicate: &Expr) {
        let mut pending = vec![predicate];
        let subst = HashMap::new();
        while let Some(expr) = pending.pop() {
            let ExprKind::BinOp(op, l, r) = &expr.kind else {
                continue;
            };
            if is_comparison(*op) {
                pending.extend([l.as_ref(), r.as_ref()]);
            } else if is_arithmetic(*op) && self.is_float_expr(expr, st, &subst) {
                if let (Some(a), Some(b)) = (
                    self.float_value(l, st, &subst),
                    self.float_value(r, st, &subst),
                ) {
                    self.float_arithmetic(st, *op, &a, &b);
                }
            }
        }
    }

    fn float_binop(
        &mut self,
        f: &FnDecl,
        st: &mut VerifyState,
        op: BinOp,
        expr: &Expr,
        (li, l): (&ExprInfo, &Expr),
        (ri, r): (&ExprInfo, &Expr),
    ) -> ExprInfo {
        let ty = match (&li.ty, &ri.ty) {
            (Some(a), Some(b)) if a.is_float() && b.is_float() => {
                if a == b {
                    Some(a.clone())
                } else if is_numeric_literal(l) {
                    Some(b.clone())
                } else if is_numeric_literal(r) {
                    Some(a.clone())
                } else {
                    None
                }
            }
            _ => None,
        };
        if ty.is_none() {
            self.type_mismatch(
                f,
                &expr.span,
                format!(
                    "`{}` mixes float and non-float or different float operands",
                    expr.to_source()
                ),
            );
        }
        if is_comparison(op) {
            let meaning = li
                .float_value
                .as_ref()
                .zip(ri.float_value.as_ref())
                .and_then(|(a, b)| compare(op, a, b));
            let meaning = meaning.map(|yes| (yes.clone(), Formula::negation(yes)));
            let lin = self.fresh_bool(st, meaning);
            return ExprInfo::with_lin(lin, Type::Bool);
        }
        if !is_arithmetic(op) {
            self.type_mismatch(
                f,
                &expr.span,
                format!("operator `{}` is not defined on floats", op.sym()),
            );
        }
        let float_value = li
            .float_value
            .as_ref()
            .zip(ri.float_value.as_ref())
            .filter(|_| is_arithmetic(op))
            .and_then(|(a, b)| self.float_arithmetic(st, op, a, b));
        ExprInfo {
            float_value,
            ..ExprInfo::with_ty(ty.unwrap_or(Type::F64))
        }
    }

    pub(crate) fn verify_binop(
        &mut self,
        f: &FnDecl,
        st: &mut VerifyState,
        op: BinOp,
        expr: &Expr,
        l: &Expr,
        r: &Expr,
    ) -> ExprInfo {
        let li = self.with_child(0, |cx| cx.verify_expr_info(f, l, st));
        self.verify_binop_rhs(f, st, op, expr, (li, l), r)
    }

    pub(crate) fn verify_binop_rhs(
        &mut self,
        f: &FnDecl,
        st: &mut VerifyState,
        op: BinOp,
        expr: &Expr,
        (li, l): (ExprInfo, &Expr),
        r: &Expr,
    ) -> ExprInfo {
        let equality = matches!(op, BinOp::Eq | BinOp::Ne);
        let left_ssas = equality.then(|| st.ssa_map.clone());
        let ri = self.with_child(1, |cx| cx.verify_expr_info(f, r, st));
        if let Some(left_ssas) = left_ssas {
            if let Some(fields) = self.struct_comparison(
                &f.crate_name,
                op,
                self.known_type(f, &li, l).as_ref(),
                self.known_type(f, &ri, r).as_ref(),
            ) {
                let meaning = match fields {
                    Ok(fields) => self.evaluated_struct_equality(
                        st,
                        op,
                        fields,
                        [(&li, l), (&ri, r)],
                        &left_ssas,
                    ),
                    Err(why) => {
                        self.type_mismatch(f, &expr.span, why.into());
                        None
                    }
                };
                return ExprInfo::with_lin(self.fresh_bool(st, meaning), Type::Bool);
            }
        }
        if li.ty.as_ref().is_some_and(Type::is_float) || ri.ty.as_ref().is_some_and(Type::is_float)
        {
            return self.float_binop(f, st, op, expr, (&li, l), (&ri, r));
        }
        self.check_operands(f, op, expr, (&li, l), (&ri, r));
        if is_comparison(op) {
            if li.ty.as_ref().is_some_and(Type::is_integer)
                && ri.ty.as_ref().is_some_and(Type::is_integer)
            {
                self.common_int_type(f, (&li, l), (&ri, r), &expr.span);
            }
            let (lc, rc) = (self.payload_enum_ctor(l), self.payload_enum_ctor(r));
            let meaning = match (&li.lin, &ri.lin) {
                (Some(a), Some(b)) if lc.is_some() || rc.is_some() => {
                    let has_args = [lc, rc]
                        .iter()
                        .any(|c| matches!(c, Some((_, _, Some(arg), _)) if !matches!(arg.kind, ExprKind::Unit)));
                    let side = |ctor: Option<(&str, &str, Option<&Expr>, &[Type])>,
                                lin: &LinExpr| {
                        let tag = ctor
                            .and_then(|(e, v, _, _)| self.enums.get(e).and_then(|m| m.get(v)))
                            .map_or_else(
                                || lin.clone(),
                                |v| LinExpr::constant(v.discriminant as i128),
                            );
                        let payload = if has_args {
                            crate::enum_eq::payload_var(lin)
                                .map_or(PayloadValue::Unknown, PayloadValue::Int)
                        } else {
                            PayloadValue::Unused
                        };
                        (tag, payload)
                    };
                    matches!(op, BinOp::Eq | BinOp::Ne).then(|| {
                        let (same, differ) = self.enum_equality(side(lc, a), side(rc, b));
                        if op == BinOp::Eq {
                            (same, differ)
                        } else {
                            (differ, same)
                        }
                    })
                }
                (Some(a), Some(b)) if li.ty == Some(Type::Bool) && ri.ty == Some(Type::Bool) => {
                    matches!(op, BinOp::Eq | BinOp::Ne).then(|| {
                        let ma = st.bool_meaning(a);
                        let mb = st.bool_meaning(b);
                        if crate::prove::same_meaning(&ma, &mb) {
                            let always = (Formula::True, Formula::False);
                            return if op == BinOp::Eq {
                                always
                            } else {
                                (always.1, always.0)
                            };
                        }
                        if formula_size(&ma.0) + formula_size(&mb.0) > 64 {
                            let same = Formula::eq(a.clone(), b.clone());
                            let differ = Formula::negation(same.clone());
                            if op == BinOp::Eq {
                                (same, differ)
                            } else {
                                (differ, same)
                            }
                        } else {
                            bool_equality(op, ma, mb)
                        }
                    })
                }
                (Some(a), Some(b)) => comparison(op, a.clone(), b.clone())
                    .map(|yes| (yes.clone(), Formula::negation(yes))),
                _ => self
                    .expr_to_formula(expr, st, &HashMap::new())
                    .map(|yes| (yes.clone(), Formula::negation(yes))),
            };
            return ExprInfo::with_lin(self.fresh_bool(st, meaning), Type::Bool);
        }
        if is_numeric_literal(l) && is_numeric_literal(r) {
            let operand = |i: &ExprInfo| i.lin.as_ref().and_then(LinExpr::as_const);
            if let Some(value) = operand(&li)
                .zip(operand(&ri))
                .and_then(|(a, b)| fold_literal(op, a, b))
            {
                st.proven_obligations += 1;
                return ExprInfo::with_lin(LinExpr::constant(value), Type::I64);
            }
        }
        let ty = if matches!(op, BinOp::Shl | BinOp::Shr) {
            li.ty.clone().filter(Type::is_integer).unwrap_or(Type::I64)
        } else {
            self.common_int_type(f, (&li, l), (&ri, r), &expr.span)
        };
        let (le, re) = (li.lin, ri.lin);
        let lin = match op {
            BinOp::Add => match (le, re) {
                (Some(a), Some(b)) => self.check_int_overflow(f, st, &ty, a.checked_add(&b), expr),
                _ => None,
            },
            BinOp::Sub => match (le, re) {
                (Some(a), Some(b)) => self.check_int_overflow(f, st, &ty, a.checked_sub(&b), expr),
                _ => None,
            },
            BinOp::Mul => match (le.map(|x| pinned(st, x)), re.map(|x| pinned(st, x))) {
                (Some(a), Some(b)) => {
                    if let Some(c) = a.as_const() {
                        self.check_int_overflow(f, st, &ty, b.checked_scale(c), expr)
                    } else if let Some(c) = b.as_const() {
                        self.check_int_overflow(f, st, &ty, a.checked_scale(c), expr)
                    } else {
                        Some(self.nonlinear_mul(f, st, &ty, a, b, expr))
                    }
                }
                _ => None,
            },
            BinOp::Div | BinOp::Mod => Some(self.div_mod(
                f,
                st,
                &ty,
                DivOperands { op, le, re },
                DivSyntax { expr, l, r },
            )),
            BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => {
                Some(self.bit_value(st, op, &ty, le, re))
            }
            BinOp::Shl | BinOp::Shr => {
                Some(self.shift_binop(f, st, &ty, ShiftSyntax { op, expr, r }, (le, re)))
            }
            _ => None,
        };
        ExprInfo {
            lin,
            ty: Some(ty),
            ..ExprInfo::none()
        }
    }

    pub(crate) fn is_nonneg(&self, st: &mut VerifyState, e: &LinExpr) -> bool {
        if e.constant >= 0
            && e.coeffs
                .iter()
                .all(|(v, c)| *c >= 0 && st.nonneg.contains(v))
        {
            return true;
        }
        if self
            .prove(
                &st.path_conds,
                &Formula::ge(e.clone(), LinExpr::constant(0)),
            )
            .is_err()
        {
            return false;
        }
        if let (0, 1, Some((v, 1))) = (e.constant, e.coeffs.len(), e.coeffs.iter().next()) {
            st.nonneg.insert(v.clone());
        }
        true
    }

    fn div_mod(
        &mut self,
        f: &FnDecl,
        st: &mut VerifyState,
        ty: &Type,
        operands: DivOperands,
        syntax: DivSyntax<'_>,
    ) -> LinExpr {
        let DivOperands { op, le, re } = operands;
        let DivSyntax { expr, l, r } = syntax;
        let (min, _) = bounds_of(ty);
        if let Some(ref denom) = re {
            let nz = Formula::ne(denom.clone(), LinExpr::constant(0));
            let safe_trap = if ty.is_unsigned_int() || denom.as_const().is_some_and(|c| c != -1) {
                nz
            } else if let Some(ref num) = le {
                Formula::And(vec![
                    nz,
                    Formula::Or(vec![
                        Formula::ne(denom.clone(), LinExpr::constant(-1)),
                        Formula::gt(num.clone(), LinExpr::constant(min)),
                    ]),
                ])
            } else {
                Formula::And(vec![nz, Formula::ne(denom.clone(), LinExpr::constant(-1))])
            };
            let min_name = if *ty == Type::I64 {
                "INT64_MIN".to_string()
            } else {
                format!("{}::MIN", ty.display())
            };
            let (msg, violated, hint) = if ty.is_unsigned_int() {
                (
                    format!("division/modulo by zero possible for `{}`", r.to_source()),
                    format!("{} != 0", r.to_source()),
                    format!(
                        "add precondition `req {} > 0` or guard `{} != 0`",
                        r.to_source(),
                        r.to_source()
                    ),
                )
            } else {
                (
                    format!(
                        "division/modulo trap possible (divisor == 0 or {} / -1) for `{}`",
                        min_name,
                        r.to_source()
                    ),
                    format!(
                        "{} != 0 && !({} == {} && {} == -1)",
                        r.to_source(),
                        l.to_source(),
                        min_name,
                        r.to_source()
                    ),
                    format!(
                        "add precondition `req {} > 0` or guard `{} != 0` and avoid `{} / -1`",
                        r.to_source(),
                        r.to_source(),
                        min_name
                    ),
                )
            };
            if self.check_executable(
                crate::hir_view::CheckAt::Arithmetic,
                f,
                st,
                &safe_trap,
                Obligation {
                    code: "E_DIV_BY_ZERO",
                    msg: &msg,
                    violated: Some(violated),
                    span: &expr.span,
                    hint: &hint,
                },
            ) {
                st.eliminated_div_checks += 1;
            }
        } else if !self.defer_check(crate::hir_view::CheckAt::Arithmetic, &expr.span) {
            self.emit_fn_diag(
                f,
                "E_DIV_BY_ZERO",
                &expr.span,
                format!("cannot prove non-linear divisor `{}` != 0", r.to_source()),
                Some(format!("{} != 0", r.to_source())),
                "guard divisor with explicit `if d > 0`".to_string(),
            );
        }
        let (Some(num), Some(denom)) = (le, re) else {
            return LinExpr::var(self.fresh_op(st, "div", ty, None));
        };
        self.quotient_value(st, ty, op, num, denom)
    }

    fn float_cast_error(
        &mut self,
        owner: crate::Owner<'_>,
        expr: &Expr,
        cause: crate::DiagCause,
        message: String,
        hint: &str,
    ) {
        let index = self.diagnostics.len();
        self.emit_diag_structured(crate::Report {
            code: "E_CAST_RANGE",
            cause,
            owner,
            span: &expr.span,
            message,
            violated_contract: Some(expr.to_source()),
            counterexample: None,
            known: Vec::new(),
            missing: None,
            hint: hint.into(),
        });
        if let Some(diagnostic) = self.diagnostics.get_mut(index) {
            diagnostic.repair_hint = hint.into();
            diagnostic.fix_hint = Some(hint.into());
        }
    }

    pub(crate) fn invalid_float_cast(
        &mut self,
        owner: crate::Owner<'_>,
        expr: &Expr,
        value: f64,
        to: &Type,
    ) {
        self.float_cast_error(
            owner,
            expr,
            crate::DiagCause::RealCounterexample,
            format!(
                "float `{value}` cannot be converted to `{}` without saturation or NaN conversion",
                to.display()
            ),
            "use a finite value whose integer part fits the target type",
        );
    }

    pub(crate) fn verify_cast(
        &mut self,
        f: &FnDecl,
        st: &mut VerifyState,
        inner: &Expr,
        to: &Type,
        expr: &Expr,
    ) -> ExprInfo {
        let info = self.with_child(0, |cx| cx.verify_expr_info(f, inner, st));
        let from = info.ty.clone();
        let from_int = from.as_ref().is_some_and(Type::is_integer);
        let from_float = from.as_ref().is_some_and(Type::is_float);
        let from_bool = from == Some(Type::Bool);
        if let Some(width) = Width::of(to).filter(|_| from_int || from_float) {
            let mut result = ExprInfo::with_ty(to.clone());
            if from_float {
                result.float_value = info.float_value.as_ref().and_then(|v| v.cast(to));
                return result;
            }
            if let Some(bounds) = info
                .lin
                .as_ref()
                .and_then(|lin| extract_lin_bounds(&st.path_conds, lin))
            {
                let Some(range) = FloatInterval::from_integers(bounds, width) else {
                    return result;
                };
                if bounds.0 == bounds.1 {
                    result.float_value = Some(FloatValue::Constant(range.lo, width));
                    return result;
                }
                let value = ExactIntFloat::capture(st, &info, width)
                    .or_else(|| self.float_value(expr, st, &HashMap::new()))
                    .unwrap_or_else(|| FloatValue::Symbol(st.fresh("float"), Some(width)));
                if matches!(value, FloatValue::Symbol(..)) {
                    range.assume(st, &value);
                }
                result.float_value = Some(value);
            }
            return result;
        }
        if let Some(origin) = ExactIntFloat::recover(st, info.float_value.as_ref(), to) {
            st.proven_obligations += 1;
            return ExprInfo::with_lin(origin.source, to.clone());
        }
        if to.is_integer() && (from_int || from_float || from_bool) {
            let widens = from.as_ref().is_some_and(|s| s.can_widen_to(to));
            let lin = if from_float {
                let value = info.float_value.as_ref();
                if let Some(FloatValue::Constant(v, _)) =
                    value.and_then(|v| v.widen_to(Width::Double))
                {
                    if let Some(n) = checked_float_integer(v, to) {
                        st.proven_obligations += 1;
                        return ExprInfo::with_lin(LinExpr::constant(n), to.clone());
                    }
                    self.invalid_float_cast(
                        crate::Owner {
                            function: &f.name,
                            crate_hint: &f.crate_name,
                        },
                        expr,
                        v,
                        to,
                    );
                } else {
                    let bounds = value
                        .and_then(|v| self.float_interval(st, v, Width::Double))
                        .and_then(|range| range.truncated(to));
                    let goal = value.and_then(|v| float_integer_range(v, to));
                    if bounds.is_some()
                        || goal.is_some_and(|g| {
                            self.prove_at(&st.path_conds, &g, expr.span, "E_CAST_RANGE")
                                .is_ok()
                        })
                    {
                        st.proven_obligations += 1;
                        if let Some((lo, hi)) = bounds {
                            let result = st.fresh("cast");
                            self.assume_range_for_type(st, to, &result);
                            let cast = LinExpr::var(result);
                            st.path_conds
                                .push(Formula::ge(cast.clone(), LinExpr::constant(lo)));
                            st.path_conds
                                .push(Formula::le(cast.clone(), LinExpr::constant(hi)));
                            return ExprInfo::with_lin(cast, to.clone());
                        }
                    } else {
                        let index = self.diagnostics.len();
                        self.float_cast_error(
                            crate::Owner {
                                function: &f.name,
                                crate_hint: &f.crate_name,
                            },
                            expr,
                            crate::DiagCause::Semantic,
                            format!(
                                "cannot prove `{}` is finite and its integer part fits `{}`",
                                inner.to_source(),
                                to.display()
                            ),
                            "guard both bounds with ordered float comparisons",
                        );
                        if let Some(witness) = self.float_witness(f, st, FloatCheck::Cast(expr)) {
                            if let Some(d) = self.diagnostics.get_mut(index) {
                                d.cause = crate::DiagCause::RealCounterexample;
                                d.message = witness.message(std::mem::take(&mut d.message));
                                d.counterexample = Some(witness.values);
                                d.known = witness.known;
                            }
                        }
                    }
                }
                None
            } else {
                if from_int && !widens {
                    self.prove_range(
                        f,
                        st,
                        &info,
                        Narrowing {
                            ty: to,
                            expr: inner,
                            span: &expr.span,
                            code: "E_CAST_RANGE",
                        },
                    );
                }
                info.lin
            };
            let lin = lin.unwrap_or_else(|| {
                let r = st.fresh("cast");
                let range = if from_bool { &Type::Bool } else { to };
                self.assume_range_for_type(st, range, &r);
                LinExpr::var(r)
            });
            return ExprInfo::with_lin(lin, to.clone());
        }
        self.type_mismatch(
            f,
            &expr.span,
            format!(
                "unsupported cast of `{}` from `{}` to `{}`",
                inner.to_source(),
                from.map_or_else(|| "unknown".to_string(), |t| t.display()),
                to.display()
            ),
        );
        let r = st.fresh("cast");
        self.assume_range_for_type(st, to, &r);
        ExprInfo::with_lin(LinExpr::var(r), to.clone())
    }

    fn single_var(lin: &LinExpr) -> Option<&String> {
        match lin.coeffs.iter().next() {
            Some((name, 1)) if lin.coeffs.len() == 1 && lin.constant == 0 => Some(name),
            _ => None,
        }
    }

    pub(crate) fn is_float_expr(
        &self,
        e: &Expr,
        st: &VerifyState,
        subst: &HashMap<String, LinExpr>,
    ) -> bool {
        match &e.kind {
            ExprKind::Float(_) => true,
            ExprKind::Cast(_, t) => t.is_float(),
            ExprKind::UnOp(UnOp::Neg, x) => self.is_float_expr(x, st, subst),
            ExprKind::BinOp(op, l, r) => {
                !is_comparison(*op)
                    && (self.is_float_expr(l, st, subst) || self.is_float_expr(r, st, subst))
            }
            ExprKind::Var(_) | ExprKind::FieldAccess(..) => {
                let Some(key) = field_path(e) else {
                    return false;
                };
                match subst.get(&key) {
                    Some(lin) => Self::single_var(lin).is_some_and(|v| st.floats.contains_key(v)),
                    None if st.var_types.contains_key(&key)
                        || st.ssa_map.contains_key(&key)
                        || key.contains('.') =>
                    {
                        self.resolve_ssa_key_type(st, &key)
                            .is_some_and(|t| t.is_float())
                    }
                    None => self
                        .const_types
                        .get(&self.const_slot(&st.crate_name, &key))
                        .is_some_and(Type::is_float),
                }
            }
            _ => false,
        }
    }
}

#[derive(Clone, Copy)]
enum Sample {
    Float(f64, Option<Width>),
    Int(i128),
    Bool(bool),
}

type Samples = HashMap<String, Sample>;

fn sample_compare<T: PartialOrd>(op: BinOp, a: T, b: T) -> Option<Sample> {
    Some(Sample::Bool(match op {
        BinOp::Eq => a == b,
        BinOp::Ne => a != b,
        BinOp::Lt => a < b,
        BinOp::Gt => a > b,
        BinOp::Le => a <= b,
        BinOp::Ge => a >= b,
        _ => return None,
    }))
}

impl Sample {
    fn width(self) -> Option<Width> {
        match self {
            Self::Float(_, width) => width,
            _ => None,
        }
    }

    fn real(self, width: Width) -> Option<f64> {
        Some(match (self, width) {
            (Self::Float(x, _), Width::Single) => f64::from(x as f32),
            (Self::Float(x, _), Width::Double) => x,
            (Self::Int(n), Width::Single) => f64::from(n as f32),
            (Self::Int(n), Width::Double) => n as f64,
            _ => return None,
        })
    }

    fn cast(self, to: &Type) -> Option<Self> {
        if let Some(width) = Width::of(to) {
            return Some(Self::Float(self.real(width)?, Some(width)));
        }
        match self {
            Self::Float(x, _) => checked_float_integer(x, to).map(Self::Int),
            Self::Int(n) if to.is_integer() && within(n, to) => Some(self),
            Self::Bool(_) if *to == Type::Bool => Some(self),
            _ => None,
        }
    }

    fn eval(e: &Expr, vars: &Samples, depth: usize) -> Option<Self> {
        if depth > 48 {
            return None;
        }
        let eval = |v| Self::eval(v, vars, depth + 1);
        match &e.kind {
            ExprKind::Int(n) => Some(Self::Int(i128::from(*n))),
            ExprKind::SpecInt(BoundLit(n)) => Some(Self::Int(*n)),
            ExprKind::Float(bits) => Some(Self::Float(f64::from_bits(*bits), None)),
            ExprKind::Bool(b) => Some(Self::Bool(*b)),
            ExprKind::Var(name) => vars.get(name).copied(),
            ExprKind::UnOp(UnOp::Neg, x) => match eval(x)? {
                Self::Int(n) => Some(Self::Int(n.checked_neg()?)),
                Self::Float(x, w) => Some(Self::Float(-x, w)),
                _ => None,
            },
            ExprKind::UnOp(UnOp::Not, x) => Some(Self::Bool(!eval(x)?.truth()?)),
            ExprKind::Cast(x, to) => eval(x)?.cast(to),
            ExprKind::BinOp(BinOp::And, a, b) => {
                Some(Self::Bool(eval(a)?.truth()? && eval(b)?.truth()?))
            }
            ExprKind::BinOp(BinOp::Or, a, b) => {
                Some(Self::Bool(eval(a)?.truth()? || eval(b)?.truth()?))
            }
            ExprKind::BinOp(op, l, r) => {
                let (a, b) = (eval(l)?, eval(r)?);
                match (a, b) {
                    (Self::Int(x), Self::Int(y)) => sample_compare(*op, x, y),
                    (Self::Bool(x), Self::Bool(y)) => sample_compare(*op, x, y),
                    _ => {
                        let width = a.width().max(b.width());
                        let w = width.unwrap_or(Width::Double);
                        let (x, y) = (a.real(w)?, b.real(w)?);
                        if is_comparison(*op) {
                            sample_compare(*op, x, y)
                        } else {
                            Some(Self::Float(float_operation(*op, x, y, w)?, width))
                        }
                    }
                }
            }
            _ => None,
        }
    }

    fn truth(self) -> Option<bool> {
        if let Self::Bool(b) = self {
            Some(b)
        } else {
            None
        }
    }

    fn violation(predicate: &Expr, vars: &Samples, constant: bool) -> Option<FloatWitness> {
        if Self::eval(predicate, vars, 0)?.truth()? {
            return None;
        }
        let mut witness = FloatWitness::default();
        if let ExprKind::BinOp(op, left, right) = &predicate.kind {
            if is_comparison(*op) && !matches!(op, BinOp::And | BinOp::Or) {
                let a = Self::eval(left, vars, 0)?;
                let b = Self::eval(right, vars, 0)?;
                if matches!(a, Self::Float(..)) || matches!(b, Self::Float(..)) {
                    let w = a.width().max(b.width()).unwrap_or(Width::Double);
                    for (name, sample) in [("lhs", a), ("rhs", b)] {
                        let value = sample.real(w)?;
                        if constant {
                            witness.float(name.into(), value, w == Width::Single);
                        } else {
                            witness.describe(name, value, w == Width::Single);
                        }
                    }
                }
            }
        }
        Some(witness)
    }
}

#[derive(Clone, Copy)]
pub(crate) enum FloatCheck<'a> {
    Cast(&'a Expr),
    Post(&'a Expr, Span),
    Assert(&'a Expr, Span),
}

impl FloatCheck<'_> {
    fn failure(self, f: &FnDecl, inputs: &Samples) -> Option<FloatWitness> {
        if !f
            .requires
            .iter()
            .all(|e| Sample::eval(e, inputs, 0).and_then(Sample::truth) == Some(true))
        {
            return None;
        }
        let mut vars = inputs.clone();
        let mut pending: Vec<_> = f.body.iter().rev().collect();
        let mut at = f.span;
        let mut result = None;
        for _ in 0..128 {
            let Some(stmt) = pending.pop() else {
                break;
            };
            let value = match &stmt.kind {
                StmtKind::Let { value, .. }
                | StmtKind::Assign { value, .. }
                | StmtKind::Return(value)
                | StmtKind::Expr(value) => value,
                StmtKind::If {
                    cond,
                    then_body,
                    else_body,
                } => {
                    let branch = if Sample::eval(cond, &vars, 0)?.truth()? {
                        then_body
                    } else {
                        else_body
                    };
                    pending.extend(branch.iter().rev());
                    continue;
                }
                _ => return None,
            };
            if let Self::Cast(target) = self {
                if target.span == value.span {
                    let ExprKind::Cast(inner, to) = &value.kind else {
                        return None;
                    };
                    let Sample::Float(v, _) = Sample::eval(inner, &vars, 0)? else {
                        return None;
                    };
                    return (to.is_integer() && checked_float_integer(v, to).is_none())
                        .then(FloatWitness::default);
                }
            }
            match &stmt.kind {
                StmtKind::Let {
                    name,
                    ty,
                    refinement: None,
                    ..
                } => {
                    if vars.contains_key(name) {
                        return None;
                    }
                    let v = Sample::eval(value, &vars, 0)?;
                    vars.insert(
                        name.clone(),
                        if *ty == Type::Infer { v } else { v.cast(ty)? },
                    );
                }
                StmtKind::Expr(Expr {
                    kind: ExprKind::Call { callee, args, .. },
                    ..
                }) if callee == "assert" => {
                    let [arg] = args.as_slice() else {
                        return None;
                    };
                    if let Self::Assert(predicate, span) = self {
                        if span == value.span || span == stmt.span {
                            return Sample::violation(predicate, &vars, inputs.is_empty());
                        }
                    }
                    if !Sample::eval(arg, &vars, 0)?.truth()? {
                        return None;
                    }
                }
                StmtKind::Return(_) => {
                    at = stmt.span;
                    result = Some(Sample::eval(value, &vars, 0)?.cast(&f.ret_ty)?);
                    pending.clear();
                    break;
                }
                _ => return None,
            }
        }
        let Self::Post(predicate, span) = self else {
            return None;
        };
        if at != span || !pending.is_empty() {
            return None;
        }
        let mut post = inputs.clone();
        if let Some(v) = result {
            post.insert("ret".into(), v);
        } else if f.ret_ty != Type::Unit {
            return None;
        }
        Sample::violation(predicate, &post, inputs.is_empty())
    }
}

impl UnitCx<'_, '_> {
    fn float_samples(&self, st: &VerifyState, p: &Param) -> Option<Vec<Sample>> {
        if p.ownership == Ownership::Inout {
            return None;
        }
        if let Some(width) = Width::of(&p.ty) {
            if p.refinement.is_some() {
                return None;
            }
            let mut samples = Vec::new();
            let value = FloatValue::Symbol(p.name.clone(), Some(width));
            if let Some(FloatInterval { lo, hi }) = self.float_interval(st, &value, width) {
                samples.extend([hi, lo, lo * 0.5 + hi * 0.5]);
            }
            samples.extend([
                0.0,
                1.0,
                -1.0,
                f64::NAN,
                f64::INFINITY,
                f64::NEG_INFINITY,
                9007199254740993_i128 as f64,
            ]);
            return samples
                .into_iter()
                .map(|v| Sample::Float(v, None).cast(&p.ty))
                .collect();
        }
        if p.ty == Type::Bool && p.refinement.is_none() {
            return Some(vec![Sample::Bool(false), Sample::Bool(true)]);
        }
        let (mut lo, mut hi) = p.ty.int_bounds()?;
        if let Some(pred) = &p.refinement {
            let range = pred.range_spec()?;
            lo = lo.max(range.lower.pattern_integer()?);
            hi = hi.min(
                range
                    .upper
                    .pattern_integer()?
                    .checked_sub(i128::from(!range.upper_closed))?,
            );
        }
        if let Some((a, b)) = extract_lin_bounds(&st.path_conds, &LinExpr::var(&p.name)) {
            lo = lo.max(a);
            hi = hi.min(b);
        }
        Some(
            [
                9007199254740993,
                -9007199254740993,
                hi,
                lo,
                0,
                1,
                -1,
                (lo + hi) / 2,
            ]
            .into_iter()
            .filter(|v| (lo..=hi).contains(v))
            .map(Sample::Int)
            .collect(),
        )
    }

    pub(crate) fn float_witness(
        &self,
        f: &FnDecl,
        st: &VerifyState,
        check: FloatCheck<'_>,
    ) -> Option<FloatWitness> {
        if f.params.len() > 6
            || self.discovery.in_trial()
            || is_closure_body_name(&f.name)
            || is_static_instance_name(&f.name)
        {
            return None;
        }
        let choices = f
            .params
            .iter()
            .map(|p| self.float_samples(st, p))
            .collect::<Option<Vec<_>>>()?;
        let count = choices.iter().map(Vec::len).product::<usize>().min(512);
        let mut inputs = Samples::new();
        for mut n in 0..count {
            for (p, values) in f.params.iter().zip(&choices) {
                inputs.insert(p.name.clone(), values[n % values.len()]);
                n /= values.len();
            }
            if let Some(mut witness) = check.failure(f, &inputs) {
                for p in &f.params {
                    let name = p.name.clone();
                    let value = inputs[&name];
                    match value {
                        Sample::Float(value, width) => {
                            witness.float(name, value, width == Some(Width::Single))
                        }
                        Sample::Int(n) => {
                            witness.values.insert(name, n);
                        }
                        Sample::Bool(b) => {
                            witness.values.insert(name, i128::from(b));
                        }
                    }
                }
                return Some(witness);
            }
        }
        None
    }
}

impl UnitCx<'_, '_> {
    pub(crate) fn confirm_cast_postcondition(
        &mut self,
        f: &FnDecl,
        st: &VerifyState,
        span: &Span,
    ) -> Option<()> {
        let d = self.diagnostics.last()?;
        if d.code != "E_POSTCOND_FAIL"
            || d.counterexample.is_some()
            || d.span != *span
            || !f.ret_ty.is_integer()
        {
            return None;
        }
        let word_hir::HirStmtKind::Return(value) = self.facts.stmt(&self.facts.path)? else {
            return None;
        };
        if !matches!(&value.kind,word_hir::HirExprKind::Cast(inner,_) if matches!(inner.ty,word_hir::HirTy::F64|word_hir::HirTy::F32))
        {
            return None;
        }
        let contract = d.violated_contract.as_ref()?;
        let ens = f
            .ensures
            .iter()
            .find(|e| format!("ens {}", e.to_source()) == *contract)?;
        let w = self.float_witness(f, st, FloatCheck::Post(ens, *span))?;
        let d = self.diagnostics.last_mut()?;
        d.cause = crate::DiagCause::RealCounterexample;
        d.message = w.message(format!(
            "IEEE 754 evaluation violates `{}`",
            ens.to_source()
        ));
        d.counterexample = Some(w.values);
        d.known.extend(w.known);
        d.repair_hint = "check the conversion precision and the input range".into();
        d.fix_hint = Some(d.repair_hint.clone());
        Some(())
    }

    pub(crate) fn check_float_obligation(
        &mut self,
        f: &FnDecl,
        st: &mut VerifyState,
        goal: &Formula,
        obligation: &Obligation<'_>,
        predicate: &Expr,
    ) -> Option<()> {
        let vars = goal.vars();
        let symbolic = vars.iter().any(|v| v.starts_with(FLOAT_ATOM));
        if symbolic && obligation.code == "E_ASSERT_FAIL" {
            for var in &vars {
                if let Some(key) = var
                    .strip_prefix(FLOAT_ATOM)
                    .and_then(|s| s.strip_prefix("nan:"))
                {
                    if let Some(value) = st.floats.get(key).cloned() {
                        self.assume_joined_float(st, &value);
                    }
                }
            }
        }
        if symbolic && obligation.code == "E_POSTCOND_FAIL" {
            self.bound_float_postcondition(st, predicate);
        }
        if (self.sourcemap.is_none() && !f.params.is_empty()) || self.discovery.in_trial() {
            return None;
        }
        if !symbolic {
            let ExprKind::BinOp(_, a, b) = &predicate.kind else {
                return None;
            };
            let subst = HashMap::new();
            if !self.is_float_expr(a, st, &subst) && !self.is_float_expr(b, st, &subst) {
                return None;
            }
        }
        let contract = obligation.violated.as_ref()?;
        if self.diagnostics.iter().any(|d| {
            d.span == *obligation.span
                && d.code == obligation.code
                && d.violated_contract.as_ref() == Some(contract)
                && d.cause == crate::DiagCause::RealCounterexample
                && d.counterexample.is_some()
        }) {
            return Some(());
        }
        if self.prove_internal(&st.path_conds, goal).is_ok() {
            return None;
        }
        let check = match obligation.code {
            "E_ASSERT_FAIL" => FloatCheck::Assert(predicate, *obligation.span),
            "E_POSTCOND_FAIL" => FloatCheck::Post(predicate, *obligation.span),
            _ => return None,
        };
        let w = self.float_witness(f, st, check)?;
        self.emit_diag_structured(crate::Report {
            owner: crate::Owner {
                function: &f.name,
                crate_hint: &f.crate_name,
            },
            code: obligation.code,
            cause: crate::DiagCause::RealCounterexample,
            span: obligation.span,
            message: w.message(format!("IEEE 754 evaluation violates `{contract}`")),
            violated_contract: Some(contract.clone()),
            counterexample: Some(w.values),
            known: w.known,
            missing: None,
            hint: "check the expression and its input bounds".into(),
        });
        Some(())
    }
}

#[cfg(test)]
mod interval_tests {
    use crate::tests_wave314::{passes, verify};

    fn rejects(src: &str) {
        let d = verify(src).diagnostics;
        assert!(
            d.iter().any(|d| matches!(
                d.code,
                "E_CAST_RANGE" | "E_POSTCOND_FAIL" | "E_POSTCOND_UNPROVEN"
            )),
            "{src} {d:?}"
        );
    }

    #[test]
    fn binary_float_intervals() {
        for (op, lo, hi) in [("+", 0, 510), ("-", -255, 255), ("*", 0, 65025)] {
            let src=format!("fn f(a:f64,b:f64)->i64 req 0.0<=a && a<=255.0 && 0.0<=b && b<=255.0 ens {lo}<=ret && ret<={hi} {{ ret (a {op} b) as i64; }}");
            passes(&src);
            rejects(&src.replace(&format!("ret<={hi}"), &format!("ret<={}", hi - 1)));
            rejects(&src.replace(" && b<=255.0", ""));
        }
    }

    #[test]
    fn ordered_guard_after_return() {
        let src="fn f(x:f64)->i64 ens 0<=ret && ret<=100 { if x<0.0 || x>1.0 || x!=x {ret 0;} ret (x*100.0) as i64; }";
        passes(src);
        rejects(&src.replace(" || x!=x", ""));
        rejects(&src.replace("x>1.0 || ", ""));
    }

    #[test]
    fn affine_float_endpoints() {
        let src="fn f(x:f64)->i64 req 0.0<=x && x<=100.0 ens 32<=ret && ret<=212 {ret (x*1.8+32.0) as i64;}";
        passes(src);
        rejects(&src.replace("32<=", "33<="));
        rejects(&src.replace("<=212", "<=211"));
    }

    #[test]
    fn exact_integer_float_round_trip() {
        let src="fn f(n:i64)->i64 req -9007199254740992<=n && n<=9007199254740992 ens ret==n {ret (n as f64) as i64;}";
        passes(src);
        passes(&src.replace("9007199254740992", "1000000"));
        rejects(&src.replace("9007199254740992", "9007199254740993"));
        rejects(&src.replace("f64", "f32"));
    }
}
