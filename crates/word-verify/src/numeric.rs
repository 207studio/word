use crate::smt_bridge::Obligation;
use std::collections::HashMap;
use word_ast::ast::*;
use word_ir::layout::is_numeric_literal;
use crate::confirm::Term;
use word_smt::{Formula, LinExpr};

use crate::enum_eq::PayloadValue;
use crate::smt_bridge::{bool_equality, comparison, formula_size};
use crate::interval::extract_lin_bounds;
use crate::state::{ConstVal, ExprInfo, VerifyState};
use crate::summary::field_path;
use crate::Verifier;

pub(crate) const FLOAT_ATOM: &str = "?cmp:";

fn is_comparison(op: BinOp) -> bool {
    matches!(
        op,
        BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::And | BinOp::Or
    )
}

fn is_arithmetic(op: BinOp) -> bool {
    matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div)
}

fn fold_literal(op: BinOp, a: i128, b: i128) -> Option<i128> {
    let (a, b) = (i64::try_from(a).ok()?, i64::try_from(b).ok()?);
    let shift = u32::try_from(b).ok().filter(|k| *k < i64::BITS);
    let value = match op {
        BinOp::Add => a.checked_add(b)?,
        BinOp::Sub => a.checked_sub(b)?,
        BinOp::Mul => a.checked_mul(b)?,
        BinOp::Div => a.checked_div(b)?,
        BinOp::Mod => a.checked_rem(b)?,
        BinOp::BitAnd => a & b,
        BinOp::BitOr => a | b,
        BinOp::BitXor => a ^ b,
        BinOp::Shr => ((a as u64) >> shift?) as i64,
        BinOp::Shl => {
            let k = shift?;
            let shifted = a.wrapping_shl(k);
            (shifted >> k == a).then_some(shifted)?
        }
        _ => return None,
    };
    Some(i128::from(value))
}

pub(crate) fn fold_builtin(callee: &str, a: i128, b: i128, ty: &Type) -> Option<i128> {
    let (lo, hi) = bounds_of(ty);
    let wrapped = |v: Option<i128>| Some((v? - lo).rem_euclid(hi - lo + 1) + lo);
    match callee {
        "min" => Some(a.min(b)),
        "max" => Some(a.max(b)),
        "sat_sub" => Some((a - b).max(0)).filter(|v| *v <= hi),
        "wrapping_add" => wrapped(a.checked_add(b)),
        "wrapping_sub" => wrapped(a.checked_sub(b)),
        "wrapping_mul" => wrapped(a.checked_mul(b)),
        _ => None,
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

fn define_bit_term(st: &VerifyState, ssa: &str, op: BinOp, operands: (&Option<LinExpr>, &Option<LinExpr>), ty: &Type) {
    if let (Some(lhs), Some(rhs)) = operands {
        st.define(ssa, Term::Binary { op, lhs: lhs.clone(), rhs: rhs.clone(), ty: ty.clone() });
    }
}

fn bounds_of(ty: &Type) -> (i128, i128) {
    ty.int_bounds().unwrap_or((i64::MIN as i128, i64::MAX as i128))
}

/// Replaces a term the path conditions fix to one value, so `let k = 8; n * k` stays linear.
fn pinned(st: &VerifyState, value: LinExpr) -> LinExpr {
    if value.as_const().is_some() {
        return value;
    }
    match extract_lin_bounds(&st.path_conds, &value) {
        Some((lo, hi)) if lo == hi => LinExpr::constant(lo),
        _ => value,
    }
}

fn isqrt(n: i128) -> i128 {
    let (mut lo, mut hi) = (0i128, 1i128 << 63);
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

impl<'a> Verifier<'a> {
    pub(crate) fn type_mismatch(&mut self, f: &FnDecl, span: &Span, message: String) {
        self.emit_fn_diag(
            f,
            "E_TYPE_MISMATCH",
            span,
            message,
            None,
            "convert explicitly with `as` so both sides have the same type".to_string(),
        );
    }

    fn prove_range(
        &mut self,
        f: &FnDecl,
        st: &mut VerifyState,
        lin: Option<&LinExpr>,
        narrowing: Narrowing<'_>,
    ) {
        let Narrowing { ty, expr, span, code } = narrowing;
        let (lo, hi) = bounds_of(ty);
        let src = expr.to_source();
        let name = ty.display();
        let violated = format!("{} <= {} && {} <= {}", lo, src, src, hi);
        let Some(lin) = lin else {
            self.emit_fn_diag(
                f,
                code,
                span,
                format!("cannot prove non-linear expression `{}` fits in `{}` [{}, {}]", src, name, lo, hi),
                Some(violated),
                format!("bind a proven `{}` value before converting `{}`", name, src),
            );
            return;
        };
        if lin.as_const().is_some_and(|c| c >= lo && c <= hi) {
            st.proven_obligations += 1;
            return;
        }
        let goal = Formula::And(vec![
            Formula::ge(lin.clone(), LinExpr::constant(lo)),
            Formula::le(lin.clone(), LinExpr::constant(hi)),
        ]);
        self.check_obligation(
            f,
            st,
            &goal,
            Obligation {
                code,
                msg: &format!("narrowing `{}` to `{}` requires proof of `{} <= val && val <= {}`", src, name, lo, hi),
                violated: Some(violated),
                span,
                hint: &format!("guard `{} <= {1} && {1} <= {2}` via `req`/`if`", lo, src, hi),
            },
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
        let src = info.ty.as_ref();
        let payload_as_number = target.is_numeric()
            && matches!(src, Some(Type::Enum(n)) if self.enums.get(n).is_some_and(|v| v.values().any(|d| d.payload.is_some())));
        if payload_as_number
            || self.known_type(f, info, expr)
                .is_some_and(|v| *target != Type::Infer && !self.assignable_in_crate(&f.crate_name, target, &v))
        {
            let message = match src {
                Some(Type::Unit) => format!("`{}` has no value", expr.to_source()),
                _ => format!("`{}` cannot be used as `{}`", expr.to_source(), target.display()),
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
                format!("array `{}` is not a `{}`; take a slice with `slice.from_array`", expr.to_source(), target.display()),
            );
            return;
        }
        if let (Type::Array(..) | Type::Slice(_), Some(value @ (Type::Array(..) | Type::Slice(_)))) = (target, src) {
            if let Some((a, b)) = element_conflict(target, value) {
                self.type_mismatch(
                    f,
                    span,
                    format!("`{}` has element type `{}`, expected `{}`", expr.to_source(), b.display(), a.display()),
                );
            }
            return;
        }
        let base = |n: &str| n.rsplit("::").next().unwrap_or(n).to_string();
        let wrong_nominal = match (target, src) {
            (Type::Struct(a) | Type::Enum(a), Some(Type::Struct(b) | Type::Enum(b))) => base(a) != base(b),
            (Type::Struct(_) | Type::Enum(_) | Type::Resource { .. } | Type::Unit | Type::Infer, _) => false,
            (_, Some(s @ (Type::Struct(_) | Type::Enum(_)))) => self.drop_info.is_move_only(s),
            _ => false,
        };
        if wrong_nominal {
            self.type_mismatch(
                f,
                span,
                format!("`{}` cannot be used as `{}`", expr.to_source(), target.display()),
            );
            return;
        }
        let src_is_float = src.is_some_and(Type::is_float);
        if target.is_float() {
            let ok = src.is_some_and(|s| s.is_float() && (s.can_widen_to(target) || is_numeric_literal(expr)));
            if !ok {
                self.type_mismatch(
                    f,
                    span,
                    format!("`{}` cannot be used as `{}` without `as`", expr.to_source(), target.display()),
                );
            }
            return;
        }
        if src_is_float {
            if !matches!(target, Type::Unit | Type::Infer) {
                self.type_mismatch(
                    f,
                    span,
                    format!("float `{}` cannot be used as `{}` without `as`", expr.to_source(), target.display()),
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
                self.prove_range(f, st, info.lin.as_ref(), Narrowing { ty: target, expr, span, code: "E_INT_OVERFLOW" });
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
                format!("`{}` cannot be used as `{}`", expr.to_source(), target.display()),
            );
            return;
        }
        self.prove_range(f, st, info.lin.as_ref(), Narrowing { ty: target, expr, span, code: "E_INT_OVERFLOW" });
    }

    pub(crate) fn check_element(&mut self, f: &FnDecl, st: &mut VerifyState, target: &Type, info: &ExprInfo, expr: &Expr) {
        let leaves: Vec<&Expr> = match (&expr.kind, target) {
            (ExprKind::ArrayLit(leaves), Type::Array(..)) => leaves.iter().collect(),
            (ExprKind::ArrayRepeat(leaf, _) | ExprKind::ArrayRepeatConst(leaf, _), Type::Array(..)) => vec![&**leaf],
            _ => return self.check_flow(f, st, target, info, expr, &expr.span),
        };
        let Type::Array(elem, _) = target else { return };
        for leaf in leaves {
            if is_numeric_literal(leaf) {
                let value = self.verify_expr_info(f, leaf, st);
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
        let Type::Array(elem, declared) = expected else {
            return self.verify_expr_info(f, expr, st);
        };
        let (values, len): (Vec<&Expr>, usize) = match &expr.kind {
            ExprKind::ArrayLit(es) => (es.iter().collect(), es.len()),
            ExprKind::ArrayRepeat(v, n) => (vec![&**v], *n),
            ExprKind::ArrayRepeatConst(v, c) => match self.const_value(&f.crate_name, c) {
                Some(ConstVal::Int(n)) if (0..=crate::MAX_SLICE_LEN).contains(&n) => (vec![&**v], n as usize),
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
        for v in values {
            let mut info = self.verify_value(f, v, elem, st);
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
        }
        ExprInfo {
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
            ("64-bit signed integer".to_string(), format!("INT64_MIN <= {} <= INT64_MAX", expr.to_source()))
        } else {
            (format!("`{}` integer", ty.display()), format!("{} <= {} <= {}", lo, expr.to_source(), hi))
        };
        let Some(e) = res else {
            self.emit_fn_diag(
                f,
                "E_INT_OVERFLOW",
                &expr.span,
                format!("{} overflow in `{}` (exceeds i128 linear range)", label, expr.to_source()),
                Some(range),
                "add range preconditions or use `wrapping_add`/`wrapping_sub`/`wrapping_mul`".to_string(),
            );
            return None;
        };
        if e.as_const().is_some_and(|c| c >= lo && c <= hi) {
            st.proven_obligations += 1;
            return Some(e);
        }
        let goal = Formula::And(vec![
            Formula::ge(e.clone(), LinExpr::constant(lo)),
            Formula::le(e.clone(), LinExpr::constant(hi)),
        ]);
        self.check_obligation(
            f,
            st,
            &goal,
            Obligation {
                code: "E_INT_OVERFLOW",
                msg: &format!("{} overflow possible in `{}`", label, expr.to_source()),
                violated: Some(range),
                span: &expr.span,
                hint: "constrain operands via `req`/`inv` or use explicit `wrapping_add`/`wrapping_sub`/`wrapping_mul`",
            },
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
        let legacy = |t: Type| if t == Type::U8 { Type::I64 } else { t };
        match (int(li), int(ri)) {
            (Some(mut a), Some(mut b)) => {
                let (llit, rlit) = (is_numeric_literal(l), is_numeric_literal(r));
                if llit != rlit {
                    let (lit, lit_expr, other) = if llit { (li, l, b.clone()) } else { (ri, r, a.clone()) };
                    let value = lit.lin.as_ref().and_then(LinExpr::as_const);
                    if value.is_some_and(|c| within(c, &other)) {
                        a = other.clone();
                        b = other;
                    } else if other != Type::U8 {
                        self.emit_fn_diag(
                            f,
                            "E_INT_OVERFLOW",
                            &lit_expr.span,
                            format!("literal `{}` does not fit in `{}`", lit_expr.to_source(), other.display()),
                            None,
                            format!("use a value of type `{}` or widen with `as`", other.display()),
                        );
                        return other;
                    }
                }
                if a == b {
                    legacy(a)
                } else if a.can_widen_to(&b) {
                    b
                } else if b.can_widen_to(&a) {
                    a
                } else {
                    self.type_mismatch(
                        f,
                        span,
                        format!("mixed integer types `{}` and `{}` need an explicit `as`", a.display(), b.display()),
                    );
                    Type::I64
                }
            }
            (Some(a), None) | (None, Some(a)) => {
                let other = if int(li).is_none() { &li.ty } else { &ri.ty };
                if other.is_some() && !matches!(a, Type::I64 | Type::U8) {
                    self.type_mismatch(f, span, format!("`{}` cannot be combined with a non-integer", a.display()));
                }
                legacy(a)
            }
            (None, None) => Type::I64,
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
                format!("`{}` mixes float and non-float or different float operands", expr.to_source()),
            );
        }
        if is_comparison(op) {
            let name = match self.float_atom(op, l, r, st, &HashMap::new()) {
                Some(_) => self.float_atom_name(op, l, r, st, &HashMap::new()),
                None => None,
            };
            let name = name.unwrap_or_else(|| st.fresh("fcmp"));
            st.path_conds.push(Formula::ge(LinExpr::var(&name), LinExpr::constant(0)));
            st.path_conds.push(Formula::le(LinExpr::var(&name), LinExpr::constant(1)));
            let lin = if op == BinOp::Ne {
                LinExpr::constant(1).checked_sub(&LinExpr::var(&name))
            } else {
                Some(LinExpr::var(&name))
            };
            return ExprInfo { lin, ty: Some(Type::Bool), ..ExprInfo::none() };
        }
        if !is_arithmetic(op) {
            self.type_mismatch(f, &expr.span, format!("operator `{}` is not defined on floats", op.sym()));
        }
        ExprInfo::with_ty(ty.unwrap_or(Type::F64))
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
        let li = self.verify_expr_info(f, l, st);
        let ri = self.verify_expr_info(f, r, st);
        self.verify_binop_evaluated(f, st, op, expr, (li, l), (ri, r))
    }

    pub(crate) fn verify_binop_evaluated(
        &mut self,
        f: &FnDecl,
        st: &mut VerifyState,
        op: BinOp,
        expr: &Expr,
        (li, l): (ExprInfo, &Expr),
        (ri, r): (ExprInfo, &Expr),
    ) -> ExprInfo {
        if li.ty.as_ref().is_some_and(Type::is_float) || ri.ty.as_ref().is_some_and(Type::is_float) {
            return self.float_binop(f, st, op, expr, (&li, l), (&ri, r));
        }
        self.check_operands(f, op, expr, (&li, l), (&ri, r));
        if is_comparison(op) {
            if li.ty.as_ref().is_some_and(Type::is_integer) && ri.ty.as_ref().is_some_and(Type::is_integer) {
                self.common_int_type(f, (&li, l), (&ri, r), &expr.span);
            }
            let (lc, rc) = (self.payload_enum_ctor(l), self.payload_enum_ctor(r));
            let meaning = match (&li.lin, &ri.lin) {
                (Some(a), Some(b)) if lc.is_some() || rc.is_some() => {
                    let has_args = [lc, rc].iter().any(|c| matches!(c, Some((_, _, Some(_), _))));
                    let side = |ctor: Option<(&str, &str, Option<&Expr>, &[Type])>, lin: &LinExpr| {
                        let tag = ctor
                            .and_then(|(e, v, _, _)| self.enums.get(e).and_then(|m| m.get(v)))
                            .map_or_else(|| lin.clone(), |v| LinExpr::constant(v.discriminant as i128));
                        let payload = if has_args {
                            crate::enum_eq::payload_var(lin).map_or(PayloadValue::Unknown, PayloadValue::Int)
                        } else {
                            PayloadValue::Unused
                        };
                        (tag, payload)
                    };
                    matches!(op, BinOp::Eq | BinOp::Ne).then(|| {
                        let (same, differ) = self.enum_equality(side(lc, a), side(rc, b));
                        if op == BinOp::Eq { (same, differ) } else { (differ, same) }
                    })
                }
                (Some(a), Some(b)) if li.ty == Some(Type::Bool) && ri.ty == Some(Type::Bool) => {
                    matches!(op, BinOp::Eq | BinOp::Ne).then(|| {
                        let ma = st.bool_meaning(a);
                        let mb = st.bool_meaning(b);
                        if crate::prove::same_meaning(&ma, &mb) {
                            let always = (Formula::True, Formula::False);
                            return if op == BinOp::Eq { always } else { (always.1, always.0) };
                        }
                        if formula_size(&ma.0) + formula_size(&mb.0) > 64 {
                            let same = Formula::eq(a.clone(), b.clone());
                            let differ = Formula::negation(same.clone());
                            if op == BinOp::Eq { (same, differ) } else { (differ, same) }
                        } else {
                            bool_equality(op, ma, mb)
                        }
                    })
                }
                (Some(a), Some(b)) => comparison(op, a.clone(), b.clone()).map(|yes| (yes.clone(), Formula::negation(yes))),
                _ => self
                    .expr_to_formula(expr, st, &HashMap::new())
                    .map(|yes| (yes.clone(), Formula::negation(yes))),
            };
            return ExprInfo::with_lin(self.fresh_bool(st, meaning), Type::Bool);
        }
        if is_numeric_literal(l) && is_numeric_literal(r) {
            let operand = |i: &ExprInfo| i.lin.as_ref().and_then(LinExpr::as_const);
            if let Some(value) = operand(&li).zip(operand(&ri)).and_then(|(a, b)| fold_literal(op, a, b)) {
                st.proven_obligations += 1;
                return ExprInfo::with_lin(LinExpr::constant(value), Type::I64);
            }
        }
        let ty = if matches!(op, BinOp::Shl | BinOp::Shr) {
            li.ty
                .clone()
                .filter(|t| t.is_integer() && *t != Type::U8)
                .unwrap_or(Type::I64)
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
            BinOp::Div | BinOp::Mod => {
                let re = re.map(|x| pinned(st, x));
                Some(self.div_mod(f, st, &ty, DivOperands { op, le, re }, DivSyntax { expr, l, r }))
            }
            BinOp::BitAnd => {
                let tmp = st.fresh("band");
                define_bit_term(st, &tmp, op, (&le, &re), &ty);
                self.assume_range_for_type(st, &ty, &tmp);
                for side in [&re, &le] {
                    if let Some(mask) = side.as_ref().and_then(LinExpr::as_const) {
                        if mask >= 0 {
                            st.assume_nonneg(&tmp);
                            st.path_conds.push(Formula::le(LinExpr::var(&tmp), LinExpr::constant(mask)));
                        }
                    }
                }
                if let (Some(a), Some(b)) = (&le, &re) {
                    if self.is_nonneg(st, a) && self.is_nonneg(st, b) {
                        st.assume_nonneg(&tmp);
                        st.path_conds.push(Formula::le(LinExpr::var(&tmp), a.clone()));
                        st.path_conds.push(Formula::le(LinExpr::var(&tmp), b.clone()));
                    }
                }
                Some(LinExpr::var(tmp))
            }
            BinOp::Shl | BinOp::Shr => {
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
                            msg: &format!("shift amount `{}` out of bounds [0, {}) in `{}`", r.to_source(), width, expr.to_source()),
                            violated: Some(format!("0 <= {} && {} < {}", r.to_source(), r.to_source(), width)),
                            span: &expr.span,
                            hint: &format!("add `req {0} >= 0 && {0} < {1}` or mask shift amount with `({0} & {2})`", r.to_source(), width, width - 1),
                        },
                    );
                } else {
                    self.emit_fn_diag(
                        f,
                        "E_SHIFT_OVERFLOW",
                        &expr.span,
                        format!("cannot prove non-linear shift amount `{}` is in [0, {})", r.to_source(), width),
                        Some(format!("0 <= {} && {} < {}", r.to_source(), r.to_source(), width)),
                        format!("mask shift amount with `({} & {})`", r.to_source(), width - 1),
                    );
                }
                let le = le.map(|a| pinned(st, a));
                if let (BinOp::Shl, Some(a), Some(k)) = (op, &le, re.as_ref().and_then(LinExpr::as_const)) {
                    let scaled = if (0..width).contains(&k) { a.checked_scale(1i128 << k) } else { None };
                    if let Some(scaled) = scaled {
                        let (lo, hi) = bounds_of(&ty);
                        let fits = Formula::And(vec![
                            Formula::ge(a.clone(), LinExpr::constant(0)),
                            Formula::ge(scaled.clone(), LinExpr::constant(lo)),
                            Formula::le(scaled.clone(), LinExpr::constant(hi)),
                        ]);
                        if self.prove(&st.path_conds, &fits).is_ok() {
                            return ExprInfo::with_lin(scaled, ty);
                        }
                    }
                }
                let tmp = st.fresh("bit");
                define_bit_term(st, &tmp, op, (&le, &re), &ty);
                self.assume_range_for_type(st, &ty, &tmp);
                if let (BinOp::Shr, Some(a)) = (op, &le) {
                    if self.is_nonneg(st, a) {
                        st.assume_nonneg(&tmp);
                        st.path_conds.push(Formula::le(LinExpr::var(&tmp), a.clone()));
                    }
                }
                Some(LinExpr::var(tmp))
            }
            BinOp::BitOr | BinOp::BitXor => {
                let tmp = st.fresh("bit");
                define_bit_term(st, &tmp, op, (&le, &re), &ty);
                self.assume_range_for_type(st, &ty, &tmp);
                if let (Some(a), Some(b)) = (&le, &re) {
                    if self.is_nonneg(st, a) && self.is_nonneg(st, b) {
                        st.assume_nonneg(&tmp);
                        if op == BinOp::BitOr {
                            st.path_conds.push(Formula::ge(LinExpr::var(&tmp), a.clone()));
                            st.path_conds.push(Formula::ge(LinExpr::var(&tmp), b.clone()));
                        }
                        if let Some(sum) = a.checked_add(b) {
                            st.path_conds.push(Formula::le(LinExpr::var(&tmp), sum));
                        }
                    }
                }
                Some(LinExpr::var(tmp))
            }
            _ => None,
        };
        ExprInfo { lin, ty: Some(ty), ..ExprInfo::none() }
    }

    fn is_nonneg(&self, st: &mut VerifyState, e: &LinExpr) -> bool {
        if e.constant >= 0 && e.coeffs.iter().all(|(v, c)| *c >= 0 && st.nonneg.contains(v)) {
            return true;
        }
        if self.prove(&st.path_conds, &Formula::ge(e.clone(), LinExpr::constant(0))).is_err() {
            return false;
        }
        if let (0, 1, Some((v, 1))) = (e.constant, e.coeffs.len(), e.coeffs.iter().next()) {
            st.nonneg.insert(v.clone());
        }
        true
    }

    fn nonlinear_mul(
        &mut self,
        f: &FnDecl,
        st: &mut VerifyState,
        ty: &Type,
        a: LinExpr,
        b: LinExpr,
        expr: &Expr,
    ) -> LinExpr {
        let (lo, hi) = bounds_of(ty);
        let tmp = st.fresh("mul");
        st.define(&tmp, Term::Binary { op: BinOp::Mul, lhs: a.clone(), rhs: b.clone(), ty: ty.clone() });
        self.assume_range_for_type(st, ty, &tmp);
        let tv = LinExpr::var(&tmp);
        let zero = LinExpr::constant(0);

        if self.is_nonneg(st, &a) && self.is_nonneg(st, &b) {
            st.assume_nonneg(&tmp);
        }

        let mut proved_fits = false;
        if let (Some((a_lo, a_hi)), Some((b_lo, b_hi))) = (
            extract_lin_bounds(&st.path_conds, &a),
            extract_lin_bounds(&st.path_conds, &b),
        ) {
            if let (Some(p1), Some(p2), Some(p3), Some(p4)) = (
                a_lo.checked_mul(b_lo),
                a_lo.checked_mul(b_hi),
                a_hi.checked_mul(b_lo),
                a_hi.checked_mul(b_hi),
            ) {
                let min_p = p1.min(p2).min(p3).min(p4);
                let max_p = p1.max(p2).max(p3).max(p4);
                if min_p >= lo && max_p <= hi {
                    st.path_conds.push(Formula::ge(tv.clone(), LinExpr::constant(min_p)));
                    st.path_conds.push(Formula::le(tv.clone(), LinExpr::constant(max_p)));
                    proved_fits = true;
                }
            }
        }

        // Product monotonicity instantiation against previously seen products sharing a
        // non-negative factor (closes 2D indexing `y * w + x < w * h`).
        let existing = st.mul_terms.clone();
        for (a2, b2, tmp2) in existing.into_inner() {
            let tv2 = LinExpr::var(&tmp2);
            let pairs = [
                (&a, &b, &a2, &b2),
                (&a, &b, &b2, &a2),
                (&b, &a, &a2, &b2),
                (&b, &a, &b2, &a2),
            ];
            for (common1, other1, common2, other2) in pairs {
                if common1 != common2 {
                    continue;
                }
                if self.prove(&st.path_conds, &Formula::ge(common1.clone(), zero.clone())).is_err() {
                    continue;
                }
                if let Some(o1_plus_1) = other1.checked_add(&LinExpr::constant(1)) {
                    if self.prove(&st.path_conds, &Formula::le(o1_plus_1, other2.clone())).is_ok() {
                        if let Some(lhs) = tv.checked_add(common1) {
                            st.path_conds.push(Formula::le(lhs, tv2.clone()));
                        }
                        continue;
                    }
                }
                if self.prove(&st.path_conds, &Formula::le(other1.clone(), other2.clone())).is_ok() {
                    st.path_conds.push(Formula::le(tv.clone(), tv2.clone()));
                }
                if let Some(o2_plus_1) = other2.checked_add(&LinExpr::constant(1)) {
                    if self.prove(&st.path_conds, &Formula::le(o2_plus_1, other1.clone())).is_ok() {
                        if let Some(lhs) = tv2.checked_add(common1) {
                            st.path_conds.push(Formula::le(lhs, tv.clone()));
                        }
                        continue;
                    }
                }
                if self.prove(&st.path_conds, &Formula::le(other2.clone(), other1.clone())).is_ok() {
                    st.path_conds.push(Formula::le(tv2.clone(), tv.clone()));
                }
            }
        }
        if st.mul_terms.len() < 64 {
            st.mul_terms.push((a.clone(), b.clone(), tmp.clone()));
        }

        if proved_fits {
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
            st.path_conds.push(Formula::ge(tv.clone(), LinExpr::constant(0)));
        } else {
            let fits = if *ty == Type::I64 { "i64".to_string() } else { ty.display() };
            self.emit_fn_diag(
                f,
                "E_INT_OVERFLOW",
                &expr.span,
                format!("potential integer overflow in nonlinear multiplication `{}`", expr.to_source()),
                Some(format!("operands bounded so product fits in {}", fits)),
                format!("add `req` / `inv` bounds on both operands so their product fits in {}", fits),
            );
        }
        tv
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
            let min_name = if *ty == Type::I64 { "INT64_MIN".to_string() } else { format!("{}::MIN", ty.display()) };
            if self.check_obligation(
                f,
                st,
                &safe_trap,
                Obligation {
                    code: "E_DIV_BY_ZERO",
                    msg: &format!("division/modulo trap possible (divisor == 0 or {} / -1) for `{}`", min_name, r.to_source()),
                    violated: Some(format!("{} != 0 && !({} == {} && {} == -1)", r.to_source(), l.to_source(), min_name, r.to_source())),
                    span: &expr.span,
                    hint: &format!("add precondition `req {} > 0` or guard `{} != 0` and avoid `{} / -1`", r.to_source(), r.to_source(), min_name),
                },
            ) {
                st.eliminated_div_checks += 1;
            }
        } else {
            self.emit_fn_diag(
                f,
                "E_DIV_BY_ZERO",
                &expr.span,
                format!("cannot prove non-linear divisor `{}` != 0", r.to_source()),
                Some(format!("{} != 0", r.to_source())),
                "guard divisor with explicit `if d > 0`".to_string(),
            );
        }
        let tmp = st.fresh("div");
        self.assume_range_for_type(st, ty, &tmp);
        let (Some(num), Some(denom)) = (le, re) else {
            return LinExpr::var(tmp);
        };
        st.define(&tmp, Term::Binary { op, lhs: num.clone(), rhs: denom.clone(), ty: ty.clone() });
        let zero = || LinExpr::constant(0);
        let q = LinExpr::var(&tmp);
        let num_nn = self.is_nonneg(st, &num);
        let holds = |st: &VerifyState, goal: Formula| self.prove(&st.path_conds, &goal).is_ok();
        let num_np = !num_nn && holds(st, Formula::le(num.clone(), zero()));
        let assume_sign = |st: &mut VerifyState| {
            if num_nn {
                st.assume_nonneg(&tmp);
            }
        };
        if op == BinOp::Mod {
            if let Some(c) = denom.as_const() {
                if c > 0 && c <= 1_000_000_000 {
                    let quotient = st.fresh("mod_q");
                    st.define(&quotient, Term::Binary { op: BinOp::Div, lhs: num.clone(), rhs: denom.clone(), ty: ty.clone() });
                    let mq = LinExpr::var(quotient);
                    if let Some(cmq) = mq.checked_scale(c) {
                        if let Some(sum) = cmq.checked_add(&q) {
                            st.path_conds.push(Formula::eq(num.clone(), sum));
                        }
                    }
                    if num_nn {
                        assume_sign(st);
                        st.path_conds.push(Formula::lt(q.clone(), LinExpr::constant(c)));
                        st.path_conds.push(Formula::le(q.clone(), num));
                    } else if num_np {
                        st.path_conds.push(Formula::le(q.clone(), zero()));
                        st.path_conds.push(Formula::gt(q.clone(), LinExpr::constant(-c)));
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
                    st.path_conds.push(Formula::lt(q.clone(), LinExpr::constant(c)));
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
            return q;
        }
        if let Some(c) = denom.as_const() {
            if c > 0 && c <= 1_000_000_000 {
                if let (Some(cq), Some(cq_plus), Some(cq_minus)) = (
                    q.checked_scale(c),
                    q.checked_scale(c).and_then(|e| e.checked_add(&LinExpr::constant(c - 1))),
                    q.checked_scale(c).and_then(|e| e.checked_sub(&LinExpr::constant(c - 1))),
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
                        st.path_conds.push(Formula::Or(vec![Formula::And(a), Formula::And(b)]));
                    }
                    return q;
                }
            }
        }
        if num_nn && holds(st, Formula::gt(denom, zero())) {
            assume_sign(st);
            st.path_conds.push(Formula::le(q.clone(), num));
        }
        q
    }

    pub(crate) fn verify_cast(
        &mut self,
        f: &FnDecl,
        st: &mut VerifyState,
        inner: &Expr,
        to: &Type,
        expr: &Expr,
    ) -> ExprInfo {
        let info = self.verify_expr_info(f, inner, st);
        let from = info.ty.clone();
        let from_int = from.as_ref().is_some_and(Type::is_integer);
        let from_float = from.as_ref().is_some_and(Type::is_float);
        let from_bool = from == Some(Type::Bool);
        if to.is_float() && (from_int || from_float) {
            return ExprInfo::with_ty(to.clone());
        }
        if to.is_integer() && (from_int || from_float || from_bool) {
            let widens = from.as_ref().is_some_and(|s| s.can_widen_to(to));
            let lin = if from_float || ((from_bool || widens) && info.lin.is_none()) {
                None
            } else {
                if from_int && !widens {
                    self.prove_range(f, st, info.lin.as_ref(), Narrowing { ty: to, expr: inner, span: &expr.span, code: "E_CAST_RANGE" });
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

    pub(crate) fn is_float_expr(&self, e: &Expr, st: &VerifyState, subst: &HashMap<String, LinExpr>) -> bool {
        match &e.kind {
            ExprKind::Float(_) => true,
            ExprKind::Cast(_, t) => t.is_float(),
            ExprKind::UnOp(UnOp::Neg, x) => self.is_float_expr(x, st, subst),
            ExprKind::BinOp(op, l, r) => {
                !is_comparison(*op) && (self.is_float_expr(l, st, subst) || self.is_float_expr(r, st, subst))
            }
            ExprKind::Var(_) | ExprKind::FieldAccess(..) => {
                let Some(key) = field_path(e) else { return false };
                match subst.get(&key) {
                    Some(lin) => Self::single_var(lin).is_some_and(|v| st.float_ssas.contains(v)),
                    None if st.var_types.contains_key(&key) || st.ssa_map.contains_key(&key) || key.contains('.') => {
                        self.resolve_ssa_key_type(st, &key).is_some_and(|t| t.is_float())
                    }
                    None => self.const_types.get(&self.const_slot(&st.crate_name, &key)).is_some_and(Type::is_float),
                }
            }
            _ => false,
        }
    }

    pub(crate) fn float_term(&self, e: &Expr, st: &VerifyState, subst: &HashMap<String, LinExpr>) -> Option<String> {
        match &e.kind {
            ExprKind::Float(bits) => Some(format!("L{}", bits)),
            ExprKind::Int(n) => Some(format!("I{}", n)),
            ExprKind::Var(_) | ExprKind::FieldAccess(..) => {
                let key = field_path(e)?;
                Some(match subst.get(&key) {
                    Some(lin) => Self::single_var(lin).cloned().unwrap_or_else(|| format!("{:?}", lin)),
                    None => st.current_ssa(&key),
                })
            }
            ExprKind::UnOp(UnOp::Neg, x) => Some(format!("-({})", self.float_term(x, st, subst)?)),
            ExprKind::BinOp(op, l, r) if !is_comparison(*op) => Some(format!(
                "({}{}{})",
                self.float_term(l, st, subst)?,
                op.sym(),
                self.float_term(r, st, subst)?
            )),
            ExprKind::Cast(x, t) => Some(format!("({} as {})", self.float_term(x, st, subst)?, t.display())),
            _ => None,
        }
    }

    fn float_atom_name(
        &self,
        op: BinOp,
        l: &Expr,
        r: &Expr,
        st: &VerifyState,
        subst: &HashMap<String, LinExpr>,
    ) -> Option<String> {
        let sym = if op == BinOp::Ne { "==" } else { op.sym() };
        Some(format!(
            "{}{}:{}:{}",
            FLOAT_ATOM,
            sym,
            self.float_term(l, st, subst)?,
            self.float_term(r, st, subst)?
        ))
    }

    pub(crate) fn float_atom(
        &self,
        op: BinOp,
        l: &Expr,
        r: &Expr,
        st: &VerifyState,
        subst: &HashMap<String, LinExpr>,
    ) -> Option<Formula> {
        if !matches!(op, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge) {
            return None;
        }
        let name = self.float_atom_name(op, l, r, st, subst)?;
        let atom = Formula::eq(LinExpr::var(name), LinExpr::constant(1));
        Some(if op == BinOp::Ne { Formula::negation(atom) } else { atom })
    }
}
