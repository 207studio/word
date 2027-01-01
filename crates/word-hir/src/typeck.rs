use std::collections::BTreeMap;

use word_ast::ast::{BinOp, Expr, ExprKind, Type, UnOp};

use crate::hir::{HirCallTarget, HirExpr, HirExprKind, IntrinsicKind};
use crate::ty::HirTy;

#[derive(Clone, Copy, Default)]
pub(crate) struct Literal {
    pub numeric: bool,
    pub float: bool,
    pub integer: Option<i128>,
}

impl Literal {
    pub(crate) fn combine(self, op: BinOp, rhs: Self) -> Self {
        Self {
            numeric: is_arithmetic(op) && self.numeric && rhs.numeric,
            float: self.float || rhs.float,
            integer: self
                .integer
                .zip(rhs.integer)
                .and_then(|(a, b)| crate::const_eval::fold_integer_literal(op, a, b)),
        }
    }

    fn operand_type(self, other: &HirTy) -> HirTy {
        if *other == HirTy::U8 && !matches!(self.integer, Some(0..=255)) {
            HirTy::I64
        } else {
            other.clone()
        }
    }
}

const SCALARS: [(HirTy, Type); 13] = [
    (HirTy::I8, Type::I8),
    (HirTy::I16, Type::I16),
    (HirTy::I32, Type::I32),
    (HirTy::I64, Type::I64),
    (HirTy::U8, Type::U8),
    (HirTy::U16, Type::U16),
    (HirTy::U32, Type::U32),
    (HirTy::U64, Type::U64),
    (HirTy::Usize, Type::Usize),
    (HirTy::F32, Type::F32),
    (HirTy::F64, Type::F64),
    (HirTy::Bool, Type::Bool),
    (HirTy::Unit, Type::Unit),
];

fn scalar_ast(ty: &HirTy) -> Option<&'static Type> {
    SCALARS.iter().find(|(h, _)| h == ty).map(|(_, t)| t)
}

pub(crate) fn is_numeric(ty: &HirTy) -> bool {
    scalar_ast(ty).is_some_and(Type::is_numeric)
}

pub(crate) fn is_integer(ty: &HirTy) -> bool {
    scalar_ast(ty).is_some_and(Type::is_integer)
}

pub(crate) fn is_float(ty: &HirTy) -> bool {
    scalar_ast(ty).is_some_and(Type::is_float)
}

pub(crate) fn is_unknown(ty: &HirTy) -> bool {
    match ty {
        HirTy::Unknown(_) => true,
        HirTy::Array(e, _) | HirTy::Slice(e) | HirTy::Seq(e) => is_unknown(e),
        HirTy::Map(k, v) => is_unknown(k) || is_unknown(v),
        HirTy::Struct(_, args) | HirTy::Enum(_, args) => args.iter().any(is_unknown),
        _ => false,
    }
}

pub(crate) const TYPE_NODE_BUDGET: usize = 512;

pub(crate) fn within_budget(ty: &HirTy) -> bool {
    fn spend(ty: &HirTy, left: &mut usize) -> bool {
        let Some(rest) = left.checked_sub(1) else {
            return false;
        };
        *left = rest;
        match ty {
            HirTy::Array(e, _) | HirTy::Slice(e) | HirTy::Seq(e) => spend(e, left),
            HirTy::Map(k, v) => spend(k, left) && spend(v, left),
            HirTy::Struct(_, args) | HirTy::Enum(_, args) => args.iter().all(|a| spend(a, left)),
            _ => true,
        }
    }
    spend(ty, &mut { TYPE_NODE_BUDGET })
}

pub(crate) fn unknown(what: impl Into<String>) -> HirTy {
    HirTy::Unknown(what.into())
}

pub(crate) fn bytes() -> HirTy {
    HirTy::Slice(Box::new(HirTy::U8))
}

pub(crate) fn can_widen(from: &HirTy, to: &HirTy) -> bool {
    from == to
        || scalar_ast(from)
            .zip(scalar_ast(to))
            .is_some_and(|(f, t)| f.can_widen_to(t))
}

pub(crate) fn widen(ty: HirTy) -> HirTy {
    if ty == HirTy::U8 {
        HirTy::I64
    } else {
        ty
    }
}

pub(crate) fn element(ty: &HirTy) -> Option<&HirTy> {
    match ty {
        HirTy::Array(elem, _) | HirTy::Slice(elem) => Some(elem),
        _ => None,
    }
}

pub(crate) fn wide_literal(value: i128) -> bool {
    value > i128::from(i64::MAX) && value <= i128::from(u64::MAX)
}

pub(crate) fn int_literal(value: i64, expected: Option<&HirTy>) -> HirTy {
    let Some(want) = expected.filter(|t| is_numeric(t)) else {
        return HirTy::I64;
    };
    let fits = match want {
        HirTy::U64 | HirTy::Usize => true,
        _ => scalar_ast(want)
            .and_then(Type::int_bounds)
            .is_none_or(|(lo, hi)| (lo..=hi).contains(&i128::from(value))),
    };
    if fits {
        want.clone()
    } else {
        HirTy::I64
    }
}

pub(crate) fn float_literal(expected: Option<&HirTy>) -> HirTy {
    expected
        .filter(|t| is_float(t))
        .cloned()
        .unwrap_or(HirTy::F64)
}

pub(crate) fn is_arithmetic(op: BinOp) -> bool {
    !is_boolean(op)
}

pub(crate) fn is_boolean(op: BinOp) -> bool {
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

pub(crate) fn literal_of(e: &HirExpr) -> Literal {
    match &e.kind {
        HirExprKind::Int(n) => Literal {
            integer: Some(i128::from(*n)),
            numeric: true,
            float: false,
        },
        HirExprKind::Float(_) => Literal {
            integer: None,
            numeric: true,
            float: true,
        },
        HirExprKind::UnOp(UnOp::Neg, x) => {
            let mut literal = literal_of(x);
            literal.integer = literal.integer.and_then(i128::checked_neg);
            literal
        }
        HirExprKind::BinOp(op, l, r) if is_arithmetic(*op) => {
            let (a, b) = (literal_of(l), literal_of(r));
            a.combine(*op, b)
        }
        _ => Literal::default(),
    }
}

pub(crate) fn needs_context(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Int(_) | ExprKind::Float(_) => true,
        ExprKind::UnOp(UnOp::Neg, x) => needs_context(x),
        ExprKind::BinOp(op, l, r) => is_arithmetic(*op) && needs_context(l) && needs_context(r),
        ExprKind::EnumVariant {
            enum_name,
            payload,
            type_args,
            ..
        } => enum_name.is_empty() || (payload.is_none() && type_args.is_empty()),
        ExprKind::ArrayLit(elems) => elems.iter().all(needs_context),
        ExprKind::ArrayRepeat(value, _) | ExprKind::ArrayRepeatConst(value, _) => {
            needs_context(value)
        }
        _ => false,
    }
}

pub(crate) fn adapt(e: &mut HirExpr, want: &HirTy) {
    match &mut e.kind {
        HirExprKind::Int(n) => {
            if is_numeric(want) {
                e.ty = int_literal(*n, Some(want));
            }
        }
        HirExprKind::Float(_) => {
            if is_float(want) {
                e.ty = want.clone();
            }
        }
        HirExprKind::UnOp(UnOp::Neg, x) => {
            adapt(x, want);
            e.ty = widen(x.ty.clone());
        }
        HirExprKind::BinOp(op, l, r) if is_arithmetic(*op) && e.ty != *want => {
            if adaptable_operands(l, r, want) {
                adapt(l, want);
                adapt(r, want);
                e.ty = want.clone();
            }
        }
        HirExprKind::EnumVariant {
            def, payload: None, ..
        } if is_unknown(&e.ty) && matches!(want, HirTy::Enum(id, _) if Some(*id) == *def) => {
            e.ty = want.clone();
        }
        _ => {}
    }
}

fn adaptable_operands(l: &HirExpr, r: &HirExpr, want: &HirTy) -> bool {
    let (a, b) = (literal_of(l), literal_of(r));
    a.numeric && b.numeric && is_numeric(want) && (!(a.float || b.float) || is_float(want))
}

pub(crate) fn binop_type(
    op: BinOp,
    l: &mut HirExpr,
    ll: Literal,
    r: &mut HirExpr,
    expected: Option<&HirTy>,
) -> HirTy {
    let rl = literal_of(r);
    if matches!(op, BinOp::And | BinOp::Or) {
        return HirTy::Bool;
    }
    if is_boolean(op) {
        compare_operands(l, ll, r, rl);
        return HirTy::Bool;
    }
    let shift = matches!(op, BinOp::Shl | BinOp::Shr);
    if ll.numeric && (rl.numeric || shift) {
        let float = ll.float || rl.float;
        let ty = expected
            .filter(|t| is_numeric(t) && (!float || is_float(t)))
            .cloned()
            .unwrap_or(if float { HirTy::F64 } else { HirTy::I64 });
        if l.ty != ty {
            adapt(l, &ty);
        }
        if !shift {
            adapt(r, &ty);
        }
        return ty;
    }
    if shift {
        if rl.numeric && is_numeric(&l.ty) {
            adapt(r, &l.ty);
        }
        return if matches!(l.ty, HirTy::Bool) {
            HirTy::I64
        } else if op == BinOp::Shr {
            l.ty.clone()
        } else {
            widen(l.ty.clone())
        };
    }
    if rl.numeric {
        if is_numeric(&l.ty) {
            let ty = rl.operand_type(&l.ty);
            adapt(r, &ty);
            return ty;
        }
        return common_type(&l.ty, &r.ty);
    }
    if ll.numeric {
        if is_numeric(&r.ty) {
            let ty = ll.operand_type(&r.ty);
            adapt(l, &ty);
            return ty;
        }
        return common_type(&l.ty, &r.ty);
    }
    common_type(&l.ty, &r.ty)
}

fn compare_operands(l: &mut HirExpr, ll: Literal, r: &mut HirExpr, rl: Literal) {
    match (ll.numeric, rl.numeric) {
        (true, true) => {
            if ll.float || rl.float {
                adapt(l, &HirTy::F64);
                adapt(r, &HirTy::F64);
            }
        }
        (true, false) => adapt(l, &r.ty),
        (false, true) => adapt(r, &l.ty),
        (false, false) => {
            if is_unknown(&r.ty) {
                adapt(r, &l.ty);
            } else if is_unknown(&l.ty) {
                adapt(l, &r.ty);
            }
        }
    }
}

pub(crate) fn common_type(a: &HirTy, b: &HirTy) -> HirTy {
    if is_unknown(a) {
        return a.clone();
    }
    if is_unknown(b) {
        return b.clone();
    }
    if matches!(a, HirTy::Bool) && is_numeric(b) {
        widen(b.clone())
    } else if matches!(b, HirTy::Bool) && is_numeric(a) {
        widen(a.clone())
    } else if can_widen(a, b) {
        b.clone()
    } else {
        a.clone()
    }
}

pub(crate) fn binding_type(value: &HirTy) -> HirTy {
    widen(value.clone())
}

fn mixes_bool(e: &HirExpr) -> bool {
    let mixed = |a: &HirExpr, b: &HirExpr| (a.ty == HirTy::Bool) != (b.ty == HirTy::Bool);
    match &e.kind {
        HirExprKind::UnOp(UnOp::Neg, x) => mixes_bool(x),
        HirExprKind::BinOp(BinOp::Shl | BinOp::Shr, l, _) => mixes_bool(l),
        HirExprKind::BinOp(op, l, r) if is_arithmetic(*op) => {
            mixed(l, r) || mixes_bool(l) || mixes_bool(r)
        }
        HirExprKind::Call {
            target:
                HirCallTarget::Intrinsic(
                    IntrinsicKind::Min
                    | IntrinsicKind::Max
                    | IntrinsicKind::SatSub
                    | IntrinsicKind::Wrapping,
                    _,
                    _,
                ),
            args,
        } => matches!(args.as_slice(), [a, b] if mixed(a, b)) || args.iter().any(mixes_bool),
        _ => false,
    }
}

pub(crate) fn local_type(value: &HirExpr) -> HirTy {
    if is_integer(&value.ty) && mixes_bool(value) {
        HirTy::I64
    } else if matches!(
        &value.kind,
        HirExprKind::Call {
            target: HirCallTarget::Intrinsic(IntrinsicKind::Wrapping, ..),
            ..
        }
    ) {
        value.ty.clone()
    } else {
        binding_type(&value.ty)
    }
}

pub(crate) struct Element<'a> {
    pub expr: &'a HirExpr,
    pub untyped: bool,
}

pub(crate) fn is_untyped_literal(e: &HirExpr) -> bool {
    match &e.kind {
        HirExprKind::ArrayLit(elems) => elems.iter().all(is_untyped_literal),
        HirExprKind::ArrayRepeat(val, _) => is_untyped_literal(val),
        HirExprKind::ArrayRepeatConst { value, .. } => is_untyped_literal(value),
        _ => literal_of(e).numeric,
    }
}

pub(crate) fn join_elements(elems: &[HirExpr]) -> Option<HirTy> {
    if elems.is_empty() {
        return Some(HirTy::I64);
    }
    let elems: Vec<Element<'_>> = elems
        .iter()
        .map(|expr| Element {
            expr,
            untyped: is_untyped_literal(expr),
        })
        .collect();
    let untyped = elems.iter().all(|e| e.untyped);
    let types: Vec<&HirTy> = elems
        .iter()
        .filter(|e| untyped || !e.untyped)
        .map(|e| &e.expr.ty)
        .collect();
    [HirTy::U64, HirTy::Usize].iter().find_map(|preferred| {
        let widest = types.iter().copied().reduce(|a, b| {
            if joins_into(a, b, untyped, preferred) {
                b
            } else {
                a
            }
        })?;
        elems
            .iter()
            .all(|e| flows_into(e.expr, widest))
            .then(|| widest.clone())
    })
}

fn joins_into(from: &HirTy, to: &HirTy, untyped: bool, preferred: &HirTy) -> bool {
    match (from, to) {
        (HirTy::Array(a, n), HirTy::Array(b, m)) => n == m && joins_into(a, b, untyped, preferred),
        _ if untyped && is_integer(from) && is_float(to) => true,
        _ => can_widen(from, to) && (!can_widen(to, from) || to == preferred),
    }
}

pub(crate) fn flows_into(expr: &HirExpr, target: &HirTy) -> bool {
    match (&expr.kind, target) {
        (HirExprKind::ArrayLit(elems), HirTy::Slice(_)) => elems.is_empty(),
        (HirExprKind::ArrayLit(elems), HirTy::Array(to, n)) => {
            elems.len() == *n && elems.iter().all(|e| flows_into(e, to))
        }
        (HirExprKind::ArrayRepeat(val, len), HirTy::Array(to, n)) => {
            len == n && flows_into(val, to)
        }
        (HirExprKind::ArrayRepeatConst { value, len, .. }, HirTy::Array(to, n)) => {
            len == n && flows_into(value, to)
        }
        _ if literal_of(expr).numeric => {
            is_float(target) || is_integer(target) && !literal_of(expr).float
        }
        _ => can_widen(&expr.ty, target),
    }
}

pub(crate) type Subst = BTreeMap<String, HirTy>;

pub(crate) fn zip_subst(params: &[String], args: &[HirTy]) -> Subst {
    params.iter().cloned().zip(args.iter().cloned()).collect()
}

pub(crate) fn substitute(ty: &HirTy, subst: &Subst) -> HirTy {
    if subst.is_empty() {
        return ty.clone();
    }
    match ty {
        HirTy::TypeParam(p) => subst.get(p).cloned().unwrap_or_else(|| ty.clone()),
        HirTy::Array(e, n) => HirTy::Array(Box::new(substitute(e, subst)), *n),
        HirTy::Slice(e) => HirTy::Slice(Box::new(substitute(e, subst))),
        HirTy::Seq(e) => HirTy::Seq(Box::new(substitute(e, subst))),
        HirTy::Map(k, v) => HirTy::Map(
            Box::new(substitute(k, subst)),
            Box::new(substitute(v, subst)),
        ),
        HirTy::Struct(id, args) => {
            HirTy::Struct(*id, args.iter().map(|a| substitute(a, subst)).collect())
        }
        HirTy::Enum(id, args) => {
            HirTy::Enum(*id, args.iter().map(|a| substitute(a, subst)).collect())
        }
        other => other.clone(),
    }
}

pub(crate) struct Solver<'a> {
    pub params: &'a [String],
    pub found: Subst,
}

impl<'a> Solver<'a> {
    pub(crate) fn new(params: &'a [String]) -> Self {
        Self {
            params,
            found: Subst::new(),
        }
    }

    pub(crate) fn solved(&self, pattern: &HirTy) -> bool {
        match pattern {
            HirTy::TypeParam(p) => !self.params.contains(p) || self.found.contains_key(p),
            HirTy::Array(e, _) | HirTy::Slice(e) | HirTy::Seq(e) => self.solved(e),
            HirTy::Map(k, v) => self.solved(k) && self.solved(v),
            HirTy::Struct(_, args) | HirTy::Enum(_, args) => args.iter().all(|a| self.solved(a)),
            _ => true,
        }
    }

    pub(crate) fn expectation(&self, pattern: &HirTy) -> Option<HirTy> {
        self.solved(pattern)
            .then(|| substitute(pattern, &self.found))
    }

    pub(crate) fn unify(&mut self, pattern: &HirTy, actual: &HirTy) {
        if is_unknown(actual) {
            return;
        }
        match (pattern, actual) {
            (HirTy::TypeParam(p), _) if self.params.contains(p) => match self.found.get(p) {
                Some(old) if old == actual || !can_widen(old, actual) => {}
                _ => {
                    self.found.insert(p.clone(), actual.clone());
                }
            },
            (HirTy::Map(k, v), HirTy::Map(key, value)) => {
                self.unify(k, key);
                self.unify(v, value);
            }
            (HirTy::Array(p, _), HirTy::Array(a, _))
            | (HirTy::Slice(p), HirTy::Slice(a))
            | (HirTy::Seq(p), HirTy::Seq(a)) => self.unify(p, a),
            (HirTy::Struct(p, pa), HirTy::Struct(a, aa))
            | (HirTy::Enum(p, pa), HirTy::Enum(a, aa))
                if p == a =>
            {
                for (x, y) in pa.iter().zip(aa) {
                    self.unify(x, y);
                }
            }
            _ => {}
        }
    }

    pub(crate) fn args(&self) -> Vec<HirTy> {
        self.params
            .iter()
            .map(|p| {
                self.found
                    .get(p)
                    .cloned()
                    .unwrap_or_else(|| unknown(p.clone()))
            })
            .collect()
    }
}
