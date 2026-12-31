use std::collections::{HashMap, HashSet};
use word_ast::ast::*;

use crate::state::{ConstVal, ExprInfo, VerifyState};
use crate::UnitCx;

#[derive(PartialEq, Eq, Hash)]
pub(crate) enum PatternKey {
    Integer(i128),
    Boolean(bool),
    Float(u64),
    Variant(String),
    Value(String),
}

fn base(name: &str) -> &str {
    name.rsplit("::").next().unwrap_or(name)
}

fn numeric_literal(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Int(_) | ExprKind::SpecInt(_) | ExprKind::Float(_) => true,
        ExprKind::UnOp(UnOp::Neg, inner) => numeric_literal(inner),
        ExprKind::BinOp(_, l, r) => numeric_literal(l) && numeric_literal(r),
        ExprKind::Call { args, .. } => !args.is_empty() && args.iter().all(numeric_literal),
        _ => false,
    }
}

impl<'a> UnitCx<'_, 'a> {
    /// The type of a value as far as the verifier knows it; string literals are byte slices.
    pub(crate) fn known_type(&self, f: &FnDecl, info: &ExprInfo, expr: &Expr) -> Option<Type> {
        let ours = match &expr.kind {
            ExprKind::Str(_) => Some(Type::Slice(Box::new(Type::U8))),
            _ => info.ty.clone().filter(|t| *t != Type::Infer),
        };
        if numeric_literal(expr) {
            return ours;
        }
        let typed = info
            .hir_ty
            .as_ref()
            .filter(|t| !matches!(t, word_hir::HirTy::Resource { .. }));
        self.backend_type(&f.crate_name, ours.as_ref(), typed)
            .or(ours)
    }

    fn canonical_struct_id(&self, crate_name: &str, name: &str) -> (String, String) {
        if let Some((c, b)) = name.rsplit_once("::") {
            return (c.to_string(), b.to_string());
        }
        if !crate_name.is_empty()
            && self
                .program
                .structs
                .iter()
                .any(|s| s.crate_name == crate_name && s.name == name)
        {
            return (crate_name.to_string(), name.to_string());
        }
        let mut matches = self.program.structs.iter().filter(|s| s.name == name);
        if let Some(first) = matches.next() {
            if matches.next().is_none() {
                return (first.crate_name.clone(), first.name.clone());
            }
        }
        (String::new(), base(name).to_string())
    }

    fn canonical_enum_id(&self, crate_name: &str, name: &str) -> (String, String) {
        if let Some((c, b)) = name.rsplit_once("::") {
            return (c.to_string(), b.to_string());
        }
        if !crate_name.is_empty()
            && self
                .program
                .enums
                .iter()
                .any(|e| e.crate_name == crate_name && e.name == name)
        {
            return (crate_name.to_string(), name.to_string());
        }
        let mut matches = self.program.enums.iter().filter(|e| e.name == name);
        if let Some(first) = matches.next() {
            if matches.next().is_none() {
                return (first.crate_name.clone(), first.name.clone());
            }
        }
        (String::new(), base(name).to_string())
    }

    fn canonical_resource_id(&self, crate_name: &str, name: &str) -> (String, String) {
        if let Some((c, b)) = name.rsplit_once("::") {
            return (c.to_string(), b.to_string());
        }
        if !crate_name.is_empty()
            && self
                .program
                .resources
                .iter()
                .any(|r| r.crate_name == crate_name && r.name == name)
        {
            return (crate_name.to_string(), name.to_string());
        }
        (String::new(), base(name).to_string())
    }

    /// Positive, crate-qualified nominal type compatibility check.
    /// Rejects unknown/mismatched pairs by default instead of relying on negative exclusions.
    pub(crate) fn assignable_in_crate(
        &self,
        crate_name: &str,
        target: &Type,
        value: &Type,
    ) -> bool {
        match (target, value) {
            (Type::Unit, Type::Unit) => true,
            (Type::Bool, Type::Bool) => true,
            (t, v) if t.is_numeric() && v.is_numeric() => true,
            (t, v) if t.is_numeric() && self.is_scalar(v) => true,
            (Type::Struct(a), Type::Struct(b)) => {
                self.canonical_struct_id(crate_name, a) == self.canonical_struct_id(crate_name, b)
            }
            (Type::Enum(a), Type::Enum(b)) => {
                self.canonical_enum_id(crate_name, a) == self.canonical_enum_id(crate_name, b)
            }
            (Type::Slice(a), Type::Slice(b)) => self.assignable_in_crate(crate_name, a, b),
            (Type::Array(a, n), Type::Array(b, m)) => {
                n == m && self.assignable_in_crate(crate_name, a, b)
            }
            (Type::NamedArray(a, n), Type::NamedArray(b, m)) => {
                n == m && self.assignable_in_crate(crate_name, a, b)
            }
            (
                Type::Resource {
                    name: n1,
                    state: s1,
                },
                Type::Resource {
                    name: n2,
                    state: s2,
                },
            ) => {
                self.canonical_resource_id(crate_name, n1)
                    == self.canonical_resource_id(crate_name, n2)
                    && s1 == s2
            }
            (Type::TypeParam(a), Type::TypeParam(b)) => a == b,
            (Type::Generic { name: n1, args: a1 }, Type::Generic { name: n2, args: a2 }) => {
                base(n1) == base(n2)
                    && a1.len() == a2.len()
                    && a1
                        .iter()
                        .zip(a2.iter())
                        .all(|(x, y)| self.assignable_in_crate(crate_name, x, y))
            }
            _ => false,
        }
    }

    pub(crate) fn unknown_field(
        &mut self,
        f: &FnDecl,
        expr: &Expr,
        field: &str,
        owner: Option<&Type>,
    ) {
        let hint = "read a field the value's struct declares".to_string();
        let hint = match owner {
            Some(Type::Struct(name) | Type::Generic { name, .. }) => {
                self.suggest_field(f, name, field, hint)
            }
            _ => hint,
        };
        self.emit_fn_diag(
            f,
            "E_UNKNOWN_FIELD",
            &expr.span,
            format!("`{}` has no field `{}`", expr.to_source(), field),
            None,
            hint,
        );
    }

    /// A number, or a payload-free enum, which is its discriminant.
    fn is_scalar(&self, ty: &Type) -> bool {
        ty.is_numeric()
            || matches!(ty, Type::Enum(n) if !ty.is_stored_fn() && self.enums.get(n).is_some_and(|v| v.values().all(|d| d.payload.is_none())))
    }

    pub(crate) fn require_bool(&mut self, f: &FnDecl, info: &ExprInfo, expr: &Expr) {
        if self
            .known_type(f, info, expr)
            .is_some_and(|t| t != Type::Bool)
        {
            self.type_mismatch(
                f,
                &expr.span,
                format!("condition `{}` is not a `bool`", expr.to_source()),
            );
        }
    }

    pub(crate) fn require_numeric(&mut self, f: &FnDecl, info: &ExprInfo, expr: &Expr) {
        if self
            .known_type(f, info, expr)
            .is_some_and(|t| !self.is_scalar(&t))
        {
            self.type_mismatch(
                f,
                &expr.span,
                format!("`{}` is not a number", expr.to_source()),
            );
        }
    }

    /// Operands of `op` must both be numbers, or be compared with a value of the same type.
    pub(crate) fn check_operands(
        &mut self,
        f: &FnDecl,
        op: BinOp,
        whole: &Expr,
        (li, l): (&ExprInfo, &Expr),
        (ri, r): (&ExprInfo, &Expr),
    ) {
        let (a, b) = (self.known_type(f, li, l), self.known_type(f, ri, r));
        let equality = matches!(op, BinOp::Eq | BinOp::Ne);
        let ordering = matches!(op, BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge);
        if !equality && !ordering {
            self.require_numeric(f, li, l);
            self.require_numeric(f, ri, r);
            return;
        }
        if let Some((why, hint)) =
            self.enum_comparison_error(&f.crate_name, op, (a.as_ref(), l), (b.as_ref(), r), false)
        {
            self.enum_comparison_mismatch(f, whole, &why, hint);
            return;
        }
        if self.payload_enum_ctor(l).is_some() || self.payload_enum_ctor(r).is_some() {
            if let (Some(a), Some(b)) = (&a, &b) {
                if !self.same_enum(&f.crate_name, a, b) {
                    self.type_mismatch(
                        f,
                        &whole.span,
                        format!("operands of `{}` cannot be compared", whole.to_source()),
                    );
                }
            }
            return;
        }
        let comparable =
            |t: &Type| t.is_numeric() || matches!(t, Type::Enum(_)) || equality && *t == Type::Bool;
        let same_kind = match (&a, &b) {
            (Some(a), Some(b)) => {
                let mixed =
                    self.is_scalar(a) && b.is_numeric() || a.is_numeric() && self.is_scalar(b);
                mixed
                    || (self.assignable_in_crate(&f.crate_name, a, b)
                        && self.assignable_in_crate(&f.crate_name, b, a))
            }
            _ => true,
        };
        if !same_kind || [&a, &b].into_iter().flatten().any(|t| !comparable(t)) {
            self.type_mismatch(
                f,
                &whole.span,
                format!("operands of `{}` cannot be compared", whole.to_source()),
            );
        }
    }

    fn same_enum(&self, crate_name: &str, a: &Type, b: &Type) -> bool {
        let id = |t: &Type| match t {
            Type::Enum(n) | Type::Generic { name: n, .. } => {
                Some(self.canonical_enum_id(crate_name, n))
            }
            _ => None,
        };
        id(a).is_some() && id(a) == id(b)
    }

    pub(crate) fn enum_comparison_mismatch(
        &mut self,
        f: &FnDecl,
        whole: &Expr,
        why: &str,
        hint: &str,
    ) {
        self.emit_fn_diag(
            f,
            "E_TYPE_MISMATCH",
            &whole.span,
            format!("`{}`: {}", whole.to_source(), why),
            None,
            hint.to_string(),
        );
    }

    pub(crate) fn check_pattern(
        &mut self,
        f: &FnDecl,
        st: &VerifyState,
        scrutinee: Option<&Type>,
        pattern: &Expr,
        seen: &mut HashSet<PatternKey>,
    ) {
        let Some(ty) = scrutinee.filter(|t| **t != Type::Infer) else {
            return;
        };
        let key = if let ExprKind::EnumVariant {
            enum_name, variant, ..
        } = &pattern.kind
        {
            match ty {
                Type::Enum(name) | Type::Generic { name, .. }
                    if self.canonical_enum_id(&f.crate_name, name)
                        == self.canonical_enum_id(&f.crate_name, enum_name) =>
                {
                    Some(PatternKey::Variant(variant.clone()))
                }
                _ => None,
            }
        } else {
            self.scalar_pattern(f, st, ty, pattern)
        };
        let Some(key) = key else {
            self.type_mismatch(
                f,
                &pattern.span,
                format!(
                    "pattern `{}` does not match scrutinee type `{}`",
                    pattern.to_source(),
                    ty.display()
                ),
            );
            return;
        };
        if !seen.insert(key) {
            self.emit_fn_diag(
                f,
                "E_DUPLICATE_PATTERN",
                &pattern.span,
                format!("duplicate match pattern `{}`", pattern.to_source()),
                None,
                "remove the repeated pattern".into(),
            );
        }
    }

    fn scalar_pattern(
        &mut self,
        f: &FnDecl,
        st: &VerifyState,
        ty: &Type,
        pattern: &Expr,
    ) -> Option<PatternKey> {
        let integer = |value| {
            let (lo, hi) = ty.int_bounds()?;
            (lo..=hi)
                .contains(&value)
                .then_some(PatternKey::Integer(value))
        };
        if let ExprKind::Bool(b) = pattern.kind {
            return (*ty == Type::Bool).then_some(PatternKey::Boolean(b));
        }
        if !ty.is_float() {
            if let Some(value) = pattern.pattern_integer() {
                return integer(value);
            }
        }
        let literal = word_ir::layout::is_numeric_literal(pattern);
        if !literal && !matches!(pattern.kind, ExprKind::Var(_) | ExprKind::Cast(..)) {
            return None;
        }
        let info = self.with_expr(None, |cx| cx.verify_expr_info(f, pattern, &mut st.clone()));
        let source = info.ty.as_ref()?;
        if ty.is_float() && (source.is_float() || literal && source.is_integer()) {
            let value = self.float_value(pattern, st, &HashMap::new())?.cast(ty)?;
            if let crate::float_order::FloatValue::Constant(n, _) = value {
                return Some(PatternKey::Float(if n == 0.0 { 0 } else { n.to_bits() }));
            }
        } else if source.is_integer() && ty.is_integer() {
            if let Some(value) = info.lin.as_ref().and_then(word_smt::LinExpr::as_const) {
                return integer(value);
            }
        } else if *ty == Type::Bool && source == ty {
            if let ExprKind::Var(name) = &pattern.kind {
                if !st.var_types.contains_key(name) {
                    if let Some(ConstVal::Bool(value)) = self.const_value(&f.crate_name, name) {
                        return Some(PatternKey::Boolean(value));
                    }
                }
            }
        } else {
            return None;
        }
        (source == ty || source.can_widen_to(ty)).then(|| PatternKey::Value(pattern.to_source()))
    }

    pub(crate) fn pattern_guard(
        &self,
        st: &VerifyState,
        scrutinee: &Expr,
        ty: Option<&Type>,
        value: Option<&word_smt::LinExpr>,
        pattern: &Expr,
    ) -> Option<word_smt::Formula> {
        let subst = HashMap::new();
        if let Some(ty) = ty.filter(|t| t.is_float()) {
            let lhs = self.float_value(scrutinee, st, &subst)?.cast(ty)?;
            let rhs = self.float_value(pattern, st, &subst)?.cast(ty)?;
            return crate::float_order::compare(BinOp::Eq, &lhs, &rhs);
        }
        let rhs = self.expr_to_lin(pattern, st, &subst)?;
        Some(word_smt::Formula::eq(value?.clone(), rhs))
    }
}
