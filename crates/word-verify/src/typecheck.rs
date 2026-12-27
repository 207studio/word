use word_ast::ast::*;

use crate::state::ExprInfo;
use crate::UnitCx;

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

    pub(crate) fn unknown_field(&mut self, f: &FnDecl, expr: &Expr, field: &str) {
        self.emit_fn_diag(
            f,
            "E_UNKNOWN_FIELD",
            &expr.span,
            format!("`{}` has no field `{}`", expr.to_source(), field),
            None,
            "read a field the value's struct declares".to_string(),
        );
    }

    /// A number, or a payload-free enum, which is its discriminant.
    fn is_scalar(&self, ty: &Type) -> bool {
        ty.is_numeric()
            || matches!(ty, Type::Enum(n) if self.enums.get(n).is_some_and(|v| v.values().all(|d| d.payload.is_none())))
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
            self.enum_comparison_error(&f.crate_name, op, (a.as_ref(), l), (b.as_ref(), r))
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

    pub(crate) fn check_pattern(&mut self, f: &FnDecl, scrutinee: Option<&Type>, pattern: &Expr) {
        if matches!(pattern.kind, ExprKind::Bool(_)) {
            if matches!(scrutinee, Some(t) if *t != Type::Bool && *t != Type::Infer) {
                self.type_mismatch(
                    f,
                    &pattern.span,
                    format!(
                        "boolean pattern `{}` requires a `bool` scrutinee, found `{}`",
                        pattern.to_source(),
                        scrutinee.unwrap().display()
                    ),
                );
            }
            return;
        }
        let ExprKind::EnumVariant { enum_name, .. } = &pattern.kind else {
            return;
        };
        let wrong = match scrutinee {
            Some(Type::Enum(name)) => {
                self.canonical_enum_id(&f.crate_name, name)
                    != self.canonical_enum_id(&f.crate_name, enum_name)
            }
            Some(Type::Generic { name, .. }) => {
                self.canonical_enum_id(&f.crate_name, name)
                    != self.canonical_enum_id(&f.crate_name, enum_name)
            }
            Some(Type::Infer) | None => false,
            Some(_) => true,
        };
        if wrong {
            self.type_mismatch(
                f,
                &pattern.span,
                format!(
                    "pattern `{}` does not match the scrutinee type",
                    pattern.to_source()
                ),
            );
        }
    }
}
