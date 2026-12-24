use word_ast::ast::*;

use crate::state::ExprInfo;
use crate::Verifier;

fn base(name: &str) -> &str {
    name.rsplit("::").next().unwrap_or(name)
}

/// The type of a value as far as the verifier knows it; string literals are byte slices.
pub(crate) fn known_type(info: &ExprInfo, expr: &Expr) -> Option<Type> {
    match &expr.kind {
        ExprKind::Str(_) => Some(Type::Slice(Box::new(Type::U8))),
        _ => info.ty.clone().filter(|t| *t != Type::Infer),
    }
}

/// False when a value of type `value` can never be stored in a `target`.
pub(crate) fn assignable(target: &Type, value: &Type) -> bool {
    match (target, value) {
        (Type::Unit, v) => *v == Type::Unit,
        (Type::Bool, v) => *v == Type::Bool,
        (t, v) if t.is_numeric() => !matches!(v, Type::Bool | Type::Unit | Type::Struct(_) | Type::Slice(_) | Type::Array(..)),
        (Type::Struct(a), Type::Struct(b)) | (Type::Enum(a), Type::Enum(b)) => base(a) == base(b),
        (Type::Struct(_) | Type::Enum(_), v) => !(v.is_numeric() || matches!(v, Type::Bool | Type::Unit | Type::Slice(_) | Type::Array(..))),
        (Type::Slice(_), v) => !(v.is_numeric() || matches!(v, Type::Bool | Type::Unit | Type::Struct(_) | Type::Enum(_))),
        _ => *value != Type::Unit,
    }
}

impl<'a> Verifier<'a> {
    pub(crate) fn unknown_field(&mut self, f: &FnDecl, expr: &Expr, field: &str) {
        self.emit_fn_diag(
            f,
            "E_UNKNOWN_FIELD",
            &expr.span,
            format!("`{}` has no field `{}`", expr.to_source(), field),
            None,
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
        if known_type(info, expr).is_some_and(|t| t != Type::Bool) {
            self.type_mismatch(f, &expr.span, format!("condition `{}` is not a `bool`", expr.to_source()));
        }
    }

    pub(crate) fn require_numeric(&mut self, f: &FnDecl, info: &ExprInfo, expr: &Expr) {
        if known_type(info, expr).is_some_and(|t| !self.is_scalar(&t)) {
            self.type_mismatch(f, &expr.span, format!("`{}` is not a number", expr.to_source()));
        }
    }

    /// Operands of `op` must both be numbers, or be compared with a value of the same type.
    pub(crate) fn check_operands(&mut self, f: &FnDecl, op: BinOp, whole: &Expr, (li, l): (&ExprInfo, &Expr), (ri, r): (&ExprInfo, &Expr)) {
        let (a, b) = (known_type(li, l), known_type(ri, r));
        let equality = matches!(op, BinOp::Eq | BinOp::Ne);
        let ordering = matches!(op, BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge);
        if !equality && !ordering {
            self.require_numeric(f, li, l);
            self.require_numeric(f, ri, r);
            return;
        }
        let comparable = |t: &Type| t.is_numeric() || matches!(t, Type::Enum(_)) || equality && *t == Type::Bool;
        let same_kind = match (&a, &b) {
            (Some(a), Some(b)) => {
                let mixed = self.is_scalar(a) && b.is_numeric() || a.is_numeric() && self.is_scalar(b);
                mixed || assignable(a, b) && assignable(b, a)
            }
            _ => true,
        };
        if !same_kind || [&a, &b].into_iter().flatten().any(|t| !comparable(t)) {
            self.type_mismatch(f, &whole.span, format!("operands of `{}` cannot be compared", whole.to_source()));
        }
    }

    pub(crate) fn check_pattern(&mut self, f: &FnDecl, scrutinee: Option<&Type>, pattern: &Expr) {
        let ExprKind::EnumVariant { enum_name, .. } = &pattern.kind else { return };
        let wrong = match scrutinee {
            Some(Type::Enum(name)) => base(name) != base(enum_name),
            Some(Type::Infer) | None => false,
            Some(_) => true,
        };
        if wrong {
            self.type_mismatch(f, &pattern.span, format!("pattern `{}` does not match the scrutinee type", pattern.to_source()));
        }
    }
}
