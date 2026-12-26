use word_ast::ast::*;

use super::{strip_qualifier, TryKind};

pub(super) fn bool_if_arms(
    then_body: Vec<Stmt>,
    else_body: Vec<Stmt>,
    span: Span,
) -> Vec<MatchArm> {
    vec![
        MatchArm {
            pattern: Some(Expr {
                kind: ExprKind::Bool(true),
                span,
            }),
            binding: None,
            body: then_body,
        },
        MatchArm {
            pattern: None,
            binding: None,
            body: else_body,
        },
    ]
}

pub(super) fn classify_try_ret(ty: &Type) -> Option<(TryKind, String)> {
    let name = match ty {
        Type::Enum(n) | Type::Generic { name: n, .. } => n.as_str(),
        _ => return None,
    };
    let short = strip_qualifier(name);
    if short == "Option" {
        Some((TryKind::Option, name.to_string()))
    } else if short == "Result" {
        Some((TryKind::Result, name.to_string()))
    } else {
        None
    }
}

pub(super) fn is_place_expr(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Var(_) => true,
        ExprKind::FieldAccess(base, _) | ExprKind::Index(base, _) => is_place_expr(base),
        _ => false,
    }
}

pub(crate) fn needs_value_hoist(e: &Expr) -> bool {
    !matches!(
        e.kind,
        ExprKind::Int(_)
            | ExprKind::SpecInt(_)
            | ExprKind::RefSubject(_)
            | ExprKind::Float(_)
            | ExprKind::Bool(_)
            | ExprKind::Str(_)
            | ExprKind::Unit
    )
}

pub(crate) fn expr_has_control(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::IfExpr { .. } | ExprKind::MatchExpr { .. } | ExprKind::Try(_) => true,
        ExprKind::BinOp(_, _, _) => {
            let mut cur = e;
            let mut rights = Vec::new();
            while let ExprKind::BinOp(_, l, r) = &cur.kind {
                rights.push(r.as_ref());
                cur = l;
            }
            expr_has_control(cur) || rights.into_iter().any(expr_has_control)
        }
        ExprKind::Index(l, r) => expr_has_control(l) || expr_has_control(r),
        ExprKind::UnOp(_, x)
        | ExprKind::Cast(x, _)
        | ExprKind::ArrayRepeat(x, _)
        | ExprKind::ArrayRepeatConst(x, _)
        | ExprKind::FieldAccess(x, _) => expr_has_control(x),
        ExprKind::Call { args, .. } => args.iter().any(expr_has_control),
        ExprKind::MethodCall { receiver, args, .. } => {
            expr_has_control(receiver) || args.iter().any(expr_has_control)
        }
        ExprKind::ArrayLit(xs) => xs.iter().any(expr_has_control),
        ExprKind::StructLit { fields, .. } => fields.iter().any(|(_, v)| expr_has_control(v)),
        ExprKind::EnumVariant { payload, .. } => payload.as_deref().is_some_and(expr_has_control),
        ExprKind::Int(_)
        | ExprKind::SpecInt(_)
        | ExprKind::RefSubject(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Str(_)
        | ExprKind::Unit
        | ExprKind::Var(_)
        | ExprKind::NewResource { .. } => false,
    }
}
