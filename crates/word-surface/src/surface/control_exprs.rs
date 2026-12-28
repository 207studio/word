use word_ast::ast::*;

pub(super) fn bool_if_arms(
    then_body: Vec<Stmt>,
    else_body: Vec<Stmt>,
    span: Span,
) -> Vec<MatchArm> {
    vec![
        MatchArm {
            origin: Default::default(),
            inout: false,
            pattern: Some(Expr {
                kind: ExprKind::Bool(true),
                span,
            }),
            binding: None,
            body: then_body,
        },
        MatchArm {
            origin: Default::default(),
            inout: false,
            pattern: None,
            binding: None,
            body: else_body,
        },
    ]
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

pub(super) fn snapshot_boundary(callee: &str, args: &[Expr]) -> Option<usize> {
    if args.len() < 2 || !is_static_instance_name(callee) {
        return None;
    }
    let params = std::collections::HashMap::new();
    let mutations = super::Mutations {
        params: &params,
        elements: true,
    };
    let mut roots = std::collections::BTreeSet::new();
    let mut last = None;
    for (i, arg) in args.iter().enumerate() {
        let root = super::place_root_name(arg);
        if roots.iter().any(|&name| {
            root == Some(name) || super::expr_mutates_var_with_map(arg, name, mutations)
        }) {
            last = Some(i);
        }
        roots.extend(root);
    }
    last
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
        ExprKind::Quantifier { .. } => false,
        ExprKind::Index(l, r) => expr_has_control(l) || expr_has_control(r),
        ExprKind::UnOp(_, x)
        | ExprKind::Cast(x, _)
        | ExprKind::ArrayRepeat(x, _)
        | ExprKind::ArrayRepeatConst(x, _)
        | ExprKind::FieldAccess(x, _) => expr_has_control(x),
        ExprKind::Call { callee, args, .. } => {
            args.iter().any(expr_has_control) || snapshot_boundary(callee, args).is_some()
        }
        ExprKind::MethodCall { receiver, args, .. } => {
            expr_has_control(receiver) || args.iter().any(expr_has_control)
        }
        ExprKind::ArrayLit(xs) => xs.iter().any(expr_has_control),
        ExprKind::StructLit { fields, .. } => fields.iter().any(|(_, v)| expr_has_control(v)),
        ExprKind::EnumVariant { payload, .. } => payload.as_deref().is_some_and(expr_has_control),
        ExprKind::Closure(_)
        | ExprKind::Int(_)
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
