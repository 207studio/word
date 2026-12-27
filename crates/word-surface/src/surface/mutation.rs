use std::collections::HashMap;

use word_ast::ast::*;

use super::{strip_qualifier, Mutations};

fn arms_mutate_var_with_map(arms: &[MatchArm], name: &str, mutated_params: Mutations<'_>) -> bool {
    arms.iter().any(|a| {
        a.pattern
            .as_ref()
            .is_some_and(|p| expr_mutates_var_with_map(p, name, mutated_params))
            || stmts_mutate_var_with_map(&a.body, name, mutated_params)
    })
}

pub(super) fn expr_mutates_var_with_map(
    expr: &Expr,
    name: &str,
    mutated_params: Mutations<'_>,
) -> bool {
    match &expr.kind {
        ExprKind::Call { callee, args, .. } => args.iter().enumerate().any(|(i, a)| {
            let arg_is_var = matches!(&a.kind, ExprKind::Var(v) if v == name)
                || place_root_name(a) == Some(name);
            let callee_mutates = mutated_params
                .params
                .get(callee)
                .and_then(|flags| flags.get(i))
                .copied()
                .unwrap_or(mutated_params.elements || !callee.contains('.'));
            (arg_is_var && callee_mutates) || expr_mutates_var_with_map(a, name, mutated_params)
        }),
        ExprKind::MethodCall { receiver, args, .. } => {
            place_root_name(receiver) == Some(name)
                || expr_mutates_var_with_map(receiver, name, mutated_params)
                || args.iter().any(|a| {
                    place_root_name(a) == Some(name)
                        || expr_mutates_var_with_map(a, name, mutated_params)
                })
        }
        ExprKind::BinOp(_, _, _) => {
            let mut cur = expr;
            let mut rights = Vec::new();
            while let ExprKind::BinOp(_, l, r) = &cur.kind {
                rights.push(r.as_ref());
                cur = l;
            }
            expr_mutates_var_with_map(cur, name, mutated_params)
                || rights
                    .into_iter()
                    .any(|r| expr_mutates_var_with_map(r, name, mutated_params))
        }
        ExprKind::Index(l, r) => {
            expr_mutates_var_with_map(l, name, mutated_params)
                || expr_mutates_var_with_map(r, name, mutated_params)
        }
        ExprKind::UnOp(_, e)
        | ExprKind::Cast(e, _)
        | ExprKind::FieldAccess(e, _)
        | ExprKind::Try(e)
        | ExprKind::ArrayRepeat(e, _)
        | ExprKind::ArrayRepeatConst(e, _) => expr_mutates_var_with_map(e, name, mutated_params),
        ExprKind::ArrayLit(es) => es
            .iter()
            .any(|e| expr_mutates_var_with_map(e, name, mutated_params)),
        ExprKind::StructLit { fields, .. } => fields
            .iter()
            .any(|(_, e)| expr_mutates_var_with_map(e, name, mutated_params)),
        ExprKind::EnumVariant { payload, .. } => payload
            .as_ref()
            .is_some_and(|p| expr_mutates_var_with_map(p, name, mutated_params)),
        ExprKind::IfExpr {
            cond,
            then_body,
            else_body,
        } => {
            expr_mutates_var_with_map(cond, name, mutated_params)
                || stmts_mutate_var_with_map(then_body, name, mutated_params)
                || stmts_mutate_var_with_map(else_body, name, mutated_params)
        }
        ExprKind::MatchExpr { scrutinee, arms } => {
            expr_mutates_var_with_map(scrutinee, name, mutated_params)
                || arms_mutate_var_with_map(arms, name, mutated_params)
        }
        _ => false,
    }
}

pub(crate) fn place_root_name(expr: &Expr) -> Option<&str> {
    match &expr.kind {
        ExprKind::Var(n) => Some(n.as_str()),
        ExprKind::FieldAccess(b, _) | ExprKind::Index(b, _) => place_root_name(b),
        _ => None,
    }
}

fn stmts_mutate_var_with_map(stmts: &[Stmt], name: &str, mutated_params: Mutations<'_>) -> bool {
    for s in stmts {
        match &s.kind {
            StmtKind::GhostLet { .. } => {}
            StmtKind::Assign { name: t, value } => {
                if t == name || expr_mutates_var_with_map(value, name, mutated_params) {
                    return true;
                }
            }
            StmtKind::FieldAssign { target, value, .. } => {
                if target == name || expr_mutates_var_with_map(value, name, mutated_params) {
                    return true;
                }
            }
            StmtKind::PlaceAssign { target, value } => {
                if (mutated_params.elements && place_root_name(target) == Some(name))
                    || expr_mutates_var_with_map(target, name, mutated_params)
                    || expr_mutates_var_with_map(value, name, mutated_params)
                {
                    return true;
                }
            }
            StmtKind::IndexAssign {
                array,
                fields: _,
                index,
                value,
            } => {
                if (mutated_params.elements && array == name)
                    || expr_mutates_var_with_map(index, name, mutated_params)
                    || expr_mutates_var_with_map(value, name, mutated_params)
                {
                    return true;
                }
            }
            StmtKind::Let {
                ownership: Ownership::Inout,
                value,
                ..
            } if place_root_name(value) == Some(name) => return true,
            StmtKind::Let { value, .. } | StmtKind::Return(value) | StmtKind::Expr(value) => {
                if expr_mutates_var_with_map(value, name, mutated_params) {
                    return true;
                }
            }
            StmtKind::LetMatch {
                scrutinee, arms, ..
            }
            | StmtKind::Match { scrutinee, arms } => {
                if (arms.iter().any(|arm| arm.inout) && place_root_name(scrutinee) == Some(name))
                    || expr_mutates_var_with_map(scrutinee, name, mutated_params)
                    || arms_mutate_var_with_map(arms, name, mutated_params)
                {
                    return true;
                }
            }
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                if expr_mutates_var_with_map(cond, name, mutated_params)
                    || stmts_mutate_var_with_map(then_body, name, mutated_params)
                    || stmts_mutate_var_with_map(else_body, name, mutated_params)
                {
                    return true;
                }
            }
            StmtKind::While {
                test_prefix,
                cond,
                body,
                ..
            } => {
                if stmts_mutate_var_with_map(test_prefix, name, mutated_params)
                    || expr_mutates_var_with_map(cond, name, mutated_params)
                    || stmts_mutate_var_with_map(body, name, mutated_params)
                {
                    return true;
                }
            }
            StmtKind::Transition { var, .. } | StmtKind::Consume { var } => {
                if var == name {
                    return true;
                }
            }
            StmtKind::Break | StmtKind::Continue => {}
        }
    }
    false
}

pub(super) fn compute_mutated_params(program: &Program) -> HashMap<String, Vec<bool>> {
    let mut map: HashMap<String, Vec<bool>> = HashMap::new();
    for builtin in [
        "min",
        "max",
        "sat_sub",
        "wrapping_add",
        "wrapping_sub",
        "wrapping_mul",
        "bits_i64_to_u64",
        "bits_u64_to_i64",
        "math.sqrt_f64",
        "bits.popcount",
        "bits.clz",
        "bits.ctz",
        "slice.len",
        "slice.get",
        "slice.sub",
        "slice.subslice",
        "slice.load_u8",
    ] {
        map.insert(builtin.to_string(), vec![false; 4]);
    }
    for f in &program.extern_fns {
        let flags: Vec<bool> = f
            .params
            .iter()
            .map(|p| !(p.ownership == Ownership::View || p.ty.is_numeric() || p.ty == Type::Bool))
            .collect();
        map.insert(f.name.clone(), flags);
    }
    let mut iface_impl_fns: HashMap<String, Vec<String>> = HashMap::new();
    for iface in &program.ifaces {
        let iface_bare = strip_qualifier(&iface.name);
        for m in &iface.methods {
            let key = format!("__iface::{}::{}", iface.name, m.name);
            let mut impls: Vec<String> = Vec::new();
            for imp in &program.iface_impls {
                if imp.iface_name == iface.name || strip_qualifier(&imp.iface_name) == iface_bare {
                    for (mname, fn_name) in &imp.method_fns {
                        if mname == &m.name {
                            impls.push(fn_name.clone());
                        }
                    }
                }
            }
            let flags: Vec<bool> = if impls.is_empty() {
                m.params
                    .iter()
                    .map(|p| {
                        !(p.ownership == Ownership::View || p.ty.is_numeric() || p.ty == Type::Bool)
                    })
                    .collect()
            } else {
                vec![false; m.params.len()]
            };
            map.insert(key.clone(), flags);
            if !impls.is_empty() {
                iface_impl_fns.insert(key, impls);
            }
        }
    }
    for f in &program.functions {
        let init: Vec<bool> = f
            .params
            .iter()
            .map(|p| {
                if p.ownership == Ownership::View || p.ty.is_numeric() || p.ty == Type::Bool {
                    false
                } else {
                    f.body.is_empty()
                }
            })
            .collect();
        map.entry(f.name.clone())
            .and_modify(|e| {
                if e.len() != init.len() {
                    e.iter_mut().for_each(|v| *v = true);
                } else {
                    for (a, &b) in e.iter_mut().zip(&init) {
                        *a |= b;
                    }
                }
            })
            .or_insert(init);
    }
    let mut changed = true;
    while changed {
        changed = false;
        for f in &program.functions {
            if f.body.is_empty() {
                continue;
            }
            let next: Vec<bool> = f
                .params
                .iter()
                .map(|p| {
                    if p.ownership == Ownership::View || p.ty.is_numeric() || p.ty == Type::Bool {
                        false
                    } else {
                        stmts_mutate_var_with_map(
                            &f.body,
                            &p.name,
                            Mutations {
                                params: &map,
                                elements: true,
                            },
                        )
                    }
                })
                .collect();
            if let Some(cur) = map.get_mut(&f.name) {
                for (a, b) in cur.iter_mut().zip(next) {
                    if b && !*a {
                        *a = true;
                        changed = true;
                    }
                }
            }
        }
        for (key, impl_fns) in &iface_impl_fns {
            let len = map.get(key).map(|v| v.len()).unwrap_or(0);
            let mut next = vec![false; len];
            for ifn in impl_fns {
                if let Some(iflags) = map.get(ifn) {
                    if iflags.len() != len {
                        next.fill(true);
                    } else {
                        for (a, &b) in next.iter_mut().zip(iflags) {
                            *a |= b;
                        }
                    }
                } else {
                    next.fill(true);
                }
            }
            if let Some(cur) = map.get_mut(key) {
                for (a, b) in cur.iter_mut().zip(next) {
                    if b && !*a {
                        *a = true;
                        changed = true;
                    }
                }
            }
        }
    }
    map
}
