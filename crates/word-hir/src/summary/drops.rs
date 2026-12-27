use super::*;

pub(super) fn collect_fn_drop_nodes(f: &FnDecl, types: &TypeTables, out: &mut BTreeSet<String>) {
    let seen = &mut HashSet::new();
    for p in &f.params {
        if p.ownership != Ownership::View && !var_trivially_returned(&f.body, &p.name) {
            types.collect_drop_nodes(&p.ty, &f.crate_name, seen, out);
        }
    }
    collect_stmt_drop_nodes(&f.body, &f.crate_name, types, seen, out);
}

pub(super) fn collect_stmt_drop_nodes(
    stmts: &[Stmt],
    crate_name: &str,
    types: &TypeTables,
    seen: &mut HashSet<String>,
    out: &mut BTreeSet<String>,
) {
    for s in stmts {
        match &s.kind {
            StmtKind::Let { ty, value, .. } => {
                types.collect_drop_nodes(ty, crate_name, seen, out);
                collect_expr_drop_nodes(value, crate_name, types, seen, out);
            }
            StmtKind::LetMatch {
                ty,
                scrutinee,
                arms,
                ..
            } => {
                types.collect_drop_nodes(ty, crate_name, seen, out);
                collect_expr_drop_nodes(scrutinee, crate_name, types, seen, out);
                for a in arms {
                    collect_stmt_drop_nodes(&a.body, crate_name, types, seen, out);
                }
            }
            StmtKind::Assign { value, .. }
            | StmtKind::FieldAssign { value, .. }
            | StmtKind::Return(value)
            | StmtKind::Expr(value) => {
                collect_expr_drop_nodes(value, crate_name, types, seen, out);
            }
            StmtKind::PlaceAssign {
                target: index,
                value,
            }
            | StmtKind::IndexAssign { index, value, .. } => {
                collect_expr_drop_nodes(index, crate_name, types, seen, out);
                collect_expr_drop_nodes(value, crate_name, types, seen, out);
            }
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                collect_expr_drop_nodes(cond, crate_name, types, seen, out);
                collect_stmt_drop_nodes(then_body, crate_name, types, seen, out);
                collect_stmt_drop_nodes(else_body, crate_name, types, seen, out);
            }
            StmtKind::Match { scrutinee, arms } => {
                collect_expr_drop_nodes(scrutinee, crate_name, types, seen, out);
                for a in arms {
                    collect_stmt_drop_nodes(&a.body, crate_name, types, seen, out);
                }
            }
            StmtKind::While {
                test_prefix,
                cond,
                body,
                ..
            } => {
                collect_stmt_drop_nodes(test_prefix, crate_name, types, seen, out);
                collect_expr_drop_nodes(cond, crate_name, types, seen, out);
                collect_stmt_drop_nodes(body, crate_name, types, seen, out);
            }
            _ => {}
        }
    }
}

fn collect_expr_drop_nodes(
    e: &Expr,
    crate_name: &str,
    types: &TypeTables,
    seen: &mut HashSet<String>,
    out: &mut BTreeSet<String>,
) {
    match &e.kind {
        ExprKind::StructLit {
            name,
            fields,
            type_args,
        } => {
            let ty = if type_args.is_empty() {
                Type::Struct(name.clone())
            } else {
                Type::Generic {
                    name: name.clone(),
                    args: type_args.clone(),
                }
            };
            types.collect_drop_nodes(&ty, crate_name, seen, out);
            for (_, v) in fields {
                collect_expr_drop_nodes(v, crate_name, types, seen, out);
            }
        }
        ExprKind::EnumVariant {
            enum_name,
            payload,
            type_args,
            ..
        } => {
            let ty = if type_args.is_empty() {
                Type::Enum(enum_name.clone())
            } else {
                Type::Generic {
                    name: enum_name.clone(),
                    args: type_args.clone(),
                }
            };
            types.collect_drop_nodes(&ty, crate_name, seen, out);
            if let Some(p) = payload {
                collect_expr_drop_nodes(p, crate_name, types, seen, out);
            }
        }
        ExprKind::Call { args, .. } | ExprKind::ArrayLit(args) => {
            for a in args {
                collect_expr_drop_nodes(a, crate_name, types, seen, out);
            }
        }
        ExprKind::MethodCall { receiver, args, .. } => {
            collect_expr_drop_nodes(receiver, crate_name, types, seen, out);
            for a in args {
                collect_expr_drop_nodes(a, crate_name, types, seen, out);
            }
        }
        ExprKind::BinOp(_, _, _) => {
            let mut cur = e;
            let mut rights = Vec::new();
            while let ExprKind::BinOp(_, l, r) = &cur.kind {
                rights.push(r.as_ref());
                cur = l;
            }
            collect_expr_drop_nodes(cur, crate_name, types, seen, out);
            for r in rights.into_iter().rev() {
                collect_expr_drop_nodes(r, crate_name, types, seen, out);
            }
        }
        ExprKind::Index(l, r) => {
            collect_expr_drop_nodes(l, crate_name, types, seen, out);
            collect_expr_drop_nodes(r, crate_name, types, seen, out);
        }
        ExprKind::UnOp(_, x)
        | ExprKind::Cast(x, _)
        | ExprKind::FieldAccess(x, _)
        | ExprKind::Try(x)
        | ExprKind::ArrayRepeat(x, _)
        | ExprKind::ArrayRepeatConst(x, _) => {
            collect_expr_drop_nodes(x, crate_name, types, seen, out);
        }
        ExprKind::IfExpr {
            cond,
            then_body,
            else_body,
        } => {
            collect_expr_drop_nodes(cond, crate_name, types, seen, out);
            collect_stmt_drop_nodes(then_body, crate_name, types, seen, out);
            collect_stmt_drop_nodes(else_body, crate_name, types, seen, out);
        }
        ExprKind::MatchExpr { scrutinee, arms } => {
            collect_expr_drop_nodes(scrutinee, crate_name, types, seen, out);
            for a in arms {
                collect_stmt_drop_nodes(&a.body, crate_name, types, seen, out);
            }
        }
        _ => {}
    }
}

pub(super) fn collect_implicit_drop_effects(
    f: &FnDecl,
    drop_info: &DropInfo,
    out_effects: &mut BTreeSet<String>,
) {
    for p in &f.params {
        if p.ownership != Ownership::View {
            let effs = drop_info.effects(&p.ty);
            if !effs.is_empty() && !var_trivially_returned(&f.body, &p.name) {
                for eff in effs {
                    out_effects.insert(eff);
                }
            }
        }
    }
    collect_stmt_drop_effects(&f.body, drop_info, out_effects);
}

fn var_trivially_returned(stmts: &[Stmt], name: &str) -> bool {
    matches!(
        stmts,
        [Stmt {
            kind: StmtKind::Return(Expr {
                kind: ExprKind::Var(v),
                ..
            }),
            ..
        }] if v == name
    )
}

fn collect_stmt_drop_effects(
    stmts: &[Stmt],
    drop_info: &DropInfo,
    out_effects: &mut BTreeSet<String>,
) {
    for s in stmts {
        match &s.kind {
            StmtKind::Let { ty, value, .. } => {
                for eff in drop_info.effects(ty) {
                    out_effects.insert(eff);
                }
                collect_expr_drop_effects(value, drop_info, out_effects);
            }
            StmtKind::LetMatch {
                ty,
                scrutinee,
                arms,
                ..
            } => {
                for eff in drop_info.effects(ty) {
                    out_effects.insert(eff);
                }
                collect_expr_drop_effects(scrutinee, drop_info, out_effects);
                for a in arms {
                    collect_stmt_drop_effects(&a.body, drop_info, out_effects);
                }
            }
            StmtKind::Assign { value, .. }
            | StmtKind::FieldAssign { value, .. }
            | StmtKind::Return(value)
            | StmtKind::Expr(value) => collect_expr_drop_effects(value, drop_info, out_effects),
            StmtKind::PlaceAssign {
                target: index,
                value,
            }
            | StmtKind::IndexAssign { index, value, .. } => {
                collect_expr_drop_effects(index, drop_info, out_effects);
                collect_expr_drop_effects(value, drop_info, out_effects);
            }
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                collect_expr_drop_effects(cond, drop_info, out_effects);
                collect_stmt_drop_effects(then_body, drop_info, out_effects);
                collect_stmt_drop_effects(else_body, drop_info, out_effects);
            }
            StmtKind::Match { scrutinee, arms } => {
                collect_expr_drop_effects(scrutinee, drop_info, out_effects);
                for a in arms {
                    collect_stmt_drop_effects(&a.body, drop_info, out_effects);
                }
            }
            StmtKind::While {
                test_prefix,
                cond,
                body,
                ..
            } => {
                collect_stmt_drop_effects(test_prefix, drop_info, out_effects);
                collect_expr_drop_effects(cond, drop_info, out_effects);
                collect_stmt_drop_effects(body, drop_info, out_effects);
            }
            _ => {}
        }
    }
}

fn collect_expr_drop_effects(e: &Expr, drop_info: &DropInfo, out_effects: &mut BTreeSet<String>) {
    match &e.kind {
        ExprKind::StructLit {
            name,
            fields,
            type_args,
        } => {
            let ty = if type_args.is_empty() {
                Type::Struct(name.clone())
            } else {
                Type::Generic {
                    name: name.clone(),
                    args: type_args.clone(),
                }
            };
            for eff in drop_info.effects(&ty) {
                out_effects.insert(eff);
            }
            for (_, v) in fields {
                collect_expr_drop_effects(v, drop_info, out_effects);
            }
        }
        ExprKind::EnumVariant {
            enum_name,
            payload,
            type_args,
            ..
        } => {
            let ty = if type_args.is_empty() {
                Type::Enum(enum_name.clone())
            } else {
                Type::Generic {
                    name: enum_name.clone(),
                    args: type_args.clone(),
                }
            };
            for eff in drop_info.effects(&ty) {
                out_effects.insert(eff);
            }
            if let Some(p) = payload {
                collect_expr_drop_effects(p, drop_info, out_effects);
            }
        }
        ExprKind::Call { args, .. } | ExprKind::ArrayLit(args) => {
            for a in args {
                collect_expr_drop_effects(a, drop_info, out_effects);
            }
        }
        ExprKind::MethodCall { receiver, args, .. } => {
            collect_expr_drop_effects(receiver, drop_info, out_effects);
            for a in args {
                collect_expr_drop_effects(a, drop_info, out_effects);
            }
        }
        ExprKind::BinOp(_, _, _) => {
            let mut cur = e;
            let mut rights = Vec::new();
            while let ExprKind::BinOp(_, l, r) = &cur.kind {
                rights.push(r.as_ref());
                cur = l;
            }
            collect_expr_drop_effects(cur, drop_info, out_effects);
            for r in rights.into_iter().rev() {
                collect_expr_drop_effects(r, drop_info, out_effects);
            }
        }
        ExprKind::Index(l, r) => {
            collect_expr_drop_effects(l, drop_info, out_effects);
            collect_expr_drop_effects(r, drop_info, out_effects);
        }
        ExprKind::UnOp(_, x)
        | ExprKind::Cast(x, _)
        | ExprKind::FieldAccess(x, _)
        | ExprKind::Try(x)
        | ExprKind::ArrayRepeat(x, _)
        | ExprKind::ArrayRepeatConst(x, _) => {
            collect_expr_drop_effects(x, drop_info, out_effects);
        }
        ExprKind::IfExpr {
            cond,
            then_body,
            else_body,
        } => {
            collect_expr_drop_effects(cond, drop_info, out_effects);
            collect_stmt_drop_effects(then_body, drop_info, out_effects);
            collect_stmt_drop_effects(else_body, drop_info, out_effects);
        }
        ExprKind::MatchExpr { scrutinee, arms } => {
            collect_expr_drop_effects(scrutinee, drop_info, out_effects);
            for a in arms {
                collect_stmt_drop_effects(&a.body, drop_info, out_effects);
            }
        }
        _ => {}
    }
}
