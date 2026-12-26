use super::*;

pub(super) fn scan_param_mutations(
    f: &FnDecl,
    name_to_key: &BTreeMap<String, String>,
    summaries: &BTreeMap<String, FnSummary>,
) -> BTreeSet<usize> {
    let mut out = BTreeSet::new();
    let param_idx: HashMap<&str, usize> = f
        .params
        .iter()
        .enumerate()
        .map(|(i, p)| (p.name.as_str(), i))
        .collect();
    if f.body.is_empty() {
        for (i, p) in f.params.iter().enumerate() {
            if p.ownership != Ownership::View && !p.ty.is_numeric() && p.ty != Type::Bool {
                out.insert(i);
            }
        }
        return out;
    }
    scan_stmts_mut(
        &f.body,
        &f.crate_name,
        &param_idx,
        name_to_key,
        summaries,
        &mut out,
    );
    out
}

fn scan_stmts_mut(
    stmts: &[Stmt],
    crate_name: &str,
    param_idx: &HashMap<&str, usize>,
    name_to_key: &BTreeMap<String, String>,
    summaries: &BTreeMap<String, FnSummary>,
    out: &mut BTreeSet<usize>,
) {
    for s in stmts {
        match &s.kind {
            StmtKind::GhostLet { .. } => {}
            StmtKind::Assign { name, value } => {
                if let Some(&i) = param_idx.get(name.as_str()) {
                    out.insert(i);
                }
                scan_expr_mut(value, crate_name, param_idx, name_to_key, summaries, out);
            }
            StmtKind::FieldAssign { target, value, .. } => {
                if let Some(&i) = param_idx.get(target.as_str()) {
                    out.insert(i);
                }
                scan_expr_mut(value, crate_name, param_idx, name_to_key, summaries, out);
            }
            StmtKind::IndexAssign {
                array,
                index,
                value,
                ..
            } => {
                if let Some(&i) = param_idx.get(array.as_str()) {
                    out.insert(i);
                }
                scan_expr_mut(index, crate_name, param_idx, name_to_key, summaries, out);
                scan_expr_mut(value, crate_name, param_idx, name_to_key, summaries, out);
            }
            StmtKind::Let { value, .. } | StmtKind::Return(value) | StmtKind::Expr(value) => {
                scan_expr_mut(value, crate_name, param_idx, name_to_key, summaries, out);
            }
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                scan_expr_mut(cond, crate_name, param_idx, name_to_key, summaries, out);
                scan_stmts_mut(
                    then_body,
                    crate_name,
                    param_idx,
                    name_to_key,
                    summaries,
                    out,
                );
                scan_stmts_mut(
                    else_body,
                    crate_name,
                    param_idx,
                    name_to_key,
                    summaries,
                    out,
                );
            }
            StmtKind::While {
                test_prefix,
                cond,
                body,
                ..
            } => {
                scan_stmts_mut(
                    test_prefix,
                    crate_name,
                    param_idx,
                    name_to_key,
                    summaries,
                    out,
                );
                scan_expr_mut(cond, crate_name, param_idx, name_to_key, summaries, out);
                scan_stmts_mut(body, crate_name, param_idx, name_to_key, summaries, out);
            }
            StmtKind::Match { scrutinee, arms }
            | StmtKind::LetMatch {
                scrutinee, arms, ..
            } => {
                scan_expr_mut(
                    scrutinee,
                    crate_name,
                    param_idx,
                    name_to_key,
                    summaries,
                    out,
                );
                for a in arms {
                    scan_stmts_mut(&a.body, crate_name, param_idx, name_to_key, summaries, out);
                }
            }
            StmtKind::Transition { var, .. } | StmtKind::Consume { var } => {
                if let Some(&i) = param_idx.get(var.as_str()) {
                    out.insert(i);
                }
            }
            StmtKind::Break | StmtKind::Continue => {}
        }
    }
}

fn scan_expr_mut(
    e: &Expr,
    crate_name: &str,
    param_idx: &HashMap<&str, usize>,
    name_to_key: &BTreeMap<String, String>,
    summaries: &BTreeMap<String, FnSummary>,
    out: &mut BTreeSet<usize>,
) {
    match &e.kind {
        ExprKind::Call { callee, args, .. } => {
            if matches!(callee.as_str(), "slice.set" | "slice.store_u8") {
                if let Some(root) = args.first().and_then(root_var) {
                    if let Some(&i) = param_idx.get(root) {
                        out.insert(i);
                    }
                }
            } else if let Some(ck) = resolve_callee_key(crate_name, callee, name_to_key) {
                if let Some(csum) = summaries.get(&ck) {
                    for (ai, arg) in args.iter().enumerate() {
                        if csum.mutates_params.contains(&ai) {
                            if let Some(root) = root_var(arg) {
                                if let Some(&pi) = param_idx.get(root) {
                                    out.insert(pi);
                                }
                            }
                        }
                    }
                }
            } else if callee.starts_with("__iface::") {
                for arg in args {
                    if let Some(root) = root_var(arg) {
                        if let Some(&pi) = param_idx.get(root) {
                            out.insert(pi);
                        }
                    }
                }
            }
            for a in args {
                scan_expr_mut(a, crate_name, param_idx, name_to_key, summaries, out);
            }
        }
        ExprKind::BinOp(_, _, _) => {
            let mut cur = e;
            let mut rights = Vec::new();
            while let ExprKind::BinOp(_, l, r) = &cur.kind {
                rights.push(r.as_ref());
                cur = l;
            }
            scan_expr_mut(cur, crate_name, param_idx, name_to_key, summaries, out);
            for r in rights.into_iter().rev() {
                scan_expr_mut(r, crate_name, param_idx, name_to_key, summaries, out);
            }
        }
        ExprKind::Index(l, r) => {
            scan_expr_mut(l, crate_name, param_idx, name_to_key, summaries, out);
            scan_expr_mut(r, crate_name, param_idx, name_to_key, summaries, out);
        }
        ExprKind::UnOp(_, x)
        | ExprKind::Cast(x, _)
        | ExprKind::FieldAccess(x, _)
        | ExprKind::Try(x)
        | ExprKind::ArrayRepeat(x, _)
        | ExprKind::ArrayRepeatConst(x, _) => {
            scan_expr_mut(x, crate_name, param_idx, name_to_key, summaries, out);
        }
        ExprKind::ArrayLit(xs) => {
            for x in xs {
                scan_expr_mut(x, crate_name, param_idx, name_to_key, summaries, out);
            }
        }
        ExprKind::StructLit { fields, .. } => {
            for (_, v) in fields {
                scan_expr_mut(v, crate_name, param_idx, name_to_key, summaries, out);
            }
        }
        ExprKind::EnumVariant {
            payload: Some(p), ..
        } => {
            scan_expr_mut(p, crate_name, param_idx, name_to_key, summaries, out);
        }
        _ => {}
    }
}
