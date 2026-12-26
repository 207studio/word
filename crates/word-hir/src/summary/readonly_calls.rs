use super::*;

#[allow(clippy::too_many_arguments)]
pub(super) fn scan_ro_expr_calls(
    e: &Expr,
    crate_name: &str,
    ret_ty: &Type,
    param_idx: &HashMap<&str, usize>,
    types: &TypeTables,
    fn_ret_tys: &HashMap<String, Type>,
    name_to_key: &BTreeMap<String, String>,
    summaries: &BTreeMap<String, FnSummary>,
    var_tys: &mut HashMap<String, Type>,
    ro_vars: &mut BTreeSet<String>,
    ro_fields: &mut BTreeMap<String, BTreeSet<String>>,
    aliases: &mut SliceAliases,
    ret_ro: &mut RoReturn,
    param_writes: &mut BTreeMap<usize, RoWrite>,
) {
    match &e.kind {
        ExprKind::Call { callee, args, .. } => {
            for a in args {
                scan_ro_expr_calls(
                    a,
                    crate_name,
                    ret_ty,
                    param_idx,
                    types,
                    fn_ret_tys,
                    name_to_key,
                    summaries,
                    var_tys,
                    ro_vars,
                    ro_fields,
                    aliases,
                    ret_ro,
                    param_writes,
                );
            }
            if callee == "slice.set" && args.len() == 3 {
                let elem_is_scalar = expr_ty_cannot_hold_slice(
                    &args[2],
                    crate_name,
                    var_tys,
                    types,
                    fn_ret_tys,
                    name_to_key,
                );
                if !elem_is_scalar {
                    let (rf, whole) = expr_ro_info(
                        &args[2],
                        crate_name,
                        var_tys,
                        types,
                        fn_ret_tys,
                        name_to_key,
                        summaries,
                        ro_vars,
                        ro_fields,
                    );
                    if whole || !rf.is_empty() {
                        apply_ro_write_to_arg(
                            &args[0],
                            &RoWrite::Whole,
                            param_idx,
                            ro_vars,
                            ro_fields,
                            param_writes,
                        );
                    }
                }
            } else if let Some(ck) = resolve_callee_key(crate_name, callee, name_to_key) {
                if let Some(csum) = summaries.get(&ck) {
                    for (&pidx, pw) in &csum.param_ro_writes {
                        if let Some(arg) = args.get(pidx) {
                            apply_ro_write_to_arg(
                                arg,
                                pw,
                                param_idx,
                                ro_vars,
                                ro_fields,
                                param_writes,
                            );
                        }
                    }
                }
            }
        }
        ExprKind::MethodCall { receiver, args, .. } => {
            scan_ro_expr_calls(
                receiver,
                crate_name,
                ret_ty,
                param_idx,
                types,
                fn_ret_tys,
                name_to_key,
                summaries,
                var_tys,
                ro_vars,
                ro_fields,
                aliases,
                ret_ro,
                param_writes,
            );
            for a in args {
                scan_ro_expr_calls(
                    a,
                    crate_name,
                    ret_ty,
                    param_idx,
                    types,
                    fn_ret_tys,
                    name_to_key,
                    summaries,
                    var_tys,
                    ro_vars,
                    ro_fields,
                    aliases,
                    ret_ro,
                    param_writes,
                );
            }
        }
        ExprKind::BinOp(_, _, _) => {
            let mut cur = e;
            let mut rights = Vec::new();
            while let ExprKind::BinOp(_, l, r) = &cur.kind {
                rights.push(r.as_ref());
                cur = l;
            }
            scan_ro_expr_calls(
                cur,
                crate_name,
                ret_ty,
                param_idx,
                types,
                fn_ret_tys,
                name_to_key,
                summaries,
                var_tys,
                ro_vars,
                ro_fields,
                aliases,
                ret_ro,
                param_writes,
            );
            for r in rights.into_iter().rev() {
                scan_ro_expr_calls(
                    r,
                    crate_name,
                    ret_ty,
                    param_idx,
                    types,
                    fn_ret_tys,
                    name_to_key,
                    summaries,
                    var_tys,
                    ro_vars,
                    ro_fields,
                    aliases,
                    ret_ro,
                    param_writes,
                );
            }
        }
        ExprKind::Index(l, r) => {
            scan_ro_expr_calls(
                l,
                crate_name,
                ret_ty,
                param_idx,
                types,
                fn_ret_tys,
                name_to_key,
                summaries,
                var_tys,
                ro_vars,
                ro_fields,
                aliases,
                ret_ro,
                param_writes,
            );
            scan_ro_expr_calls(
                r,
                crate_name,
                ret_ty,
                param_idx,
                types,
                fn_ret_tys,
                name_to_key,
                summaries,
                var_tys,
                ro_vars,
                ro_fields,
                aliases,
                ret_ro,
                param_writes,
            );
        }
        ExprKind::UnOp(_, x)
        | ExprKind::Cast(x, _)
        | ExprKind::FieldAccess(x, _)
        | ExprKind::Try(x)
        | ExprKind::ArrayRepeat(x, _)
        | ExprKind::ArrayRepeatConst(x, _) => {
            scan_ro_expr_calls(
                x,
                crate_name,
                ret_ty,
                param_idx,
                types,
                fn_ret_tys,
                name_to_key,
                summaries,
                var_tys,
                ro_vars,
                ro_fields,
                aliases,
                ret_ro,
                param_writes,
            );
        }
        ExprKind::ArrayLit(xs) => {
            for x in xs {
                scan_ro_expr_calls(
                    x,
                    crate_name,
                    ret_ty,
                    param_idx,
                    types,
                    fn_ret_tys,
                    name_to_key,
                    summaries,
                    var_tys,
                    ro_vars,
                    ro_fields,
                    aliases,
                    ret_ro,
                    param_writes,
                );
            }
        }
        ExprKind::StructLit { fields, .. } => {
            for (_, v) in fields {
                scan_ro_expr_calls(
                    v,
                    crate_name,
                    ret_ty,
                    param_idx,
                    types,
                    fn_ret_tys,
                    name_to_key,
                    summaries,
                    var_tys,
                    ro_vars,
                    ro_fields,
                    aliases,
                    ret_ro,
                    param_writes,
                );
            }
        }
        ExprKind::EnumVariant {
            payload: Some(p), ..
        } => {
            scan_ro_expr_calls(
                p,
                crate_name,
                ret_ty,
                param_idx,
                types,
                fn_ret_tys,
                name_to_key,
                summaries,
                var_tys,
                ro_vars,
                ro_fields,
                aliases,
                ret_ro,
                param_writes,
            );
        }
        ExprKind::IfExpr {
            cond,
            then_body,
            else_body,
        } => {
            scan_ro_expr_calls(
                cond,
                crate_name,
                ret_ty,
                param_idx,
                types,
                fn_ret_tys,
                name_to_key,
                summaries,
                var_tys,
                ro_vars,
                ro_fields,
                aliases,
                ret_ro,
                param_writes,
            );
            let mut then_tys = var_tys.clone();
            scan_ro_stmts(
                then_body,
                crate_name,
                ret_ty,
                param_idx,
                types,
                fn_ret_tys,
                name_to_key,
                summaries,
                &mut then_tys,
                ro_vars,
                ro_fields,
                aliases,
                ret_ro,
                param_writes,
            );
            let mut else_tys = var_tys.clone();
            scan_ro_stmts(
                else_body,
                crate_name,
                ret_ty,
                param_idx,
                types,
                fn_ret_tys,
                name_to_key,
                summaries,
                &mut else_tys,
                ro_vars,
                ro_fields,
                aliases,
                ret_ro,
                param_writes,
            );
        }
        ExprKind::MatchExpr { scrutinee, arms } => {
            scan_ro_expr_calls(
                scrutinee,
                crate_name,
                ret_ty,
                param_idx,
                types,
                fn_ret_tys,
                name_to_key,
                summaries,
                var_tys,
                ro_vars,
                ro_fields,
                aliases,
                ret_ro,
                param_writes,
            );
            for a in arms {
                let mut arm_tys = var_tys.clone();
                if let Some(ref b) = a.binding {
                    arm_tys.remove(b);
                }
                scan_ro_stmts(
                    &a.body,
                    crate_name,
                    ret_ty,
                    param_idx,
                    types,
                    fn_ret_tys,
                    name_to_key,
                    summaries,
                    &mut arm_tys,
                    ro_vars,
                    ro_fields,
                    aliases,
                    ret_ro,
                    param_writes,
                );
            }
        }
        _ => {}
    }
}

fn apply_ro_write_to_arg(
    arg: &Expr,
    pw: &RoWrite,
    param_idx: &HashMap<&str, usize>,
    ro_vars: &mut BTreeSet<String>,
    ro_fields: &mut BTreeMap<String, BTreeSet<String>>,
    param_writes: &mut BTreeMap<usize, RoWrite>,
) {
    if matches!(pw, RoWrite::None) {
        return;
    }
    if let Some((root, segs)) = extract_field_path(arg) {
        let prefix = segs.join(".");
        match pw {
            RoWrite::Whole => {
                if prefix.is_empty() {
                    ro_vars.insert(root.clone());
                    if let Some(&pi) = param_idx.get(root.as_str()) {
                        merge_ro_write(param_writes.entry(pi).or_default(), RoWrite::Whole);
                    }
                } else {
                    push_ro_field(ro_vars, ro_fields, &root, prefix.clone());
                    if let Some(&pi) = param_idx.get(root.as_str()) {
                        if prefix.bytes().filter(|&b| b == b'.').count() >= MAX_RO_FIELD_DEPTH {
                            merge_ro_write(param_writes.entry(pi).or_default(), RoWrite::Whole);
                        } else {
                            let mut set = BTreeSet::new();
                            set.insert(prefix);
                            merge_ro_write(
                                param_writes.entry(pi).or_default(),
                                RoWrite::StructFields(set),
                            );
                        }
                    }
                }
            }
            RoWrite::StructFields(fs) => {
                let mut prefixed = BTreeSet::new();
                let mut overflowed = false;
                for sub in fs {
                    let full = if prefix.is_empty() {
                        sub.clone()
                    } else {
                        format!("{}.{}", prefix, sub)
                    };
                    if full.bytes().filter(|&b| b == b'.').count() >= MAX_RO_FIELD_DEPTH {
                        overflowed = true;
                        ro_vars.insert(root.clone());
                    } else {
                        push_ro_field(ro_vars, ro_fields, &root, full.clone());
                        prefixed.insert(full);
                    }
                }
                if let Some(&pi) = param_idx.get(root.as_str()) {
                    if overflowed {
                        merge_ro_write(param_writes.entry(pi).or_default(), RoWrite::Whole);
                    } else if !prefixed.is_empty() {
                        merge_ro_write(
                            param_writes.entry(pi).or_default(),
                            RoWrite::StructFields(prefixed),
                        );
                    }
                }
            }
            RoWrite::None => {}
        }
    } else if let Some(root) = root_var(arg) {
        ro_vars.insert(root.to_string());
        if let Some(&pi) = param_idx.get(root) {
            merge_ro_write(param_writes.entry(pi).or_default(), RoWrite::Whole);
        }
    }
}
