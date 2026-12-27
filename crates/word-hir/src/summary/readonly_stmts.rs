use super::*;

#[allow(clippy::too_many_arguments)]
pub(super) fn scan_ro_stmts(
    stmts: &[Stmt],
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
    for s in stmts {
        match &s.kind {
            StmtKind::Let {
                name,
                ownership,
                ty,
                value,
                ..
            } => {
                scan_ro_expr_calls(
                    value,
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
                let resolved_ty = if *ty != Type::Infer {
                    Some(ty.clone())
                } else {
                    infer_ro_expr_ty(value, crate_name, var_tys, types, fn_ret_tys, name_to_key)
                };
                if let Some(rt) = resolved_ty {
                    var_tys.insert(name.clone(), rt);
                } else {
                    var_tys.remove(name);
                }
                aliases.bind(name, value, false, &|_| Vec::new());
                let (rf, whole) = expr_ro_info(
                    value,
                    crate_name,
                    var_tys,
                    types,
                    fn_ret_tys,
                    name_to_key,
                    summaries,
                    ro_vars,
                    ro_fields,
                );
                if *ownership == Ownership::View || whole {
                    ro_vars.insert(name.clone());
                }
                for path in rf {
                    push_ro_field(ro_vars, ro_fields, name, path);
                }
            }
            StmtKind::Assign { name, value } => {
                scan_ro_expr_calls(
                    value,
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
                aliases.bind(name, value, false, &|_| Vec::new());
                let (rf, whole) = expr_ro_info(
                    value,
                    crate_name,
                    var_tys,
                    types,
                    fn_ret_tys,
                    name_to_key,
                    summaries,
                    ro_vars,
                    ro_fields,
                );
                if whole {
                    ro_vars.insert(name.clone());
                    if let Some(&pi) = param_idx.get(name.as_str()) {
                        merge_ro_write(param_writes.entry(pi).or_default(), RoWrite::Whole);
                    }
                }
                if !rf.is_empty() {
                    let mut clean = BTreeSet::new();
                    let mut overflowed = false;
                    for path in rf {
                        if path.is_empty()
                            || path.bytes().filter(|&b| b == b'.').count() >= MAX_RO_FIELD_DEPTH
                        {
                            overflowed = true;
                            ro_vars.insert(name.clone());
                        } else {
                            push_ro_field(ro_vars, ro_fields, name, path.clone());
                            clean.insert(path);
                        }
                    }
                    if let Some(&pi) = param_idx.get(name.as_str()) {
                        if overflowed {
                            merge_ro_write(param_writes.entry(pi).or_default(), RoWrite::Whole);
                        } else if !clean.is_empty() {
                            merge_ro_write(
                                param_writes.entry(pi).or_default(),
                                RoWrite::StructFields(clean),
                            );
                        }
                    }
                }
            }
            StmtKind::FieldAssign {
                target,
                fields,
                value,
            } => {
                scan_ro_expr_calls(
                    value,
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
                let rel = fields.join(".");
                let (rf, is_ro) = expr_ro_info(
                    value,
                    crate_name,
                    var_tys,
                    types,
                    fn_ret_tys,
                    name_to_key,
                    summaries,
                    ro_vars,
                    ro_fields,
                );
                if is_ro {
                    push_ro_field(ro_vars, ro_fields, target, rel.clone());
                    if let Some(&pi) = param_idx.get(target.as_str()) {
                        if rel.is_empty()
                            || rel.bytes().filter(|&b| b == b'.').count() >= MAX_RO_FIELD_DEPTH
                        {
                            merge_ro_write(param_writes.entry(pi).or_default(), RoWrite::Whole);
                        } else {
                            let mut set = BTreeSet::new();
                            set.insert(rel.clone());
                            merge_ro_write(
                                param_writes.entry(pi).or_default(),
                                RoWrite::StructFields(set),
                            );
                        }
                    }
                }
                if !rf.is_empty() {
                    let mut prefixed = BTreeSet::new();
                    let mut overflowed = false;
                    for sub in rf {
                        let p = if rel.is_empty() {
                            sub
                        } else {
                            format!("{}.{}", rel, sub)
                        };
                        if p.bytes().filter(|&b| b == b'.').count() >= MAX_RO_FIELD_DEPTH {
                            overflowed = true;
                            ro_vars.insert(target.clone());
                        } else {
                            push_ro_field(ro_vars, ro_fields, target, p.clone());
                            prefixed.insert(p);
                        }
                    }
                    if let Some(&pi) = param_idx.get(target.as_str()) {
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
            }
            StmtKind::PlaceAssign { target, value } => {
                for expr in [target, value] {
                    scan_ro_expr_calls(
                        expr,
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
                if let Some(root) = root_var(target) {
                    let (rf, whole) = expr_ro_info(
                        value,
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
                        ro_vars.insert(root.to_owned());
                        if let Some(&pi) = param_idx.get(root) {
                            merge_ro_write(param_writes.entry(pi).or_default(), RoWrite::Whole);
                        }
                    }
                }
            }
            StmtKind::IndexAssign {
                array,
                index,
                value,
                ..
            } => {
                scan_ro_expr_calls(
                    index,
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
                    value,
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
                let arr_elem_is_scalar = var_tys.get(array).is_some_and(|t| match t {
                    Type::Slice(el) | Type::Array(el, _) | Type::NamedArray(el, _)
                        if !matches!(el.as_ref(), Type::Infer | Type::TypeParam(_)) =>
                    {
                        !types.may_contain_slice(el)
                    }
                    _ => false,
                });
                if !arr_elem_is_scalar {
                    let (rf, whole) = expr_ro_info(
                        value,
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
                        ro_vars.insert(array.clone());
                        if let Some(&pi) = param_idx.get(array.as_str()) {
                            merge_ro_write(param_writes.entry(pi).or_default(), RoWrite::Whole);
                        }
                    }
                }
            }
            StmtKind::Expr(e) => {
                scan_ro_expr_calls(
                    e,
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
            StmtKind::If {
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
            StmtKind::While {
                test_prefix,
                cond,
                body,
                ..
            } => {
                let mut test_tys = var_tys.clone();
                scan_ro_stmts(
                    test_prefix,
                    crate_name,
                    ret_ty,
                    param_idx,
                    types,
                    fn_ret_tys,
                    name_to_key,
                    summaries,
                    &mut test_tys,
                    ro_vars,
                    ro_fields,
                    aliases,
                    ret_ro,
                    param_writes,
                );
                scan_ro_expr_calls(
                    cond,
                    crate_name,
                    ret_ty,
                    param_idx,
                    types,
                    fn_ret_tys,
                    name_to_key,
                    summaries,
                    &mut test_tys,
                    ro_vars,
                    ro_fields,
                    aliases,
                    ret_ro,
                    param_writes,
                );
                let mut body_tys = var_tys.clone();
                scan_ro_stmts(
                    body,
                    crate_name,
                    ret_ty,
                    param_idx,
                    types,
                    fn_ret_tys,
                    name_to_key,
                    summaries,
                    &mut body_tys,
                    ro_vars,
                    ro_fields,
                    aliases,
                    ret_ro,
                    param_writes,
                );
            }
            StmtKind::Match { scrutinee, arms } => {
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
                let (scr_rf, scr_whole) = expr_ro_info(
                    scrutinee,
                    crate_name,
                    var_tys,
                    types,
                    fn_ret_tys,
                    name_to_key,
                    summaries,
                    ro_vars,
                    ro_fields,
                );
                let scr_ro = scr_whole || !scr_rf.is_empty();
                for a in arms {
                    let mut arm_tys = var_tys.clone();
                    if let Some(ref b) = a.binding {
                        arm_tys.remove(b);
                        if scr_ro {
                            ro_vars.insert(b.clone());
                        }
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
            StmtKind::LetMatch {
                name,
                ownership,
                ty,
                scrutinee,
                arms,
                ..
            } => {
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
                let (scr_rf, scr_whole) = expr_ro_info(
                    scrutinee,
                    crate_name,
                    var_tys,
                    types,
                    fn_ret_tys,
                    name_to_key,
                    summaries,
                    ro_vars,
                    ro_fields,
                );
                let scr_ro = scr_whole || !scr_rf.is_empty();
                for a in arms {
                    let mut arm_tys = var_tys.clone();
                    if let Some(ref b) = a.binding {
                        arm_tys.remove(b);
                        if scr_ro {
                            ro_vars.insert(b.clone());
                        }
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
                    if let Some(Stmt {
                        kind: StmtKind::Expr(ve),
                        ..
                    }) = a.body.last()
                    {
                        let (rf, whole) = expr_ro_info(
                            ve,
                            crate_name,
                            &arm_tys,
                            types,
                            fn_ret_tys,
                            name_to_key,
                            summaries,
                            ro_vars,
                            ro_fields,
                        );
                        if whole {
                            ro_vars.insert(name.clone());
                        }
                        for path in rf {
                            push_ro_field(ro_vars, ro_fields, name, path);
                        }
                    }
                }
                if *ty != Type::Infer {
                    var_tys.insert(name.clone(), ty.clone());
                } else {
                    var_tys.remove(name);
                }
                if *ownership == Ownership::View {
                    ro_vars.insert(name.clone());
                }
            }
            StmtKind::Return(expr) => {
                scan_ro_expr_calls(
                    expr,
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
                let is_struct_ret = matches!(ret_ty, Type::Struct(_))
                    || matches!(ret_ty, Type::Generic { name, .. } if types.struct_fields.contains_key(name));
                if is_struct_ret {
                    let (rf, whole) = expr_ro_info(
                        expr,
                        crate_name,
                        var_tys,
                        types,
                        fn_ret_tys,
                        name_to_key,
                        summaries,
                        ro_vars,
                        ro_fields,
                    );
                    if whole {
                        merge_ro_return(ret_ro, RoReturn::Whole);
                    } else if !rf.is_empty() {
                        merge_ro_return(ret_ro, RoReturn::StructFields(rf));
                    }
                } else if types.may_contain_slice(ret_ty) {
                    let (rf, whole) = expr_ro_info(
                        expr,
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
                        merge_ro_return(ret_ro, RoReturn::Whole);
                    }
                }
            }
            _ => {}
        }
    }
}
