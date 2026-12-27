use super::*;

pub(super) const MAX_RO_FIELD_DEPTH: usize = 16;
pub(super) const MAX_RO_FIELDS: usize = 2048;

pub(super) fn push_ro_field(
    ro_vars: &mut BTreeSet<String>,
    ro_fields: &mut BTreeMap<String, BTreeSet<String>>,
    var: &str,
    path: String,
) {
    if path.is_empty() || path.bytes().filter(|&b| b == b'.').count() >= MAX_RO_FIELD_DEPTH {
        ro_vars.insert(var.to_string());
        return;
    }
    let held = ro_fields.entry(var.to_string()).or_default();
    if held.len() < MAX_RO_FIELDS {
        held.insert(path);
    } else if !held.contains(&path) {
        ro_vars.insert(var.to_string());
    }
}

pub(super) fn extract_field_path(e: &Expr) -> Option<(String, Vec<String>)> {
    match &e.kind {
        ExprKind::Var(v) => Some((v.clone(), Vec::new())),
        ExprKind::FieldAccess(b, f) => {
            let (root, mut segs) = extract_field_path(b)?;
            segs.push(f.clone());
            Some((root, segs))
        }
        _ => None,
    }
}

pub(super) fn scan_ro_summary(
    f: &FnDecl,
    types: &TypeTables,
    fn_ret_tys: &HashMap<String, Type>,
    name_to_key: &BTreeMap<String, String>,
    summaries: &BTreeMap<String, FnSummary>,
) -> (RoReturn, BTreeMap<usize, RoWrite>) {
    let mut ro_vars = BTreeSet::new();
    let mut ro_fields: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut aliases = SliceAliases::default();
    let mut var_tys: HashMap<String, Type> = HashMap::new();
    for p in &f.params {
        var_tys.insert(p.name.clone(), p.ty.clone());
        if let Type::Struct(sn) | Type::Generic { name: sn, .. } = &p.ty {
            if let Some(fields) = types.view_fields.get(sn) {
                ro_fields.insert(p.name.clone(), fields.clone());
            }
        }
        if p.ownership == Ownership::View {
            ro_vars.insert(p.name.clone());
            if let Type::Struct(sn) | Type::Generic { name: sn, .. } = &p.ty {
                if types.struct_fields.contains_key(sn) {
                    if let Some(sf) = types.struct_slice_paths(sn).filter(|sf| !sf.is_empty()) {
                        ro_fields.insert(p.name.clone(), (*sf).clone());
                    }
                }
            }
        }
    }
    let mut ret_ro = RoReturn::None;
    let mut param_writes: BTreeMap<usize, RoWrite> = BTreeMap::new();
    let param_idx: HashMap<&str, usize> = f
        .params
        .iter()
        .enumerate()
        .map(|(i, p)| (p.name.as_str(), i))
        .collect();
    loop {
        let prev_v = ro_vars.len();
        let prev_f: usize = ro_fields.values().map(BTreeSet::len).sum();
        let prev_a = aliases.len();
        let prev_pw = param_writes.clone();
        let prev_rr = ret_ro.clone();
        scan_ro_stmts(
            &f.body,
            &f.crate_name,
            &f.ret_ty,
            &param_idx,
            types,
            fn_ret_tys,
            name_to_key,
            summaries,
            &mut var_tys,
            &mut ro_vars,
            &mut ro_fields,
            &mut aliases,
            &mut ret_ro,
            &mut param_writes,
        );
        let cur_ro: Vec<String> = ro_vars.iter().cloned().collect();
        for v in cur_ro {
            for peer in aliases.backing_peers(&v) {
                ro_vars.insert(peer.clone());
                if let Some(&pi) = param_idx.get(peer.as_str()) {
                    merge_ro_write(param_writes.entry(pi).or_default(), RoWrite::Whole);
                }
            }
        }
        let cur_f: usize = ro_fields.values().map(BTreeSet::len).sum();
        let cur_a = aliases.len();
        if ro_vars.len() == prev_v
            && cur_f == prev_f
            && cur_a == prev_a
            && param_writes == prev_pw
            && ret_ro == prev_rr
        {
            break;
        }
    }
    (ret_ro, param_writes)
}

pub(super) fn infer_ro_expr_ty(
    e: &Expr,
    crate_name: &str,
    var_tys: &HashMap<String, Type>,
    types: &TypeTables,
    fn_ret_tys: &HashMap<String, Type>,
    name_to_key: &BTreeMap<String, String>,
) -> Option<Type> {
    match &e.kind {
        ExprKind::Int(_) => Some(Type::I64),
        ExprKind::SpecInt(_) => Some(Type::U64),
        ExprKind::Float(_) => Some(Type::F64),
        ExprKind::Bool(_) => Some(Type::Bool),
        ExprKind::Str(_) => Some(Type::Slice(Box::new(Type::U8))),
        ExprKind::Unit => Some(Type::Unit),
        ExprKind::Cast(_, ty) => Some(ty.clone()),
        ExprKind::Var(v) => var_tys
            .get(v)
            .cloned()
            .or_else(|| types.const_ty(crate_name, v)),
        ExprKind::FieldAccess(base, field) => {
            let bty = infer_ro_expr_ty(base, crate_name, var_tys, types, fn_ret_tys, name_to_key)?;
            types.field_ty(&bty, field, crate_name)
        }
        ExprKind::Index(base, _) => {
            let bty = infer_ro_expr_ty(base, crate_name, var_tys, types, fn_ret_tys, name_to_key)?;
            match bty {
                Type::Slice(el) | Type::Array(el, _) | Type::NamedArray(el, _) => Some(*el),
                _ => None,
            }
        }
        ExprKind::StructLit {
            name,
            type_args,
            fields,
        } => Some(
            if type_args.is_empty() && word_ast::tuple_arity(name) == Some(fields.len()) {
                crate::types::inferred_tuple(
                    name,
                    fields
                        .iter()
                        .map(|(_, value)| {
                            infer_ro_expr_ty(
                                value,
                                crate_name,
                                var_tys,
                                types,
                                fn_ret_tys,
                                name_to_key,
                            )
                            .unwrap_or(Type::Infer)
                        })
                        .collect(),
                )
            } else if type_args.is_empty() {
                Type::Struct(name.clone())
            } else {
                Type::Generic {
                    name: name.clone(),
                    args: type_args.clone(),
                }
            },
        ),
        ExprKind::ArrayLit(xs) => {
            let first = xs.first()?;
            let el = infer_ro_expr_ty(first, crate_name, var_tys, types, fn_ret_tys, name_to_key)?;
            Some(Type::Array(Box::new(el), xs.len()))
        }
        ExprKind::ArrayRepeat(x, n) => {
            let el = infer_ro_expr_ty(x, crate_name, var_tys, types, fn_ret_tys, name_to_key)?;
            Some(Type::Array(Box::new(el), *n))
        }
        ExprKind::Call { callee, args, .. } => match callee.as_str() {
            "slice.len" | "fmt.float_byte" | "bits_u64_to_i64" => Some(Type::I64),
            "bits_i64_to_u64" => Some(Type::U64),
            "math.sqrt_f64" => Some(Type::F64),
            "bits.popcount" | "bits.clz" | "bits.ctz" => Some(Type::I64),
            "slice.load_u8" => Some(Type::U8),
            "slice.from_str" => Some(Type::Slice(Box::new(Type::U8))),
            "slice.from_array" => {
                let a0 = args.first()?;
                let bty =
                    infer_ro_expr_ty(a0, crate_name, var_tys, types, fn_ret_tys, name_to_key)?;
                match bty {
                    Type::Array(el, _) | Type::NamedArray(el, _) | Type::Slice(el) => {
                        Some(Type::Slice(el))
                    }
                    _ => None,
                }
            }
            "slice.sub" | "slice.subslice" => {
                let a0 = args.first()?;
                infer_ro_expr_ty(a0, crate_name, var_tys, types, fn_ret_tys, name_to_key)
            }
            "slice.get" => {
                let a0 = args.first()?;
                let bty =
                    infer_ro_expr_ty(a0, crate_name, var_tys, types, fn_ret_tys, name_to_key)?;
                match bty {
                    Type::Slice(el) | Type::Array(el, _) | Type::NamedArray(el, _) => Some(*el),
                    _ => None,
                }
            }
            _ => {
                let ck = resolve_callee_key(crate_name, callee, name_to_key)?;
                fn_ret_tys.get(&ck).cloned()
            }
        },
        _ => None,
    }
}

pub(super) fn expr_ty_cannot_hold_slice(
    e: &Expr,
    crate_name: &str,
    var_tys: &HashMap<String, Type>,
    types: &TypeTables,
    fn_ret_tys: &HashMap<String, Type>,
    name_to_key: &BTreeMap<String, String>,
) -> bool {
    if let Some(ty) = infer_ro_expr_ty(e, crate_name, var_tys, types, fn_ret_tys, name_to_key) {
        if !matches!(ty, Type::Infer | Type::TypeParam(_)) {
            return !types.may_contain_slice(&ty);
        }
    }
    false
}

#[allow(clippy::too_many_arguments)]
pub(super) fn expr_ro_info(
    e: &Expr,
    crate_name: &str,
    var_tys: &HashMap<String, Type>,
    types: &TypeTables,
    fn_ret_tys: &HashMap<String, Type>,
    name_to_key: &BTreeMap<String, String>,
    summaries: &BTreeMap<String, FnSummary>,
    ro_vars: &BTreeSet<String>,
    ro_fields: &BTreeMap<String, BTreeSet<String>>,
) -> (BTreeSet<String>, bool) {
    if expr_ty_cannot_hold_slice(e, crate_name, var_tys, types, fn_ret_tys, name_to_key) {
        return (BTreeSet::new(), false);
    }
    match &e.kind {
        ExprKind::Str(_) => (BTreeSet::new(), true),
        ExprKind::Var(v) => (
            ro_fields.get(v).cloned().unwrap_or_default(),
            ro_vars.contains(v),
        ),
        ExprKind::FieldAccess(base, field) => {
            let (bfs, bwhole) = expr_ro_info(
                base,
                crate_name,
                var_tys,
                types,
                fn_ret_tys,
                name_to_key,
                summaries,
                ro_vars,
                ro_fields,
            );
            if bwhole
                || matches!(infer_ro_expr_ty(base,crate_name,var_tys,types,fn_ret_tys,name_to_key),Some(Type::Struct(ref sn)| Type::Generic {name:ref sn,..}) if types.view_fields.get(sn).is_some_and(|fs|fs.contains(field)))
            {
                return (BTreeSet::new(), true);
            }
            let dot = format!("{}.", field);
            let mut out = BTreeSet::new();
            for rel in &bfs {
                if let Some(rest) = rel.strip_prefix(&dot) {
                    out.insert(rest.to_string());
                }
            }
            (out, bfs.contains(field))
        }
        ExprKind::Index(base, _) => {
            let (bf, bw) = expr_ro_info(
                base,
                crate_name,
                var_tys,
                types,
                fn_ret_tys,
                name_to_key,
                summaries,
                ro_vars,
                ro_fields,
            );
            (BTreeSet::new(), bw || !bf.is_empty())
        }
        ExprKind::ArrayLit(xs) => {
            let any = xs.iter().any(|x| {
                let (rf, w) = expr_ro_info(
                    x,
                    crate_name,
                    var_tys,
                    types,
                    fn_ret_tys,
                    name_to_key,
                    summaries,
                    ro_vars,
                    ro_fields,
                );
                w || !rf.is_empty()
            });
            (BTreeSet::new(), any)
        }
        ExprKind::ArrayRepeat(x, _) | ExprKind::ArrayRepeatConst(x, _) => {
            let (rf, w) = expr_ro_info(
                x,
                crate_name,
                var_tys,
                types,
                fn_ret_tys,
                name_to_key,
                summaries,
                ro_vars,
                ro_fields,
            );
            (BTreeSet::new(), w || !rf.is_empty())
        }
        ExprKind::EnumVariant {
            payload: Some(p), ..
        } => {
            let (rf, w) = expr_ro_info(
                p,
                crate_name,
                var_tys,
                types,
                fn_ret_tys,
                name_to_key,
                summaries,
                ro_vars,
                ro_fields,
            );
            (BTreeSet::new(), w || !rf.is_empty())
        }
        ExprKind::StructLit { name, fields, .. } => {
            let mut out = types.view_fields.get(name).cloned().unwrap_or_default();
            let mut widened = false;
            let pmap: HashMap<&str, &Expr> = fields.iter().map(|(k, v)| (k.as_str(), v)).collect();
            if let Some(decl) = types.struct_fields.get(name) {
                for (fname, fty, def_opt) in decl {
                    if let Some(init) = pmap.get(fname.as_str()).copied().or(def_opt.as_ref()) {
                        let (sub_fs, sub_w) = expr_ro_info(
                            init,
                            crate_name,
                            var_tys,
                            types,
                            fn_ret_tys,
                            name_to_key,
                            summaries,
                            ro_vars,
                            ro_fields,
                        );
                        let is_sub_struct = matches!(fty, Type::Struct(_))
                            || matches!(fty, Type::Generic { name: sub, .. } if types.struct_fields.contains_key(sub));
                        if is_sub_struct {
                            if sub_w {
                                if matches!(init.kind, ExprKind::StructLit { .. }) {
                                    widened = true;
                                } else if let Type::Struct(sn) | Type::Generic { name: sn, .. } =
                                    fty
                                {
                                    let collected: BTreeSet<String> = types
                                        .struct_slice_paths(sn)
                                        .map(|ps| {
                                            ps.iter().map(|p| format!("{}.{}", fname, p)).collect()
                                        })
                                        .unwrap_or_default();
                                    if collected.is_empty()
                                        || collected.iter().any(|p| {
                                            p.bytes().filter(|&b| b == b'.').count()
                                                >= MAX_RO_FIELD_DEPTH
                                        })
                                    {
                                        widened = true;
                                    } else {
                                        out.extend(collected);
                                    }
                                } else {
                                    widened = true;
                                }
                            }
                            for sub in sub_fs {
                                let p = format!("{}.{}", fname, sub);
                                if p.bytes().filter(|&b| b == b'.').count() < MAX_RO_FIELD_DEPTH {
                                    out.insert(p);
                                } else {
                                    widened = true;
                                }
                            }
                        } else if sub_w || !sub_fs.is_empty() {
                            out.insert(fname.clone());
                        }
                    }
                }
            }
            (out, widened)
        }
        ExprKind::IfExpr {
            then_body,
            else_body,
            ..
        } => {
            let mut out = BTreeSet::new();
            let mut whole = false;
            for body in [then_body, else_body] {
                if let Some(Stmt {
                    kind: StmtKind::Expr(ve),
                    ..
                }) = body.last()
                {
                    let (fs, w) = expr_ro_info(
                        ve,
                        crate_name,
                        var_tys,
                        types,
                        fn_ret_tys,
                        name_to_key,
                        summaries,
                        ro_vars,
                        ro_fields,
                    );
                    out.extend(fs);
                    whole |= w;
                }
            }
            (out, whole)
        }
        ExprKind::MatchExpr { arms, .. } => {
            let mut out = BTreeSet::new();
            let mut whole = false;
            for a in arms {
                let mut arm_tys = var_tys.clone();
                if let Some(ref b) = a.binding {
                    arm_tys.remove(b);
                }
                if let Some(Stmt {
                    kind: StmtKind::Expr(ve),
                    ..
                }) = a.body.last()
                {
                    let (fs, w) = expr_ro_info(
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
                    out.extend(fs);
                    whole |= w;
                }
            }
            (out, whole)
        }
        ExprKind::Call { callee, args, .. } => match callee.as_str() {
            "slice.from_str" | "os.env" | "os.argv" => (BTreeSet::new(), true),
            "slice.sub" | "slice.subslice" | "slice.from_array" | "slice.get" => {
                let any = args.first().is_some_and(|a| {
                    let (rf, w) = expr_ro_info(
                        a,
                        crate_name,
                        var_tys,
                        types,
                        fn_ret_tys,
                        name_to_key,
                        summaries,
                        ro_vars,
                        ro_fields,
                    );
                    w || !rf.is_empty()
                });
                (BTreeSet::new(), any)
            }
            _ => {
                if callee.starts_with("__iface::") {
                    return (BTreeSet::new(), true);
                }
                let mut out = BTreeSet::new();
                let mut whole = false;
                if let Some(ck) = resolve_callee_key(crate_name, callee, name_to_key) {
                    if let Some(csum) = summaries.get(&ck) {
                        match &csum.ret_ro {
                            RoReturn::StructFields(fs) => out.extend(fs.iter().cloned()),
                            RoReturn::Whole => whole = true,
                            RoReturn::None => {}
                        }
                    }
                }
                if !whole {
                    let any_arg_ro = args.iter().any(|a| {
                        let (rf, w) = expr_ro_info(
                            a,
                            crate_name,
                            var_tys,
                            types,
                            fn_ret_tys,
                            name_to_key,
                            summaries,
                            ro_vars,
                            ro_fields,
                        );
                        w || !rf.is_empty()
                    });
                    if any_arg_ro {
                        whole = true;
                    }
                }
                (out, whole)
            }
        },
        _ => (BTreeSet::new(), false),
    }
}
