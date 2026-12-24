use std::collections::{BTreeMap, HashMap, HashSet};

use word_ast::ast::*;

#[derive(Clone, Copy)]
enum TryKind {
    Option,
    Result,
}

struct ParamPlaceMap {
    fn_copy_scalar: HashMap<String, Vec<bool>>,
    fn_non_mutated_copy_ret: HashMap<String, Vec<bool>>,
    fn_owned_non_mutated_copy_ret: HashMap<String, Vec<bool>>,
    fn_not_inout: HashMap<String, Vec<bool>>,
    fn_ret_tys: HashMap<String, Type>,
    fn_sigs_ctrl: HashMap<String, (Vec<String>, Vec<Type>, Type)>,
    struct_fields: HashMap<String, (Vec<String>, HashMap<String, Type>)>,
    struct_ctrl_defaults: HashMap<String, Vec<(String, Expr)>>,
    enum_payloads: HashMap<(String, String), (Vec<String>, Type)>,
    method_not_inout: HashMap<String, Vec<bool>>,
    iface_view_tp_idx: HashMap<String, Vec<Option<usize>>>,
    iface_copy_tp_idx: HashMap<String, Vec<Option<usize>>>,
    non_pod: HashSet<String>,
    slice_carrying: HashSet<String>,
}

fn strip_module_path(name: &str) -> &str {
    name.rsplit("::").next().unwrap_or(name)
}

fn collect_non_pod_types(program: &Program) -> (HashSet<String>, HashSet<String>) {
    let mut non_pod: HashSet<String> = HashSet::new();
    let mut slice_carrying: HashSet<String> = HashSet::new();
    for d in &program.drops {
        non_pod.insert(d.type_name.clone());
        if d.type_name.contains("::") {
            non_pod.insert(strip_module_path(&d.type_name).to_string());
        }
    }
    let mut changed = true;
    while changed {
        changed = false;
        for s in &program.structs {
            if !non_pod.contains(&s.name)
                && s.fields.iter().any(|(_, ty)| !is_pod_hoistable_ty(ty, &non_pod))
            {
                non_pod.insert(s.name.clone());
                if s.name.contains("::") {
                    non_pod.insert(strip_module_path(&s.name).to_string());
                }
                changed = true;
            }
            if !slice_carrying.contains(&s.name)
                && s.fields
                    .iter()
                    .any(|(_, ty)| ty_has_slice_ref(ty, &slice_carrying))
            {
                slice_carrying.insert(s.name.clone());
                if s.name.contains("::") {
                    slice_carrying.insert(strip_module_path(&s.name).to_string());
                }
                changed = true;
            }
        }
        for e in &program.enums {
            if !non_pod.contains(&e.name)
                && e.variants
                    .iter()
                    .filter_map(|v| v.payload.as_ref())
                    .any(|ty| !is_pod_hoistable_ty(ty, &non_pod))
            {
                non_pod.insert(e.name.clone());
                if e.name.contains("::") {
                    non_pod.insert(strip_module_path(&e.name).to_string());
                }
                changed = true;
            }
            if !slice_carrying.contains(&e.name)
                && e.variants
                    .iter()
                    .filter_map(|v| v.payload.as_ref())
                    .any(|ty| ty_has_slice_ref(ty, &slice_carrying))
            {
                slice_carrying.insert(e.name.clone());
                if e.name.contains("::") {
                    slice_carrying.insert(strip_module_path(&e.name).to_string());
                }
                changed = true;
            }
        }
    }
    (non_pod, slice_carrying)
}

fn ty_has_slice_ref(ty: &Type, slice_carrying: &HashSet<String>) -> bool {
    match ty {
        Type::Slice(_) | Type::TypeParam(_) | Type::Infer | Type::Resource { .. } => true,
        Type::Array(e, _) | Type::NamedArray(e, _) => ty_has_slice_ref(e, slice_carrying),
        Type::Struct(n) | Type::Enum(n) => slice_carrying.contains(n),
        Type::Generic { name, args } => {
            slice_carrying.contains(name) || args.iter().any(|a| ty_has_slice_ref(a, slice_carrying))
        }
        _ => false,
    }
}

fn is_pod_hoistable_ty(ty: &Type, non_pod: &HashSet<String>) -> bool {
    match ty {
        Type::Bool | Type::Unit => true,
        t if t.is_numeric() => true,
        Type::Slice(_) => true,
        Type::Resource { .. } | Type::TypeParam(_) | Type::Infer => false,
        Type::Array(e, _) | Type::NamedArray(e, _) => is_pod_hoistable_ty(e, non_pod),
        Type::Struct(n) | Type::Enum(n) => !non_pod.contains(n),
        Type::Generic { name, args } => {
            !non_pod.contains(name) && args.iter().all(|a| is_pod_hoistable_ty(a, non_pod))
        }
        _ => false,
    }
}

fn is_pure_value_pod(ty: &Type, non_pod: &HashSet<String>, slice_carrying: &HashSet<String>) -> bool {
    is_pod_hoistable_ty(ty, non_pod) && !ty_has_slice_ref(ty, slice_carrying)
}

fn expr_mutates_var_with_map(
    expr: &Expr,
    name: &str,
    mutated_params: &HashMap<String, Vec<bool>>,
) -> bool {
    match &expr.kind {
        ExprKind::Call { callee, args, .. } => args.iter().enumerate().any(|(i, a)| {
            let arg_is_var = matches!(&a.kind, ExprKind::Var(v) if v == name)
                || place_root_name(a) == Some(name);
            let callee_mutates = mutated_params
                .get(callee)
                .and_then(|flags| flags.get(i))
                .copied()
                .unwrap_or(true);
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
                || arms
                    .iter()
                    .any(|a| stmts_mutate_var_with_map(&a.body, name, mutated_params))
        }
        _ => false,
    }
}

fn place_root_name(expr: &Expr) -> Option<&str> {
    match &expr.kind {
        ExprKind::Var(n) => Some(n.as_str()),
        ExprKind::FieldAccess(b, _) | ExprKind::Index(b, _) => place_root_name(b),
        _ => None,
    }
}

fn stmts_mutate_var_with_map(
    stmts: &[Stmt],
    name: &str,
    mutated_params: &HashMap<String, Vec<bool>>,
) -> bool {
    for s in stmts {
        match &s.kind {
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
            StmtKind::IndexAssign {
                array,
                index,
                value,
            } => {
                if array == name
                    || expr_mutates_var_with_map(index, name, mutated_params)
                    || expr_mutates_var_with_map(value, name, mutated_params)
                {
                    return true;
                }
            }
            StmtKind::Let { value, .. } | StmtKind::Return(value) | StmtKind::Expr(value) => {
                if expr_mutates_var_with_map(value, name, mutated_params) {
                    return true;
                }
            }
            StmtKind::LetMatch {
                scrutinee, arms, ..
            }
            | StmtKind::Match { scrutinee, arms } => {
                if expr_mutates_var_with_map(scrutinee, name, mutated_params)
                    || arms
                        .iter()
                        .any(|a| stmts_mutate_var_with_map(&a.body, name, mutated_params))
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
            StmtKind::While { cond, body, .. } => {
                if expr_mutates_var_with_map(cond, name, mutated_params)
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
            StmtKind::Break => {}
        }
    }
    false
}

fn compute_mutated_params(program: &Program) -> HashMap<String, Vec<bool>> {
    let mut map: HashMap<String, Vec<bool>> = HashMap::new();
    for builtin in [
        "min",
        "max",
        "sat_sub",
        "wrapping_add",
        "wrapping_sub",
        "wrapping_mul",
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
                        stmts_mutate_var_with_map(&f.body, &p.name, &map)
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

impl ParamPlaceMap {
    fn from_program(program: &Program) -> Self {
        let (non_pod, slice_carrying) = collect_non_pod_types(program);
        let mutated_params = compute_mutated_params(program);
        let mut fn_copy_scalar: HashMap<String, Vec<bool>> = HashMap::new();
        let mut fn_non_mutated_copy_ret: HashMap<String, Vec<bool>> = HashMap::new();
        let mut fn_owned_non_mutated_copy_ret: HashMap<String, Vec<bool>> = HashMap::new();
        let mut fn_not_inout: HashMap<String, Vec<bool>> = HashMap::new();
        let mut fn_ret_tys: HashMap<String, Type> = HashMap::new();
        let mut fn_sigs_ctrl: HashMap<String, (Vec<String>, Vec<Type>, Type)> = HashMap::new();
        let mut struct_fields: HashMap<String, (Vec<String>, HashMap<String, Type>)> = HashMap::new();
        let mut struct_ctrl_defaults: HashMap<String, Vec<(String, Expr)>> = HashMap::new();
        let mut enum_payloads: HashMap<(String, String), (Vec<String>, Type)> = HashMap::new();
        let mut method_not_inout: HashMap<String, Vec<bool>> = HashMap::new();
        for s in &program.structs {
            let fmap: HashMap<String, Type> = s.fields.iter().cloned().collect();
            struct_fields.insert(s.name.clone(), (s.type_params.clone(), fmap.clone()));
            if s.name.contains("::") {
                let bare = strip_module_path(&s.name).to_string();
                struct_fields.entry(bare).or_insert_with(|| (s.type_params.clone(), fmap));
            }
            let mut ctrl_defs = Vec::new();
            for (i, (fname, _)) in s.fields.iter().enumerate() {
                if let Some(Some(def)) = s.defaults.get(i) {
                    if expr_has_control(def) {
                        ctrl_defs.push((fname.clone(), def.clone()));
                    }
                }
            }
            if !ctrl_defs.is_empty() {
                struct_ctrl_defaults.insert(s.name.clone(), ctrl_defs.clone());
                if s.name.contains("::") {
                    struct_ctrl_defaults
                        .entry(strip_module_path(&s.name).to_string())
                        .or_insert(ctrl_defs);
                }
            }
        }
        for e in &program.enums {
            for v in &e.variants {
                if let Some(ref pty) = v.payload {
                    enum_payloads.insert(
                        (e.name.clone(), v.name.clone()),
                        (e.type_params.clone(), pty.clone()),
                    );
                    if e.name.contains("::") {
                        let bare = strip_module_path(&e.name).to_string();
                        enum_payloads
                            .entry((bare, v.name.clone()))
                            .or_insert_with(|| (e.type_params.clone(), pty.clone()));
                    }
                }
            }
        }
        for builtin in [
            "min",
            "max",
            "sat_sub",
            "wrapping_add",
            "wrapping_sub",
            "wrapping_mul",
        ] {
            fn_copy_scalar.insert(builtin.to_string(), vec![true, true]);
            fn_non_mutated_copy_ret.insert(builtin.to_string(), vec![true, true]);
            fn_owned_non_mutated_copy_ret.insert(builtin.to_string(), vec![true, true]);
            fn_not_inout.insert(builtin.to_string(), vec![true, true]);
        }
        let merge_and = |map: &mut HashMap<String, Vec<bool>>, name: &str, flags: Vec<bool>| {
            map.entry(name.to_string())
                .and_modify(|e| {
                    if e.len() != flags.len() {
                        e.iter_mut().for_each(|v| *v = false);
                    } else {
                        for (a, &b) in e.iter_mut().zip(&flags) {
                            *a &= b;
                        }
                    }
                })
                .or_insert(flags);
        };
        let is_scalar = |p: &Param| {
            p.ownership == Ownership::Copy && (p.ty.is_numeric() || p.ty == Type::Bool)
        };
        let has_copy_bound = |bounds: &[(String, Vec<TypeBound>)], tp: &str| {
            bounds
                .iter()
                .any(|(t, bs)| t == tp && bs.iter().any(|b| b.iface == "Copy"))
        };
        for f in &program.functions {
            let muts = mutated_params.get(&f.name);
            let flags: Vec<bool> = f
                .params
                .iter()
                .enumerate()
                .map(|(i, p)| {
                    let is_mut = muts.and_then(|v| v.get(i)).copied().unwrap_or(true);
                    if is_scalar(p) {
                        true
                    } else if f.ret_ownership == Ownership::Copy {
                        match (&p.ty, p.ownership) {
                            (Type::TypeParam(tp), Ownership::View) => {
                                has_copy_bound(&f.type_bounds, tp)
                            }
                            (Type::TypeParam(tp), Ownership::Copy) => {
                                has_copy_bound(&f.type_bounds, tp) && !f.body.is_empty() && !is_mut
                            }
                            (ty, Ownership::View) if is_pod_hoistable_ty(ty, &non_pod) => true,
                            (ty, Ownership::Copy) if is_pure_value_pod(ty, &non_pod, &slice_carrying) => true,
                            (ty, Ownership::Copy) if is_pod_hoistable_ty(ty, &non_pod) => {
                                !f.body.is_empty() && !is_mut
                            }
                            _ => false,
                        }
                    } else {
                        false
                    }
                })
                .collect();
            merge_and(&mut fn_copy_scalar, &f.name, flags);
            let non_mut_flags: Vec<bool> = f
                .params
                .iter()
                .enumerate()
                .map(|(i, p)| {
                    let is_mut = muts.and_then(|v| v.get(i)).copied().unwrap_or(true);
                    p.ownership != Ownership::Inout
                        && f.ret_ownership == Ownership::Copy
                        && (p.ownership == Ownership::View || (!f.body.is_empty() && !is_mut))
                })
                .collect();
            merge_and(&mut fn_non_mutated_copy_ret, &f.name, non_mut_flags);
            let owned_non_mut_flags: Vec<bool> = f
                .params
                .iter()
                .enumerate()
                .map(|(i, p)| {
                    let is_mut = muts.and_then(|v| v.get(i)).copied().unwrap_or(true);
                    p.ownership == Ownership::Copy
                        && f.ret_ownership == Ownership::Copy
                        && !f.body.is_empty()
                        && !is_mut
                })
                .collect();
            merge_and(&mut fn_owned_non_mutated_copy_ret, &f.name, owned_non_mut_flags);
            let not_inout: Vec<bool> = f
                .params
                .iter()
                .map(|p| p.ownership != Ownership::Inout)
                .collect();
            merge_and(&mut fn_not_inout, &f.name, not_inout.clone());
            if let Some(ref mname) = f.method_name {
                merge_and(&mut method_not_inout, mname, not_inout);
            }
            fn_ret_tys.entry(f.name.clone()).or_insert_with(|| f.ret_ty.clone());
            fn_sigs_ctrl.entry(f.name.clone()).or_insert_with(|| {
                (
                    f.type_params.clone(),
                    f.params.iter().map(|p| p.ty.clone()).collect(),
                    f.ret_ty.clone(),
                )
            });
        }
        for f in &program.extern_fns {
            fn_ret_tys.entry(f.name.clone()).or_insert_with(|| f.ret_ty.clone());
            fn_sigs_ctrl.entry(f.name.clone()).or_insert_with(|| {
                (
                    Vec::new(),
                    f.params.iter().map(|p| p.ty.clone()).collect(),
                    f.ret_ty.clone(),
                )
            });
            let flags: Vec<bool> = f.params.iter().map(is_scalar).collect();
            merge_and(&mut fn_copy_scalar, &f.name, flags);
            let non_mut: Vec<bool> = f
                .params
                .iter()
                .map(|p| is_scalar(p) || p.ownership == Ownership::View)
                .collect();
            merge_and(&mut fn_non_mutated_copy_ret, &f.name, non_mut);
            let owned_non_mut: Vec<bool> = f.params.iter().map(is_scalar).collect();
            merge_and(&mut fn_owned_non_mutated_copy_ret, &f.name, owned_non_mut);
            let not_inout: Vec<bool> = f
                .params
                .iter()
                .map(|p| p.ownership != Ownership::Inout)
                .collect();
            merge_and(&mut fn_not_inout, &f.name, not_inout);
        }
        let mut iface_view_tp_idx: HashMap<String, Vec<Option<usize>>> = HashMap::new();
        let mut iface_copy_tp_idx: HashMap<String, Vec<Option<usize>>> = HashMap::new();
        for iface in &program.ifaces {
            for m in &iface.methods {
                let key = format!("__iface::{}::{}", iface.name, m.name);
                let flags: Vec<bool> = m
                    .params
                    .iter()
                    .map(|p| {
                        is_scalar(p)
                            || (m.ret_ownership == Ownership::Copy
                                && p.ownership == Ownership::View
                                && is_pod_hoistable_ty(&p.ty, &non_pod))
                    })
                    .collect();
                merge_and(&mut fn_copy_scalar, &key, flags);
                let muts = mutated_params.get(&key);
                let non_mut: Vec<bool> = m
                    .params
                    .iter()
                    .enumerate()
                    .map(|(i, p)| {
                        let is_mut = muts.and_then(|v| v.get(i)).copied().unwrap_or(true);
                        p.ownership != Ownership::Inout
                            && m.ret_ownership == Ownership::Copy
                            && (is_scalar(p) || p.ownership == Ownership::View || !is_mut)
                    })
                    .collect();
                merge_and(&mut fn_non_mutated_copy_ret, &key, non_mut);
                let owned_non_mut: Vec<bool> = m
                    .params
                    .iter()
                    .enumerate()
                    .map(|(i, p)| {
                        let is_mut = muts.and_then(|v| v.get(i)).copied().unwrap_or(true);
                        p.ownership == Ownership::Copy
                            && m.ret_ownership == Ownership::Copy
                            && (is_scalar(p) || !is_mut)
                    })
                    .collect();
                merge_and(&mut fn_owned_non_mutated_copy_ret, &key, owned_non_mut);
                let not_inout: Vec<bool> = m
                    .params
                    .iter()
                    .map(|p| p.ownership != Ownership::Inout)
                    .collect();
                merge_and(&mut fn_not_inout, &key, not_inout.clone());
                merge_and(&mut method_not_inout, &m.name, not_inout);
                fn_ret_tys.entry(key.clone()).or_insert_with(|| m.ret_ty.clone());
                let mut tps = vec!["Self".to_string()];
                tps.extend(iface.type_params.iter().cloned());
                fn_sigs_ctrl.entry(key.clone()).or_insert_with(|| {
                    (
                        tps,
                        m.params.iter().map(|p| p.ty.clone()).collect(),
                        m.ret_ty.clone(),
                    )
                });
                let tp_pos = |ty: &Type| -> Option<usize> {
                    if let Type::TypeParam(tp) = ty {
                        if tp == "Self" {
                            return Some(0);
                        }
                        if let Some(pos) = iface.type_params.iter().position(|x| x == tp) {
                            return Some(pos + 1);
                        }
                    }
                    None
                };
                let view_idxs: Vec<Option<usize>> = m
                    .params
                    .iter()
                    .map(|p| {
                        if m.ret_ownership == Ownership::Copy && p.ownership == Ownership::View {
                            tp_pos(&p.ty)
                        } else {
                            None
                        }
                    })
                    .collect();
                let copy_idxs: Vec<Option<usize>> = m
                    .params
                    .iter()
                    .map(|p| {
                        if m.ret_ownership == Ownership::Copy && p.ownership == Ownership::Copy {
                            tp_pos(&p.ty)
                        } else {
                            None
                        }
                    })
                    .collect();
                iface_view_tp_idx.insert(key.clone(), view_idxs);
                iface_copy_tp_idx.insert(key, copy_idxs);
            }
        }
        Self {
            fn_copy_scalar,
            fn_non_mutated_copy_ret,
            fn_owned_non_mutated_copy_ret,
            fn_not_inout,
            fn_ret_tys,
            fn_sigs_ctrl,
            struct_fields,
            struct_ctrl_defaults,
            enum_payloads,
            method_not_inout,
            iface_view_tp_idx,
            iface_copy_tp_idx,
            non_pod,
            slice_carrying,
        }
    }

    fn method_arg_is_not_inout(&self, method: &str, idx: usize) -> bool {
        self.method_not_inout
            .get(method)
            .and_then(|v| v.get(idx))
            .copied()
            .unwrap_or(false)
    }

    fn fn_arg_is_not_inout(&self, callee: &str, idx: usize) -> bool {
        self.fn_not_inout
            .get(callee)
            .and_then(|v| v.get(idx))
            .copied()
            .unwrap_or(false)
    }

    fn fn_arg_is_copy_scalar(&self, callee: &str, idx: usize) -> bool {
        self.fn_copy_scalar
            .get(callee)
            .and_then(|v| v.get(idx))
            .copied()
            .unwrap_or(false)
    }

    fn fn_arg_is_non_mutated(&self, callee: &str, idx: usize) -> bool {
        self.fn_non_mutated_copy_ret
            .get(callee)
            .and_then(|v| v.get(idx))
            .copied()
            .unwrap_or(false)
    }

    fn fn_arg_is_owned_non_mutated(&self, callee: &str, idx: usize) -> bool {
        self.fn_owned_non_mutated_copy_ret
            .get(callee)
            .and_then(|v| v.get(idx))
            .copied()
            .unwrap_or(false)
    }

    fn iface_arg_is_hoistable_copy(
        &self,
        callee: &str,
        idx: usize,
        type_args: &[Type],
        copy_tps: &HashSet<String>,
    ) -> bool {
        if let Some(ta_idx) = self
            .iface_view_tp_idx
            .get(callee)
            .and_then(|v| v.get(idx))
            .copied()
            .flatten()
        {
            if let Some(ty) = type_args.get(ta_idx) {
                return match ty {
                    Type::TypeParam(tp) => copy_tps.contains(tp),
                    other => is_pod_hoistable_ty(other, &self.non_pod),
                };
            }
        }
        if let Some(ta_idx) = self
            .iface_copy_tp_idx
            .get(callee)
            .and_then(|v| v.get(idx))
            .copied()
            .flatten()
        {
            if let Some(ty) = type_args.get(ta_idx) {
                return ty.is_numeric() || *ty == Type::Bool;
            }
        }
        false
    }
}

struct ControlDesugar<'a> {
    next_id: usize,
    ret_try: Option<(TryKind, String)>,
    places: &'a ParamPlaceMap,
    used_names: HashSet<String>,
    copy_tps: HashSet<String>,
    var_tys: HashMap<String, Type>,
}

impl<'a> ControlDesugar<'a> {
    fn new(
        ret_ty: &Type,
        places: &'a ParamPlaceMap,
        used_names: HashSet<String>,
        copy_tps: HashSet<String>,
        var_tys: HashMap<String, Type>,
    ) -> Self {
        Self {
            next_id: 0,
            ret_try: classify_try_ret(ret_ty),
            places,
            used_names,
            copy_tps,
            var_tys,
        }
    }

    fn caller_place_ty(&self, expr: &Expr) -> Option<Type> {
        match &expr.kind {
            ExprKind::Var(n) => self.var_tys.get(n).cloned(),
            ExprKind::FieldAccess(base, field) => {
                let bty = self.caller_place_ty(base)?;
                match bty {
                    Type::Struct(sn) => self
                        .places
                        .struct_fields
                        .get(&sn)
                        .or_else(|| self.places.struct_fields.get(strip_qualifier(&sn)))
                        .and_then(|(_, fs)| fs.get(field).cloned()),
                    Type::Generic { name, args } => {
                        let (tps, fs) = self
                            .places
                            .struct_fields
                            .get(&name)
                            .or_else(|| self.places.struct_fields.get(strip_qualifier(&name)))?;
                        let raw = fs.get(field)?;
                        let subst: HashMap<String, Type> =
                            tps.iter().cloned().zip(args.into_iter()).collect();
                        Some(substitute_type(raw, &subst))
                    }
                    Type::Slice(_) if field == "len" => Some(Type::I64),
                    _ => None,
                }
            }
            ExprKind::Index(base, _) => {
                let bty = self.caller_place_ty(base)?;
                match bty {
                    Type::Array(e, _) | Type::NamedArray(e, _) | Type::Slice(e) => Some(*e),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn infer_value_ty(&self, expr: &Expr) -> Option<Type> {
        match &expr.kind {
            ExprKind::Int(_) => Some(Type::I64),
            ExprKind::Bool(_) => Some(Type::Bool),
            ExprKind::Float(_) => Some(Type::F64),
            ExprKind::Str(_) => Some(Type::Slice(Box::new(Type::U8))),
            ExprKind::Unit => Some(Type::Unit),
            ExprKind::Cast(_, ty) => Some(ty.clone()),
            ExprKind::UnOp(UnOp::Not, _) => Some(Type::Bool),
            ExprKind::UnOp(UnOp::Neg, e) => self.infer_value_ty(e),
            ExprKind::BinOp(op, l, r) => match op {
                BinOp::Eq
                | BinOp::Ne
                | BinOp::Lt
                | BinOp::Le
                | BinOp::Gt
                | BinOp::Ge
                | BinOp::And
                | BinOp::Or => Some(Type::Bool),
                _ => {
                    let mut cur = l.as_ref();
                    while let ExprKind::BinOp(_, nl, _) = &cur.kind {
                        cur = nl;
                    }
                    self.infer_value_ty(cur).or_else(|| self.infer_value_ty(r))
                }
            },
            ExprKind::IfExpr { then_body, else_body, .. } => {
                let tail_ty = |body: &[Stmt]| -> Option<Type> {
                    if let Some(Stmt { kind: StmtKind::Expr(e), .. }) = body.last() {
                        self.infer_value_ty(e)
                    } else {
                        None
                    }
                };
                tail_ty(then_body).or_else(|| tail_ty(else_body))
            }
            ExprKind::MatchExpr { arms, .. } => arms.iter().find_map(|a| {
                if let Some(Stmt { kind: StmtKind::Expr(e), .. }) = a.body.last() {
                    self.infer_value_ty(e)
                } else {
                    None
                }
            }),
            ExprKind::Try(inner) => match self.infer_value_ty(inner) {
                Some(Type::Generic { name, args })
                    if matches!(strip_qualifier(&name), "Option" | "Result") =>
                {
                    args.into_iter().next()
                }
                _ => None,
            },
            ExprKind::StructLit { name, type_args, .. } => {
                if type_args.is_empty() {
                    Some(Type::Struct(name.clone()))
                } else {
                    Some(Type::Generic {
                        name: name.clone(),
                        args: type_args.clone(),
                    })
                }
            }
            ExprKind::EnumVariant { enum_name, type_args, .. } => {
                if type_args.is_empty() {
                    Some(Type::Enum(enum_name.clone()))
                } else {
                    Some(Type::Generic {
                        name: enum_name.clone(),
                        args: type_args.clone(),
                    })
                }
            }
            ExprKind::ArrayLit(es) => {
                let et = es.first().and_then(|e| self.infer_value_ty(e))?;
                Some(Type::Array(Box::new(et), es.len()))
            }
            ExprKind::ArrayRepeat(e, n) => {
                let et = self.infer_value_ty(e)?;
                Some(Type::Array(Box::new(et), *n))
            }
            ExprKind::Call { callee, args, type_args } => {
                if let Some((tps, ptys, rt)) = self.places.fn_sigs_ctrl.get(callee) {
                    if tps.is_empty() {
                        return Some(rt.clone());
                    }
                    let mut subst = HashMap::new();
                    for (tp, ta) in tps.iter().zip(type_args.iter()) {
                        subst.insert(tp.clone(), ta.clone());
                    }
                    if subst.len() < tps.len() {
                        for (pty, arg) in ptys.iter().zip(args.iter()) {
                            if let Some(aty) = self.infer_value_ty(arg) {
                                unify_type_params(pty, &aty, &mut subst);
                            }
                        }
                    }
                    let resolved = substitute_type(rt, &subst);
                    if !matches!(resolved, Type::TypeParam(ref tp) if tps.contains(tp) && !subst.contains_key(tp)) {
                        return Some(resolved);
                    }
                }
                let rt = self.places.fn_ret_tys.get(callee)?;
                if matches!(rt, Type::TypeParam(_)) {
                    None
                } else {
                    Some(rt.clone())
                }
            }
            ExprKind::Var(_) | ExprKind::FieldAccess(..) | ExprKind::Index(..) => {
                self.caller_place_ty(expr)
            }
            _ => None,
        }
    }

    fn caller_place_is_scalar(&self, expr: &Expr) -> bool {
        self.caller_place_ty(expr)
            .is_some_and(|t| t.is_numeric() || t == Type::Bool)
    }

    fn caller_place_is_pod(&self, expr: &Expr) -> bool {
        self.caller_place_ty(expr).is_some_and(|t| match &t {
            Type::TypeParam(tp) => self.copy_tps.contains(tp),
            other => is_pod_hoistable_ty(other, &self.places.non_pod),
        })
    }

    fn caller_place_is_pure_pod(&self, expr: &Expr) -> bool {
        self.caller_place_ty(expr)
            .is_some_and(|t| is_pure_value_pod(&t, &self.places.non_pod, &self.places.slice_carrying))
    }

    fn caller_place_is_type_param(&self, expr: &Expr) -> bool {
        self.caller_place_ty(expr)
            .is_some_and(|t| matches!(t, Type::TypeParam(_)))
    }

    fn hoist_place_indices(&mut self, expr: Expr, out: &mut Vec<Stmt>) -> Expr {
        let span = expr.span;
        match expr.kind {
            ExprKind::Index(base, idx) => {
                let base = self.hoist_place_indices(*base, out);
                let idx = if needs_value_hoist(&idx) {
                    self.hoist_expr(*idx, out)
                } else {
                    *idx
                };
                Expr {
                    kind: ExprKind::Index(Box::new(base), Box::new(idx)),
                    span,
                }
            }
            ExprKind::FieldAccess(base, field) => {
                let base = self.hoist_place_indices(*base, out);
                Expr {
                    kind: ExprKind::FieldAccess(Box::new(base), field),
                    span,
                }
            }
            other => Expr { kind: other, span },
        }
    }

    fn fresh(&mut self, prefix: &str) -> String {
        loop {
            let id = self.next_id;
            self.next_id += 1;
            let cand = format!("__{}_{}", prefix, id);
            if self.used_names.insert(cand.clone()) {
                return cand;
            }
        }
    }

    fn hoist_expr(&mut self, expr: Expr, out: &mut Vec<Stmt>) -> Expr {
        let span = expr.span;
        let tmp = self.fresh("eval");
        out.push(Stmt {
            kind: StmtKind::Let {
                name: tmp.clone(),
                ownership: Ownership::Copy,
                ty: Type::Infer,
                refinement: None,
                value: expr,
            },
            span,
        });
        Expr {
            kind: ExprKind::Var(tmp),
            span,
        }
    }

    fn desugar_stmts(&mut self, stmts: Vec<Stmt>) -> Result<Vec<Stmt>, String> {
        let mut out = Vec::with_capacity(stmts.len());
        for stmt in stmts {
            self.desugar_stmt(stmt, &mut out)?;
        }
        Ok(out)
    }

    fn desugar_value_stmts(&mut self, stmts: Vec<Stmt>) -> Result<Vec<Stmt>, String> {
        let saved = self.var_tys.clone();
        let len = stmts.len();
        let mut out = Vec::with_capacity(len);
        for (idx, stmt) in stmts.into_iter().enumerate() {
            if idx + 1 == len {
                if let StmtKind::Expr(expr) = stmt.kind {
                    let span = stmt.span;
                    let val = self.desugar_expr(expr, &mut out)?;
                    out.push(Stmt {
                        kind: StmtKind::Expr(val),
                        span,
                    });
                    continue;
                }
            }
            self.desugar_stmt(stmt, &mut out)?;
        }
        self.var_tys = saved;
        Ok(out)
    }

    fn bind_match_arm_ty(&self, scr_ty: Option<&Type>, arm: &MatchArm) -> Option<Type> {
        let Some(Expr {
            kind: ExprKind::EnumVariant { enum_name, variant, .. },
            ..
        }) = &arm.pattern
        else {
            return None;
        };
        let (tps, raw) = self
            .places
            .enum_payloads
            .get(&(enum_name.clone(), variant.clone()))
            .or_else(|| {
                self.places
                    .enum_payloads
                    .get(&(strip_qualifier(enum_name).to_string(), variant.clone()))
            })?;
        if let Some(Type::Generic { args, .. }) = scr_ty {
            let subst: HashMap<String, Type> = tps.iter().cloned().zip(args.iter().cloned()).collect();
            Some(substitute_type(raw, &subst))
        } else {
            Some(raw.clone())
        }
    }

    fn desugar_value_arms(&mut self, scr_ty: Option<&Type>, arms: Vec<MatchArm>) -> Result<Vec<MatchArm>, String> {
        let mut out = Vec::with_capacity(arms.len());
        for arm in arms {
            let saved = self.var_tys.clone();
            if let Some(ref b) = arm.binding {
                if let Some(pty) = self.bind_match_arm_ty(scr_ty, &arm) {
                    self.var_tys.insert(b.clone(), pty);
                }
            }
            let body = self.desugar_value_stmts(arm.body)?;
            self.var_tys = saved;
            out.push(MatchArm {
                pattern: arm.pattern,
                binding: arm.binding,
                body,
            });
        }
        Ok(out)
    }

    fn desugar_stmt(&mut self, stmt: Stmt, out: &mut Vec<Stmt>) -> Result<(), String> {
        let span = stmt.span;
        match stmt.kind {
            StmtKind::Let {
                name,
                ownership,
                ty,
                refinement,
                value,
            } => {
                let next_ty = if ty != Type::Infer {
                    Some(ty.clone())
                } else {
                    self.infer_value_ty(&value)
                };
                match value.kind {
                    ExprKind::IfExpr {
                        cond,
                        then_body,
                        else_body,
                    } => {
                        let cond = self.desugar_expr(*cond, out)?;
                        let then_body = self.desugar_value_stmts(then_body)?;
                        let else_body = self.desugar_value_stmts(else_body)?;
                        out.push(Stmt {
                            kind: StmtKind::LetMatch {
                                name: name.clone(),
                                ownership,
                                ty,
                                refinement,
                                scrutinee: cond,
                                arms: bool_if_arms(then_body, else_body, span),
                            },
                            span,
                        });
                    }
                    ExprKind::MatchExpr { scrutinee, arms } => {
                        let scr_ty = self.infer_value_ty(&scrutinee);
                        let scrutinee = self.desugar_expr(*scrutinee, out)?;
                        let arms = self.desugar_value_arms(scr_ty.as_ref(), arms)?;
                        out.push(Stmt {
                            kind: StmtKind::LetMatch {
                                name: name.clone(),
                                ownership,
                                ty,
                                refinement,
                                scrutinee,
                                arms,
                            },
                            span,
                        });
                    }
                    ExprKind::Try(inner) => {
                        let scrutinee = self.desugar_expr(*inner, out)?;
                        let arms = self.build_try_arms(span, true)?;
                        out.push(Stmt {
                            kind: StmtKind::LetMatch {
                                name: name.clone(),
                                ownership,
                                ty,
                                refinement,
                                scrutinee,
                                arms,
                            },
                            span,
                        });
                    }
                    _ => {
                        let value = self.desugar_expr(value, out)?;
                        out.push(Stmt {
                            kind: StmtKind::Let {
                                name: name.clone(),
                                ownership,
                                ty,
                                refinement,
                                value,
                            },
                            span,
                        });
                    }
                }
                if let Some(nt) = next_ty {
                    self.var_tys.insert(name, nt);
                } else {
                    self.var_tys.remove(&name);
                }
            }
            StmtKind::LetMatch {
                name,
                ownership,
                ty,
                refinement,
                scrutinee,
                arms,
            } => {
                let next_ty = if ty != Type::Infer { Some(ty.clone()) } else { None };
                let scr_ty = self.infer_value_ty(&scrutinee);
                let scrutinee = self.desugar_expr(scrutinee, out)?;
                let arms = self.desugar_value_arms(scr_ty.as_ref(), arms)?;
                out.push(Stmt {
                    kind: StmtKind::LetMatch {
                        name: name.clone(),
                        ownership,
                        ty,
                        refinement,
                        scrutinee,
                        arms,
                    },
                    span,
                });
                if let Some(nt) = next_ty {
                    self.var_tys.insert(name, nt);
                } else {
                    self.var_tys.remove(&name);
                }
            }
            StmtKind::Assign { name, value } => {
                let value = self.desugar_expr(value, out)?;
                out.push(Stmt {
                    kind: StmtKind::Assign { name, value },
                    span,
                });
            }
            StmtKind::FieldAssign {
                target,
                fields,
                value,
            } => {
                let value = self.desugar_expr(value, out)?;
                out.push(Stmt {
                    kind: StmtKind::FieldAssign {
                        target,
                        fields,
                        value,
                    },
                    span,
                });
            }
            StmtKind::IndexAssign {
                array,
                index,
                value,
            } => {
                let v_ctrl = expr_has_control(&value);
                let mut index = self.desugar_expr(index, out)?;
                if v_ctrl && needs_value_hoist(&index) {
                    index = self.hoist_expr(index, out);
                }
                let value = self.desugar_expr(value, out)?;
                out.push(Stmt {
                    kind: StmtKind::IndexAssign {
                        array,
                        index,
                        value,
                    },
                    span,
                });
            }
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                let cond = self.desugar_expr(cond, out)?;
                let saved = self.var_tys.clone();
                let then_body = self.desugar_stmts(then_body)?;
                self.var_tys = saved.clone();
                let else_body = self.desugar_stmts(else_body)?;
                self.var_tys = saved;
                out.push(Stmt {
                    kind: StmtKind::If {
                        cond,
                        then_body,
                        else_body,
                    },
                    span,
                });
            }
            StmtKind::Match { scrutinee, arms } => {
                let scr_ty = self.infer_value_ty(&scrutinee);
                let scrutinee = self.desugar_expr(scrutinee, out)?;
                let arms = self.desugar_arms(scr_ty.as_ref(), arms)?;
                out.push(Stmt {
                    kind: StmtKind::Match { scrutinee, arms },
                    span,
                });
            }
            StmtKind::While {
                cond,
                invariants,
                decreases,
                body,
            } => {
                if expr_has_control(&cond) {
                    return Err(format!(
                        "line {}:{}: `if`, `match`, or `?` expression is not allowed directly inside a `while` condition",
                        cond.span.line, cond.span.col
                    ));
                }
                let saved = self.var_tys.clone();
                let body = self.desugar_stmts(body)?;
                self.var_tys = saved;
                out.push(Stmt {
                    kind: StmtKind::While {
                        cond,
                        invariants,
                        decreases,
                        body,
                    },
                    span,
                });
            }
            StmtKind::Return(expr) => {
                let expr = self.desugar_expr(expr, out)?;
                out.push(Stmt {
                    kind: StmtKind::Return(expr),
                    span,
                });
            }
            StmtKind::Expr(expr) => match expr.kind {
                ExprKind::Try(inner) => {
                    let scrutinee = self.desugar_expr(*inner, out)?;
                    let arms = self.build_try_arms(span, false)?;
                    out.push(Stmt {
                        kind: StmtKind::Match { scrutinee, arms },
                        span,
                    });
                }
                _ => {
                    let expr = self.desugar_expr(expr, out)?;
                    out.push(Stmt {
                        kind: StmtKind::Expr(expr),
                        span,
                    });
                }
            },
            other @ (StmtKind::Break
            | StmtKind::Transition { .. }
            | StmtKind::Consume { .. }) => {
                out.push(Stmt { kind: other, span });
            }
        }
        Ok(())
    }

    fn desugar_arms(&mut self, scr_ty: Option<&Type>, arms: Vec<MatchArm>) -> Result<Vec<MatchArm>, String> {
        let mut out = Vec::with_capacity(arms.len());
        for arm in arms {
            let saved = self.var_tys.clone();
            if let Some(ref b) = arm.binding {
                if let Some(pty) = self.bind_match_arm_ty(scr_ty, &arm) {
                    self.var_tys.insert(b.clone(), pty);
                }
            }
            let body = self.desugar_stmts(arm.body)?;
            self.var_tys = saved;
            out.push(MatchArm {
                pattern: arm.pattern,
                binding: arm.binding,
                body,
            });
        }
        Ok(out)
    }

    fn build_try_arms(&mut self, span: Span, yield_value: bool) -> Result<Vec<MatchArm>, String> {
        let Some((kind, enum_name)) = self.ret_try.clone() else {
            return Err(format!(
                "line {}:{}: `?` operator requires enclosing function to return `Option` or `Result`",
                span.line, span.col
            ));
        };
        let ok_var = self.fresh("try_ok");
        let ok_body = if yield_value {
            vec![Stmt {
                kind: StmtKind::Expr(Expr {
                    kind: ExprKind::Var(ok_var.clone()),
                    span,
                }),
                span,
            }]
        } else {
            Vec::new()
        };
        match kind {
            TryKind::Option => Ok(vec![
                MatchArm {
                    pattern: Some(Expr {
                        kind: ExprKind::EnumVariant {
                            enum_name: enum_name.clone(),
                            variant: "Some".to_string(),
                            payload: None,
                            type_args: Vec::new(),
                        },
                        span,
                    }),
                    binding: Some(ok_var),
                    body: ok_body,
                },
                MatchArm {
                    pattern: Some(Expr {
                        kind: ExprKind::EnumVariant {
                            enum_name: enum_name.clone(),
                            variant: "None".to_string(),
                            payload: None,
                            type_args: Vec::new(),
                        },
                        span,
                    }),
                    binding: None,
                    body: vec![Stmt {
                        kind: StmtKind::Return(Expr {
                            kind: ExprKind::EnumVariant {
                                enum_name,
                                variant: "None".to_string(),
                                payload: None,
                                type_args: Vec::new(),
                            },
                            span,
                        }),
                        span,
                    }],
                },
            ]),
            TryKind::Result => {
                let err_var = self.fresh("try_err");
                Ok(vec![
                    MatchArm {
                        pattern: Some(Expr {
                            kind: ExprKind::EnumVariant {
                                enum_name: enum_name.clone(),
                                variant: "Ok".to_string(),
                                payload: None,
                                type_args: Vec::new(),
                            },
                            span,
                        }),
                        binding: Some(ok_var),
                        body: ok_body,
                    },
                    MatchArm {
                        pattern: Some(Expr {
                            kind: ExprKind::EnumVariant {
                                enum_name: enum_name.clone(),
                                variant: "Err".to_string(),
                                payload: None,
                                type_args: Vec::new(),
                            },
                            span,
                        }),
                        binding: Some(err_var.clone()),
                        body: vec![Stmt {
                            kind: StmtKind::Return(Expr {
                                kind: ExprKind::EnumVariant {
                                    enum_name,
                                    variant: "Err".to_string(),
                                    payload: Some(Box::new(Expr {
                                        kind: ExprKind::Var(err_var),
                                        span,
                                    })),
                                    type_args: Vec::new(),
                                },
                                span,
                            }),
                            span,
                        }],
                    },
                ])
            }
        }
    }

    fn desugar_expr(&mut self, expr: Expr, out: &mut Vec<Stmt>) -> Result<Expr, String> {
        let span = expr.span;
        match expr.kind {
            ExprKind::IfExpr {
                cond,
                then_body,
                else_body,
            } => {
                let cond = self.desugar_expr(*cond, out)?;
                let then_body = self.desugar_value_stmts(then_body)?;
                let else_body = self.desugar_value_stmts(else_body)?;
                let tmp = self.fresh("if");
                out.push(Stmt {
                    kind: StmtKind::LetMatch {
                        name: tmp.clone(),
                        ownership: Ownership::Copy,
                        ty: Type::Infer,
                        refinement: None,
                        scrutinee: cond,
                        arms: bool_if_arms(then_body, else_body, span),
                    },
                    span,
                });
                Ok(Expr {
                    kind: ExprKind::Var(tmp),
                    span,
                })
            }
            ExprKind::MatchExpr { scrutinee, arms } => {
                let scr_ty = self.infer_value_ty(&scrutinee);
                let scrutinee = self.desugar_expr(*scrutinee, out)?;
                let arms = self.desugar_value_arms(scr_ty.as_ref(), arms)?;
                let tmp = self.fresh("match");
                out.push(Stmt {
                    kind: StmtKind::LetMatch {
                        name: tmp.clone(),
                        ownership: Ownership::Copy,
                        ty: Type::Infer,
                        refinement: None,
                        scrutinee,
                        arms,
                    },
                    span,
                });
                Ok(Expr {
                    kind: ExprKind::Var(tmp),
                    span,
                })
            }
            ExprKind::Try(inner) => {
                let scrutinee = self.desugar_expr(*inner, out)?;
                let arms = self.build_try_arms(span, true)?;
                let tmp = self.fresh("try");
                out.push(Stmt {
                    kind: StmtKind::LetMatch {
                        name: tmp.clone(),
                        ownership: Ownership::Copy,
                        ty: Type::Infer,
                        refinement: None,
                        scrutinee,
                        arms,
                    },
                    span,
                });
                Ok(Expr {
                    kind: ExprKind::Var(tmp),
                    span,
                })
            }
            ExprKind::BinOp(op, l, r) => {
                let mut steps: Vec<(BinOp, Span, Expr)> = vec![(op, span, *r)];
                let mut cur = *l;
                while let ExprKind::BinOp(op2, l2, r2) = cur.kind {
                    steps.push((op2, cur.span, *r2));
                    cur = *l2;
                }
                let mut acc = self.desugar_expr(cur, out)?;
                for (step_op, step_span, rhs) in steps.into_iter().rev() {
                    let r_ctrl = expr_has_control(&rhs);
                    if matches!(step_op, BinOp::And | BinOp::Or) && r_ctrl {
                        let mut rhs_stmts = Vec::new();
                        let r = self.desugar_expr(rhs, &mut rhs_stmts)?;
                        rhs_stmts.push(Stmt {
                            kind: StmtKind::Expr(r),
                            span: step_span,
                        });
                        let short_val = Expr {
                            kind: ExprKind::Bool(step_op == BinOp::Or),
                            span: step_span,
                        };
                        let short_body = vec![Stmt {
                            kind: StmtKind::Expr(short_val),
                            span: step_span,
                        }];
                        let (then_body, else_body) = if step_op == BinOp::And {
                            (rhs_stmts, short_body)
                        } else {
                            (short_body, rhs_stmts)
                        };
                        let tmp = self.fresh("sc");
                        out.push(Stmt {
                            kind: StmtKind::LetMatch {
                                name: tmp.clone(),
                                ownership: Ownership::Copy,
                                ty: Type::Bool,
                                refinement: None,
                                scrutinee: acc,
                                arms: bool_if_arms(then_body, else_body, step_span),
                            },
                            span: step_span,
                        });
                        acc = Expr {
                            kind: ExprKind::Var(tmp),
                            span: step_span,
                        };
                    } else {
                        if r_ctrl && needs_value_hoist(&acc) {
                            acc = self.hoist_expr(acc, out);
                        }
                        let rhs = self.desugar_expr(rhs, out)?;
                        acc = Expr {
                            kind: ExprKind::BinOp(step_op, Box::new(acc), Box::new(rhs)),
                            span: step_span,
                        };
                    }
                }
                Ok(acc)
            }
            ExprKind::UnOp(op, e) => {
                let e = self.desugar_expr(*e, out)?;
                Ok(Expr {
                    kind: ExprKind::UnOp(op, Box::new(e)),
                    span,
                })
            }
            ExprKind::Cast(e, ty) => {
                let e = self.desugar_expr(*e, out)?;
                Ok(Expr {
                    kind: ExprKind::Cast(Box::new(e), ty),
                    span,
                })
            }
            ExprKind::Call {
                callee,
                args,
                type_args,
            } => {
                let last_ctrl = args.iter().rposition(expr_has_control);
                let mut new_args = Vec::with_capacity(args.len());
                for (i, a) in args.into_iter().enumerate() {
                    let mut d = self.desugar_expr(a, out)?;
                    if last_ctrl.is_some_and(|lc| i < lc) {
                        if is_place_expr(&d) {
                            if (self.places.fn_arg_is_not_inout(&callee, i)
                                && self.caller_place_is_scalar(&d))
                                || self.places.fn_arg_is_copy_scalar(&callee, i)
                                || self.places.iface_arg_is_hoistable_copy(&callee, i, &type_args, &self.copy_tps)
                                || (self.places.fn_arg_is_not_inout(&callee, i)
                                    && self.caller_place_is_pure_pod(&d))
                                || (self.places.fn_arg_is_non_mutated(&callee, i)
                                    && self.caller_place_is_pod(&d))
                                || (self.places.fn_arg_is_owned_non_mutated(&callee, i)
                                    && self.caller_place_is_type_param(&d))
                            {
                                d = self.hoist_expr(d, out);
                            } else {
                                d = self.hoist_place_indices(d, out);
                            }
                        } else if needs_value_hoist(&d) {
                            d = self.hoist_expr(d, out);
                        }
                    }
                    new_args.push(d);
                }
                Ok(Expr {
                    kind: ExprKind::Call {
                        callee,
                        args: new_args,
                        type_args,
                    },
                    span,
                })
            }
            ExprKind::MethodCall {
                receiver,
                method,
                args,
                type_args,
            } => {
                let last_ctrl = args.iter().rposition(expr_has_control);
                let mut receiver = self.desugar_expr(*receiver, out)?;
                if last_ctrl.is_some() {
                    if is_place_expr(&receiver) {
                        if self.places.method_arg_is_not_inout(&method, 0)
                            && self.caller_place_is_scalar(&receiver)
                        {
                            receiver = self.hoist_expr(receiver, out);
                        } else {
                            receiver = self.hoist_place_indices(receiver, out);
                        }
                    } else if needs_value_hoist(&receiver) {
                        receiver = self.hoist_expr(receiver, out);
                    }
                }
                let mut new_args = Vec::with_capacity(args.len());
                for (i, a) in args.into_iter().enumerate() {
                    let mut d = self.desugar_expr(a, out)?;
                    if last_ctrl.is_some_and(|lc| i < lc) {
                        if is_place_expr(&d) {
                            if self.places.method_arg_is_not_inout(&method, i + 1)
                                && self.caller_place_is_scalar(&d)
                            {
                                d = self.hoist_expr(d, out);
                            } else {
                                d = self.hoist_place_indices(d, out);
                            }
                        } else if needs_value_hoist(&d) {
                            d = self.hoist_expr(d, out);
                        }
                    }
                    new_args.push(d);
                }
                Ok(Expr {
                    kind: ExprKind::MethodCall {
                        receiver: Box::new(receiver),
                        method,
                        args: new_args,
                        type_args,
                    },
                    span,
                })
            }
            ExprKind::ArrayLit(elems) => {
                let last_ctrl = elems.iter().rposition(expr_has_control);
                let mut new_elems = Vec::with_capacity(elems.len());
                for (i, e) in elems.into_iter().enumerate() {
                    let mut d = self.desugar_expr(e, out)?;
                    if last_ctrl.is_some_and(|lc| i < lc) && needs_value_hoist(&d) {
                        d = self.hoist_expr(d, out);
                    }
                    new_elems.push(d);
                }
                Ok(Expr {
                    kind: ExprKind::ArrayLit(new_elems),
                    span,
                })
            }
            ExprKind::ArrayRepeat(v, n) => {
                let v = self.desugar_expr(*v, out)?;
                Ok(Expr {
                    kind: ExprKind::ArrayRepeat(Box::new(v), n),
                    span,
                })
            }
            ExprKind::ArrayRepeatConst(v, c) => {
                let v = self.desugar_expr(*v, out)?;
                Ok(Expr {
                    kind: ExprKind::ArrayRepeatConst(Box::new(v), c),
                    span,
                })
            }
            ExprKind::Index(a, i) => {
                let i_ctrl = expr_has_control(&i);
                let mut a = self.desugar_expr(*a, out)?;
                if i_ctrl {
                    if is_place_expr(&a) {
                        if self.caller_place_is_pure_pod(&a) {
                            a = self.hoist_expr(a, out);
                        } else {
                            a = self.hoist_place_indices(a, out);
                        }
                    } else if needs_value_hoist(&a) {
                        a = self.hoist_expr(a, out);
                    }
                }
                let i = self.desugar_expr(*i, out)?;
                Ok(Expr {
                    kind: ExprKind::Index(Box::new(a), Box::new(i)),
                    span,
                })
            }
            ExprKind::StructLit {
                name,
                mut fields,
                type_args,
            } => {
                if let Some(ctrl_defs) = self
                    .places
                    .struct_ctrl_defaults
                    .get(&name)
                    .or_else(|| {
                        name.contains("::")
                            .then(|| self.places.struct_ctrl_defaults.get(strip_module_path(&name)))
                            .flatten()
                    })
                    .cloned()
                {
                    for (fname, def_expr) in ctrl_defs {
                        if !fields.iter().any(|(k, _)| k == &fname) {
                            fields.push((fname, def_expr));
                        }
                    }
                }
                let last_ctrl = fields.iter().rposition(|(_, v)| expr_has_control(v));
                let mut new_fields = Vec::with_capacity(fields.len());
                for (i, (k, v)) in fields.into_iter().enumerate() {
                    let mut d = self.desugar_expr(v, out)?;
                    if last_ctrl.is_some_and(|lc| i < lc) && needs_value_hoist(&d) {
                        d = self.hoist_expr(d, out);
                    }
                    new_fields.push((k, d));
                }
                Ok(Expr {
                    kind: ExprKind::StructLit {
                        name,
                        fields: new_fields,
                        type_args,
                    },
                    span,
                })
            }
            ExprKind::FieldAccess(base, field) => {
                let base = self.desugar_expr(*base, out)?;
                Ok(Expr {
                    kind: ExprKind::FieldAccess(Box::new(base), field),
                    span,
                })
            }
            ExprKind::EnumVariant {
                enum_name,
                variant,
                payload,
                type_args,
            } => {
                let payload = match payload {
                    Some(p) => Some(Box::new(self.desugar_expr(*p, out)?)),
                    None => None,
                };
                Ok(Expr {
                    kind: ExprKind::EnumVariant {
                        enum_name,
                        variant,
                        payload,
                        type_args,
                    },
                    span,
                })
            }
            leaf => Ok(Expr { kind: leaf, span }),
        }
    }
}

fn bool_if_arms(then_body: Vec<Stmt>, else_body: Vec<Stmt>, span: Span) -> Vec<MatchArm> {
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

fn classify_try_ret(ty: &Type) -> Option<(TryKind, String)> {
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

fn is_place_expr(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Var(_) => true,
        ExprKind::FieldAccess(base, _) | ExprKind::Index(base, _) => is_place_expr(base),
        _ => false,
    }
}

fn needs_value_hoist(e: &Expr) -> bool {
    !matches!(
        e.kind,
        ExprKind::Int(_)
            | ExprKind::Float(_)
            | ExprKind::Bool(_)
            | ExprKind::Str(_)
            | ExprKind::Unit
    )
}

fn strip_qualifier(name: &str) -> &str {
    let s = name.rsplit("::").next().unwrap_or(name);
    if let Some((_, tail)) = s.rsplit_once("__") {
        tail
    } else {
        s
    }
}

fn expr_has_control(e: &Expr) -> bool {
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
        ExprKind::EnumVariant { payload, .. } => {
            payload.as_deref().is_some_and(expr_has_control)
        }
        ExprKind::Int(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Str(_)
        | ExprKind::Unit
        | ExprKind::Var(_)
        | ExprKind::NewResource { .. } => false,
    }
}

fn collect_ident_names_expr(e: &Expr, out: &mut HashSet<String>) {
    match &e.kind {
        ExprKind::Var(n) => {
            out.insert(n.clone());
        }
        ExprKind::BinOp(_, _, _) => {
            let mut cur = e;
            let mut rights = Vec::new();
            while let ExprKind::BinOp(_, l, r) = &cur.kind {
                rights.push(r.as_ref());
                cur = l;
            }
            collect_ident_names_expr(cur, out);
            for r in rights {
                collect_ident_names_expr(r, out);
            }
        }
        ExprKind::Index(l, r) => {
            collect_ident_names_expr(l, out);
            collect_ident_names_expr(r, out);
        }
        ExprKind::UnOp(_, x)
        | ExprKind::Cast(x, _)
        | ExprKind::FieldAccess(x, _)
        | ExprKind::ArrayRepeat(x, _)
        | ExprKind::ArrayRepeatConst(x, _)
        | ExprKind::Try(x) => collect_ident_names_expr(x, out),
        ExprKind::Call { args, .. } | ExprKind::ArrayLit(args) => {
            for a in args {
                collect_ident_names_expr(a, out);
            }
        }
        ExprKind::MethodCall { receiver, args, .. } => {
            collect_ident_names_expr(receiver, out);
            for a in args {
                collect_ident_names_expr(a, out);
            }
        }
        ExprKind::StructLit { fields, .. } => {
            for (_, v) in fields {
                collect_ident_names_expr(v, out);
            }
        }
        ExprKind::EnumVariant { payload, .. } => {
            if let Some(p) = payload {
                collect_ident_names_expr(p, out);
            }
        }
        ExprKind::IfExpr {
            cond,
            then_body,
            else_body,
        } => {
            collect_ident_names_expr(cond, out);
            collect_ident_names_stmts(then_body, out);
            collect_ident_names_stmts(else_body, out);
        }
        ExprKind::MatchExpr { scrutinee, arms } => {
            collect_ident_names_expr(scrutinee, out);
            for a in arms {
                if let Some(b) = &a.binding {
                    out.insert(b.clone());
                }
                if let Some(p) = &a.pattern {
                    collect_ident_names_expr(p, out);
                }
                collect_ident_names_stmts(&a.body, out);
            }
        }
        _ => {}
    }
}

fn collect_ident_names_stmts(stmts: &[Stmt], out: &mut HashSet<String>) {
    for s in stmts {
        match &s.kind {
            StmtKind::Let { name, value, .. } => {
                out.insert(name.clone());
                collect_ident_names_expr(value, out);
            }
            StmtKind::LetMatch {
                name,
                scrutinee,
                arms,
                ..
            } => {
                out.insert(name.clone());
                collect_ident_names_expr(scrutinee, out);
                for a in arms {
                    if let Some(b) = &a.binding {
                        out.insert(b.clone());
                    }
                    if let Some(p) = &a.pattern {
                        collect_ident_names_expr(p, out);
                    }
                    collect_ident_names_stmts(&a.body, out);
                }
            }
            StmtKind::Assign { name, value } => {
                out.insert(name.clone());
                collect_ident_names_expr(value, out);
            }
            StmtKind::FieldAssign { target, value, .. } => {
                out.insert(target.clone());
                collect_ident_names_expr(value, out);
            }
            StmtKind::IndexAssign {
                array,
                index,
                value,
            } => {
                out.insert(array.clone());
                collect_ident_names_expr(index, out);
                collect_ident_names_expr(value, out);
            }
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                collect_ident_names_expr(cond, out);
                collect_ident_names_stmts(then_body, out);
                collect_ident_names_stmts(else_body, out);
            }
            StmtKind::Match { scrutinee, arms } => {
                collect_ident_names_expr(scrutinee, out);
                for a in arms {
                    if let Some(b) = &a.binding {
                        out.insert(b.clone());
                    }
                    if let Some(p) = &a.pattern {
                        collect_ident_names_expr(p, out);
                    }
                    collect_ident_names_stmts(&a.body, out);
                }
            }
            StmtKind::While { cond, body, .. } => {
                collect_ident_names_expr(cond, out);
                collect_ident_names_stmts(body, out);
            }
            StmtKind::Return(e) | StmtKind::Expr(e) => collect_ident_names_expr(e, out),
            StmtKind::Break | StmtKind::Transition { .. } | StmtKind::Consume { .. } => {}
        }
    }
}

pub fn program_has_control_exprs(program: &Program) -> bool {
    program.functions.iter().any(|f| stmts_have_control(&f.body))
        || program.drops.iter().any(|d| stmts_have_control(&d.body))
        || program.structs.iter().any(|s| {
            s.defaults
                .iter()
                .any(|d| d.as_ref().is_some_and(expr_has_control))
        })
}

pub fn desugar_control_exprs(program: &mut Program) -> Result<(), String> {
    if !program_has_control_exprs(program) {
        return Ok(());
    }
    let place_map = ParamPlaceMap::from_program(program);
    let has_ctrl_defaults = !place_map.struct_ctrl_defaults.is_empty();
    for f in &mut program.functions {
        if stmts_have_control(&f.body) || has_ctrl_defaults {
            let mut used = HashSet::new();
            let mut var_tys = HashMap::new();
            for p in &f.params {
                used.insert(p.name.clone());
                var_tys.insert(p.name.clone(), p.ty.clone());
            }
            collect_ident_names_stmts(&f.body, &mut used);
            let copy_tps: HashSet<String> = f
                .type_bounds
                .iter()
                .filter(|(_, bs)| bs.iter().any(|b| b.iface == "Copy"))
                .map(|(tp, _)| tp.clone())
                .collect();
            let mut d = ControlDesugar::new(&f.ret_ty, &place_map, used, copy_tps, var_tys);
            f.body = d.desugar_stmts(std::mem::take(&mut f.body))?;
        }
    }
    for dcl in &mut program.drops {
        if stmts_have_control(&dcl.body) || has_ctrl_defaults {
            let mut used = HashSet::from([dcl.self_name.clone()]);
            collect_ident_names_stmts(&dcl.body, &mut used);
            let mut d = ControlDesugar::new(
                &Type::Unit,
                &place_map,
                used,
                HashSet::new(),
                HashMap::new(),
            );
            dcl.body = d.desugar_stmts(std::mem::take(&mut dcl.body))?;
        }
    }
    Ok(())
}

fn stmts_have_control(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|s| match &s.kind {
        StmtKind::Let { value, .. }
        | StmtKind::Assign { value, .. }
        | StmtKind::FieldAssign { value, .. } => expr_has_control(value),
        StmtKind::IndexAssign { index, value, .. } => {
            expr_has_control(index) || expr_has_control(value)
        }
        StmtKind::LetMatch {
            scrutinee, arms, ..
        }
        | StmtKind::Match { scrutinee, arms } => {
            expr_has_control(scrutinee) || arms.iter().any(|a| stmts_have_control(&a.body))
        }
        StmtKind::If {
            cond,
            then_body,
            else_body,
        } => {
            expr_has_control(cond)
                || stmts_have_control(then_body)
                || stmts_have_control(else_body)
        }
        StmtKind::While { cond, body, .. } => expr_has_control(cond) || stmts_have_control(body),
        StmtKind::Return(e) | StmtKind::Expr(e) => expr_has_control(e),
        StmtKind::Break | StmtKind::Transition { .. } | StmtKind::Consume { .. } => false,
    })
}

struct SurfaceResolver {
    structs: BTreeMap<String, StructDecl>,
    enums: BTreeMap<String, EnumDecl>,
    ifaces: BTreeMap<String, IfaceDecl>,
    fn_sigs: HashMap<String, FnSigInfo>,
    methods: HashMap<(String, String), Vec<String>>,
    pattern_methods: Vec<(String, String, Vec<String>, String)>,
    free_fns: HashMap<String, Vec<String>>,
    consts: HashMap<String, Type>,
}

#[derive(Clone)]
struct FnSigInfo {
    type_params: Vec<String>,
    param_tys: Vec<Type>,
    ret_ty: Type,
    crate_name: String,
    is_pub: bool,
}

impl SurfaceResolver {
    fn new(program: &Program) -> Self {
        let mut structs = BTreeMap::new();
        for s in &program.structs {
            structs.insert(s.name.clone(), s.clone());
        }
        let mut enums = BTreeMap::new();
        for e in &program.enums {
            enums.insert(e.name.clone(), e.clone());
        }
        let mut ifaces = BTreeMap::new();
        for iface in &program.ifaces {
            ifaces.insert(iface.name.clone(), iface.clone());
            let short = strip_qualifier(&iface.name).to_string();
            if short != iface.name {
                ifaces.entry(short).or_insert_with(|| iface.clone());
            }
        }
        let mut fn_sigs = HashMap::new();
        let mut methods: HashMap<(String, String), Vec<String>> = HashMap::new();
        let mut pattern_methods: Vec<(String, String, Vec<String>, String)> = Vec::new();
        let mut free_fns: HashMap<String, Vec<String>> = HashMap::new();
        for f in &program.functions {
            let sig = FnSigInfo {
                type_params: f.type_params.clone(),
                param_tys: f.params.iter().map(|p| p.ty.clone()).collect(),
                ret_ty: f.ret_ty.clone(),
                crate_name: f.crate_name.clone(),
                is_pub: f.is_pub,
            };
            fn_sigs.insert(f.name.clone(), sig);
            if let (Some(ref owner), Some(ref mname)) = (&f.method_of, &f.method_name) {
                let is_partial_pat =
                    (owner.contains('<') || owner.starts_with('[')) && !f.type_params.is_empty();
                if is_partial_pat {
                    pattern_methods.push((
                        owner.clone(),
                        mname.clone(),
                        f.type_params.clone(),
                        f.name.clone(),
                    ));
                } else {
                    let entry = methods.entry((owner.clone(), mname.clone())).or_default();
                    if !entry.contains(&f.name) {
                        entry.push(f.name.clone());
                    }
                    if !owner.contains('<') {
                        let short_owner = strip_module_path(owner).to_string();
                        if short_owner != *owner {
                            let se = methods.entry((short_owner, mname.clone())).or_default();
                            if !se.contains(&f.name) {
                                se.push(f.name.clone());
                            }
                        }
                    }
                }
            } else {
                free_fns.entry(f.name.clone()).or_default().push(f.name.clone());
                let short = strip_module_path(&f.name).to_string();
                if short != f.name {
                    free_fns.entry(short).or_default().push(f.name.clone());
                }
            }
        }
        for e in &program.extern_fns {
            fn_sigs.insert(
                e.name.clone(),
                FnSigInfo {
                    type_params: Vec::new(),
                    param_tys: e.params.iter().map(|p| p.ty.clone()).collect(),
                    ret_ty: e.ret_ty.clone(),
                    crate_name: e.crate_name.clone(),
                    is_pub: e.is_pub,
                },
            );
            free_fns.entry(e.name.clone()).or_default().push(e.name.clone());
        }
        let mut consts = HashMap::new();
        for c in &program.consts {
            consts.insert(c.name.clone(), c.ty.clone());
        }
        Self {
            structs,
            enums,
            ifaces,
            fn_sigs,
            methods,
            pattern_methods,
            free_fns,
            consts,
        }
    }

    fn resolve_program(&self, program: &mut Program) -> Result<(), String> {
        let no_bounds: HashMap<String, Vec<TypeBound>> = HashMap::new();
        for c in &mut program.consts {
            self.resolve_expr(
                &mut c.value,
                Some(&c.ty),
                &c.ty,
                &self.consts,
                &no_bounds,
                &c.crate_name,
            )?;
        }
        for s in &mut program.structs {
            let mut env = self.consts.clone();
            for (fname, fty) in &s.fields {
                env.insert(fname.clone(), fty.clone());
            }
            for (i, def_opt) in s.defaults.iter_mut().enumerate() {
                if let Some(def_expr) = def_opt {
                    let fty = s.fields.get(i).map(|(_, t)| t);
                    self.resolve_expr(
                        def_expr,
                        fty,
                        fty.unwrap_or(&Type::Unit),
                        &self.consts,
                        &no_bounds,
                        &s.crate_name,
                    )?;
                }
            }
            for inv in &mut s.invariants {
                self.resolve_expr(inv, Some(&Type::Bool), &Type::Bool, &env, &no_bounds, &s.crate_name)?;
            }
            for m in &mut s.models {
                self.resolve_expr(&mut m.expr, Some(&m.ty), &m.ty, &env, &no_bounds, &s.crate_name)?;
            }
        }
        for iface in &mut program.ifaces {
            for m in &mut iface.methods {
                let mut env = self.consts.clone();
                let mut has_v_param = false;
                for p in &m.params {
                    if p.name == "v" {
                        has_v_param = true;
                    }
                    env.insert(p.name.clone(), p.ty.clone());
                }
                for p in &mut m.params {
                    if let Some(ref mut pref) = p.refinement {
                        let mut p_env = env.clone();
                        p_env.insert("v".to_string(), p.ty.clone());
                        self.resolve_expr(pref, Some(&Type::Bool), &m.ret_ty, &p_env, &no_bounds, &iface.crate_name)?;
                    }
                }
                for r in &mut m.requires {
                    self.resolve_expr(r, Some(&Type::Bool), &m.ret_ty, &env, &no_bounds, &iface.crate_name)?;
                }
                let mut ens_env = env.clone();
                ens_env.insert("ret".to_string(), m.ret_ty.clone());
                if !has_v_param {
                    ens_env.insert("v".to_string(), m.ret_ty.clone());
                }
                for e in &mut m.ensures {
                    self.resolve_expr(e, Some(&Type::Bool), &m.ret_ty, &ens_env, &no_bounds, &iface.crate_name)?;
                }
                let mut rr_env = env.clone();
                rr_env.insert("ret".to_string(), m.ret_ty.clone());
                rr_env.insert("v".to_string(), m.ret_ty.clone());
                if let Some(ref mut rr) = m.ret_refinement {
                    self.resolve_expr(rr, Some(&Type::Bool), &m.ret_ty, &rr_env, &no_bounds, &iface.crate_name)?;
                }
                if let Some(ref mut dec) = m.decreases {
                    self.resolve_expr(dec, None, &m.ret_ty, &env, &no_bounds, &iface.crate_name)?;
                }
            }
        }
        for f in &mut program.functions {
            let mut env = self.consts.clone();
            let mut has_v_param = false;
            for p in &f.params {
                if p.name == "v" {
                    has_v_param = true;
                }
                env.insert(p.name.clone(), p.ty.clone());
            }
            let mut bounds_map: HashMap<String, Vec<TypeBound>> = HashMap::new();
            for tp in &f.type_params {
                bounds_map.entry(tp.clone()).or_default();
            }
            for (tp, bs) in &f.type_bounds {
                bounds_map.entry(tp.clone()).or_default().extend(bs.clone());
            }
            for p in &mut f.params {
                if let Some(ref mut pref) = p.refinement {
                    let mut p_env = env.clone();
                    p_env.insert("v".to_string(), p.ty.clone());
                    self.resolve_expr(pref, Some(&Type::Bool), &f.ret_ty, &p_env, &bounds_map, &f.crate_name)?;
                }
            }
            for r in &mut f.requires {
                self.resolve_expr(r, Some(&Type::Bool), &f.ret_ty, &env, &bounds_map, &f.crate_name)?;
            }
            let mut ens_env = env.clone();
            ens_env.insert("ret".to_string(), f.ret_ty.clone());
            if !has_v_param {
                ens_env.insert("v".to_string(), f.ret_ty.clone());
            }
            for e in &mut f.ensures {
                self.resolve_expr(e, Some(&Type::Bool), &f.ret_ty, &ens_env, &bounds_map, &f.crate_name)?;
            }
            let mut rr_env = env.clone();
            rr_env.insert("ret".to_string(), f.ret_ty.clone());
            rr_env.insert("v".to_string(), f.ret_ty.clone());
            if let Some(ref mut rr) = f.ret_refinement {
                self.resolve_expr(rr, Some(&Type::Bool), &f.ret_ty, &rr_env, &bounds_map, &f.crate_name)?;
            }
            if let Some(ref mut dec) = f.decreases {
                self.resolve_expr(dec, None, &f.ret_ty, &env, &bounds_map, &f.crate_name)?;
            }
            self.resolve_stmts(&mut f.body, &mut env, &bounds_map, &f.ret_ty, &f.crate_name)?;
        }
        for d in &mut program.drops {
            let mut env = self.consts.clone();
            let self_ty = if d.type_params.is_empty() {
                Type::Struct(d.type_name.clone())
            } else {
                Type::Generic {
                    name: d.type_name.clone(),
                    args: d.type_params.iter().cloned().map(Type::TypeParam).collect(),
                }
            };
            env.insert(d.self_name.clone(), self_ty);
            self.resolve_stmts(&mut d.body, &mut env, &no_bounds, &Type::Unit, &d.crate_name)?;
        }
        Ok(())
    }

    fn resolve_stmts(
        &self,
        stmts: &mut [Stmt],
        env: &mut HashMap<String, Type>,
        bounds: &HashMap<String, Vec<TypeBound>>,
        ret_ty: &Type,
        crate_name: &str,
    ) -> Result<(), String> {
        for stmt in stmts {
            self.resolve_stmt(stmt, env, bounds, ret_ty, crate_name)?;
        }
        Ok(())
    }

    fn resolve_stmt(
        &self,
        stmt: &mut Stmt,
        env: &mut HashMap<String, Type>,
        bounds: &HashMap<String, Vec<TypeBound>>,
        ret_ty: &Type,
        crate_name: &str,
    ) -> Result<(), String> {
        match &mut stmt.kind {
            StmtKind::Let {
                name,
                ty,
                refinement,
                value,
                ..
            } => {
                let expected = if *ty == Type::Infer { None } else { Some(&*ty) };
                self.resolve_expr(value, expected, ret_ty, env, bounds, crate_name)?;
                let resolved_ty = if *ty == Type::Infer {
                    self.infer_expr_ty(value, env).unwrap_or(Type::Infer)
                } else {
                    ty.clone()
                };
                env.insert(name.clone(), resolved_ty);
                if let Some(ref mut r) = refinement {
                    self.resolve_expr(r, Some(&Type::Bool), ret_ty, env, bounds, crate_name)?;
                }
            }
            StmtKind::LetMatch {
                name,
                ty,
                refinement,
                scrutinee,
                arms,
                ..
            } => {
                self.resolve_expr(scrutinee, None, ret_ty, env, bounds, crate_name)?;
                let scr_ty = self.infer_expr_ty(scrutinee, env);
                let expected_arm = if *ty == Type::Infer { None } else { Some(ty.clone()) };
                let mut inferred_arm_ty: Option<Type> = None;
                for arm in arms {
                    let mut arm_env = env.clone();
                    if let Some(ref mut pat) = arm.pattern {
                        self.resolve_expr(pat, scr_ty.as_ref(), ret_ty, &arm_env, bounds, crate_name)?;
                        if let Some(ref bname) = arm.binding {
                            if let Some(pty) = self.pattern_payload_ty(pat, scr_ty.as_ref()) {
                                arm_env.insert(bname.clone(), pty);
                            }
                        }
                    }
                    self.resolve_match_arm_body(
                        &mut arm.body,
                        &mut arm_env,
                        bounds,
                        expected_arm.as_ref(),
                        ret_ty,
                        crate_name,
                    )?;
                    if inferred_arm_ty.is_none() {
                        if let Some(last) = arm.body.last() {
                            if let StmtKind::Expr(e) = &last.kind {
                                inferred_arm_ty = self.infer_expr_ty(e, &arm_env);
                            }
                        }
                    }
                }
                let final_ty = if *ty == Type::Infer {
                    inferred_arm_ty.unwrap_or(Type::Infer)
                } else {
                    ty.clone()
                };
                env.insert(name.clone(), final_ty);
                if let Some(ref mut r) = refinement {
                    self.resolve_expr(r, Some(&Type::Bool), ret_ty, env, bounds, crate_name)?;
                }
            }
            StmtKind::Assign { name, value } => {
                let expected = env.get(name).cloned();
                self.resolve_expr(value, expected.as_ref(), ret_ty, env, bounds, crate_name)?;
            }
            StmtKind::FieldAssign {
                target,
                fields,
                value,
            } => {
                let expected = self.lookup_field_chain_ty(env.get(target), fields);
                self.resolve_expr(value, expected.as_ref(), ret_ty, env, bounds, crate_name)?;
            }
            StmtKind::IndexAssign {
                array,
                index,
                value,
            } => {
                self.resolve_expr(index, None, ret_ty, env, bounds, crate_name)?;
                let expected = env.get(array).and_then(elem_ty);
                self.resolve_expr(value, expected.as_ref(), ret_ty, env, bounds, crate_name)?;
            }
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                self.resolve_expr(cond, Some(&Type::Bool), ret_ty, env, bounds, crate_name)?;
                let mut t_env = env.clone();
                self.resolve_stmts(then_body, &mut t_env, bounds, ret_ty, crate_name)?;
                let mut e_env = env.clone();
                self.resolve_stmts(else_body, &mut e_env, bounds, ret_ty, crate_name)?;
            }
            StmtKind::Match { scrutinee, arms } => {
                self.resolve_expr(scrutinee, None, ret_ty, env, bounds, crate_name)?;
                let scr_ty = self.infer_expr_ty(scrutinee, env);
                for arm in arms {
                    let mut arm_env = env.clone();
                    if let Some(ref mut pat) = arm.pattern {
                        self.resolve_expr(pat, scr_ty.as_ref(), ret_ty, &arm_env, bounds, crate_name)?;
                        if let Some(ref bname) = arm.binding {
                            if let Some(pty) = self.pattern_payload_ty(pat, scr_ty.as_ref()) {
                                arm_env.insert(bname.clone(), pty);
                            }
                        }
                    }
                    self.resolve_stmts(&mut arm.body, &mut arm_env, bounds, ret_ty, crate_name)?;
                }
            }
            StmtKind::While {
                cond,
                invariants,
                decreases,
                body,
            } => {
                self.resolve_expr(cond, Some(&Type::Bool), ret_ty, env, bounds, crate_name)?;
                for inv in invariants {
                    self.resolve_expr(inv, Some(&Type::Bool), ret_ty, env, bounds, crate_name)?;
                }
                if let Some(ref mut dec) = decreases {
                    self.resolve_expr(dec, None, ret_ty, env, bounds, crate_name)?;
                }
                let mut b_env = env.clone();
                self.resolve_stmts(body, &mut b_env, bounds, ret_ty, crate_name)?;
            }
            StmtKind::Return(expr) => {
                self.resolve_expr(expr, Some(ret_ty), ret_ty, env, bounds, crate_name)?;
            }
            StmtKind::Expr(expr) => {
                self.resolve_expr(expr, None, ret_ty, env, bounds, crate_name)?;
            }
            StmtKind::Break | StmtKind::Transition { .. } | StmtKind::Consume { .. } => {}
        }
        Ok(())
    }

    fn resolve_match_arm_body(
        &self,
        body: &mut [Stmt],
        env: &mut HashMap<String, Type>,
        bounds: &HashMap<String, Vec<TypeBound>>,
        expected_val: Option<&Type>,
        ret_ty: &Type,
        crate_name: &str,
    ) -> Result<(), String> {
        let len = body.len();
        for (i, stmt) in body.iter_mut().enumerate() {
            if i + 1 == len {
                if let StmtKind::Expr(e) = &mut stmt.kind {
                    self.resolve_expr(e, expected_val, ret_ty, env, bounds, crate_name)?;
                    continue;
                }
            }
            self.resolve_stmt(stmt, env, bounds, ret_ty, crate_name)?;
        }
        Ok(())
    }

    fn resolve_expr(
        &self,
        expr: &mut Expr,
        expected: Option<&Type>,
        fn_ret_ty: &Type,
        env: &HashMap<String, Type>,
        bounds: &HashMap<String, Vec<TypeBound>>,
        crate_name: &str,
    ) -> Result<(), String> {
        let span = expr.span;
        match &mut expr.kind {
            ExprKind::MethodCall {
                receiver,
                method,
                args,
                type_args,
            } => {
                self.resolve_expr(receiver, None, fn_ret_ty, env, bounds, crate_name)?;
                let recv_ty = self.infer_expr_ty(receiver, env);
                if let Some(Type::TypeParam(ref tp_name)) = recv_ty {
                    if let Some((iface_decl, iface_args, method_decl)) =
                        self.lookup_bound_method(tp_name, method, bounds, span)?
                    {
                        let mut subst = HashMap::new();
                        subst.insert("Self".to_string(), Type::TypeParam(tp_name.clone()));
                        for (tp, ta) in iface_decl.type_params.iter().zip(iface_args.iter()) {
                            subst.insert(tp.clone(), ta.clone());
                        }
                        for (i, a) in args.iter_mut().enumerate() {
                            let exp = method_decl
                                .params
                                .get(i + 1)
                                .map(|p| substitute_type(&p.ty, &subst));
                            self.resolve_expr(a, exp.as_ref(), fn_ret_ty, env, bounds, crate_name)?;
                        }
                        let r = std::mem::replace(
                            receiver.as_mut(),
                            Expr {
                                kind: ExprKind::Unit,
                                span,
                            },
                        );
                        let mut call_args = Vec::with_capacity(args.len() + 1);
                        call_args.push(r);
                        call_args.append(args);
                        if !type_args.is_empty() {
                            return Err(format!(
                                "line {}:{}: interface method `{}.{}` does not accept method-level type arguments",
                                span.line, span.col, iface_decl.name, method
                            ));
                        }
                        let mut call_targs = vec![Type::TypeParam(tp_name.clone())];
                        call_targs.extend(iface_args);
                        expr.kind = ExprKind::Call {
                            callee: format!("__iface::{}::{}", iface_decl.name, method),
                            args: call_args,
                            type_args: call_targs,
                        };
                        return Ok(());
                    }
                }
                if matches!(recv_ty, Some(Type::Slice(_))) && method == "len" && args.is_empty() {
                    let r = std::mem::replace(
                        receiver.as_mut(),
                        Expr {
                            kind: ExprKind::Unit,
                            span,
                        },
                    );
                    expr.kind = ExprKind::Call {
                        callee: "slice.len".to_string(),
                        args: vec![r],
                        type_args: Vec::new(),
                    };
                    return Ok(());
                }
                if matches!(recv_ty, Some(Type::Slice(_)))
                    && method == "is_empty"
                    && args.is_empty()
                {
                    let r = std::mem::replace(
                        receiver.as_mut(),
                        Expr {
                            kind: ExprKind::Unit,
                            span,
                        },
                    );
                    expr.kind = ExprKind::BinOp(
                        BinOp::Eq,
                        Box::new(Expr {
                            kind: ExprKind::Call {
                                callee: "slice.len".to_string(),
                                args: vec![r],
                                type_args: Vec::new(),
                            },
                            span,
                        }),
                        Box::new(Expr {
                            kind: ExprKind::Int(0),
                            span,
                        }),
                    );
                    return Ok(());
                }
                let callee = self
                    .lookup_method(recv_ty.as_ref(), method, crate_name, span)?
                    .ok_or_else(|| {
                        let ty_disp = recv_ty
                            .as_ref()
                            .map(Type::display)
                            .unwrap_or_else(|| "<unknown>".to_string());
                        format!(
                            "line {}:{}: no method `{}` found for receiver of type `{}`",
                            span.line, span.col, method, ty_disp
                        )
                    })?;
                let subst = self.callee_param_subst(&callee, recv_ty.as_ref(), type_args);
                let sig = self.fn_sigs.get(&callee).cloned();
                for (i, a) in args.iter_mut().enumerate() {
                    let exp = sig
                        .as_ref()
                        .and_then(|s| s.param_tys.get(i + 1))
                        .map(|t| substitute_type(t, &subst))
                        .and_then(|t| {
                            let tps = sig.as_ref().map_or(&[][..], |s| s.type_params.as_slice());
                            self.sanitize_expected_for_callee(t, tps, &subst)
                        });
                    self.resolve_expr(a, exp.as_ref(), fn_ret_ty, env, bounds, crate_name)?;
                }
                let r = std::mem::replace(
                    receiver.as_mut(),
                    Expr {
                        kind: ExprKind::Unit,
                        span,
                    },
                );
                let mut call_args = Vec::with_capacity(args.len() + 1);
                call_args.push(r);
                call_args.append(args);
                let mut call_targs = Vec::new();
                if !type_args.is_empty() {
                    if let Some(sig) = self.fn_sigs.get(&callee) {
                        let resolved: Option<Vec<Type>> = sig
                            .type_params
                            .iter()
                            .map(|tp| subst.get(tp).cloned())
                            .collect();
                        if let Some(ordered) = resolved {
                            call_targs = ordered;
                        } else {
                            if let Some(Type::Generic { args: r_args, .. }) = &recv_ty {
                                call_targs.extend(r_args.iter().cloned());
                            }
                            call_targs.append(type_args);
                        }
                    } else {
                        if let Some(Type::Generic { args: r_args, .. }) = &recv_ty {
                            call_targs.extend(r_args.iter().cloned());
                        }
                        call_targs.append(type_args);
                    }
                }
                expr.kind = ExprKind::Call {
                    callee,
                    args: call_args,
                    type_args: call_targs,
                };
            }
            ExprKind::Call {
                callee,
                args,
                type_args,
            } => {
                if let Some((type_part, method_part)) = callee.rsplit_once("::") {
                    if bounds.contains_key(type_part) {
                        if let Some((iface_decl, iface_args, method_decl)) =
                            self.lookup_bound_method(type_part, method_part, bounds, span)?
                        {
                            let mut subst = HashMap::new();
                            subst.insert("Self".to_string(), Type::TypeParam(type_part.to_string()));
                            for (tp, ta) in iface_decl.type_params.iter().zip(iface_args.iter()) {
                                subst.insert(tp.clone(), ta.clone());
                            }
                            for (i, a) in args.iter_mut().enumerate() {
                                let exp = method_decl
                                    .params
                                    .get(i)
                                    .map(|p| substitute_type(&p.ty, &subst));
                                self.resolve_expr(a, exp.as_ref(), fn_ret_ty, env, bounds, crate_name)?;
                            }
                            if !type_args.is_empty() {
                                return Err(format!(
                                    "line {}:{}: interface method `{}.{}` does not accept method-level type arguments",
                                    span.line, span.col, iface_decl.name, method_part
                                ));
                            }
                            let mut call_targs = vec![Type::TypeParam(type_part.to_string())];
                            call_targs.extend(iface_args);
                            *callee = format!("__iface::{}::{}", iface_decl.name, method_part);
                            *type_args = call_targs;
                            return Ok(());
                        }
                        return Err(format!(
                            "line {}:{}: no associated method `{}` found on type parameter `{}`",
                            span.line, span.col, method_part, type_part
                        ));
                    }
                    if !type_args.is_empty() {
                        if let Some((resolved, rem_targs)) = self.lookup_specialized_associated(
                            type_part,
                            type_args,
                            method_part,
                            crate_name,
                        ) {
                            *callee = resolved;
                            *type_args = rem_targs;
                        } else if let Some(resolved) =
                            self.lookup_associated(type_part, method_part, crate_name, span)?
                        {
                            *callee = resolved;
                        }
                    } else if let Some(resolved) =
                        self.lookup_associated(type_part, method_part, crate_name, span)?
                    {
                        *callee = resolved;
                    }
                }
                let sig = self.fn_sigs.get(callee);
                let mut subst = HashMap::new();
                if let Some(s) = sig {
                    if !type_args.is_empty() && !s.type_params.is_empty() {
                        for (tp, ta) in s.type_params.iter().zip(type_args.iter()) {
                            subst.insert(tp.clone(), ta.clone());
                        }
                    }
                }
                for (i, a) in args.iter_mut().enumerate() {
                    let exp = sig
                        .and_then(|s| s.param_tys.get(i))
                        .map(|t| {
                            if subst.is_empty() {
                                t.clone()
                            } else {
                                substitute_type(t, &subst)
                            }
                        })
                        .and_then(|t| {
                            let tps = sig.map_or(&[][..], |s| s.type_params.as_slice());
                            self.sanitize_expected_for_callee(t, tps, &subst)
                        });
                    self.resolve_expr(a, exp.as_ref(), fn_ret_ty, env, bounds, crate_name)?;
                }
            }
            ExprKind::EnumVariant {
                enum_name,
                variant,
                payload,
                type_args,
            } => {
                if enum_name.is_empty() {
                    let Some(exp) = expected else {
                        return Err(format!(
                            "line {}:{}: cannot infer enum type for contextual variant `.{}`; add a type annotation or explicit `Enum::{}`",
                            span.line, span.col, variant, variant
                        ));
                    };
                    let (ename, targs) = enum_name_and_args(exp).ok_or_else(|| {
                        format!(
                            "line {}:{}: contextual variant `.{}` requires an enum type, found `{}`",
                            span.line,
                            span.col,
                            variant,
                            exp.display()
                        )
                    })?;
                    *enum_name = ename;
                    if type_args.is_empty() && !targs.is_empty() {
                        *type_args = targs;
                    }
                }
                if let Some(p) = payload {
                    let p_exp = self.variant_payload_ty(enum_name, variant, type_args, expected);
                    self.resolve_expr(p, p_exp.as_ref(), fn_ret_ty, env, bounds, crate_name)?;
                }
            }
            ExprKind::BinOp(_, _, _) => {
                let mut stack: Vec<&mut Expr> = vec![expr];
                while let Some(cur) = stack.pop() {
                    if !matches!(&cur.kind, ExprKind::BinOp(_, _, _)) {
                        self.resolve_expr(cur, None, fn_ret_ty, env, bounds, crate_name)?;
                        continue;
                    }
                    let is_ctx_eq = matches!(
                        &cur.kind,
                        ExprKind::BinOp(BinOp::Eq | BinOp::Ne, l, r)
                            if matches!(&l.kind, ExprKind::EnumVariant { enum_name, .. } if enum_name.is_empty())
                                || matches!(&r.kind, ExprKind::EnumVariant { enum_name, .. } if enum_name.is_empty())
                    );
                    if let ExprKind::BinOp(_, l, r) = &mut cur.kind {
                        if is_ctx_eq {
                            let l_ctx = matches!(&l.kind, ExprKind::EnumVariant { enum_name, .. } if enum_name.is_empty());
                            let r_ctx = matches!(&r.kind, ExprKind::EnumVariant { enum_name, .. } if enum_name.is_empty());
                            if l_ctx && !r_ctx {
                                self.resolve_expr(r, None, fn_ret_ty, env, bounds, crate_name)?;
                                let r_ty = self.infer_expr_ty(r, env);
                                self.resolve_expr(l, r_ty.as_ref(), fn_ret_ty, env, bounds, crate_name)?;
                                continue;
                            } else if r_ctx && !l_ctx {
                                self.resolve_expr(l, None, fn_ret_ty, env, bounds, crate_name)?;
                                let l_ty = self.infer_expr_ty(l, env);
                                self.resolve_expr(r, l_ty.as_ref(), fn_ret_ty, env, bounds, crate_name)?;
                                continue;
                            }
                        }
                        stack.push(r.as_mut());
                        stack.push(l.as_mut());
                    }
                }
            }
            ExprKind::Index(l, r) => {
                self.resolve_expr(l, None, fn_ret_ty, env, bounds, crate_name)?;
                self.resolve_expr(r, None, fn_ret_ty, env, bounds, crate_name)?;
            }
            ExprKind::UnOp(_, inner)
            | ExprKind::Cast(inner, _)
            | ExprKind::FieldAccess(inner, _) => {
                self.resolve_expr(inner, None, fn_ret_ty, env, bounds, crate_name)?;
            }
            ExprKind::ArrayLit(elems) => {
                let el_exp = expected.and_then(elem_ty);
                for e in elems {
                    self.resolve_expr(e, el_exp.as_ref(), fn_ret_ty, env, bounds, crate_name)?;
                }
            }
            ExprKind::ArrayRepeat(v, _) | ExprKind::ArrayRepeatConst(v, _) => {
                let el_exp = expected.and_then(elem_ty);
                self.resolve_expr(v, el_exp.as_ref(), fn_ret_ty, env, bounds, crate_name)?;
            }
            ExprKind::StructLit {
                name,
                fields,
                type_args,
            } => {
                let decl = self.lookup_struct(name).cloned();
                let mut subst = HashMap::new();
                if let Some(ref s) = decl {
                    for (tp, ta) in s.type_params.iter().zip(type_args.iter()) {
                        subst.insert(tp.clone(), ta.clone());
                    }
                    if subst.is_empty() {
                        if let Some(Type::Generic { args, .. }) = expected {
                            for (tp, ta) in s.type_params.iter().zip(args.iter()) {
                                subst.insert(tp.clone(), ta.clone());
                            }
                        }
                    }
                }
                for (fname, val) in fields {
                    let fexp = decl.as_ref().and_then(|s| {
                        s.fields
                            .iter()
                            .find(|(k, _)| k == fname)
                            .and_then(|(_, t)| {
                                self.sanitize_expected_for_callee(
                                    substitute_type(t, &subst),
                                    &s.type_params,
                                    &subst,
                                )
                            })
                    });
                    self.resolve_expr(val, fexp.as_ref(), fn_ret_ty, env, bounds, crate_name)?;
                }
            }
            ExprKind::Int(_)
            | ExprKind::Float(_)
            | ExprKind::Bool(_)
            | ExprKind::Str(_)
            | ExprKind::Unit
            | ExprKind::Var(_)
            | ExprKind::NewResource { .. } => {}
            ExprKind::Try(inner) => {
                self.resolve_expr(inner, None, fn_ret_ty, env, bounds, crate_name)?;
            }
            ExprKind::IfExpr {
                cond,
                then_body,
                else_body,
            } => {
                self.resolve_expr(cond, Some(&Type::Bool), fn_ret_ty, env, bounds, crate_name)?;
                let mut env_then = env.clone();
                self.resolve_match_arm_body(
                    then_body,
                    &mut env_then,
                    bounds,
                    expected,
                    fn_ret_ty,
                    crate_name,
                )?;
                let mut env_else = env.clone();
                self.resolve_match_arm_body(
                    else_body,
                    &mut env_else,
                    bounds,
                    expected,
                    fn_ret_ty,
                    crate_name,
                )?;
            }
            ExprKind::MatchExpr { scrutinee, arms } => {
                self.resolve_expr(scrutinee, None, fn_ret_ty, env, bounds, crate_name)?;
                let scr_ty = self.infer_expr_ty(scrutinee, env);
                for arm in arms {
                    if let Some(pat) = &mut arm.pattern {
                        self.resolve_expr(pat, scr_ty.as_ref(), fn_ret_ty, env, bounds, crate_name)?;
                    }
                    let mut arm_env = env.clone();
                    if let (Some(bind), Some(pat)) = (&arm.binding, &arm.pattern) {
                        if let Some(pty) = self.pattern_payload_ty(pat, scr_ty.as_ref()) {
                            arm_env.insert(bind.clone(), pty);
                        }
                    }
                    self.resolve_match_arm_body(
                        &mut arm.body,
                        &mut arm_env,
                        bounds,
                        expected,
                        fn_ret_ty,
                        crate_name,
                    )?;
                }
            }
        }
        Ok(())
    }

    fn lookup_bound_method(
        &self,
        tp_name: &str,
        method: &str,
        bounds: &HashMap<String, Vec<TypeBound>>,
        span: Span,
    ) -> Result<Option<(&IfaceDecl, Vec<Type>, &IfaceMethodDecl)>, String> {
        let Some(bs) = bounds.get(tp_name) else {
            return Ok(None);
        };
        let mut found: Vec<(&IfaceDecl, Vec<Type>, &IfaceMethodDecl)> = Vec::new();
        for b in bs {
            if b.iface == "Copy" {
                continue;
            }
            let qualified = b.iface.contains("::") || b.iface.contains("__");
            let Some(iface) = self.ifaces.get(&b.iface).or_else(|| {
                if qualified {
                    self.ifaces.get(&b.iface.replace("::", "__"))
                } else {
                    self.ifaces.get(strip_qualifier(&b.iface))
                }
            }) else {
                continue;
            };
            if let Some(m) = iface.methods.iter().find(|m| m.name == method) {
                if !found.iter().any(|(prev, prev_args, _)| {
                    prev.name == iface.name && prev_args == &b.args
                }) {
                    found.push((iface, b.args.clone(), m));
                }
            }
        }
        if found.len() > 1 {
            let names: Vec<String> = found.iter().map(|(i, _, _)| i.name.clone()).collect();
            return Err(format!(
                "line {}:{}: ambiguous method `{}` on bounded type parameter `{}` (declared in: {})",
                span.line,
                span.col,
                method,
                tp_name,
                names.join(", ")
            ));
        }
        Ok(found.into_iter().next())
    }

    fn fn_visible_from(&self, fname: &str, caller_crate: &str) -> bool {
        let Some(sig) = self.fn_sigs.get(fname) else {
            return true;
        };
        sig.is_pub
            || sig.crate_name.is_empty()
            || caller_crate.is_empty()
            || sig.crate_name == caller_crate
    }

    fn lookup_specialized_associated(
        &self,
        type_part: &str,
        type_args: &[Type],
        method_part: &str,
        crate_name: &str,
    ) -> Option<(String, Vec<Type>)> {
        let arg_disps: Vec<String> = type_args.iter().map(Type::display).collect();
        let owner_cand = format!("{}<{}>", type_part, arg_disps.join(", "));
        let mangled_cand = format!("{}<{}>", type_part.replace("::", "__"), arg_disps.join(", "));
        let actual_owner_ty = Type::Generic {
            name: type_part.to_string(),
            args: type_args.to_vec(),
        };
        let actual_mangled_ty = Type::Generic {
            name: type_part.replace("::", "__"),
            args: type_args.to_vec(),
        };
        for (cand, actual_ty) in [
            (&owner_cand, &actual_owner_ty),
            (&mangled_cand, &actual_mangled_ty),
        ] {
            if let Some(ms) = self.methods.get(&(cand.clone(), method_part.to_string())) {
                let vis: Vec<&String> = ms
                    .iter()
                    .filter(|m| self.fn_visible_from(m, crate_name))
                    .collect();
                if vis.len() == 1 {
                    let fname = vis[0].clone();
                    let keep = self
                        .fn_sigs
                        .get(&fname)
                        .map(|s| s.type_params.len())
                        .unwrap_or(0);
                    let rem = if keep == 0 {
                        Vec::new()
                    } else if keep == type_args.len() {
                        type_args.to_vec()
                    } else {
                        Vec::new()
                    };
                    return Some((fname, rem));
                }
            }
            let mut pat_matches: Vec<(&str, &[String], &str)> = Vec::new();
            for (pat_owner, mname, tps, fname) in &self.pattern_methods {
                if mname == method_part
                    && self.fn_visible_from(fname, crate_name)
                    && match_owner_pattern(pat_owner, cand, tps)
                {
                    if !pat_matches.iter().any(|(_, _, prev)| *prev == fname.as_str()) {
                        pat_matches.push((pat_owner.as_str(), tps.as_slice(), fname.as_str()));
                    }
                }
            }
            if pat_matches.len() == 1 {
                let (pat_owner, tps, fname) = pat_matches[0];
                let mut rem = Vec::new();
                if let Some(sig) = self.fn_sigs.get(fname) {
                    let mut subst: HashMap<String, Type> = HashMap::new();
                    if unify_owner_pattern_types(pat_owner, actual_ty, tps, &mut subst) {
                        for tp in &sig.type_params {
                            if let Some(t) = subst.get(tp) {
                                rem.push(t.clone());
                            }
                        }
                    }
                }
                return Some((fname.to_string(), rem));
            }
        }
        None
    }

    fn lookup_associated(
        &self,
        type_part: &str,
        method_part: &str,
        crate_name: &str,
        span: Span,
    ) -> Result<Option<String>, String> {
        let mut matched: Vec<String> = Vec::new();
        for key in [type_part.to_string(), type_part.replace("::", "__")] {
            if let Some(ms) = self.methods.get(&(key, method_part.to_string())) {
                for m in ms {
                    if self.fn_visible_from(m, crate_name) && !matched.contains(m) {
                        matched.push(m.clone());
                    }
                }
            }
        }
        if matched.len() > 1 {
            return Err(format!(
                "line {}:{}: ambiguous associated method `{}::{}` (matches: {})",
                span.line,
                span.col,
                type_part,
                method_part,
                matched.join(", ")
            ));
        }
        Ok(matched.into_iter().next())
    }

    fn lookup_method(
        &self,
        recv_ty: Option<&Type>,
        method: &str,
        crate_name: &str,
        span: Span,
    ) -> Result<Option<String>, String> {
        if let Some(ty) = recv_ty {
            let mut matched: Vec<String> = Vec::new();
            let exact_disp = ty.display();
            if let Some(ms) = self.methods.get(&(exact_disp.clone(), method.to_string())) {
                for m in ms {
                    if self.fn_visible_from(m, crate_name) && !matched.contains(m) {
                        matched.push(m.clone());
                    }
                }
            }
            for (pat_owner, mname, tps, fname) in &self.pattern_methods {
                if mname == method
                    && self.fn_visible_from(fname, crate_name)
                    && match_owner_pattern(pat_owner, &exact_disp, tps)
                {
                    if !matched.contains(fname) {
                        matched.push(fname.clone());
                    }
                }
            }
            if let Some(tname) = nominal_type_name(ty) {
                if tname != exact_disp {
                    if let Some(ms) = self.methods.get(&(tname.to_string(), method.to_string())) {
                        for m in ms {
                            if self.fn_visible_from(m, crate_name) && !matched.contains(m) {
                                matched.push(m.clone());
                            }
                        }
                    }
                }
            }
            if matched.len() > 1 {
                return Err(format!(
                    "line {}:{}: ambiguous method `{}` for receiver of type `{}` (matches: {})",
                    span.line,
                    span.col,
                    method,
                    exact_disp,
                    matched.join(", ")
                ));
            }
            if let Some(one) = matched.into_iter().next() {
                return Ok(Some(one));
            }
        }
        if !crate_name.is_empty() {
            let prefix = crate_name.replace('-', "_");
            let qname = format!("{}__{}", prefix, method);
            if self.fn_sigs.contains_key(&qname) {
                return Ok(Some(qname));
            }
            return Ok(None);
        }
        if let Some(cands) = self.free_fns.get(method) {
            if cands.len() == 1 {
                return Ok(Some(cands[0].clone()));
            }
        }
        Ok(None)
    }

    fn callee_param_subst(
        &self,
        callee: &str,
        recv_ty: Option<&Type>,
        method_targs: &[Type],
    ) -> HashMap<String, Type> {
        let mut subst = HashMap::new();
        let Some(sig) = self.fn_sigs.get(callee) else {
            return subst;
        };
        if let (Some(self_param_ty), Some(rty)) = (sig.param_tys.first(), recv_ty) {
            unify_type_params(self_param_ty, rty, &mut subst);
        }
        let mut m_iter = method_targs.iter();
        for tp in &sig.type_params {
            if !subst.contains_key(tp) {
                if let Some(ta) = m_iter.next() {
                    subst.insert(tp.clone(), ta.clone());
                }
            }
        }
        subst
    }

    fn lookup_struct(&self, name: &str) -> Option<&StructDecl> {
        self.structs.get(name).or_else(|| {
            let short = strip_qualifier(name);
            self.structs
                .values()
                .find(|s| strip_qualifier(&s.name) == short)
        })
    }

    fn lookup_enum(&self, name: &str) -> Option<&EnumDecl> {
        self.enums.get(name).or_else(|| {
            let short = strip_qualifier(name);
            self.enums
                .values()
                .find(|e| strip_qualifier(&e.name) == short)
        })
    }

    fn lookup_field_chain_ty(&self, base: Option<&Type>, fields: &[String]) -> Option<Type> {
        let mut cur = base?.clone();
        for f in fields {
            cur = self.lookup_field_ty(&cur, f)?;
        }
        Some(cur)
    }

    fn lookup_field_ty(&self, base: &Type, field: &str) -> Option<Type> {
        if matches!(base, Type::Slice(_)) && field == "len" {
            return Some(Type::I64);
        }
        let (sname, targs) = match base {
            Type::Struct(n) => (n.as_str(), &[][..]),
            Type::Generic { name, args } => (name.as_str(), args.as_slice()),
            _ => return None,
        };
        let decl = self.lookup_struct(sname)?;
        let mut subst = HashMap::new();
        for (tp, ta) in decl.type_params.iter().zip(targs.iter()) {
            subst.insert(tp.clone(), ta.clone());
        }
        if let Some((_, fty)) = decl.fields.iter().find(|(k, _)| k == field) {
            return self.sanitize_expected_for_callee(
                substitute_type(fty, &subst),
                &decl.type_params,
                &subst,
            );
        }
        if let Some(m) = decl.models.iter().find(|m| m.name == field) {
            return self.sanitize_expected_for_callee(
                substitute_type(&m.ty, &subst),
                &decl.type_params,
                &subst,
            );
        }
        None
    }

    fn variant_payload_ty(
        &self,
        enum_name: &str,
        variant: &str,
        type_args: &[Type],
        expected: Option<&Type>,
    ) -> Option<Type> {
        let decl = self.lookup_enum(enum_name)?;
        let v = decl.variants.iter().find(|v| v.name == variant)?;
        let raw_pty = v.payload.as_ref()?;
        let mut subst = HashMap::new();
        let args = if !type_args.is_empty() {
            type_args
        } else if let Some(Type::Generic { args, .. }) = expected {
            args.as_slice()
        } else {
            &[][..]
        };
        for (tp, ta) in decl.type_params.iter().zip(args.iter()) {
            subst.insert(tp.clone(), ta.clone());
        }
        self.sanitize_expected_for_callee(
            substitute_type(raw_pty, &subst),
            &decl.type_params,
            &subst,
        )
    }

    fn pattern_payload_ty(&self, pat: &Expr, scr_ty: Option<&Type>) -> Option<Type> {
        let ExprKind::EnumVariant {
            enum_name,
            variant,
            type_args,
            ..
        } = &pat.kind
        else {
            return None;
        };
        self.variant_payload_ty(enum_name, variant, type_args, scr_ty)
    }

    fn infer_expr_ty(&self, expr: &Expr, env: &HashMap<String, Type>) -> Option<Type> {
        match &expr.kind {
            ExprKind::Int(_) => Some(Type::I64),
            ExprKind::Float(_) => Some(Type::F64),
            ExprKind::Bool(_) => Some(Type::Bool),
            ExprKind::Str(_) => Some(Type::Slice(Box::new(Type::U8))),
            ExprKind::Unit => Some(Type::Unit),
            ExprKind::Var(n) => env.get(n).cloned(),
            ExprKind::Cast(_, ty) => Some(ty.clone()),
            ExprKind::UnOp(UnOp::Not, _) => Some(Type::Bool),
            ExprKind::UnOp(UnOp::Neg, e) => self.infer_expr_ty(e, env),
            ExprKind::BinOp(op, _, _) => match op {
                BinOp::Eq
                | BinOp::Ne
                | BinOp::Lt
                | BinOp::Le
                | BinOp::Gt
                | BinOp::Ge
                | BinOp::And
                | BinOp::Or => Some(Type::Bool),
                _ => {
                    let mut steps: Vec<&Expr> = Vec::new();
                    let mut cur = expr;
                    while let ExprKind::BinOp(cop, nl, nr) = &cur.kind {
                        if matches!(
                            cop,
                            BinOp::Eq
                                | BinOp::Ne
                                | BinOp::Lt
                                | BinOp::Le
                                | BinOp::Gt
                                | BinOp::Ge
                                | BinOp::And
                                | BinOp::Or
                        ) {
                            return Some(Type::Bool);
                        }
                        steps.push(nr.as_ref());
                        cur = nl.as_ref();
                    }
                    let mut acc_ty = self.infer_expr_ty(cur, env);
                    let mut acc_weak_int = matches!(&cur.kind, ExprKind::Int(_))
                        || matches!(&cur.kind, ExprKind::UnOp(UnOp::Neg, inner) if matches!(&inner.kind, ExprKind::Int(_)));
                    let mut acc_weak_float = matches!(&cur.kind, ExprKind::Float(_))
                        || matches!(&cur.kind, ExprKind::UnOp(UnOp::Neg, inner) if matches!(&inner.kind, ExprKind::Float(_)));
                    for r in steps.into_iter().rev() {
                        let r_ty = self.infer_expr_ty(r, env);
                        if acc_weak_int {
                            if let Some(rt) = r_ty.as_ref().filter(|t| t.is_integer()) {
                                acc_ty = Some(rt.clone());
                                acc_weak_int = false;
                                continue;
                            }
                        }
                        if acc_weak_float {
                            if let Some(rt) = r_ty.as_ref().filter(|t| t.is_float()) {
                                acc_ty = Some(rt.clone());
                                acc_weak_float = false;
                                continue;
                            }
                        }
                        if acc_ty.is_none() {
                            acc_ty = r_ty;
                            acc_weak_int = false;
                            acc_weak_float = false;
                        }
                    }
                    acc_ty
                }
            },
            ExprKind::Index(a, _) => self.infer_expr_ty(a, env).and_then(|t| elem_ty(&t)),
            ExprKind::FieldAccess(base, field) => {
                let bty = self.infer_expr_ty(base, env)?;
                self.lookup_field_ty(&bty, field)
            }
            ExprKind::StructLit {
                name,
                fields,
                type_args,
            } => {
                if !type_args.is_empty() {
                    Some(Type::Generic {
                        name: name.clone(),
                        args: type_args.clone(),
                    })
                } else if let Some(decl) = self.lookup_struct(name) {
                    if !decl.type_params.is_empty() {
                        let mut subst = HashMap::new();
                        for (fname, fexpr) in fields {
                            if let Some((_, fty)) = decl.fields.iter().find(|(k, _)| k == fname) {
                                if let Some(aty) = self.infer_expr_ty(fexpr, env) {
                                    unify_type_params(fty, &aty, &mut subst);
                                }
                            }
                        }
                        if decl.type_params.iter().all(|tp| subst.contains_key(tp)) {
                            let inferred = decl
                                .type_params
                                .iter()
                                .map(|tp| subst[tp].clone())
                                .collect();
                            return Some(Type::Generic {
                                name: name.clone(),
                                args: inferred,
                            });
                        }
                    }
                    Some(Type::Struct(name.clone()))
                } else {
                    Some(Type::Struct(name.clone()))
                }
            }
            ExprKind::EnumVariant {
                enum_name,
                variant,
                payload,
                type_args,
            } => {
                if enum_name.is_empty() {
                    None
                } else if !type_args.is_empty() {
                    Some(Type::Generic {
                        name: enum_name.clone(),
                        args: type_args.clone(),
                    })
                } else if let Some(decl) = self.lookup_enum(enum_name) {
                    if !decl.type_params.is_empty() {
                        if let Some(pexpr) = payload.as_deref() {
                            if let Some(raw_pty) = decl
                                .variants
                                .iter()
                                .find(|v| v.name == *variant)
                                .and_then(|v| v.payload.as_ref())
                            {
                                let mut subst = HashMap::new();
                                if let Some(aty) = self.infer_expr_ty(pexpr, env) {
                                    unify_type_params(raw_pty, &aty, &mut subst);
                                }
                                if decl.type_params.iter().all(|tp| subst.contains_key(tp)) {
                                    let inferred = decl
                                        .type_params
                                        .iter()
                                        .map(|tp| subst[tp].clone())
                                        .collect();
                                    return Some(Type::Generic {
                                        name: enum_name.clone(),
                                        args: inferred,
                                    });
                                }
                            }
                        }
                    }
                    Some(Type::Enum(enum_name.clone()))
                } else {
                    Some(Type::Enum(enum_name.clone()))
                }
            }
            ExprKind::NewResource { name, state } => Some(Type::Resource {
                name: name.clone(),
                state: state.clone(),
            }),
            ExprKind::Call {
                callee,
                args,
                type_args,
            } => {
                if callee == "slice.from_str" {
                    return Some(Type::Slice(Box::new(Type::U8)));
                }
                if callee == "slice.len" {
                    return Some(Type::I64);
                }
                if let Some(rest) = callee.strip_prefix("__iface::") {
                    if let Some((iname, mname)) = rest.rsplit_once("::") {
                        let iface = self
                            .ifaces
                            .get(iname)
                            .or_else(|| self.ifaces.get(strip_qualifier(iname)))?;
                        let m = iface.methods.iter().find(|m| m.name == mname)?;
                        let mut subst = HashMap::new();
                        if let Some(self_ty) = type_args.first() {
                            subst.insert("Self".to_string(), self_ty.clone());
                        }
                        for (tp, ta) in iface.type_params.iter().zip(type_args.iter().skip(1)) {
                            subst.insert(tp.clone(), ta.clone());
                        }
                        return Some(substitute_type(&m.ret_ty, &subst));
                    }
                }
                let sig = self.fn_sigs.get(callee)?;
                let mut subst = HashMap::new();
                for (tp, ta) in sig.type_params.iter().zip(type_args.iter()) {
                    subst.insert(tp.clone(), ta.clone());
                }
                if subst.len() < sig.type_params.len() {
                    for (pty, arg) in sig.param_tys.iter().zip(args.iter()) {
                        if let Some(aty) = self.infer_expr_ty(arg, env) {
                            unify_type_params(pty, &aty, &mut subst);
                        }
                    }
                }
                self.sanitize_expected_for_callee(
                    substitute_type(&sig.ret_ty, &subst),
                    &sig.type_params,
                    &subst,
                )
            }
            ExprKind::IfExpr {
                then_body,
                else_body,
                ..
            } => self
                .infer_block_tail_ty(then_body, env)
                .or_else(|| self.infer_block_tail_ty(else_body, env)),
            ExprKind::MatchExpr { scrutinee, arms } => {
                let scr_ty = self.infer_expr_ty(scrutinee, env);
                arms.iter().find_map(|a| {
                    let mut arm_env = env.clone();
                    if let (Some(bind), Some(pat)) = (&a.binding, &a.pattern) {
                        if let Some(pty) = self.pattern_payload_ty(pat, scr_ty.as_ref()) {
                            arm_env.insert(bind.clone(), pty);
                        }
                    }
                    self.infer_block_tail_ty(&a.body, &arm_env)
                })
            }
            ExprKind::Try(inner) => match self.infer_expr_ty(inner, env) {
                Some(Type::Generic { name, args })
                    if matches!(strip_qualifier(&name), "Option" | "Result") =>
                {
                    args.into_iter().next()
                }
                _ => None,
            },
            _ => None,
        }
    }

    fn infer_block_tail_ty(&self, body: &[Stmt], env: &HashMap<String, Type>) -> Option<Type> {
        let mut local_env = env.clone();
        let len = body.len();
        for (idx, stmt) in body.iter().enumerate() {
            if idx + 1 == len {
                if let StmtKind::Expr(e) = &stmt.kind {
                    return self.infer_expr_ty(e, &local_env);
                }
                return None;
            }
            match &stmt.kind {
                StmtKind::Let { name, ty, value, .. } => {
                    let t = if *ty == Type::Infer {
                        self.infer_expr_ty(value, &local_env).unwrap_or(Type::Infer)
                    } else {
                        ty.clone()
                    };
                    local_env.insert(name.clone(), t);
                }
                StmtKind::LetMatch {
                    name,
                    ty,
                    scrutinee,
                    arms,
                    ..
                } => {
                    let t = if *ty == Type::Infer {
                        let scr_ty = self.infer_expr_ty(scrutinee, &local_env);
                        arms.iter()
                            .find_map(|a| {
                                let mut a_env = local_env.clone();
                                if let (Some(bind), Some(pat)) = (&a.binding, &a.pattern) {
                                    if let Some(pty) =
                                        self.pattern_payload_ty(pat, scr_ty.as_ref())
                                    {
                                        a_env.insert(bind.clone(), pty);
                                    }
                                }
                                self.infer_block_tail_ty(&a.body, &a_env)
                            })
                            .unwrap_or(Type::Infer)
                    } else {
                        ty.clone()
                    };
                    local_env.insert(name.clone(), t);
                }
                _ => {}
            }
        }
        None
    }

    fn sanitize_expected_for_callee(
        &self,
        ty: Type,
        callee_tps: &[String],
        subst: &HashMap<String, Type>,
    ) -> Option<Type> {
        if callee_tps.is_empty() {
            return Some(ty);
        }
        let unbound: HashSet<&str> = callee_tps
            .iter()
            .filter(|tp| !subst.contains_key(tp.as_str()))
            .map(String::as_str)
            .collect();
        if unbound.is_empty() {
            return Some(ty);
        }
        match ty {
            Type::Generic { name, args }
                if args.iter().any(|a| ty_mentions_any_tp(a, &unbound)) =>
            {
                if self.lookup_enum(&name).is_some() {
                    Some(Type::Enum(name))
                } else {
                    None
                }
            }
            other if ty_mentions_any_tp(&other, &unbound) => None,
            other => Some(other),
        }
    }
}

fn ty_mentions_any_tp(ty: &Type, tps: &HashSet<&str>) -> bool {
    match ty {
        Type::TypeParam(p) => tps.contains(p.as_str()),
        Type::Array(e, _) | Type::NamedArray(e, _) | Type::Slice(e) => ty_mentions_any_tp(e, tps),
        Type::Generic { args, .. } => args.iter().any(|a| ty_mentions_any_tp(a, tps)),
        _ => false,
    }
}

fn match_owner_pattern(pat: &str, actual: &str, tps: &[String]) -> bool {
    let mut bindings = HashMap::new();
    match_owner_pattern_bindings(pat, actual, tps, &mut bindings)
}

fn unify_owner_pattern_types(
    pat: &str,
    actual: &Type,
    tps: &[String],
    subst: &mut HashMap<String, Type>,
) -> bool {
    let pat = pat.trim();
    if tps.iter().any(|tp| tp == pat) {
        if let Some(prev) = subst.get(pat) {
            return prev == actual;
        }
        subst.insert(pat.to_string(), actual.clone());
        return true;
    }
    if let Some(p_in) = pat.strip_prefix('[').and_then(|s| s.strip_suffix(']')) {
        return match (split_top_level_semi(p_in), actual) {
            (Some((pe, pn)), Type::Array(ae, an)) => {
                pn.trim() == an.to_string() && unify_owner_pattern_types(pe, ae, tps, subst)
            }
            (Some((pe, pn)), Type::NamedArray(ae, an)) => {
                pn.trim() == an.as_str() && unify_owner_pattern_types(pe, ae, tps, subst)
            }
            (None, Type::Slice(ae)) => unify_owner_pattern_types(p_in, ae, tps, subst),
            _ => false,
        };
    }
    if let Some((phead, prest)) = pat.split_once('<') {
        let Some(pinner) = prest.strip_suffix('>') else {
            return false;
        };
        let pargs = split_top_level_commas(pinner);
        return match actual {
            Type::Generic { name, args }
                if phead.trim() == name.as_str() && pargs.len() == args.len() =>
            {
                pargs
                    .into_iter()
                    .zip(args.iter())
                    .all(|(pa, aa)| unify_owner_pattern_types(pa, aa, tps, subst))
            }
            Type::Slice(ae) if phead.trim() == "Slice" && pargs.len() == 1 => {
                unify_owner_pattern_types(pargs[0], ae, tps, subst)
            }
            _ => false,
        };
    }
    pat == actual.display()
}

fn match_owner_pattern_bindings(
    pat: &str,
    actual: &str,
    tps: &[String],
    bindings: &mut HashMap<String, String>,
) -> bool {
    let pat = pat.trim();
    let actual = actual.trim();
    if tps.iter().any(|tp| tp == pat) {
        if let Some(prev) = bindings.get(pat) {
            return prev == actual;
        }
        bindings.insert(pat.to_string(), actual.to_string());
        return true;
    }
    if let (Some(p_in), Some(a_in)) = (
        pat.strip_prefix('[').and_then(|s| s.strip_suffix(']')),
        actual.strip_prefix('[').and_then(|s| s.strip_suffix(']')),
    ) {
        let p_semi = split_top_level_semi(p_in);
        let a_semi = split_top_level_semi(a_in);
        return match (p_semi, a_semi) {
            (Some((pe, pn)), Some((ae, an))) => {
                pn.trim() == an.trim() && match_owner_pattern_bindings(pe, ae, tps, bindings)
            }
            (None, None) => match_owner_pattern_bindings(p_in, a_in, tps, bindings),
            _ => false,
        };
    }
    if let (Some((phead, prest)), Some((ahead, arest))) =
        (pat.split_once('<'), actual.split_once('<'))
    {
        if phead.trim() != ahead.trim() {
            return false;
        }
        let (Some(pinner), Some(ainner)) = (prest.strip_suffix('>'), arest.strip_suffix('>'))
        else {
            return false;
        };
        let pargs = split_top_level_commas(pinner);
        let aargs = split_top_level_commas(ainner);
        if pargs.len() != aargs.len() {
            return false;
        }
        return pargs
            .into_iter()
            .zip(aargs)
            .all(|(pa, aa)| match_owner_pattern_bindings(pa, aa, tps, bindings));
    }
    pat == actual
}

fn split_top_level_semi(s: &str) -> Option<(&str, &str)> {
    let mut depth = 0usize;
    for (i, ch) in s.char_indices() {
        match ch {
            '<' | '[' => depth += 1,
            '>' | ']' => depth = depth.saturating_sub(1),
            ';' if depth == 0 => return Some((&s[..i], &s[i + 1..])),
            _ => {}
        }
    }
    None
}

fn split_top_level_commas(s: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut depth = 0usize;
    let mut start = 0usize;
    for (i, ch) in s.char_indices() {
        match ch {
            '<' | '[' => depth += 1,
            '>' | ']' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                out.push(&s[start..i]);
                start = i + 1;
            }
            _ => {}
        }
    }
    out.push(&s[start..]);
    out
}

fn nominal_type_name(ty: &Type) -> Option<&str> {
    match ty {
        Type::Struct(n) | Type::Enum(n) | Type::Generic { name: n, .. } => Some(n.as_str()),
        Type::Resource { name, .. } => Some(name.as_str()),
        Type::I64 => Some("i64"),
        Type::I32 => Some("i32"),
        Type::I16 => Some("i16"),
        Type::I8 => Some("i8"),
        Type::U64 => Some("u64"),
        Type::U32 => Some("u32"),
        Type::U16 => Some("u16"),
        Type::U8 => Some("u8"),
        Type::Usize => Some("usize"),
        Type::F32 => Some("f32"),
        Type::F64 => Some("f64"),
        Type::Bool => Some("bool"),
        _ => None,
    }
}

fn enum_name_and_args(ty: &Type) -> Option<(String, Vec<Type>)> {
    match ty {
        Type::Enum(n) => Some((n.clone(), Vec::new())),
        Type::Generic { name, args } => Some((name.clone(), args.clone())),
        _ => None,
    }
}

fn elem_ty(ty: &Type) -> Option<Type> {
    match ty {
        Type::Array(e, _) | Type::NamedArray(e, _) | Type::Slice(e) => Some((**e).clone()),
        _ => None,
    }
}

fn unify_type_params(pat: &Type, actual: &Type, subst: &mut HashMap<String, Type>) {
    match (pat, actual) {
        (Type::TypeParam(p), t) if *t != Type::Infer => {
            subst.entry(p.clone()).or_insert_with(|| t.clone());
        }
        (Type::Slice(a), Type::Slice(b))
        | (Type::Array(a, _), Type::Array(b, _))
        | (Type::NamedArray(a, _), Type::NamedArray(b, _)) => unify_type_params(a, b, subst),
        (
            Type::Generic {
                name: n1,
                args: a1,
            },
            Type::Generic {
                name: n2,
                args: a2,
            },
        ) if strip_qualifier(n1) == strip_qualifier(n2) && a1.len() == a2.len() => {
            for (x, y) in a1.iter().zip(a2.iter()) {
                unify_type_params(x, y, subst);
            }
        }
        _ => {}
    }
}

fn substitute_type(ty: &Type, subst: &HashMap<String, Type>) -> Type {
    if subst.is_empty() {
        return ty.clone();
    }
    match ty {
        Type::TypeParam(p) => subst.get(p).cloned().unwrap_or_else(|| ty.clone()),
        Type::Slice(e) => Type::Slice(Box::new(substitute_type(e, subst))),
        Type::Array(e, n) => Type::Array(Box::new(substitute_type(e, subst)), *n),
        Type::NamedArray(e, n) => Type::NamedArray(Box::new(substitute_type(e, subst)), n.clone()),
        Type::Generic { name, args } => Type::Generic {
            name: name.clone(),
            args: args.iter().map(|a| substitute_type(a, subst)).collect(),
        },
        other => other.clone(),
    }
}

pub fn resolve_surface(program: &mut Program) -> Result<(), String> {
    substitute_consts_in_struct_defaults(program);
    if program_needs_surface_resolve(program) {
        let resolver = SurfaceResolver::new(program);
        resolver.resolve_program(program)?;
    }
    desugar_control_exprs(program)?;
    Ok(())
}

fn eval_simple_const_lit(e: &Expr, known: &HashMap<String, ExprKind>) -> Option<ExprKind> {
    match &e.kind {
        ExprKind::Int(n) => Some(ExprKind::Int(*n)),
        ExprKind::Bool(b) => Some(ExprKind::Bool(*b)),
        ExprKind::Float(bits) => Some(ExprKind::Float(*bits)),
        ExprKind::Var(n) => match known.get(n)? {
            ExprKind::Cast(inner, _) => Some(inner.kind.clone()),
            other => Some(other.clone()),
        },
        ExprKind::Cast(inner, ty) => match eval_simple_const_lit(inner, known)? {
            ExprKind::Int(v) if ty.is_integer() => {
                let (lo, hi) = ty.int_bounds()?;
                (lo..=hi).contains(&i128::from(v)).then_some(ExprKind::Int(v))
            }
            ExprKind::Int(v) if ty.is_float() => {
                let fv = if *ty == Type::F32 { (v as f32) as f64 } else { v as f64 };
                fv.is_finite().then(|| ExprKind::Float(fv.to_bits()))
            }
            ExprKind::Float(bits) if ty.is_float() => {
                let v = f64::from_bits(bits);
                let fv = if *ty == Type::F32 { (v as f32) as f64 } else { v };
                fv.is_finite().then(|| ExprKind::Float(fv.to_bits()))
            }
            _ => None,
        },
        ExprKind::UnOp(UnOp::Neg, x) => match eval_simple_const_lit(x, known)? {
            ExprKind::Int(n) => n.checked_neg().map(ExprKind::Int),
            ExprKind::Float(b) => {
                let v = -f64::from_bits(b);
                v.is_finite().then(|| ExprKind::Float(v.to_bits()))
            }
            _ => None,
        },
        ExprKind::UnOp(UnOp::Not, x) => match eval_simple_const_lit(x, known)? {
            ExprKind::Bool(b) => Some(ExprKind::Bool(!b)),
            _ => None,
        },
        ExprKind::BinOp(op, l, r) => match (
            eval_simple_const_lit(l, known)?,
            eval_simple_const_lit(r, known)?,
        ) {
            (ExprKind::Int(a), ExprKind::Int(b)) => match op {
                BinOp::Add => a.checked_add(b).map(ExprKind::Int),
                BinOp::Sub => a.checked_sub(b).map(ExprKind::Int),
                BinOp::Mul => a.checked_mul(b).map(ExprKind::Int),
                BinOp::Div if b != 0 => a.checked_div(b).map(ExprKind::Int),
                BinOp::Mod if b != 0 => a.checked_rem(b).map(ExprKind::Int),
                BinOp::BitAnd => Some(ExprKind::Int(a & b)),
                BinOp::BitOr => Some(ExprKind::Int(a | b)),
                BinOp::BitXor => Some(ExprKind::Int(a ^ b)),
                BinOp::Shl => u32::try_from(b)
                    .ok()
                    .and_then(|s| (s < 64).then(|| ExprKind::Int(a.wrapping_shl(s)))),
                BinOp::Shr => u32::try_from(b)
                    .ok()
                    .and_then(|s| (s < 64).then(|| ExprKind::Int(a.wrapping_shr(s)))),
                BinOp::Eq => Some(ExprKind::Bool(a == b)),
                BinOp::Ne => Some(ExprKind::Bool(a != b)),
                BinOp::Lt => Some(ExprKind::Bool(a < b)),
                BinOp::Le => Some(ExprKind::Bool(a <= b)),
                BinOp::Gt => Some(ExprKind::Bool(a > b)),
                BinOp::Ge => Some(ExprKind::Bool(a >= b)),
                _ => None,
            },
            (ExprKind::Float(ab), ExprKind::Float(bb)) => {
                let (a, b) = (f64::from_bits(ab), f64::from_bits(bb));
                match op {
                    BinOp::Add => { let v = a + b; v.is_finite().then(|| ExprKind::Float(v.to_bits())) }
                    BinOp::Sub => { let v = a - b; v.is_finite().then(|| ExprKind::Float(v.to_bits())) }
                    BinOp::Mul => { let v = a * b; v.is_finite().then(|| ExprKind::Float(v.to_bits())) }
                    BinOp::Div if b != 0.0 => { let v = a / b; v.is_finite().then(|| ExprKind::Float(v.to_bits())) }
                    BinOp::Eq => Some(ExprKind::Bool(a == b)),
                    BinOp::Ne => Some(ExprKind::Bool(a != b)),
                    BinOp::Lt => Some(ExprKind::Bool(a < b)),
                    BinOp::Le => Some(ExprKind::Bool(a <= b)),
                    BinOp::Gt => Some(ExprKind::Bool(a > b)),
                    BinOp::Ge => Some(ExprKind::Bool(a >= b)),
                    _ => None,
                }
            }
            (ExprKind::Bool(a), ExprKind::Bool(b)) => match op {
                BinOp::And => Some(ExprKind::Bool(a && b)),
                BinOp::Or => Some(ExprKind::Bool(a || b)),
                BinOp::Eq => Some(ExprKind::Bool(a == b)),
                BinOp::Ne => Some(ExprKind::Bool(a != b)),
                _ => None,
            },
            _ => None,
        },
        _ => None,
    }
}

fn subst_const_lits_in_expr(expr: &mut Expr, known: &HashMap<String, ExprKind>) {
    let mut stack: Vec<&mut Expr> = vec![expr];
    while let Some(cur) = stack.pop() {
        if let ExprKind::Var(n) = &cur.kind {
            if let Some(lit) = known.get(n) {
                cur.kind = lit.clone();
                continue;
            }
        }
        match &mut cur.kind {
            ExprKind::BinOp(_, l, r) | ExprKind::Index(l, r) => {
                stack.push(r.as_mut());
                stack.push(l.as_mut());
            }
            ExprKind::UnOp(_, x)
            | ExprKind::Cast(x, _)
            | ExprKind::FieldAccess(x, _)
            | ExprKind::Try(x)
            | ExprKind::ArrayRepeat(x, _)
            | ExprKind::ArrayRepeatConst(x, _) => stack.push(x.as_mut()),
            ExprKind::Call { args, .. } => {
                for a in args {
                    stack.push(a);
                }
            }
            ExprKind::MethodCall { receiver, args, .. } => {
                stack.push(receiver.as_mut());
                for a in args {
                    stack.push(a);
                }
            }
            ExprKind::ArrayLit(xs) => {
                for x in xs {
                    stack.push(x);
                }
            }
            ExprKind::StructLit { fields, .. } => {
                for (_, v) in fields {
                    stack.push(v);
                }
            }
            ExprKind::EnumVariant { payload: Some(p), .. } => stack.push(p.as_mut()),
            ExprKind::IfExpr { cond, then_body, else_body } => {
                stack.push(cond.as_mut());
                subst_const_lits_in_stmts(then_body, known);
                subst_const_lits_in_stmts(else_body, known);
            }
            ExprKind::MatchExpr { scrutinee, arms } => {
                stack.push(scrutinee.as_mut());
                for a in arms {
                    subst_const_lits_in_stmts(&mut a.body, known);
                }
            }
            _ => {}
        }
    }
}

fn subst_const_lits_in_stmts(stmts: &mut [Stmt], known: &HashMap<String, ExprKind>) {
    let mut shadowed: HashSet<String> = HashSet::new();
    let mut active = known.clone();
    for s in stmts {
        match &mut s.kind {
            StmtKind::Let { name, value, .. } => {
                subst_const_lits_in_expr(value, &active);
                if shadowed.insert(name.clone()) {
                    active.remove(name);
                }
            }
            StmtKind::LetMatch { name, scrutinee, arms, .. } => {
                subst_const_lits_in_expr(scrutinee, &active);
                for a in arms {
                    let mut arm_map = active.clone();
                    if let Some(ref b) = a.binding {
                        arm_map.remove(b);
                    }
                    subst_const_lits_in_stmts(&mut a.body, &arm_map);
                }
                if shadowed.insert(name.clone()) {
                    active.remove(name);
                }
            }
            StmtKind::Assign { value, .. }
            | StmtKind::FieldAssign { value, .. }
            | StmtKind::Return(value)
            | StmtKind::Expr(value) => subst_const_lits_in_expr(value, &active),
            StmtKind::IndexAssign { index, value, .. } => {
                subst_const_lits_in_expr(index, &active);
                subst_const_lits_in_expr(value, &active);
            }
            StmtKind::If { cond, then_body, else_body } => {
                subst_const_lits_in_expr(cond, &active);
                subst_const_lits_in_stmts(then_body, &active);
                subst_const_lits_in_stmts(else_body, &active);
            }
            StmtKind::While { cond, body, .. } => {
                subst_const_lits_in_expr(cond, &active);
                subst_const_lits_in_stmts(body, &active);
            }
            StmtKind::Match { scrutinee, arms } => {
                subst_const_lits_in_expr(scrutinee, &active);
                for a in arms {
                    let mut arm_map = active.clone();
                    if let Some(ref b) = a.binding {
                        arm_map.remove(b);
                    }
                    subst_const_lits_in_stmts(&mut a.body, &arm_map);
                }
            }
            _ => {}
        }
    }
}

fn substitute_consts_in_struct_defaults(program: &mut Program) {
    if program.consts.is_empty()
        || !program
            .structs
            .iter()
            .any(|s| s.defaults.iter().any(Option::is_some))
    {
        return;
    }
    let mut known: HashMap<String, ExprKind> = HashMap::new();
    loop {
        let before = known.len();
        for c in &program.consts {
            if known.contains_key(&c.name) {
                continue;
            }
            if let Some(lit) = eval_simple_const_lit(&c.value, &known) {
                let typed = match (&c.ty, lit) {
                    (ty, ExprKind::Int(n)) if ty.is_integer() => ExprKind::Cast(
                        Box::new(Expr {
                            kind: ExprKind::Int(n),
                            span: c.span,
                        }),
                        ty.clone(),
                    ),
                    (ty, ExprKind::Float(bits)) if ty.is_float() => ExprKind::Cast(
                        Box::new(Expr {
                            kind: ExprKind::Float(bits),
                            span: c.span,
                        }),
                        ty.clone(),
                    ),
                    (_, other) => other,
                };
                known.insert(c.name.clone(), typed);
            }
        }
        if known.len() == before {
            break;
        }
    }
    if known.is_empty() {
        return;
    }
    for s in &mut program.structs {
        for d in s.defaults.iter_mut().flatten() {
            subst_const_lits_in_expr(d, &known);
        }
    }
}

fn program_needs_surface_resolve(program: &Program) -> bool {
    if program.functions.iter().any(|f| f.method_of.is_some()) {
        return true;
    }
    program.consts.iter().any(|c| expr_needs_surface(&c.value))
        || program.structs.iter().any(|s| {
            s.defaults
                .iter()
                .any(|d| d.as_ref().is_some_and(expr_needs_surface))
                || s.invariants.iter().any(expr_needs_surface)
                || s.models.iter().any(|m| expr_needs_surface(&m.expr))
        }) || program.ifaces.iter().any(|iface| {
        iface.methods.iter().any(|m| {
            m.params
                .iter()
                .any(|p| p.refinement.as_ref().is_some_and(expr_needs_surface))
                || m.requires.iter().any(expr_needs_surface)
                || m.ensures.iter().any(expr_needs_surface)
                || m.ret_refinement.as_ref().is_some_and(expr_needs_surface)
                || m.decreases.as_ref().is_some_and(expr_needs_surface)
        })
    }) || program.functions.iter().any(|f| {
        f.params
            .iter()
            .any(|p| p.refinement.as_ref().is_some_and(expr_needs_surface))
            || f.requires.iter().any(expr_needs_surface)
            || f.ensures.iter().any(expr_needs_surface)
            || f.ret_refinement.as_ref().is_some_and(expr_needs_surface)
            || f.decreases.as_ref().is_some_and(expr_needs_surface)
            || stmts_need_surface(&f.body)
    }) || program.drops.iter().any(|d| stmts_need_surface(&d.body))
}

fn stmts_need_surface(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|s| match &s.kind {
        StmtKind::Let {
            value, refinement, ..
        } => expr_needs_surface(value) || refinement.as_ref().is_some_and(expr_needs_surface),
        StmtKind::LetMatch {
            scrutinee,
            arms,
            refinement,
            ..
        } => {
            expr_needs_surface(scrutinee)
                || refinement.as_ref().is_some_and(expr_needs_surface)
                || arms.iter().any(|a| {
                    a.pattern.as_ref().is_some_and(expr_needs_surface)
                        || stmts_need_surface(&a.body)
                })
        }
        StmtKind::Assign { value, .. } | StmtKind::FieldAssign { value, .. } => {
            expr_needs_surface(value)
        }
        StmtKind::IndexAssign { index, value, .. } => {
            expr_needs_surface(index) || expr_needs_surface(value)
        }
        StmtKind::If {
            cond,
            then_body,
            else_body,
        } => {
            expr_needs_surface(cond)
                || stmts_need_surface(then_body)
                || stmts_need_surface(else_body)
        }
        StmtKind::Match { scrutinee, arms } => {
            expr_needs_surface(scrutinee)
                || arms.iter().any(|a| {
                    a.pattern.as_ref().is_some_and(expr_needs_surface)
                        || stmts_need_surface(&a.body)
                })
        }
        StmtKind::While {
            cond,
            invariants,
            decreases,
            body,
        } => {
            expr_needs_surface(cond)
                || invariants.iter().any(expr_needs_surface)
                || decreases.as_ref().is_some_and(expr_needs_surface)
                || stmts_need_surface(body)
        }
        StmtKind::Return(e) | StmtKind::Expr(e) => expr_needs_surface(e),
        StmtKind::Break | StmtKind::Transition { .. } | StmtKind::Consume { .. } => false,
    })
}

fn expr_needs_surface(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::MethodCall { .. }
        | ExprKind::Try(_)
        | ExprKind::IfExpr { .. }
        | ExprKind::MatchExpr { .. } => true,
        ExprKind::EnumVariant {
            enum_name, payload, ..
        } => enum_name.is_empty() || payload.as_deref().is_some_and(expr_needs_surface),
        ExprKind::Call { callee, args, .. } => {
            callee.contains("::") || args.iter().any(expr_needs_surface)
        }
        ExprKind::BinOp(_, _, _) => {
            let mut cur = e;
            let mut rights = Vec::new();
            while let ExprKind::BinOp(_, l, r) = &cur.kind {
                rights.push(r.as_ref());
                cur = l;
            }
            expr_needs_surface(cur) || rights.into_iter().any(expr_needs_surface)
        }
        ExprKind::Index(l, r) => expr_needs_surface(l) || expr_needs_surface(r),
        ExprKind::UnOp(_, x)
        | ExprKind::Cast(x, _)
        | ExprKind::FieldAccess(x, _)
        | ExprKind::ArrayRepeat(x, _)
        | ExprKind::ArrayRepeatConst(x, _) => expr_needs_surface(x),
        ExprKind::ArrayLit(xs) => xs.iter().any(expr_needs_surface),
        ExprKind::StructLit { fields, .. } => fields.iter().any(|(_, v)| expr_needs_surface(v)),
        ExprKind::Int(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Str(_)
        | ExprKind::Unit
        | ExprKind::Var(_)
        | ExprKind::NewResource { .. } => false,
    }
}
