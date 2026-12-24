use std::collections::{BTreeMap, BTreeSet, HashMap};
use word_ast::ast::*;
use crate::cap::fn_canonical_key;

pub(crate) fn paths_overlap(a: &str, b: &str) -> bool {
    a == b
        || (a.len() < b.len() && b.as_bytes().get(a.len()) == Some(&b'.') && b.starts_with(a))
        || (b.len() < a.len() && a.as_bytes().get(b.len()) == Some(&b'.') && a.starts_with(b))
}

pub(crate) fn collect_all_struct_slice_fields(
    sname: &str,
    prefix: &str,
    structs: &HashMap<String, Vec<(String, Type, Option<Expr>)>>,
    out: &mut BTreeSet<String>,
    _depth: usize,
) {
    let mut visiting = Vec::new();
    collect_all_struct_slice_fields_inner(sname, prefix, structs, out, &mut visiting);
}

fn ty_may_contain_slice(
    ty: &Type,
    structs: &HashMap<String, Vec<(String, Type, Option<Expr>)>>,
    visiting: &mut Vec<String>,
) -> bool {
    match ty {
        Type::Slice(_) | Type::Enum(_) | Type::TypeParam(_) => true,
        Type::Array(e, _) | Type::NamedArray(e, _) => ty_may_contain_slice(e, structs, visiting),
        Type::Struct(sub) => {
            if visiting.iter().any(|s| s == sub) {
                return false;
            }
            visiting.push(sub.clone());
            let hit = structs
                .get(sub)
                .is_some_and(|fs| fs.iter().any(|(_, ft, _)| ty_may_contain_slice(ft, structs, visiting)));
            visiting.pop();
            hit
        }
        Type::Generic { name: sub, args } => {
            if !structs.contains_key(sub) {
                return true;
            }
            if args.iter().any(|a| ty_may_contain_slice(a, structs, visiting)) {
                return true;
            }
            if visiting.iter().any(|s| s == sub) {
                return false;
            }
            visiting.push(sub.clone());
            let hit = structs
                .get(sub)
                .is_some_and(|fs| fs.iter().any(|(_, ft, _)| ty_may_contain_slice(ft, structs, visiting)));
            visiting.pop();
            hit
        }
        _ => false,
    }
}

fn collect_all_struct_slice_fields_inner(
    sname: &str,
    prefix: &str,
    structs: &HashMap<String, Vec<(String, Type, Option<Expr>)>>,
    out: &mut BTreeSet<String>,
    visiting: &mut Vec<String>,
) {
    if visiting.iter().any(|s| s == sname) {
        return;
    }
    visiting.push(sname.to_string());
    if let Some(fields) = structs.get(sname) {
        for (fname, fty, _) in fields {
            let rel = if prefix.is_empty() {
                fname.clone()
            } else {
                format!("{}.{}", prefix, fname)
            };
            match fty {
                Type::Slice(_) | Type::Enum(_) | Type::TypeParam(_) => {
                    out.insert(rel);
                }
                Type::Array(e, _) | Type::NamedArray(e, _) => {
                    if ty_may_contain_slice(e, structs, visiting) {
                        out.insert(rel);
                    }
                }
                Type::Struct(sub) => {
                    collect_all_struct_slice_fields_inner(sub, &rel, structs, out, visiting);
                }
                Type::Generic { name: sub, .. } => {
                    if structs.contains_key(sub) {
                        collect_all_struct_slice_fields_inner(sub, &rel, structs, out, visiting);
                    } else {
                        out.insert(rel);
                    }
                }
                _ => {}
            }
        }
    }
    visiting.pop();
}

pub(crate) fn enum_may_contain_slice(
    ename: &str,
    structs: &HashMap<String, Vec<(String, Type, Option<Expr>)>>,
    enums: &HashMap<String, HashMap<String, EnumVariantDecl>>,
    depth: usize,
) -> bool {
    if depth > 16 {
        return true;
    }
    if let Some(vmap) = enums.get(ename) {
        for vdecl in vmap.values() {
            if let Some(ref pty) = vdecl.payload {
                match pty {
                    Type::Slice(_) | Type::TypeParam(_) => return true,
                    Type::Array(e, _) | Type::NamedArray(e, _) => {
                        let mut v = Vec::new();
                        if ty_may_contain_slice(e, structs, &mut v) {
                            return true;
                        }
                    }
                    Type::Struct(sname) => {
                        let mut sf = BTreeSet::new();
                        collect_all_struct_slice_fields(sname, "", structs, &mut sf, 0);
                        if !sf.is_empty() {
                            return true;
                        }
                    }
                    Type::Enum(sub) => {
                        if enum_may_contain_slice(sub, structs, enums, depth + 1) {
                            return true;
                        }
                    }
                    Type::Generic { name: sub, args } => {
                        if enums.contains_key(sub) {
                            if enum_may_contain_slice(sub, structs, enums, depth + 1) {
                                return true;
                            }
                        } else if structs.contains_key(sub) {
                            let mut sf = BTreeSet::new();
                            collect_all_struct_slice_fields(sub, "", structs, &mut sf, 0);
                            if !sf.is_empty() {
                                return true;
                            }
                        }
                        let mut v = Vec::new();
                        if args.iter().any(|a| ty_may_contain_slice(a, structs, &mut v)) {
                            return true;
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    false
}

pub(crate) fn resolve_summary_callee_key(
    caller_crate: &str,
    callee: &str,
    name_to_key: &BTreeMap<String, String>,
) -> Option<String> {
    if !callee.contains("::") && !caller_crate.is_empty() {
        let same = format!("{}::{}", caller_crate, callee);
        if name_to_key.contains_key(&same) {
            return Some(same);
        }
    }
    name_to_key.get(callee).cloned()
}

pub(crate) fn expr_contains_ro_slice_source(
    e: &Expr,
    caller_crate: &str,
    name_to_key: &BTreeMap<String, String>,
    fn_returns_ro_slice: &BTreeMap<String, bool>,
) -> bool {
    match &e.kind {
        ExprKind::Call { callee, args, .. } => {
            if callee == "slice.from_str" || callee == "os.env" {
                return true;
            }
            if let Some(ckey) = resolve_summary_callee_key(caller_crate, callee, name_to_key) {
                if fn_returns_ro_slice.get(&ckey) == Some(&true) {
                    return true;
                }
            }
            args.iter()
                .any(|a| expr_contains_ro_slice_source(a, caller_crate, name_to_key, fn_returns_ro_slice))
        }
        ExprKind::BinOp(_, l, r) => {
            expr_contains_ro_slice_source(l, caller_crate, name_to_key, fn_returns_ro_slice)
                || expr_contains_ro_slice_source(r, caller_crate, name_to_key, fn_returns_ro_slice)
        }
        ExprKind::UnOp(_, x)
        | ExprKind::Cast(x, _)
        | ExprKind::FieldAccess(x, _)
        | ExprKind::ArrayRepeat(x, _)
        | ExprKind::ArrayRepeatConst(x, _) => {
            expr_contains_ro_slice_source(x, caller_crate, name_to_key, fn_returns_ro_slice)
        }
        ExprKind::Index(a, i) => {
            expr_contains_ro_slice_source(a, caller_crate, name_to_key, fn_returns_ro_slice)
                || expr_contains_ro_slice_source(i, caller_crate, name_to_key, fn_returns_ro_slice)
        }
        ExprKind::ArrayLit(xs) => xs
            .iter()
            .any(|x| expr_contains_ro_slice_source(x, caller_crate, name_to_key, fn_returns_ro_slice)),
        ExprKind::StructLit { fields, .. } => fields
            .iter()
            .any(|(_, v)| expr_contains_ro_slice_source(v, caller_crate, name_to_key, fn_returns_ro_slice)),
        ExprKind::EnumVariant { payload: Some(p), .. } => {
            expr_contains_ro_slice_source(p, caller_crate, name_to_key, fn_returns_ro_slice)
        }
        _ => false,
    }
}

pub(crate) fn stmts_contain_ro_slice_source(
    stmts: &[Stmt],
    caller_crate: &str,
    name_to_key: &BTreeMap<String, String>,
    fn_returns_ro_slice: &BTreeMap<String, bool>,
) -> bool {
    for s in stmts {
        let hit = match &s.kind {
            StmtKind::Let { value, .. } => {
                expr_contains_ro_slice_source(value, caller_crate, name_to_key, fn_returns_ro_slice)
            }
            StmtKind::LetMatch { scrutinee, arms, .. } => {
                expr_contains_ro_slice_source(scrutinee, caller_crate, name_to_key, fn_returns_ro_slice)
                    || arms.iter().any(|a| {
                        stmts_contain_ro_slice_source(&a.body, caller_crate, name_to_key, fn_returns_ro_slice)
                    })
            }
            StmtKind::Assign { value, .. } | StmtKind::FieldAssign { value, .. } => {
                expr_contains_ro_slice_source(value, caller_crate, name_to_key, fn_returns_ro_slice)
            }
            StmtKind::IndexAssign { index, value, .. } => {
                expr_contains_ro_slice_source(index, caller_crate, name_to_key, fn_returns_ro_slice)
                    || expr_contains_ro_slice_source(value, caller_crate, name_to_key, fn_returns_ro_slice)
            }
            StmtKind::If { cond, then_body, else_body } => {
                expr_contains_ro_slice_source(cond, caller_crate, name_to_key, fn_returns_ro_slice)
                    || stmts_contain_ro_slice_source(then_body, caller_crate, name_to_key, fn_returns_ro_slice)
                    || stmts_contain_ro_slice_source(else_body, caller_crate, name_to_key, fn_returns_ro_slice)
            }
            StmtKind::Match { scrutinee, arms } => {
                expr_contains_ro_slice_source(scrutinee, caller_crate, name_to_key, fn_returns_ro_slice)
                    || arms.iter().any(|a| {
                        stmts_contain_ro_slice_source(&a.body, caller_crate, name_to_key, fn_returns_ro_slice)
                    })
            }
            StmtKind::While { cond, body, .. } => {
                expr_contains_ro_slice_source(cond, caller_crate, name_to_key, fn_returns_ro_slice)
                    || stmts_contain_ro_slice_source(body, caller_crate, name_to_key, fn_returns_ro_slice)
            }
            StmtKind::Return(e) | StmtKind::Expr(e) => {
                expr_contains_ro_slice_source(e, caller_crate, name_to_key, fn_returns_ro_slice)
            }
            _ => false,
        };
        if hit {
            return true;
        }
    }
    false
}

pub(crate) fn expr_loop_uaf_origins(
    e: &Expr,
    freed_in_loop: &BTreeSet<String>,
    origins: &BTreeMap<String, BTreeSet<String>>,
    tainted: &BTreeSet<String>,
) -> (BTreeSet<String>, bool) {
    match &e.kind {
        ExprKind::Var(v) => {
            let mut orig = origins.get(v).cloned().unwrap_or_default();
            let mut t = tainted.contains(v);
            let dot = format!("{}.", v);
            for (k, o) in origins {
                if k.starts_with(&dot) {
                    orig.extend(o.iter().cloned());
                }
            }
            for k in tainted {
                if k.starts_with(&dot) {
                    t = true;
                }
            }
            if orig.iter().any(|b| freed_in_loop.contains(b)) {
                t = true;
            }
            (orig, t)
        }
        ExprKind::FieldAccess(_, _) => {
            if let Some(full) = field_path(e) {
                let orig = origins.get(&full).cloned().unwrap_or_default();
                let t = tainted.contains(&full) || orig.iter().any(|b| freed_in_loop.contains(b));
                return (orig, t);
            }
            (BTreeSet::new(), false)
        }
        ExprKind::Call { callee, args, .. } => match callee.as_str() {
            "slice.from_buf" => {
                if let Some(Expr { kind: ExprKind::Var(b), .. }) = args.first() {
                    let mut orig = BTreeSet::new();
                    orig.insert(b.clone());
                    let t = freed_in_loop.contains(b);
                    return (orig, t);
                }
                (BTreeSet::new(), false)
            }
            "slice.sub" | "slice.subslice" => {
                if let Some(a0) = args.first() {
                    return expr_loop_uaf_origins(a0, freed_in_loop, origins, tainted);
                }
                (BTreeSet::new(), false)
            }
            _ => (BTreeSet::new(), false),
        },
        ExprKind::EnumVariant { payload: Some(p), .. } => {
            expr_loop_uaf_origins(p, freed_in_loop, origins, tainted)
        }
        ExprKind::ArrayLit(xs) => {
            let mut orig = BTreeSet::new();
            let mut t = false;
            for x in xs {
                let (fo, ft) = expr_loop_uaf_origins(x, freed_in_loop, origins, tainted);
                orig.extend(fo);
                t |= ft;
            }
            (orig, t)
        }
        ExprKind::ArrayRepeat(x, _) | ExprKind::ArrayRepeatConst(x, _) | ExprKind::Index(x, _) => {
            expr_loop_uaf_origins(x, freed_in_loop, origins, tainted)
        }
        ExprKind::StructLit { fields, .. } => {
            let mut orig = BTreeSet::new();
            let mut t = false;
            for (_, v) in fields {
                let (fo, ft) = expr_loop_uaf_origins(v, freed_in_loop, origins, tainted);
                orig.extend(fo);
                t |= ft;
            }
            (orig, t)
        }
        _ => (BTreeSet::new(), false),
    }
}

pub(crate) fn scan_stmts_loop_uaf_escape(
    stmts: &[Stmt],
    freed_in_loop: &BTreeSet<String>,
    origins: &mut BTreeMap<String, BTreeSet<String>>,
    tainted: &mut BTreeSet<String>,
) {
    for s in stmts {
        match &s.kind {
            StmtKind::Let { name, value, .. } | StmtKind::Assign { name, value } => {
                let (orig, t) = expr_loop_uaf_origins(value, freed_in_loop, origins, tainted);
                if !orig.is_empty() {
                    origins.entry(name.clone()).or_default().extend(orig);
                }
                if t {
                    tainted.insert(name.clone());
                }
            }
            StmtKind::FieldAssign { target, fields, value } => {
                let full = if fields.is_empty() {
                    target.clone()
                } else {
                    format!("{}.{}", target, fields.join("."))
                };
                let (orig, t) = expr_loop_uaf_origins(value, freed_in_loop, origins, tainted);
                if !orig.is_empty() {
                    origins.entry(full.clone()).or_default().extend(orig);
                }
                if t {
                    tainted.insert(full);
                }
            }
            StmtKind::LetMatch { name, scrutinee, arms, .. } => {
                let (so, st_t) = expr_loop_uaf_origins(scrutinee, freed_in_loop, origins, tainted);
                for a in arms {
                    if let Some(ref bname) = a.binding {
                        if !so.is_empty() {
                            origins.entry(bname.clone()).or_default().extend(so.iter().cloned());
                        }
                        if st_t {
                            tainted.insert(bname.clone());
                        }
                    }
                    scan_stmts_loop_uaf_escape(&a.body, freed_in_loop, origins, tainted);
                    if let Some(Stmt { kind: StmtKind::Expr(val_e), .. }) = a.body.last() {
                        let (vo, vt) = expr_loop_uaf_origins(val_e, freed_in_loop, origins, tainted);
                        if !vo.is_empty() {
                            origins.entry(name.clone()).or_default().extend(vo);
                        }
                        if vt {
                            tainted.insert(name.clone());
                        }
                    }
                }
            }
            StmtKind::If { then_body, else_body, .. } => {
                scan_stmts_loop_uaf_escape(then_body, freed_in_loop, origins, tainted);
                scan_stmts_loop_uaf_escape(else_body, freed_in_loop, origins, tainted);
            }
            StmtKind::Match { scrutinee, arms } => {
                let (so, st_t) = expr_loop_uaf_origins(scrutinee, freed_in_loop, origins, tainted);
                for a in arms {
                    if let Some(ref bname) = a.binding {
                        if !so.is_empty() {
                            origins.entry(bname.clone()).or_default().extend(so.iter().cloned());
                        }
                        if st_t {
                            tainted.insert(bname.clone());
                        }
                    }
                    scan_stmts_loop_uaf_escape(&a.body, freed_in_loop, origins, tainted);
                }
            }
            StmtKind::While { body, .. } => {
                scan_stmts_loop_uaf_escape(body, freed_in_loop, origins, tainted);
            }
            _ => {}
        }
    }
}

pub(crate) struct RoSummaryCtx<'a> {
    pub(crate) caller_crate: &'a str,
    pub(crate) structs: &'a HashMap<String, Vec<(String, Type, Option<Expr>)>>,
    pub(crate) enums: &'a HashMap<String, HashMap<String, EnumVariantDecl>>,
    pub(crate) name_to_key: &'a BTreeMap<String, String>,
    pub(crate) fn_returns_ro_slice: &'a BTreeMap<String, bool>,
    pub(crate) fn_returns_ro_struct_fields: &'a BTreeMap<String, BTreeSet<String>>,
    pub(crate) fn_returns_ro_enum: &'a BTreeMap<String, bool>,
    pub(crate) fn_writes_ro_to_param_fields: &'a BTreeMap<String, BTreeMap<usize, BTreeSet<String>>>,
}

impl<'a> RoSummaryCtx<'a> {
    pub(crate) fn scan_expr_call_ro_writes(
        &self,
        e: &Expr,
        ro_struct_fields: &mut BTreeMap<String, BTreeSet<String>>,
    ) {
        match &e.kind {
            ExprKind::Call { callee, args, .. } => {
                for a in args {
                    self.scan_expr_call_ro_writes(a, ro_struct_fields);
                }
                if let Some(ckey) = resolve_summary_callee_key(self.caller_crate, callee, self.name_to_key) {
                    if let Some(param_map) = self.fn_writes_ro_to_param_fields.get(&ckey) {
                        for (&pidx, rels) in param_map {
                            if let Some(arg) = args.get(pidx) {
                                if let (Some(root), Some(full)) = (field_root(arg), field_path(arg)) {
                                    let prefix = full.strip_prefix(&format!("{}.", root)).unwrap_or("");
                                    let entry = ro_struct_fields.entry(root.to_string()).or_default();
                                    for rel in rels {
                                        if prefix.is_empty() {
                                            entry.insert(rel.clone());
                                        } else {
                                            entry.insert(format!("{}.{}", prefix, rel));
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            ExprKind::BinOp(_, l, r) => {
                self.scan_expr_call_ro_writes(l, ro_struct_fields);
                self.scan_expr_call_ro_writes(r, ro_struct_fields);
            }
            ExprKind::UnOp(_, x)
            | ExprKind::Cast(x, _)
            | ExprKind::FieldAccess(x, _)
            | ExprKind::ArrayRepeat(x, _)
            | ExprKind::ArrayRepeatConst(x, _) => {
                self.scan_expr_call_ro_writes(x, ro_struct_fields);
            }
            ExprKind::Index(a, i) => {
                self.scan_expr_call_ro_writes(a, ro_struct_fields);
                self.scan_expr_call_ro_writes(i, ro_struct_fields);
            }
            ExprKind::ArrayLit(xs) => {
                for x in xs {
                    self.scan_expr_call_ro_writes(x, ro_struct_fields);
                }
            }
            ExprKind::StructLit { fields, .. } => {
                for (_, v) in fields {
                    self.scan_expr_call_ro_writes(v, ro_struct_fields);
                }
            }
            ExprKind::EnumVariant { payload: Some(p), .. } => {
                self.scan_expr_call_ro_writes(p, ro_struct_fields);
            }
            _ => {}
        }
    }

    fn expr_is_ro_slice(
        &self,
        e: &Expr,
        ro_vars: &BTreeSet<String>,
        ro_struct_fields: &BTreeMap<String, BTreeSet<String>>,
    ) -> bool {
        match &e.kind {
            ExprKind::Str(_) => true,
            ExprKind::Var(v) => ro_vars.contains(v),
            ExprKind::EnumVariant { payload: Some(p), .. } => {
                self.expr_is_ro_slice(p, ro_vars, ro_struct_fields)
                    || !self.expr_ro_struct_fields(p, ro_vars, ro_struct_fields).is_empty()
            }
            ExprKind::ArrayLit(xs) => xs.iter().any(|x| {
                self.expr_is_ro_slice(x, ro_vars, ro_struct_fields)
                    || !self.expr_ro_struct_fields(x, ro_vars, ro_struct_fields).is_empty()
            }),
            ExprKind::ArrayRepeat(x, _)
            | ExprKind::ArrayRepeatConst(x, _)
            | ExprKind::Index(x, _) => {
                self.expr_is_ro_slice(x, ro_vars, ro_struct_fields)
                    || !self.expr_ro_struct_fields(x, ro_vars, ro_struct_fields).is_empty()
            }
            ExprKind::FieldAccess(base, field) => {
                if let Some(root) = field_root(e) {
                    if ro_vars.contains(root) {
                        return true;
                    }
                    if let Some(full) = field_path(e) {
                        if let Some(rest) = full.strip_prefix(&format!("{}.", root)) {
                            if ro_struct_fields
                                .get(root)
                                .map(|s| s.contains(rest))
                                .unwrap_or(false)
                            {
                                return true;
                            }
                        }
                    }
                }
                if self.expr_is_ro_slice(base, ro_vars, ro_struct_fields) {
                    return true;
                }
                let base_fields = self.expr_ro_struct_fields(base, ro_vars, ro_struct_fields);
                let prefix = format!("{}.", field);
                base_fields.contains(field) || base_fields.iter().any(|f| f.starts_with(&prefix))
            }
            ExprKind::Call { callee, args, .. } => match callee.as_str() {
                "slice.from_str" | "os.env" => true,
                "slice.sub" | "slice.subslice" | "slice.from_array" | "slice.get" => args
                    .first()
                    .map(|a| {
                        self.expr_is_ro_slice(a, ro_vars, ro_struct_fields)
                            || !self.expr_ro_struct_fields(a, ro_vars, ro_struct_fields).is_empty()
                    })
                    .unwrap_or(false),
                _ => {
                    if let Some(ckey) = resolve_summary_callee_key(self.caller_crate, callee, self.name_to_key) {
                        if self.fn_returns_ro_slice.get(&ckey) == Some(&true)
                            || self.fn_returns_ro_enum.get(&ckey) == Some(&true)
                        {
                            return true;
                        }
                    }
                    args.iter().any(|a| {
                        self.expr_is_ro_slice(a, ro_vars, ro_struct_fields)
                            || !self.expr_ro_struct_fields(a, ro_vars, ro_struct_fields).is_empty()
                    })
                }
            },
            _ => false,
        }
    }

    fn expr_ro_struct_fields(
        &self,
        e: &Expr,
        ro_vars: &BTreeSet<String>,
        ro_struct_fields: &BTreeMap<String, BTreeSet<String>>,
    ) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        match &e.kind {
            ExprKind::StructLit { name: sname, fields, .. } => {
                let provided_map: HashMap<&str, &Expr> =
                    fields.iter().map(|(k, v)| (k.as_str(), v)).collect();
                if let Some(decl_fields) = self.structs.get(sname) {
                    for (fname, fty, def_opt) in decl_fields {
                        if let Some(init_e) = provided_map.get(fname.as_str()).copied().or(def_opt.as_ref()) {
                            match fty {
                                Type::Slice(_)
                                | Type::Enum(_)
                                | Type::Array(_, _)
                                | Type::NamedArray(_, _)
                                | Type::TypeParam(_) => {
                                    if self.expr_is_ro_slice(init_e, ro_vars, ro_struct_fields)
                                        || !self.expr_ro_struct_fields(init_e, ro_vars, ro_struct_fields).is_empty()
                                    {
                                        out.insert(fname.clone());
                                    }
                                }
                                Type::Struct(_) => {
                                    for sub in self.expr_ro_struct_fields(init_e, ro_vars, ro_struct_fields) {
                                        out.insert(format!("{}.{}", fname, sub));
                                    }
                                }
                                Type::Generic { name: sub, .. } => {
                                    if self.structs.contains_key(sub) {
                                        for sub_f in self.expr_ro_struct_fields(init_e, ro_vars, ro_struct_fields) {
                                            out.insert(format!("{}.{}", fname, sub_f));
                                        }
                                    } else if self.expr_is_ro_slice(init_e, ro_vars, ro_struct_fields) {
                                        out.insert(fname.clone());
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                }
            }
            ExprKind::Var(v) => {
                if let Some(s) = ro_struct_fields.get(v) {
                    out.extend(s.iter().cloned());
                }
            }
            ExprKind::FieldAccess(_, _) => {
                if let (Some(root), Some(full)) = (field_root(e), field_path(e)) {
                    if let Some(prefix) = full.strip_prefix(&format!("{}.", root)) {
                        let dot = format!("{}.", prefix);
                        if let Some(s) = ro_struct_fields.get(root) {
                            for rel in s {
                                if let Some(stripped) = rel.strip_prefix(&dot) {
                                    out.insert(stripped.to_string());
                                }
                            }
                        }
                    }
                }
            }
            ExprKind::Call { callee, args, .. } => {
                if callee == "slice.get" {
                    if let Some(a) = args.first() {
                        out.extend(self.expr_ro_struct_fields(a, ro_vars, ro_struct_fields));
                    }
                } else if let Some(ckey) = resolve_summary_callee_key(self.caller_crate, callee, self.name_to_key) {
                    if let Some(s) = self.fn_returns_ro_struct_fields.get(&ckey) {
                        out.extend(s.iter().cloned());
                    }
                }
            }
            ExprKind::Index(arr, _) => {
                out.extend(self.expr_ro_struct_fields(arr, ro_vars, ro_struct_fields));
            }
            _ => {}
        }
        out
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn scan_stmts(
        &self,
        stmts: &[Stmt],
        ret_ty: &Type,
        ro_vars: &mut BTreeSet<String>,
        ro_struct_fields: &mut BTreeMap<String, BTreeSet<String>>,
        ret_ro_slice: &mut bool,
        ret_ro_fields: &mut BTreeSet<String>,
        ret_ro_enum: &mut bool,
    ) {
        for s in stmts {
            match &s.kind {
                StmtKind::Let { name, ownership, value, .. } => {
                    self.scan_expr_call_ro_writes(value, ro_struct_fields);
                    if *ownership == Ownership::View || self.expr_is_ro_slice(value, ro_vars, ro_struct_fields) {
                        ro_vars.insert(name.clone());
                    }
                    let rf = self.expr_ro_struct_fields(value, ro_vars, ro_struct_fields);
                    if !rf.is_empty() {
                        ro_struct_fields.entry(name.clone()).or_default().extend(rf);
                    }
                }
                StmtKind::LetMatch { name, ownership, scrutinee, arms, .. } => {
                    self.scan_expr_call_ro_writes(scrutinee, ro_struct_fields);
                    if *ownership == Ownership::View {
                        ro_vars.insert(name.clone());
                    }
                    let scr_ro = self.expr_is_ro_slice(scrutinee, ro_vars, ro_struct_fields);
                    for a in arms {
                        if scr_ro {
                            if let Some(ref bname) = a.binding {
                                ro_vars.insert(bname.clone());
                                if let Some(Expr {
                                    kind: ExprKind::EnumVariant { enum_name, variant, .. },
                                    ..
                                }) = &a.pattern
                                {
                                    if let Some(Type::Struct(sname)) = self
                                        .enums
                                        .get(enum_name)
                                        .and_then(|m| m.get(variant))
                                        .and_then(|v| v.payload.as_ref())
                                    {
                                        let mut sf = BTreeSet::new();
                                        collect_all_struct_slice_fields(sname, "", self.structs, &mut sf, 0);
                                        if !sf.is_empty() {
                                            ro_struct_fields.entry(bname.clone()).or_default().extend(sf);
                                        }
                                    }
                                }
                            }
                        }
                        self.scan_stmts(&a.body, ret_ty, ro_vars, ro_struct_fields, ret_ro_slice, ret_ro_fields, ret_ro_enum);
                        if let Some(Stmt { kind: StmtKind::Expr(val_e), .. }) = a.body.last() {
                            if self.expr_is_ro_slice(val_e, ro_vars, ro_struct_fields) {
                                ro_vars.insert(name.clone());
                            }
                            let rf = self.expr_ro_struct_fields(val_e, ro_vars, ro_struct_fields);
                            if !rf.is_empty() {
                                ro_struct_fields.entry(name.clone()).or_default().extend(rf);
                            }
                        }
                    }
                }
                StmtKind::Assign { name, value } => {
                    self.scan_expr_call_ro_writes(value, ro_struct_fields);
                    if self.expr_is_ro_slice(value, ro_vars, ro_struct_fields) {
                        ro_vars.insert(name.clone());
                    }
                    let rf = self.expr_ro_struct_fields(value, ro_vars, ro_struct_fields);
                    if !rf.is_empty() {
                        ro_struct_fields.entry(name.clone()).or_default().extend(rf);
                    }
                }
                StmtKind::FieldAssign { target, fields, value } => {
                    self.scan_expr_call_ro_writes(value, ro_struct_fields);
                    let rel = fields.join(".");
                    if self.expr_is_ro_slice(value, ro_vars, ro_struct_fields) {
                        ro_struct_fields.entry(target.clone()).or_default().insert(rel.clone());
                    }
                    let rf = self.expr_ro_struct_fields(value, ro_vars, ro_struct_fields);
                    for sub in rf {
                        let path = if rel.is_empty() { sub } else { format!("{}.{}", rel, sub) };
                        ro_struct_fields.entry(target.clone()).or_default().insert(path);
                    }
                }
                StmtKind::IndexAssign { array, index, value } => {
                    self.scan_expr_call_ro_writes(index, ro_struct_fields);
                    self.scan_expr_call_ro_writes(value, ro_struct_fields);
                    if self.expr_is_ro_slice(value, ro_vars, ro_struct_fields)
                        || !self.expr_ro_struct_fields(value, ro_vars, ro_struct_fields).is_empty()
                    {
                        ro_vars.insert(array.clone());
                    }
                }
                StmtKind::If { cond, then_body, else_body } => {
                    self.scan_expr_call_ro_writes(cond, ro_struct_fields);
                    self.scan_stmts(then_body, ret_ty, ro_vars, ro_struct_fields, ret_ro_slice, ret_ro_fields, ret_ro_enum);
                    self.scan_stmts(else_body, ret_ty, ro_vars, ro_struct_fields, ret_ro_slice, ret_ro_fields, ret_ro_enum);
                }
                StmtKind::Match { scrutinee, arms } => {
                    self.scan_expr_call_ro_writes(scrutinee, ro_struct_fields);
                    let scr_ro = self.expr_is_ro_slice(scrutinee, ro_vars, ro_struct_fields);
                    for a in arms {
                        if scr_ro {
                            if let Some(ref bname) = a.binding {
                                ro_vars.insert(bname.clone());
                                if let Some(Expr {
                                    kind: ExprKind::EnumVariant { enum_name, variant, .. },
                                    ..
                                }) = &a.pattern
                                {
                                    if let Some(Type::Struct(sname)) = self
                                        .enums
                                        .get(enum_name)
                                        .and_then(|m| m.get(variant))
                                        .and_then(|v| v.payload.as_ref())
                                    {
                                        let mut sf = BTreeSet::new();
                                        collect_all_struct_slice_fields(sname, "", self.structs, &mut sf, 0);
                                        if !sf.is_empty() {
                                            ro_struct_fields.entry(bname.clone()).or_default().extend(sf);
                                        }
                                    }
                                }
                            }
                        }
                        self.scan_stmts(&a.body, ret_ty, ro_vars, ro_struct_fields, ret_ro_slice, ret_ro_fields, ret_ro_enum);
                    }
                }
                StmtKind::While { cond, body, .. } => {
                    self.scan_expr_call_ro_writes(cond, ro_struct_fields);
                    self.scan_stmts(body, ret_ty, ro_vars, ro_struct_fields, ret_ro_slice, ret_ro_fields, ret_ro_enum);
                }
                StmtKind::Return(expr) => {
                    self.scan_expr_call_ro_writes(expr, ro_struct_fields);
                    if matches!(ret_ty, Type::Slice(_) | Type::Array(_, _) | Type::NamedArray(_, _))
                        && self.expr_is_ro_slice(expr, ro_vars, ro_struct_fields)
                    {
                        *ret_ro_slice = true;
                    }
                    if matches!(ret_ty, Type::Struct(_))
                        || matches!(ret_ty, Type::Generic { name, .. } if self.structs.contains_key(name))
                    {
                        let rf = self.expr_ro_struct_fields(expr, ro_vars, ro_struct_fields);
                        ret_ro_fields.extend(rf);
                        if self.expr_is_ro_slice(expr, ro_vars, ro_struct_fields) {
                            if let Type::Struct(sname) | Type::Generic { name: sname, .. } = ret_ty {
                                collect_all_struct_slice_fields(sname, "", self.structs, ret_ro_fields, 0);
                            }
                        }
                    }
                    if (matches!(ret_ty, Type::Enum(_))
                        || matches!(ret_ty, Type::Generic { name, .. } if self.enums.contains_key(name)))
                        && self.expr_is_ro_slice(expr, ro_vars, ro_struct_fields)
                    {
                        *ret_ro_enum = true;
                    }
                }
                StmtKind::Expr(expr) => {
                    self.scan_expr_call_ro_writes(expr, ro_struct_fields);
                }
                _ => {}
            }
        }
    }
}

/// Conservative deterministic fixed-point computation of:
/// 1. `fn_returns_ro_slice`: functions returning `Slice<T>` that may return `.rodata` or a `view` slice
/// 2. `fn_returns_ro_struct_fields`: functions returning `Struct` whose fields may hold a `view`/`.rodata` slice
/// 3. `fn_returns_ro_enum`: functions returning `Enum` that may embed a `view`/`.rodata` slice payload
/// 4. `fn_writes_ro_to_param_fields`: functions that may write a `view`/`.rodata` slice into a mutable struct param's field
#[allow(clippy::type_complexity)]
pub(crate) fn compute_ro_return_summaries(
    program: &Program,
    structs: &HashMap<String, Vec<(String, Type, Option<Expr>)>>,
    enums: &HashMap<String, HashMap<String, EnumVariantDecl>>,
) -> (
    BTreeMap<String, bool>,
    BTreeMap<String, BTreeSet<String>>,
    BTreeMap<String, bool>,
    BTreeMap<String, BTreeMap<usize, BTreeSet<String>>>,
) {
    let mut name_to_key: BTreeMap<String, String> = BTreeMap::new();
    for f in &program.functions {
        let key = fn_canonical_key(f);
        name_to_key.insert(key.clone(), key.clone());
        name_to_key.entry(f.name.clone()).or_insert(key);
    }

    let mut fn_returns_ro_slice: BTreeMap<String, bool> = BTreeMap::new();
    let mut fn_returns_ro_struct_fields: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut fn_returns_ro_enum: BTreeMap<String, bool> = BTreeMap::new();
    let mut fn_writes_ro_to_param_fields: BTreeMap<String, BTreeMap<usize, BTreeSet<String>>> =
        BTreeMap::new();

    for f in &program.functions {
        let key = fn_canonical_key(f);
        let is_opaque_stub = f.body.is_empty() && (!f.crate_name.is_empty() || !matches!(f.ret_ty, Type::Unit));
        let ret_is_ro_slice_like = match &f.ret_ty {
            Type::Slice(_) => true,
            Type::Array(e, _) | Type::NamedArray(e, _) => {
                let mut v = Vec::new();
                ty_may_contain_slice(e, structs, &mut v)
            }
            _ => false,
        };
        let init_ro = ret_is_ro_slice_like
            && (is_opaque_stub || f.params.iter().any(|p| p.ownership == Ownership::View));
        fn_returns_ro_slice.insert(key.clone(), init_ro);
        let mut init_ro_fields = BTreeSet::new();
        if is_opaque_stub {
            match &f.ret_ty {
                Type::Struct(ref sname) => {
                    collect_all_struct_slice_fields(sname, "", structs, &mut init_ro_fields, 0);
                }
                Type::Generic { name: ref sname, .. } if structs.contains_key(sname) => {
                    collect_all_struct_slice_fields(sname, "", structs, &mut init_ro_fields, 0);
                }
                _ => {}
            }
        }
        fn_returns_ro_struct_fields.insert(key.clone(), init_ro_fields);
        let init_ro_enum = match &f.ret_ty {
            Type::Enum(ename) => {
                (is_opaque_stub && enum_may_contain_slice(ename, structs, enums, 0))
                    || (f.params.iter().any(|p| p.ownership == Ownership::View)
                        && enum_may_contain_slice(ename, structs, enums, 0))
            }
            Type::Generic { name: ename, .. } if enums.contains_key(ename) => {
                (is_opaque_stub && enum_may_contain_slice(ename, structs, enums, 0))
                    || (f.params.iter().any(|p| p.ownership == Ownership::View)
                        && enum_may_contain_slice(ename, structs, enums, 0))
            }
            _ => false,
        };
        fn_returns_ro_enum.insert(key.clone(), init_ro_enum);
        let mut init_param_writes: BTreeMap<usize, BTreeSet<String>> = BTreeMap::new();
        if is_opaque_stub {
            for (idx, p) in f.params.iter().enumerate() {
                if p.ownership != Ownership::View {
                    let sname_opt = match &p.ty {
                        Type::Struct(ref sname) => Some(sname.as_str()),
                        Type::Generic { name: ref sname, .. } if structs.contains_key(sname) => Some(sname.as_str()),
                        _ => None,
                    };
                    if let Some(sname) = sname_opt {
                        let mut sf = BTreeSet::new();
                        collect_all_struct_slice_fields(sname, "", structs, &mut sf, 0);
                        if !sf.is_empty() {
                            init_param_writes.insert(idx, sf);
                        }
                    }
                }
            }
        }
        fn_writes_ro_to_param_fields.insert(key, init_param_writes);
    }

    loop {
        let mut changed = false;
        for f in &program.functions {
            let key = fn_canonical_key(f);
            let mut ret_ro_slice = fn_returns_ro_slice.get(&key).copied().unwrap_or(false);
            let mut ret_ro_fields = fn_returns_ro_struct_fields
                .get(&key)
                .cloned()
                .unwrap_or_default();
            let mut ret_ro_enum = fn_returns_ro_enum.get(&key).copied().unwrap_or(false);

            if matches!(f.ret_ty, Type::Slice(_))
                && !ret_ro_slice
                && stmts_contain_ro_slice_source(
                    &f.body,
                    &f.crate_name,
                    &name_to_key,
                    &fn_returns_ro_slice,
                )
            {
                ret_ro_slice = true;
            }

            let mut ro_vars: BTreeSet<String> = BTreeSet::new();
            let mut ro_struct_fields: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
            for p in &f.params {
                if p.ownership == Ownership::View {
                    ro_vars.insert(p.name.clone());
                    let sname_opt = match &p.ty {
                        Type::Struct(ref sname) => Some(sname.as_str()),
                        Type::Generic { name: ref sname, .. } if structs.contains_key(sname) => Some(sname.as_str()),
                        _ => None,
                    };
                    if let Some(sname) = sname_opt {
                        let mut sf = BTreeSet::new();
                        collect_all_struct_slice_fields(sname, "", structs, &mut sf, 0);
                        if !sf.is_empty() {
                            ro_struct_fields.insert(p.name.clone(), sf);
                        }
                    }
                }
            }

            let ctx = RoSummaryCtx {
                caller_crate: &f.crate_name,
                structs,
                enums,
                name_to_key: &name_to_key,
                fn_returns_ro_slice: &fn_returns_ro_slice,
                fn_returns_ro_struct_fields: &fn_returns_ro_struct_fields,
                fn_returns_ro_enum: &fn_returns_ro_enum,
                fn_writes_ro_to_param_fields: &fn_writes_ro_to_param_fields,
            };
            // Local fixed-point (handles loops / multi-pass assignments within `f.body`).
            loop {
                let prev_vars = ro_vars.len();
                let prev_sf: usize = ro_struct_fields.values().map(|s| s.len()).sum();
                let prev_ret_s = ret_ro_slice;
                let prev_ret_f = ret_ro_fields.len();
                let prev_ret_e = ret_ro_enum;
                ctx.scan_stmts(
                    &f.body,
                    &f.ret_ty,
                    &mut ro_vars,
                    &mut ro_struct_fields,
                    &mut ret_ro_slice,
                    &mut ret_ro_fields,
                    &mut ret_ro_enum,
                );
                let cur_sf: usize = ro_struct_fields.values().map(|s| s.len()).sum();
                if ro_vars.len() == prev_vars
                    && cur_sf == prev_sf
                    && ret_ro_slice == prev_ret_s
                    && ret_ro_fields.len() == prev_ret_f
                    && ret_ro_enum == prev_ret_e
                {
                    break;
                }
            }

            let mut param_writes = fn_writes_ro_to_param_fields
                .get(&key)
                .cloned()
                .unwrap_or_default();
            for (idx, p) in f.params.iter().enumerate() {
                if p.ownership != Ownership::View && matches!(p.ty, Type::Struct(_)) {
                    if let Some(sf) = ro_struct_fields.get(&p.name) {
                        if !sf.is_empty() {
                            param_writes.entry(idx).or_default().extend(sf.iter().cloned());
                        }
                    }
                }
            }

            if fn_returns_ro_slice.get(&key).copied().unwrap_or(false) != ret_ro_slice {
                fn_returns_ro_slice.insert(key.clone(), ret_ro_slice);
                changed = true;
            }
            if fn_returns_ro_struct_fields
                .get(&key)
                .map(|s| s.len() != ret_ro_fields.len())
                .unwrap_or(!ret_ro_fields.is_empty())
            {
                fn_returns_ro_struct_fields.insert(key.clone(), ret_ro_fields);
                changed = true;
            }
            if fn_returns_ro_enum.get(&key).copied().unwrap_or(false) != ret_ro_enum {
                fn_returns_ro_enum.insert(key.clone(), ret_ro_enum);
                changed = true;
            }
            let prev_pw_count: usize = fn_writes_ro_to_param_fields
                .get(&key)
                .map(|m| m.values().map(|s| s.len()).sum())
                .unwrap_or(0);
            let cur_pw_count: usize = param_writes.values().map(|s| s.len()).sum();
            if cur_pw_count != prev_pw_count {
                fn_writes_ro_to_param_fields.insert(key, param_writes);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    (
        fn_returns_ro_slice,
        fn_returns_ro_struct_fields,
        fn_returns_ro_enum,
        fn_writes_ro_to_param_fields,
    )
}

fn scan_expr_param_frees(
    e: &Expr,
    caller_crate: &str,
    param_idx: &HashMap<&str, usize>,
    name_to_key: &BTreeMap<String, String>,
    fn_frees_params: &BTreeMap<String, BTreeSet<usize>>,
    out: &mut BTreeSet<usize>,
) {
    match &e.kind {
        ExprKind::Call { callee, args, .. } => {
            for a in args {
                scan_expr_param_frees(a, caller_crate, param_idx, name_to_key, fn_frees_params, out);
            }
            if callee == "mem.free" {
                if let Some(Expr { kind: ExprKind::Var(v), .. }) = args.first() {
                    if let Some(&idx) = param_idx.get(v.as_str()) {
                        out.insert(idx);
                    }
                }
            } else if let Some(ckey) = resolve_summary_callee_key(caller_crate, callee, name_to_key) {
                if let Some(callee_frees) = fn_frees_params.get(&ckey) {
                    for &cidx in callee_frees {
                        if let Some(Expr { kind: ExprKind::Var(v), .. }) = args.get(cidx) {
                            if let Some(&idx) = param_idx.get(v.as_str()) {
                                out.insert(idx);
                            }
                        }
                    }
                }
            }
        }
        ExprKind::BinOp(_, l, r) => {
            scan_expr_param_frees(l, caller_crate, param_idx, name_to_key, fn_frees_params, out);
            scan_expr_param_frees(r, caller_crate, param_idx, name_to_key, fn_frees_params, out);
        }
        ExprKind::UnOp(_, x)
        | ExprKind::Cast(x, _)
        | ExprKind::FieldAccess(x, _)
        | ExprKind::ArrayRepeat(x, _)
        | ExprKind::ArrayRepeatConst(x, _) => {
            scan_expr_param_frees(x, caller_crate, param_idx, name_to_key, fn_frees_params, out);
        }
        ExprKind::Index(a, i) => {
            scan_expr_param_frees(a, caller_crate, param_idx, name_to_key, fn_frees_params, out);
            scan_expr_param_frees(i, caller_crate, param_idx, name_to_key, fn_frees_params, out);
        }
        ExprKind::ArrayLit(xs) => {
            for x in xs {
                scan_expr_param_frees(x, caller_crate, param_idx, name_to_key, fn_frees_params, out);
            }
        }
        ExprKind::StructLit { fields, .. } => {
            for (_, v) in fields {
                scan_expr_param_frees(v, caller_crate, param_idx, name_to_key, fn_frees_params, out);
            }
        }
        ExprKind::EnumVariant { payload: Some(p), .. } => {
            scan_expr_param_frees(p, caller_crate, param_idx, name_to_key, fn_frees_params, out);
        }
        _ => {}
    }
}

fn scan_stmts_param_frees(
    stmts: &[Stmt],
    caller_crate: &str,
    param_idx: &HashMap<&str, usize>,
    name_to_key: &BTreeMap<String, String>,
    fn_frees_params: &BTreeMap<String, BTreeSet<usize>>,
    out: &mut BTreeSet<usize>,
) {
    for s in stmts {
        match &s.kind {
            StmtKind::Let { value, .. }
            | StmtKind::Assign { value, .. }
            | StmtKind::FieldAssign { value, .. } => {
                scan_expr_param_frees(value, caller_crate, param_idx, name_to_key, fn_frees_params, out);
            }
            StmtKind::LetMatch { scrutinee, arms, .. } => {
                scan_expr_param_frees(scrutinee, caller_crate, param_idx, name_to_key, fn_frees_params, out);
                for a in arms {
                    scan_stmts_param_frees(&a.body, caller_crate, param_idx, name_to_key, fn_frees_params, out);
                }
            }
            StmtKind::IndexAssign { index, value, .. } => {
                scan_expr_param_frees(index, caller_crate, param_idx, name_to_key, fn_frees_params, out);
                scan_expr_param_frees(value, caller_crate, param_idx, name_to_key, fn_frees_params, out);
            }
            StmtKind::If { cond, then_body, else_body } => {
                scan_expr_param_frees(cond, caller_crate, param_idx, name_to_key, fn_frees_params, out);
                scan_stmts_param_frees(then_body, caller_crate, param_idx, name_to_key, fn_frees_params, out);
                scan_stmts_param_frees(else_body, caller_crate, param_idx, name_to_key, fn_frees_params, out);
            }
            StmtKind::Match { scrutinee, arms } => {
                scan_expr_param_frees(scrutinee, caller_crate, param_idx, name_to_key, fn_frees_params, out);
                for a in arms {
                    scan_stmts_param_frees(&a.body, caller_crate, param_idx, name_to_key, fn_frees_params, out);
                }
            }
            StmtKind::While { cond, body, .. } => {
                scan_expr_param_frees(cond, caller_crate, param_idx, name_to_key, fn_frees_params, out);
                scan_stmts_param_frees(body, caller_crate, param_idx, name_to_key, fn_frees_params, out);
            }
            StmtKind::Return(e) | StmtKind::Expr(e) => {
                scan_expr_param_frees(e, caller_crate, param_idx, name_to_key, fn_frees_params, out);
            }
            _ => {}
        }
    }
}

pub(crate) fn compute_fn_frees_params(program: &Program) -> BTreeMap<String, BTreeSet<usize>> {
    let mut name_to_key: BTreeMap<String, String> = BTreeMap::new();
    let mut fn_frees_params: BTreeMap<String, BTreeSet<usize>> = BTreeMap::new();
    for f in &program.functions {
        let key = fn_canonical_key(f);
        name_to_key.insert(key.clone(), key.clone());
        name_to_key.entry(f.name.clone()).or_insert_with(|| key.clone());
        let mut init_freed = BTreeSet::new();
        if f.body.is_empty()
            && !f.crate_name.is_empty()
            && f.effects.iter().any(|e| e == "mem" || e == "raw_mem")
        {
            for (i, p) in f.params.iter().enumerate() {
                if matches!(p.ty, Type::I64) {
                    init_freed.insert(i);
                }
            }
        }
        fn_frees_params.insert(key, init_freed);
    }

    loop {
        let mut changed = false;
        for f in &program.functions {
            let key = fn_canonical_key(f);
            let param_idx: HashMap<&str, usize> = f
                .params
                .iter()
                .enumerate()
                .map(|(i, p)| (p.name.as_str(), i))
                .collect();
            let mut freed = fn_frees_params.get(&key).cloned().unwrap_or_default();
            let before = freed.len();
            scan_stmts_param_frees(
                &f.body,
                &f.crate_name,
                &param_idx,
                &name_to_key,
                &fn_frees_params,
                &mut freed,
            );
            if freed.len() != before {
                fn_frees_params.insert(key, freed);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    fn_frees_params
}

pub(crate) fn field_path(e: &Expr) -> Option<String> {
    match &e.kind {
        ExprKind::Var(v) => Some(v.clone()),
        ExprKind::FieldAccess(base, field) => {
            let mut p = field_path(base)?;
            p.push('.');
            p.push_str(field);
            Some(p)
        }
        _ => None,
    }
}

pub(crate) fn field_root(e: &Expr) -> Option<&str> {
    match &e.kind {
        ExprKind::Var(v) => Some(v.as_str()),
        ExprKind::FieldAccess(base, _) => field_root(base),
        _ => None,
    }
}

pub(crate) fn op_kind_of(e: &Expr) -> Option<BinOp> {
    if let ExprKind::BinOp(op, _, _) = &e.kind {
        Some(*op)
    } else {
        None
    }
}

pub(crate) fn stmts_contain_break(stmts: &[Stmt]) -> bool {
    for s in stmts {
        match &s.kind {
            StmtKind::Break => return true,
            StmtKind::If { then_body, else_body, .. } => {
                if stmts_contain_break(then_body) || stmts_contain_break(else_body) {
                    return true;
                }
            }
            StmtKind::Match { arms, .. } | StmtKind::LetMatch { arms, .. } => {
                if arms.iter().any(|a| stmts_contain_break(&a.body)) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}
