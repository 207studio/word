use crate::hir_view::summary_key;
use crate::shapes::{ShapeSource, Shapes, SLICE_PATH_LIMIT};
use crate::StructDecls;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use word_ast::ast::*;

pub(crate) type PayloadBounds = BTreeMap<i64, (i128, i128)>;

pub(crate) fn forwarded_callback(f: &FnDecl) -> Option<&str> {
    if !is_static_instance_name(&f.name) || !f.ensures.is_empty() || f.ret_refinement.is_some() {
        return None;
    }
    let [stmt] = f.body.as_slice() else {
        return None;
    };
    let (StmtKind::Return(expr) | StmtKind::Expr(expr)) = &stmt.kind else {
        return None;
    };
    let ExprKind::Call { callee, .. } = &expr.kind else {
        return None;
    };
    is_closure_body_name(callee).then_some(callee)
}

pub(crate) fn wrapping_callback(f: &FnDecl) -> bool {
    is_closure_body_name(&f.name)
        && matches!(f.body.as_slice(),
        [Stmt {kind:StmtKind::Return(Expr {kind: ExprKind::Call{callee,..}, ..}),..}]
        if word_hir::IntrinsicKind::from_name(callee) == word_hir::IntrinsicKind::Wrapping)
}

pub(crate) fn returned_expression(f: &FnDecl) -> Option<std::borrow::Cow<'_, Expr>> {
    if !f.ensures.is_empty() {
        return None;
    }
    pure_return(f)
}

pub(crate) fn pure_return(f: &FnDecl) -> Option<std::borrow::Cow<'_, Expr>> {
    if f.is_lemma
        || f.is_extern_c
        || !f.effects.is_empty()
        || f.ret_ownership != Ownership::Copy
        || f.params
            .iter()
            .any(|p| !matches!(p.ownership, Ownership::Copy | Ownership::View))
    {
        return None;
    }
    pure_return_body(&f.body)
}

pub(crate) fn pure_return_body(body: &[Stmt]) -> Option<std::borrow::Cow<'_, Expr>> {
    use std::borrow::Cow;
    let (tail, prefix) = body.split_last()?;
    if let StmtKind::If {
        cond,
        then_body,
        else_body,
    } = &body[0].kind
    {
        let otherwise = match (prefix, else_body.is_empty()) {
            ([], false) => else_body.as_slice(),
            ([_], true) => std::slice::from_ref(tail),
            _ => return None,
        };
        let branch = |stmts: &[Stmt]| {
            let [Stmt {
                kind: StmtKind::Return(e),
                span,
            }] = stmts
            else {
                return None;
            };
            Some(vec![Stmt {
                kind: StmtKind::Expr(e.clone()),
                span: *span,
            }])
        };
        return Some(Cow::Owned(Expr {
            span: body[0].span,
            kind: ExprKind::IfExpr {
                cond: Box::new(cond.clone()),
                then_body: branch(then_body)?,
                else_body: branch(otherwise)?,
            },
        }));
    }
    let (scrutinee, arms, span) = match (&tail.kind, prefix) {
        (StmtKind::Return(expr), []) => return Some(Cow::Borrowed(expr)),
        (StmtKind::Match { scrutinee, arms }, []) => (scrutinee, arms, tail.span),
        (
            StmtKind::Return(expr),
            [Stmt {
                kind:
                    StmtKind::LetMatch {
                        name,
                        ownership: Ownership::Copy,
                        refinement: None,
                        scrutinee,
                        arms,
                        ..
                    },
                span,
            }],
        ) if *span == expr.span && matches!(&expr.kind, ExprKind::Var(v) if v == name) => {
            (scrutinee, arms, *span)
        }
        _ => return None,
    };
    let mut arms = arms.clone();
    for arm in &mut arms {
        fold_value_arm(arm, prefix.is_empty())?;
    }
    Some(Cow::Owned(Expr {
        kind: ExprKind::MatchExpr {
            scrutinee: Box::new(scrutinee.clone()),
            arms,
        },
        span,
    }))
}

fn fold_value_arm(arm: &mut MatchArm, returns: bool) -> Option<()> {
    if arm.inout {
        return None;
    }
    let mut stmts = std::mem::take(&mut arm.body);
    let tail = stmts.pop()?;
    let mut value = match (tail.kind, returns) {
        (StmtKind::Return(e), true) | (StmtKind::Expr(e), false) => e,
        _ => return None,
    };
    while let Some(stmt) = stmts.pop() {
        match stmt.kind {
            StmtKind::LetMatch {
                name,
                ownership: Ownership::Copy,
                refinement: None,
                scrutinee,
                mut arms,
                ..
            } if stmt.span == value.span
                && matches!(&value.kind, ExprKind::Var(v) if v == &name) =>
            {
                for branch in &mut arms {
                    fold_value_arm(branch, false)?;
                }
                value.kind = ExprKind::MatchExpr {
                    scrutinee: Box::new(scrutinee),
                    arms,
                };
            }
            StmtKind::Let {
                name,
                ty: Type::Infer,
                ownership: Ownership::Copy | Ownership::View,
                refinement: None,
                value:
                    Expr {
                        kind: ExprKind::Var(source),
                        ..
                    },
            } if name.starts_with("__pattern_subject_")
                || source.starts_with("__pattern_payload_")
                || source.starts_with("__pattern_item_") =>
            {
                crate::shadow::resolve_alias(&mut value, name, source, None);
            }
            StmtKind::Let {
                name,
                ty: Type::Infer,
                ownership: Ownership::Copy | Ownership::View,
                refinement: None,
                value:
                    Expr {
                        kind: ExprKind::FieldAccess(base, field),
                        ..
                    },
            } => {
                let ExprKind::Var(source) = base.kind else {
                    return None;
                };
                if !source.starts_with("__pattern_payload_") && unpack_arity(&source).is_none() {
                    return None;
                }
                crate::shadow::resolve_alias(&mut value, name, source, Some(field));
            }
            _ => return None,
        }
    }
    arm.body.push(Stmt {
        kind: StmtKind::Expr(value),
        span: tail.span,
    });
    Some(())
}

pub(crate) fn fixed_range(refinement: Option<&Expr>) -> Option<(i128, i128)> {
    let range = refinement?.range_spec()?;
    let lo = range.lower.pattern_integer()?;
    let hi = range
        .upper
        .pattern_integer()?
        .checked_sub(i128::from(!range.upper_closed))?;
    (lo <= hi).then_some((lo, hi))
}

fn payload_interval(e: &Expr) -> Option<(i128, i128)> {
    if let Some(n) = e.pattern_integer() {
        return Some((n, n));
    }
    match &e.kind {
        ExprKind::Cast(_, ty) => ty.int_bounds(),
        ExprKind::BinOp(BinOp::Mod, _, divisor) => {
            let modulus = divisor.pattern_integer()?.checked_abs()?;
            (modulus > 0).then_some((1 - modulus, modulus - 1))
        }
        ExprKind::BinOp(op, a, b) => {
            let (lo, hi) = payload_interval(a)?;
            let (min, max) = payload_interval(b)?;
            match op {
                BinOp::Add => Some((lo.checked_add(min)?, hi.checked_add(max)?)),
                BinOp::Sub => Some((lo.checked_sub(max)?, hi.checked_sub(min)?)),
                BinOp::Mul => word_verify_logic::integer::product_range((lo, hi), (min, max)),
                _ => None,
            }
        }
        _ => None,
    }
}

pub(crate) fn payload_bounds(
    f: &FnDecl,
    hir: &word_hir::HirProgram,
    enums: &HashMap<String, HashMap<String, EnumVariantDecl>>,
) -> Option<PayloadBounds> {
    if !f.effects.is_empty() || f.is_extern_c || f.body.is_empty() {
        return None;
    }
    let name = match &f.ret_ty {
        Type::Enum(name) | Type::Generic { name, .. } => name,
        _ => return None,
    };
    let variants = enums.get(name)?;
    let mut bounds = PayloadBounds::new();
    let mut unknown = BTreeSet::new();
    let typed = hir.fn_by_name(&f.crate_name, &f.name)?;
    let nodes = word_hir::HirNodeIndex::for_fn(f, typed).ok()?;
    if nodes
        .expressions()
        .any(|(e, _)| matches!(e.kind, ExprKind::Try(_)))
    {
        return None;
    }
    let mut ranges = HashMap::new();
    for (param, formal) in f.params.iter().zip(&typed.params) {
        if let Some(range) = fixed_range(param.refinement.as_ref()) {
            ranges.insert(formal.local, range);
        }
    }
    for (stmt, node) in nodes.statements() {
        use word_hir::{HirExprKind as E, HirStmtKind as S, HirVarRef};
        if let (StmtKind::Let { refinement, .. }, S::Let { local, .. }) = (&stmt.kind, &node.kind) {
            if let Some(range) = fixed_range(refinement.as_ref()) {
                ranges.insert(*local, range);
            }
        }
        let (StmtKind::Return(value), S::Return(expr)) = (&stmt.kind, &node.kind) else {
            continue;
        };
        let ExprKind::EnumVariant {
            enum_name,
            variant,
            payload,
            ..
        } = &value.kind
        else {
            return None;
        };
        if enum_name != name {
            return None;
        }
        let decl = variants.get(variant)?;
        let tag = decl.discriminant;
        let Some((lo, hi)) = decl.payload.as_ref().and_then(Type::int_bounds) else {
            continue;
        };
        let interval = payload.as_deref().and_then(payload_interval).or_else(|| {
            let E::EnumVariant {
                payload: Some(inner),
                ..
            } = &expr.kind
            else {
                return None;
            };
            let E::Var {
                res: HirVarRef::Local(id),
                ..
            } = inner.kind
            else {
                return None;
            };
            ranges.get(&id).copied()
        });
        if let Some((min, max)) = interval.filter(|&(min, max)| lo <= min && max <= hi) {
            let range = bounds.entry(tag).or_insert((min, max));
            range.0 = range.0.min(min);
            range.1 = range.1.max(max);
        } else {
            unknown.insert(tag);
        }
    }
    bounds.retain(|tag, _| !unknown.contains(tag));
    (!bounds.is_empty()).then_some(bounds)
}

const MAX_LOOP_FIELD_DEPTH: usize = 16;

fn push_loop_field(
    vars: &mut BTreeSet<String>,
    fields: &mut BTreeMap<String, BTreeSet<String>>,
    var: &str,
    path: String,
) {
    if path.is_empty() || path.bytes().filter(|&b| b == b'.').count() >= MAX_LOOP_FIELD_DEPTH {
        vars.insert(var.to_string());
    } else {
        fields.entry(var.to_string()).or_default().insert(path);
    }
}

pub(crate) fn buffer_root(e: &Expr) -> Option<&str> {
    let mut base = e;
    while let ExprKind::Call { callee, args, .. } = &base.kind {
        if !matches!(
            callee.as_str(),
            "slice.from_array" | "slice.sub" | "slice.subslice"
        ) {
            break;
        }
        base = args.first()?;
    }
    place_root_var(base)
}

pub(crate) fn place_root_var(e: &Expr) -> Option<&str> {
    match &e.kind {
        ExprKind::Var(v) => Some(v.as_str()),
        ExprKind::FieldAccess(b, _) | ExprKind::Index(b, _) => place_root_var(b),
        _ => None,
    }
}

pub(crate) fn collect_embedded_array_aliases(
    e: &Expr,
    aliases: &BTreeMap<String, BTreeSet<String>>,
    out: &mut BTreeSet<String>,
) {
    let mut stack: Vec<&Expr> = vec![e];
    while let Some(cur) = stack.pop() {
        match &cur.kind {
            ExprKind::Var(v) => {
                if aliases.contains_key(v) {
                    out.insert(v.clone());
                }
            }
            ExprKind::Call { callee, args, .. } => {
                if callee == "slice.from_array" {
                    if let Some(arg0) = args.first() {
                        if let Some(fp) = field_path(arg0) {
                            out.insert(fp);
                        } else if let Some(root) = place_root_var(arg0) {
                            out.insert(root.to_string());
                        }
                    }
                } else if matches!(
                    callee.as_str(),
                    "slice.sub" | "slice.subslice" | "slice.get"
                ) {
                    if let Some(a0) = args.first() {
                        stack.push(a0);
                    }
                }
            }
            ExprKind::StructLit { fields, .. } => {
                for (_, v) in fields {
                    stack.push(v);
                }
            }
            ExprKind::ArrayLit(xs) => {
                for x in xs {
                    stack.push(x);
                }
            }
            ExprKind::ArrayRepeat(x, _)
            | ExprKind::ArrayRepeatConst(x, _)
            | ExprKind::FieldAccess(x, _)
            | ExprKind::Index(x, _)
            | ExprKind::Try(x) => stack.push(x),
            ExprKind::EnumVariant {
                payload: Some(p), ..
            } => stack.push(p),
            ExprKind::IfExpr {
                then_body,
                else_body,
                ..
            } => {
                for body in [then_body, else_body] {
                    if let Some(Stmt {
                        kind: StmtKind::Expr(ve),
                        ..
                    }) = body.last()
                    {
                        stack.push(ve);
                    }
                }
            }
            ExprKind::MatchExpr { arms, .. } => {
                for a in arms {
                    if let Some(Stmt {
                        kind: StmtKind::Expr(ve),
                        ..
                    }) = a.body.last()
                    {
                        stack.push(ve);
                    }
                }
            }
            _ => {}
        }
    }
}

pub(crate) fn paths_overlap(a: &str, b: &str) -> bool {
    a == b
        || (a.len() < b.len() && b.as_bytes().get(a.len()) == Some(&b'.') && b.starts_with(a))
        || (b.len() < a.len() && a.as_bytes().get(b.len()) == Some(&b'.') && a.starts_with(b))
}

fn ty_may_contain_slice(ty: &Type, structs: &StructDecls, _visiting: &mut Vec<String>) -> bool {
    match ty {
        Type::Slice(_) | Type::Enum(_) | Type::TypeParam(_) => true,
        Type::Array(e, _) | Type::NamedArray(e, _) => ty_may_contain_slice(e, structs, _visiting),
        Type::Struct(sub) => {
            let fields = |n: &str, _: &[Type]| {
                structs
                    .get(n)
                    .map(|fs| fs.iter().map(|(_, t, _)| t.clone()).collect())
            };
            let invariants = |_: &str| false;
            let source = ShapeSource {
                fields: &fields,
                invariants: &invariants,
            };
            Shapes::default().of(sub, &[], &source).slice_paths > 0
        }
        _ => false,
    }
}

pub(crate) fn collect_all_struct_slice_fields(
    sname: &str,
    prefix: &str,
    structs: &StructDecls,
    out: &mut BTreeSet<String>,
    shapes: &Shapes,
) {
    let fields = |n: &str, _: &[Type]| {
        structs
            .get(n)
            .map(|fs| fs.iter().map(|(_, t, _)| t.clone()).collect())
    };
    let invariants = |_: &str| false;
    let source = ShapeSource {
        fields: &fields,
        invariants: &invariants,
    };
    let mut visiting = Vec::new();
    collect_all_struct_slice_fields_inner(
        sname,
        prefix,
        structs,
        out,
        &mut visiting,
        (shapes, &source),
    );
}

fn collect_all_struct_slice_fields_inner(
    sname: &str,
    prefix: &str,
    structs: &StructDecls,
    out: &mut BTreeSet<String>,
    visiting: &mut Vec<String>,
    shapes: (&Shapes, &ShapeSource<'_>),
) {
    if visiting.iter().any(|s| s == sname) {
        return;
    }
    if !visiting.is_empty() {
        let shape = shapes.0.of(sname, &[], shapes.1);
        if shape.slice_paths == 0 {
            return;
        }
        if shape.slice_paths > SLICE_PATH_LIMIT {
            out.insert(prefix.to_string());
            return;
        }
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
                    collect_all_struct_slice_fields_inner(
                        sub, &rel, structs, out, visiting, shapes,
                    );
                }
                Type::Generic { name: sub, .. } => {
                    if structs.contains_key(sub) {
                        collect_all_struct_slice_fields_inner(
                            sub, &rel, structs, out, visiting, shapes,
                        );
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
    structs: &StructDecls,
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
                        collect_all_struct_slice_fields(
                            sname,
                            "",
                            structs,
                            &mut sf,
                            &Shapes::default(),
                        );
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
                            collect_all_struct_slice_fields(
                                sub,
                                "",
                                structs,
                                &mut sf,
                                &Shapes::default(),
                            );
                            if !sf.is_empty() {
                                return true;
                            }
                        }
                        let mut v = Vec::new();
                        if args
                            .iter()
                            .any(|a| ty_may_contain_slice(a, structs, &mut v))
                        {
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
        ExprKind::FieldAccess(base, _) => {
            if let Some(full) = field_path(e) {
                let orig = origins.get(&full).cloned().unwrap_or_default();
                let t = tainted.contains(&full) || orig.iter().any(|b| freed_in_loop.contains(b));
                return (orig, t);
            }
            expr_loop_uaf_origins(base, freed_in_loop, origins, tainted)
        }
        ExprKind::Call { callee, args, .. } => match callee.as_str() {
            "slice.from_buf" => {
                if let Some(Expr {
                    kind: ExprKind::Var(b),
                    ..
                }) = args.first()
                {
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
        ExprKind::EnumVariant {
            payload: Some(p), ..
        } => expr_loop_uaf_origins(p, freed_in_loop, origins, tainted),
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
            StmtKind::Let { name, value, .. }
            | StmtKind::Assign { name, value }
            | StmtKind::IndexAssign {
                array: name, value, ..
            } => {
                let (orig, t) = expr_loop_uaf_origins(value, freed_in_loop, origins, tainted);
                if !orig.is_empty() {
                    origins.entry(name.clone()).or_default().extend(orig);
                }
                if t {
                    tainted.insert(name.clone());
                }
            }
            StmtKind::PlaceAssign { target, value } => {
                if let Some(root) = place_root_var(target) {
                    let (orig, t) = expr_loop_uaf_origins(value, freed_in_loop, origins, tainted);
                    origins.entry(root.to_owned()).or_default().extend(orig);
                    if t {
                        tainted.insert(root.to_owned());
                    }
                }
            }
            StmtKind::FieldAssign {
                target,
                fields,
                value,
            } => {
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
            StmtKind::LetMatch {
                name,
                scrutinee,
                arms,
                ..
            } => {
                let (so, st_t) = expr_loop_uaf_origins(scrutinee, freed_in_loop, origins, tainted);
                for a in arms {
                    if let Some(ref bname) = a.binding {
                        if !so.is_empty() {
                            origins
                                .entry(bname.clone())
                                .or_default()
                                .extend(so.iter().cloned());
                        }
                        if st_t {
                            tainted.insert(bname.clone());
                        }
                    }
                    scan_stmts_loop_uaf_escape(&a.body, freed_in_loop, origins, tainted);
                    if let Some(Stmt {
                        kind: StmtKind::Expr(val_e),
                        ..
                    }) = a.body.last()
                    {
                        let (vo, vt) =
                            expr_loop_uaf_origins(val_e, freed_in_loop, origins, tainted);
                        if !vo.is_empty() {
                            origins.entry(name.clone()).or_default().extend(vo);
                        }
                        if vt {
                            tainted.insert(name.clone());
                        }
                    }
                }
            }
            StmtKind::If {
                then_body,
                else_body,
                ..
            } => {
                scan_stmts_loop_uaf_escape(then_body, freed_in_loop, origins, tainted);
                scan_stmts_loop_uaf_escape(else_body, freed_in_loop, origins, tainted);
            }
            StmtKind::Match { scrutinee, arms } => {
                let (so, st_t) = expr_loop_uaf_origins(scrutinee, freed_in_loop, origins, tainted);
                for a in arms {
                    if let Some(ref bname) = a.binding {
                        if !so.is_empty() {
                            origins
                                .entry(bname.clone())
                                .or_default()
                                .extend(so.iter().cloned());
                        }
                        if st_t {
                            tainted.insert(bname.clone());
                        }
                    }
                    scan_stmts_loop_uaf_escape(&a.body, freed_in_loop, origins, tainted);
                }
            }
            StmtKind::While {
                test_prefix, body, ..
            } => {
                scan_stmts_loop_uaf_escape(test_prefix, freed_in_loop, origins, tainted);
                scan_stmts_loop_uaf_escape(body, freed_in_loop, origins, tainted);
            }
            _ => {}
        }
    }
}

pub(crate) struct RoSummaryCtx<'a> {
    pub(crate) caller_crate: &'a str,
    pub(crate) structs: &'a StructDecls,
    pub(crate) enums: &'a HashMap<String, HashMap<String, EnumVariantDecl>>,
    pub(crate) var_types: &'a HashMap<String, Type>,
    pub(crate) defs: &'a word_hir::DefTable,
    pub(crate) hir_summaries: &'a word_hir::SummaryStore,
    pub(crate) fn_returns_ro_slice: &'a BTreeMap<String, bool>,
    pub(crate) fn_returns_ro_struct_fields: &'a BTreeMap<String, BTreeSet<String>>,
    pub(crate) fn_returns_ro_enum: &'a BTreeMap<String, bool>,
}

impl<'a> RoSummaryCtx<'a> {
    fn infer_ty(&self, e: &Expr) -> Option<Type> {
        match &e.kind {
            ExprKind::Int(_) => Some(Type::I64),
            ExprKind::Float(_) => Some(Type::F64),
            ExprKind::Bool(_) => Some(Type::Bool),
            ExprKind::Str(_) => Some(Type::Slice(Box::new(Type::U8))),
            ExprKind::Unit => Some(Type::Unit),
            ExprKind::Cast(_, t) => Some(t.clone()),
            ExprKind::Var(v) => self.var_types.get(v).cloned(),
            ExprKind::FieldAccess(b, field) => {
                let bt = self.infer_ty(b)?;
                if matches!(bt, Type::Slice(_)) && field == "len" {
                    return Some(Type::I64);
                }
                let sn = match &bt {
                    Type::Struct(n) | Type::Generic { name: n, .. } => n.as_str(),
                    _ => return None,
                };
                self.structs.get(sn).and_then(|fs| {
                    fs.iter()
                        .find(|(k, _, _)| k == field)
                        .map(|(_, t, _)| t.clone())
                })
            }
            ExprKind::Index(b, _) => match self.infer_ty(b)? {
                Type::Slice(el) | Type::Array(el, _) | Type::NamedArray(el, _) => Some(*el),
                _ => None,
            },
            ExprKind::Call { callee, args, .. } => match callee.as_str() {
                "slice.len" => Some(Type::I64),
                "slice.load_u8" => Some(Type::U8),
                "slice.from_str" => Some(Type::Slice(Box::new(Type::U8))),
                "slice.get" => match self.infer_ty(args.first()?)? {
                    Type::Slice(el) | Type::Array(el, _) | Type::NamedArray(el, _) => Some(*el),
                    _ => None,
                },
                "slice.from_array" => match self.infer_ty(args.first()?)? {
                    Type::Array(el, _) | Type::NamedArray(el, _) | Type::Slice(el) => {
                        Some(Type::Slice(el))
                    }
                    _ => None,
                },
                "slice.sub" | "slice.subslice" => self.infer_ty(args.first()?),
                _ => None,
            },
            _ => None,
        }
    }

    fn expr_is_scalar(&self, e: &Expr) -> bool {
        if let Some(ty) = self.infer_ty(e) {
            if !matches!(ty, Type::Infer | Type::TypeParam(_)) {
                return !ty_may_contain_slice(&ty, self.structs, &mut Vec::new());
            }
        }
        false
    }
    pub(crate) fn scan_expr_call_ro_writes(
        &self,
        e: &Expr,
        ro_vars: &mut BTreeSet<String>,
        ro_struct_fields: &mut BTreeMap<String, BTreeSet<String>>,
    ) {
        match &e.kind {
            ExprKind::Call { callee, args, .. } => {
                for a in args {
                    self.scan_expr_call_ro_writes(a, ro_vars, ro_struct_fields);
                }
                if callee == "slice.set" && args.len() == 3 {
                    if !self.expr_is_scalar(&args[2])
                        && (self.expr_is_ro_slice(&args[2], ro_vars, ro_struct_fields)
                            || !self
                                .expr_ro_struct_fields(&args[2], ro_vars, ro_struct_fields)
                                .is_empty())
                    {
                        if let Some(root) = place_root_var(&args[0]) {
                            ro_vars.insert(root.to_string());
                        }
                    }
                } else if let Some(ckey) = summary_key(self.defs, self.caller_crate, callee) {
                    if let Some(csum) = self.hir_summaries.by_key.get(&ckey) {
                        for (&pidx, pw) in &csum.param_ro_writes {
                            if let Some(arg) = args.get(pidx) {
                                if let (Some(root), Some(full)) = (field_root(arg), field_path(arg))
                                {
                                    let prefix =
                                        full.strip_prefix(&format!("{}.", root)).unwrap_or("");
                                    match pw {
                                        word_hir::RoWrite::Whole => {
                                            if prefix.is_empty() {
                                                ro_vars.insert(root.to_string());
                                            } else {
                                                push_loop_field(
                                                    ro_vars,
                                                    ro_struct_fields,
                                                    root,
                                                    prefix.to_string(),
                                                );
                                            }
                                        }
                                        word_hir::RoWrite::StructFields(rels) => {
                                            for rel in rels {
                                                let p = if prefix.is_empty() {
                                                    rel.clone()
                                                } else {
                                                    format!("{}.{}", prefix, rel)
                                                };
                                                push_loop_field(ro_vars, ro_struct_fields, root, p);
                                            }
                                        }
                                        word_hir::RoWrite::None => {}
                                    }
                                } else if !matches!(pw, word_hir::RoWrite::None) {
                                    if let Some(root) = place_root_var(arg) {
                                        ro_vars.insert(root.to_string());
                                    }
                                }
                            }
                        }
                    }
                }
            }
            ExprKind::BinOp(_, l, r) => {
                self.scan_expr_call_ro_writes(l, ro_vars, ro_struct_fields);
                self.scan_expr_call_ro_writes(r, ro_vars, ro_struct_fields);
            }
            ExprKind::UnOp(_, x)
            | ExprKind::Cast(x, _)
            | ExprKind::FieldAccess(x, _)
            | ExprKind::ArrayRepeat(x, _)
            | ExprKind::ArrayRepeatConst(x, _) => {
                self.scan_expr_call_ro_writes(x, ro_vars, ro_struct_fields);
            }
            ExprKind::Index(a, i) => {
                self.scan_expr_call_ro_writes(a, ro_vars, ro_struct_fields);
                self.scan_expr_call_ro_writes(i, ro_vars, ro_struct_fields);
            }
            ExprKind::ArrayLit(xs) => {
                for x in xs {
                    self.scan_expr_call_ro_writes(x, ro_vars, ro_struct_fields);
                }
            }
            ExprKind::StructLit { fields, .. } => {
                for (_, v) in fields {
                    self.scan_expr_call_ro_writes(v, ro_vars, ro_struct_fields);
                }
            }
            ExprKind::EnumVariant {
                payload: Some(p), ..
            } => {
                self.scan_expr_call_ro_writes(p, ro_vars, ro_struct_fields);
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
        if self.expr_is_scalar(e) {
            return false;
        }
        match &e.kind {
            ExprKind::Str(_) => true,
            ExprKind::Var(v) => ro_vars.contains(v),
            ExprKind::EnumVariant {
                payload: Some(p), ..
            } => {
                self.expr_is_ro_slice(p, ro_vars, ro_struct_fields)
                    || !self
                        .expr_ro_struct_fields(p, ro_vars, ro_struct_fields)
                        .is_empty()
            }
            ExprKind::ArrayLit(xs) => xs.iter().any(|x| {
                self.expr_is_ro_slice(x, ro_vars, ro_struct_fields)
                    || !self
                        .expr_ro_struct_fields(x, ro_vars, ro_struct_fields)
                        .is_empty()
            }),
            ExprKind::ArrayRepeat(x, _)
            | ExprKind::ArrayRepeatConst(x, _)
            | ExprKind::Index(x, _) => {
                self.expr_is_ro_slice(x, ro_vars, ro_struct_fields)
                    || !self
                        .expr_ro_struct_fields(x, ro_vars, ro_struct_fields)
                        .is_empty()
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
                            || !self
                                .expr_ro_struct_fields(a, ro_vars, ro_struct_fields)
                                .is_empty()
                    })
                    .unwrap_or(false),
                _ => {
                    if let Some(ckey) = summary_key(self.defs, self.caller_crate, callee) {
                        if self.fn_returns_ro_slice.get(&ckey) == Some(&true)
                            || self.fn_returns_ro_enum.get(&ckey) == Some(&true)
                        {
                            return true;
                        }
                    }
                    args.iter().any(|a| {
                        self.expr_is_ro_slice(a, ro_vars, ro_struct_fields)
                            || !self
                                .expr_ro_struct_fields(a, ro_vars, ro_struct_fields)
                                .is_empty()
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
            ExprKind::StructLit {
                name: sname,
                fields,
                ..
            } => {
                let provided_map: HashMap<&str, &Expr> =
                    fields.iter().map(|(k, v)| (k.as_str(), v)).collect();
                if let Some(decl_fields) = self.structs.get(sname) {
                    for (fname, fty, def_opt) in decl_fields {
                        if let Some(init_e) = provided_map
                            .get(fname.as_str())
                            .copied()
                            .or(def_opt.as_ref())
                        {
                            match fty {
                                Type::Slice(_)
                                | Type::Enum(_)
                                | Type::Array(_, _)
                                | Type::NamedArray(_, _)
                                | Type::TypeParam(_) => {
                                    if self.expr_is_ro_slice(init_e, ro_vars, ro_struct_fields)
                                        || !self
                                            .expr_ro_struct_fields(
                                                init_e,
                                                ro_vars,
                                                ro_struct_fields,
                                            )
                                            .is_empty()
                                    {
                                        out.insert(fname.clone());
                                    }
                                }
                                Type::Struct(_) => {
                                    for sub in self.expr_ro_struct_fields(
                                        init_e,
                                        ro_vars,
                                        ro_struct_fields,
                                    ) {
                                        out.insert(format!("{}.{}", fname, sub));
                                    }
                                }
                                Type::Generic { name: sub, .. } => {
                                    if self.structs.contains_key(sub) {
                                        for sub_f in self.expr_ro_struct_fields(
                                            init_e,
                                            ro_vars,
                                            ro_struct_fields,
                                        ) {
                                            out.insert(format!("{}.{}", fname, sub_f));
                                        }
                                    } else if self.expr_is_ro_slice(
                                        init_e,
                                        ro_vars,
                                        ro_struct_fields,
                                    ) {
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
                } else if let Some(ckey) = summary_key(self.defs, self.caller_crate, callee) {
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
                StmtKind::Let {
                    name,
                    ownership,
                    value,
                    ..
                } => {
                    self.scan_expr_call_ro_writes(value, ro_vars, ro_struct_fields);
                    if *ownership == Ownership::View
                        || self.expr_is_ro_slice(value, ro_vars, ro_struct_fields)
                    {
                        ro_vars.insert(name.clone());
                    }
                    let rf = self.expr_ro_struct_fields(value, ro_vars, ro_struct_fields);
                    for p in rf {
                        push_loop_field(ro_vars, ro_struct_fields, name, p);
                    }
                }
                StmtKind::LetMatch {
                    name,
                    ownership,
                    scrutinee,
                    arms,
                    ..
                } => {
                    self.scan_expr_call_ro_writes(scrutinee, ro_vars, ro_struct_fields);
                    if *ownership == Ownership::View {
                        ro_vars.insert(name.clone());
                    }
                    let scr_ro = self.expr_is_ro_slice(scrutinee, ro_vars, ro_struct_fields);
                    for a in arms {
                        if scr_ro {
                            if let Some(ref bname) = a.binding {
                                ro_vars.insert(bname.clone());
                                if let Some(Expr {
                                    kind:
                                        ExprKind::EnumVariant {
                                            enum_name, variant, ..
                                        },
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
                                        collect_all_struct_slice_fields(
                                            sname,
                                            "",
                                            self.structs,
                                            &mut sf,
                                            &Shapes::default(),
                                        );
                                        for p in sf {
                                            push_loop_field(ro_vars, ro_struct_fields, bname, p);
                                        }
                                    }
                                }
                            }
                        }
                        self.scan_stmts(
                            &a.body,
                            ret_ty,
                            ro_vars,
                            ro_struct_fields,
                            ret_ro_slice,
                            ret_ro_fields,
                            ret_ro_enum,
                        );
                        if let Some(Stmt {
                            kind: StmtKind::Expr(val_e),
                            ..
                        }) = a.body.last()
                        {
                            if self.expr_is_ro_slice(val_e, ro_vars, ro_struct_fields) {
                                ro_vars.insert(name.clone());
                            }
                            let rf = self.expr_ro_struct_fields(val_e, ro_vars, ro_struct_fields);
                            for p in rf {
                                push_loop_field(ro_vars, ro_struct_fields, name, p);
                            }
                        }
                    }
                }
                StmtKind::Assign { name, value } => {
                    self.scan_expr_call_ro_writes(value, ro_vars, ro_struct_fields);
                    if self.expr_is_ro_slice(value, ro_vars, ro_struct_fields) {
                        ro_vars.insert(name.clone());
                    }
                    let rf = self.expr_ro_struct_fields(value, ro_vars, ro_struct_fields);
                    for p in rf {
                        push_loop_field(ro_vars, ro_struct_fields, name, p);
                    }
                }
                StmtKind::FieldAssign {
                    target,
                    fields,
                    value,
                } => {
                    self.scan_expr_call_ro_writes(value, ro_vars, ro_struct_fields);
                    let rel = fields.join(".");
                    if self.expr_is_ro_slice(value, ro_vars, ro_struct_fields) {
                        push_loop_field(ro_vars, ro_struct_fields, target, rel.clone());
                    }
                    let rf = self.expr_ro_struct_fields(value, ro_vars, ro_struct_fields);
                    for sub in rf {
                        let path = if rel.is_empty() {
                            sub
                        } else {
                            format!("{}.{}", rel, sub)
                        };
                        push_loop_field(ro_vars, ro_struct_fields, target, path);
                    }
                }
                StmtKind::PlaceAssign { target, value } => {
                    self.scan_expr_call_ro_writes(target, ro_vars, ro_struct_fields);
                    self.scan_expr_call_ro_writes(value, ro_vars, ro_struct_fields);
                    if self.expr_is_ro_slice(value, ro_vars, ro_struct_fields)
                        || !self
                            .expr_ro_struct_fields(value, ro_vars, ro_struct_fields)
                            .is_empty()
                    {
                        if let Some(root) = place_root_var(target) {
                            ro_vars.insert(root.to_owned());
                        }
                    }
                }
                StmtKind::IndexAssign {
                    array,
                    index,
                    value,
                    ..
                } => {
                    self.scan_expr_call_ro_writes(index, ro_vars, ro_struct_fields);
                    self.scan_expr_call_ro_writes(value, ro_vars, ro_struct_fields);
                    let arr_scalar = self.var_types.get(array).is_some_and(|t| match t {
                        Type::Slice(el) | Type::Array(el, _) | Type::NamedArray(el, _)
                            if !matches!(el.as_ref(), Type::Infer | Type::TypeParam(_)) =>
                        {
                            !ty_may_contain_slice(el, self.structs, &mut Vec::new())
                        }
                        _ => false,
                    });
                    if !arr_scalar
                        && (self.expr_is_ro_slice(value, ro_vars, ro_struct_fields)
                            || !self
                                .expr_ro_struct_fields(value, ro_vars, ro_struct_fields)
                                .is_empty())
                    {
                        ro_vars.insert(array.clone());
                    }
                }
                StmtKind::If {
                    cond,
                    then_body,
                    else_body,
                } => {
                    self.scan_expr_call_ro_writes(cond, ro_vars, ro_struct_fields);
                    self.scan_stmts(
                        then_body,
                        ret_ty,
                        ro_vars,
                        ro_struct_fields,
                        ret_ro_slice,
                        ret_ro_fields,
                        ret_ro_enum,
                    );
                    self.scan_stmts(
                        else_body,
                        ret_ty,
                        ro_vars,
                        ro_struct_fields,
                        ret_ro_slice,
                        ret_ro_fields,
                        ret_ro_enum,
                    );
                }
                StmtKind::Match { scrutinee, arms } => {
                    self.scan_expr_call_ro_writes(scrutinee, ro_vars, ro_struct_fields);
                    let scr_ro = self.expr_is_ro_slice(scrutinee, ro_vars, ro_struct_fields);
                    for a in arms {
                        if scr_ro {
                            if let Some(ref bname) = a.binding {
                                ro_vars.insert(bname.clone());
                                if let Some(Expr {
                                    kind:
                                        ExprKind::EnumVariant {
                                            enum_name, variant, ..
                                        },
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
                                        collect_all_struct_slice_fields(
                                            sname,
                                            "",
                                            self.structs,
                                            &mut sf,
                                            &Shapes::default(),
                                        );
                                        for p in sf {
                                            push_loop_field(ro_vars, ro_struct_fields, bname, p);
                                        }
                                    }
                                }
                            }
                        }
                        self.scan_stmts(
                            &a.body,
                            ret_ty,
                            ro_vars,
                            ro_struct_fields,
                            ret_ro_slice,
                            ret_ro_fields,
                            ret_ro_enum,
                        );
                    }
                }
                StmtKind::While {
                    test_prefix,
                    cond,
                    body,
                    ..
                } => {
                    self.scan_stmts(
                        test_prefix,
                        ret_ty,
                        ro_vars,
                        ro_struct_fields,
                        ret_ro_slice,
                        ret_ro_fields,
                        ret_ro_enum,
                    );
                    self.scan_expr_call_ro_writes(cond, ro_vars, ro_struct_fields);
                    self.scan_stmts(
                        body,
                        ret_ty,
                        ro_vars,
                        ro_struct_fields,
                        ret_ro_slice,
                        ret_ro_fields,
                        ret_ro_enum,
                    );
                }
                StmtKind::Return(expr) => {
                    self.scan_expr_call_ro_writes(expr, ro_vars, ro_struct_fields);
                    if matches!(
                        ret_ty,
                        Type::Slice(_) | Type::Array(_, _) | Type::NamedArray(_, _)
                    ) && self.expr_is_ro_slice(expr, ro_vars, ro_struct_fields)
                    {
                        *ret_ro_slice = true;
                    }
                    if matches!(ret_ty, Type::Struct(_))
                        || matches!(ret_ty, Type::Generic { name, .. } if self.structs.contains_key(name))
                    {
                        let rf = self.expr_ro_struct_fields(expr, ro_vars, ro_struct_fields);
                        ret_ro_fields.extend(rf);
                        if self.expr_is_ro_slice(expr, ro_vars, ro_struct_fields) {
                            if let Type::Struct(sname) | Type::Generic { name: sname, .. } = ret_ty
                            {
                                collect_all_struct_slice_fields(
                                    sname,
                                    "",
                                    self.structs,
                                    ret_ro_fields,
                                    &Shapes::default(),
                                );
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
                    self.scan_expr_call_ro_writes(expr, ro_vars, ro_struct_fields);
                }
                _ => {}
            }
        }
    }
}

fn expr_is_loop_stack(
    e: &Expr,
    stack_vars: &BTreeSet<String>,
    stack_fields: &BTreeMap<String, BTreeSet<String>>,
) -> bool {
    match &e.kind {
        ExprKind::Var(v) => stack_vars.contains(v),
        ExprKind::FieldAccess(base, field) => {
            if expr_is_loop_stack(base, stack_vars, stack_fields) {
                return true;
            }
            if let Some(root) = field_root(e) {
                if stack_vars.contains(root) {
                    return true;
                }
                if let Some(full) = field_path(e) {
                    if let Some(rest) = full.strip_prefix(&format!("{}.", root)) {
                        if let Some(fs) = stack_fields.get(root) {
                            let dot = format!("{}.", rest);
                            if fs.contains(rest) || fs.iter().any(|f| f.starts_with(&dot)) {
                                return true;
                            }
                        }
                    }
                }
            }
            let dot = format!("{}.", field);
            let bf = expr_loop_stack_fields(base, stack_vars, stack_fields);
            bf.contains(field) || bf.iter().any(|f| f.starts_with(&dot))
        }
        ExprKind::Index(base, _)
        | ExprKind::ArrayRepeat(base, _)
        | ExprKind::ArrayRepeatConst(base, _) => {
            expr_is_loop_stack(base, stack_vars, stack_fields)
                || !expr_loop_stack_fields(base, stack_vars, stack_fields).is_empty()
        }
        ExprKind::ArrayLit(xs) => xs.iter().any(|x| {
            expr_is_loop_stack(x, stack_vars, stack_fields)
                || !expr_loop_stack_fields(x, stack_vars, stack_fields).is_empty()
        }),
        ExprKind::EnumVariant {
            payload: Some(p), ..
        } => {
            expr_is_loop_stack(p, stack_vars, stack_fields)
                || !expr_loop_stack_fields(p, stack_vars, stack_fields).is_empty()
        }
        ExprKind::Call { callee, args, .. } => {
            if callee == "slice.from_array" {
                return true;
            }
            args.iter().any(|a| {
                expr_is_loop_stack(a, stack_vars, stack_fields)
                    || !expr_loop_stack_fields(a, stack_vars, stack_fields).is_empty()
            })
        }
        _ => false,
    }
}

fn expr_loop_stack_fields(
    e: &Expr,
    stack_vars: &BTreeSet<String>,
    stack_fields: &BTreeMap<String, BTreeSet<String>>,
) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    match &e.kind {
        ExprKind::Var(v) => {
            if let Some(fs) = stack_fields.get(v) {
                out.extend(fs.iter().cloned());
            }
        }
        ExprKind::StructLit { fields, .. } => {
            for (fname, fexpr) in fields {
                if expr_is_loop_stack(fexpr, stack_vars, stack_fields) {
                    out.insert(fname.clone());
                }
                for sub in expr_loop_stack_fields(fexpr, stack_vars, stack_fields) {
                    let p = format!("{}.{}", fname, sub);
                    if p.bytes().filter(|&b| b == b'.').count() < MAX_LOOP_FIELD_DEPTH {
                        out.insert(p);
                    }
                }
            }
        }
        ExprKind::FieldAccess(base, field) => {
            let dot = format!("{}.", field);
            for rel in expr_loop_stack_fields(base, stack_vars, stack_fields) {
                if let Some(rest) = rel.strip_prefix(&dot) {
                    out.insert(rest.to_string());
                }
            }
        }
        _ => {}
    }
    out
}

fn scan_expr_loop_stack_calls(
    e: &Expr,
    stack_vars: &mut BTreeSet<String>,
    stack_fields: &mut BTreeMap<String, BTreeSet<String>>,
) {
    match &e.kind {
        ExprKind::Call { callee, args, .. } => {
            for a in args {
                scan_expr_loop_stack_calls(a, stack_vars, stack_fields);
            }
            if matches!(callee.as_str(), "slice.set" | "slice.store_u8") && args.len() == 3 {
                if expr_is_loop_stack(&args[2], stack_vars, stack_fields)
                    || !expr_loop_stack_fields(&args[2], stack_vars, stack_fields).is_empty()
                {
                    if let Some(root) = place_root_var(&args[0]) {
                        stack_vars.insert(root.to_string());
                    }
                }
            } else if args.len() > 1 {
                let stack_idxs: Vec<usize> = args
                    .iter()
                    .enumerate()
                    .filter(|(_, a)| {
                        expr_is_loop_stack(a, stack_vars, stack_fields)
                            || !expr_loop_stack_fields(a, stack_vars, stack_fields).is_empty()
                    })
                    .map(|(i, _)| i)
                    .collect();
                if !stack_idxs.is_empty() {
                    for (i, a) in args.iter().enumerate() {
                        if stack_idxs.iter().any(|&si| si != i) {
                            if let Some(root) = place_root_var(a) {
                                stack_vars.insert(root.to_string());
                            }
                        }
                    }
                }
            }
        }
        ExprKind::BinOp(_, l, r) | ExprKind::Index(l, r) => {
            scan_expr_loop_stack_calls(l, stack_vars, stack_fields);
            scan_expr_loop_stack_calls(r, stack_vars, stack_fields);
        }
        ExprKind::UnOp(_, x)
        | ExprKind::Cast(x, _)
        | ExprKind::FieldAccess(x, _)
        | ExprKind::ArrayRepeat(x, _)
        | ExprKind::ArrayRepeatConst(x, _) => {
            scan_expr_loop_stack_calls(x, stack_vars, stack_fields);
        }
        ExprKind::ArrayLit(xs) => {
            for x in xs {
                scan_expr_loop_stack_calls(x, stack_vars, stack_fields);
            }
        }
        ExprKind::StructLit { fields, .. } => {
            for (_, v) in fields {
                scan_expr_loop_stack_calls(v, stack_vars, stack_fields);
            }
        }
        ExprKind::EnumVariant {
            payload: Some(p), ..
        } => {
            scan_expr_loop_stack_calls(p, stack_vars, stack_fields);
        }
        _ => {}
    }
}

pub(crate) fn scan_stmts_loop_stack_taint(
    stmts: &[Stmt],
    stack_vars: &mut BTreeSet<String>,
    stack_fields: &mut BTreeMap<String, BTreeSet<String>>,
) {
    for s in stmts {
        match &s.kind {
            StmtKind::Let { name, value, .. } | StmtKind::Assign { name, value } => {
                scan_expr_loop_stack_calls(value, stack_vars, stack_fields);
                if expr_is_loop_stack(value, stack_vars, stack_fields) {
                    stack_vars.insert(name.clone());
                }
                for p in expr_loop_stack_fields(value, stack_vars, stack_fields) {
                    push_loop_field(stack_vars, stack_fields, name, p);
                }
            }
            StmtKind::FieldAssign {
                target,
                fields,
                value,
            } => {
                scan_expr_loop_stack_calls(value, stack_vars, stack_fields);
                let rel = fields.join(".");
                if expr_is_loop_stack(value, stack_vars, stack_fields) {
                    push_loop_field(stack_vars, stack_fields, target, rel.clone());
                }
                for sub in expr_loop_stack_fields(value, stack_vars, stack_fields) {
                    let p = if rel.is_empty() {
                        sub
                    } else {
                        format!("{}.{}", rel, sub)
                    };
                    push_loop_field(stack_vars, stack_fields, target, p);
                }
            }
            StmtKind::PlaceAssign { target, value } => {
                scan_expr_loop_stack_calls(target, stack_vars, stack_fields);
                scan_expr_loop_stack_calls(value, stack_vars, stack_fields);
                if expr_is_loop_stack(value, stack_vars, stack_fields)
                    || !expr_loop_stack_fields(value, stack_vars, stack_fields).is_empty()
                {
                    if let Some(root) = place_root_var(target) {
                        stack_vars.insert(root.to_owned());
                    }
                }
            }
            StmtKind::IndexAssign {
                array,
                index,
                value,
                ..
            } => {
                scan_expr_loop_stack_calls(index, stack_vars, stack_fields);
                scan_expr_loop_stack_calls(value, stack_vars, stack_fields);
                if expr_is_loop_stack(value, stack_vars, stack_fields)
                    || !expr_loop_stack_fields(value, stack_vars, stack_fields).is_empty()
                {
                    stack_vars.insert(array.clone());
                }
            }
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                scan_expr_loop_stack_calls(cond, stack_vars, stack_fields);
                scan_stmts_loop_stack_taint(then_body, stack_vars, stack_fields);
                scan_stmts_loop_stack_taint(else_body, stack_vars, stack_fields);
            }
            StmtKind::While {
                test_prefix,
                cond,
                body,
                ..
            } => {
                scan_stmts_loop_stack_taint(test_prefix, stack_vars, stack_fields);
                scan_expr_loop_stack_calls(cond, stack_vars, stack_fields);
                scan_stmts_loop_stack_taint(body, stack_vars, stack_fields);
            }
            StmtKind::Match { scrutinee, arms } => {
                scan_expr_loop_stack_calls(scrutinee, stack_vars, stack_fields);
                let scr_s = expr_is_loop_stack(scrutinee, stack_vars, stack_fields);
                for a in arms {
                    if scr_s {
                        if let Some(ref b) = a.binding {
                            stack_vars.insert(b.clone());
                        }
                    }
                    scan_stmts_loop_stack_taint(&a.body, stack_vars, stack_fields);
                }
            }
            StmtKind::LetMatch {
                name,
                scrutinee,
                arms,
                ..
            } => {
                scan_expr_loop_stack_calls(scrutinee, stack_vars, stack_fields);
                let scr_s = expr_is_loop_stack(scrutinee, stack_vars, stack_fields);
                for a in arms {
                    if scr_s {
                        if let Some(ref b) = a.binding {
                            stack_vars.insert(b.clone());
                        }
                    }
                    scan_stmts_loop_stack_taint(&a.body, stack_vars, stack_fields);
                    if let Some(Stmt {
                        kind: StmtKind::Expr(ve),
                        ..
                    }) = a.body.last()
                    {
                        if expr_is_loop_stack(ve, stack_vars, stack_fields) {
                            stack_vars.insert(name.clone());
                        }
                        for p in expr_loop_stack_fields(ve, stack_vars, stack_fields) {
                            push_loop_field(stack_vars, stack_fields, name, p);
                        }
                    }
                }
            }
            StmtKind::Return(e) | StmtKind::Expr(e) => {
                scan_expr_loop_stack_calls(e, stack_vars, stack_fields);
            }
            _ => {}
        }
    }
}

pub(crate) use word_verify_contracts::field_path;

pub(crate) fn field_root(e: &Expr) -> Option<&str> {
    match &e.kind {
        ExprKind::Var(v) => Some(v.as_str()),
        ExprKind::FieldAccess(base, _) => field_root(base),
        _ => None,
    }
}

pub(crate) fn stmts_contain_break(stmts: &[Stmt]) -> bool {
    for s in stmts {
        match &s.kind {
            StmtKind::Break => return true,
            StmtKind::If {
                then_body,
                else_body,
                ..
            } => {
                if stmts_contain_break(then_body) || stmts_contain_break(else_body) {
                    return true;
                }
            }
            StmtKind::Match { arms, .. } | StmtKind::LetMatch { arms, .. }
                if arms.iter().any(|a| stmts_contain_break(&a.body)) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}
