use std::collections::{BTreeMap, BTreeSet};
use word_ast::ast::*;

use crate::cap::{fn_canonical_key, Generics};
use crate::own::{analyze, children, drop_node_name, OwnReport, TypeTable};

pub(crate) struct ItemDiag {
    pub(crate) code: &'static str,
    pub(crate) item: String,
    pub(crate) crate_name: String,
    pub(crate) span: Span,
    pub(crate) message: String,
    pub(crate) hint: &'static str,
}

pub(crate) struct DropUnit {
    pub(crate) key: String,
    pub(crate) type_name: String,
    pub(crate) linear_fields: Vec<(String, Type)>,
    pub(crate) function: FnDecl,
}

pub(crate) struct Items {
    pub(crate) units: Vec<DropUnit>,
    pub(crate) externs: Vec<FnDecl>,
    pub(crate) own: BTreeMap<String, OwnReport>,
    pub(crate) shadow: Program,
    pub(crate) frees_shadow: Program,
    pub(crate) generics: Generics,
}

pub(crate) fn type_key(crate_name: &str, name: &str) -> String {
    if crate_name.is_empty() || name.contains("::") {
        name.to_string()
    } else {
        format!("{}::{}", crate_name, name)
    }
}

fn synthetic(crate_name: &str, name: String, params: Vec<Param>, ret_ty: Type, effects: Vec<String>, body: Vec<Stmt>, span: Span) -> FnDecl {
    FnDecl {
        is_pub: true,
        crate_name: crate_name.to_string(),
        name,
        params,
        ret_ownership: Ownership::Copy,
        ret_ty,
        ret_refinement: None,
        effects,
        requires: Vec::new(),
        ensures: Vec::new(),
        decreases: None,
        body,
        type_params: Vec::new(),
        type_bounds: Vec::new(),
        mono_origin: None,
        method_of: None,
        method_name: None,
        is_extern_c: false,
        span,
    }
}

fn call_stmt(callee: String, args: Vec<Expr>, span: Span) -> Stmt {
    Stmt {
        kind: StmtKind::Expr(Expr {
            kind: ExprKind::Call { callee, args, type_args: Vec::new() },
            span,
        }),
        span,
    }
}

fn rewrite_expr(e: &mut Expr, self_name: &str, linear: &BTreeSet<String>) {
    if let ExprKind::FieldAccess(base, field) = &e.kind {
        if matches!(&base.kind, ExprKind::Var(n) if n == self_name) && linear.contains(field) {
            e.kind = ExprKind::Var(format!("{}.{}", self_name, field));
            return;
        }
    }
    match &mut e.kind {
        ExprKind::BinOp(_, l, r) | ExprKind::Index(l, r) => {
            rewrite_expr(l, self_name, linear);
            rewrite_expr(r, self_name, linear);
        }
        ExprKind::UnOp(_, x)
        | ExprKind::Cast(x, _)
        | ExprKind::FieldAccess(x, _)
        | ExprKind::ArrayRepeat(x, _)
        | ExprKind::ArrayRepeatConst(x, _) => rewrite_expr(x, self_name, linear),
        ExprKind::Call { args, .. } => args.iter_mut().for_each(|a| rewrite_expr(a, self_name, linear)),
        ExprKind::ArrayLit(es) => es.iter_mut().for_each(|a| rewrite_expr(a, self_name, linear)),
        ExprKind::StructLit { fields, .. } => fields
            .iter_mut()
            .for_each(|(_, a)| rewrite_expr(a, self_name, linear)),
        ExprKind::EnumVariant { payload, .. } => {
            if let Some(p) = payload {
                rewrite_expr(p, self_name, linear);
            }
        }
        ExprKind::Int(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Str(_)
        | ExprKind::Unit
        | ExprKind::Var(_)
        | ExprKind::NewResource { .. } => {}
        ExprKind::MethodCall { receiver, args, .. } => {
            rewrite_expr(receiver, self_name, linear);
            args.iter_mut().for_each(|a| rewrite_expr(a, self_name, linear));
        }
        ExprKind::Try(x) => rewrite_expr(x, self_name, linear),
        ExprKind::IfExpr { cond, .. } => rewrite_expr(cond, self_name, linear),
        ExprKind::MatchExpr { scrutinee, .. } => rewrite_expr(scrutinee, self_name, linear),
    }
}

fn rewrite_stmts(stmts: &mut [Stmt], self_name: &str, linear: &BTreeSet<String>, shadowed: &mut Vec<Span>) {
    for s in stmts {
        let span = s.span;
        let fix = |e: &mut Expr| rewrite_expr(e, self_name, linear);
        match &mut s.kind {
            StmtKind::Let { name, value, .. } => {
                if name == self_name {
                    shadowed.push(span);
                }
                fix(value);
            }
            StmtKind::LetMatch { name, scrutinee, arms, .. } => {
                if name == self_name || arms.iter().any(|a| a.binding.as_deref() == Some(self_name)) {
                    shadowed.push(span);
                }
                fix(scrutinee);
                for a in arms {
                    rewrite_stmts(&mut a.body, self_name, linear, shadowed);
                }
            }
            StmtKind::Match { scrutinee, arms } => {
                if arms.iter().any(|a| a.binding.as_deref() == Some(self_name)) {
                    shadowed.push(span);
                }
                fix(scrutinee);
                for a in arms {
                    rewrite_stmts(&mut a.body, self_name, linear, shadowed);
                }
            }
            StmtKind::Assign { value, .. } | StmtKind::FieldAssign { value, .. } => fix(value),
            StmtKind::IndexAssign { index, value, .. } => {
                fix(index);
                fix(value);
            }
            StmtKind::If { cond, then_body, else_body } => {
                fix(cond);
                rewrite_stmts(then_body, self_name, linear, shadowed);
                rewrite_stmts(else_body, self_name, linear, shadowed);
            }
            StmtKind::While { cond, body, .. } => {
                fix(cond);
                rewrite_stmts(body, self_name, linear, shadowed);
            }
            StmtKind::Return(e) | StmtKind::Expr(e) => fix(e),
            StmtKind::Break | StmtKind::Transition { .. } | StmtKind::Consume { .. } => {}
        }
    }
}

fn spawn_calls(stmts: &[Stmt], out: &mut Vec<Stmt>) {
    fn expr(e: &Expr, out: &mut Vec<Stmt>) {
        if let ExprKind::Call { callee, args, .. } = &e.kind {
            if let ("thread.spawn", [Expr { kind: ExprKind::Var(target), .. }, arg]) = (callee.as_str(), args.as_slice()) {
                out.push(call_stmt(target.clone(), vec![arg.clone()], e.span));
            }
        }
        children(e).into_iter().for_each(|c| expr(c, out));
    }
    for s in stmts {
        for_each_stmt_expr(s, &mut |e| expr(e, out));
        for block in child_blocks(s) {
            spawn_calls(block, out);
        }
    }
}

pub(crate) fn for_each_stmt_expr<'e>(s: &'e Stmt, visit: &mut dyn FnMut(&'e Expr)) {
    match &s.kind {
        StmtKind::Let { value, .. } | StmtKind::Assign { value, .. } | StmtKind::FieldAssign { value, .. } => {
            visit(value)
        }
        StmtKind::LetMatch { scrutinee, .. } | StmtKind::Match { scrutinee, .. } => visit(scrutinee),
        StmtKind::IndexAssign { index, value, .. } => {
            visit(index);
            visit(value);
        }
        StmtKind::If { cond, .. } | StmtKind::While { cond, .. } => visit(cond),
        StmtKind::Return(e) | StmtKind::Expr(e) => visit(e),
        StmtKind::Break | StmtKind::Transition { .. } | StmtKind::Consume { .. } => {}
    }
}

pub(crate) fn child_blocks(s: &Stmt) -> Vec<&[Stmt]> {
    match &s.kind {
        StmtKind::LetMatch { arms, .. } | StmtKind::Match { arms, .. } => arms.iter().map(|a| &a.body[..]).collect(),
        StmtKind::If { then_body, else_body, .. } => vec![then_body, else_body],
        StmtKind::While { body, .. } => vec![body],
        _ => Vec::new(),
    }
}

fn drop_units(program: &Program, table: &TypeTable<'_>, diags: &mut Vec<ItemDiag>) -> Vec<DropUnit> {
    let types = program
        .structs
        .iter()
        .map(|s| (&s.crate_name, &s.name, Type::Struct(s.name.clone()), s.span))
        .chain(
            program
                .enums
                .iter()
                .map(|e| (&e.crate_name, &e.name, Type::Enum(e.name.clone()), Span::new(0, 0))),
        );
    let mut units = Vec::new();
    for (crate_name, name, ty, type_span) in types {
        if !table.info.needs_drop(&ty) {
            continue;
        }
        let key = type_key(crate_name, name);
        let decl = program.drops.iter().find(|d| {
            type_key(&d.crate_name, &d.type_name) == key || (d.crate_name.is_empty() && d.type_name == *name)
        });
        let span = decl.map_or(type_span, |d| d.span);
        let self_name = decl.map_or_else(|| "self".to_string(), |d| d.self_name.clone());
        let linear_fields: Vec<(String, Type)> = match (&ty, table.struct_decl(crate_name, name)) {
            (Type::Struct(_), Some(s)) if decl.is_some() => {
                s.fields.iter().filter(|(_, t)| t.is_linear()).cloned().collect()
            }
            _ => Vec::new(),
        };
        let mut body = decl.map_or_else(Vec::new, |d| d.body.clone());
        let linear: BTreeSet<String> = linear_fields.iter().map(|(n, _)| n.clone()).collect();
        let mut shadowed = Vec::new();
        rewrite_stmts(&mut body, &self_name, &linear, &mut shadowed);
        for sp in shadowed {
            diags.push(ItemDiag {
                code: "E_UNSUPPORTED_DROP",
                item: format!("drop {}", name),
                crate_name: crate_name.clone(),
                span: sp,
                message: format!("`{}` cannot be shadowed inside its drop body", self_name),
                hint: "rename the local binding",
            });
        }
        let params = vec![Param {
            name: self_name,
            ownership: Ownership::Own,
            ty: ty.clone(),
            refinement: None,
            span,
        }];
        let effects = decl.map_or_else(Vec::new, |d| d.effects.clone());
        let function = synthetic(crate_name, drop_node_name(&key), params, Type::Unit, effects, body, span);
        units.push(DropUnit {
            key,
            type_name: name.clone(),
            linear_fields,
            function,
        });
    }
    units
}

fn c_data(table: &TypeTable<'_>, crate_name: &str, ty: &Type, depth: usize) -> bool {
    if depth > 16 {
        return false;
    }
    match ty {
        t if t.is_numeric() => true,
        Type::Array(e, _) | Type::NamedArray(e, _) | Type::Slice(e) => c_data(table, crate_name, e, depth + 1),
        Type::Struct(n) => {
            !table.info.is_move_only(ty)
                && table.struct_decl(crate_name, n).is_some()
                && table
                    .members(crate_name, ty)
                    .iter()
                    .all(|m| !matches!(m, Type::Slice(_)) && c_data(table, crate_name, m, depth + 1))
        }
        _ => false,
    }
}

fn check_c_signature(
    table: &TypeTable<'_>,
    crate_name: &str,
    params: &[Param],
    ret_ty: &Type,
    exported: bool,
) -> Vec<(Span, String)> {
    let mut bad = Vec::new();
    for p in params {
        let scalar = p.ty.is_numeric() || p.ty == Type::Bool;
        let ok = match p.ownership {
            Ownership::Copy | Ownership::Own => scalar,
            Ownership::Inout => !matches!(p.ty, Type::Slice(_)) && c_data(table, crate_name, &p.ty, 0),
            Ownership::View if exported => c_data(table, crate_name, &p.ty, 0),
            Ownership::View => !table.info.is_move_only(&p.ty),
        };
        if !ok {
            bad.push((
                p.span,
                format!("parameter `{}: {}` cannot cross the C ABI", p.name, p.ty.display()),
            ));
        }
    }
    if !(ret_ty.is_numeric() || matches!(ret_ty, Type::Bool | Type::Unit)) {
        bad.push((
            params.first().map_or(Span::new(0, 0), |p| p.span),
            format!("return type `{}` cannot cross the C ABI", ret_ty.display()),
        ));
    }
    bad
}

fn check_ffi(program: &Program, table: &TypeTable<'_>, diags: &mut Vec<ItemDiag>) {
    let mut push = |code, name: &str, crate_name: &str, span: Span, message: String, hint| {
        diags.push(ItemDiag {
            code,
            item: name.to_string(),
            crate_name: crate_name.to_string(),
            span,
            message,
            hint,
        });
    };
    for (i, e) in program.extern_fns.iter().enumerate() {
        for (span, msg) in check_c_signature(table, &e.crate_name, &e.params, &e.ret_ty, false) {
            let span = if span.line == 0 { e.span } else { span };
            push("E_FFI_TYPE", &e.name, &e.crate_name, span, msg, "pass scalars by value and data by `view`/`inout`");
        }
        let clash = program.functions.iter().any(|f| f.name == e.name)
            || program.extern_fns[..i].iter().any(|o| {
                o.name == e.name
                    && (o.params.len() != e.params.len()
                        || o.ret_ty != e.ret_ty
                        || o.params.iter().zip(&e.params).any(|(a, b)| a.ty != b.ty || a.ownership != b.ownership))
            });
        if clash {
            push(
                "E_FFI_CONTRACT",
                &e.name,
                &e.crate_name,
                e.span,
                format!("unmangled C symbol `{}` has conflicting definitions", e.name),
                "give every C symbol one definition and one signature",
            );
        }
    }
    for (i, f) in program.functions.iter().enumerate() {
        if !f.is_extern_c {
            continue;
        }
        for (span, msg) in check_c_signature(table, &f.crate_name, &f.params, &f.ret_ty, true) {
            let span = if span.line == 0 { f.span } else { span };
            push("E_FFI_TYPE", &f.name, &f.crate_name, span, msg, "pass scalars by value and plain data by `view`/`inout`");
        }
        if !f.type_params.is_empty() {
            push("E_FFI_TYPE", &f.name, &f.crate_name, f.span, "exported functions cannot be generic".to_string(), "export a concrete wrapper");
        }
        if !f.requires.is_empty() || f.params.iter().any(|p| p.refinement.is_some()) {
            push(
                "E_FFI_CONTRACT",
                &f.name,
                &f.crate_name,
                f.span,
                format!("exported function `{}` has preconditions that C callers cannot be proven to satisfy", f.name),
                "validate arguments with `if` inside the body",
            );
        }
        let pointers = f
            .params
            .iter()
            .filter(|p| matches!(p.ownership, Ownership::View | Ownership::Inout))
            .count();
        if pointers > 1 && f.params.iter().any(|p| p.ownership == Ownership::Inout) {
            push(
                "E_FFI_CONTRACT",
                &f.name,
                &f.crate_name,
                f.span,
                format!("exported function `{}` takes `inout` next to another pointer that C callers could alias", f.name),
                "pass one struct by `inout` instead of several pointers",
            );
        }
        if program.functions[..i].iter().any(|o| o.is_extern_c && o.name == f.name) {
            push("E_FFI_CONTRACT", &f.name, &f.crate_name, f.span, format!("C symbol `{}` is exported twice", f.name), "rename one export");
        }
    }
}

fn carries_invariant(table: &TypeTable<'_>, crate_name: &str, ty: &Type, depth: usize) -> bool {
    if depth > 16 {
        return true;
    }
    if let Type::Struct(n) | Type::Generic { name: n, .. } = ty {
        if table.struct_decl(crate_name, n).is_some_and(|s| s.is_opaque && !s.invariants.is_empty()) {
            return true;
        }
    }
    table
        .members(crate_name, ty)
        .iter()
        .any(|m| carries_invariant(table, crate_name, m, depth + 1))
}

fn check_foreign_invariants(program: &Program, table: &TypeTable<'_>, diags: &mut Vec<ItemDiag>) {
    let imported = program.extern_fns.iter().map(|e| (&e.name, &e.crate_name, &e.params, &e.ret_ty, e.span));
    let exported = program
        .functions
        .iter()
        .filter(|f| f.is_extern_c)
        .map(|f| (&f.name, &f.crate_name, &f.params, &f.ret_ty, f.span));
    for (name, crate_name, params, ret_ty, span) in imported.chain(exported) {
        let tys = params.iter().map(|p| &p.ty).chain(std::iter::once(ret_ty));
        if tys.into_iter().any(|t| carries_invariant(table, crate_name, t, 0)) {
            diags.push(ItemDiag {
                code: "E_TYPE_INV",
                item: name.clone(),
                crate_name: crate_name.clone(),
                span,
                message: format!("`{}` passes a type with invariants across the C boundary", name),
                hint: "foreign code cannot be trusted to keep type invariants; pass plain fields",
            });
        }
    }
}

fn contains_itself(table: &TypeTable<'_>, crate_name: &str, ty: &Type, target: &str) -> bool {
    let mut seen = BTreeSet::new();
    let mut pending = table.members(crate_name, ty);
    let mut steps = 0usize;
    while let Some(member) = pending.pop() {
        steps += 1;
        if steps > 512 {
            return true;
        }
        match &member {
            Type::Struct(n) | Type::Enum(n) | Type::Generic { name: n, .. } => {
                let key = table.type_key(crate_name, n);
                if key == target {
                    return true;
                }
                if seen.insert(member.display()) {
                    pending.extend(table.members(crate_name, &member));
                }
            }
            Type::Array(e, _) | Type::NamedArray(e, _) => pending.push((**e).clone()),
            _ => {}
        }
    }
    false
}

fn check_types(program: &Program, table: &TypeTable<'_>, diags: &mut Vec<ItemDiag>) {
    let mut push = |code, item: String, crate_name: &str, span: Span, message: String, hint| {
        diags.push(ItemDiag {
            code,
            item,
            crate_name: crate_name.to_string(),
            span,
            message,
            hint,
        });
    };
    let nominal = program
        .structs
        .iter()
        .map(|s| (&s.crate_name, &s.name, Type::Struct(s.name.clone()), s.span))
        .chain(program.enums.iter().map(|e| (&e.crate_name, &e.name, Type::Enum(e.name.clone()), e.span)));
    for (crate_name, name, ty, span) in nominal {
        if contains_itself(table, crate_name, &ty, &type_key(crate_name, name)) {
            push(
                "E_RECURSIVE_TYPE",
                name.clone(),
                crate_name,
                span,
                format!("type `{}` contains itself by value, so it has no finite size", name),
                "hold the inner value behind a container such as a box or a vector",
            );
        }
    }
    for s in &program.structs {
        let has_drop = table.info.decl(&type_key(&s.crate_name, &s.name)).is_some()
            || table.info.decl(&s.name).is_some();
        if !has_drop && s.fields.iter().any(|(_, t)| t.is_linear()) {
            push(
                "E_RESOURCE_LEAK",
                s.name.clone(),
                &s.crate_name,
                s.span,
                format!("struct `{}` holds a linear resource but declares no `drop`", s.name),
                "add a `drop` that consumes every linear field",
            );
        }
        for (_, t) in &s.fields {
            if matches!(t, Type::Slice(e) | Type::Array(e, _) if table.info.is_move_only(e)) {
                push(
                    "E_UNSUPPORTED_DROP",
                    s.name.clone(),
                    &s.crate_name,
                    s.span,
                    format!("field type `{}` puts droppable values in an array or slice", t.display()),
                    "use individual fields",
                );
            }
        }
    }
    for e in &program.enums {
        if e.variants.iter().any(|v| v.payload.as_ref().is_some_and(Type::is_linear)) {
            push(
                "E_UNSUPPORTED_DROP",
                e.name.clone(),
                &e.crate_name,
                Span::new(0, 0),
                format!("enum `{}` carries a raw linear resource as payload", e.name),
                "wrap the resource in a struct with a `drop`",
            );
        }
    }
    for r in program.resources.iter().filter(|r| r.name == crate::thread::THREAD) {
        push(
            "E_RESOURCE_DUPLICATE",
            r.name.clone(),
            &r.crate_name,
            r.span,
            "`Thread` is a builtin linear resource and cannot be declared".to_string(),
            "rename the resource",
        );
    }
    for (i, d) in program.drops.iter().enumerate() {
        let known = table.struct_decl(&d.crate_name, &d.type_name).is_some()
            || table.enum_decl(&d.crate_name, &d.type_name).is_some();
        let duplicate = program.drops[..i]
            .iter()
            .any(|o| o.type_name == d.type_name && o.crate_name == d.crate_name);
        if !known || duplicate {
            push(
                "E_UNSUPPORTED_DROP",
                format!("drop {}", d.type_name),
                &d.crate_name,
                d.span,
                if duplicate {
                    format!("duplicate `drop` for `{}`", d.type_name)
                } else {
                    format!("`drop` for unknown type `{}`", d.type_name)
                },
                "declare exactly one `drop` per struct or enum",
            );
        }
    }
}

fn generics(program: &Program, units: &[DropUnit]) -> Generics {
    let mut out = Generics::default();
    for f in program.functions.iter().filter(|f| f.mono_origin.is_some()) {
        out.instances.insert(fn_canonical_key(f), f.name.clone());
    }
    for u in units {
        let crate_name = &u.function.crate_name;
        let name = &u.type_name;
        let instance = program
            .structs
            .iter()
            .any(|s| s.mono_origin.is_some() && &s.name == name && &s.crate_name == crate_name)
            || program
                .enums
                .iter()
                .any(|e| e.mono_origin.is_some() && &e.name == name && &e.crate_name == crate_name);
        let key = fn_canonical_key(&u.function);
        if instance {
            out.instances.insert(key.clone(), name.clone());
        }
        out.drop_types.insert(key, u.key.clone());
    }
    out
}

fn check_duplicate_fns(program: &Program, diags: &mut Vec<ItemDiag>) {
    let mut seen: BTreeSet<(&str, &str)> = BTreeSet::new();
    for f in &program.functions {
        if !seen.insert((f.crate_name.as_str(), f.name.as_str())) {
            diags.push(ItemDiag {
                code: "E_DUPLICATE_FN",
                item: f.name.clone(),
                crate_name: f.crate_name.clone(),
                span: f.span,
                message: format!("duplicate function `{}` declared in program", f.name),
                hint: "rename or remove the duplicate function declaration",
            });
        }
    }
}

pub(crate) fn build(program: &Program) -> (Items, Vec<ItemDiag>) {
    let table = TypeTable::new(program);
    let mut diags = Vec::new();
    check_duplicate_fns(program, &mut diags);
    check_types(program, &table, &mut diags);
    check_ffi(program, &table, &mut diags);
    check_foreign_invariants(program, &table, &mut diags);
    let units = drop_units(program, &table, &mut diags);

    let externs: Vec<FnDecl> = program
        .extern_fns
        .iter()
        .map(|e| {
            let mut f = synthetic(
                &e.crate_name,
                e.name.clone(),
                e.params.clone(),
                e.ret_ty.clone(),
                e.effects.clone(),
                Vec::new(),
                e.span,
            );
            if !f.effects.iter().any(|x| x == "ffi") {
                f.effects.push("ffi".to_string());
            }
            f.is_pub = e.is_pub;
            f
        })
        .collect();

    let mut own = BTreeMap::new();
    let mut shadow = program.clone();
    let mut functions = Vec::new();
    let mut freeing = Vec::new();
    let all = program
        .functions
        .iter()
        .map(|f| (f, None))
        .chain(units.iter().map(|u| (&u.function, Some(&u.function.params[0]))));
    for (f, self_param) in all {
        let report = analyze(&table, f, self_param.map(|p| p.name.as_str()));
        let mut stub = f.clone();
        for (ty, span) in &report.drops {
            stub.body.push(call_stmt(drop_node_name(ty), Vec::new(), *span));
        }
        if let Some(p) = self_param {
            for m in table.members(&f.crate_name, &p.ty) {
                if let Type::Struct(n) | Type::Enum(n) = &m {
                    if table.info.needs_drop(&m) {
                        let key = table.type_key(&f.crate_name, n);
                        stub.body.push(call_stmt(drop_node_name(&key), Vec::new(), f.span));
                    }
                }
            }
        }
        let mut spawned = Vec::new();
        spawn_calls(&f.body, &mut spawned);
        stub.body.extend(spawned);
        let mut frees = stub.clone();
        for v in &report.freed_vars {
            let args = vec![Expr { kind: ExprKind::Var(v.clone()), span: f.span }];
            frees.body.push(call_stmt("mem.free".to_string(), args, f.span));
        }
        own.insert(crate::cap::fn_canonical_key(f), report);
        freeing.push(frees);
        functions.push(stub);
    }
    functions.extend(externs.iter().cloned());
    let generics = generics(program, &units);
    let mut frees_shadow = shadow.clone();
    shadow.functions = functions;
    frees_shadow.functions = freeing;
    (
        Items { units, externs, own, shadow, frees_shadow, generics },
        diags,
    )
}
