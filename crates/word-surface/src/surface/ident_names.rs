use std::collections::HashSet;

use word_ast::ast::*;

fn collect_ident_names_type(ty: &Type, out: &mut HashSet<String>) {
    match ty {
        Type::Array(elem, _) | Type::Slice(elem) => collect_ident_names_type(elem, out),
        Type::NamedArray(elem, len) => {
            collect_ident_names_type(elem, out);
            out.insert(len.clone());
        }
        Type::Struct(name) | Type::Enum(name) | Type::TypeParam(name) => {
            out.insert(name.clone());
        }
        Type::Resource { name, state } => {
            out.insert(name.clone());
            out.insert(state.clone());
        }
        Type::Generic { name, args } => {
            out.insert(name.clone());
            collect_ident_names_types(args, out);
        }
        Type::I64
        | Type::U8
        | Type::I8
        | Type::I16
        | Type::I32
        | Type::U16
        | Type::U32
        | Type::U64
        | Type::Usize
        | Type::F32
        | Type::F64
        | Type::Bool
        | Type::Unit
        | Type::Infer => {}
    }
}

fn collect_ident_names_types(tys: &[Type], out: &mut HashSet<String>) {
    for ty in tys {
        collect_ident_names_type(ty, out);
    }
}

fn collect_ident_names_exprs<'e>(
    exprs: impl IntoIterator<Item = &'e Expr>,
    out: &mut HashSet<String>,
) {
    for e in exprs {
        collect_ident_names_expr(e, out);
    }
}

fn collect_ident_names_arms(arms: &[MatchArm], out: &mut HashSet<String>) {
    for MatchArm {
        origin: _,
        inout: _,
        pattern,
        binding,
        body,
    } in arms
    {
        out.extend(binding.iter().cloned());
        collect_ident_names_exprs(pattern, out);
        collect_ident_names_stmts(body, out);
    }
}

pub(super) fn collect_ident_names_expr(e: &Expr, out: &mut HashSet<String>) {
    match &e.kind {
        ExprKind::Closure(closure) => {
            for param in &closure.params {
                out.insert(param.name.clone());
                if let Some(ty) = &param.ty {
                    collect_ident_names_type(ty, out);
                }
            }
            if let Some(result) = &closure.result_hint {
                collect_ident_names_type(&result.ty, out);
            }
            match &closure.body {
                ClosureBody::Expr(body) => collect_ident_names_expr(body, out),
                ClosureBody::Block(body) => collect_ident_names_stmts(body, out),
            }
        }
        ExprKind::Var(n) => {
            out.insert(n.clone());
        }
        ExprKind::BinOp(_, _, _) => {
            let mut cur = e;
            while let ExprKind::BinOp(_, l, r) = &cur.kind {
                collect_ident_names_expr(r, out);
                cur = l;
            }
            collect_ident_names_expr(cur, out);
        }
        ExprKind::Quantifier {
            binder,
            lower,
            upper,
            body,
            ..
        } => {
            out.insert(binder.clone());
            for term in [lower, upper, body] {
                collect_ident_names_expr(term, out);
            }
        }
        ExprKind::Index(l, r) => {
            collect_ident_names_expr(l, out);
            collect_ident_names_expr(r, out);
        }
        ExprKind::UnOp(_, x) | ExprKind::ArrayRepeat(x, _) | ExprKind::Try(x) => {
            collect_ident_names_expr(x, out)
        }
        ExprKind::Cast(x, ty) => {
            collect_ident_names_expr(x, out);
            collect_ident_names_type(ty, out);
        }
        ExprKind::FieldAccess(x, name) | ExprKind::ArrayRepeatConst(x, name) => {
            collect_ident_names_expr(x, out);
            out.insert(name.clone());
        }
        ExprKind::ArrayLit(elems) => collect_ident_names_exprs(elems, out),
        ExprKind::Call {
            callee,
            args,
            type_args,
        } => {
            out.insert(callee.clone());
            collect_ident_names_exprs(args, out);
            collect_ident_names_types(type_args, out);
        }
        ExprKind::MethodCall {
            receiver,
            method,
            args,
            type_args,
        } => {
            collect_ident_names_expr(receiver, out);
            out.insert(method.clone());
            collect_ident_names_exprs(args, out);
            collect_ident_names_types(type_args, out);
        }
        ExprKind::StructLit {
            name,
            fields,
            type_args,
        } => {
            out.insert(name.clone());
            for (field, value) in fields {
                out.insert(field.clone());
                collect_ident_names_expr(value, out);
            }
            collect_ident_names_types(type_args, out);
        }
        ExprKind::EnumVariant {
            enum_name,
            variant,
            payload,
            type_args,
        } => {
            out.insert(enum_name.clone());
            out.insert(variant.clone());
            collect_ident_names_exprs(payload.as_deref(), out);
            collect_ident_names_types(type_args, out);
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
            collect_ident_names_arms(arms, out);
        }
        ExprKind::NewResource { name, state } => {
            out.insert(name.clone());
            out.insert(state.clone());
        }
        ExprKind::Int(_)
        | ExprKind::SpecInt(_)
        | ExprKind::RefSubject(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Str(_)
        | ExprKind::Unit => {}
    }
}

fn collect_ident_names_stmts(stmts: &[Stmt], out: &mut HashSet<String>) {
    for s in stmts {
        match &s.kind {
            StmtKind::GhostLet {
                name, ty, value, ..
            } => {
                out.insert(name.clone());
                collect_ident_names_type(ty, out);
                collect_ident_names_expr(value, out);
            }
            StmtKind::Let {
                name,
                ownership: _,
                ty,
                refinement,
                value,
            } => {
                out.insert(name.clone());
                collect_ident_names_type(ty, out);
                collect_ident_names_exprs(refinement, out);
                collect_ident_names_expr(value, out);
            }
            StmtKind::LetMatch {
                name,
                ownership: _,
                ty,
                refinement,
                scrutinee,
                arms,
            } => {
                out.insert(name.clone());
                collect_ident_names_type(ty, out);
                collect_ident_names_exprs(refinement, out);
                collect_ident_names_expr(scrutinee, out);
                collect_ident_names_arms(arms, out);
            }
            StmtKind::Assign { name, value } => {
                out.insert(name.clone());
                collect_ident_names_expr(value, out);
            }
            StmtKind::FieldAssign {
                target,
                fields,
                value,
            } => {
                out.insert(target.clone());
                out.extend(fields.iter().cloned());
                collect_ident_names_expr(value, out);
            }
            StmtKind::PlaceAssign { target, value } => {
                collect_ident_names_expr(target, out);
                collect_ident_names_expr(value, out);
            }
            StmtKind::IndexAssign {
                array,
                fields,
                index,
                value,
            } => {
                out.insert(array.clone());
                out.extend(fields.iter().cloned());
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
                collect_ident_names_arms(arms, out);
            }
            StmtKind::While {
                test_prefix,
                cond,
                invariants,
                decreases,
                body,
            } => {
                collect_ident_names_stmts(test_prefix, out);
                collect_ident_names_expr(cond, out);
                collect_ident_names_exprs(invariants, out);
                collect_ident_names_exprs(decreases, out);
                collect_ident_names_stmts(body, out);
            }
            StmtKind::Return(e) | StmtKind::Expr(e) => collect_ident_names_expr(e, out),
            StmtKind::Transition { var, new_state } => {
                out.insert(var.clone());
                out.insert(new_state.clone());
            }
            StmtKind::Consume { var } => {
                out.insert(var.clone());
            }
            StmtKind::Break | StmtKind::Continue => {}
        }
    }
}

fn collect_ident_names_bounds(bounds: &[(String, Vec<Bound>)], out: &mut HashSet<String>) {
    for (param, list) in bounds {
        out.insert(param.clone());
        for bound in list {
            match bound {
                Bound::Interface(b) => {
                    out.insert(b.iface.clone());
                    collect_ident_names_types(&b.args, out);
                }
                Bound::Callable(b) => {
                    for param in &b.inputs {
                        collect_ident_names_type(&param.ty, out);
                    }
                    collect_ident_names_type(&b.result.ty, out);
                }
            }
        }
    }
}

fn collect_ident_names_params(params: &[Param], out: &mut HashSet<String>) {
    for Param {
        name,
        ownership: _,
        ty,
        refinement,
        span: _,
    } in params
    {
        out.insert(name.clone());
        collect_ident_names_type(ty, out);
        collect_ident_names_exprs(refinement, out);
    }
}

pub(super) fn collect_ident_names_fn(f: &FnDecl, out: &mut HashSet<String>) {
    let FnDecl {
        is_lemma: _,
        is_ghost: _,
        is_pub: _,
        crate_name: _,
        name,
        params,
        ret_ty,
        ret_ownership: _,
        ret_refinement,
        effects: _,
        requires,
        ensures,
        decreases,
        body,
        type_params,
        type_bounds,
        mono_origin: _,
        method_of: _,
        method_name: _,
        is_extern_c: _,
        span: _,
    } = f;
    out.insert(name.clone());
    collect_ident_names_params(params, out);
    collect_ident_names_type(ret_ty, out);
    collect_ident_names_exprs(ret_refinement, out);
    collect_ident_names_exprs(requires, out);
    collect_ident_names_exprs(ensures, out);
    collect_ident_names_exprs(decreases, out);
    collect_ident_names_stmts(body, out);
    out.extend(type_params.iter().cloned());
    collect_ident_names_bounds(type_bounds, out);
}

pub(super) fn collect_ident_names_drop(d: &DropDecl, out: &mut HashSet<String>) {
    let DropDecl {
        crate_name: _,
        type_name,
        type_params,
        self_name,
        effects: _,
        body,
        mono_origin: _,
        span: _,
    } = d;
    out.insert(type_name.clone());
    out.extend(type_params.iter().cloned());
    out.insert(self_name.clone());
    collect_ident_names_stmts(body, out);
}

pub(super) fn collect_ident_names_items(program: &Program) -> HashSet<String> {
    let mut names = HashSet::new();
    let out = &mut names;
    let Program {
        imports,
        uses,
        consts,
        resources,
        structs,
        enums,
        type_aliases,
        ifaces,
        iface_impls,
        functions,
        dispatch_tables: _,
        drops,
        extern_fns,
    } = program;
    out.extend(imports.iter().cloned());
    for UseDecl {
        crate_name,
        symbols,
        span: _,
    } in uses
    {
        out.insert(crate_name.clone());
        out.extend(symbols.iter().cloned());
    }
    for ConstDecl {
        is_pub: _,
        crate_name: _,
        name,
        ty,
        value,
        span: _,
    } in consts
    {
        out.insert(name.clone());
        collect_ident_names_type(ty, out);
        collect_ident_names_expr(value, out);
    }
    for ResourceDecl {
        is_pub: _,
        crate_name: _,
        name,
        states,
        span: _,
    } in resources
    {
        out.insert(name.clone());
        out.extend(states.iter().cloned());
    }
    for StructDecl {
        view_fields: _,
        is_pub: _,
        crate_name: _,
        name,
        fields,
        defaults,
        field_ranges,
        is_opaque: _,
        models,
        invariants,
        type_params,
        mono_origin: _,
        instance_args: _,
        span: _,
    } in structs
    {
        out.insert(name.clone());
        for (field, ty) in fields {
            out.insert(field.clone());
            collect_ident_names_type(ty, out);
        }
        collect_ident_names_exprs(defaults.iter().chain(field_ranges).flatten(), out);
        for ModelField {
            is_key: _,
            is_ghost: _,
            name,
            ty,
            expr,
            span: _,
        } in models
        {
            out.insert(name.clone());
            collect_ident_names_type(ty, out);
            collect_ident_names_expr(expr, out);
        }
        collect_ident_names_exprs(invariants, out);
        out.extend(type_params.iter().cloned());
    }
    for EnumDecl {
        is_pub: _,
        crate_name: _,
        name,
        variants,
        type_params,
        mono_origin: _,
        span: _,
    } in enums
    {
        out.insert(name.clone());
        for EnumVariantDecl {
            name,
            discriminant: _,
            payload,
        } in variants
        {
            out.insert(name.clone());
            if let Some(ty) = payload {
                collect_ident_names_type(ty, out);
            }
        }
        out.extend(type_params.iter().cloned());
    }
    for TypeAlias {
        is_pub: _,
        crate_name: _,
        name,
        base,
        refinement,
        span: _,
    } in type_aliases
    {
        out.insert(name.clone());
        collect_ident_names_type(base, out);
        collect_ident_names_exprs(refinement, out);
    }
    for IfaceDecl {
        is_pub: _,
        crate_name: _,
        name,
        type_params,
        methods,
        span: _,
    } in ifaces
    {
        out.insert(name.clone());
        out.extend(type_params.iter().cloned());
        for IfaceMethodDecl {
            name,
            params,
            ret_ty,
            ret_ownership: _,
            ret_refinement,
            effects: _,
            requires,
            ensures,
            decreases,
            span: _,
        } in methods
        {
            out.insert(name.clone());
            collect_ident_names_params(params, out);
            collect_ident_names_type(ret_ty, out);
            collect_ident_names_exprs(ret_refinement, out);
            collect_ident_names_exprs(requires, out);
            collect_ident_names_exprs(ensures, out);
            collect_ident_names_exprs(decreases, out);
        }
    }
    for IfaceImplDecl {
        crate_name: _,
        type_params,
        type_bounds,
        iface_name,
        iface_args,
        target_ty,
        target_base,
        target_move_only: _,
        method_fns,
        span: _,
    } in iface_impls
    {
        out.extend(type_params.iter().cloned());
        collect_ident_names_bounds(type_bounds, out);
        out.insert(iface_name.clone());
        collect_ident_names_types(iface_args, out);
        collect_ident_names_type(target_ty, out);
        out.insert(target_base.clone());
        for (method, fname) in method_fns {
            out.insert(method.clone());
            out.insert(fname.clone());
        }
    }
    out.extend(functions.iter().map(|f| f.name.clone()));
    out.extend(drops.iter().map(|d| d.type_name.clone()));
    for ExternFnDecl {
        is_pub: _,
        crate_name: _,
        name,
        params,
        ret_ty,
        requires,
        ensures,
        effects: _,
        span: _,
    } in extern_fns
    {
        out.insert(name.clone());
        collect_ident_names_params(params, out);
        collect_ident_names_type(ret_ty, out);
        collect_ident_names_exprs(requires, out);
        collect_ident_names_exprs(ensures, out);
    }
    names
}
