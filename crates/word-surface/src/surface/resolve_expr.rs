use std::collections::HashMap;

use word_ast::ast::*;

use super::{elem_ty, enum_name_and_args, substitute_type, CallSite, SurfaceResolver};

fn incomplete(ty: &Type) -> bool {
    match ty {
        Type::Infer => true,
        Type::Generic { args, .. } => args.iter().any(incomplete),
        Type::Array(t, _) | Type::Slice(t) | Type::NamedArray(t, _) => incomplete(t),
        _ => false,
    }
}

impl SurfaceResolver {
    pub(super) fn resolve_closure(
        &self,
        closure: &mut ClosureExpr,
        site: &CallSite,
        mut inputs: impl Iterator<Item = Option<Type>>,
        output: Option<Type>,
    ) -> Result<(), String> {
        let mut local = site.env.clone();
        for param in &closure.params {
            let input = inputs.next().flatten();
            super::bind_ty(&mut local, &param.name, param.ty.clone().or(input));
            if param.ownership == Ownership::View {
                local.views.insert(param.name.clone());
            }
        }
        let result = closure
            .result_hint
            .as_ref()
            .map(|hint| &hint.ty)
            .or(output.as_ref());
        let ret_ty = result.unwrap_or(&Type::Infer);
        match &mut closure.body {
            ClosureBody::Expr(body) => {
                self.resolve_expr(body, result, ret_ty, &local, site.bounds, site.crate_name)
            }
            ClosureBody::Block(body) => self.resolve_match_arm_body(
                body,
                &mut local,
                site.bounds,
                result,
                ret_ty,
                site.crate_name,
            ),
        }
    }

    pub(super) fn vec_accessor(
        &self,
        ty: Option<&Type>,
        method: &str,
        caller: &str,
        span: Span,
    ) -> Result<Option<String>, String> {
        let Some(name) = ty.and_then(super::nominal_type_name) else {
            return Ok(None);
        };
        let Some(decl) = self.structs.get(name) else {
            return Ok(None);
        };
        if decl.collection_kind() != Some(CollectionKind::Vector) {
            return Ok(None);
        }
        let callee = self.lookup_impl_method(ty, method, caller, span)?;
        Ok(callee.filter(|callee| {
            self.fn_sigs.get(callee).is_some_and(|sig| {
                sig.crate_name == decl.crate_name
                    && sig.is_pub
                    && !sig.is_proof
                    && sig.param_tys.len() == if method == "set" { 3 } else { 2 }
                    && sig.param_tys.get(1) == Some(&Type::I64)
                    && sig.param_tys.first().and_then(super::nominal_type_name) == Some(name)
            })
        }))
    }

    pub(super) fn needs_index_borrow(&self, expr: &Expr, site: &CallSite) -> bool {
        if !matches!(expr.kind, ExprKind::Index(..)) || site.env.proof {
            return false;
        }
        self.infer_expr_ty(expr, site.env).is_some_and(|ty| {
            if let Type::TypeParam(tp) = &ty {
                return !site
                    .bounds
                    .get(tp)
                    .into_iter()
                    .flatten()
                    .filter_map(Bound::interface)
                    .any(|b| b.iface == "Copy");
            }
            self.drops.is_move_only(&ty)
        })
    }

    pub(super) fn valid_element_view(&self, owner: &Type, callee: &str, mode: Ownership) -> bool {
        let sig = &self.fn_sigs[callee];
        if sig.ret_mode != mode
            || sig.param_modes.first() != Some(&mode)
            || sig.param_tys.len() != 2
            || sig.param_tys[1] != Type::I64
            || sig.is_proof
        {
            return false;
        }
        let model = self.collection_type(owner, CollectionKind::Vector);
        if let Some(element) = SpecRead::Sequence.result(model) {
            let subst = self.callee_param_subst(callee, Some(owner), &[]);
            return substitute_type(&sig.ret_ty, &subst) == element;
        }
        true
    }

    pub(super) fn resolve_receiver(
        &self,
        expr: &mut Expr,
        mode: Ownership,
        site: &CallSite,
    ) -> Result<(), String> {
        let &CallSite {
            fn_ret_ty,
            env,
            bounds,
            crate_name,
            ..
        } = site;
        if !env.proof && matches!(mode, Ownership::View | Ownership::Inout) {
            if let ExprKind::Index(base, index) = &mut expr.kind {
                let method = if mode == Ownership::Inout {
                    "at_mut"
                } else {
                    "at"
                };
                let ty = self.infer_expr_ty(base, env);
                if let Some(callee) = self
                    .vec_accessor(ty.as_ref(), method, crate_name, expr.span)?
                    .filter(|name| {
                        ty.as_ref()
                            .is_some_and(|owner| self.valid_element_view(owner, name, mode))
                    })
                {
                    if mode == Ownership::View {
                        env.read_index(base)?;
                    }
                    self.resolve_receiver(base, mode, site)?;
                    self.resolve_expr(index, Some(&Type::I64), fn_ret_ty, env, bounds, crate_name)?;
                    expr.kind = ExprKind::Call {
                        callee,
                        args: vec![super::take_expr(base), super::take_expr(index)],
                        type_args: Vec::new(),
                    };
                    return Ok(());
                }
            }
        }
        self.resolve_expr(expr, None, fn_ret_ty, env, bounds, crate_name)
    }

    fn infer_empty_option(
        &self,
        subject: &mut Expr,
        fallback: &[MatchArm],
        expected: Option<&Type>,
        env: &super::LocalTypes,
    ) {
        let ExprKind::EnumVariant {
            enum_name,
            variant,
            type_args,
            ..
        } = &mut subject.kind
        else {
            return;
        };
        if variant == "None"
            && super::strip_qualifier(enum_name) == "Option"
            && type_args.is_empty()
        {
            type_args.extend(
                expected
                    .cloned()
                    .or_else(|| self.infer_arms_ty(None, fallback, env)),
            );
        }
    }

    pub(super) fn resolve_expr(
        &self,
        expr: &mut Expr,
        expected: Option<&Type>,
        fn_ret_ty: &Type,
        env: &super::LocalTypes,
        bounds: &HashMap<String, Vec<Bound>>,
        crate_name: &str,
    ) -> Result<(), String> {
        let span = expr.span;
        let site = CallSite {
            fn_ret_ty,
            env,
            bounds,
            crate_name,
            span,
        };
        if let ExprKind::Var(name) = &expr.kind {
            env.use_alias(name)?;
        }
        if let ExprKind::Var(name) | ExprKind::Call { callee: name, .. } = &expr.kind {
            if env.forbidden.contains(name) {
                return Err(super::stored::error(
                    span,
                    "E_CLOSURE_ESCAPE: stored literal captures a local",
                ));
            }
        }
        match &mut expr.kind {
            ExprKind::Quantifier {
                binder,
                lower,
                upper,
                body,
                ..
            } => {
                for bound in [lower, upper] {
                    self.resolve_expr(bound, Some(&Type::I64), fn_ret_ty, env, bounds, crate_name)?;
                }
                let mut scope = env.clone();
                super::bind_ty(&mut scope, binder, Some(Type::I64));
                self.resolve_expr(
                    body,
                    Some(&Type::Bool),
                    fn_ret_ty,
                    &scope,
                    bounds,
                    crate_name,
                )?;
            }
            ExprKind::Closure(closure) => {
                if let Some(ty) = expected.filter(|t| t.is_stored_fn()) {
                    expr.kind = self.store_literal(closure, ty, &site)?;
                } else {
                    self.resolve_closure(closure, &site, std::iter::empty(), None)?
                }
            }
            ExprKind::MethodCall {
                receiver,
                method,
                args,
                type_args,
            } => {
                expr.kind =
                    self.resolve_method_call(receiver, method, args, type_args, expected, &site)?;
            }
            ExprKind::Call {
                callee,
                args,
                type_args,
            } => {
                if let Some(ty) = super::known_ty(env, callee).filter(|ty| ty.is_stored_fn()) {
                    let target = Expr {
                        kind: ExprKind::Var(callee.clone()),
                        span,
                    };
                    expr.kind = self.invoke_stored(target, ty, args, type_args, &site)?;
                    return Ok(());
                }
                let receiver =
                    super::receiver_or_intrinsic(callee).filter(|(name, _)| env.contains_key(name));
                let receiver = match receiver {
                    Some((name, method)) if !matches!(name, "bits" | "math" | "time") => {
                        let ty = super::known_ty(env, name);
                        let field = ty.and_then(|t| self.lookup_field_ty(t, method));
                        (field.is_some_and(|t| t.is_stored_fn())
                            || self
                                .lookup_impl_method(ty, method, crate_name, span)?
                                .is_some())
                        .then_some((name, method))
                    }
                    other => other,
                };
                if let Some((name, method)) = receiver {
                    let mut receiver = Box::new(Expr {
                        kind: ExprKind::Var(name.into()),
                        span,
                    });
                    expr.kind = self.resolve_method_call(
                        &mut receiver,
                        method,
                        args,
                        type_args,
                        expected,
                        &site,
                    )?;
                    return Ok(());
                }
                let proof = (!env.proof
                    && !env.contains_key(callee)
                    && (callee == "assert"
                        || self.fn_sigs.get(callee).is_some_and(|sig| sig.is_proof)))
                .then(|| env.in_proof());
                let call = CallSite {
                    env: proof.as_ref().unwrap_or(env),
                    ..site
                };
                self.resolve_call(callee, args, type_args, expected, &call)?;
                if matches!(callee.as_str(), "io.print" | "io.println" | "io.write") {
                    self.lower_print_string(args, env);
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
                    let p_exp = self.variant_payload_ty(
                        enum_name,
                        variant,
                        type_args,
                        expected,
                        Some((p, env)),
                    );
                    self.resolve_expr(p, p_exp.as_ref(), fn_ret_ty, env, bounds, crate_name)?;
                    if let Some(Type::Generic { name, .. }) = &p_exp {
                        if let Some(n) = tuple_arity(name) {
                            super::resolve_stmt::require_tuple(
                                self.infer_expr_ty(p, env).as_ref(),
                                n,
                                p.span,
                            )?;
                        }
                    }
                }
            }
            ExprKind::BinOp(_, _, _) => {
                let mut stack: Vec<&mut Expr> = vec![expr];
                let mut has_string_op = false;
                while let Some(cur) = stack.pop() {
                    if !matches!(&cur.kind, ExprKind::BinOp(_, _, _)) {
                        if matches!(cur.kind, ExprKind::Index(..))
                            && self.string_type(cur, env).is_some()
                        {
                            self.resolve_receiver(cur, Ownership::View, &site)?;
                        } else {
                            self.resolve_expr(cur, None, fn_ret_ty, env, bounds, crate_name)?;
                        }
                        continue;
                    }
                    has_string_op |= matches!(
                        cur.kind,
                        ExprKind::BinOp(BinOp::Add | BinOp::Eq | BinOp::Ne, _, _)
                    );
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
                                self.resolve_expr(
                                    l,
                                    r_ty.as_ref(),
                                    fn_ret_ty,
                                    env,
                                    bounds,
                                    crate_name,
                                )?;
                                continue;
                            } else if r_ctx && !l_ctx {
                                self.resolve_expr(l, None, fn_ret_ty, env, bounds, crate_name)?;
                                let l_ty = self.infer_expr_ty(l, env);
                                self.resolve_expr(
                                    r,
                                    l_ty.as_ref(),
                                    fn_ret_ty,
                                    env,
                                    bounds,
                                    crate_name,
                                )?;
                                continue;
                            }
                        }
                        stack.push(r.as_mut());
                        stack.push(l.as_mut());
                    }
                }
                if has_string_op {
                    self.lower_string_ops(expr, env);
                }
            }
            ExprKind::Index(l, r) => {
                if !env.proof {
                    env.read_index(l)?;
                }
                self.resolve_receiver(l, Ownership::View, &site)?;
                self.resolve_expr(r, None, fn_ret_ty, env, bounds, crate_name)?;
                let ty = self.infer_expr_ty(l, env);
                let get = if env.proof {
                    match ty.as_ref() {
                        Some(Type::Generic { name, args }) if name == "Seq" && args.len() == 1 => {
                            Some(SpecRead::Sequence.name().into())
                        }
                        Some(owner)
                            if self
                                .collection_type(owner, CollectionKind::Vector)
                                .is_some() =>
                        {
                            Some(SpecRead::LEGACY_SEQUENCE.into())
                        }
                        _ => None,
                    }
                } else if let Some(index) =
                    self.vec_accessor(ty.as_ref(), "index", crate_name, span)?
                {
                    Some(index)
                } else {
                    self.vec_accessor(ty.as_ref(), "get", crate_name, span)?
                };
                if let Some(callee) = get {
                    expr.kind = ExprKind::Call {
                        callee,
                        args: vec![super::take_expr(l), super::take_expr(r)],
                        type_args: Vec::new(),
                    };
                }
            }
            ExprKind::FieldAccess(inner, _) => {
                self.resolve_receiver(inner, Ownership::View, &site)?;
            }
            ExprKind::UnOp(_, inner) | ExprKind::Cast(inner, _) => {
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
                if let Some(n) = tuple_arity(name) {
                    super::resolve_stmt::require_tuple(expected, n, span)?;
                    let context = match expected {
                        Some(Type::Generic { name: target, args })
                            if target == name && args.len() == n =>
                        {
                            args.as_slice()
                        }
                        _ => &[],
                    };
                    if type_args.is_empty() && !context.iter().any(incomplete) {
                        type_args.extend_from_slice(context);
                    }
                    for (i, (_, value)) in fields.iter_mut().enumerate() {
                        let target = type_args
                            .get(i)
                            .or_else(|| context.get(i))
                            .filter(|t| **t != Type::Infer);
                        self.resolve_expr(value, target, fn_ret_ty, env, bounds, crate_name)?;
                    }
                    return Ok(());
                }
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
            | ExprKind::SpecInt(_)
            | ExprKind::RefSubject(_)
            | ExprKind::Float(_)
            | ExprKind::Bool(_)
            | ExprKind::Str(_)
            | ExprKind::Unit
            | ExprKind::NewResource { .. } => {}
            ExprKind::Var(name) => {
                if !env.contains_key(name) {
                    if let Some(item) = self.fn_sigs.get(name) {
                        expr.kind = self.store_item(name, item, expected, &site)?;
                    }
                }
            }
            ExprKind::Try(inner) => {
                let target = match fn_ret_ty {
                    Type::Generic { name, args }
                        if super::strip_qualifier(name) == "Result"
                            && args.len() == 2
                            && matches!(
                                inner.kind,
                                ExprKind::MethodCall { .. } | ExprKind::Call { .. }
                            ) =>
                    {
                        Some(Type::Generic {
                            name: name.clone(),
                            args: vec![expected.cloned().unwrap_or(Type::Infer), args[1].clone()],
                        })
                    }
                    _ => None,
                };
                self.resolve_expr(inner, target.as_ref(), fn_ret_ty, env, bounds, crate_name)?;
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
                let coalesce = arms
                    .first()
                    .and_then(|arm| arm.binding.as_deref())
                    .is_some_and(|name| name.starts_with("__coalesce_"));
                if coalesce {
                    self.infer_empty_option(scrutinee, &arms[1..], expected, env);
                }
                self.resolve_expr(scrutinee, None, fn_ret_ty, env, bounds, crate_name)?;
                let scr_ty = self.resolve_patterns(scrutinee, arms, env, true)?;
                let expected = match &scr_ty {
                    Some(Type::Generic { name, args })
                        if coalesce
                            && super::strip_qualifier(name) == "Option"
                            && args.len() == 1 =>
                    {
                        args.first()
                    }
                    _ if coalesce => {
                        return Err(format!(
                            "line {}:{}: E_TYPE_MISMATCH: left operand of `??` must be Option<T>",
                            span.line, span.col
                        ))
                    }
                    _ => expected,
                };
                for arm in arms {
                    if let Some(pat) = &mut arm.pattern {
                        self.resolve_expr(
                            pat,
                            scr_ty.as_ref(),
                            fn_ret_ty,
                            env,
                            bounds,
                            crate_name,
                        )?;
                    }
                    let mut arm_env = env.clone();
                    self.resolve_arm_binding(&mut arm_env, arm, scrutinee, scr_ty.as_ref())?;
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
        if let Some(calls) = &self.static_calls {
            calls.expand(self, expr, &site)?;
        }
        Ok(())
    }
}
