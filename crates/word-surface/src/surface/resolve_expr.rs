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
                self.resolve_closure(closure, &site, std::iter::empty(), None)?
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
                if let Some((name, method)) =
                    super::receiver_or_intrinsic(callee).filter(|(name, _)| env.contains_key(name))
                {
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
                let mut has_add = false;
                while let Some(cur) = stack.pop() {
                    if !matches!(&cur.kind, ExprKind::BinOp(_, _, _)) {
                        self.resolve_expr(cur, None, fn_ret_ty, env, bounds, crate_name)?;
                        continue;
                    }
                    has_add |= matches!(cur.kind, ExprKind::BinOp(BinOp::Add, _, _));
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
                if has_add {
                    self.lower_string_adds(expr, env);
                }
            }
            ExprKind::Index(l, r) => {
                self.resolve_expr(l, None, fn_ret_ty, env, bounds, crate_name)?;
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
            | ExprKind::Var(_)
            | ExprKind::NewResource { .. } => {}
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
                self.resolve_expr(scrutinee, None, fn_ret_ty, env, bounds, crate_name)?;
                let scr_ty = self.infer_expr_ty(scrutinee, env);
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
                    self.resolve_arm_binding(&mut arm_env, arm, scr_ty.as_ref())?;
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
