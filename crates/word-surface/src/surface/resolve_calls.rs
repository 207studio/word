use std::collections::HashMap;

use word_ast::ast::*;

use super::{substitute_type, unify_type_params, CallSite, FnSigInfo, SurfaceResolver};

pub(super) fn unique_callable(bounds: &[Bound]) -> Option<&CallableBound> {
    let mut callbacks = bounds.iter().filter_map(Bound::callable);
    let callback = callbacks.next()?;
    callbacks.next().is_none().then_some(callback)
}

impl FnSigInfo {
    pub(super) fn callback(&self, ty: &Type) -> Option<&CallableBound> {
        let Type::TypeParam(tp) = ty else { return None };
        let (_, bounds) = self.type_bounds.iter().find(|(name, _)| name == tp)?;
        unique_callable(bounds)
    }
}

fn tuple_argument(arg: &Expr) -> bool {
    matches!(&arg.kind, ExprKind::StructLit {name,..} if tuple_arity(name).is_some())
}

impl SurfaceResolver {
    fn lower_function_items(
        &self,
        sig: &FnSigInfo,
        args: &mut [Expr],
        site: &CallSite,
    ) -> Result<(), String> {
        for (ty, arg) in sig.param_tys.iter().zip(args) {
            let ExprKind::Var(name) = &arg.kind else {
                continue;
            };
            let Some(bound) = sig.callback(ty) else {
                continue;
            };
            let local;
            let item = if site.env.contains_key(name) {
                if matches!(ty, Type::TypeParam(tp) if tp.starts_with("$callback")) {
                    continue;
                }
                let Some(signature) =
                    super::known_ty(site.env, name).and_then(Type::stored_signature)
                else {
                    continue;
                };
                local = FnSigInfo {
                    is_proof: false,
                    constrained: false,
                    effects: signature.allowed_effects,
                    type_params: Vec::new(),
                    type_bounds: Vec::new(),
                    param_tys: signature.inputs.iter().map(|p| p.ty.clone()).collect(),
                    param_modes: signature.inputs.iter().map(|p| p.ownership).collect(),
                    ret_mode: Ownership::Copy,
                    ret_ty: signature.result.ty,
                    crate_name: site.crate_name.into(),
                    is_pub: false,
                };
                &local
            } else if let Some(item) = self.fn_sigs.get(name) {
                item
            } else {
                continue;
            };
            let span = arg.span;
            let error = |reason: &str| {
                format!(
                    "line {}:{}: {reason} for function item `{name}` [file_id={}]",
                    span.line, span.col, span.file_id
                )
            };
            if item.is_proof {
                return Err(error("E_PROOF_PURITY: runtime callback required"));
            }
            if item.crate_name != site.crate_name && !item.is_pub {
                return Err(error("E_PRIVATE_ACCESS: private access denied"));
            }
            if item.param_tys.len() != bound.inputs.len() {
                return Err(error("E_CLOSURE_ARITY: incompatible number of parameters"));
            }
            if item.ret_mode != Ownership::Copy {
                return Err(error("E_CLOSURE_MODE: borrowed result"));
            }
            let hint = |ty: &Type| (!super::ty_has_type_param(ty)).then(|| ty.clone());
            let mut params = Vec::with_capacity(bound.inputs.len());
            let mut values = Vec::with_capacity(bound.inputs.len());
            for (i, input) in bound.inputs.iter().enumerate() {
                let mode = item.param_modes[i];
                if mode != input.ownership
                    && !(mode == Ownership::Copy
                        && input.ownership == Ownership::View
                        && !site.env.contains_key(name))
                {
                    return Err(error("E_CLOSURE_MODE: incompatible parameter ownership"));
                }
                let param = format!("$item_arg_{i}");
                values.push(Expr {
                    kind: ExprKind::Var(param.clone()),
                    span,
                });
                params.push(ClosureParam {
                    name: param,
                    ty: hint(&item.param_tys[i]),
                    ownership: input.ownership,
                    refinement: None,
                    origin: span,
                });
            }
            arg.kind = ExprKind::Closure(Box::new(ClosureExpr {
                lexical_path: Vec::new(),
                move_kw: false,
                params,
                result_hint: hint(&item.ret_ty).map(|ty| CallableResult {
                    ty,
                    refinement: None,
                }),
                body: ClosureBody::Expr(Expr {
                    kind: ExprKind::Call {
                        callee: name.clone(),
                        args: values,
                        type_args: Vec::new(),
                    },
                    span,
                }),
                origin: span,
            }));
        }
        Ok(())
    }

    pub(super) fn infer_argument_params(
        &self,
        param: &Type,
        value: &Expr,
        env: &super::LocalTypes,
        subst: &mut HashMap<String, Type>,
    ) {
        if let (
            Type::Generic { name, args },
            ExprKind::StructLit {
                name: literal,
                fields,
                ..
            },
        ) = (param, &value.kind)
        {
            if name == literal && tuple_arity(name) == Some(fields.len()) {
                for (ty, (_, field)) in args.iter().zip(fields) {
                    self.infer_argument_params(ty, field, env, subst);
                }
                return;
            }
        }
        if let Some(actual) = self.infer_expr_ty(value, env) {
            unify_type_params(param, &actual, subst);
        }
    }

    fn infer_call_params(
        &self,
        sig: &FnSigInfo,
        args: &[Expr],
        expected: Option<&Type>,
        env: &super::LocalTypes,
        subst: &mut HashMap<String, Type>,
    ) {
        if let Some(expected) = expected {
            unify_type_params(&sig.ret_ty, expected, subst);
        }
        for (ty, arg) in sig.param_tys.iter().zip(args) {
            self.infer_argument_params(ty, arg, env, subst);
        }
        if !sig.type_bounds.is_empty() {
            self.infer_callback_args(sig, args, env, subst);
        }
    }

    pub(super) fn infer_callback_args(
        &self,
        sig: &FnSigInfo,
        args: &[Expr],
        env: &super::LocalTypes,
        subst: &mut HashMap<String, Type>,
    ) {
        loop {
            let before = subst.len();
            for (param, arg) in sig.param_tys.iter().zip(args) {
                let Some(bound) = sig.callback(param) else {
                    continue;
                };
                let result = match &arg.kind {
                    ExprKind::Closure(c) => {
                        for (p, input) in c.params.iter().zip(&bound.inputs) {
                            if let Some(hint) = &p.ty {
                                unify_type_params(&input.ty, hint, subst);
                            }
                        }
                        let inputs = bound.inputs.iter().map(|i| {
                            self.sanitize_expected_for_callee(
                                substitute_type(&i.ty, subst),
                                &sig.type_params,
                                subst,
                            )
                        });
                        self.closure_result(c, env, inputs)
                    }
                    ExprKind::Var(name) => match env.get(name) {
                        Some(super::LocalType::Callback { result, .. }) => result.clone(),
                        _ => None,
                    },
                    _ => None,
                };
                if let Some(actual) = result {
                    unify_type_params(&bound.result.ty, &actual, subst);
                }
            }
            if subst.len() == before {
                break;
            }
        }
    }

    fn resolve_argument(
        &self,
        arg: &mut Expr,
        sig: Option<&FnSigInfo>,
        index: usize,
        subst: &HashMap<String, Type>,
        site: &CallSite,
    ) -> Result<(), String> {
        let param = sig.and_then(|s| s.param_tys.get(index));
        let project = |ty: &Type| {
            self.sanitize_expected_for_callee(
                substitute_type(ty, subst),
                sig.map_or(&[][..], |s| &s.type_params),
                subst,
            )
        };
        if let (ExprKind::Closure(c), Some(param), Some(sig)) = (&mut arg.kind, param, sig) {
            if let Some(callback) = sig.callback(param) {
                let inputs = callback.inputs.iter().map(|p| project(&p.ty));
                return self.resolve_closure(c, site, inputs, project(&callback.result.ty));
            }
        }
        if sig.and_then(|s| s.param_modes.get(index)) == Some(&Ownership::View)
            && self.needs_index_borrow(arg, site)
        {
            return self.resolve_receiver(arg, Ownership::View, site);
        }
        let expected = param.and_then(project);
        self.resolve_expr(
            arg,
            expected.as_ref(),
            site.fn_ret_ty,
            site.env,
            site.bounds,
            site.crate_name,
        )
    }

    fn iteration_method(
        &self,
        owner: Option<&Type>,
        methods: &[&'static str],
        crate_name: &str,
        span: Span,
    ) -> Result<Option<&'static str>, String> {
        let Some(owner) = owner else { return Ok(None) };
        for &method in methods {
            if let Some(callee) = self.lookup_impl_method(Some(owner), method, crate_name, span)? {
                if let Some(Type::Generic { args, .. }) =
                    self.collection_type(owner, CollectionKind::Map)
                {
                    let subst = self.callee_param_subst(&callee, Some(owner), &[]);
                    let result = substitute_type(&self.fn_sigs[&callee].ret_ty, &subst);
                    if args.get(usize::from(method == "val_at")) != Some(&result) {
                        return Ok(None);
                    }
                }
                return Ok(self
                    .valid_element_view(owner, &callee, Ownership::View)
                    .then_some(method));
            }
        }
        Ok(None)
    }

    pub(super) fn resolve_method_call(
        &self,
        receiver: &mut Box<Expr>,
        method: &str,
        args: &mut Vec<Expr>,
        type_args: &mut Vec<Type>,
        expected: Option<&Type>,
        site: &CallSite,
    ) -> Result<ExprKind, String> {
        let &CallSite {
            fn_ret_ty,
            env,
            bounds,
            crate_name,
            span,
        } = site;
        let mode = if method == "__for_items" {
            Ownership::View
        } else if matches!(receiver.kind, ExprKind::Index(..)) && !env.proof {
            let ty = self.infer_expr_ty(receiver, env);
            self.lookup_method(ty.as_ref(), method, crate_name, span)?
                .and_then(|name| self.fn_sigs.get(&name))
                .and_then(|sig| sig.param_modes.first().copied())
                .unwrap_or(Ownership::Copy)
        } else {
            Ownership::Copy
        };
        self.resolve_receiver(receiver, mode, site)?;
        let recv_ty = self.infer_expr_ty(receiver, env);
        let field = if method == INVOKE_METHOD {
            recv_ty.clone()
        } else {
            recv_ty
                .as_ref()
                .and_then(|ty| self.lookup_field_ty(ty, method))
        };
        if let Some(ty) = field.filter(|ty| ty.is_stored_fn()) {
            let mut target = super::take_expr(receiver);
            if method != INVOKE_METHOD {
                target = Expr {
                    kind: ExprKind::FieldAccess(Box::new(target), method.into()),
                    span,
                };
            }
            return self.invoke_stored(target, &ty, args, type_args, site);
        }
        let format_push = method == "__format_push" && args.len() == 1;
        let method = match method {
            "__for_items" if args.is_empty() => {
                if self
                    .iteration_method(recv_ty.as_ref(), &["at", "key_at"], crate_name, span)?
                    .is_some()
                    && self
                        .lookup_impl_method(recv_ty.as_ref(), "len", crate_name, span)?
                        .and_then(|name| self.fn_sigs.get(&name))
                        .is_some_and(|sig| {
                            !sig.is_proof
                                && sig.param_modes == [Ownership::View]
                                && sig.ret_ty == Type::I64
                        })
                {
                    return Ok(std::mem::replace(&mut receiver.kind, ExprKind::Unit));
                }
                "as_slice"
            }
            "__for_item" | "__for_key" | "__for_val" if args.len() == 1 => {
                if method == "__for_item" && matches!(recv_ty, Some(Type::Slice(_))) {
                    let base = std::mem::replace(
                        receiver,
                        Box::new(Expr {
                            kind: ExprKind::Unit,
                            span,
                        }),
                    );
                    return Ok(ExprKind::Index(base, Box::new(args.remove(0))));
                }
                let methods: &[_] = match method {
                    "__for_key" => &["key_at"],
                    "__for_val" => &["val_at"],
                    _ => &["at", "key_at"],
                };
                self.iteration_method(recv_ty.as_ref(), methods, crate_name, span)?
                    .ok_or_else(|| {
                        format!(
                            "line {}:{}: expected a view from {}",
                            span.line,
                            span.col,
                            methods.join(" or ")
                        )
                    })?
            }
            _ if format_push => {
                let arg = &mut args[0];
                self.resolve_expr(arg, None, fn_ret_ty, env, bounds, crate_name)?;
                match self.infer_expr_ty(arg, env) {
                    Some(Type::I64) => "push_i64",
                    Some(Type::I8 | Type::I16 | Type::I32 | Type::U8 | Type::U16 | Type::U32) => {
                        arg.kind = ExprKind::Cast(Box::new(super::take_expr(arg)), Type::I64);
                        "push_i64"
                    }
                    Some(Type::U64) => "push_u64",
                    Some(Type::Bool) => "push_bool",
                    Some(Type::F64) => "push_f64",
                    Some(Type::Slice(elem)) if *elem == Type::U8 => "push_str",
                    Some(ty @ Type::Struct(_)) if Some(&ty) == recv_ty.as_ref() => {
                        let callee = self.lookup_impl_method(Some(&ty), "as_slice", crate_name, arg.span)?
                            .ok_or_else(|| super::stored::error(arg.span, "E_TYPE_MISMATCH: format capture requires String.as_slice"))?;
                        arg.kind = ExprKind::Call {
                            callee,
                            args: vec![super::take_expr(arg)],
                            type_args: Vec::new(),
                        };
                        "push_str"
                    }
                    ty => {
                        return Err(super::stored::error(
                            arg.span,
                            &format!("E_TYPE_MISMATCH: cannot format {}: expected a fixed-width integer, bool, f64, Slice<u8> or String", ty.unwrap_or(Type::Infer).display()),
                        ))
                    }
                }
            }
            _ => method,
        };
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
                return Ok(ExprKind::Call {
                    callee: format!("__iface::{}::{}", iface_decl.name, method),
                    args: call_args,
                    type_args: call_targs,
                });
            }
        }
        if method == "as_slice" && args.is_empty() && type_args.is_empty() {
            match recv_ty {
                Some(Type::Slice(_)) => {
                    return Ok(std::mem::replace(&mut receiver.kind, ExprKind::Unit))
                }
                Some(Type::Array(_, _) | Type::NamedArray(_, _)) => {
                    let length = match recv_ty {
                        Some(Type::Array(_, n)) => {
                            ExprKind::Int(i64::try_from(n).map_err(|_| {
                                format!("line {}:{}: array length exceeds i64", span.line, span.col)
                            })?)
                        }
                        Some(Type::NamedArray(_, name)) => ExprKind::Var(name),
                        _ => unreachable!(),
                    };
                    let source = std::mem::replace(
                        receiver.as_mut(),
                        Expr {
                            kind: ExprKind::Unit,
                            span,
                        },
                    );
                    return Ok(ExprKind::Call {
                        callee: "slice.from_array".into(),
                        args: vec![
                            source,
                            Expr {
                                kind: ExprKind::Int(0),
                                span,
                            },
                            Expr { kind: length, span },
                        ],
                        type_args: Vec::new(),
                    });
                }
                _ => {}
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
            return Ok(ExprKind::Call {
                callee: "slice.len".to_string(),
                args: vec![r],
                type_args: Vec::new(),
            });
        }
        if matches!(recv_ty, Some(Type::Slice(_))) && method == "is_empty" && args.is_empty() {
            let r = std::mem::replace(
                receiver.as_mut(),
                Expr {
                    kind: ExprKind::Unit,
                    span,
                },
            );
            return Ok(ExprKind::BinOp(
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
            ));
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
        let mut subst = self.callee_param_subst(&callee, recv_ty.as_ref(), type_args);
        let sig = self.fn_sigs.get(&callee);
        let proof = (!env.proof && sig.is_some_and(|s| s.is_proof)).then(|| env.in_proof());
        let site = &CallSite {
            env: proof.as_ref().unwrap_or(env),
            ..*site
        };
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
        if let Some(s) = sig.filter(|s| {
            !s.type_bounds.is_empty()
                || (!s.type_params.is_empty()
                    && (site.env.proof || call_args.iter().any(tuple_argument)))
        }) {
            self.lower_function_items(s, &mut call_args, site)?;
            self.infer_call_params(s, &call_args, expected, site.env, &mut subst);
        }
        if !format_push {
            for (i, a) in call_args.iter_mut().enumerate().skip(1) {
                self.resolve_argument(a, sig, i, &subst, site)?;
            }
        }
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
        let callee = self.runtime_callee(&callee, &call_args, site)?;
        Ok(ExprKind::Call {
            callee,
            args: call_args,
            type_args: call_targs,
        })
    }

    pub(super) fn resolve_call(
        &self,
        callee: &mut String,
        args: &mut [Expr],
        type_args: &mut Vec<Type>,
        expected: Option<&Type>,
        site: &CallSite,
    ) -> Result<(), String> {
        let &CallSite {
            fn_ret_ty,
            env,
            bounds,
            crate_name,
            span,
        } = site;
        if let Some(local) = env.get(callee) {
            for (i, arg) in args.iter_mut().enumerate() {
                let ty = match local {
                    super::LocalType::Callback { inputs, .. } => {
                        inputs.get(i).and_then(Option::as_ref)
                    }
                    super::LocalType::Value(_) | super::LocalType::Constant(_) => None,
                };
                self.resolve_expr(arg, ty, fn_ret_ty, env, bounds, crate_name)?;
            }
            return Ok(());
        }
        if env.proof && crate::proof::builtin(callee) {
            let args_len = args.len();
            let mut source = crate::proof::hint(callee, expected);
            for (index, arg) in args.iter_mut().enumerate() {
                let want = crate::proof::argument(callee, index, source.as_ref());
                self.resolve_expr(arg, want, fn_ret_ty, env, bounds, crate_name)?;
                if index == 0 && args_len > 1 {
                    source = self.proof_source(callee, arg, env).or(source);
                }
            }
            return Ok(());
        }
        let mut settled = vec![false; args.len()];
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
            let owner = type_part.to_string();
            let method = method_part.to_string();
            if let Some((resolved, targs)) = self.resolve_associated(
                &owner,
                &method,
                args,
                type_args,
                expected,
                site,
                &mut settled,
            )? {
                *callee = resolved;
                *type_args = targs;
            }
        }
        let sig = self.fn_sigs.get(callee);
        let mut subst = HashMap::new();
        if let Some(s) = sig {
            subst.extend(s.type_params.iter().cloned().zip(type_args.iter().cloned()));
            if !s.type_bounds.is_empty() {
                self.lower_function_items(s, args, site)?;
            }
            if (!s.type_bounds.is_empty()
                && args.iter().any(|a| matches!(a.kind, ExprKind::Closure(_))))
                || (!s.type_params.is_empty() && (env.proof || args.iter().any(tuple_argument)))
            {
                self.infer_call_params(s, args, expected, env, &mut subst);
            }
        }
        for (i, a) in args.iter_mut().enumerate() {
            if !settled[i] && !(callee == "thread.spawn" && i == 0) {
                self.resolve_argument(a, sig, i, &subst, site)?;
            }
        }
        *callee = self.runtime_callee(callee, args, site)?;
        Ok(())
    }
}
