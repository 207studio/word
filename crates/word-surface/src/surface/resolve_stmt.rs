use std::collections::HashMap;

use word_ast::ast::*;

use super::{bind_ty, elem_ty, known_ty, take_expr, SurfaceResolver};

pub(super) fn require_tuple(ty: Option<&Type>, n: usize, span: Span) -> Result<&[Type], String> {
    let Some(ty) = ty else { return Ok(&[]) };
    match ty {
        Type::Infer | Type::TypeParam(_) => return Ok(&[]),
        Type::Struct(name) if tuple_arity(name) == Some(n) => return Ok(&[]),
        Type::Generic { name, args } if tuple_arity(name) == Some(n) && args.len() == n => {
            return Ok(args)
        }
        _ => {}
    }
    Err(format!(
        "line {}:{}: E_TYPE_MISMATCH: tuple arity {n} is incompatible with type {}",
        span.line,
        span.col,
        ty.display()
    ))
}

impl SurfaceResolver {
    pub(super) fn resolve_arm_binding(
        &self,
        env: &mut super::LocalTypes,
        arm: &MatchArm,
        subject: &Expr,
        scr_ty: Option<&Type>,
    ) -> Result<(), String> {
        let shared = !arm.inout && env.view_of(subject);
        self.bind_arm(env, arm, scr_ty);
        if let (Some(name), Some(pattern)) = (&arm.binding, &arm.pattern) {
            if shared {
                env.views.insert(name.clone());
            }
            if let Some(n) = unpack_arity(name) {
                require_tuple(known_ty(env, name), n, pattern.span)?;
            }
        }
        Ok(())
    }

    pub(super) fn resolve_stmts(
        &self,
        stmts: &mut Vec<Stmt>,
        env: &mut super::LocalTypes,
        bounds: &HashMap<String, Vec<Bound>>,
        ret_ty: &Type,
        crate_name: &str,
    ) -> Result<(), String> {
        for stmt in stmts.iter_mut() {
            self.resolve_stmt(stmt, env, bounds, ret_ty, crate_name)?;
        }
        if let Some(calls) = &self.static_calls {
            calls.bind_values(stmts);
        }
        Ok(())
    }

    fn normalize_vec_write(
        &self,
        stmt: &mut Stmt,
        env: &super::LocalTypes,
        caller: &str,
    ) -> Result<(), String> {
        let span = stmt.span;
        let (receiver, index, value) = match &mut stmt.kind {
            StmtKind::IndexAssign {
                array,
                fields,
                index,
                value,
            } if fields.is_empty() => {
                if self
                    .vec_accessor(known_ty(env, array), "set", caller, span)?
                    .is_none()
                {
                    return Ok(());
                };
                let receiver = Expr {
                    kind: ExprKind::Var(std::mem::take(array)),
                    span,
                };
                (receiver, index, value)
            }
            StmtKind::PlaceAssign {
                target:
                    Expr {
                        kind: ExprKind::Index(base, index),
                        ..
                    },
                value,
            } => {
                let ty = self.infer_expr_ty(base, env);
                if self
                    .vec_accessor(ty.as_ref(), "set", caller, span)?
                    .is_none()
                {
                    return Ok(());
                };
                (take_expr(base), index.as_mut(), value)
            }
            _ => return Ok(()),
        };
        stmt.kind = StmtKind::Expr(Expr {
            kind: ExprKind::MethodCall {
                receiver: Box::new(receiver),
                method: "set".to_owned(),
                args: vec![take_expr(index), take_expr(value)],
                type_args: Vec::new(),
            },
            span,
        });
        Ok(())
    }

    fn resolve_stmt(
        &self,
        stmt: &mut Stmt,
        env: &mut super::LocalTypes,
        bounds: &HashMap<String, Vec<Bound>>,
        ret_ty: &Type,
        crate_name: &str,
    ) -> Result<(), String> {
        env.begin_statement();
        if self.projected_write(
            stmt,
            &super::CallSite {
                fn_ret_ty: ret_ty,
                env,
                bounds,
                crate_name,
                span: stmt.span,
            },
        )? {
            return Ok(());
        }
        self.normalize_vec_write(stmt, env, crate_name)?;
        match &mut stmt.kind {
            StmtKind::GhostLet {
                name,
                ty,
                value,
                update,
            } => {
                let proof = env.in_proof();
                let expected = if *update {
                    let mut parts = name.split('.');
                    let root = known_ty(env, parts.next().unwrap()).cloned();
                    parts.fold(root, |ty, field| self.lookup_field_ty(ty.as_ref()?, field))
                } else {
                    (*ty != Type::Infer).then(|| ty.clone())
                };
                self.resolve_expr(value, expected.as_ref(), ret_ty, &proof, bounds, crate_name)?;
                if !*update {
                    let resolved = expected.or_else(|| self.infer_expr_ty(value, &proof));
                    bind_ty(env, name, resolved);
                }
            }
            StmtKind::Let {
                name,
                ty,
                refinement,
                value,
                ownership,
            } => {
                let expected = if *ty == Type::Infer { None } else { Some(&*ty) };
                if matches!(ownership, Ownership::View | Ownership::Inout)
                    && matches!(value.kind, ExprKind::Index(..))
                {
                    self.resolve_receiver(
                        value,
                        *ownership,
                        &super::CallSite {
                            fn_ret_ty: ret_ty,
                            env,
                            bounds,
                            crate_name,
                            span: value.span,
                        },
                    )?;
                } else {
                    self.resolve_expr(value, expected, ret_ty, env, bounds, crate_name)?;
                }
                let resolved_ty = if self.needs_binding_inference(ty) {
                    self.infer_subject_ty(value, env)
                        .or_else(|| expected.cloned())
                } else {
                    Some(ty.clone())
                };
                if let Some(n) = unpack_arity(name) {
                    require_tuple(resolved_ty.as_ref(), n, stmt.span)?;
                }
                self.bind_initializer(env, name, value, resolved_ty.clone());
                if *ownership == Ownership::Inout {
                    self.bind_index_loan(env, name, value);
                }
                if *ownership == Ownership::View
                    || matches!(&value.kind, ExprKind::Call {callee, ..} if self.fn_sigs.get(callee).is_some_and(|sig| sig.ret_mode == Ownership::View))
                {
                    env.views.insert(name.clone());
                }
                if let Some(ref mut r) = refinement {
                    let mut r_env = env.in_proof();
                    bind_ty(&mut r_env, "v", resolved_ty);
                    self.resolve_expr(r, Some(&Type::Bool), ret_ty, &r_env, bounds, crate_name)?;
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
                let scr_ty = self.resolve_patterns(scrutinee, arms, env, true)?;
                let expected_arm = if *ty == Type::Infer {
                    None
                } else {
                    Some(ty.clone())
                };
                let mut inferred_arm_ty: Option<Type> = None;
                for arm in arms {
                    let mut arm_env = env.clone();
                    if let Some(ref mut pat) = arm.pattern {
                        self.resolve_expr(
                            pat,
                            scr_ty.as_ref(),
                            ret_ty,
                            &arm_env,
                            bounds,
                            crate_name,
                        )?;
                    }
                    self.resolve_arm_binding(&mut arm_env, arm, scrutinee, scr_ty.as_ref())?;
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
                    inferred_arm_ty
                } else {
                    Some(ty.clone())
                };
                bind_ty(env, name, final_ty.clone());
                if let Some(ref mut r) = refinement {
                    let mut r_env = env.in_proof();
                    bind_ty(&mut r_env, "v", final_ty);
                    self.resolve_expr(r, Some(&Type::Bool), ret_ty, &r_env, bounds, crate_name)?;
                }
            }
            StmtKind::Assign { name, value } => {
                env.use_alias(name)?;
                let expected = known_ty(env, name).cloned();
                self.resolve_expr(value, expected.as_ref(), ret_ty, env, bounds, crate_name)?;
            }
            StmtKind::FieldAssign {
                target,
                fields,
                value,
            } => {
                env.use_alias(target)?;
                let expected = self.lookup_field_chain_ty(known_ty(env, target), fields);
                self.resolve_expr(value, expected.as_ref(), ret_ty, env, bounds, crate_name)?;
            }
            StmtKind::PlaceAssign { target, value } => {
                self.resolve_expr(target, None, ret_ty, env, bounds, crate_name)?;
                let expected = self.infer_expr_ty(target, env);
                self.resolve_expr(value, expected.as_ref(), ret_ty, env, bounds, crate_name)?;
            }
            StmtKind::IndexAssign {
                array,
                fields,
                index,
                value,
            } => {
                self.resolve_expr(index, None, ret_ty, env, bounds, crate_name)?;
                let element = known_ty(env, array).and_then(elem_ty);
                let expected = self.lookup_field_chain_ty(element.as_ref(), fields);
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
                let scr_ty = self.resolve_patterns(scrutinee, arms, env, false)?;
                for arm in arms {
                    let mut arm_env = env.clone();
                    if let Some(ref mut pat) = arm.pattern {
                        self.resolve_expr(
                            pat,
                            scr_ty.as_ref(),
                            ret_ty,
                            &arm_env,
                            bounds,
                            crate_name,
                        )?;
                    }
                    self.resolve_arm_binding(&mut arm_env, arm, scrutinee, scr_ty.as_ref())?;
                    self.resolve_stmts(&mut arm.body, &mut arm_env, bounds, ret_ty, crate_name)?;
                }
            }
            StmtKind::While {
                test_prefix,
                cond,
                invariants,
                decreases,
                body,
            } => {
                let mut test_env = env.clone();
                self.resolve_stmts(test_prefix, &mut test_env, bounds, ret_ty, crate_name)?;
                self.resolve_expr(
                    cond,
                    Some(&Type::Bool),
                    ret_ty,
                    &test_env,
                    bounds,
                    crate_name,
                )?;
                let proof = env.in_proof();
                for inv in invariants {
                    self.resolve_expr(inv, Some(&Type::Bool), ret_ty, &proof, bounds, crate_name)?;
                }
                if let Some(ref mut dec) = decreases {
                    self.resolve_expr(dec, None, ret_ty, &proof, bounds, crate_name)?;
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
            StmtKind::Break
            | StmtKind::Continue
            | StmtKind::Transition { .. }
            | StmtKind::Consume { .. } => {}
        }
        Ok(())
    }

    pub(super) fn resolve_match_arm_body(
        &self,
        body: &mut Vec<Stmt>,
        env: &mut super::LocalTypes,
        bounds: &HashMap<String, Vec<Bound>>,
        expected_val: Option<&Type>,
        ret_ty: &Type,
        crate_name: &str,
    ) -> Result<(), String> {
        let len = body.len();
        for (i, stmt) in body.iter_mut().enumerate() {
            if i + 1 == len {
                env.begin_statement();
                if let StmtKind::Expr(e) = &mut stmt.kind {
                    self.resolve_expr(e, expected_val, ret_ty, env, bounds, crate_name)?;
                    continue;
                }
            }
            self.resolve_stmt(stmt, env, bounds, ret_ty, crate_name)?;
        }
        if let Some(calls) = &self.static_calls {
            calls.bind_values(body);
        }
        Ok(())
    }
}
