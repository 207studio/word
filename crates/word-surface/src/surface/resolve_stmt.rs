use std::collections::HashMap;

use word_ast::ast::*;

use super::{bind_ty, elem_ty, known_ty, SurfaceResolver};

pub(super) fn require_tuple(ty: Option<&Type>, n: usize, span: Span) -> Result<(), String> {
    let Some(ty) = ty else { return Ok(()) };
    match ty {
        Type::Infer | Type::TypeParam(_) => return Ok(()),
        Type::Generic { name, .. } | Type::Struct(name) if tuple_arity(name) == Some(n) => {
            return Ok(())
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
        scr_ty: Option<&Type>,
    ) -> Result<(), String> {
        self.bind_arm(env, arm, scr_ty);
        if let (Some(name), Some(pattern)) = (&arm.binding, &arm.pattern) {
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

    fn resolve_stmt(
        &self,
        stmt: &mut Stmt,
        env: &mut super::LocalTypes,
        bounds: &HashMap<String, Vec<Bound>>,
        ret_ty: &Type,
        crate_name: &str,
    ) -> Result<(), String> {
        match &mut stmt.kind {
            StmtKind::GhostLet { name, ty, value } => {
                self.resolve_expr(value, Some(ty), ret_ty, env, bounds, crate_name)?;
                bind_ty(env, name, Some(ty.clone()));
            }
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
                    self.infer_expr_ty(value, env)
                } else {
                    Some(ty.clone())
                };
                if let Some(n) = unpack_arity(name) {
                    require_tuple(resolved_ty.as_ref(), n, stmt.span)?;
                }
                self.bind_initializer(env, name, value, resolved_ty.clone());
                if let Some(ref mut r) = refinement {
                    let mut r_env = env.clone();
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
                let scr_ty = self.infer_expr_ty(scrutinee, env);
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
                    self.resolve_arm_binding(&mut arm_env, arm, scr_ty.as_ref())?;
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
                    let mut r_env = env.clone();
                    bind_ty(&mut r_env, "v", final_ty);
                    self.resolve_expr(r, Some(&Type::Bool), ret_ty, &r_env, bounds, crate_name)?;
                }
            }
            StmtKind::Assign { name, value } => {
                let expected = known_ty(env, name).cloned();
                self.resolve_expr(value, expected.as_ref(), ret_ty, env, bounds, crate_name)?;
            }
            StmtKind::FieldAssign {
                target,
                fields,
                value,
            } => {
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
                let scr_ty = self.infer_expr_ty(scrutinee, env);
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
                    self.resolve_arm_binding(&mut arm_env, arm, scr_ty.as_ref())?;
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
