use std::collections::HashMap;

use word_ast::ast::*;

use super::{substitute_type, CallSite, SurfaceResolver};

impl SurfaceResolver {
    pub(super) fn resolve_method_call(
        &self,
        receiver: &mut Box<Expr>,
        method: &str,
        args: &mut Vec<Expr>,
        type_args: &mut Vec<Type>,
        site: &CallSite,
    ) -> Result<ExprKind, String> {
        let &CallSite {
            fn_ret_ty,
            env,
            bounds,
            crate_name,
            span,
        } = site;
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
                return Ok(ExprKind::Call {
                    callee: format!("__iface::{}::{}", iface_decl.name, method),
                    args: call_args,
                    type_args: call_targs,
                });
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
            if !type_args.is_empty() && !s.type_params.is_empty() {
                for (tp, ta) in s.type_params.iter().zip(type_args.iter()) {
                    subst.insert(tp.clone(), ta.clone());
                }
            }
        }
        for (i, a) in args.iter_mut().enumerate() {
            if settled[i] {
                continue;
            }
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
        Ok(())
    }
}
