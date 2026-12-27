use crate::{privacy::Privacy, subst_inv_ty, unify_inv_ty, Bindings, Contracts};
use std::collections::HashMap;
use word_ast::ast::*;
impl Privacy<'_, '_> {
    pub(super) fn infer_contract_expr_ty(
        &self,
        f: &FnDecl,
        st: &Bindings,
        ret_ty: &Type,
        v_ty: Option<&Type>,
        expr: &Expr,
    ) -> Option<Type> {
        if let Some(ty) = (self.queries.typed)(expr) {
            if !matches!(ty, Type::Infer | Type::TypeParam(_)) {
                return Some(ty);
            }
        }
        match &expr.kind {
            ExprKind::Quantifier { .. } => Some(Type::Bool),
            ExprKind::Var(root) => {
                if root == "v" {
                    v_ty.cloned().or_else(|| st.get(root).cloned())
                } else if root == "ret" {
                    Some(ret_ty.clone())
                } else {
                    st.get(root).cloned()
                }
            }
            ExprKind::Index(arr, _) => {
                match self.infer_contract_expr_ty(f, st, ret_ty, v_ty, arr)? {
                    Type::Array(e, _) | Type::NamedArray(e, _) | Type::Slice(e) => Some(*e),
                    _ => None,
                }
            }
            ExprKind::StructLit {
                name,
                fields,
                type_args,
            } => {
                if !type_args.is_empty() {
                    Some(Type::Generic {
                        name: name.clone(),
                        args: type_args.clone(),
                    })
                } else if let Some(decl) = self.struct_decl(&f.crate_name, name) {
                    if decl.type_params.is_empty() {
                        Some(Type::Struct(name.clone()))
                    } else {
                        let mut map = HashMap::new();
                        for (fname, fexpr) in fields {
                            if let (Some((_, fty)), Some(aty)) = (
                                decl.fields.iter().find(|(n, _)| n == fname),
                                self.infer_contract_expr_ty(f, st, ret_ty, v_ty, fexpr),
                            ) {
                                unify_inv_ty(fty, &aty, &mut map);
                            }
                        }
                        let args: Vec<Type> = decl
                            .type_params
                            .iter()
                            .map(|tp| map.get(tp).cloned().unwrap_or(Type::TypeParam(tp.clone())))
                            .collect();
                        Some(Type::Generic {
                            name: name.clone(),
                            args,
                        })
                    }
                } else {
                    Some(Type::Struct(name.clone()))
                }
            }
            ExprKind::EnumVariant {
                enum_name,
                variant,
                payload,
                type_args,
            } => {
                if !type_args.is_empty() {
                    Some(Type::Generic {
                        name: enum_name.clone(),
                        args: type_args.clone(),
                    })
                } else if let Some(decl) = self.enum_decl(&f.crate_name, enum_name) {
                    if decl.type_params.is_empty() {
                        Some(Type::Enum(enum_name.clone()))
                    } else {
                        let mut map = HashMap::new();
                        if let (Some(pexpr), Some(pty)) = (
                            payload.as_ref(),
                            decl.variants
                                .iter()
                                .find(|v| v.name == *variant)
                                .and_then(|v| v.payload.as_ref()),
                        ) {
                            if let Some(aty) =
                                self.infer_contract_expr_ty(f, st, ret_ty, v_ty, pexpr)
                            {
                                unify_inv_ty(pty, &aty, &mut map);
                            }
                        }
                        let args: Vec<Type> = decl
                            .type_params
                            .iter()
                            .map(|tp| map.get(tp).cloned().unwrap_or(Type::TypeParam(tp.clone())))
                            .collect();
                        Some(Type::Generic {
                            name: enum_name.clone(),
                            args,
                        })
                    }
                } else {
                    Some(Type::Enum(enum_name.clone()))
                }
            }
            ExprKind::ArrayLit(elems) => elems
                .first()
                .and_then(|e| self.infer_contract_expr_ty(f, st, ret_ty, v_ty, e))
                .map(|t| Type::Array(Box::new(t), elems.len())),
            ExprKind::ArrayRepeat(e, n) => self
                .infer_contract_expr_ty(f, st, ret_ty, v_ty, e)
                .map(|t| Type::Array(Box::new(t), *n)),
            ExprKind::ArrayRepeatConst(e, c) => self
                .infer_contract_expr_ty(f, st, ret_ty, v_ty, e)
                .map(|t| Type::NamedArray(Box::new(t), c.clone())),
            ExprKind::Try(inner) => {
                match self.infer_contract_expr_ty(f, st, ret_ty, v_ty, inner)? {
                    Type::Generic { args, .. } => args.into_iter().next(),
                    _ => None,
                }
            }
            ExprKind::Call {
                callee,
                args,
                type_args,
            } => {
                let infer = |arg| self.infer_contract_expr_ty(f, st, ret_ty, v_ty, arg);
                match (callee.as_str(), args.as_slice()) {
                    ("map_has" | "perm", [_, _]) => return Some(Type::Bool),
                    ("seq_len", [_]) => return Some(Type::I64),
                    ("seq_view", [base] | [base, _]) => {
                        let item = match infer(base)? {
                            Type::Array(t, _) | Type::NamedArray(t, _) | Type::Slice(t) => *t,
                            Type::Generic { args, .. } if args.len() == 1 => {
                                args.into_iter().next()?
                            }
                            _ => return None,
                        };
                        return Some(Type::Generic {
                            name: "Seq".into(),
                            args: vec![item],
                        });
                    }
                    (
                        "seq_push" | "seq_set" | "seq_swap" | "seq_pop" | "map_put" | "map_del",
                        [base, ..],
                    ) => return infer(base),
                    ("map_get" | "map_value" | "seq_get", [base, _]) => {
                        if let Some(Type::Generic { name, args }) = infer(base) {
                            if callee == "map_value"
                                || (callee == "map_get" && name == "Map")
                                || (callee == "seq_get" && name == "Seq")
                            {
                                return args.last().cloned();
                            }
                        }
                    }
                    _ => {}
                }
                if callee == "old" {
                    return args
                        .first()
                        .and_then(|a| self.infer_contract_expr_ty(f, st, ret_ty, v_ty, a));
                }
                if callee == "slice.get" {
                    return match args
                        .first()
                        .and_then(|a| self.infer_contract_expr_ty(f, st, ret_ty, v_ty, a))?
                    {
                        Type::Array(e, _) | Type::NamedArray(e, _) | Type::Slice(e) => Some(*e),
                        _ => None,
                    };
                }
                let sig = self.sig_named(&f.crate_name, callee).or_else(|| {
                    self.iface_method_sig_for_fn(f, callee, type_args)
                        .map(crate::Signature::Generated)
                })?;
                let mut map: HashMap<String, Type> = sig
                    .type_params
                    .iter()
                    .cloned()
                    .zip(type_args.iter().cloned())
                    .collect();
                if map.len() < sig.type_params.len() {
                    for (p, a) in sig.params.iter().zip(args.iter()) {
                        if let Some(aty) = self.infer_contract_expr_ty(f, st, ret_ty, v_ty, a) {
                            unify_inv_ty(&p.ty, &aty, &mut map);
                        }
                    }
                }
                Some(subst_inv_ty(&sig.ret_ty, &map))
            }
            ExprKind::IfExpr {
                then_body,
                else_body,
                ..
            } => self
                .infer_contract_block_ty(f, st, ret_ty, v_ty, then_body)
                .or_else(|| self.infer_contract_block_ty(f, st, ret_ty, v_ty, else_body)),
            ExprKind::MatchExpr { scrutinee, arms } => {
                let scr_ty = self.infer_contract_expr_ty(f, st, ret_ty, v_ty, scrutinee);
                arms.iter().find_map(|a| {
                    let mut arm_st = st.clone();
                    self.bind_contract_arm_payload(&f.crate_name, &mut arm_st, scr_ty.as_ref(), a);
                    self.infer_contract_block_ty(f, &arm_st, ret_ty, v_ty, &a.body)
                })
            }
            ExprKind::FieldAccess(base, seg) => {
                let bty = self.infer_contract_expr_ty(f, st, ret_ty, v_ty, base)?;
                let (sname, targs) = match bty {
                    Type::Struct(n) => (n, Vec::new()),
                    Type::Generic { name, args } => (name, args),
                    _ => return None,
                };
                let decl = self.struct_decl(&f.crate_name, &sname)?;
                let map: HashMap<String, Type> =
                    decl.type_params.iter().cloned().zip(targs).collect();
                if let Some(m) = decl.models.iter().find(|m| m.name == *seg) {
                    return Some(subst_inv_ty(&m.ty, &map));
                }
                decl.fields
                    .iter()
                    .find(|(n, _)| n == seg)
                    .map(|(_, t)| subst_inv_ty(t, &map))
            }
            _ => None,
        }
    }

    pub(super) fn infer_contract_block_ty(
        &self,
        f: &FnDecl,
        st: &Bindings,
        ret_ty: &Type,
        v_ty: Option<&Type>,
        body: &[Stmt],
    ) -> Option<Type> {
        let mut local_st = st.clone();
        let len = body.len();
        for (i, s) in body.iter().enumerate() {
            if i + 1 == len {
                if let StmtKind::Expr(e) = &s.kind {
                    return self.infer_contract_expr_ty(f, &local_st, ret_ty, v_ty, e);
                }
                return None;
            }
            match &s.kind {
                StmtKind::Let {
                    name, ty, value, ..
                } => {
                    let eff = if *ty == Type::Infer {
                        self.infer_contract_expr_ty(f, &local_st, ret_ty, v_ty, value)
                            .unwrap_or(Type::Infer)
                    } else {
                        ty.clone()
                    };
                    local_st.insert(name.clone(), eff);
                }
                StmtKind::LetMatch {
                    name,
                    ty,
                    scrutinee,
                    arms,
                    ..
                } => {
                    let eff = if *ty == Type::Infer {
                        let scr_ty =
                            self.infer_contract_expr_ty(f, &local_st, ret_ty, v_ty, scrutinee);
                        arms.iter()
                            .find_map(|a| {
                                let mut arm_st = local_st.clone();
                                self.bind_contract_arm_payload(
                                    &f.crate_name,
                                    &mut arm_st,
                                    scr_ty.as_ref(),
                                    a,
                                );
                                self.infer_contract_block_ty(f, &arm_st, ret_ty, v_ty, &a.body)
                            })
                            .unwrap_or(Type::Infer)
                    } else {
                        ty.clone()
                    };
                    local_st.insert(name.clone(), eff);
                }
                _ => {}
            }
        }
        None
    }
}

impl Contracts<'_, '_> {
    pub(super) fn bind_contract_arm_payload(
        &self,
        crate_name: &str,
        var_types: &mut HashMap<String, Type>,
        scr_ty: Option<&Type>,
        arm: &MatchArm,
    ) {
        let (Some(bname), Some(pat)) = (&arm.binding, &arm.pattern) else {
            return;
        };
        let ExprKind::EnumVariant {
            enum_name,
            variant,
            type_args,
            ..
        } = &pat.kind
        else {
            return;
        };
        let (ename, targs) = match scr_ty {
            Some(Type::Enum(n)) => (n.as_str(), Vec::new()),
            Some(Type::Generic { name, args }) => (name.as_str(), args.clone()),
            _ => (enum_name.as_str(), type_args.clone()),
        };
        let Some(decl) = self.enum_decl(crate_name, ename) else {
            return;
        };
        let map: HashMap<String, Type> = decl.type_params.iter().cloned().zip(targs).collect();
        if let Some(pty) = decl
            .variants
            .iter()
            .find(|v| v.name == *variant)
            .and_then(|v| v.payload.as_ref())
        {
            var_types.insert(bname.clone(), subst_inv_ty(pty, &map));
        }
    }

    pub(super) fn infer_struct_expr_ty(
        &self,
        owner: &StructDecl,
        locals: &HashMap<String, Type>,
        expr: &Expr,
    ) -> Option<Type> {
        match &expr.kind {
            ExprKind::Var(root) => locals.get(root).cloned().or_else(|| {
                owner
                    .fields
                    .iter()
                    .find(|(f, _)| f == root)
                    .map(|(_, t)| t.clone())
            }),
            ExprKind::Index(arr, _) => match self.infer_struct_expr_ty(owner, locals, arr)? {
                Type::Array(e, _) | Type::NamedArray(e, _) | Type::Slice(e) => Some(*e),
                _ => None,
            },
            ExprKind::StructLit {
                name,
                fields,
                type_args,
            } => {
                if !type_args.is_empty() {
                    Some(Type::Generic {
                        name: name.clone(),
                        args: type_args.clone(),
                    })
                } else if let Some(decl) = self.struct_decl(&owner.crate_name, name) {
                    if decl.type_params.is_empty() {
                        Some(Type::Struct(name.clone()))
                    } else {
                        let mut map = HashMap::new();
                        for (fname, fexpr) in fields {
                            if let (Some((_, fty)), Some(aty)) = (
                                decl.fields.iter().find(|(n, _)| n == fname),
                                self.infer_struct_expr_ty(owner, locals, fexpr),
                            ) {
                                unify_inv_ty(fty, &aty, &mut map);
                            }
                        }
                        let args: Vec<Type> = decl
                            .type_params
                            .iter()
                            .map(|tp| map.get(tp).cloned().unwrap_or(Type::TypeParam(tp.clone())))
                            .collect();
                        Some(Type::Generic {
                            name: name.clone(),
                            args,
                        })
                    }
                } else {
                    Some(Type::Struct(name.clone()))
                }
            }
            ExprKind::EnumVariant {
                enum_name,
                variant,
                payload,
                type_args,
            } => {
                if !type_args.is_empty() {
                    Some(Type::Generic {
                        name: enum_name.clone(),
                        args: type_args.clone(),
                    })
                } else if let Some(decl) = self.enum_decl(&owner.crate_name, enum_name) {
                    if decl.type_params.is_empty() {
                        Some(Type::Enum(enum_name.clone()))
                    } else {
                        let mut map = HashMap::new();
                        if let (Some(pexpr), Some(pty)) = (
                            payload.as_ref(),
                            decl.variants
                                .iter()
                                .find(|v| v.name == *variant)
                                .and_then(|v| v.payload.as_ref()),
                        ) {
                            if let Some(aty) = self.infer_struct_expr_ty(owner, locals, pexpr) {
                                unify_inv_ty(pty, &aty, &mut map);
                            }
                        }
                        let args: Vec<Type> = decl
                            .type_params
                            .iter()
                            .map(|tp| map.get(tp).cloned().unwrap_or(Type::TypeParam(tp.clone())))
                            .collect();
                        Some(Type::Generic {
                            name: enum_name.clone(),
                            args,
                        })
                    }
                } else {
                    Some(Type::Enum(enum_name.clone()))
                }
            }
            ExprKind::ArrayLit(elems) => elems
                .first()
                .and_then(|e| self.infer_struct_expr_ty(owner, locals, e))
                .map(|t| Type::Array(Box::new(t), elems.len())),
            ExprKind::ArrayRepeat(e, n) => self
                .infer_struct_expr_ty(owner, locals, e)
                .map(|t| Type::Array(Box::new(t), *n)),
            ExprKind::ArrayRepeatConst(e, c) => self
                .infer_struct_expr_ty(owner, locals, e)
                .map(|t| Type::NamedArray(Box::new(t), c.clone())),
            ExprKind::Try(inner) => match self.infer_struct_expr_ty(owner, locals, inner)? {
                Type::Generic { args, .. } => args.into_iter().next(),
                _ => None,
            },
            ExprKind::Call {
                callee,
                args,
                type_args,
            } => {
                if callee == "old" {
                    return args
                        .first()
                        .and_then(|a| self.infer_struct_expr_ty(owner, locals, a));
                }
                if callee == "slice.get" {
                    return match args
                        .first()
                        .and_then(|a| self.infer_struct_expr_ty(owner, locals, a))?
                    {
                        Type::Array(e, _) | Type::NamedArray(e, _) | Type::Slice(e) => Some(*e),
                        _ => None,
                    };
                }
                let sig = self.sig_named(&owner.crate_name, callee)?;
                let mut map: HashMap<String, Type> = sig
                    .type_params
                    .iter()
                    .cloned()
                    .zip(type_args.iter().cloned())
                    .collect();
                if map.len() < sig.type_params.len() {
                    for (p, a) in sig.params.iter().zip(args.iter()) {
                        if let Some(aty) = self.infer_struct_expr_ty(owner, locals, a) {
                            unify_inv_ty(&p.ty, &aty, &mut map);
                        }
                    }
                }
                Some(subst_inv_ty(&sig.ret_ty, &map))
            }
            ExprKind::IfExpr {
                then_body,
                else_body,
                ..
            } => self
                .infer_struct_block_ty(owner, locals, then_body)
                .or_else(|| self.infer_struct_block_ty(owner, locals, else_body)),
            ExprKind::MatchExpr { scrutinee, arms } => {
                let scr_ty = self.infer_struct_expr_ty(owner, locals, scrutinee);
                arms.iter().find_map(|a| {
                    let mut arm_locals = locals.clone();
                    self.bind_contract_arm_payload(
                        &owner.crate_name,
                        &mut arm_locals,
                        scr_ty.as_ref(),
                        a,
                    );
                    self.infer_struct_block_ty(owner, &arm_locals, &a.body)
                })
            }
            ExprKind::FieldAccess(base, seg) => {
                let bty = self.infer_struct_expr_ty(owner, locals, base)?;
                let (sname, targs) = match bty {
                    Type::Struct(n) => (n, Vec::new()),
                    Type::Generic { name, args } => (name, args),
                    _ => return None,
                };
                let decl = self.struct_decl(&owner.crate_name, &sname)?;
                let map: HashMap<String, Type> =
                    decl.type_params.iter().cloned().zip(targs).collect();
                if let Some(m) = decl.models.iter().find(|m| m.name == *seg) {
                    return Some(subst_inv_ty(&m.ty, &map));
                }
                decl.fields
                    .iter()
                    .find(|(n, _)| n == seg)
                    .map(|(_, t)| subst_inv_ty(t, &map))
            }
            _ => None,
        }
    }

    pub(super) fn infer_struct_block_ty(
        &self,
        owner: &StructDecl,
        locals: &HashMap<String, Type>,
        body: &[Stmt],
    ) -> Option<Type> {
        let mut local = locals.clone();
        let len = body.len();
        for (i, s) in body.iter().enumerate() {
            if i + 1 == len {
                if let StmtKind::Expr(e) = &s.kind {
                    return self.infer_struct_expr_ty(owner, &local, e);
                }
                return None;
            }
            match &s.kind {
                StmtKind::Let {
                    name, ty, value, ..
                } => {
                    let eff = if *ty == Type::Infer {
                        self.infer_struct_expr_ty(owner, &local, value)
                            .unwrap_or(Type::Infer)
                    } else {
                        ty.clone()
                    };
                    local.insert(name.clone(), eff);
                }
                StmtKind::LetMatch {
                    name,
                    ty,
                    scrutinee,
                    arms,
                    ..
                } => {
                    let eff = if *ty == Type::Infer {
                        let scr_ty = self.infer_struct_expr_ty(owner, &local, scrutinee);
                        arms.iter()
                            .find_map(|a| {
                                let mut arm_locals = local.clone();
                                self.bind_contract_arm_payload(
                                    &owner.crate_name,
                                    &mut arm_locals,
                                    scr_ty.as_ref(),
                                    a,
                                );
                                self.infer_struct_block_ty(owner, &arm_locals, &a.body)
                            })
                            .unwrap_or(Type::Infer)
                    } else {
                        ty.clone()
                    };
                    local.insert(name.clone(), eff);
                }
                _ => {}
            }
        }
        None
    }
}
