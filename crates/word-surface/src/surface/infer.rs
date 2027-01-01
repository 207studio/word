use std::collections::{HashMap, HashSet};

use word_ast::ast::*;

use super::{
    bind_ty, elem_ty, known_ty, strip_qualifier, substitute_type, ty_mentions_any_tp,
    unify_type_params, SurfaceResolver,
};

impl SurfaceResolver {
    pub(super) fn needs_binding_inference(&self, ty: &Type) -> bool {
        match ty {
            Type::Infer => true,
            Type::Enum(name) => self
                .lookup_enum(name)
                .is_some_and(|decl| !decl.type_params.is_empty()),
            _ => false,
        }
    }

    pub(super) fn infer_subject_ty(
        &self,
        value: &mut Expr,
        env: &super::LocalTypes,
    ) -> Option<Type> {
        if let ExprKind::EnumVariant {
            enum_name,
            variant,
            payload: Some(payload),
            type_args,
        } = &mut value.kind
        {
            if type_args.is_empty()
                && strip_qualifier(enum_name) == "Result"
                && matches!(variant.as_str(), "Ok" | "Err")
                && self.lookup_enum(enum_name).is_some_and(|decl| {
                    decl.crate_name == "std-core" && decl.type_params.len() == 2
                })
            {
                if let Some(ty) = self
                    .infer_expr_ty(payload, env)
                    .filter(|t| *t != Type::Infer)
                {
                    *type_args = if variant == "Ok" {
                        vec![ty, Type::Unit]
                    } else {
                        vec![Type::Unit, ty]
                    };
                }
            }
        }
        self.infer_expr_ty(value, env)
    }

    pub(super) fn bind_initializer(
        &self,
        env: &mut super::LocalTypes,
        name: &str,
        value: &Expr,
        ty: Option<Type>,
    ) {
        let ExprKind::Closure(closure) = &value.kind else {
            bind_ty(env, name, ty);
            return;
        };
        let result = self.closure_result(closure, env, std::iter::empty());
        let inputs = closure.params.iter().map(|p| p.ty.clone()).collect();
        env.insert(name.into(), super::LocalType::Callback { inputs, result });
    }

    pub(super) fn closure_result(
        &self,
        closure: &ClosureExpr,
        env: &super::LocalTypes,
        mut inputs: impl Iterator<Item = Option<Type>>,
    ) -> Option<Type> {
        closure
            .result_hint
            .as_ref()
            .map(|r| r.ty.clone())
            .or_else(|| {
                let mut inner = env.clone();
                for param in &closure.params {
                    let expected = inputs.next().flatten();
                    bind_ty(&mut inner, &param.name, param.ty.clone().or(expected));
                }
                match &closure.body {
                    ClosureBody::Expr(body) => self.infer_expr_ty(body, &inner),
                    ClosureBody::Block(body) => self.infer_block_result(body, &inner, true),
                }
            })
    }

    pub(super) fn infer_expr_ty(&self, expr: &Expr, env: &super::LocalTypes) -> Option<Type> {
        match &expr.kind {
            ExprKind::Int(_) => Some(Type::I64),
            ExprKind::SpecInt(BoundLit(n)) if u64::try_from(*n).is_ok() => Some(Type::U64),
            ExprKind::Float(_) => Some(Type::F64),
            ExprKind::Bool(_) => Some(Type::Bool),
            ExprKind::Str(_) => Some(Type::Slice(Box::new(Type::U8))),
            ExprKind::Unit => Some(Type::Unit),
            ExprKind::Var(n) => known_ty(env, n).cloned(),
            ExprKind::Cast(_, ty) => Some(ty.clone()),
            ExprKind::UnOp(UnOp::Not, _) => Some(Type::Bool),
            ExprKind::UnOp(UnOp::Neg, e) => self.infer_expr_ty(e, env),
            ExprKind::Quantifier { .. } => Some(Type::Bool),
            ExprKind::BinOp(op, _, _) => match op {
                BinOp::Eq
                | BinOp::Ne
                | BinOp::Lt
                | BinOp::Le
                | BinOp::Gt
                | BinOp::Ge
                | BinOp::And
                | BinOp::Or => Some(Type::Bool),
                _ => {
                    let mut steps: Vec<&Expr> = Vec::new();
                    let mut cur = expr;
                    while let ExprKind::BinOp(cop, nl, nr) = &cur.kind {
                        if matches!(
                            cop,
                            BinOp::Eq
                                | BinOp::Ne
                                | BinOp::Lt
                                | BinOp::Le
                                | BinOp::Gt
                                | BinOp::Ge
                                | BinOp::And
                                | BinOp::Or
                        ) {
                            return Some(Type::Bool);
                        }
                        steps.push(nr.as_ref());
                        cur = nl.as_ref();
                    }
                    let mut acc_ty = self.infer_expr_ty(cur, env);
                    let mut acc_weak_int = matches!(&cur.kind, ExprKind::Int(_))
                        || matches!(&cur.kind, ExprKind::UnOp(UnOp::Neg, inner) if matches!(&inner.kind, ExprKind::Int(_)));
                    let mut acc_weak_float = matches!(&cur.kind, ExprKind::Float(_))
                        || matches!(&cur.kind, ExprKind::UnOp(UnOp::Neg, inner) if matches!(&inner.kind, ExprKind::Float(_)));
                    for r in steps.into_iter().rev() {
                        let r_ty = self.infer_expr_ty(r, env);
                        if acc_weak_int {
                            if let Some(rt) = r_ty.as_ref().filter(|t| t.is_integer()) {
                                acc_ty = Some(rt.clone());
                                acc_weak_int = false;
                                continue;
                            }
                        }
                        if acc_weak_float {
                            if let Some(rt) = r_ty.as_ref().filter(|t| t.is_float()) {
                                acc_ty = Some(rt.clone());
                                acc_weak_float = false;
                                continue;
                            }
                        }
                        if acc_ty.is_none() {
                            acc_ty = r_ty;
                            acc_weak_int = false;
                            acc_weak_float = false;
                        }
                    }
                    acc_ty
                }
            },
            ExprKind::ArrayLit(es) => {
                let elem = self.infer_expr_ty(es.first()?, env)?;
                Some(Type::Array(Box::new(elem), es.len()))
            }
            ExprKind::ArrayRepeat(e, n) => {
                let elem = self.infer_expr_ty(e, env)?;
                Some(Type::Array(Box::new(elem), *n))
            }
            ExprKind::ArrayRepeatConst(e, n) => {
                let elem = self.infer_expr_ty(e, env)?;
                Some(Type::NamedArray(Box::new(elem), n.clone()))
            }
            ExprKind::Index(a, _) => {
                let ty = self.infer_expr_ty(a, env)?;
                elem_ty(&ty).or_else(|| {
                    SpecRead::Sequence.result(self.collection_type(&ty, CollectionKind::Vector))
                })
            }
            ExprKind::FieldAccess(base, field) => {
                let bty = self.infer_expr_ty(base, env)?;
                self.lookup_field_ty(&bty, field)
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
                } else if tuple_arity(name) == Some(fields.len()) {
                    Some(Type::Generic {
                        name: name.clone(),
                        args: fields
                            .iter()
                            .map(|(_, v)| self.infer_expr_ty(v, env))
                            .collect::<Option<_>>()?,
                    })
                } else if let Some(decl) = self.lookup_struct(name) {
                    if !decl.type_params.is_empty() {
                        let mut subst = HashMap::new();
                        for (fname, fexpr) in fields {
                            if let Some((_, fty)) = decl.fields.iter().find(|(k, _)| k == fname) {
                                if let Some(aty) = self.infer_expr_ty(fexpr, env) {
                                    unify_type_params(fty, &aty, &mut subst);
                                }
                            }
                        }
                        if decl.type_params.iter().all(|tp| subst.contains_key(tp)) {
                            let inferred = decl
                                .type_params
                                .iter()
                                .map(|tp| subst[tp].clone())
                                .collect();
                            return Some(Type::Generic {
                                name: name.clone(),
                                args: inferred,
                            });
                        }
                    }
                    Some(Type::Struct(name.clone()))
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
                if enum_name.is_empty() {
                    None
                } else if !type_args.is_empty() {
                    Some(Type::Generic {
                        name: enum_name.clone(),
                        args: type_args.clone(),
                    })
                } else if let Some(decl) = self.lookup_enum(enum_name) {
                    if !decl.type_params.is_empty() {
                        if let Some(pexpr) = payload.as_deref() {
                            if let Some(raw_pty) = decl
                                .variants
                                .iter()
                                .find(|v| v.name == *variant)
                                .and_then(|v| v.payload.as_ref())
                            {
                                let mut subst = HashMap::new();
                                if let Some(aty) = self.infer_expr_ty(pexpr, env) {
                                    unify_type_params(raw_pty, &aty, &mut subst);
                                }
                                if decl.type_params.iter().all(|tp| subst.contains_key(tp)) {
                                    let inferred = decl
                                        .type_params
                                        .iter()
                                        .map(|tp| subst[tp].clone())
                                        .collect();
                                    return Some(Type::Generic {
                                        name: enum_name.clone(),
                                        args: inferred,
                                    });
                                }
                            }
                        }
                    }
                    Some(Type::Enum(enum_name.clone()))
                } else {
                    Some(Type::Enum(enum_name.clone()))
                }
            }
            ExprKind::NewResource { name, state } => Some(Type::Resource {
                name: name.clone(),
                state: state.clone(),
            }),
            ExprKind::Call {
                callee,
                args,
                type_args,
            } => {
                if callee == INVOKE_METHOD {
                    return Some(type_args.first()?.stored_signature()?.result.ty);
                }
                if let Some(result) = self.stored.borrow().results.get(callee) {
                    return Some(result.clone());
                }
                if let Some(local) = env.get(callee) {
                    return match local {
                        super::LocalType::Callback { result, .. } => result.clone(),
                        super::LocalType::Value(_) | super::LocalType::Constant(_) => None,
                    };
                }
                if env.proof && crate::proof::builtin(callee) {
                    let source = args
                        .first()
                        .and_then(|arg| self.proof_source(callee, arg, env));
                    return crate::proof::result(callee, source, None);
                }
                if callee == "slice.from_str" {
                    return Some(Type::Slice(Box::new(Type::U8)));
                }
                match callee.as_str() {
                    "wrapping_add" | "wrapping_sub" | "wrapping_mul" | "sat_sub" | "min"
                    | "max"
                        if !self.fn_sigs.contains_key(callee) =>
                    {
                        let [lhs, rhs] = args.as_slice() else {
                            return None;
                        };
                        let first = if matches!(lhs.kind, ExprKind::Int(_)) {
                            rhs
                        } else {
                            lhs
                        };
                        return self.infer_expr_ty(first, env).filter(Type::is_integer);
                    }
                    "bits_i64_to_u64" => return Some(Type::U64),
                    "math.sqrt_f64" => return Some(Type::F64),
                    "bits.popcount" | "bits.clz" | "bits.ctz" => return Some(Type::I64),
                    "bits_u64_to_i64" | "fmt.float_byte" | "slice.len" | "slice.load_i64" => {
                        return Some(Type::I64)
                    }
                    "slice.load_u8" => return Some(Type::U8),
                    "slice.from_buf" => return Some(Type::Slice(Box::new(Type::U8))),
                    "slice.from_array" => {
                        let elem = elem_ty(&self.infer_expr_ty(args.first()?, env)?)?;
                        return Some(Type::Slice(Box::new(elem)));
                    }
                    "slice.sub" | "slice.subslice" => {
                        return self.infer_expr_ty(args.first()?, env);
                    }
                    "slice.get" => {
                        return elem_ty(&self.infer_expr_ty(args.first()?, env)?);
                    }
                    "mem.slice" => {
                        return Some(Type::Slice(Box::new(type_args.first()?.clone())));
                    }
                    _ => {}
                }
                if let Some(rest) = callee.strip_prefix("__iface::") {
                    if let Some((iname, mname)) = rest.rsplit_once("::") {
                        let iface = self
                            .ifaces
                            .get(iname)
                            .or_else(|| self.ifaces.get(strip_qualifier(iname)))?;
                        let m = iface.methods.iter().find(|m| m.name == mname)?;
                        let mut subst = HashMap::new();
                        if let Some(self_ty) = type_args.first() {
                            subst.insert("Self".to_string(), self_ty.clone());
                        }
                        for (tp, ta) in iface.type_params.iter().zip(type_args.iter().skip(1)) {
                            subst.insert(tp.clone(), ta.clone());
                        }
                        return Some(substitute_type(&m.ret_ty, &subst));
                    }
                }
                let registry = self.stored.borrow();
                let sig = self
                    .fn_sigs
                    .get(callee)
                    .or_else(|| registry.signatures.get(callee))?;
                let mut subst = HashMap::new();
                for (tp, ta) in sig.type_params.iter().zip(type_args.iter()) {
                    subst.insert(tp.clone(), ta.clone());
                }
                if subst.len() < sig.type_params.len() {
                    for (pty, arg) in sig.param_tys.iter().zip(args.iter()) {
                        if let Some(aty) = self.infer_expr_ty(arg, env) {
                            unify_type_params(pty, &aty, &mut subst);
                        }
                    }
                    if !sig.type_bounds.is_empty() {
                        self.infer_callback_args(sig, args, env, &mut subst);
                    }
                }
                self.sanitize_expected_for_callee(
                    substitute_type(&sig.ret_ty, &subst),
                    &sig.type_params,
                    &subst,
                )
            }
            ExprKind::IfExpr {
                then_body,
                else_body,
                ..
            } => self
                .infer_block_tail_ty(then_body, env)
                .or_else(|| self.infer_block_tail_ty(else_body, env)),
            ExprKind::MatchExpr { scrutinee, arms } => {
                let scr_ty = self.infer_expr_ty(scrutinee, env);
                self.infer_arms_ty(scr_ty.as_ref(), arms, env)
            }
            ExprKind::Try(inner) => match self.infer_expr_ty(inner, env) {
                Some(Type::Generic { name, args })
                    if matches!(strip_qualifier(&name), "Option" | "Result") =>
                {
                    args.into_iter().next()
                }
                _ => None,
            },
            _ => None,
        }
    }

    pub(super) fn infer_arms_ty(
        &self,
        scr_ty: Option<&Type>,
        arms: &[MatchArm],
        env: &super::LocalTypes,
    ) -> Option<Type> {
        arms.iter().find_map(|arm| {
            let mut arm_env = env.clone();
            self.bind_arm(&mut arm_env, arm, scr_ty);
            self.infer_block_tail_ty(&arm.body, &arm_env)
        })
    }

    fn infer_block_tail_ty(&self, body: &[Stmt], env: &super::LocalTypes) -> Option<Type> {
        self.infer_block_result(body, env, false)
    }

    fn infer_block_result(
        &self,
        body: &[Stmt],
        env: &super::LocalTypes,
        closure: bool,
    ) -> Option<Type> {
        let mut local_env = env.clone();
        let len = body.len();
        for (idx, stmt) in body.iter().enumerate() {
            if idx + 1 == len {
                let e = match &stmt.kind {
                    StmtKind::Expr(e) => e,
                    StmtKind::Return(e) if closure => e,
                    _ => return None,
                };
                return self
                    .infer_expr_ty(e, &local_env)
                    .filter(|ty| *ty != Type::Infer);
            }
            match &stmt.kind {
                StmtKind::GhostLet {
                    name,
                    ty,
                    value,
                    update: false,
                }
                | StmtKind::Let {
                    name, ty, value, ..
                } => {
                    let t = if self.needs_binding_inference(ty) {
                        self.infer_expr_ty(value, &local_env)
                            .or_else(|| Some(ty.clone()))
                    } else {
                        Some(ty.clone())
                    };
                    self.bind_initializer(&mut local_env, name, value, t);
                }
                StmtKind::LetMatch {
                    name,
                    ty,
                    scrutinee,
                    arms,
                    ..
                } => {
                    let t = if *ty == Type::Infer {
                        let scr_ty = self.infer_expr_ty(scrutinee, &local_env);
                        self.infer_arms_ty(scr_ty.as_ref(), arms, &local_env)
                    } else {
                        Some(ty.clone())
                    };
                    bind_ty(&mut local_env, name, t);
                }
                _ => {}
            }
        }
        None
    }

    pub(super) fn sanitize_expected_for_callee(
        &self,
        ty: Type,
        callee_tps: &[String],
        subst: &HashMap<String, Type>,
    ) -> Option<Type> {
        if callee_tps.is_empty() {
            return Some(ty);
        }
        let unbound: HashSet<&str> = callee_tps
            .iter()
            .filter(|tp| !subst.contains_key(tp.as_str()))
            .map(String::as_str)
            .collect();
        if unbound.is_empty() {
            return Some(ty);
        }
        match ty {
            Type::Generic { name, mut args } if tuple_arity(&name).is_some() => {
                for arg in &mut args {
                    if ty_mentions_any_tp(arg, &unbound) {
                        *arg = self
                            .sanitize_expected_for_callee(
                                std::mem::replace(arg, Type::Infer),
                                callee_tps,
                                subst,
                            )
                            .unwrap_or(Type::Infer);
                    }
                }
                Some(Type::Generic { name, args })
            }
            Type::Generic { name, args }
                if args.iter().any(|a| ty_mentions_any_tp(a, &unbound)) =>
            {
                if self.lookup_enum(&name).is_some() {
                    Some(Type::Enum(name))
                } else {
                    None
                }
            }
            other if ty_mentions_any_tp(&other, &unbound) => None,
            other => Some(other),
        }
    }
}
