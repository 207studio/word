use crate::struct_ssa::RetFields;
use crate::struct_ssa::StructTy;
use crate::smt_bridge::Obligation;
use std::collections::{BTreeMap, HashMap};
use word_ast::ast::*;
use word_smt::{Formula, LinExpr};

use crate::own::children;
use crate::shapes::type_key;
use crate::state::VerifyState;
use crate::summary::{field_path, field_root};
use crate::Verifier;

const DEFINITION_LIMIT: usize = 8;

fn join(prefix: &str, field: &str) -> String {
    if prefix.is_empty() {
        field.to_string()
    } else {
        format!("{}.{}", prefix, field)
    }
}

fn returned_definition(e: &Expr) -> Option<&Expr> {
    let is_ret = |x: &Expr| matches!(&x.kind, ExprKind::Var(n) if n == "ret");
    match &e.kind {
        ExprKind::BinOp(BinOp::And, l, r) => returned_definition(l).or_else(|| returned_definition(r)),
        ExprKind::BinOp(BinOp::Eq, l, r) if is_ret(l) => Some(r),
        ExprKind::BinOp(BinOp::Eq, l, r) if is_ret(r) => Some(l),
        _ => None,
    }
}

impl<'a> Verifier<'a> {
    fn lookup_sig(&self, crate_name: &str, callee: &str) -> Option<&FnDecl> {
        if !callee.contains("::") && !crate_name.is_empty() {
            if let Some(sig) = self.fn_sigs.get(&format!("{}::{}", crate_name, callee)) {
                return Some(sig);
            }
        }
        self.fn_sigs.get(callee).map(|s| &**s)
    }

    /// The call-free expression a pure, unconditional `ens ret == ..` function denotes in a contract.
    pub(crate) fn definition_of(&self, crate_name: &str, callee: &str, args: &[Expr], depth: usize) -> Option<Expr> {
        if depth > DEFINITION_LIMIT {
            return None;
        }
        let sig = self.lookup_sig(crate_name, callee)?;
        let pure = sig.ret_ownership == Ownership::Copy
            && !sig.is_extern_c
            && sig.effects.is_empty()
            && sig.requires.is_empty()
            && (sig.ret_ty.is_integer() || sig.ret_ty == Type::Bool)
            && sig.params.len() == args.len()
            && sig.params.iter().all(|p| {
                p.refinement.is_none()
                    && match p.ownership {
                        Ownership::View => true,
                        Ownership::Inout => false,
                        _ => p.ty.is_integer() || p.ty == Type::Bool,
                    }
            });
        if !pure {
            return None;
        }
        let body = sig.ensures.iter().find_map(returned_definition)?;
        self.instantiate(body, sig, crate_name, args, depth)
    }

    fn instantiate(&self, e: &Expr, sig: &FnDecl, caller: &str, args: &[Expr], depth: usize) -> Option<Expr> {
        if depth > DEFINITION_LIMIT {
            return None;
        }
        let kind = match &e.kind {
            ExprKind::Int(_) | ExprKind::Bool(_) => e.kind.clone(),
            ExprKind::UnOp(op, x) => ExprKind::UnOp(*op, Box::new(self.instantiate(x, sig, caller, args, depth + 1)?)),
            ExprKind::BinOp(op @ (BinOp::Add | BinOp::Sub | BinOp::Mul), l, r) => ExprKind::BinOp(
                *op,
                Box::new(self.instantiate(l, sig, caller, args, depth + 1)?),
                Box::new(self.instantiate(r, sig, caller, args, depth + 1)?),
            ),
            ExprKind::Var(_) | ExprKind::FieldAccess(..) => {
                let path = field_path(e)?;
                let mut segments = path.split('.');
                let root = segments.next()?;
                match sig.params.iter().position(|p| p.name == root) {
                    Some(i) => {
                        let mut out = self.expand_calls(args.get(i)?, caller, depth + 1)?;
                        let fields: Vec<&str> = segments.collect();
                        if !fields.is_empty() {
                            field_path(&out)?;
                        }
                        for field in fields {
                            out = Expr { kind: ExprKind::FieldAccess(Box::new(out), field.to_string()), span: e.span };
                        }
                        return Some(out);
                    }
                    None => match self.const_env.get(&path)? {
                        crate::state::ConstVal::Int(v) => ExprKind::Int(i64::try_from(*v).ok()?),
                        crate::state::ConstVal::Bool(b) => ExprKind::Bool(*b),
                        crate::state::ConstVal::Float(_) => return None,
                    },
                }
            }
            ExprKind::Call { callee, args: inner, .. } => {
                let inner: Option<Vec<Expr>> = inner
                    .iter()
                    .map(|a| self.instantiate(a, sig, caller, args, depth + 1))
                    .collect();
                return self.definition_of(&sig.crate_name, callee, &inner?, depth + 1);
            }
            _ => return None,
        };
        Some(Expr { kind, span: e.span })
    }

    fn expand_calls(&self, e: &Expr, crate_name: &str, depth: usize) -> Option<Expr> {
        let kind = match &e.kind {
            ExprKind::Call { callee, args, .. } if callee != "slice.len" && callee != "str.len" => {
                return self.definition_of(crate_name, callee, args, depth + 1);
            }
            ExprKind::UnOp(op, x) => ExprKind::UnOp(*op, Box::new(self.expand_calls(x, crate_name, depth)?)),
            ExprKind::BinOp(op, l, r) => ExprKind::BinOp(
                *op,
                Box::new(self.expand_calls(l, crate_name, depth)?),
                Box::new(self.expand_calls(r, crate_name, depth)?),
            ),
            _ => e.kind.clone(),
        };
        Some(Expr { kind, span: e.span })
    }

    fn prefix_struct_expr(
        e: &Expr,
        prefix: &Expr,
        decl: &StructDecl,
    ) -> Expr {
        let is_member = |n: &str| {
            decl.fields.iter().any(|(f, _)| f == n) || decl.models.iter().any(|m| m.name == n)
        };
        let kind = match &e.kind {
            ExprKind::Var(n) if is_member(n) => {
                ExprKind::FieldAccess(Box::new(prefix.clone()), n.clone())
            }
            ExprKind::FieldAccess(base, field) => {
                ExprKind::FieldAccess(Box::new(Self::prefix_struct_expr(base, prefix, decl)), field.clone())
            }
            ExprKind::UnOp(op, x) => {
                ExprKind::UnOp(*op, Box::new(Self::prefix_struct_expr(x, prefix, decl)))
            }
            ExprKind::BinOp(op, l, r) => ExprKind::BinOp(
                *op,
                Box::new(Self::prefix_struct_expr(l, prefix, decl)),
                Box::new(Self::prefix_struct_expr(r, prefix, decl)),
            ),
            ExprKind::Cast(x, ty) => {
                ExprKind::Cast(Box::new(Self::prefix_struct_expr(x, prefix, decl)), ty.clone())
            }
            ExprKind::Call { callee, type_args, args } => ExprKind::Call {
                callee: callee.clone(),
                type_args: type_args.clone(),
                args: args
                    .iter()
                    .map(|a| Self::prefix_struct_expr(a, prefix, decl))
                    .collect(),
            },
            _ => e.kind.clone(),
        };
        Expr { kind, span: e.span }
    }

    pub(crate) fn expand_model_chain(
        &self,
        crate_name: &str,
        root_ty: &Type,
        root_expr: &Expr,
        segs: &[&str],
        depth: usize,
    ) -> Option<(Type, Expr)> {
        let mut visiting = std::collections::HashSet::new();
        self.expand_model_chain_inner(crate_name, root_ty, root_expr, segs, depth, &mut visiting)
    }

    fn expand_model_chain_inner(
        &self,
        crate_name: &str,
        root_ty: &Type,
        root_expr: &Expr,
        segs: &[&str],
        depth: usize,
        visiting: &mut std::collections::HashSet<(String, String)>,
    ) -> Option<(Type, Expr)> {
        if depth > DEFINITION_LIMIT || segs.is_empty() {
            return None;
        }
        let mut cur_ty = root_ty.clone();
        let mut cur_expr = root_expr.clone();
        for (idx, seg) in segs.iter().enumerate() {
            let Type::Struct(sname) = &cur_ty else {
                return None;
            };
            let decl = self.types.struct_decl(crate_name, sname)?;
            if let Some(m) = decl.models.iter().find(|m| m.name == *seg) {
                let cycle_key = (decl.name.clone(), m.name.clone());
                if !visiting.insert(cycle_key.clone()) {
                    return None;
                }
                let prefixed = Self::prefix_struct_expr(&m.expr, &cur_expr, decl);
                let expanded = self.expand_models_in_expr_inner(
                    &decl.crate_name,
                    root_ty,
                    root_expr,
                    &prefixed,
                    depth + 1,
                    visiting,
                );
                let result = match expanded {
                    Some(exp) if idx + 1 == segs.len() => Some((m.ty.clone(), exp)),
                    Some(exp) => self.expand_model_chain_inner(
                        &decl.crate_name,
                        &m.ty,
                        &exp,
                        &segs[idx + 1..],
                        depth + 1,
                        visiting,
                    ),
                    None => None,
                };
                visiting.remove(&cycle_key);
                return result;
            }
            let (_, fty) = decl.fields.iter().find(|(n, _)| n == seg)?;
            cur_expr = Expr {
                kind: ExprKind::FieldAccess(Box::new(cur_expr), (*seg).to_string()),
                span: root_expr.span,
            };
            cur_ty = fty.clone();
        }
        None
    }

    fn expand_models_in_expr_inner(
        &self,
        crate_name: &str,
        root_ty: &Type,
        root_expr: &Expr,
        e: &Expr,
        depth: usize,
        visiting: &mut std::collections::HashSet<(String, String)>,
    ) -> Option<Expr> {
        if depth > DEFINITION_LIMIT {
            return None;
        }
        if let Some(path) = field_path(e) {
            if let Some(root_name) = field_path(root_expr) {
                if let Some(rest) = path.strip_prefix(&format!("{}.", root_name)) {
                    let segs: Vec<&str> = rest.split('.').collect();
                    if self.path_hits_model(crate_name, root_ty, &segs) {
                        let (_, expanded) = self.expand_model_chain_inner(
                            crate_name,
                            root_ty,
                            root_expr,
                            &segs,
                            depth + 1,
                            visiting,
                        )?;
                        return Some(expanded);
                    }
                }
            }
        }
        let kind = match &e.kind {
            ExprKind::UnOp(op, x) => ExprKind::UnOp(
                *op,
                Box::new(self.expand_models_in_expr_inner(
                    crate_name,
                    root_ty,
                    root_expr,
                    x,
                    depth + 1,
                    visiting,
                )?),
            ),
            ExprKind::BinOp(op, l, r) => ExprKind::BinOp(
                *op,
                Box::new(self.expand_models_in_expr_inner(
                    crate_name,
                    root_ty,
                    root_expr,
                    l,
                    depth + 1,
                    visiting,
                )?),
                Box::new(self.expand_models_in_expr_inner(
                    crate_name,
                    root_ty,
                    root_expr,
                    r,
                    depth + 1,
                    visiting,
                )?),
            ),
            ExprKind::Cast(x, ty) => ExprKind::Cast(
                Box::new(self.expand_models_in_expr_inner(
                    crate_name,
                    root_ty,
                    root_expr,
                    x,
                    depth + 1,
                    visiting,
                )?),
                ty.clone(),
            ),
            ExprKind::Call {
                callee,
                args,
                type_args,
            } => {
                let mut new_args = Vec::with_capacity(args.len());
                for a in args {
                    new_args.push(self.expand_models_in_expr_inner(
                        crate_name,
                        root_ty,
                        root_expr,
                        a,
                        depth + 1,
                        visiting,
                    )?);
                }
                ExprKind::Call {
                    callee: callee.clone(),
                    args: new_args,
                    type_args: type_args.clone(),
                }
            }
            ExprKind::Index(a, i) => ExprKind::Index(
                Box::new(self.expand_models_in_expr_inner(
                    crate_name,
                    root_ty,
                    root_expr,
                    a,
                    depth + 1,
                    visiting,
                )?),
                Box::new(self.expand_models_in_expr_inner(
                    crate_name,
                    root_ty,
                    root_expr,
                    i,
                    depth + 1,
                    visiting,
                )?),
            ),
            ExprKind::ArrayLit(xs) => {
                let mut out = Vec::with_capacity(xs.len());
                for x in xs {
                    out.push(self.expand_models_in_expr_inner(
                        crate_name,
                        root_ty,
                        root_expr,
                        x,
                        depth + 1,
                        visiting,
                    )?);
                }
                ExprKind::ArrayLit(out)
            }
            ExprKind::ArrayRepeat(x, n) => ExprKind::ArrayRepeat(
                Box::new(self.expand_models_in_expr_inner(
                    crate_name,
                    root_ty,
                    root_expr,
                    x,
                    depth + 1,
                    visiting,
                )?),
                *n,
            ),
            ExprKind::ArrayRepeatConst(x, c) => ExprKind::ArrayRepeatConst(
                Box::new(self.expand_models_in_expr_inner(
                    crate_name,
                    root_ty,
                    root_expr,
                    x,
                    depth + 1,
                    visiting,
                )?),
                c.clone(),
            ),
            ExprKind::StructLit {
                name,
                fields,
                type_args,
            } => {
                let mut out = Vec::with_capacity(fields.len());
                for (fname, fval) in fields {
                    out.push((
                        fname.clone(),
                        self.expand_models_in_expr_inner(
                            crate_name,
                            root_ty,
                            root_expr,
                            fval,
                            depth + 1,
                            visiting,
                        )?,
                    ));
                }
                ExprKind::StructLit {
                    name: name.clone(),
                    fields: out,
                    type_args: type_args.clone(),
                }
            }
            ExprKind::EnumVariant {
                enum_name,
                variant,
                payload,
                type_args,
            } => ExprKind::EnumVariant {
                enum_name: enum_name.clone(),
                variant: variant.clone(),
                payload: match payload {
                    Some(p) => Some(Box::new(self.expand_models_in_expr_inner(
                        crate_name,
                        root_ty,
                        root_expr,
                        p,
                        depth + 1,
                        visiting,
                    )?)),
                    None => None,
                },
                type_args: type_args.clone(),
            },
            _ => e.kind.clone(),
        };
        Some(Expr { kind, span: e.span })
    }

    fn path_hits_model(&self, crate_name: &str, root_ty: &Type, segs: &[&str]) -> bool {
        let mut cur_ty = root_ty.clone();
        for seg in segs {
            let Type::Struct(sname) = &cur_ty else {
                return false;
            };
            let Some(decl) = self.types.struct_decl(crate_name, sname) else {
                return false;
            };
            if decl.models.iter().any(|m| m.name == *seg) {
                return true;
            }
            let Some((_, fty)) = decl.fields.iter().find(|(n, _)| n == seg) else {
                return false;
            };
            cur_ty = fty.clone();
        }
        false
    }

    /// Resolves a dotted path like `xs.len` or `ret.len` against `st.var_types` / `ret_ty`
    /// if it traverses an `opaque struct` `model` property.
    pub(crate) fn resolve_model_path(
        &self,
        st: &VerifyState,
        ret_ty: Option<&Type>,
        path: &str,
        span: Span,
    ) -> Option<(Type, Expr)> {
        let mut parts = path.split('.');
        let root = parts.next()?;
        let segs: Vec<&str> = parts.collect();
        if segs.is_empty() {
            return None;
        }
        let root_ty = if root == "ret" {
            ret_ty.cloned()?
        } else {
            st.var_types.get(root).cloned()?
        };
        let root_expr = Expr {
            kind: ExprKind::Var(root.to_string()),
            span,
        };
        self.expand_model_chain(&st.crate_name, &root_ty, &root_expr, &segs, 0)
    }

    fn expand_decl_models(&self, decl: &StructDecl, e: &Expr, depth: usize) -> Option<Expr> {
        if depth > DEFINITION_LIMIT {
            return None;
        }
        if let Some(path) = field_path(e) {
            let segs: Vec<&str> = path.split('.').collect();
            if let Some(first) = segs.first() {
                if let Some(m) = decl.models.iter().find(|m| m.name == *first) {
                    if segs.len() == 1 {
                        return self.expand_decl_models(decl, &m.expr, depth + 1);
                    }
                    return None;
                }
                if let Some((_, fty)) = decl.fields.iter().find(|(n, _)| n == first) {
                    if segs.len() > 1 {
                        let root_expr = Expr {
                            kind: ExprKind::Var((*first).to_string()),
                            span: e.span,
                        };
                        if let Some((_, expanded)) =
                            self.expand_model_chain(&decl.crate_name, fty, &root_expr, &segs[1..], depth + 1)
                        {
                            return Some(expanded);
                        }
                    }
                }
            }
            return Some(e.clone());
        }
        let kind = match &e.kind {
            ExprKind::UnOp(op, x) => {
                ExprKind::UnOp(*op, Box::new(self.expand_decl_models(decl, x, depth + 1)?))
            }
            ExprKind::BinOp(op, l, r) => ExprKind::BinOp(
                *op,
                Box::new(self.expand_decl_models(decl, l, depth + 1)?),
                Box::new(self.expand_decl_models(decl, r, depth + 1)?),
            ),
            ExprKind::Cast(x, ty) => {
                ExprKind::Cast(Box::new(self.expand_decl_models(decl, x, depth + 1)?), ty.clone())
            }
            ExprKind::Call {
                callee,
                args,
                type_args,
            } => {
                let mut new_args = Vec::with_capacity(args.len());
                for a in args {
                    new_args.push(self.expand_decl_models(decl, a, depth + 1)?);
                }
                ExprKind::Call {
                    callee: callee.clone(),
                    args: new_args,
                    type_args: type_args.clone(),
                }
            }
            ExprKind::Index(a, i) => ExprKind::Index(
                Box::new(self.expand_decl_models(decl, a, depth + 1)?),
                Box::new(self.expand_decl_models(decl, i, depth + 1)?),
            ),
            _ => e.kind.clone(),
        };
        Some(Expr { kind, span: e.span })
    }

    /// Rejects cross-crate contracts (`req`/`ens`/`inv`) that access private fields of an
    /// `opaque struct` instead of its public `model` properties.
    pub(crate) fn check_contract_opaque_privacy(
        &mut self,
        f: &FnDecl,
        st: &VerifyState,
        ret_ty: &Type,
        expr: &Expr,
    ) {
        self.check_contract_opaque_privacy_with_v(f, st, ret_ty, None, expr);
    }

    fn infer_contract_expr_ty(
        &self,
        f: &FnDecl,
        st: &VerifyState,
        ret_ty: &Type,
        v_ty: Option<&Type>,
        expr: &Expr,
    ) -> Option<Type> {
        match &expr.kind {
            ExprKind::Var(root) => {
                if root == "v" {
                    v_ty.cloned().or_else(|| st.var_types.get(root).cloned())
                } else if root == "ret" {
                    Some(ret_ty.clone())
                } else {
                    st.var_types.get(root).cloned()
                }
            }
            ExprKind::Index(arr, _) => {
                match self.infer_contract_expr_ty(f, st, ret_ty, v_ty, arr)? {
                    Type::Array(e, _) | Type::NamedArray(e, _) | Type::Slice(e) => Some(*e),
                    _ => None,
                }
            }
            ExprKind::StructLit { name, fields, type_args } => {
                if !type_args.is_empty() {
                    Some(Type::Generic {
                        name: name.clone(),
                        args: type_args.clone(),
                    })
                } else if let Some(decl) = self.types.struct_decl(&f.crate_name, name) {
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
            ExprKind::EnumVariant { enum_name, variant, payload, type_args } => {
                if !type_args.is_empty() {
                    Some(Type::Generic {
                        name: enum_name.clone(),
                        args: type_args.clone(),
                    })
                } else if let Some(decl) = self.types.enum_decl(&f.crate_name, enum_name) {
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
                            if let Some(aty) = self.infer_contract_expr_ty(f, st, ret_ty, v_ty, pexpr) {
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
            ExprKind::Try(inner) => match self.infer_contract_expr_ty(f, st, ret_ty, v_ty, inner)? {
                Type::Generic { args, .. } => args.into_iter().next(),
                _ => None,
            },
            ExprKind::Call { callee, args, type_args } => {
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
                let sig = self.resolve_call_sig(f, callee, type_args)?;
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
            ExprKind::IfExpr { then_body, else_body, .. } => self
                .infer_contract_block_ty(f, st, ret_ty, v_ty, then_body)
                .or_else(|| self.infer_contract_block_ty(f, st, ret_ty, v_ty, else_body)),
            ExprKind::MatchExpr { scrutinee, arms } => {
                let scr_ty = self.infer_contract_expr_ty(f, st, ret_ty, v_ty, scrutinee);
                arms.iter().find_map(|a| {
                    let mut arm_st = st.clone();
                    self.bind_contract_arm_payload(&f.crate_name, &mut arm_st.var_types, scr_ty.as_ref(), a);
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
                let decl = self.types.struct_decl(&f.crate_name, &sname)?;
                let map: HashMap<String, Type> = decl
                    .type_params
                    .iter()
                    .cloned()
                    .zip(targs)
                    .collect();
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

    fn bind_contract_arm_payload(
        &self,
        crate_name: &str,
        var_types: &mut HashMap<String, Type>,
        scr_ty: Option<&Type>,
        arm: &MatchArm,
    ) {
        let (Some(bname), Some(pat)) = (&arm.binding, &arm.pattern) else {
            return;
        };
        let ExprKind::EnumVariant { enum_name, variant, type_args, .. } = &pat.kind else {
            return;
        };
        let (ename, targs) = match scr_ty {
            Some(Type::Enum(n)) => (n.as_str(), Vec::new()),
            Some(Type::Generic { name, args }) => (name.as_str(), args.clone()),
            _ => (enum_name.as_str(), type_args.clone()),
        };
        let Some(decl) = self.types.enum_decl(crate_name, ename) else {
            return;
        };
        let map: HashMap<String, Type> = decl
            .type_params
            .iter()
            .cloned()
            .zip(targs)
            .collect();
        if let Some(pty) = decl
            .variants
            .iter()
            .find(|v| v.name == *variant)
            .and_then(|v| v.payload.as_ref())
        {
            var_types.insert(bname.clone(), subst_inv_ty(pty, &map));
        }
    }

    fn infer_contract_block_ty(
        &self,
        f: &FnDecl,
        st: &VerifyState,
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
                StmtKind::Let { name, ty, value, .. } => {
                    let eff = if *ty == Type::Infer {
                        self.infer_contract_expr_ty(f, &local_st, ret_ty, v_ty, value)
                            .unwrap_or(Type::Infer)
                    } else {
                        ty.clone()
                    };
                    local_st.var_types.insert(name.clone(), eff);
                }
                StmtKind::LetMatch { name, ty, scrutinee, arms, .. } => {
                    let eff = if *ty == Type::Infer {
                        let scr_ty = self.infer_contract_expr_ty(f, &local_st, ret_ty, v_ty, scrutinee);
                        arms.iter()
                            .find_map(|a| {
                                let mut arm_st = local_st.clone();
                                self.bind_contract_arm_payload(&f.crate_name, &mut arm_st.var_types, scr_ty.as_ref(), a);
                                self.infer_contract_block_ty(f, &arm_st, ret_ty, v_ty, &a.body)
                            })
                            .unwrap_or(Type::Infer)
                    } else {
                        ty.clone()
                    };
                    local_st.var_types.insert(name.clone(), eff);
                }
                _ => {}
            }
        }
        None
    }

    fn infer_struct_expr_ty(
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
            ExprKind::StructLit { name, fields, type_args } => {
                if !type_args.is_empty() {
                    Some(Type::Generic {
                        name: name.clone(),
                        args: type_args.clone(),
                    })
                } else if let Some(decl) = self.types.struct_decl(&owner.crate_name, name) {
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
            ExprKind::EnumVariant { enum_name, variant, payload, type_args } => {
                if !type_args.is_empty() {
                    Some(Type::Generic {
                        name: enum_name.clone(),
                        args: type_args.clone(),
                    })
                } else if let Some(decl) = self.types.enum_decl(&owner.crate_name, enum_name) {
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
            ExprKind::Call { callee, args, type_args } => {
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
                let sig = if !callee.contains("::") && !owner.crate_name.is_empty() {
                    self.fn_sigs
                        .get(&format!("{}::{}", owner.crate_name, callee))
                        .or_else(|| self.fn_sigs.get(callee))
                } else {
                    self.fn_sigs.get(callee)
                }?;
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
            ExprKind::IfExpr { then_body, else_body, .. } => self
                .infer_struct_block_ty(owner, locals, then_body)
                .or_else(|| self.infer_struct_block_ty(owner, locals, else_body)),
            ExprKind::MatchExpr { scrutinee, arms } => {
                let scr_ty = self.infer_struct_expr_ty(owner, locals, scrutinee);
                arms.iter().find_map(|a| {
                    let mut arm_locals = locals.clone();
                    self.bind_contract_arm_payload(&owner.crate_name, &mut arm_locals, scr_ty.as_ref(), a);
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
                let decl = self.types.struct_decl(&owner.crate_name, &sname)?;
                let map: HashMap<String, Type> = decl
                    .type_params
                    .iter()
                    .cloned()
                    .zip(targs)
                    .collect();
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

    fn infer_struct_block_ty(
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
                StmtKind::Let { name, ty, value, .. } => {
                    let eff = if *ty == Type::Infer {
                        self.infer_struct_expr_ty(owner, &local, value)
                            .unwrap_or(Type::Infer)
                    } else {
                        ty.clone()
                    };
                    local.insert(name.clone(), eff);
                }
                StmtKind::LetMatch { name, ty, scrutinee, arms, .. } => {
                    let eff = if *ty == Type::Infer {
                        let scr_ty = self.infer_struct_expr_ty(owner, &local, scrutinee);
                        arms.iter()
                            .find_map(|a| {
                                let mut arm_locals = local.clone();
                                self.bind_contract_arm_payload(&owner.crate_name, &mut arm_locals, scr_ty.as_ref(), a);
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

    pub(crate) fn check_contract_opaque_privacy_with_v(
        &mut self,
        f: &FnDecl,
        st: &VerifyState,
        ret_ty: &Type,
        v_ty: Option<&Type>,
        root_expr: &Expr,
    ) {
        let mut work: Vec<&Expr> = vec![root_expr];
        while let Some(expr) = work.pop() {
            if let Some(path) = field_path(expr) {
                let mut parts = path.split('.');
                if let Some(root) = parts.next() {
                    let mut cur_ty = if root == "v" {
                        v_ty.cloned().or_else(|| st.var_types.get(root).cloned())
                    } else if root == "ret" {
                        Some(ret_ty.clone())
                    } else {
                        st.var_types.get(root).cloned()
                    };
                    for seg in parts {
                        let (sname, targs) = match cur_ty.clone() {
                            Some(Type::Struct(n)) => (n, Vec::new()),
                            Some(Type::Generic { name, args }) => (name, args),
                            _ => break,
                        };
                        let Some(decl) = self.types.struct_decl(&f.crate_name, &sname) else {
                            break;
                        };
                        let map: HashMap<String, Type> = decl
                            .type_params
                            .iter()
                            .cloned()
                            .zip(targs)
                            .collect();
                        if let Some(m) = decl.models.iter().find(|m| m.name == seg) {
                            cur_ty = Some(subst_inv_ty(&m.ty, &map));
                            continue;
                        }
                        if decl.is_opaque
                            && !decl.crate_name.is_empty()
                            && !f.crate_name.is_empty()
                            && decl.crate_name != f.crate_name
                            && decl.fields.iter().any(|(n, _)| n == seg)
                        {
                            self.emit_fn_diag(
                                f,
                                "E_OPAQUE_FIELD_IN_CONTRACT",
                                &expr.span,
                                format!(
                                    "contract in '{}' accesses private field `{}` of opaque struct `{}` from crate `{}`",
                                    f.name, seg, decl.name, decl.crate_name
                                ),
                                Some(format!("`{}` fields are private outside `{}`", decl.name, decl.crate_name)),
                                format!("expose a `model` property on `{}` and reference it instead of `.{}`", decl.name, seg),
                            );
                            break;
                        }
                        cur_ty = decl
                            .fields
                            .iter()
                            .find(|(n, _)| n == seg)
                            .map(|(_, t)| subst_inv_ty(t, &map));
                    }
                }
                continue;
            }
            if let ExprKind::FieldAccess(base, seg) = &expr.kind {
                if let Some(bty) = self.infer_contract_expr_ty(f, st, ret_ty, v_ty, base) {
                    let sname = match bty {
                        Type::Struct(n) | Type::Generic { name: n, .. } => Some(n),
                        _ => None,
                    };
                    if let Some(sname) = sname {
                        if let Some(decl) = self.types.struct_decl(&f.crate_name, &sname) {
                            if !decl.models.iter().any(|m| m.name == *seg)
                                && decl.is_opaque
                                && !decl.crate_name.is_empty()
                                && !f.crate_name.is_empty()
                                && decl.crate_name != f.crate_name
                                && decl.fields.iter().any(|(n, _)| n == seg)
                            {
                                self.emit_fn_diag(
                                    f,
                                    "E_OPAQUE_FIELD_IN_CONTRACT",
                                    &expr.span,
                                    format!(
                                        "contract in '{}' accesses private field `{}` of opaque struct `{}` from crate `{}`",
                                        f.name, seg, decl.name, decl.crate_name
                                    ),
                                    Some(format!("`{}` fields are private outside `{}`", decl.name, decl.crate_name)),
                                    format!("expose a `model` property on `{}` and reference it instead of `.{}`", decl.name, seg),
                                );
                                continue;
                            }
                        }
                    }
                }
            }
            if let ExprKind::BinOp(op @ (BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge), l, r) = &expr.kind {
                let lty = self.infer_contract_expr_ty(f, st, ret_ty, v_ty, l);
                let rty = self.infer_contract_expr_ty(f, st, ret_ty, v_ty, r);
                if let Some((why, hint)) = self.enum_comparison_error(&f.crate_name, *op, (lty.as_ref(), l), (rty.as_ref(), r)) {
                    self.enum_comparison_mismatch(f, expr, &why, hint);
                }
            }
            match &expr.kind {
                ExprKind::IfExpr { cond, then_body, else_body } => {
                    work.push(cond);
                    self.check_contract_stmts_opaque_privacy(f, st, ret_ty, v_ty, then_body);
                    self.check_contract_stmts_opaque_privacy(f, st, ret_ty, v_ty, else_body);
                }
                ExprKind::MatchExpr { scrutinee, arms } => {
                    work.push(scrutinee);
                    let scr_ty = self.infer_contract_expr_ty(f, st, ret_ty, v_ty, scrutinee);
                    for a in arms {
                        if let Some(p) = &a.pattern {
                            work.push(p);
                        }
                        let mut arm_st = st.clone();
                        self.bind_contract_arm_payload(&f.crate_name, &mut arm_st.var_types, scr_ty.as_ref(), a);
                        self.check_contract_stmts_opaque_privacy(f, &arm_st, ret_ty, v_ty, &a.body);
                    }
                }
                _ => {
                    let mut sub = Vec::new();
                    contract_child_exprs(expr, &mut sub);
                    work.extend(sub.into_iter().rev());
                }
            }
        }
    }

    fn check_contract_stmts_opaque_privacy(
        &mut self,
        f: &FnDecl,
        st: &VerifyState,
        ret_ty: &Type,
        v_ty: Option<&Type>,
        stmts: &[Stmt],
    ) {
        let mut local_st = st.clone();
        for s in stmts {
            match &s.kind {
                StmtKind::Let { name, ty, refinement, value, .. } => {
                    self.check_contract_opaque_privacy_with_v(f, &local_st, ret_ty, v_ty, value);
                    let eff = if *ty == Type::Infer {
                        self.infer_contract_expr_ty(f, &local_st, ret_ty, v_ty, value)
                            .unwrap_or(Type::Infer)
                    } else {
                        ty.clone()
                    };
                    local_st.var_types.insert(name.clone(), eff.clone());
                    if let Some(r) = refinement {
                        self.check_contract_opaque_privacy_with_v(f, &local_st, ret_ty, Some(&eff), r);
                    }
                }
                StmtKind::LetMatch { name, ty, refinement, scrutinee, arms, .. } => {
                    self.check_contract_opaque_privacy_with_v(f, &local_st, ret_ty, v_ty, scrutinee);
                    let scr_ty = self.infer_contract_expr_ty(f, &local_st, ret_ty, v_ty, scrutinee);
                    let mut inferred = None;
                    for a in arms {
                        if let Some(p) = &a.pattern {
                            self.check_contract_opaque_privacy_with_v(f, &local_st, ret_ty, v_ty, p);
                        }
                        let mut arm_st = local_st.clone();
                        self.bind_contract_arm_payload(&f.crate_name, &mut arm_st.var_types, scr_ty.as_ref(), a);
                        self.check_contract_stmts_opaque_privacy(f, &arm_st, ret_ty, v_ty, &a.body);
                        if inferred.is_none() {
                            inferred = self.infer_contract_block_ty(f, &arm_st, ret_ty, v_ty, &a.body);
                        }
                    }
                    let eff = if *ty == Type::Infer {
                        inferred.unwrap_or(Type::Infer)
                    } else {
                        ty.clone()
                    };
                    local_st.var_types.insert(name.clone(), eff.clone());
                    if let Some(r) = refinement {
                        self.check_contract_opaque_privacy_with_v(f, &local_st, ret_ty, Some(&eff), r);
                    }
                }
                StmtKind::Assign { value, .. } => {
                    self.check_contract_opaque_privacy_with_v(f, &local_st, ret_ty, v_ty, value);
                }
                StmtKind::FieldAssign { target, fields, value } => {
                    let lhs = build_field_access_expr(target, fields, s.span);
                    self.check_contract_opaque_privacy_with_v(f, &local_st, ret_ty, v_ty, &lhs);
                    self.check_contract_opaque_privacy_with_v(f, &local_st, ret_ty, v_ty, value);
                }
                StmtKind::IndexAssign { index, value, .. } => {
                    self.check_contract_opaque_privacy_with_v(f, &local_st, ret_ty, v_ty, index);
                    self.check_contract_opaque_privacy_with_v(f, &local_st, ret_ty, v_ty, value);
                }
                StmtKind::If { cond, then_body, else_body } => {
                    self.check_contract_opaque_privacy_with_v(f, &local_st, ret_ty, v_ty, cond);
                    self.check_contract_stmts_opaque_privacy(f, &local_st, ret_ty, v_ty, then_body);
                    self.check_contract_stmts_opaque_privacy(f, &local_st, ret_ty, v_ty, else_body);
                }
                StmtKind::Match { scrutinee, arms } => {
                    self.check_contract_opaque_privacy_with_v(f, &local_st, ret_ty, v_ty, scrutinee);
                    let scr_ty = self.infer_contract_expr_ty(f, &local_st, ret_ty, v_ty, scrutinee);
                    for a in arms {
                        if let Some(p) = &a.pattern {
                            self.check_contract_opaque_privacy_with_v(f, &local_st, ret_ty, v_ty, p);
                        }
                        let mut arm_st = local_st.clone();
                        self.bind_contract_arm_payload(&f.crate_name, &mut arm_st.var_types, scr_ty.as_ref(), a);
                        self.check_contract_stmts_opaque_privacy(f, &arm_st, ret_ty, v_ty, &a.body);
                    }
                }
                StmtKind::While { cond, invariants, decreases, body } => {
                    self.check_contract_opaque_privacy_with_v(f, &local_st, ret_ty, v_ty, cond);
                    for inv in invariants {
                        self.check_contract_opaque_privacy_with_v(f, &local_st, ret_ty, v_ty, inv);
                    }
                    if let Some(dec) = decreases {
                        self.check_contract_opaque_privacy_with_v(f, &local_st, ret_ty, v_ty, dec);
                    }
                    self.check_contract_stmts_opaque_privacy(f, &local_st, ret_ty, v_ty, body);
                }
                StmtKind::Return(e) | StmtKind::Expr(e) => {
                    self.check_contract_opaque_privacy_with_v(f, &local_st, ret_ty, v_ty, e);
                }
                StmtKind::Break | StmtKind::Transition { .. } | StmtKind::Consume { .. } => {}
            }
        }
    }

    pub(crate) fn invariant_decl(&self, crate_name: &str, sname: &str) -> Option<&'a StructDecl> {
        self.types
            .struct_decl(crate_name, sname)
            .filter(|s| s.is_opaque && !s.invariants.is_empty())
    }

    fn bind_invariant_paths(
        &self,
        decl: &StructDecl,
        e: &Expr,
        value: &dyn Fn(&str) -> Option<LinExpr>,
        subst: &mut HashMap<String, LinExpr>,
    ) -> Option<()> {
        if let Some(path) = field_path(e) {
            let segments: Vec<String> = path.split('.').map(String::from).collect();
            if decl.fields.iter().any(|(n, _)| Some(n) == segments.first()) {
                let ty = self.resolve_field_chain_type(&Type::Struct(decl.name.clone()), &segments)?;
                if !(ty.is_integer() || ty == Type::Bool) {
                    return None;
                }
                subst.insert(path.clone(), value(&path)?);
                return Some(());
            }
            let constant = field_root(e) == Some(path.as_str()) && self.const_env.contains_key(&path);
            return constant.then_some(());
        }
        if matches!(e.kind, ExprKind::Call { .. }) {
            return None;
        }
        children(e).into_iter().try_for_each(|c| self.bind_invariant_paths(decl, c, value, subst))
    }

    fn invariant_formula(
        &self,
        e: &Expr,
        st: &VerifyState,
        subst: &HashMap<String, LinExpr>,
    ) -> Option<Formula> {
        match &e.kind {
            ExprKind::UnOp(UnOp::Not, x) => Some(Formula::negation(self.invariant_formula(x, st, subst)?)),
            ExprKind::BinOp(BinOp::And, l, r) => Some(Formula::And(vec![
                self.invariant_formula(l, st, subst)?,
                self.invariant_formula(r, st, subst)?,
            ])),
            ExprKind::BinOp(BinOp::Or, l, r) => Some(Formula::Or(vec![
                self.invariant_formula(l, st, subst)?,
                self.invariant_formula(r, st, subst)?,
            ])),
            ExprKind::Var(_) | ExprKind::FieldAccess(..) => match field_path(e).and_then(|p| subst.get(&p)) {
                Some(v) => Some(Formula::eq(v.clone(), LinExpr::constant(1))),
                None => self.expr_to_formula(e, st, subst),
            },
            _ => self.expr_to_formula(e, st, subst),
        }
    }

    pub(crate) fn invariant_formulas(
        &self,
        decl: &StructDecl,
        value: &dyn Fn(&str) -> Option<LinExpr>,
    ) -> Option<Vec<(Expr, Formula)>> {
        let mut blank = VerifyState::new();
        blank.crate_name = decl.crate_name.clone();
        decl.invariants
            .iter()
            .map(|inv| {
                let with_models = self.expand_decl_models(decl, inv, 0)?;
                let expanded = self.expand_calls(&with_models, &decl.crate_name, 0)?;
                let mut subst = HashMap::new();
                self.bind_invariant_paths(decl, &expanded, value, &mut subst)?;
                let formula = self.invariant_formula(&expanded, &blank, &subst)?;
                Some((inv.clone(), formula))
            })
            .collect()
    }

    fn push_path_invariants(&self, st: &mut VerifyState, prefix: &str, sname: &str) {
        let crate_name = st.crate_name.clone();
        let Some(decl) = self.invariant_decl(&crate_name, sname) else { return };
        let facts = self.invariant_formulas(decl, &|rel| Some(LinExpr::var(st.current_ssa(&join(prefix, rel)))));
        if facts.is_none() {
            st.terms.borrow_mut().lose_assumption();
        }
        st.path_conds.extend(facts.into_iter().flatten().map(|(_, f)| f));
    }

    pub(crate) fn assume_invariants_at(&self, st: &mut VerifyState, prefix: &str, sname: &str, _depth: usize) {
        self.assume_invariants_at_generic(st, prefix, sname, &[]);
    }

    pub(crate) fn assume_invariants_at_generic(&self, st: &mut VerifyState, prefix: &str, sname: &str, type_args: &[Type]) {
        let mut visiting = Vec::new();
        self.assume_invariants_at_inner(st, prefix, sname, type_args, &mut visiting);
    }

    fn enter_invariant_scope(&self, sname: &str, type_args: &[Type], visiting: &mut Vec<String>) -> bool {
        let key = type_key(sname, type_args);
        let nested = !visiting.is_empty();
        if visiting.contains(&key)
            || (nested && !(self.struct_shape(sname, type_args).invariants && self.expands(sname, type_args)))
        {
            return false;
        }
        visiting.push(key);
        true
    }

    fn assume_invariants_at_inner(
        &self,
        st: &mut VerifyState,
        prefix: &str,
        sname: &str,
        type_args: &[Type],
        visiting: &mut Vec<String>,
    ) {
        if !self.enter_invariant_scope(sname, type_args, visiting) {
            return;
        }
        if let Some(fields) = self.struct_fields_substituted(sname, type_args) {
            for (field, ty, _) in fields {
                match &ty {
                    Type::Struct(sub) => {
                        self.assume_invariants_at_inner(st, &join(prefix, &field), sub, &[], visiting);
                    }
                    Type::Generic { name: sub, args } => {
                        self.assume_invariants_at_inner(st, &join(prefix, &field), sub, args, visiting);
                    }
                    _ => {}
                }
            }
        }
        self.push_path_invariants(st, prefix, sname);
        visiting.pop();
    }

    fn assume_invariants_in_inner(
        &self,
        st: &mut VerifyState,
        sname: &str,
        type_args: &[Type],
        ssas: &BTreeMap<String, String>,
        prefix: &str,
        visiting: &mut Vec<String>,
    ) {
        if !self.enter_invariant_scope(sname, type_args, visiting) {
            return;
        }
        if let Some(fields) = self.struct_fields_substituted(sname, type_args) {
            for (field, ty, _) in fields {
                match &ty {
                    Type::Struct(sub) => {
                        self.assume_invariants_in_inner(st, sub, &[], ssas, &join(prefix, &field), visiting);
                    }
                    Type::Generic { name: sub, args } => {
                        self.assume_invariants_in_inner(st, sub, args, ssas, &join(prefix, &field), visiting);
                    }
                    _ => {}
                }
            }
        }
        let crate_name = st.crate_name.clone();
        if let Some(decl) = self.invariant_decl(&crate_name, sname) {
            let facts = self.invariant_formulas(decl, &|rel| ssas.get(&join(prefix, rel)).map(LinExpr::var));
            if facts.is_none() {
                st.terms.borrow_mut().lose_assumption();
            }
            st.path_conds.extend(facts.into_iter().flatten().map(|(_, f)| f));
        }
        visiting.pop();
    }

    pub(crate) fn assume_invariants_of(&self, st: &mut VerifyState, sname: &str, ssas: &BTreeMap<String, String>) {
        self.assume_invariants_of_generic(st, sname, &[], ssas);
    }

    pub(crate) fn assume_invariants_of_generic(
        &self,
        st: &mut VerifyState,
        sname: &str,
        type_args: &[Type],
        ssas: &BTreeMap<String, String>,
    ) {
        let mut visiting = Vec::new();
        self.assume_invariants_in_inner(st, sname, type_args, ssas, "", &mut visiting);
    }

    pub(crate) fn fresh_struct_ssas_generic(
        &self,
        st: &mut VerifyState,
        stem: &str,
        sname: &str,
        type_args: &[Type],
    ) -> BTreeMap<String, String> {
        let mut unused = HashMap::new();
        let mut fields = BTreeMap::new();
        self.create_ret_struct_field_ssas_generic(
            st,
            RetFields { ret_var: stem, ens_subst: &mut unused, out_field_ssas: &mut fields },
            "",
            StructTy { name: sname, args: type_args },
        );
        self.assume_invariants_of_generic(st, sname, type_args, &fields);
        fields
    }

    pub(crate) fn assume_invariants_along(&self, st: &mut VerifyState, key: &str) {
        let segments: Vec<&str> = key.split('.').collect();
        for end in 1..segments.len() {
            let prefix = segments[..end].join(".");
            match self.resolve_ssa_key_type(st, &prefix) {
                Some(Type::Struct(sname)) | Some(Type::Generic { name: sname, .. }) => {
                    self.push_path_invariants(st, &prefix, &sname);
                }
                _ => {}
            }
        }
        match self.resolve_ssa_key_type(st, key) {
            Some(Type::Struct(sname)) => self.assume_invariants_at(st, key, &sname, 0),
            Some(Type::Generic { name: sname, args }) => {
                self.assume_invariants_at_generic(st, key, &sname, &args);
            }
            _ => {}
        }
    }

    pub(crate) fn prove_invariants(
        &mut self,
        f: &FnDecl,
        st: &mut VerifyState,
        sname: &str,
        value: &dyn Fn(&VerifyState, &str) -> Option<LinExpr>,
        what: &str,
        span: &Span,
    ) {
        let Some(decl) = self.invariant_decl(&f.crate_name, sname) else { return };
        let Some(goals) = self.invariant_formulas(decl, &|rel| value(st, rel)) else {
            self.emit_fn_diag(
                f,
                "E_TYPE_INV",
                span,
                format!("type invariants of `{}` cannot be established after {}", decl.name, what),
                None,
                "give every field named by the invariant a linear value".to_string(),
            );
            return;
        };
        for (inv, goal) in goals {
            self.check_obligation(
                f,
                st,
                &goal,
                Obligation {
                    code: "E_TYPE_INV",
                    msg: &format!("type invariant `{}` of `{}` does not hold after {}", inv.to_source(), decl.name, what),
                    violated: Some(inv.to_source()),
                    span,
                    hint: "keep the invariant true after every statement that touches the struct",
                },
            );
        }
    }

    /// Proves the invariants of every struct that strictly contains the mutated `path`.
    pub(crate) fn prove_invariants_above(&mut self, f: &FnDecl, st: &mut VerifyState, path: &str, what: &str, span: &Span) {
        let segments: Vec<&str> = path.split('.').collect();
        for end in (1..segments.len()).rev() {
            let prefix = segments[..end].join(".");
            let sname_opt = match self.resolve_ssa_key_type(st, &prefix) {
                Some(Type::Struct(sname)) | Some(Type::Generic { name: sname, .. }) => Some(sname),
                _ => None,
            };
            if let Some(sname) = sname_opt {
                let value = |st: &VerifyState, rel: &str| Some(LinExpr::var(st.current_ssa(&join(&prefix, rel))));
                self.prove_invariants(f, st, &sname, &value, what, span);
            }
        }
    }

    pub(crate) fn has_invariants(&self) -> bool {
        self.program.structs.iter().any(|s| s.is_opaque && !s.invariants.is_empty())
    }

    pub(crate) fn invariant_item_errors(&self) -> Vec<(&'static str, String, String, Span, String)> {
        let mut errs = Vec::new();
        for s in &self.program.structs {
            if !s.type_params.is_empty() {
                for m in &s.models {
                    self.check_struct_expr_opaque_privacy(s, &m.expr, &mut errs);
                }
                for inv in &s.invariants {
                    self.check_struct_expr_opaque_privacy(s, inv, &mut errs);
                }
                continue;
            }
            let mut seen_models = std::collections::HashSet::new();
            for m in &s.models {
                if !seen_models.insert(m.name.as_str()) {
                    errs.push((
                        "E_CONTRACT_UNDECIDABLE",
                        s.name.clone(),
                        s.crate_name.clone(),
                        m.span,
                        format!("duplicate model property `{}` on struct `{}`", m.name, s.name),
                    ));
                }
                if s.fields.iter().any(|(f, _)| f == &m.name) {
                    errs.push((
                        "E_CONTRACT_UNDECIDABLE",
                        s.name.clone(),
                        s.crate_name.clone(),
                        m.span,
                        format!("model property `{}` on struct `{}` shadows a field with the same name", m.name, s.name),
                    ));
                }
                let root = Expr {
                    kind: ExprKind::Var("self".to_string()),
                    span: m.span,
                };
                if self
                    .expand_model_chain(
                        &s.crate_name,
                        &Type::Struct(s.name.clone()),
                        &root,
                        &[m.name.as_str()],
                        0,
                    )
                    .is_none()
                {
                    errs.push((
                        "E_CONTRACT_UNDECIDABLE",
                        s.name.clone(),
                        s.crate_name.clone(),
                        m.span,
                        format!(
                            "model property `{}` on struct `{}` is recursive or cannot be reduced to concrete fields",
                            m.name, s.name
                        ),
                    ));
                }
                self.check_struct_expr_opaque_privacy(s, &m.expr, &mut errs);
            }
            if s.is_opaque && !s.invariants.is_empty() {
                for inv in &s.invariants {
                    self.check_struct_expr_opaque_privacy(s, inv, &mut errs);
                }
                if self.invariant_formulas(s, &|rel| Some(LinExpr::var(rel))).is_none() {
                    errs.push((
                        "E_CONTRACT_UNDECIDABLE",
                        s.name.clone(),
                        s.crate_name.clone(),
                        s.span,
                        format!("invariants of `{}` must be linear over its integer and boolean fields", s.name),
                    ));
                }
            }
        }
        errs
    }

    fn check_struct_expr_opaque_privacy(
        &self,
        owner: &StructDecl,
        expr: &Expr,
        errs: &mut Vec<(&'static str, String, String, Span, String)>,
    ) {
        self.check_struct_expr_opaque_privacy_with_locals(owner, &HashMap::new(), expr, errs);
    }

    fn check_struct_expr_opaque_privacy_with_locals(
        &self,
        owner: &StructDecl,
        locals: &HashMap<String, Type>,
        expr: &Expr,
        errs: &mut Vec<(&'static str, String, String, Span, String)>,
    ) {
        if let Some(path) = field_path(expr) {
            let mut parts = path.split('.');
            if let Some(root) = parts.next() {
                let mut cur_ty = locals.get(root).cloned().or_else(|| {
                    owner
                        .fields
                        .iter()
                        .find(|(f, _)| f == root)
                        .map(|(_, t)| t.clone())
                });
                for seg in parts {
                    let (sname, targs) = match cur_ty.clone() {
                        Some(Type::Struct(n)) => (n, Vec::new()),
                        Some(Type::Generic { name, args }) => (name, args),
                        _ => break,
                    };
                    let Some(decl) = self.types.struct_decl(&owner.crate_name, &sname) else {
                        break;
                    };
                    let map: HashMap<String, Type> = decl
                        .type_params
                        .iter()
                        .cloned()
                        .zip(targs)
                        .collect();
                    if let Some(m) = decl.models.iter().find(|m| m.name == seg) {
                        cur_ty = Some(subst_inv_ty(&m.ty, &map));
                        continue;
                    }
                    if decl.is_opaque
                        && !decl.crate_name.is_empty()
                        && !owner.crate_name.is_empty()
                        && decl.crate_name != owner.crate_name
                        && decl.fields.iter().any(|(n, _)| n == seg)
                    {
                        errs.push((
                            "E_OPAQUE_FIELD_IN_CONTRACT",
                            owner.name.clone(),
                            owner.crate_name.clone(),
                            expr.span,
                            format!(
                                "struct `{}` contract/model accesses private field `{}` of opaque struct `{}` from crate `{}`",
                                owner.name, seg, decl.name, decl.crate_name
                            ),
                        ));
                        return;
                    }
                    cur_ty = decl
                        .fields
                        .iter()
                        .find(|(n, _)| n == seg)
                        .map(|(_, t)| subst_inv_ty(t, &map));
                }
            }
            return;
        }
        if let ExprKind::FieldAccess(base, seg) = &expr.kind {
            if let Some(bty) = self.infer_struct_expr_ty(owner, locals, base) {
                let sname = match bty {
                    Type::Struct(n) | Type::Generic { name: n, .. } => Some(n),
                    _ => None,
                };
                if let Some(sname) = sname {
                    if let Some(decl) = self.types.struct_decl(&owner.crate_name, &sname) {
                        if !decl.models.iter().any(|m| m.name == *seg)
                            && decl.is_opaque
                            && !decl.crate_name.is_empty()
                            && !owner.crate_name.is_empty()
                            && decl.crate_name != owner.crate_name
                            && decl.fields.iter().any(|(n, _)| n == seg)
                        {
                            errs.push((
                                "E_OPAQUE_FIELD_IN_CONTRACT",
                                owner.name.clone(),
                                owner.crate_name.clone(),
                                expr.span,
                                format!(
                                    "struct `{}` contract/model accesses private field `{}` of opaque struct `{}` from crate `{}`",
                                    owner.name, seg, decl.name, decl.crate_name
                                ),
                            ));
                            return;
                        }
                    }
                }
            }
        }
        match &expr.kind {
            ExprKind::IfExpr { cond, then_body, else_body } => {
                self.check_struct_expr_opaque_privacy_with_locals(owner, locals, cond, errs);
                self.check_struct_stmts_opaque_privacy(owner, locals, then_body, errs);
                self.check_struct_stmts_opaque_privacy(owner, locals, else_body, errs);
                return;
            }
            ExprKind::MatchExpr { scrutinee, arms } => {
                self.check_struct_expr_opaque_privacy_with_locals(owner, locals, scrutinee, errs);
                let scr_ty = self.infer_struct_expr_ty(owner, locals, scrutinee);
                for a in arms {
                    if let Some(p) = &a.pattern {
                        self.check_struct_expr_opaque_privacy_with_locals(owner, locals, p, errs);
                    }
                    let mut arm_locals = locals.clone();
                    self.bind_contract_arm_payload(&owner.crate_name, &mut arm_locals, scr_ty.as_ref(), a);
                    self.check_struct_stmts_opaque_privacy(owner, &arm_locals, &a.body, errs);
                }
                return;
            }
            _ => {}
        }
        let mut sub = Vec::new();
        contract_child_exprs(expr, &mut sub);
        for c in sub {
            self.check_struct_expr_opaque_privacy_with_locals(owner, locals, c, errs);
        }
    }

    fn check_struct_stmts_opaque_privacy(
        &self,
        owner: &StructDecl,
        locals: &HashMap<String, Type>,
        stmts: &[Stmt],
        errs: &mut Vec<(&'static str, String, String, Span, String)>,
    ) {
        let mut local = locals.clone();
        for s in stmts {
            match &s.kind {
                StmtKind::Let { name, ty, refinement, value, .. } => {
                    self.check_struct_expr_opaque_privacy_with_locals(owner, &local, value, errs);
                    let eff = if *ty == Type::Infer {
                        self.infer_struct_expr_ty(owner, &local, value).unwrap_or(Type::Infer)
                    } else {
                        ty.clone()
                    };
                    local.insert(name.clone(), eff.clone());
                    if let Some(r) = refinement {
                        let mut ref_local = local.clone();
                        ref_local.insert("v".to_string(), eff);
                        self.check_struct_expr_opaque_privacy_with_locals(owner, &ref_local, r, errs);
                    }
                }
                StmtKind::LetMatch { name, ty, refinement, scrutinee, arms, .. } => {
                    self.check_struct_expr_opaque_privacy_with_locals(owner, &local, scrutinee, errs);
                    let scr_ty = self.infer_struct_expr_ty(owner, &local, scrutinee);
                    let mut inferred = None;
                    for a in arms {
                        if let Some(p) = &a.pattern {
                            self.check_struct_expr_opaque_privacy_with_locals(owner, &local, p, errs);
                        }
                        let mut arm_locals = local.clone();
                        self.bind_contract_arm_payload(&owner.crate_name, &mut arm_locals, scr_ty.as_ref(), a);
                        self.check_struct_stmts_opaque_privacy(owner, &arm_locals, &a.body, errs);
                        if inferred.is_none() {
                            inferred = self.infer_struct_block_ty(owner, &arm_locals, &a.body);
                        }
                    }
                    let eff = if *ty == Type::Infer {
                        inferred.unwrap_or(Type::Infer)
                    } else {
                        ty.clone()
                    };
                    local.insert(name.clone(), eff.clone());
                    if let Some(r) = refinement {
                        let mut ref_local = local.clone();
                        ref_local.insert("v".to_string(), eff);
                        self.check_struct_expr_opaque_privacy_with_locals(owner, &ref_local, r, errs);
                    }
                }
                StmtKind::Assign { value, .. } => {
                    self.check_struct_expr_opaque_privacy_with_locals(owner, &local, value, errs);
                }
                StmtKind::FieldAssign { target, fields, value } => {
                    let lhs = build_field_access_expr(target, fields, s.span);
                    self.check_struct_expr_opaque_privacy_with_locals(owner, &local, &lhs, errs);
                    self.check_struct_expr_opaque_privacy_with_locals(owner, &local, value, errs);
                }
                StmtKind::IndexAssign { index, value, .. } => {
                    self.check_struct_expr_opaque_privacy_with_locals(owner, &local, index, errs);
                    self.check_struct_expr_opaque_privacy_with_locals(owner, &local, value, errs);
                }
                StmtKind::If { cond, then_body, else_body } => {
                    self.check_struct_expr_opaque_privacy_with_locals(owner, &local, cond, errs);
                    self.check_struct_stmts_opaque_privacy(owner, &local, then_body, errs);
                    self.check_struct_stmts_opaque_privacy(owner, &local, else_body, errs);
                }
                StmtKind::Match { scrutinee, arms } => {
                    self.check_struct_expr_opaque_privacy_with_locals(owner, &local, scrutinee, errs);
                    let scr_ty = self.infer_struct_expr_ty(owner, &local, scrutinee);
                    for a in arms {
                        if let Some(p) = &a.pattern {
                            self.check_struct_expr_opaque_privacy_with_locals(owner, &local, p, errs);
                        }
                        let mut arm_locals = local.clone();
                        self.bind_contract_arm_payload(&owner.crate_name, &mut arm_locals, scr_ty.as_ref(), a);
                        self.check_struct_stmts_opaque_privacy(owner, &arm_locals, &a.body, errs);
                    }
                }
                StmtKind::While { cond, invariants, decreases, body } => {
                    self.check_struct_expr_opaque_privacy_with_locals(owner, &local, cond, errs);
                    for inv in invariants {
                        self.check_struct_expr_opaque_privacy_with_locals(owner, &local, inv, errs);
                    }
                    if let Some(dec) = decreases {
                        self.check_struct_expr_opaque_privacy_with_locals(owner, &local, dec, errs);
                    }
                    self.check_struct_stmts_opaque_privacy(owner, &local, body, errs);
                }
                StmtKind::Return(e) | StmtKind::Expr(e) => {
                    self.check_struct_expr_opaque_privacy_with_locals(owner, &local, e, errs);
                }
                StmtKind::Break | StmtKind::Transition { .. } | StmtKind::Consume { .. } => {}
            }
        }
    }
}

fn build_field_access_expr(target: &str, fields: &[String], span: Span) -> Expr {
    let mut e = Expr {
        kind: ExprKind::Var(target.to_string()),
        span,
    };
    for fld in fields {
        e = Expr {
            kind: ExprKind::FieldAccess(Box::new(e), fld.clone()),
            span,
        };
    }
    e
}

fn unify_inv_ty(pat: &Type, actual: &Type, map: &mut HashMap<String, Type>) {
    match (pat, actual) {
        (Type::TypeParam(tp), _) => {
            map.entry(tp.clone()).or_insert_with(|| actual.clone());
        }
        (Type::Slice(a), Type::Slice(b))
        | (Type::Array(a, _), Type::Array(b, _))
        | (Type::NamedArray(a, _), Type::NamedArray(b, _)) => unify_inv_ty(a, b, map),
        (Type::Generic { name: pa, args: pargs }, Type::Generic { name: aa, args: aargs })
            if pa == aa && pargs.len() == aargs.len() =>
        {
            for (p, a) in pargs.iter().zip(aargs.iter()) {
                unify_inv_ty(p, a, map);
            }
        }
        _ => {}
    }
}

fn contract_stmt_exprs<'b>(stmts: &'b [Stmt], out: &mut Vec<&'b Expr>) {
    for s in stmts {
        match &s.kind {
            StmtKind::Let { value, refinement, .. } => {
                out.push(value);
                if let Some(r) = refinement {
                    out.push(r);
                }
            }
            StmtKind::LetMatch { scrutinee, arms, refinement, .. } => {
                out.push(scrutinee);
                if let Some(r) = refinement {
                    out.push(r);
                }
                for a in arms {
                    if let Some(p) = &a.pattern {
                        out.push(p);
                    }
                    contract_stmt_exprs(&a.body, out);
                }
            }
            StmtKind::Assign { value, .. } | StmtKind::FieldAssign { value, .. } => out.push(value),
            StmtKind::IndexAssign { index, value, .. } => {
                out.push(index);
                out.push(value);
            }
            StmtKind::If { cond, then_body, else_body } => {
                out.push(cond);
                contract_stmt_exprs(then_body, out);
                contract_stmt_exprs(else_body, out);
            }
            StmtKind::Match { scrutinee, arms } => {
                out.push(scrutinee);
                for a in arms {
                    if let Some(p) = &a.pattern {
                        out.push(p);
                    }
                    contract_stmt_exprs(&a.body, out);
                }
            }
            StmtKind::While { cond, invariants, decreases, body } => {
                out.push(cond);
                for inv in invariants {
                    out.push(inv);
                }
                if let Some(dec) = decreases {
                    out.push(dec);
                }
                contract_stmt_exprs(body, out);
            }
            StmtKind::Return(e) | StmtKind::Expr(e) => out.push(e),
            StmtKind::Break | StmtKind::Transition { .. } | StmtKind::Consume { .. } => {}
        }
    }
}

fn contract_child_exprs<'b>(expr: &'b Expr, out: &mut Vec<&'b Expr>) {
    match &expr.kind {
        ExprKind::IfExpr { cond, then_body, else_body } => {
            out.push(cond);
            contract_stmt_exprs(then_body, out);
            contract_stmt_exprs(else_body, out);
        }
        ExprKind::MatchExpr { scrutinee, arms } => {
            out.push(scrutinee);
            for a in arms {
                if let Some(p) = &a.pattern {
                    out.push(p);
                }
                contract_stmt_exprs(&a.body, out);
            }
        }
        ExprKind::Try(inner) => out.push(inner),
        ExprKind::MethodCall { receiver, args, .. } => {
            out.push(receiver);
            out.extend(args.iter());
        }
        _ => out.extend(children(expr)),
    }
}

fn subst_inv_ty(ty: &Type, map: &HashMap<String, Type>) -> Type {
    if map.is_empty() {
        return ty.clone();
    }
    match ty {
        Type::TypeParam(p) => map.get(p).cloned().unwrap_or_else(|| ty.clone()),
        Type::Slice(e) => Type::Slice(Box::new(subst_inv_ty(e, map))),
        Type::Array(e, n) => Type::Array(Box::new(subst_inv_ty(e, map)), *n),
        Type::NamedArray(e, n) => Type::NamedArray(Box::new(subst_inv_ty(e, map)), n.clone()),
        Type::Generic { name, args } => Type::Generic {
            name: name.clone(),
            args: args.iter().map(|a| subst_inv_ty(a, map)).collect(),
        },
        other => other.clone(),
    }
}
