use crate::smt_bridge::Obligation;
use std::collections::{BTreeSet, HashMap};
use std::rc::Rc;

use word_ast::ast::*;
use word_smt::LinExpr;

use crate::confirm::Term;
use crate::old::{bind_old, rewrite_old};
use crate::state::VerifyState;
use crate::{Owner, Verifier};

fn short_name(name: &str) -> &str {
    let s = name.rsplit("::").next().unwrap_or(name);
    s.rsplit_once("__").map_or(s, |(_, t)| t)
}

fn subst_type(ty: &Type, map: &HashMap<String, Type>) -> Type {
    match ty {
        Type::TypeParam(p) => map.get(p).cloned().unwrap_or_else(|| ty.clone()),
        Type::Slice(e) => Type::Slice(Box::new(subst_type(e, map))),
        Type::Array(e, n) => Type::Array(Box::new(subst_type(e, map)), *n),
        Type::NamedArray(e, n) => Type::NamedArray(Box::new(subst_type(e, map)), n.clone()),
        Type::Generic { name, args } => Type::Generic {
            name: name.clone(),
            args: args.iter().map(|a| subst_type(a, map)).collect(),
        },
        other => other.clone(),
    }
}

fn rename_vars_in_expr(expr: &Expr, map: &HashMap<String, String>) -> Expr {
    if map.is_empty() {
        return expr.clone();
    }
    let span = expr.span;
    let kind = match &expr.kind {
        ExprKind::Var(v) => ExprKind::Var(map.get(v).cloned().unwrap_or_else(|| v.clone())),
        ExprKind::BinOp(op, l, r) => ExprKind::BinOp(
            *op,
            Box::new(rename_vars_in_expr(l, map)),
            Box::new(rename_vars_in_expr(r, map)),
        ),
        ExprKind::UnOp(op, x) => ExprKind::UnOp(*op, Box::new(rename_vars_in_expr(x, map))),
        ExprKind::Cast(x, ty) => ExprKind::Cast(Box::new(rename_vars_in_expr(x, map)), ty.clone()),
        ExprKind::FieldAccess(base, field) => {
            ExprKind::FieldAccess(Box::new(rename_vars_in_expr(base, map)), field.clone())
        }
        ExprKind::Index(a, i) => ExprKind::Index(
            Box::new(rename_vars_in_expr(a, map)),
            Box::new(rename_vars_in_expr(i, map)),
        ),
        ExprKind::Call {
            callee,
            args,
            type_args,
        } => ExprKind::Call {
            callee: callee.clone(),
            args: args.iter().map(|a| rename_vars_in_expr(a, map)).collect(),
            type_args: type_args.clone(),
        },
        ExprKind::EnumVariant {
            enum_name,
            variant,
            payload,
            type_args,
        } => ExprKind::EnumVariant {
            enum_name: enum_name.clone(),
            variant: variant.clone(),
            payload: payload
                .as_ref()
                .map(|p| Box::new(rename_vars_in_expr(p, map))),
            type_args: type_args.clone(),
        },
        ExprKind::StructLit {
            name,
            fields,
            type_args,
        } => ExprKind::StructLit {
            name: name.clone(),
            fields: fields
                .iter()
                .map(|(k, v)| (k.clone(), rename_vars_in_expr(v, map)))
                .collect(),
            type_args: type_args.clone(),
        },
        ExprKind::ArrayLit(xs) => {
            ExprKind::ArrayLit(xs.iter().map(|x| rename_vars_in_expr(x, map)).collect())
        }
        ExprKind::ArrayRepeat(x, n) => {
            ExprKind::ArrayRepeat(Box::new(rename_vars_in_expr(x, map)), *n)
        }
        ExprKind::ArrayRepeatConst(x, c) => {
            ExprKind::ArrayRepeatConst(Box::new(rename_vars_in_expr(x, map)), c.clone())
        }
        ExprKind::MethodCall {
            receiver,
            method,
            args,
            type_args,
        } => ExprKind::MethodCall {
            receiver: Box::new(rename_vars_in_expr(receiver, map)),
            method: method.clone(),
            args: args.iter().map(|a| rename_vars_in_expr(a, map)).collect(),
            type_args: type_args.clone(),
        },
        ExprKind::Try(x) => ExprKind::Try(Box::new(rename_vars_in_expr(x, map))),
        ExprKind::IfExpr {
            cond,
            then_body,
            else_body,
        } => ExprKind::IfExpr {
            cond: Box::new(rename_vars_in_expr(cond, map)),
            then_body: rename_vars_in_stmts(then_body, map),
            else_body: rename_vars_in_stmts(else_body, map),
        },
        ExprKind::MatchExpr { scrutinee, arms } => ExprKind::MatchExpr {
            scrutinee: Box::new(rename_vars_in_expr(scrutinee, map)),
            arms: arms
                .iter()
                .map(|a| {
                    let mut arm_map = map.clone();
                    if let Some(ref b) = a.binding {
                        arm_map.remove(b);
                    }
                    MatchArm {
                        pattern: a.pattern.as_ref().map(|p| rename_vars_in_expr(p, map)),
                        binding: a.binding.clone(),
                        body: rename_vars_in_stmts(&a.body, &arm_map),
                    }
                })
                .collect(),
        },
        other => other.clone(),
    };
    Expr { kind, span }
}

fn rename_vars_in_stmts(stmts: &[Stmt], map: &HashMap<String, String>) -> Vec<Stmt> {
    let mut cur = map.clone();
    let mut out = Vec::with_capacity(stmts.len());
    for s in stmts {
        let kind = match &s.kind {
            StmtKind::Let {
                name,
                ownership,
                ty,
                refinement,
                value,
            } => {
                let v = rename_vars_in_expr(value, &cur);
                cur.remove(name);
                let mut ref_map = cur.clone();
                ref_map.remove("v");
                StmtKind::Let {
                    name: name.clone(),
                    ownership: *ownership,
                    ty: ty.clone(),
                    refinement: refinement.as_ref().map(|r| rename_vars_in_expr(r, &ref_map)),
                    value: v,
                }
            }
            StmtKind::LetMatch {
                name,
                ownership,
                ty,
                refinement,
                scrutinee,
                arms,
            } => {
                let scr = rename_vars_in_expr(scrutinee, &cur);
                let new_arms = arms
                    .iter()
                    .map(|a| {
                        let mut arm_map = cur.clone();
                        if let Some(ref b) = a.binding {
                            arm_map.remove(b);
                        }
                        MatchArm {
                            pattern: a.pattern.as_ref().map(|p| rename_vars_in_expr(p, &cur)),
                            binding: a.binding.clone(),
                            body: rename_vars_in_stmts(&a.body, &arm_map),
                        }
                    })
                    .collect();
                cur.remove(name);
                let mut ref_map = cur.clone();
                ref_map.remove("v");
                StmtKind::LetMatch {
                    name: name.clone(),
                    ownership: *ownership,
                    ty: ty.clone(),
                    refinement: refinement.as_ref().map(|r| rename_vars_in_expr(r, &ref_map)),
                    scrutinee: scr,
                    arms: new_arms,
                }
            }
            StmtKind::Assign { name, value } => StmtKind::Assign {
                name: cur.get(name).cloned().unwrap_or_else(|| name.clone()),
                value: rename_vars_in_expr(value, &cur),
            },
            StmtKind::FieldAssign {
                target,
                fields,
                value,
            } => StmtKind::FieldAssign {
                target: cur.get(target).cloned().unwrap_or_else(|| target.clone()),
                fields: fields.clone(),
                value: rename_vars_in_expr(value, &cur),
            },
            StmtKind::IndexAssign {
                array,
                index,
                value,
            } => StmtKind::IndexAssign {
                array: cur.get(array).cloned().unwrap_or_else(|| array.clone()),
                index: rename_vars_in_expr(index, &cur),
                value: rename_vars_in_expr(value, &cur),
            },
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => StmtKind::If {
                cond: rename_vars_in_expr(cond, &cur),
                then_body: rename_vars_in_stmts(then_body, &cur),
                else_body: rename_vars_in_stmts(else_body, &cur),
            },
            StmtKind::Match { scrutinee, arms } => StmtKind::Match {
                scrutinee: rename_vars_in_expr(scrutinee, &cur),
                arms: arms
                    .iter()
                    .map(|a| {
                        let mut arm_map = cur.clone();
                        if let Some(ref b) = a.binding {
                            arm_map.remove(b);
                        }
                        MatchArm {
                            pattern: a.pattern.as_ref().map(|p| rename_vars_in_expr(p, &cur)),
                            binding: a.binding.clone(),
                            body: rename_vars_in_stmts(&a.body, &arm_map),
                        }
                    })
                    .collect(),
            },
            StmtKind::While {
                cond,
                invariants,
                decreases,
                body,
            } => StmtKind::While {
                cond: rename_vars_in_expr(cond, &cur),
                invariants: invariants
                    .iter()
                    .map(|i| rename_vars_in_expr(i, &cur))
                    .collect(),
                decreases: decreases.as_ref().map(|d| rename_vars_in_expr(d, &cur)),
                body: rename_vars_in_stmts(body, &cur),
            },
            StmtKind::Return(e) => StmtKind::Return(rename_vars_in_expr(e, &cur)),
            StmtKind::Expr(e) => StmtKind::Expr(rename_vars_in_expr(e, &cur)),
            other => other.clone(),
        };
        out.push(Stmt { kind, span: s.span });
    }
    out
}

fn mangle_ty_suffix(ty: &Type, const_env: &std::collections::BTreeMap<String, crate::state::ConstVal>) -> String {
    match ty {
        Type::Array(e, n) => format!("arr_{}_{}", mangle_ty_suffix(e, const_env), n),
        Type::NamedArray(e, name) => {
            let len = match const_env.get(name) {
                Some(crate::state::ConstVal::Int(v)) => v.to_string(),
                _ => name.replace("::", "__"),
            };
            format!("arr_{}_{}", mangle_ty_suffix(e, const_env), len)
        }
        Type::Slice(e) => format!("slice_{}", mangle_ty_suffix(e, const_env)),
        Type::Struct(n) | Type::Enum(n) => n.replace("::", "__"),
        Type::Resource { name, state } => format!("res_{}_{}", name.replace("::", "__"), state),
        Type::Generic { name, args } => {
            let parts: Vec<String> = args.iter().map(|a| mangle_ty_suffix(a, const_env)).collect();
            format!("{}__{}", name.replace("::", "__"), parts.join("__"))
        }
        Type::Unit => "unit".to_string(),
        other => other.display(),
    }
}

type FnBounds = (String, String, Vec<(String, Vec<TypeBound>)>);

impl<'a> Verifier<'a> {
    pub(crate) fn find_iface_decl(&self, name: &str) -> Option<&'a IfaceDecl> {
        self.program
            .ifaces
            .iter()
            .find(|i| i.name == name)
            .or_else(|| {
                if name.contains("::") || name.contains("__") {
                    let mangled = name.replace("::", "__");
                    return self.program.ifaces.iter().find(|i| i.name == mangled);
                }
                let matches: Vec<&'a IfaceDecl> = self
                    .program
                    .ifaces
                    .iter()
                    .filter(|i| short_name(&i.name) == name)
                    .collect();
                if matches.len() == 1 {
                    Some(matches[0])
                } else {
                    None
                }
            })
    }

    pub(crate) fn iface_method_sig_for_fn(
        &self,
        caller: &FnDecl,
        callee: &str,
        type_args: &[Type],
    ) -> Option<Rc<FnDecl>> {
        let rest = callee.strip_prefix("__iface::")?;
        if caller.type_params.is_empty() {
            return None;
        }
        let (iface_name, _method_name) = rest.rsplit_once("::")?;
        let Some(Type::TypeParam(tp_name)) = type_args.first() else {
            return None;
        };
        let has_bound = caller.type_bounds.iter().any(|(tp, bs)| {
            tp == tp_name
                && bs.iter().any(|b| {
                    let iface_match = if b.iface.contains("::")
                        || b.iface.contains("__")
                        || iface_name.contains("::")
                        || iface_name.contains("__")
                    {
                        b.iface == iface_name
                            || b.iface.replace("::", "__") == iface_name.replace("::", "__")
                    } else {
                        short_name(&b.iface) == short_name(iface_name)
                    };
                    iface_match && b.args == type_args[1..]
                })
        });
        if !has_bound {
            return None;
        }
        self.iface_method_sig(callee, type_args)
    }

    fn iface_method_sig(&self, callee: &str, type_args: &[Type]) -> Option<Rc<FnDecl>> {
        let rest = callee.strip_prefix("__iface::")?;
        let (iface_name, method_name) = rest.rsplit_once("::")?;
        let iface = self.find_iface_decl(iface_name)?;
        let m = iface.methods.iter().find(|m| m.name == method_name)?;

        let mut map = HashMap::new();
        if let Some(self_ty) = type_args.first() {
            map.insert("Self".to_string(), self_ty.clone());
        }
        for (tp, ta) in iface.type_params.iter().zip(type_args.iter().skip(1)) {
            map.insert(tp.clone(), ta.clone());
        }

        let params = m
            .params
            .iter()
            .map(|p| Param {
                name: p.name.clone(),
                ownership: p.ownership,
                ty: subst_type(&p.ty, &map),
                refinement: p.refinement.clone(),
                span: p.span,
            })
            .collect();

        Some(Rc::new(FnDecl {
            is_pub: true,
            crate_name: iface.crate_name.clone(),
            name: callee.to_string(),
            params,
            ret_ty: subst_type(&m.ret_ty, &map),
            ret_ownership: m.ret_ownership,
            ret_refinement: m.ret_refinement.clone(),
            effects: m.effects.clone(),
            requires: m.requires.clone(),
            ensures: m.ensures.clone(),
            decreases: m.decreases.clone(),
            body: Vec::new(),
            type_params: Vec::new(),
            type_bounds: Vec::new(),
            mono_origin: None,
            method_of: None,
            method_name: Some(m.name.clone()),
            is_extern_c: false,
            span: m.span,
        }))
    }

    fn normalize_liskov_ty(&self, ty: &Type) -> Type {
        match ty {
            Type::Generic { name, args } => {
                let mangled = format!(
                    "{}__{}",
                    name,
                    args.iter()
                        .map(|a| mangle_ty_suffix(a, &self.const_env))
                        .collect::<Vec<_>>()
                        .join("__")
                );
                if self
                    .program
                    .structs
                    .iter()
                    .any(|s| s.name == mangled && s.mono_origin.is_some())
                {
                    Type::Struct(mangled)
                } else if self
                    .program
                    .enums
                    .iter()
                    .any(|e| e.name == mangled && e.mono_origin.is_some())
                {
                    Type::Enum(mangled)
                } else {
                    ty.clone()
                }
            }
            Type::Slice(e) => Type::Slice(Box::new(self.normalize_liskov_ty(e))),
            Type::Array(e, n) => Type::Array(Box::new(self.normalize_liskov_ty(e)), *n),
            other => other.clone(),
        }
    }

    pub(crate) fn verify_iface_impls(&mut self, only_crate: &str) {
        self.verify_iface_decls_and_bounds(only_crate);
        self.verify_iface_impls_inner(only_crate, false);
    }

    pub(crate) fn verify_iface_decls_and_bounds(&mut self, crate_filter: &str) {
        let ifaces: Vec<IfaceDecl> = self
            .program
            .ifaces
            .iter()
            .filter(|i| {
                crate_filter.is_empty()
                    || i.crate_name.is_empty()
                    || i.crate_name == crate_filter
            })
            .cloned()
            .collect();
        for iface in &ifaces {
            for m in &iface.methods {
                let synth_fn = FnDecl {
                    is_pub: iface.is_pub,
                    crate_name: iface.crate_name.clone(),
                    name: format!("{}::{}", iface.name, m.name),
                    params: m.params.clone(),
                    ret_ty: m.ret_ty.clone(),
                    ret_ownership: m.ret_ownership,
                    ret_refinement: m.ret_refinement.clone(),
                    effects: m.effects.clone(),
                    requires: m.requires.clone(),
                    ensures: m.ensures.clone(),
                    decreases: m.decreases.clone(),
                    body: Vec::new(),
                    type_params: iface.type_params.clone(),
                    type_bounds: Vec::new(),
                    mono_origin: None,
                    method_of: None,
                    method_name: None,
                    is_extern_c: false,
                    span: m.span,
                };
                self.unmodeled_assumption = false;
        let mut st = VerifyState::new();
                st.crate_name = iface.crate_name.clone();
                for p in &m.params {
                    let p_ty = self.resolve_type(&p.ty, &synth_fn.name, &iface.crate_name, &p.span);
                    st.var_types.insert(p.name.clone(), p_ty);
                }
                let ret_ty = self.resolve_type(&m.ret_ty, &synth_fn.name, &iface.crate_name, &m.span);
                for p in &m.params {
                    if let Some(ref r) = p.refinement {
                        let p_ty = st.var_types.get(&p.name).cloned();
                        self.check_contract_opaque_privacy_with_v(
                            &synth_fn,
                            &st,
                            &ret_ty,
                            p_ty.as_ref(),
                            r,
                        );
                    }
                }
                if let Some(ref rr) = m.ret_refinement {
                    self.check_contract_opaque_privacy_with_v(
                        &synth_fn,
                        &st,
                        &ret_ty,
                        Some(&ret_ty),
                        rr,
                    );
                }
                for req in &m.requires {
                    self.check_contract_opaque_privacy(&synth_fn, &st, &ret_ty, req);
                }
                for ens in &m.ensures {
                    self.check_contract_opaque_privacy(&synth_fn, &st, &ret_ty, ens);
                }
                if let Some(ref dec) = m.decreases {
                    self.check_contract_opaque_privacy(&synth_fn, &st, &ret_ty, dec);
                }
            }
        }
        let fn_bounds: Vec<FnBounds> = self
            .program
            .functions
            .iter()
            .filter(|f| {
                !f.type_bounds.is_empty()
                    && (crate_filter.is_empty()
                        || f.crate_name.is_empty()
                        || f.crate_name == crate_filter)
            })
            .map(|f| (f.name.clone(), f.crate_name.clone(), f.type_bounds.clone()))
            .collect();
        for (fname, cname, bounds) in fn_bounds {
            for (tp, bs) in bounds {
                for b in bs {
                    if b.iface != "Copy" && self.find_iface_decl(&b.iface).is_none() {
                        self.emit_diag(
                            "E_IFACE_UNKNOWN",
                            Owner { function: &fname, crate_hint: &cname },
                            &b.span,
                            format!("unknown interface `{}` in bound on type parameter `{}`", b.iface, tp),
                            None,
                            format!("declare `iface {}` or import it before using it as a bound", b.iface),
                        );
                    }
                }
            }
        }
    }

    fn liskov_types_equal(&self, crate_name: &str, a: &Type, b: &Type) -> bool {
        match (a, b) {
            (Type::I64, Type::I64)
            | (Type::I32, Type::I32)
            | (Type::I16, Type::I16)
            | (Type::I8, Type::I8)
            | (Type::U64, Type::U64)
            | (Type::U32, Type::U32)
            | (Type::U16, Type::U16)
            | (Type::U8, Type::U8)
            | (Type::Usize, Type::Usize)
            | (Type::F32, Type::F32)
            | (Type::F64, Type::F64)
            | (Type::Bool, Type::Bool)
            | (Type::Unit, Type::Unit) => true,
            (Type::TypeParam(x), Type::TypeParam(y)) => x == y,
            (Type::Slice(x), Type::Slice(y)) => self.liskov_types_equal(crate_name, x, y),
            (Type::Array(x, m), Type::Array(y, n)) => {
                m == n && self.liskov_types_equal(crate_name, x, y)
            }
            (Type::NamedArray(x, m), Type::NamedArray(y, n)) => {
                m == n && self.liskov_types_equal(crate_name, x, y)
            }
            (
                Type::Generic { name: na, args: aa },
                Type::Generic { name: nb, args: ab },
            ) => {
                aa.len() == ab.len()
                    && (na == nb
                        || self.assignable_in_crate(
                            crate_name,
                            &Type::Struct(na.clone()),
                            &Type::Struct(nb.clone()),
                        ))
                    && aa
                        .iter()
                        .zip(ab)
                        .all(|(x, y)| self.liskov_types_equal(crate_name, x, y))
            }
            (Type::Struct(_), Type::Struct(_)) | (Type::Enum(_), Type::Enum(_)) => {
                self.assignable_in_crate(crate_name, a, b)
                    && self.assignable_in_crate(crate_name, b, a)
            }
            (
                Type::Resource { name: na, state: sa },
                Type::Resource { name: nb, state: sb },
            ) => {
                sa == sb
                    && (na == nb
                        || (self.assignable_in_crate(crate_name, a, b)
                            && self.assignable_in_crate(crate_name, b, a)))
            }
            _ => false,
        }
    }

    fn types_unify_impl(
        &self,
        a: &Type,
        b: &Type,
        subst: &mut HashMap<String, Type>,
        depth: usize,
    ) -> bool {
        if depth > 16 {
            return true;
        }
        let a = Self::resolve_unify_ty(a, subst, 0);
        let b = Self::resolve_unify_ty(b, subst, 0);
        if a == b {
            return true;
        }
        match (&a, &b) {
            (Type::TypeParam(p), other) | (other, Type::TypeParam(p)) => {
                if Self::ty_mentions_param(other, p) {
                    return false;
                }
                subst.insert(p.clone(), other.clone());
                true
            }
            (Type::Slice(x), Type::Slice(y)) => self.types_unify_impl(x, y, subst, depth + 1),
            (Type::Array(x, m), Type::Array(y, n)) => {
                m == n && self.types_unify_impl(x, y, subst, depth + 1)
            }
            (Type::NamedArray(x, m), Type::NamedArray(y, n)) => {
                let m_val = self.const_env.get(m).and_then(|v| match v {
                    crate::state::ConstVal::Int(i) if *i >= 0 => Some(*i as usize),
                    _ => None,
                });
                let n_val = self.const_env.get(n).and_then(|v| match v {
                    crate::state::ConstVal::Int(i) if *i >= 0 => Some(*i as usize),
                    _ => None,
                });
                let same_len = m == n || (m_val.is_some() && m_val == n_val);
                same_len && self.types_unify_impl(x, y, subst, depth + 1)
            }
            (Type::Array(x, m), Type::NamedArray(y, n))
            | (Type::NamedArray(x, n), Type::Array(y, m)) => {
                let n_val = self.const_env.get(n).and_then(|v| match v {
                    crate::state::ConstVal::Int(i) if *i >= 0 => Some(*i as usize),
                    _ => None,
                });
                n_val == Some(*m) && self.types_unify_impl(x, y, subst, depth + 1)
            }
            (
                Type::Generic { name: na, args: aa },
                Type::Generic { name: nb, args: ab },
            ) => {
                aa.len() == ab.len()
                    && (na == nb || short_name(na) == short_name(nb) && (na == nb || !na.contains("__") || !nb.contains("__")))
                    && aa
                        .iter()
                        .zip(ab)
                        .all(|(x, y)| self.types_unify_impl(x, y, subst, depth + 1))
            }
            (Type::Struct(na), Type::Struct(nb)) | (Type::Enum(na), Type::Enum(nb)) => na == nb,
            (
                Type::Resource { name: na, state: sa },
                Type::Resource { name: nb, state: sb },
            ) => na == nb && sa == sb,
            _ => false,
        }
    }

    fn resolve_unify_ty(ty: &Type, subst: &HashMap<String, Type>, depth: usize) -> Type {
        if depth > 16 {
            return ty.clone();
        }
        match ty {
            Type::TypeParam(p) => match subst.get(p) {
                Some(next) => Self::resolve_unify_ty(next, subst, depth + 1),
                None => ty.clone(),
            },
            Type::Slice(e) => Type::Slice(Box::new(Self::resolve_unify_ty(e, subst, depth + 1))),
            Type::Array(e, n) => {
                Type::Array(Box::new(Self::resolve_unify_ty(e, subst, depth + 1)), *n)
            }
            Type::NamedArray(e, n) => {
                Type::NamedArray(Box::new(Self::resolve_unify_ty(e, subst, depth + 1)), n.clone())
            }
            Type::Generic { name, args } => Type::Generic {
                name: name.clone(),
                args: args
                    .iter()
                    .map(|a| Self::resolve_unify_ty(a, subst, depth + 1))
                    .collect(),
            },
            other => other.clone(),
        }
    }

    fn ty_mentions_param(ty: &Type, p: &str) -> bool {
        match ty {
            Type::TypeParam(q) => q == p,
            Type::Slice(e) | Type::Array(e, _) | Type::NamedArray(e, _) => {
                Self::ty_mentions_param(e, p)
            }
            Type::Generic { args, .. } => args.iter().any(|a| Self::ty_mentions_param(a, p)),
            _ => false,
        }
    }

    fn tag_impl_ty(ty: &Type, tps: &[String], prefix: &str) -> Type {
        match ty {
            Type::TypeParam(p) if tps.contains(p) => Type::TypeParam(format!("{}:{}", prefix, p)),
            Type::Slice(e) => Type::Slice(Box::new(Self::tag_impl_ty(e, tps, prefix))),
            Type::Array(e, n) => Type::Array(Box::new(Self::tag_impl_ty(e, tps, prefix)), *n),
            Type::NamedArray(e, n) => {
                Type::NamedArray(Box::new(Self::tag_impl_ty(e, tps, prefix)), n.clone())
            }
            Type::Generic { name, args } => Type::Generic {
                name: name.clone(),
                args: args
                    .iter()
                    .map(|a| Self::tag_impl_ty(a, tps, prefix))
                    .collect(),
            },
            other => other.clone(),
        }
    }

    fn impls_overlap(&self, a: &IfaceImplDecl, b: &IfaceImplDecl) -> bool {
        if a.iface_args.len() != b.iface_args.len() {
            return false;
        }
        let a_target = Self::tag_impl_ty(&a.target_ty, &a.type_params, "$L");
        let b_target = Self::tag_impl_ty(&b.target_ty, &b.type_params, "$R");
        let mut subst = HashMap::new();
        if !self.types_unify_impl(&a_target, &b_target, &mut subst, 0) {
            return false;
        }
        for (aa, ba) in a.iface_args.iter().zip(&b.iface_args) {
            let at = Self::tag_impl_ty(aa, &a.type_params, "$L");
            let bt = Self::tag_impl_ty(ba, &b.type_params, "$R");
            if !self.types_unify_impl(&at, &bt, &mut subst, 0) {
                return false;
            }
        }
        true
    }

    fn verify_iface_impls_inner(&mut self, only_crate: &str, pre_mono: bool) {
        let mut seen_impls: Vec<(String, IfaceImplDecl)> = Vec::new();
        let impls = self.program.iface_impls.clone();

        for imp in &impls {
            let is_local = only_crate.is_empty()
                || imp.crate_name.is_empty()
                || imp.crate_name == only_crate;
            let Some(iface) = self.find_iface_decl(&imp.iface_name).cloned() else {
                if is_local {
                    self.emit_diag(
                        "E_IFACE_UNKNOWN",
                        Owner { function: &imp.target_base, crate_hint: &imp.crate_name },
                        &imp.span,
                        format!("unknown interface `{}` in `impl`", imp.iface_name),
                        None,
                        format!(
                            "declare `iface {}` or import it before implementing",
                            imp.iface_name
                        ),
                    );
                }
                continue;
            };

            let iface_key = if iface.crate_name.is_empty() {
                iface.name.clone()
            } else {
                format!("{}::{}", iface.crate_name, iface.name)
            };

            let overlaps = seen_impls
                .iter()
                .any(|(prev_iface, prev_imp)| prev_iface == &iface_key && self.impls_overlap(prev_imp, imp));
            if overlaps {
                let diag_crate = if is_local || only_crate.is_empty() {
                    imp.crate_name.as_str()
                } else {
                    only_crate
                };
                self.emit_diag(
                    "E_IFACE_DUPLICATE_IMPL",
                    Owner { function: &imp.target_base, crate_hint: diag_crate },
                    &imp.span,
                    format!(
                        "overlapping or duplicate implementation of interface `{}` for `{}`",
                        imp.iface_name,
                        imp.target_ty.display()
                    ),
                    None,
                    format!(
                        "keep at most one non-overlapping `impl {} for {}` block across crates",
                        imp.iface_name,
                        imp.target_ty.display()
                    ),
                );
                continue;
            }
            seen_impls.push((iface_key, imp.clone()));

            if !is_local {
                continue;
            }

            let mut ty_subst = HashMap::new();
            ty_subst.insert("Self".to_string(), imp.target_ty.clone());
            for (tp, ta) in iface.type_params.iter().zip(imp.iface_args.iter()) {
                ty_subst.insert(tp.clone(), ta.clone());
            }

            let impl_map: HashMap<&str, &str> = imp
                .method_fns
                .iter()
                .map(|(m, f)| (m.as_str(), f.as_str()))
                .collect();

            for im in &iface.methods {
                let Some(&impl_fn_name) = impl_map.get(im.name.as_str()) else {
                    self.emit_diag(
                        "E_IFACE_MISSING_METHOD",
                        Owner { function: &imp.target_base, crate_hint: &imp.crate_name },
                        &imp.span,
                        format!(
                            "`impl {} for {}` is missing required method `{}`",
                            iface.name, imp.target_base, im.name
                        ),
                        Some(format!("fn {} in iface {}", im.name, iface.name)),
                        format!("implement `fn {}` inside `impl {} for {}`", im.name, iface.name, imp.target_base),
                    );
                    continue;
                };

                let found_fn = self
                    .program
                    .functions
                    .iter()
                    .find(|f| f.name == impl_fn_name)
                    .cloned();

                let Some(impl_fn) = found_fn else {
                    if !pre_mono && !imp.type_params.is_empty() {
                        continue;
                    }
                    self.emit_diag(
                        "E_IFACE_MISSING_METHOD",
                        Owner { function: &imp.target_base, crate_hint: &imp.crate_name },
                        &imp.span,
                        format!(
                            "`impl {} for {}` references missing method function `{}`",
                            iface.name, imp.target_base, impl_fn_name
                        ),
                        None,
                        format!("ensure `fn {}` is defined in `impl {} for {}`", im.name, iface.name, imp.target_base),
                    );
                    continue;
                };

                self.verify_liskov_method(&iface, im, imp, &impl_fn, &ty_subst);
            }
        }
    }

    fn verify_liskov_method(
        &mut self,
        iface: &IfaceDecl,
        im: &IfaceMethodDecl,
        imp: &IfaceImplDecl,
        impl_fn: &FnDecl,
        ty_subst: &HashMap<String, Type>,
    ) {
        if impl_fn.params.len() != im.params.len() {
            self.emit_fn_diag(
                impl_fn,
                "E_IFACE_SIG_MISMATCH",
                &impl_fn.span,
                format!(
                    "method `{}` in `impl {} for {}` expects {} param(s), found {}",
                    im.name,
                    iface.name,
                    imp.target_base,
                    im.params.len(),
                    impl_fn.params.len()
                ),
                None,
                format!("match the parameter count declared in `iface {}`", iface.name),
            );
            return;
        }

        let mut param_rename = HashMap::new();
        for (ip, fp) in im.params.iter().zip(impl_fn.params.iter()) {
            let expected_res = self.resolve_type(
                &subst_type(&ip.ty, ty_subst),
                &impl_fn.name,
                &impl_fn.crate_name,
                &impl_fn.span,
            );
            let expected_ty = self.normalize_liskov_ty(&expected_res);
            let actual_res = self.resolve_type(
                &fp.ty,
                &impl_fn.name,
                &impl_fn.crate_name,
                &fp.span,
            );
            let actual_ty = self.normalize_liskov_ty(&actual_res);
            if ip.ownership != fp.ownership
                || !self.liskov_types_equal(&impl_fn.crate_name, &expected_ty, &actual_ty)
            {
                self.emit_fn_diag(
                    impl_fn,
                    "E_IFACE_SIG_MISMATCH",
                    &fp.span,
                    format!(
                        "parameter `{}` in `impl {} for {}::{}` has incompatible signature (expected `{:?} {}`, found `{:?} {}`)",
                        fp.name,
                        iface.name,
                        imp.target_base,
                        im.name,
                        ip.ownership,
                        expected_ty.display(),
                        fp.ownership,
                        actual_ty.display()
                    ),
                    None,
                    format!("match parameter type and ownership declared in `iface {}`", iface.name),
                );
                return;
            }
            if ip.name != fp.name {
                param_rename.insert(ip.name.clone(), fp.name.clone());
            }
        }

        let expected_ret_res = self.resolve_type(
            &subst_type(&im.ret_ty, ty_subst),
            &impl_fn.name,
            &impl_fn.crate_name,
            &impl_fn.span,
        );
        let expected_ret = self.normalize_liskov_ty(&expected_ret_res);
        let actual_ret_res = self.resolve_type(
            &impl_fn.ret_ty,
            &impl_fn.name,
            &impl_fn.crate_name,
            &impl_fn.span,
        );
        let actual_ret = self.normalize_liskov_ty(&actual_ret_res);
        if im.ret_ownership != impl_fn.ret_ownership
            || !self.liskov_types_equal(&impl_fn.crate_name, &expected_ret, &actual_ret)
        {
            self.emit_fn_diag(
                impl_fn,
                "E_IFACE_SIG_MISMATCH",
                &impl_fn.span,
                format!(
                    "return type of `{}` in `impl {} for {}` does not match `iface {}` (expected `{}`, found `{}`)",
                    im.name,
                    iface.name,
                    imp.target_base,
                    iface.name,
                    expected_ret.display(),
                    actual_ret.display()
                ),
                None,
                format!("return `{}` as declared in `iface {}`", expected_ret.display(), iface.name),
            );
            return;
        }

        let allowed_effs: BTreeSet<&str> = im.effects.iter().map(String::as_str).collect();
        for eff in &impl_fn.effects {
            if !allowed_effs.contains(eff.as_str()) {
                self.emit_fn_diag(
                    impl_fn,
                    "E_IFACE_EFFECT_VIOLATION",
                    &impl_fn.span,
                    format!(
                        "Liskov effect violation: `impl {} for {}::{}` declares effect `{}` not allowed by `iface {}`",
                        iface.name, imp.target_base, im.name, eff, iface.name
                    ),
                    Some(format!("impl.effects ⊆ iface.effects ({:?})", im.effects)),
                    format!(
                        "remove effect `{}` from `{}` or declare it in `iface {}`",
                        eff, im.name, iface.name
                    ),
                );
            }
        }

        let has_req_checks = !impl_fn.requires.is_empty()
            || impl_fn.params.iter().any(|p| p.refinement.is_some());
        let has_ens_checks = !im.ensures.is_empty() || im.ret_refinement.is_some();
        let has_im_contracts = !im.requires.is_empty()
            || !im.ensures.is_empty()
            || im.ret_refinement.is_some()
            || im.decreases.is_some()
            || im.params.iter().any(|p| p.refinement.is_some());
        if !has_req_checks && !has_ens_checks && !has_im_contracts {
            return;
        }

        self.unmodeled_assumption = false;
        let mut st = VerifyState::new();
        st.crate_name = impl_fn.crate_name.clone();
        let mut pre_subst: HashMap<String, LinExpr> = HashMap::new();
        let mut param_tys: Vec<(String, Ownership, Type)> = Vec::new();

        for p in &impl_fn.params {
            let p_res = self.resolve_type(
                &p.ty,
                &impl_fn.name,
                &impl_fn.crate_name,
                &p.span,
            );
            let p_ty = self.normalize_liskov_ty(&p_res);
            st.var_types.insert(p.name.clone(), p_ty.clone());
            st.var_ownership.insert(p.name.clone(), p.ownership);
            st.bind_ssa(p.name.clone(), p.name.clone());
            pre_subst.insert(p.name.clone(), LinExpr::var(&p.name));
            if p_ty.is_numeric() || p_ty == Type::Bool {
                self.assume_range_for_type(&mut st, &p_ty, &p.name);
            } else if matches!(p_ty, Type::Slice(_)) {
                let len_key = format!("{}.len", p.name);
                st.bind_ssa(len_key.clone(), len_key.clone());
                st.slice_len_keys.insert(len_key.clone());
                st.assume_slice_len_range(&len_key);
                pre_subst.insert(len_key.clone(), LinExpr::var(&len_key));
            } else if let Type::Struct(ref sname) = p_ty {
                self.register_struct_fields_ssa_generic(&mut st, &p.name, sname, &[], 0);
                self.assume_invariants_at(&mut st, &p.name, sname, 0);
                let mut fkeys = BTreeSet::new();
                self.collect_struct_field_keys_generic(&p.name, sname, &[], &mut fkeys, 0);
                for fk in fkeys {
                    let ssa = st.current_ssa(&fk);
                    pre_subst.insert(fk, LinExpr::var(ssa));
                }
            } else if let Type::Generic { ref name, ref args } = p_ty {
                self.register_struct_fields_ssa_generic(&mut st, &p.name, name, args, 0);
                self.assume_invariants_at_generic(&mut st, &p.name, name, args);
                let mut fkeys = BTreeSet::new();
                self.collect_struct_field_keys_generic(&p.name, name, args, &mut fkeys, 0);
                for fk in fkeys {
                    let ssa = st.current_ssa(&fk);
                    pre_subst.insert(fk, LinExpr::var(ssa));
                }
            }
            param_tys.push((p.name.clone(), p.ownership, p_ty));
        }

        if has_im_contracts {
            for (ip, fp) in im.params.iter().zip(impl_fn.params.iter()) {
                if let Some(ref r) = ip.refinement {
                    let renamed = rename_vars_in_expr(r, &param_rename);
                    let p_ty = st.var_types.get(&fp.name).cloned();
                    self.check_contract_opaque_privacy_with_v(
                        impl_fn,
                        &st,
                        &actual_ret,
                        p_ty.as_ref(),
                        &renamed,
                    );
                }
            }
            if let Some(ref rr) = im.ret_refinement {
                let renamed = rename_vars_in_expr(rr, &param_rename);
                self.check_contract_opaque_privacy_with_v(
                    impl_fn,
                    &st,
                    &actual_ret,
                    Some(&actual_ret),
                    &renamed,
                );
            }
            for req in &im.requires {
                let renamed = rename_vars_in_expr(req, &param_rename);
                self.check_contract_opaque_privacy(impl_fn, &st, &actual_ret, &renamed);
            }
            for ens in &im.ensures {
                let renamed = rename_vars_in_expr(ens, &param_rename);
                self.check_contract_opaque_privacy(impl_fn, &st, &actual_ret, &renamed);
            }
            if let Some(ref dec) = im.decreases {
                let renamed = rename_vars_in_expr(dec, &param_rename);
                self.check_contract_opaque_privacy(impl_fn, &st, &actual_ret, &renamed);
            }
        }
        if !has_req_checks && !has_ens_checks {
            return;
        }

        for (ip, fp) in im.params.iter().zip(impl_fn.params.iter()) {
            if let Some(ref pref) = ip.refinement {
                let mut ref_map = param_rename.clone();
                ref_map.insert("v".to_string(), fp.name.clone());
                let renamed = rename_vars_in_expr(pref, &ref_map);
                match self.expr_to_formula(&renamed, &st, &HashMap::new()) {
                    Some(f) => st.path_conds.push(f),
                    None => self.unmodeled_assumption = true,
                }
            }
        }

        for req in &im.requires {
            let renamed = rename_vars_in_expr(req, &param_rename);
            match self.expr_to_formula(&renamed, &st, &HashMap::new()) {
                Some(f) => st.path_conds.push(f),
                None => self.unmodeled_assumption = true,
            }
        }

        for fp in &impl_fn.params {
            if let Some(ref pref) = fp.refinement {
                let mut vmap = HashMap::new();
                vmap.insert("v".to_string(), fp.name.clone());
                let renamed = rename_vars_in_expr(pref, &vmap);
                match self.expr_to_formula(&renamed, &st, &HashMap::new()) {
                    Some(goal) => {
                        self.check_obligation(
                            impl_fn,
                            &mut st,
                            &goal,
                            Obligation {
                                code: "E_IFACE_LISKOV_REQ",
                                msg: &format!(
                                    "Liskov precondition violation: parameter `{}` refinement `{}` in `impl {} for {}::{}` is stronger than `iface {}`",
                                    fp.name,
                                    pref.to_source(),
                                    iface.name,
                                    imp.target_base,
                                    im.name,
                                    iface.name
                                ),
                                violated: Some(format!("iface.req => {}", pref.to_source())),
                                span: &pref.span,
                                hint: "weaken parameter refinement to match or generalize the interface",
                            },
                        );
                    }
                    None => self.push_undecidable(impl_fn, pref),
                }
            }
        }

        for impl_req in &impl_fn.requires {
            match self.expr_to_formula(impl_req, &st, &HashMap::new()) {
                Some(goal) => {
                    self.check_obligation(
                        impl_fn,
                        &mut st,
                        &goal,
                        Obligation {
                            code: "E_IFACE_LISKOV_REQ",
                            msg: &format!(
                                "Liskov precondition violation: `impl {} for {}::{}` strengthens `req {}` beyond `iface {}`",
                                iface.name,
                                imp.target_base,
                                im.name,
                                impl_req.to_source(),
                                iface.name
                            ),
                            violated: Some(format!("iface.req => req {}", impl_req.to_source())),
                            span: &impl_req.span,
                            hint: &format!(
                                "weaken `req {}` on `{}` so any caller satisfying `iface {}` can call it",
                                impl_req.to_source(),
                                im.name,
                                iface.name
                            ),
                        },
                    );
                }
                None => self.push_undecidable(impl_fn, impl_req),
            }
        }

        if !has_ens_checks {
            return;
        }

        for (pname, own, p_ty) in &param_tys {
            let is_mutable_non_view = *own != Ownership::View
                && matches!(p_ty, Type::Struct(_) | Type::Generic { .. } | Type::TypeParam(_));
            if *own == Ownership::Inout || is_mutable_non_view {
                let post_ssa = st.fresh_input(&format!("{}_post", pname));
                st.bind_ssa(pname.clone(), post_ssa.clone());
                if *own == Ownership::Inout {
                    if p_ty.is_numeric() || *p_ty == Type::Bool {
                        self.assume_range_for_type(&mut st, p_ty, &post_ssa);
                    } else if matches!(p_ty, Type::Slice(_)) {
                        let len_key = format!("{}.len", pname);
                        let post_len = st.fresh_input(&format!("{}_post.len", pname));
                        st.bind_ssa(len_key, post_len.clone());
                        st.assume_slice_len_range(&post_len);
                    }
                }
                if let Type::Struct(ref sname) = p_ty {
                    self.havoc_struct_fields_generic(&mut st, pname, sname, &[], 0);
                    self.assume_invariants_at(&mut st, pname, sname, 0);
                } else if let Type::Generic { ref name, ref args } = p_ty {
                    self.havoc_struct_fields_generic(&mut st, pname, name, args, 0);
                    self.assume_invariants_at_generic(&mut st, pname, name, args);
                }
            }
        }

        st.var_types.insert("ret".to_string(), actual_ret.clone());
        st.bind_ssa("ret".to_string(), "ret".to_string());
        st.define("ret", Term::Input);
        if actual_ret.is_numeric() || actual_ret == Type::Bool {
            self.assume_range_for_type(&mut st, &actual_ret, "ret");
        } else if matches!(actual_ret, Type::Slice(_)) {
            st.bind_ssa("ret.len".to_string(), "ret.len".to_string());
            st.slice_len_keys.insert("ret.len".to_string());
            st.assume_slice_len_range("ret.len");
        } else if let Type::Struct(ref sname) = actual_ret {
            self.register_struct_fields_ssa_generic(&mut st, "ret", sname, &[], 0);
            self.assume_invariants_at(&mut st, "ret", sname, 0);
        } else if let Type::Generic { ref name, ref args } = actual_ret {
            self.register_struct_fields_ssa_generic(&mut st, "ret", name, args, 0);
            self.assume_invariants_at_generic(&mut st, "ret", name, args);
        }

        if let Some(ref rref) = impl_fn.ret_refinement {
            let mut vmap = HashMap::new();
            vmap.insert("v".to_string(), "ret".to_string());
            let renamed = rename_vars_in_expr(rref, &vmap);
            match self.expr_to_formula(&renamed, &st, &HashMap::new()) {
                Some(f) => st.path_conds.push(f),
                None => self.unmodeled_assumption = true,
            }
        }

        for impl_ens in &impl_fn.ensures {
            let mut old_paths = Vec::new();
            let rewritten = rewrite_old(impl_ens, &mut old_paths);
            let mut ens_subst = HashMap::new();
            for path in &old_paths {
                let before = self.resolve_pre_old_lin(&st, &actual_ret, &pre_subst, path, impl_ens.span);
                if let Some(b) = before {
                    bind_old(&mut ens_subst, path, b);
                }
            }
            match self.expr_to_formula(&rewritten, &st, &ens_subst) {
                Some(f) => st.path_conds.push(f),
                None => self.unmodeled_assumption = true,
            }
        }

        if let Some(ref rref) = im.ret_refinement {
            let mut ref_map = param_rename.clone();
            ref_map.insert("v".to_string(), "ret".to_string());
            let renamed = rename_vars_in_expr(rref, &ref_map);
            match self.expr_to_formula(&renamed, &st, &HashMap::new()) {
                Some(goal) => {
                    self.check_obligation(
                        impl_fn,
                        &mut st,
                        &goal,
                        Obligation {
                            code: "E_IFACE_LISKOV_ENS",
                            msg: &format!(
                                "Liskov postcondition violation: `impl {} for {}::{}` does not imply `iface {}` return refinement `{}`",
                                iface.name,
                                imp.target_base,
                                im.name,
                                iface.name,
                                rref.to_source()
                            ),
                            violated: Some(format!("(iface.req && impl.ens) => {}", rref.to_source())),
                            span: &impl_fn.span,
                            hint: &format!("strengthen `ens` on `{}` to guarantee `{}`", im.name, rref.to_source()),
                        },
                    );
                }
                None => self.push_undecidable(impl_fn, rref),
            }
        }

        for iface_ens in &im.ensures {
            let renamed = rename_vars_in_expr(iface_ens, &param_rename);
            let mut old_paths = Vec::new();
            let rewritten = rewrite_old(&renamed, &mut old_paths);
            let mut ens_subst = HashMap::new();
            for path in &old_paths {
                let before = self.resolve_pre_old_lin(&st, &actual_ret, &pre_subst, path, iface_ens.span);
                if let Some(b) = before {
                    bind_old(&mut ens_subst, path, b);
                }
            }
            match self.expr_to_formula(&rewritten, &st, &ens_subst) {
                Some(goal) => {
                    self.check_obligation(
                        impl_fn,
                        &mut st,
                        &goal,
                        Obligation {
                            code: "E_IFACE_LISKOV_ENS",
                            msg: &format!(
                                "Liskov postcondition violation: `impl {} for {}::{}` does not imply `iface {}` contract `ens {}`",
                                iface.name,
                                imp.target_base,
                                im.name,
                                iface.name,
                                iface_ens.to_source()
                            ),
                            violated: Some(format!("(iface.req && impl.ens) => ens {}", iface_ens.to_source())),
                            span: &impl_fn.span,
                            hint: &format!(
                                "strengthen `ens` on `{}` to guarantee `{}`",
                                im.name,
                                iface_ens.to_source()
                            ),
                        },
                    );
                }
                None => self.push_undecidable(impl_fn, iface_ens),
            }
        }
    }

    fn resolve_pre_old_lin(
        &self,
        st: &VerifyState,
        ret_ty: &Type,
        pre_subst: &HashMap<String, LinExpr>,
        path: &str,
        span: Span,
    ) -> Option<LinExpr> {
        if let Some(lin) = pre_subst.get(path) {
            return Some(lin.clone());
        }
        let (_, expanded) = self.resolve_model_path(st, Some(ret_ty), path, span)?;
        self.expr_to_lin(&expanded, st, pre_subst)
    }

    pub(crate) fn can_verify_generic_modular(&self, f: &FnDecl) -> bool {
        if f.type_params.is_empty() {
            return false;
        }
        let has_unresolved_container = f
            .params
            .iter()
            .any(|p| contains_unresolved_generic_container(&p.ty))
            || contains_unresolved_generic_container(&f.ret_ty);
        if has_unresolved_container {
            return false;
        }
        !stmts_call_other_generic_or_container(&f.body, self)
    }

    pub fn verify_modular_generics(
        &mut self,
        cache: &mut word_hash::ProofCache,
        use_cache: bool,
    ) -> (Vec<String>, crate::VerifyReport) {
        let crate_filter = self.cap_policy.crate_name.clone();
        self.verify_modular_generics_impl(&crate_filter, use_cache, ModCache::File(cache))
    }

    pub fn verify_modular_generics_with_crate_cache(
        &mut self,
        cache: &word_hash::CrateProofCache,
        use_cache: bool,
    ) -> (Vec<String>, crate::VerifyReport) {
        let crate_filter = cache.crate_name().to_string();
        self.verify_modular_generics_impl(&crate_filter, use_cache, ModCache::Crate(cache))
    }

    fn verify_modular_generics_impl(
        &mut self,
        crate_filter: &str,
        use_cache: bool,
        mut cache: ModCache<'_>,
    ) -> (Vec<String>, crate::VerifyReport) {
        self.ensure_consts_evaluated();
        self.emit_item_diags(crate_filter);
        if self.diagnostics.iter().any(|d| d.code == "E_RECURSIVE_TYPE") {
            return (
                Vec::new(),
                crate::VerifyReport {
                    total_functions: 0,
                    cached_hits: 0,
                    proven_obligations: 0,
                    eliminated_bounds_checks: 0,
                    eliminated_div_checks: 0,
                    proof_hashes: std::collections::BTreeMap::new(),
                    diagnostics: self.diagnostics.clone(),
                },
            );
        }
        self.verify_iface_decls_and_bounds(crate_filter);
        self.verify_iface_impls_inner(crate_filter, true);

        let mut verified_names = Vec::new();
        let mut cached_hits = 0usize;
        let mut total_obligations = 0usize;
        let mut total_bounds = 0usize;
        let mut total_divs = 0usize;
        let mut proof_hashes = std::collections::BTreeMap::new();

        let program = self.program;
        let (generics, skipped): (Vec<&FnDecl>, Vec<&FnDecl>) = program
            .functions
            .iter()
            .filter(|f| {
                !f.type_params.is_empty()
                    && (crate_filter.is_empty()
                        || f.crate_name.is_empty()
                        || f.crate_name == crate_filter)
            })
            .partition(|f| self.can_verify_generic_modular(f));
        for f in skipped {
            self.check_transitive_budget(f);
        }

        self.ensure_placed();
        for &f in &generics {
            let phash = self.proof_hash_for_fn(f);
            proof_hashes.insert(crate::cap::fn_canonical_key(f), phash.clone());
            if use_cache && cache.is_verified(&phash) {
                cached_hits += 1;
                verified_names.push(f.name.clone());
                continue;
            }
            let err_before = self.diagnostics.len();
            let (obs, bnds, divs) = self.verify_fn(f);
            total_obligations += obs;
            total_bounds += bnds;
            total_divs += divs;
            if self.diagnostics.len() == err_before {
                cache.mark_verified(phash);
                verified_names.push(f.name.clone());
            }
        }

        (
            verified_names,
            crate::VerifyReport {
                total_functions: generics.len(),
                cached_hits,
                proven_obligations: total_obligations,
                eliminated_bounds_checks: total_bounds,
                eliminated_div_checks: total_divs,
                proof_hashes,
                diagnostics: self.diagnostics.clone(),
            },
        )
    }
}

enum ModCache<'c> {
    File(&'c mut word_hash::ProofCache),
    Crate(&'c word_hash::CrateProofCache),
}

impl ModCache<'_> {
    fn is_verified(&self, hash: &str) -> bool {
        match self {
            Self::File(c) => c.is_verified(hash),
            Self::Crate(c) => c.is_verified(hash),
        }
    }

    fn mark_verified(&mut self, hash: String) {
        match self {
            Self::File(c) => c.mark_verified(hash),
            Self::Crate(c) => {
                let _ = c.mark_verified(&hash);
            }
        }
    }
}

fn contains_unresolved_generic_container(ty: &Type) -> bool {
    match ty {
        Type::Generic { .. } => true,
        Type::Slice(e) | Type::Array(e, _) | Type::NamedArray(e, _) => {
            contains_unresolved_generic_container(e)
        }
        _ => false,
    }
}

fn stmts_call_other_generic_or_container(stmts: &[Stmt], v: &Verifier<'_>) -> bool {
    stmts.iter().any(|s| match &s.kind {
        StmtKind::Let { ty, value, .. } => {
            contains_unresolved_generic_container(ty) || expr_calls_generic_or_container(value, v)
        }
        StmtKind::LetMatch {
            ty,
            scrutinee,
            arms,
            ..
        } => {
            contains_unresolved_generic_container(ty)
                || expr_calls_generic_or_container(scrutinee, v)
                || arms
                    .iter()
                    .any(|a| stmts_call_other_generic_or_container(&a.body, v))
        }
        StmtKind::Assign { value, .. } | StmtKind::FieldAssign { value, .. } => {
            expr_calls_generic_or_container(value, v)
        }
        StmtKind::IndexAssign { index, value, .. } => {
            expr_calls_generic_or_container(index, v) || expr_calls_generic_or_container(value, v)
        }
        StmtKind::If {
            cond,
            then_body,
            else_body,
        } => {
            expr_calls_generic_or_container(cond, v)
                || stmts_call_other_generic_or_container(then_body, v)
                || stmts_call_other_generic_or_container(else_body, v)
        }
        StmtKind::Match { scrutinee, arms } => {
            expr_calls_generic_or_container(scrutinee, v)
                || arms
                    .iter()
                    .any(|a| stmts_call_other_generic_or_container(&a.body, v))
        }
        StmtKind::While { cond, body, .. } => {
            expr_calls_generic_or_container(cond, v)
                || stmts_call_other_generic_or_container(body, v)
        }
        StmtKind::Return(e) | StmtKind::Expr(e) => expr_calls_generic_or_container(e, v),
        StmtKind::Break | StmtKind::Transition { .. } | StmtKind::Consume { .. } => false,
    })
}

fn expr_calls_generic_or_container(e: &Expr, v: &Verifier<'_>) -> bool {
    match &e.kind {
        ExprKind::Call {
            callee,
            args,
            type_args,
        } => {
            if !callee.starts_with("__iface::") && !callee.starts_with("mem.") {
                if !type_args.is_empty() {
                    return true;
                }
                if v.program
                    .functions
                    .iter()
                    .any(|f| f.name == *callee && !f.type_params.is_empty())
                {
                    return true;
                }
            }
            args.iter().any(|a| expr_calls_generic_or_container(a, v))
        }
        ExprKind::StructLit {
            name,
            fields,
            type_args,
        } => {
            !type_args.is_empty()
                || v.program
                    .structs
                    .iter()
                    .any(|s| s.name == *name && !s.type_params.is_empty())
                || fields
                    .iter()
                    .any(|(_, val)| expr_calls_generic_or_container(val, v))
        }
        ExprKind::EnumVariant {
            enum_name,
            payload,
            type_args,
            ..
        } => {
            !type_args.is_empty()
                || v.program
                    .enums
                    .iter()
                    .any(|en| en.name == *enum_name && !en.type_params.is_empty())
                || payload
                    .as_deref()
                    .is_some_and(|p| expr_calls_generic_or_container(p, v))
        }
        ExprKind::BinOp(_, l, r) | ExprKind::Index(l, r) => {
            expr_calls_generic_or_container(l, v) || expr_calls_generic_or_container(r, v)
        }
        ExprKind::UnOp(_, x)
        | ExprKind::Cast(x, _)
        | ExprKind::FieldAccess(x, _)
        | ExprKind::ArrayRepeat(x, _)
        | ExprKind::ArrayRepeatConst(x, _) => expr_calls_generic_or_container(x, v),
        ExprKind::ArrayLit(xs) => xs.iter().any(|x| expr_calls_generic_or_container(x, v)),
        _ => false,
    }
}
