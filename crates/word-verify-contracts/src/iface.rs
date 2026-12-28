use crate::{Bindings, ContractIssue, Contracts};
use std::collections::BTreeSet;
use std::collections::HashMap;
use std::sync::Arc;
use word_ast::ast::*;

fn short_name(name: &str) -> &str {
    let s = name.rsplit("::").next().unwrap_or(name);
    s.rsplit_once("__").map_or(s, |(_, t)| t)
}

pub fn subst_type(ty: &Type, map: &HashMap<String, Type>) -> Type {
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

pub fn rename_vars_in_expr(expr: &Expr, map: &HashMap<String, String>) -> Expr {
    if map.is_empty()
        || expr
            .range_spec()
            .is_some_and(|spec| spec.subject == Subject::AliasParam)
    {
        return expr.clone();
    }
    let span = expr.span;
    let kind = match &expr.kind {
        ExprKind::Quantifier {
            forall,
            binder,
            lower,
            upper,
            inclusive,
            body,
        } => {
            let mut scoped = map.clone();
            let mut fresh = binder.clone();
            while scoped.values().any(|v| v == &fresh) {
                fresh.push('$');
            }
            scoped.insert(binder.clone(), fresh.clone());
            ExprKind::Quantifier {
                forall: *forall,
                binder: fresh,
                lower: Box::new(rename_vars_in_expr(lower, map)),
                upper: Box::new(rename_vars_in_expr(upper, map)),
                inclusive: *inclusive,
                body: Box::new(rename_vars_in_expr(body, &scoped)),
            }
        }
        ExprKind::Closure(closure) => {
            let mut closure = closure.clone();
            let mut outer = map.clone();
            for param in &closure.params {
                outer.remove(&param.name);
            }
            closure.body = match &closure.body {
                ClosureBody::Expr(body) => ClosureBody::Expr(rename_vars_in_expr(body, &outer)),
                ClosureBody::Block(body) => ClosureBody::Block(rename_vars_in_stmts(body, &outer)),
            };
            ExprKind::Closure(closure)
        }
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
                        origin: a.origin,
                        inout: a.inout,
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
    rename_block(stmts, map).0
}

fn rename_block(
    stmts: &[Stmt],
    map: &HashMap<String, String>,
) -> (Vec<Stmt>, HashMap<String, String>) {
    let mut cur = map.clone();
    let mut out = Vec::with_capacity(stmts.len());
    for s in stmts {
        let kind = match &s.kind {
            StmtKind::GhostLet {
                name,
                ty,
                value,
                update,
            } => {
                let value = rename_vars_in_expr(value, &cur);
                let target = if *update {
                    let root = name.split('.').next().unwrap_or(name);
                    let renamed = cur.get(root).map(String::as_str).unwrap_or(root);
                    format!("{}{}", renamed, &name[root.len()..])
                } else {
                    cur.remove(name);
                    name.clone()
                };
                StmtKind::GhostLet {
                    update: *update,
                    name: target,
                    ty: ty.clone(),
                    value,
                }
            }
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
                    refinement: refinement
                        .as_ref()
                        .map(|r| rename_vars_in_expr(r, &ref_map)),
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
                            origin: a.origin,
                            inout: a.inout,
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
                    refinement: refinement
                        .as_ref()
                        .map(|r| rename_vars_in_expr(r, &ref_map)),
                    scrutinee: scr,
                    arms: new_arms,
                }
            }
            StmtKind::Assign { name, value } => StmtKind::Assign {
                name: cur.get(name).cloned().unwrap_or_else(|| name.clone()),
                value: rename_vars_in_expr(value, &cur),
            },
            StmtKind::PlaceAssign { target, value } => StmtKind::PlaceAssign {
                target: rename_vars_in_expr(target, &cur),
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
                fields,
                array,
                index,
                value,
            } => StmtKind::IndexAssign {
                fields: fields.clone(),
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
                            origin: a.origin,
                            inout: a.inout,
                            pattern: a.pattern.as_ref().map(|p| rename_vars_in_expr(p, &cur)),
                            binding: a.binding.clone(),
                            body: rename_vars_in_stmts(&a.body, &arm_map),
                        }
                    })
                    .collect(),
            },
            StmtKind::While {
                test_prefix,
                cond,
                invariants,
                decreases,
                body,
            } => {
                let (test_prefix, test_names) = rename_block(test_prefix, &cur);
                StmtKind::While {
                    test_prefix,
                    cond: rename_vars_in_expr(cond, &test_names),
                    invariants: invariants
                        .iter()
                        .map(|i| rename_vars_in_expr(i, &cur))
                        .collect(),
                    decreases: decreases.as_ref().map(|d| rename_vars_in_expr(d, &cur)),
                    body: rename_vars_in_stmts(body, &cur),
                }
            }
            StmtKind::Return(e) => StmtKind::Return(rename_vars_in_expr(e, &cur)),
            StmtKind::Expr(e) => StmtKind::Expr(rename_vars_in_expr(e, &cur)),
            other => other.clone(),
        };
        out.push(Stmt { kind, span: s.span });
    }
    (out, cur)
}

fn mangle_ty_suffix(
    ty: &Type,
    const_env: &std::collections::BTreeMap<String, word_hir::ConstVal>,
) -> String {
    match ty {
        Type::Array(e, n) => format!("arr_{}_{}", mangle_ty_suffix(e, const_env), n),
        Type::NamedArray(e, name) => {
            let len = match const_env.get(name) {
                Some(word_hir::ConstVal::Int(v)) => v.to_string(),
                _ => name.replace("::", "__"),
            };
            format!("arr_{}_{}", mangle_ty_suffix(e, const_env), len)
        }
        Type::Slice(e) => format!("slice_{}", mangle_ty_suffix(e, const_env)),
        Type::Struct(n) | Type::Enum(n) => n.replace("::", "__"),
        Type::Resource { name, state } => format!("res_{}_{}", name.replace("::", "__"), state),
        Type::Generic { name, args } => {
            let parts: Vec<String> = args
                .iter()
                .map(|a| mangle_ty_suffix(a, const_env))
                .collect();
            format!("{}__{}", name.replace("::", "__"), parts.join("__"))
        }
        Type::Unit => "unit".to_string(),
        other => other.display(),
    }
}

#[derive(Clone, Copy)]
pub struct MethodContract<'a> {
    pub iface: &'a IfaceDecl,
    pub im: &'a IfaceMethodDecl,
    pub imp: &'a IfaceImplDecl,
    pub impl_fn: &'a FnDecl,
}

pub struct BoundClauses {
    pub param_rename: HashMap<String, String>,
    pub actual_ret: Type,
}

pub fn impl_bindings(iface: &IfaceDecl, imp: &IfaceImplDecl) -> Bindings {
    std::iter::once(("Self".to_string(), imp.target_ty.clone()))
        .chain(
            iface
                .type_params
                .iter()
                .cloned()
                .zip(imp.iface_args.iter().cloned()),
        )
        .collect()
}

impl<'a> Contracts<'_, 'a> {
    pub fn instantiate(
        &self,
        cx: MethodContract<'_>,
        ty_subst: &Bindings,
        mut resolve: impl FnMut(&Type, &Span) -> Type,
        issues: &mut Vec<ContractIssue>,
    ) -> Option<BoundClauses> {
        let mut issue = |code, span: &Span, message, contract, hint| {
            issues.push(ContractIssue {
                code,
                span: *span,
                message,
                contract,
                hint,
            })
        };
        let MethodContract {
            iface,
            im,
            imp,
            impl_fn,
        } = cx;
        if impl_fn.params.len() != im.params.len() {
            issue(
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
                format!(
                    "match the parameter count declared in `iface {}`",
                    iface.name
                ),
            );
            return None;
        }

        let mut param_rename = HashMap::new();
        for (ip, fp) in im.params.iter().zip(impl_fn.params.iter()) {
            let expected_res = resolve(&subst_type(&ip.ty, ty_subst), &impl_fn.span);
            let expected_ty = self.normalize_liskov_ty(&expected_res);
            let actual_res = resolve(&fp.ty, &fp.span);
            let actual_ty = self.normalize_liskov_ty(&actual_res);
            if ip.ownership != fp.ownership
                || !self.liskov_types_equal(&impl_fn.crate_name, &expected_ty, &actual_ty)
            {
                issue(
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
                return None;
            }
            if ip.name != fp.name {
                param_rename.insert(ip.name.clone(), fp.name.clone());
            }
        }

        let expected_ret_res = resolve(&subst_type(&im.ret_ty, ty_subst), &impl_fn.span);
        let expected_ret = self.normalize_liskov_ty(&expected_ret_res);
        let actual_ret_res = resolve(&impl_fn.ret_ty, &impl_fn.span);
        let actual_ret = self.normalize_liskov_ty(&actual_ret_res);
        if im.ret_ownership != impl_fn.ret_ownership
            || !self.liskov_types_equal(&impl_fn.crate_name, &expected_ret, &actual_ret)
        {
            issue(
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
            return None;
        }

        let allowed_effs: BTreeSet<&str> = im.effects.iter().map(String::as_str).collect();
        for eff in &impl_fn.effects {
            if !allowed_effs.contains(eff.as_str()) {
                issue(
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

        Some(BoundClauses {
            param_rename,
            actual_ret,
        })
    }

    fn same_nominal_type(&self, owner: &str, a: &Type, b: &Type) -> bool {
        let lower =
            |ty: &Type| word_hir::HirTy::from_ast(ty, owner, &self.hir.defs, &self.hir.consts).ok();
        a == b || lower(a).is_some_and(|ty| Some(ty) == lower(b))
    }
    pub fn find_iface_decl(&self, name: &str) -> Option<&'a IfaceDecl> {
        if let Some(id) = self.hir.defs.lookup(word_hir::DefKind::Iface, "", name) {
            if let Some(decl) = self.index.ifaces.get(&id) {
                return Some(*decl);
            }
        }
        self.index
            .program
            .ifaces
            .iter()
            .find(|i| i.name == name)
            .or_else(|| {
                if name.contains("::") || name.contains("__") {
                    let mangled = name.replace("::", "__");
                    return self.index.program.ifaces.iter().find(|i| i.name == mangled);
                }
                let matches: Vec<&'a IfaceDecl> = self
                    .index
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

    pub fn iface_method_sig_for_fn(
        &self,
        caller: &FnDecl,
        callee: &str,
        type_args: &[Type],
    ) -> Option<Arc<FnDecl>> {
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
                && bs.iter().filter_map(Bound::interface).any(|b| {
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

    fn iface_method_sig(&self, callee: &str, type_args: &[Type]) -> Option<Arc<FnDecl>> {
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

        Some(Arc::new(FnDecl {
            is_lemma: false,
            is_ghost: false,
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

    pub fn normalize_liskov_ty(&self, ty: &Type) -> Type {
        match ty {
            Type::Generic { name, args } => {
                let mangled = format!(
                    "{}__{}",
                    name,
                    args.iter()
                        .map(|a| mangle_ty_suffix(a, &self.hir.consts.values))
                        .collect::<Vec<_>>()
                        .join("__")
                );
                if self
                    .index
                    .program
                    .structs
                    .iter()
                    .any(|s| s.name == mangled && s.mono_origin.is_some())
                {
                    Type::Struct(mangled)
                } else if self
                    .index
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

    pub fn liskov_types_equal(&self, crate_name: &str, a: &Type, b: &Type) -> bool {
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
            (Type::Generic { name: na, args: aa }, Type::Generic { name: nb, args: ab }) => {
                aa.len() == ab.len()
                    && (na == nb
                        || self.same_nominal_type(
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
                self.same_nominal_type(crate_name, a, b)
            }
            (
                Type::Resource {
                    name: na,
                    state: sa,
                },
                Type::Resource {
                    name: nb,
                    state: sb,
                },
            ) => sa == sb && (na == nb || self.same_nominal_type(crate_name, a, b)),
            _ => false,
        }
    }

    fn types_unify_impl(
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
            (Type::Slice(x), Type::Slice(y)) => Self::types_unify_impl(x, y, subst, depth + 1),
            (Type::Array(x, m), Type::Array(y, n)) => {
                m == n && Self::types_unify_impl(x, y, subst, depth + 1)
            }
            (Type::NamedArray(x, m), Type::NamedArray(y, n)) => {
                m == n && Self::types_unify_impl(x, y, subst, depth + 1)
            }
            (Type::Generic { name: na, args: aa }, Type::Generic { name: nb, args: ab }) => {
                aa.len() == ab.len()
                    && (na == nb
                        || short_name(na) == short_name(nb)
                            && (na == nb || !na.contains("__") || !nb.contains("__")))
                    && aa
                        .iter()
                        .zip(ab)
                        .all(|(x, y)| Self::types_unify_impl(x, y, subst, depth + 1))
            }
            (Type::Struct(na), Type::Struct(nb)) | (Type::Enum(na), Type::Enum(nb)) => na == nb,
            (
                Type::Resource {
                    name: na,
                    state: sa,
                },
                Type::Resource {
                    name: nb,
                    state: sb,
                },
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
            Type::NamedArray(e, n) => Type::NamedArray(
                Box::new(Self::resolve_unify_ty(e, subst, depth + 1)),
                n.clone(),
            ),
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

    fn tag_impl_ty(&self, ty: &Type, imp: &IfaceImplDecl, prefix: &str) -> Type {
        match ty {
            Type::TypeParam(p) if imp.type_params.contains(p) => {
                Type::TypeParam(format!("{}:{}", prefix, p))
            }
            Type::Slice(e) => Type::Slice(Box::new(self.tag_impl_ty(e, imp, prefix))),
            Type::Array(e, n) => Type::Array(Box::new(self.tag_impl_ty(e, imp, prefix)), *n),
            Type::NamedArray(e, n) => {
                let elem = Box::new(self.tag_impl_ty(e, imp, prefix));
                match self.hir.consts.get_usize(&imp.crate_name, n) {
                    Some(len) => Type::Array(elem, len),
                    None => Type::NamedArray(elem, n.clone()),
                }
            }
            Type::Generic { name, args } => Type::Generic {
                name: name.clone(),
                args: args
                    .iter()
                    .map(|a| self.tag_impl_ty(a, imp, prefix))
                    .collect(),
            },
            other => other.clone(),
        }
    }

    pub fn impls_overlap(&self, a: &IfaceImplDecl, b: &IfaceImplDecl) -> bool {
        if a.iface_args.len() != b.iface_args.len() {
            return false;
        }
        let a_target = self.tag_impl_ty(&a.target_ty, a, "$L");
        let b_target = self.tag_impl_ty(&b.target_ty, b, "$R");
        let mut subst = HashMap::new();
        if !Self::types_unify_impl(&a_target, &b_target, &mut subst, 0) {
            return false;
        }
        for (aa, ba) in a.iface_args.iter().zip(&b.iface_args) {
            let at = self.tag_impl_ty(aa, a, "$L");
            let bt = self.tag_impl_ty(ba, b, "$R");
            if !Self::types_unify_impl(&at, &bt, &mut subst, 0) {
                return false;
            }
        }
        true
    }
}
