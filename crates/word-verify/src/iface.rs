use std::collections::{BTreeSet, HashMap, HashSet};
use std::rc::Rc;

use word_ast::ast::*;
use word_smt::{Formula, LinExpr};

use crate::state::VerifyState;
use crate::Verifier;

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
        other => other.clone(),
    };
    Expr { kind, span }
}

impl<'a> Verifier<'a> {
    pub(crate) fn find_iface_decl(&self, name: &str) -> Option<&'a IfaceDecl> {
        self.program
            .ifaces
            .iter()
            .find(|i| i.name == name)
            .or_else(|| {
                let want = short_name(name);
                self.program
                    .ifaces
                    .iter()
                    .find(|i| short_name(&i.name) == want)
            })
    }

    pub(crate) fn iface_method_sig(
        &self,
        callee: &str,
        type_args: &[Type],
    ) -> Option<Rc<FnDecl>> {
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

    pub(crate) fn verify_iface_impls(&mut self, only_crate: &str) {
        let mut seen_impls: HashSet<(String, String)> = HashSet::new();
        let impls = self.program.iface_impls.clone();

        for imp in &impls {
            if !only_crate.is_empty() && !imp.crate_name.is_empty() && imp.crate_name != only_crate
            {
                continue;
            }
            let key = (
                short_name(&imp.iface_name).to_string(),
                short_name(&imp.target_base).to_string(),
            );
            if !seen_impls.insert(key) {
                self.emit_diag(
                    "E_IFACE_DUPLICATE_IMPL",
                    &imp.target_base,
                    &imp.crate_name,
                    &imp.span,
                    format!(
                        "duplicate implementation of interface `{}` for `{}`",
                        imp.iface_name, imp.target_base
                    ),
                    None,
                    None,
                    format!(
                        "keep at most one `impl {} for {}` block",
                        imp.iface_name, imp.target_base
                    ),
                );
                continue;
            }

            let Some(iface) = self.find_iface_decl(&imp.iface_name).cloned() else {
                self.emit_diag(
                    "E_IFACE_UNKNOWN",
                    &imp.target_base,
                    &imp.crate_name,
                    &imp.span,
                    format!("unknown interface `{}` in `impl`", imp.iface_name),
                    None,
                    None,
                    format!("declare `iface {}` or import it before implementing", imp.iface_name),
                );
                continue;
            };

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
                        &imp.target_base,
                        &imp.crate_name,
                        &imp.span,
                        format!(
                            "`impl {} for {}` is missing required method `{}`",
                            iface.name, imp.target_base, im.name
                        ),
                        Some(format!("fn {} in iface {}", im.name, iface.name)),
                        None,
                        format!("implement `fn {}` inside `impl {} for {}`", im.name, iface.name, imp.target_base),
                    );
                    continue;
                };

                let Some(impl_fn) = self
                    .program
                    .functions
                    .iter()
                    .find(|f| f.name == impl_fn_name)
                    .cloned()
                else {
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
                None,
                format!("match the parameter count declared in `iface {}`", iface.name),
            );
            return;
        }

        let mut param_rename = HashMap::new();
        for (ip, fp) in im.params.iter().zip(impl_fn.params.iter()) {
            let expected_ty = self.resolve_type(
                &subst_type(&ip.ty, ty_subst),
                &impl_fn.name,
                &impl_fn.crate_name,
                &impl_fn.span,
            );
            let actual_ty =
                self.resolve_type(&fp.ty, &impl_fn.name, &impl_fn.crate_name, &fp.span);
            if ip.ownership != fp.ownership
                || !self.assignable_in_crate(&impl_fn.crate_name, &expected_ty, &actual_ty)
                || !self.assignable_in_crate(&impl_fn.crate_name, &actual_ty, &expected_ty)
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
                    None,
                    format!("match parameter type and ownership declared in `iface {}`", iface.name),
                );
                return;
            }
            if ip.name != fp.name {
                param_rename.insert(ip.name.clone(), fp.name.clone());
            }
        }

        let expected_ret = self.resolve_type(
            &subst_type(&im.ret_ty, ty_subst),
            &impl_fn.name,
            &impl_fn.crate_name,
            &impl_fn.span,
        );
        let actual_ret = self.resolve_type(
            &impl_fn.ret_ty,
            &impl_fn.name,
            &impl_fn.crate_name,
            &impl_fn.span,
        );
        if im.ret_ownership != impl_fn.ret_ownership
            || !self.assignable_in_crate(&impl_fn.crate_name, &expected_ret, &actual_ret)
            || !self.assignable_in_crate(&impl_fn.crate_name, &actual_ret, &expected_ret)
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
                    None,
                    format!(
                        "remove effect `{}` from `{}` or declare it in `iface {}`",
                        eff, im.name, iface.name
                    ),
                );
            }
        }

        if impl_fn.requires.is_empty() && im.ensures.is_empty() {
            return;
        }

        let mut st = VerifyState::new();
        st.crate_name = impl_fn.crate_name.clone();
        for p in &impl_fn.params {
            let p_ty = self.resolve_type(&p.ty, &impl_fn.name, &impl_fn.crate_name, &p.span);
            st.var_types.insert(p.name.clone(), p_ty.clone());
            st.var_ownership.insert(p.name.clone(), p.ownership);
            st.ssa_map.insert(p.name.clone(), p.name.clone());
            if p_ty.is_numeric() || p_ty == Type::Bool {
                self.assume_range_for_type(&mut st, &p_ty, &p.name);
            } else if matches!(p_ty, Type::Slice(_)) {
                let len_key = format!("{}.len", p.name);
                st.ssa_map.insert(len_key.clone(), len_key.clone());
                st.slice_len_keys.insert(len_key.clone());
                st.assume_slice_len_range(&len_key);
            } else if let Type::Struct(ref sname) = p_ty {
                self.register_struct_fields_ssa(&mut st, &p.name, sname, 0);
                self.assume_invariants_at(&mut st, &p.name, sname, 0);
            }
        }

        for req in &im.requires {
            let renamed = rename_vars_in_expr(req, &param_rename);
            if let Some(f) = self.expr_to_formula(&renamed, &st, &HashMap::new()) {
                st.path_conds.push(f);
            }
        }

        for impl_req in &impl_fn.requires {
            if let Some(goal) = self.expr_to_formula(impl_req, &st, &HashMap::new()) {
                self.check_obligation(
                    impl_fn,
                    &mut st,
                    &goal,
                    "E_IFACE_LISKOV_REQ",
                    &format!(
                        "Liskov precondition violation: `impl {} for {}::{}` strengthens `req {}` beyond `iface {}`",
                        iface.name,
                        imp.target_base,
                        im.name,
                        impl_req.to_source(),
                        iface.name
                    ),
                    Some(format!("iface.req => req {}", impl_req.to_source())),
                    &impl_req.span,
                    format!(
                        "weaken `req {}` on `{}` so any caller satisfying `iface {}` can call it",
                        impl_req.to_source(),
                        im.name,
                        iface.name
                    )
                    .as_str(),
                );
            }
        }

        if im.ensures.is_empty() {
            return;
        }

        st.var_types.insert("ret".to_string(), actual_ret.clone());
        st.ssa_map.insert("ret".to_string(), "ret".to_string());
        if actual_ret.is_numeric() || actual_ret == Type::Bool {
            self.assume_range_for_type(&mut st, &actual_ret, "ret");
        } else if matches!(actual_ret, Type::Slice(_)) {
            st.ssa_map.insert("ret.len".to_string(), "ret.len".to_string());
            st.slice_len_keys.insert("ret.len".to_string());
            st.assume_slice_len_range("ret.len");
        } else if let Type::Struct(ref sname) = actual_ret {
            self.register_struct_fields_ssa(&mut st, "ret", sname, 0);
            self.assume_invariants_at(&mut st, "ret", sname, 0);
        }

        for impl_ens in &impl_fn.ensures {
            if let Some(f) = self.expr_to_formula(impl_ens, &st, &HashMap::new()) {
                st.path_conds.push(f);
            }
        }

        for iface_ens in &im.ensures {
            let renamed = rename_vars_in_expr(iface_ens, &param_rename);
            if let Some(goal) = self.expr_to_formula(&renamed, &st, &HashMap::new()) {
                self.check_obligation(
                    impl_fn,
                    &mut st,
                    &goal,
                    "E_IFACE_LISKOV_ENS",
                    &format!(
                        "Liskov postcondition violation: `impl {} for {}::{}` does not imply `iface {}` contract `ens {}`",
                        iface.name,
                        imp.target_base,
                        im.name,
                        iface.name,
                        iface_ens.to_source()
                    ),
                    Some(format!("(iface.req && impl.ens) => ens {}", iface_ens.to_source())),
                    &impl_fn.span,
                    format!(
                        "strengthen `ens` on `{}` to guarantee `{}`",
                        im.name,
                        iface_ens.to_source()
                    )
                    .as_str(),
                );
            } else {
                let _ = Formula::True;
                let _ = LinExpr::constant(0);
            }
        }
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
        !has_unresolved_container
    }

    pub fn verify_modular_generics(
        &mut self,
        cache: &mut word_hash::ProofCache,
        use_cache: bool,
    ) -> (Vec<String>, crate::VerifyReport) {
        self.ensure_consts_evaluated();
        let mut verified_names = Vec::new();
        let mut cached_hits = 0usize;
        let mut total_obligations = 0usize;
        let mut total_bounds = 0usize;
        let mut total_divs = 0usize;
        let mut proof_hashes = std::collections::BTreeMap::new();

        let generics: Vec<FnDecl> = self
            .program
            .functions
            .iter()
            .filter(|f| self.can_verify_generic_modular(f))
            .cloned()
            .collect();

        for f in &generics {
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

fn contains_unresolved_generic_container(ty: &Type) -> bool {
    match ty {
        Type::Generic { .. } => true,
        Type::Slice(e) | Type::Array(e, _) | Type::NamedArray(e, _) => {
            contains_unresolved_generic_container(e)
        }
        _ => false,
    }
}
