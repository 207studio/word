use crate::confirm::Term;
use crate::old::{bind_old, rewrite_old};
use crate::smt_bridge::Obligation;
use crate::state::VerifyState;
use crate::UnitCx;
use std::collections::{BTreeSet, HashMap};
use word_ast::ast::*;
use word_smt::LinExpr;
use word_verify_contracts::iface::rename_vars_in_expr;

use word_verify_contracts::iface::{BoundClauses, MethodContract as LiskovCx};
struct LiskovEntry {
    st: VerifyState,
    pre_subst: HashMap<String, LinExpr>,
    param_tys: Vec<(String, Ownership, Type)>,
}

struct LiskovExit {
    actual_ret: Type,
    param_rename: HashMap<String, String>,
    pre_subst: HashMap<String, LinExpr>,
    param_tys: Vec<(String, Ownership, Type)>,
}

impl<'a> UnitCx<'_, 'a> {
    pub(super) fn verify_liskov_method(
        &mut self,
        iface: &IfaceDecl,
        im: &IfaceMethodDecl,
        imp: &IfaceImplDecl,
        impl_fn: &FnDecl,
        ty_subst: &HashMap<String, Type>,
    ) {
        let cx = LiskovCx {
            iface,
            im,
            imp,
            impl_fn,
        };
        let contracts = self.frozen.view.contracts();
        let mut issues = Vec::new();
        let bound = contracts.instantiate(
            cx,
            ty_subst,
            |ty, span| self.resolve_type(ty, &impl_fn.name, &impl_fn.crate_name, span),
            &mut issues,
        );
        for issue in issues {
            self.emit_fn_diag(
                impl_fn,
                issue.code,
                &issue.span,
                issue.message,
                issue.contract,
                issue.hint,
            );
        }
        let Some(BoundClauses {
            param_rename,
            actual_ret,
        }) = bound
        else {
            return;
        };

        let has_req_checks =
            !impl_fn.requires.is_empty() || impl_fn.params.iter().any(|p| p.refinement.is_some());
        let has_ens_checks = !im.ensures.is_empty()
            || im.ret_refinement.is_some()
            || im.params.iter().any(|p| {
                p.ownership == Ownership::Inout
                    && p.refinement.as_ref().is_some_and(Expr::has_range)
            });
        let has_im_contracts = !im.requires.is_empty()
            || !im.ensures.is_empty()
            || im.ret_refinement.is_some()
            || im.decreases.is_some()
            || im.params.iter().any(|p| p.refinement.is_some());
        if !has_req_checks && !has_ens_checks && !has_im_contracts {
            return;
        }

        self.unmodeled_assumption = false;
        let LiskovEntry {
            mut st,
            pre_subst,
            param_tys,
        } = self.liskov_entry_state(impl_fn);

        if has_im_contracts {
            self.check_liskov_contract_privacy(&cx, &st, &actual_ret, &param_rename);
        }
        if !has_req_checks && !has_ens_checks {
            return;
        }

        self.check_liskov_preconditions(&cx, &mut st, &param_rename);

        if !has_ens_checks {
            return;
        }

        let exit = LiskovExit {
            actual_ret,
            param_rename,
            pre_subst,
            param_tys,
        };
        self.check_liskov_postconditions(&cx, &mut st, exit);
    }

    pub(super) fn verify_iface_ranges(&mut self, f: &FnDecl, ret_ty: &Type) {
        if !f
            .params
            .iter()
            .filter_map(|p| p.refinement.as_ref())
            .chain(&f.ret_refinement)
            .any(Expr::has_range)
        {
            return;
        }
        let mut st = self.liskov_entry_state(f).st;
        self.enter_param_ranges(f, &mut st);
        for p in &f.params {
            for pred in p
                .refinement
                .iter()
                .flat_map(word_verify_contracts::free_predicates)
            {
                let subst = HashMap::from([("v".into(), LinExpr::var(&p.name))]);
                if let Some(goal) = self.contract_formula(pred, &mut st, &subst) {
                    st.path_conds.push(goal);
                }
            }
        }
        for req in word_verify_contracts::requirements(&f.requires) {
            if let Some(goal) = self.contract_formula(req, &mut st, &HashMap::new()) {
                st.path_conds.push(goal);
            }
        }
        self.check_entry_ranges(f, &mut st, ret_ty);
        self.check_entry_consistency(f, &st);
    }

    fn liskov_entry_state(&mut self, impl_fn: &FnDecl) -> LiskovEntry {
        let mut st = VerifyState::new();
        st.crate_name = impl_fn.crate_name.clone();
        let mut pre_subst: HashMap<String, LinExpr> = HashMap::new();
        let mut param_tys: Vec<(String, Ownership, Type)> = Vec::new();

        for p in &impl_fn.params {
            let p_res = self.resolve_type(&p.ty, &impl_fn.name, &impl_fn.crate_name, &p.span);
            let p_ty = self.contracts().normalize_liskov_ty(&p_res);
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

        LiskovEntry {
            st,
            pre_subst,
            param_tys,
        }
    }

    fn check_liskov_contract_privacy(
        &mut self,
        cx: &LiskovCx<'_>,
        st: &VerifyState,
        actual_ret: &Type,
        param_rename: &HashMap<String, String>,
    ) {
        let LiskovCx { im, impl_fn, .. } = *cx;
        for (ip, fp) in im.params.iter().zip(impl_fn.params.iter()) {
            if let Some(ref r) = ip.refinement {
                let renamed = rename_vars_in_expr(r, param_rename);
                let p_ty = st.var_types.get(&fp.name).cloned();
                self.check_contract_opaque_privacy_with_v(
                    impl_fn,
                    st,
                    actual_ret,
                    p_ty.as_ref(),
                    &renamed,
                );
            }
        }
        if let Some(ref rr) = im.ret_refinement {
            let renamed = rename_vars_in_expr(rr, param_rename);
            self.check_contract_opaque_privacy_with_v(
                impl_fn,
                st,
                actual_ret,
                Some(actual_ret),
                &renamed,
            );
        }
        for req in word_verify_contracts::requirements(&im.requires) {
            let renamed = rename_vars_in_expr(req, param_rename);
            self.check_contract_opaque_privacy(impl_fn, st, actual_ret, &renamed);
        }
        for ens in &im.ensures {
            let renamed = rename_vars_in_expr(ens, param_rename);
            self.check_contract_opaque_privacy(impl_fn, st, actual_ret, &renamed);
        }
        if let Some(ref dec) = im.decreases {
            let renamed = rename_vars_in_expr(dec, param_rename);
            self.check_contract_opaque_privacy(impl_fn, st, actual_ret, &renamed);
        }
    }

    fn check_liskov_preconditions(
        &mut self,
        cx: &LiskovCx<'_>,
        st: &mut VerifyState,
        param_rename: &HashMap<String, String>,
    ) {
        let LiskovCx {
            iface,
            im,
            imp,
            impl_fn,
        } = *cx;
        for (ip, fp) in im.params.iter().zip(impl_fn.params.iter()) {
            if let (Some(expr), Some(ty)) = (&ip.refinement, st.var_types.get(&fp.name)) {
                let renamed = rename_vars_in_expr(expr, param_rename);
                if let Some(range) = self.freeze_range(impl_fn, st, ty, Some(&renamed), None, None)
                {
                    st.path_conds.push(range.contains(&LinExpr::var(&fp.name)));
                    st.persistent.insert(fp.name.clone(), range);
                }
            }
            for pref in ip
                .refinement
                .iter()
                .flat_map(word_verify_contracts::free_predicates)
            {
                let mut ref_map = param_rename.clone();
                ref_map.insert("v".to_string(), fp.name.clone());
                let renamed = rename_vars_in_expr(pref, &ref_map);
                match self.contract_formula(&renamed, st, &HashMap::new()) {
                    Some(f) => st.path_conds.push(f),
                    None => self.unmodeled_assumption = true,
                }
            }
        }

        for req in word_verify_contracts::requirements(&im.requires) {
            let renamed = rename_vars_in_expr(req, param_rename);
            match self.contract_formula(&renamed, st, &HashMap::new()) {
                Some(f) => st.path_conds.push(f),
                None => self.unmodeled_assumption = true,
            }
        }

        for fp in &impl_fn.params {
            if let Some(ty) = st.var_types.get(&fp.name) {
                if let Some(range) =
                    self.freeze_range(impl_fn, st, ty, fp.refinement.as_ref(), None, None)
                {
                    self.check_range_value(
                        impl_fn,
                        st,
                        &range,
                        Some(&LinExpr::var(&fp.name)),
                        &fp.span,
                        "E_IFACE_LISKOV_REQ",
                    );
                }
            }
            for pref in fp
                .refinement
                .iter()
                .flat_map(word_verify_contracts::free_predicates)
            {
                let mut vmap = HashMap::new();
                vmap.insert("v".to_string(), fp.name.clone());
                let renamed = rename_vars_in_expr(pref, &vmap);
                match self.contract_formula(&renamed, st, &HashMap::new()) {
                    Some(goal) => {
                        self.check_obligation(
                            impl_fn,
                            st,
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

        for impl_req in word_verify_contracts::requirements(&impl_fn.requires) {
            match self.contract_formula(impl_req, st, &HashMap::new()) {
                Some(goal) => {
                    self.check_obligation(
                        impl_fn,
                        st,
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
    }

    fn check_liskov_postconditions(
        &mut self,
        cx: &LiskovCx<'_>,
        st: &mut VerifyState,
        exit: LiskovExit,
    ) {
        let LiskovCx {
            iface,
            im,
            imp,
            impl_fn,
        } = *cx;
        let LiskovExit {
            actual_ret,
            param_rename,
            pre_subst,
            param_tys,
        } = exit;
        st.terms.borrow_mut().set_havocking(true);
        for (pname, own, p_ty) in &param_tys {
            let is_mutable_non_view = *own != Ownership::View
                && !self.copies_aggregate(*own, p_ty)
                && matches!(
                    p_ty,
                    Type::Struct(_) | Type::Generic { .. } | Type::TypeParam(_)
                );
            if *own == Ownership::Inout || is_mutable_non_view {
                let post_ssa = st.fresh(&format!("{}_post", pname));
                st.bind_ssa(pname.clone(), post_ssa.clone());
                if *own == Ownership::Inout {
                    if p_ty.is_numeric() || *p_ty == Type::Bool {
                        self.assume_range_for_type(st, p_ty, &post_ssa);
                    } else if matches!(p_ty, Type::Slice(_)) {
                        let len_key = format!("{}.len", pname);
                        let post_len = st.fresh(&format!("{}_post.len", pname));
                        st.bind_ssa(len_key, post_len.clone());
                        st.assume_slice_len_range(&post_len);
                    }
                }
                if let Type::Struct(ref sname) = p_ty {
                    self.havoc_struct_fields_generic(st, pname, sname, &[], 0);
                    self.assume_invariants_at(st, pname, sname, 0);
                } else if let Type::Generic { ref name, ref args } = p_ty {
                    self.havoc_struct_fields_generic(st, pname, name, args, 0);
                    self.assume_invariants_at_generic(st, pname, name, args);
                }
            }
        }

        st.var_types.insert("ret".to_string(), actual_ret.clone());
        st.bind_ssa("ret".to_string(), "ret".to_string());
        st.define("ret", Term::Contract);
        if actual_ret.is_numeric() || actual_ret == Type::Bool {
            self.assume_range_for_type(st, &actual_ret, "ret");
        } else if matches!(actual_ret, Type::Slice(_)) {
            st.bind_ssa("ret.len".to_string(), "ret.len".to_string());
            st.slice_len_keys.insert("ret.len".to_string());
            st.define("ret.len", Term::Contract);
            st.assume_slice_len_range("ret.len");
        } else if let Type::Struct(ref name) | Type::Generic { ref name, .. } = actual_ret {
            let args = match &actual_ret {
                Type::Generic { args, .. } => args.as_slice(),
                _ => &[],
            };
            self.register_struct_fields_ssa_generic(st, "ret", name, args, 0);
            let mut fields = BTreeSet::new();
            self.collect_struct_field_keys_generic("ret", name, args, &mut fields, 0);
            for field in fields {
                if let Some(ssa) = st.ssa_map.get(&field) {
                    st.define(ssa, Term::Contract);
                }
            }
            self.assume_invariants_at_generic(st, "ret", name, args);
        }
        st.terms.borrow_mut().set_havocking(false);

        for param in impl_fn
            .params
            .iter()
            .filter(|p| p.ownership == Ownership::Inout)
        {
            if let Some(ty) = st.var_types.get(&param.name) {
                if let Some(range) = self.freeze_range(
                    impl_fn,
                    st,
                    ty,
                    param.refinement.as_ref(),
                    Some(&pre_subst),
                    None,
                ) {
                    st.path_conds
                        .push(range.contains(&LinExpr::var(st.current_ssa(&param.name))));
                }
            }
        }
        if let Some(range) = self.freeze_range(
            impl_fn,
            st,
            &actual_ret,
            impl_fn.ret_refinement.as_ref(),
            Some(&pre_subst),
            None,
        ) {
            st.path_conds.push(range.contains(&LinExpr::var("ret")));
        }
        for rref in impl_fn
            .ret_refinement
            .iter()
            .flat_map(word_verify_contracts::free_predicates)
        {
            let mut vmap = HashMap::new();
            vmap.insert("v".to_string(), "ret".to_string());
            let renamed = rename_vars_in_expr(rref, &vmap);
            match self.contract_formula(&renamed, st, &HashMap::new()) {
                Some(f) => st.path_conds.push(f),
                None => self.unmodeled_assumption = true,
            }
        }

        for impl_ens in &impl_fn.ensures {
            if super::key_dependency(impl_ens) {
                continue;
            }
            let mut old_paths = Vec::new();
            let rewritten = rewrite_old(impl_ens, &mut old_paths);
            let mut ens_subst = HashMap::new();
            crate::old::bind_entry(impl_ens, &pre_subst, &mut ens_subst);
            for path in &old_paths {
                let before =
                    self.resolve_pre_old_lin(st, &actual_ret, &pre_subst, path, impl_ens.span);
                if let Some(b) = before {
                    bind_old(&mut ens_subst, path, b);
                }
            }
            match self.contract_formula(&rewritten, st, &ens_subst) {
                Some(f) => st.path_conds.push(f),
                None => self.unmodeled_assumption = true,
            }
        }

        for param in impl_fn
            .params
            .iter()
            .filter(|p| p.ownership == Ownership::Inout)
        {
            if let Some(range) = st.persistent.get(&param.name).cloned() {
                let value = LinExpr::var(st.current_ssa(&param.name));
                self.check_range_value(
                    impl_fn,
                    st,
                    &range,
                    Some(&value),
                    &param.span,
                    "E_IFACE_LISKOV_ENS",
                );
            }
        }
        if let Some(expr) = &im.ret_refinement {
            let renamed = rename_vars_in_expr(expr, &param_rename);
            if let Some(range) = self.freeze_range(
                impl_fn,
                st,
                &actual_ret,
                Some(&renamed),
                Some(&pre_subst),
                None,
            ) {
                self.check_range_value(
                    impl_fn,
                    st,
                    &range,
                    Some(&LinExpr::var("ret")),
                    &impl_fn.span,
                    "E_IFACE_LISKOV_ENS",
                );
            }
        }
        for rref in im
            .ret_refinement
            .iter()
            .flat_map(word_verify_contracts::free_predicates)
        {
            let mut ref_map = param_rename.clone();
            ref_map.insert("v".to_string(), "ret".to_string());
            let renamed = rename_vars_in_expr(rref, &ref_map);
            match self.contract_formula(&renamed, st, &HashMap::new()) {
                Some(goal) => {
                    self.check_obligation(
                        impl_fn,
                        st,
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
            if super::key_dependency(&renamed) && impl_fn.ensures.iter().any(super::key_dependency)
            {
                continue;
            }
            let mut old_paths = Vec::new();
            let rewritten = rewrite_old(&renamed, &mut old_paths);
            let mut ens_subst = HashMap::new();
            crate::old::bind_entry(&renamed, &pre_subst, &mut ens_subst);
            for path in &old_paths {
                let before =
                    self.resolve_pre_old_lin(st, &actual_ret, &pre_subst, path, iface_ens.span);
                if let Some(b) = before {
                    bind_old(&mut ens_subst, path, b);
                }
            }
            match self.contract_formula(&rewritten, st, &ens_subst) {
                Some(goal) => {
                    self.check_with_fallback(
                        impl_fn,
                        st,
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
                        None,
                        Some(crate::smt_bridge::WitnessBinding::Predicate(&rewritten)),
                    );
                }
                None => self.push_undecidable(impl_fn, iface_ens),
            }
        }
    }
}
