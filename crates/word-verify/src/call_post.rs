use crate::call::CallCx;
use crate::call_user::{ArgProv, UserCall};
use crate::old::{bind_old, rewrite_old};
use crate::state::{ExprInfo, VerifyState};
use crate::struct_ssa::RetFields;
use crate::struct_ssa::StructTy;
use crate::summary::{enum_may_contain_slice, field_path};
use crate::UnitCx;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use word_ast::ast::*;
use word_smt::{Formula, LinExpr};

pub(crate) struct CallResult {
    sig_has_v_param: bool,
    callee_ret_ty: Type,
    ret_var: String,
    ret_slice_len: Option<LinExpr>,
    ret_struct_field_ssas: BTreeMap<String, String>,
}

pub(crate) struct PostSubst {
    pub(crate) pre_call: HashMap<String, LinExpr>,
    pub(crate) ens_subst: HashMap<String, LinExpr>,
    pub(crate) rr_subst: HashMap<String, LinExpr>,
    pub(crate) is_projection: bool,
}

impl<'a> UnitCx<'_, 'a> {
    pub(crate) fn havoc_struct_args(
        &mut self,
        call: &UserCall<'_>,
        st: &mut VerifyState,
        mutated_struct_args: Vec<(String, String, String, Vec<Type>, usize)>,
        prov: &ArgProv,
        ens_subst: &mut HashMap<String, LinExpr>,
    ) -> Vec<String> {
        let CallCx {
            f,
            expr,
            callee,
            arg_infos,
            ..
        } = *call.cx;
        let callee_key = call.callee_key;
        let ArgProv {
            any_freed_arg,
            ref all_arg_buf_origins,
            ..
        } = *prov;
        let mut mutated_paths = Vec::new();
        for (av, param_name, sname, sargs, param_idx) in mutated_struct_args {
            self.havoc_struct_fields_with_subst_generic(
                st,
                &av,
                &param_name,
                &sname,
                &sargs,
                ens_subst,
            );
            self.assume_invariants_at_generic(st, &av, &sname, &sargs);
            mutated_paths.push(av.clone());
            let mut wrote_ro = false;
            if let Some(ro_rels) = self
                .fn_writes_ro_to_param_fields
                .get(callee_key)
                .and_then(|m| m.get(&param_idx))
                .cloned()
            {
                for rel in &ro_rels {
                    let full = format!("{}.{}", av, rel);
                    st.view_fields.insert(full.clone());
                    st.propagate_alias_taint(&full, true, false, &BTreeSet::new(), false);
                    wrote_ro = true;
                }
            }
            let mut all_slices = BTreeSet::new();
            self.collect_all_struct_slice_fields_generic(&sname, &sargs, "", &mut all_slices);
            let struct_ty = if sargs.is_empty() {
                Type::Struct(sname.clone())
            } else {
                Type::Generic {
                    name: sname.clone(),
                    args: sargs.clone(),
                }
            };
            if !all_slices.is_empty() && !all_arg_buf_origins.is_empty() {
                for rel in &all_slices {
                    let full = format!("{}.{}", av, rel);
                    st.slice_buf_origin
                        .entry(full.clone())
                        .or_default()
                        .extend(all_arg_buf_origins.iter().cloned());
                    if any_freed_arg {
                        st.freed_slices.insert(full.clone());
                    }
                    st.propagate_alias_taint(
                        &full,
                        false,
                        false,
                        all_arg_buf_origins,
                        any_freed_arg,
                    );
                }
                st.propagate_alias_taint(&av, false, false, all_arg_buf_origins, any_freed_arg);
            }
            let has_compat_stack =
                self.has_compatible_stack_arg(Some(param_idx), &struct_ty, arg_infos);
            if has_compat_stack && !all_slices.is_empty() {
                for rel in &all_slices {
                    let full = format!("{}.{}", av, rel);
                    st.stack_slices.insert(full.clone());
                    st.propagate_alias_taint(&full, false, true, &BTreeSet::new(), false);
                }
                st.propagate_alias_taint(&av, false, true, &BTreeSet::new(), false);
                let root = av.split('.').next().unwrap_or(&av);
                if f.params.iter().any(|p| p.name == root)
                    || self.ty_contains_slice_of_slice(&struct_ty)
                {
                    self.emit_fn_diag(
                        f,
                        "E_STACK_ESCAPE",
                        &expr.span,
                        format!(
                            "stack escape: passing a local stack-backed slice alongside mutable caller struct `{}` to `{}` may escape this stack frame",
                            av, callee
                        ),
                        Some("stack-backed slice does not escape caller struct parameter".to_string()),
                        "do not store stack-backed slices into caller parameters; use a caller-provided slice or heap buffer".to_string(),
                    );
                }
            }
            if wrote_ro {
                st.propagate_alias_taint(&av, true, false, &BTreeSet::new(), false);
            }
        }
        mutated_paths
    }

    pub(crate) fn havoc_container_args(
        &mut self,
        call: &UserCall<'_>,
        st: &mut VerifyState,
        mutated_container_args: Vec<(Option<String>, usize, Type, Span, bool)>,
        prov: &ArgProv,
    ) {
        let CallCx {
            f,
            callee,
            args,
            arg_infos,
            ..
        } = *call.cx;
        let callee_key = call.callee_key;
        let ArgProv {
            any_freed_arg,
            ref all_arg_buf_origins,
            ..
        } = *prov;
        for (av_opt, param_idx, p_ty, aspan, is_indexed) in mutated_container_args {
            let writes_ro = self
                .view
                .program
                .summaries
                .by_key
                .get(callee_key)
                .and_then(|s| s.param_ro_writes.get(&param_idx))
                .is_some_and(|w| !matches!(w, word_hir::RoWrite::None));
            if writes_ro {
                if let Some(ref av) = av_opt {
                    st.ro_enum_vars.insert(av.clone());
                    if av.contains('.') {
                        st.view_fields.insert(av.clone());
                    }
                    st.propagate_alias_taint(av, true, false, &BTreeSet::new(), false);
                }
            }
            let can_store_slice = match &p_ty {
                Type::Slice(elem) => self.ty_can_carry_slice(elem),
                other => self.ty_can_carry_slice(other),
            };
            if can_store_slice && !all_arg_buf_origins.is_empty() {
                if let Some(ref av) = av_opt {
                    st.slice_buf_origin
                        .entry(av.clone())
                        .or_default()
                        .extend(all_arg_buf_origins.iter().cloned());
                    if any_freed_arg {
                        st.freed_slices.insert(av.clone());
                    }
                    st.propagate_alias_taint(av, false, false, all_arg_buf_origins, any_freed_arg);
                }
                if let Some(aexpr) = args.get(param_idx) {
                    let mut embedded = BTreeSet::new();
                    crate::summary::collect_embedded_array_aliases(
                        aexpr,
                        &st.array_slice_aliases,
                        &mut embedded,
                    );
                    for r in embedded {
                        st.slice_buf_origin
                            .entry(r.clone())
                            .or_default()
                            .extend(all_arg_buf_origins.iter().cloned());
                        if any_freed_arg {
                            st.freed_slices.insert(r.clone());
                        }
                        st.propagate_alias_taint(
                            &r,
                            false,
                            false,
                            all_arg_buf_origins,
                            any_freed_arg,
                        );
                    }
                }
            }
            let has_compat_stack = self.has_compatible_stack_arg(Some(param_idx), &p_ty, arg_infos);
            if has_compat_stack && can_store_slice {
                let mut must_reject_escape =
                    matches!(p_ty, Type::Slice(_)) || self.ty_contains_slice_of_slice(&p_ty);
                if let Some(ref av) = av_opt {
                    st.stack_slices.insert(av.clone());
                    st.propagate_alias_taint(av, false, true, &BTreeSet::new(), false);
                    let root = av.split('.').next().unwrap_or(av);
                    if f.params.iter().any(|p| p.name == root) {
                        must_reject_escape = true;
                    }
                    if is_indexed && matches!(st.var_types.get(root), Some(Type::Slice(_))) {
                        must_reject_escape = true;
                    }
                }
                if let Some(aexpr) = args.get(param_idx) {
                    let mut embedded = BTreeSet::new();
                    crate::summary::collect_embedded_array_aliases(
                        aexpr,
                        &st.array_slice_aliases,
                        &mut embedded,
                    );
                    for r in embedded {
                        st.stack_slices.insert(r.clone());
                        st.propagate_alias_taint(&r, false, true, &BTreeSet::new(), false);
                    }
                }
                if must_reject_escape {
                    self.emit_fn_diag(
                        f,
                        "E_STACK_ESCAPE",
                        &aspan,
                        format!(
                            "stack escape: passing a local stack-backed slice alongside mutable container parameter #{} of `{}` may escape this stack frame",
                            param_idx, callee
                        ),
                        Some("stack-backed slice does not escape via container parameter mutation".to_string()),
                        "do not store stack-backed slices into caller parameters or heap slices; use a caller-provided slice or heap buffer".to_string(),
                    );
                }
            }
        }
    }

    pub(crate) fn havoc_inout_args(
        &mut self,
        call: &UserCall<'_>,
        st: &mut VerifyState,
        inout_args: Vec<(usize, Type)>,
        ens_subst: &mut HashMap<String, LinExpr>,
        mutated_paths: &mut Vec<String>,
    ) {
        let CallCx {
            f,
            args,
            type_args,
            arg_infos,
            ..
        } = *call.cx;
        let sig = call.sig;
        for (i, p_ty) in inout_args {
            let param = &sig.params[i];
            self.havoc_inout(st, &args[i], &param.name, &p_ty, ens_subst);
            let arg = &args[i];
            match field_path(arg).or_else(|| match &arg.kind {
                ExprKind::Index(base, _) => field_path(base),
                _ => None,
            }) {
                Some(path) => mutated_paths.push(path),
                None if self.invariant_owner(st, arg).is_some() => self.emit_fn_diag(
                    f,
                    "E_TYPE_INV",
                    &arg.span,
                    format!(
                        "cannot track type invariants through `inout {}`",
                        arg.to_source()
                    ),
                    None,
                    "pass a complete element with a verified invariant".into(),
                ),
                None => {}
            }
        }

        for i in self.reassigned_enum_params(sig, type_args) {
            let Some(path) = args.get(i).and_then(field_path) else {
                continue;
            };
            let fresh = st.fresh(&path);
            if let Some(ty) = arg_infos[i].ty.clone() {
                self.assume_range_for_type(st, &ty, &fresh);
            }
            st.bind_ssa(path.clone(), fresh);
            let unknown = st.fresh(&sig.params[i].name);
            ens_subst.insert(sig.params[i].name.clone(), LinExpr::var(unknown));
            mutated_paths.push(path);
        }
    }

    fn observation_key(
        &self,
        call: &UserCall<'_>,
        st: &VerifyState,
    ) -> Option<(word_hir::DefId, String)> {
        let crate::hir_view::Callee::Direct(id) = call.cx.target else {
            return None;
        };
        let [param] = call.sig.params.as_slice() else {
            return None;
        };
        let [Expr {
            kind: ExprKind::Var(name),
            ..
        }] = call.cx.args
        else {
            return None;
        };
        if param.ownership != Ownership::View
            || !matches!(param.ty, Type::Enum(_))
            || !call.sig.ret_ty.is_integer()
            || call.sig.ret_ownership != Ownership::Copy
            || !call.sig.effects.is_empty()
            || call.sig.is_extern_c
            || self
                .types
                .contains_slice_or_tp(&call.sig.crate_name, &param.ty, 0)
        {
            return None;
        }
        let summary = self.view.program.summaries.by_key.get(call.callee_key)?;
        if !summary.transitive_effects.is_empty() || !summary.mutates_params.is_empty() {
            return None;
        }
        Some((*id, st.ssa_map.get(name)?.clone()))
    }

    pub(crate) fn bind_call_result(
        &mut self,
        call: &UserCall<'_>,
        st: &mut VerifyState,
        ens_subst: &mut HashMap<String, LinExpr>,
    ) -> (CallResult, HashMap<String, LinExpr>) {
        let CallCx { callee, .. } = *call.cx;
        let sig = call.sig;
        let sig_has_v_param = sig.params.iter().any(|p| p.name == "v");
        let callee_ret_ty = self.resolve_type(&sig.ret_ty, &sig.name, &sig.crate_name, &sig.span);
        let ret_var = st.fresh(&format!("ret_{}", callee));
        self.assume_range_for_type(st, &callee_ret_ty, &ret_var);
        if let Some(bounds) = self.payload_bounds.get(call.callee_key) {
            let tag = LinExpr::var(&ret_var);
            if let Some(payload) = crate::enum_eq::payload_var(&tag) {
                for (&variant, &(lo, hi)) in bounds {
                    st.path_conds.push(Formula::Or(vec![
                        Formula::ne(tag.clone(), LinExpr::constant(variant.into())),
                        Formula::And(vec![
                            Formula::ge(payload.clone(), LinExpr::constant(lo)),
                            Formula::le(payload.clone(), LinExpr::constant(hi)),
                        ]),
                    ]));
                }
            }
        }
        if let Some(key) = self.observation_key(call, st) {
            if let Some(previous) = st.observations.get(&key) {
                st.equate(&ret_var, LinExpr::var(previous));
            } else {
                st.observations.insert(key, ret_var.clone());
            }
        }
        let mut rr_subst = ens_subst.clone();
        ens_subst.insert("ret".to_string(), LinExpr::var(&ret_var));
        rr_subst.insert("ret".to_string(), LinExpr::var(&ret_var));
        rr_subst.insert("v".to_string(), LinExpr::var(&ret_var));
        if !sig_has_v_param {
            ens_subst.insert("v".to_string(), LinExpr::var(&ret_var));
        }

        let ret_slice_len = if matches!(callee_ret_ty, Type::Slice(_)) {
            let rlen_var = st.fresh(&format!("ret_{}.len", callee));
            st.assume_slice_len_range(&rlen_var);
            ens_subst.insert("ret.len".to_string(), LinExpr::var(&rlen_var));
            rr_subst.insert("ret.len".to_string(), LinExpr::var(&rlen_var));
            rr_subst.insert("v.len".to_string(), LinExpr::var(&rlen_var));
            if !sig_has_v_param {
                ens_subst.insert("v.len".to_string(), LinExpr::var(&rlen_var));
            }
            Some(LinExpr::var(rlen_var))
        } else {
            None
        };

        let mut ret_struct_field_ssas = BTreeMap::new();
        let mut result_fields = HashMap::new();
        match &callee_ret_ty {
            Type::Array(elem, _) | Type::Slice(elem) if crate::array_ssa::flat_element(elem) => {
                let array = if matches!(callee_ret_ty, Type::Slice(_)) {
                    self.returned_slice_cells(sig, call.cx.args, st, 0)
                } else {
                    None
                }
                .unwrap_or_else(|| crate::quantified::cells(&ret_var));
                for name in ["ret", "v"] {
                    result_fields.insert(crate::quantified::cells(name), LinExpr::var(&array));
                }
                ret_struct_field_ssas.insert("$cells".into(), array);
            }
            Type::Struct(ret_sname) => {
                self.create_ret_struct_field_ssas(
                    st,
                    RetFields {
                        ret_var: &ret_var,
                        ens_subst: &mut result_fields,
                        out_field_ssas: &mut ret_struct_field_ssas,
                    },
                    "",
                    ret_sname,
                );
                self.assume_invariants_of(st, ret_sname, &ret_struct_field_ssas);
            }
            Type::Generic {
                name: ret_sname,
                args: ret_sargs,
            } if self.structs.contains_key(ret_sname) => {
                self.create_ret_struct_field_ssas_generic(
                    st,
                    RetFields {
                        ret_var: &ret_var,
                        ens_subst: &mut result_fields,
                        out_field_ssas: &mut ret_struct_field_ssas,
                    },
                    "",
                    StructTy {
                        name: ret_sname,
                        args: ret_sargs,
                    },
                );
                self.assume_invariants_of_generic(st, ret_sname, ret_sargs, &ret_struct_field_ssas);
            }
            _ => {}
        }
        for (key, value) in result_fields {
            rr_subst.insert(key.clone(), value.clone());
            if !sig_has_v_param || key.starts_with("ret.") {
                ens_subst.insert(key, value);
            }
        }
        (
            CallResult {
                sig_has_v_param,
                callee_ret_ty,
                ret_var,
                ret_slice_len,
                ret_struct_field_ssas,
            },
            rr_subst,
        )
    }

    fn bind_ghost_result(&mut self, expr: &Expr, st: &mut VerifyState, ret: &CallResult) {
        let subst = HashMap::new();
        let value = match &ret.callee_ret_ty {
            Type::Bool => self.contract_formula(expr, st, &subst).map(|yes| {
                let no = Formula::negation(yes.clone());
                self.fresh_bool(st, Some((yes, no)))
            }),
            ty if ty.is_integer() => self
                .contract_measure_on(expr, st, &subst)
                .filter(|value| self.in_type_range(st, value, ty)),
            _ => None,
        };
        if let Some(value) = value {
            st.bind_value(&ret.ret_var, &value);
        }
    }

    fn infer_return(
        &mut self,
        call: &UserCall<'_>,
        st: &mut VerifyState,
        view: &mut VerifyState,
        subst: &HashMap<String, LinExpr>,
        ret: &CallResult,
    ) {
        let sig = call.sig;
        if crate::summary::forwarded_callback(call.cx.f) == Some(&sig.name)
            && crate::summary::wrapping_callback(sig)
        {
            return;
        }
        let Some(body) = crate::summary::returned_expression(sig) else {
            return;
        };
        let body = body.as_ref();
        if sig.is_ghost
            || sig.has_generics()
            || sig.ret_refinement.is_some()
            || sig.crate_name != call.cx.f.crate_name
            || self.call_graph.is_recursive(call.callee_key)
            || !(sig.ret_ty.is_integer()
                || sig.ret_ty == Type::Bool
                || matches!(sig.ret_ty, Type::Struct(_))
                || self.payload_enum_ctor(body).is_some())
            || self
                .materialise(st, Some(view), |scope| {
                    self.proof_arithmetic(body, scope, subst)
                })
                .is_none()
        {
            return;
        }
        if matches!(sig.ret_ty, Type::Struct(_)) {
            if let Some(fields) = self.constructor_fields(view, subst, body, &sig.ret_ty) {
                for (path, value) in fields {
                    if let Some(ssa) = ret.ret_struct_field_ssas.get(&path) {
                        st.bind_value(ssa, &value);
                    }
                }
            }
            return;
        }
        if self.payload_enum_ctor(body).is_some() {
            let result = Expr {
                kind: ExprKind::Var("ret".into()),
                span: body.span,
            };
            let mut bindings = subst.clone();
            bindings.insert("ret".into(), LinExpr::var(&ret.ret_var));
            if let Some(Some((fact, _))) =
                self.enum_comparison_meaning(BinOp::Eq, &result, body, view, &bindings)
            {
                st.path_conds.push(fact);
            }
            return;
        }
        let value = if sig.ret_ty == Type::Bool {
            self.bool_meaning_of(body, view, subst)
                .map(|meaning| self.fresh_bool(st, Some(meaning)))
        } else {
            let projection = field_path(body)
                .filter(|key| key.contains('.'))
                .filter(|key| {
                    self.resolve_ssa_key_type(view, key)
                        .is_some_and(|ty| ty.can_widen_to(&sig.ret_ty))
                })
                .and_then(|key| subst.get(&key).cloned());
            projection.or_else(|| {
                if matches!(body.kind, ExprKind::MatchExpr { .. }) {
                    self.materialise(st, Some(view), |scope| {
                        self.typed_match_value(body, scope, subst, &sig.ret_ty)
                    })
                } else {
                    self.expr_to_lin(body, view, subst)
                        .filter(|v| self.in_type_range(st, v, &sig.ret_ty))
                }
            })
        };
        if let Some(value) = value {
            st.bind_value(&ret.ret_var, &value);
        }
    }

    pub(crate) fn assume_call_postconditions(
        &mut self,
        call: &UserCall<'_>,
        st: &mut VerifyState,
        ret: &CallResult,
        post: PostSubst,
    ) {
        let CallCx { expr, .. } = *call.cx;
        let sig = call.sig;
        if sig.is_ghost {
            self.bind_ghost_result(expr, st, ret);
        }
        let CallResult {
            sig_has_v_param,
            ref callee_ret_ty,
            ..
        } = *ret;
        let PostSubst {
            pre_call,
            mut ens_subst,
            rr_subst,
            is_projection,
        } = post;
        let mut sig_param_tys = HashMap::new();
        for p in &sig.params {
            sig_param_tys.insert(
                p.name.clone(),
                self.resolve_type(&p.ty, &sig.name, &sig.crate_name, &sig.span),
            );
        }
        sig_param_tys.insert("ret".to_string(), callee_ret_ty.clone());
        let mut rr_param_tys = sig_param_tys.clone();
        rr_param_tys.insert("v".to_string(), callee_ret_ty.clone());
        if !sig_has_v_param {
            sig_param_tys.insert("v".to_string(), callee_ret_ty.clone());
        }
        let mut callee_st_view = st.clone();
        callee_st_view.crate_name = sig.crate_name.clone();
        callee_st_view.ssa_map = Default::default();
        callee_st_view.var_types = sig_param_tys.into();
        self.infer_return(call, st, &mut callee_st_view, &pre_call, ret);
        let readable = !is_projection
            || (sig.ret_ownership == Ownership::View
                && sig.params.iter().all(|p| p.ownership != Ownership::Inout));
        if let Some(refinement) = sig.ret_refinement.as_ref().filter(|_| readable) {
            let mut rr_st_view = callee_st_view.clone();
            rr_st_view.var_types = rr_param_tys.into();
            for rref in word_verify_contracts::free_predicates(refinement) {
                match self.contract_formula_in(rref, st, &mut rr_st_view, &rr_subst) {
                    Some(fact) => st.path_conds.push(fact),
                    None => self.unmodeled_assumption = true,
                }
            }
        }
        for ens in sig.ensures.iter().filter(|_| readable) {
            if crate::iface::key_dependency(ens) {
                if let (crate::hir_view::Callee::Direct(id), [arg], [param]) =
                    (call.cx.target, call.cx.args, sig.params.as_slice())
                {
                    if let Some(key) = self.map_key(arg, st, &HashMap::new(), Some(&param.ty)) {
                        let result = self.select(&format!("$key_result:{}", id.0), key);
                        st.equate(&ret.ret_var, result);
                    }
                }
                continue;
            }
            let ens = crate::content::trusted_clause(ens).unwrap_or(ens);
            let mut old_paths = Vec::new();
            let rewritten = rewrite_old(ens, &mut old_paths);
            crate::old::bind_entry(ens, &pre_call, &mut ens_subst);
            for path in &old_paths {
                let before = pre_call
                    .get(path)
                    .cloned()
                    .or_else(|| {
                        let (_, expanded) = self.resolve_model_path(
                            &callee_st_view,
                            Some(callee_ret_ty),
                            path,
                            expr.span,
                        )?;
                        self.expr_to_lin(&expanded, &callee_st_view, &pre_call)
                    })
                    .unwrap_or_else(|| LinExpr::var(st.fresh("old")));
                bind_old(&mut ens_subst, path, before);
            }
            self.observe_stored_records(&rewritten, st, &callee_st_view, &ens_subst);
            callee_st_view.path_conds = st.path_conds.clone();
            let fact = self
                .assume_model_update(sig, &rewritten, st, &mut callee_st_view, &ens_subst)
                .or_else(|| {
                    self.contract_formula_in(&rewritten, st, &mut callee_st_view, &ens_subst)
                });
            match fact {
                Some(fact) => st.path_conds.push(fact),
                None => self.unmodeled_assumption = true,
            }
        }
        self.restore_result_key(st, callee_ret_ty, &ret.ret_struct_field_ssas);
        if !is_projection {
            self.check_indexed_writebacks(call, st, &ens_subst);
        }
    }

    pub(crate) fn call_result_info(
        &mut self,
        call: &UserCall<'_>,
        st: &mut VerifyState,
        ret: CallResult,
        prov: ArgProv,
        any_view_arg: bool,
    ) -> ExprInfo {
        let CallCx {
            callee,
            args,
            arg_infos,
            ..
        } = *call.cx;
        let sig = call.sig;
        let callee_key = call.callee_key;
        let CallResult {
            callee_ret_ty,
            ret_var,
            ret_slice_len,
            ret_struct_field_ssas,
            ..
        } = ret;
        let ArgProv {
            any_stack_arg,
            all_arg_buf_origins,
            any_freed_arg,
        } = prov;
        let is_iface_call = callee.starts_with("__iface::");
        let ret_may_borrow = self
            .types
            .contains_slice_or_tp(&sig.crate_name, &callee_ret_ty, 0);
        let ret_borrows_view = ret_may_borrow
            && sig
                .params
                .iter()
                .any(|p| p.ownership == Ownership::View && self.drop_info.needs_drop(&p.ty));
        let ret_is_view = sig.ret_ownership == Ownership::View
            || ret_borrows_view
            || (ret_may_borrow && self.fn_returns_ro_slice.get(callee_key) == Some(&true))
            || (ret_may_borrow
                && matches!(
                    callee_ret_ty,
                    Type::Slice(_)
                        | Type::Array(_, _)
                        | Type::NamedArray(_, _)
                        | Type::TypeParam(_)
                )
                && (is_iface_call
                    || self.fn_returns_ro_slice.get(callee_key) == Some(&true)
                    || any_view_arg))
            || (ret_may_borrow
                && (matches!(callee_ret_ty, Type::Enum(_))
                    || self.is_generic_enum(&callee_ret_ty))
                && (is_iface_call
                    || self.fn_returns_ro_enum.get(callee_key) == Some(&true)
                    || any_view_arg));
        let ret_ro_struct_fields = match &callee_ret_ty {
            Type::Struct(ref ret_sname) => {
                let mut fields = self
                    .fn_returns_ro_struct_fields
                    .get(callee_key)
                    .cloned()
                    .unwrap_or_default();
                if ret_borrows_view || (is_iface_call && ret_may_borrow) {
                    self.collect_all_struct_slice_fields_generic(ret_sname, &[], "", &mut fields);
                }
                fields
            }
            Type::Generic {
                name: ref ret_sname,
                args: ref ret_sargs,
            } if self.structs.contains_key(ret_sname) => {
                let mut fields = self
                    .fn_returns_ro_struct_fields
                    .get(callee_key)
                    .cloned()
                    .unwrap_or_default();
                if ret_borrows_view || (is_iface_call && ret_may_borrow) || any_view_arg {
                    self.collect_all_struct_slice_fields_generic(
                        ret_sname,
                        ret_sargs,
                        "",
                        &mut fields,
                    );
                }
                fields
            }
            _ => BTreeSet::new(),
        };
        let ret_ro_struct_fields = if ret_may_borrow {
            ret_ro_struct_fields
        } else {
            BTreeSet::new()
        };

        let ret_is_stack_slice = any_stack_arg
            && match &callee_ret_ty {
                Type::Slice(_) | Type::TypeParam(_) => true,
                Type::Array(_, _) | Type::NamedArray(_, _) => ret_may_borrow,
                Type::Enum(ename) => enum_may_contain_slice(ename, &self.structs, &self.enums, 0),
                Type::Generic { name: ename, .. } if self.enums.contains_key(ename) => {
                    ret_may_borrow
                }
                _ => false,
            };
        let mut ret_stack_struct_fields = BTreeSet::new();
        if any_stack_arg && ret_may_borrow {
            match &callee_ret_ty {
                Type::Struct(ref ret_sname) => {
                    self.collect_all_struct_slice_fields_generic(
                        ret_sname,
                        &[],
                        "",
                        &mut ret_stack_struct_fields,
                    );
                }
                Type::Generic {
                    name: ref ret_sname,
                    args: ref ret_sargs,
                } if self.structs.contains_key(ret_sname) => {
                    self.collect_all_struct_slice_fields_generic(
                        ret_sname,
                        ret_sargs,
                        "",
                        &mut ret_stack_struct_fields,
                    );
                }
                _ => {}
            }
        }

        let ret_buf_origins = if ret_may_borrow {
            all_arg_buf_origins
        } else if let Some(ret_idxs) = self.fn_returns_params.get(callee_key) {
            let mut out = BTreeSet::new();
            let summary = self.view.program.summaries.by_key.get(callee_key);
            for &pidx in ret_idxs {
                let safe_owned_transfer = !any_freed_arg
                    && !is_iface_call
                    && !sig.is_extern_c
                    && !sig.effects.iter().any(|e| e == "raw_mem")
                    && sig.params.get(pidx).is_some_and(|p| {
                        matches!(p.ownership, Ownership::Own | Ownership::Copy)
                            && self.drop_info.needs_drop(&p.ty)
                    })
                    && sig.ret_ownership == Ownership::Copy
                    && self.drop_info.needs_drop(&callee_ret_ty)
                    && summary.is_some_and(|s| {
                        !s.opaque_inputs.contains(&pidx) && !s.memory.frees.contains(&pidx)
                    });
                let transferred_field = safe_owned_transfer
                    || (sig.params.get(pidx).is_some_and(|p| {
                        matches!(p.ownership, Ownership::Own | Ownership::Copy)
                            && self.drop_info.needs_drop(&p.ty)
                    }) && sig.ret_ownership == Ownership::Copy
                        && self.drop_info.needs_drop(&callee_ret_ty)
                        && summary.is_some_and(|s| s.returns_disjoint_fields(pidx)));
                if safe_owned_transfer {
                    continue;
                }
                if let Some(ai) = arg_infos.get(pidx) {
                    out.extend(ai.buf_origins.iter().cloned());
                }
                if let Some(Expr {
                    kind: ExprKind::Var(bname),
                    ..
                }) = args.get(pidx)
                {
                    if st.buf_caps.contains_key(bname)
                        || (st.freed_bufs.contains(bname)
                            && !self.returns_owned_param_type(sig, pidx)
                            && !transferred_field)
                    {
                        out.insert(bname.clone());
                    }
                    if let Some(s) = st.slice_buf_origin.get(bname) {
                        out.extend(s.iter().cloned());
                    }
                }
            }
            out
        } else {
            BTreeSet::new()
        };
        let ret_is_freed = ret_may_borrow
            && (any_freed_arg || ret_buf_origins.iter().any(|b| st.freed_bufs.contains(b)));

        let projection = crate::summary::returned_expression(sig)
            .filter(|body| {
                matches!(body.kind, ExprKind::FieldAccess(..)) && callee_ret_ty.is_integer()
            })
            .and_then(|_| st.terms.borrow().alias_of(&ret_var));
        ExprInfo {
            float_value: st.floats.get(&ret_var).cloned(),
            lin: Some(projection.unwrap_or_else(|| LinExpr::var(ret_var))),
            ty: Some(callee_ret_ty),
            slice_len: ret_slice_len,
            is_view: ret_is_view,
            ro_struct_fields: ret_ro_struct_fields,
            struct_field_ssas: ret_struct_field_ssas,
            buf_origins: ret_buf_origins,
            is_freed_slice: ret_is_freed,
            is_stack_slice: ret_is_stack_slice,
            stack_struct_fields: ret_stack_struct_fields,
            ..ExprInfo::none()
        }
    }

    fn havoc_inout(
        &mut self,
        st: &mut VerifyState,
        arg: &Expr,
        param: &str,
        ty: &Type,
        ens_subst: &mut HashMap<String, LinExpr>,
    ) {
        if matches!(ty, Type::Struct(_) | Type::Slice(_) | Type::Array(..)) {
            return;
        }
        let fresh = match field_path(arg) {
            Some(path) => {
                let ssa = st.fresh(&path);
                st.bind_ssa(path.clone(), ssa.clone());
                st.buf_caps.remove(&path);
                ssa
            }
            None => st.fresh("inout"),
        };
        self.assume_range_for_type(st, ty, &fresh);
        ens_subst.insert(param.to_string(), LinExpr::var(fresh));
    }
}
