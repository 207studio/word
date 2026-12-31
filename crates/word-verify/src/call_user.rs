use crate::call::CallCx;
use crate::call_args::ArgEffects;
use crate::call_post::PostSubst;
use crate::cap::fn_canonical_key;
use crate::smt_bridge::{Obligation, WitnessBinding};
use crate::state::{ExprInfo, VerifyState};
use crate::UnitCx;
use std::collections::{BTreeSet, HashMap};
use word_ast::ast::*;
use word_smt::{Formula, LinExpr};

pub(crate) struct UserCall<'a> {
    pub(crate) cx: &'a CallCx<'a>,
    pub(crate) sig: &'a FnDecl,
    pub(crate) callee_key: &'a String,
}

pub(crate) struct ArgProv {
    pub(crate) any_stack_arg: bool,
    pub(crate) all_arg_buf_origins: BTreeSet<String>,
    pub(crate) any_freed_arg: bool,
}

fn released_fields(
    fields: &BTreeSet<String>,
    arg: &Expr,
    info: &ExprInfo,
    st: &VerifyState,
) -> Option<BTreeSet<String>> {
    let mut origins = BTreeSet::new();
    for field in fields {
        if let Some(buffer) = info.buffer_fields.get(field) {
            origins.insert(buffer.clone());
        } else {
            let root = crate::summary::field_path(arg)?;
            origins.extend(
                st.slice_buf_origin
                    .get(&format!("{root}.{field}"))?
                    .iter()
                    .cloned(),
            );
        }
    }
    (!origins.is_empty()).then_some(origins)
}

fn generated_callback_edge(caller: &FnDecl, callee: &FnDecl) -> bool {
    fn specialization(f: &FnDecl) -> bool {
        f.mono_origin.is_some() && is_static_instance_name(&f.name)
    }
    fn body(f: &FnDecl) -> bool {
        f.mono_origin.as_ref() == Some(&f.name) && is_closure_body_name(&f.name)
    }
    specialization(callee) || body(callee) && (specialization(caller) || body(caller))
}

impl<'a> UnitCx<'_, 'a> {
    pub(crate) fn returns_owned_param_type(&self, sig: &FnDecl, idx: usize) -> bool {
        sig.params.get(idx).is_some_and(|p| {
            p.ownership == Ownership::Own
                && p.ty == sig.ret_ty
                && self.drop_info.needs_drop(&p.ty)
                && !matches!(sig.ret_ownership, Ownership::View | Ownership::Inout)
        })
    }

    pub(crate) fn judge_user_call(&mut self, cx: &CallCx<'_>, st: &mut VerifyState) -> ExprInfo {
        let CallCx {
            f,
            expr,
            callee,
            type_args,
            target,
            ..
        } = *cx;
        let resolved_sig = self.target_sig(f, target, callee, type_args);

        let Some(sig) = resolved_sig else {
            self.emit_fn_diag(
                f,
                "E_UNKNOWN_FN",
                &expr.span,
                format!("undefined function '{}'", callee),
                None,
                self.suggest_function(f, callee),
            );
            return ExprInfo::none();
        };
        let callee_key = fn_canonical_key(&sig);
        self.judge_resolved_call(
            &UserCall {
                cx,
                sig: &sig,
                callee_key: &callee_key,
            },
            st,
        )
    }

    fn admit_user_call(&mut self, call: &UserCall<'_>) -> bool {
        let CallCx {
            f,
            expr,
            callee,
            args,
            ..
        } = *call.cx;
        let sig = call.sig;
        let callee_key = call.callee_key;
        let is_mono_pub_iface_dispatch = (self.instance_drop.is_some() || f.mono_origin.is_some())
            && self.program.iface_impls.iter().any(|imp| {
                imp.method_fns.iter().any(|(_, m)| m == &sig.name)
                    && self
                        .contracts()
                        .find_iface_decl(&imp.iface_name)
                        .is_some_and(|i| i.is_pub)
            });
        if !f.crate_name.is_empty()
            && !sig.crate_name.is_empty()
            && f.crate_name != sig.crate_name
            && !sig.is_pub
            && !is_mono_pub_iface_dispatch
            && !generated_callback_edge(f, sig)
        {
            self.emit_fn_diag(
                f,
                "E_PRIVATE_ACCESS",
                &expr.span,
                format!(
                    "cannot call private function `{}::{}` from crate `{}`",
                    sig.crate_name, sig.name, f.crate_name
                ),
                Some(format!("pub fn {}::{}", sig.crate_name, sig.name)),
                format!(
                    "mark `fn {}` in crate `{}` as `pub fn`",
                    sig.name, sig.crate_name
                ),
            );
        }

        let required = self.required_from(f, callee_key).unwrap_or_else(|| {
            let declared = sig.effects.iter();
            declared
                .filter(|e| !self.cap_policy.hides(&f.crate_name, &sig.crate_name, e))
                .cloned()
                .collect()
        });
        for req_eff in &required {
            if !f
                .effects
                .iter()
                .any(|e| e == req_eff || (req_eff == "io" && e == "io.out"))
            {
                self.emit_fn_diag(
                    f,
                    "E_EFFECT_DENIED",
                    &expr.span,
                    format!("capability violation: calling '{}' requires effect `{}` not declared in '{}'", callee, req_eff, f.name),
                    Some(format!("eff {{ {} }}", req_eff)),
                    format!("declare `eff {{ {} }}` on `{}` or inject a pure handler", req_eff, f.name),
                );
                self.suggest_effect(f, req_eff);
            }
            self.check_crate_cap_budget(f, req_eff, Some(callee), &expr.span);
        }

        if args.len() != sig.params.len() {
            self.emit_fn_diag(
                f,
                "E_ARITY_MISMATCH",
                &expr.span,
                format!(
                    "'{}' expects {} args, got {}",
                    callee,
                    sig.params.len(),
                    args.len()
                ),
                None,
                format!("pass {} arguments to '{}'", sig.params.len(), callee),
            );
            return false;
        }
        true
    }

    pub(crate) fn model_index_range(&self, call: &UserCall<'_>, view: &VerifyState) -> bool {
        use crate::summary::field_path;

        if !self.options.runtime_checks
            || !matches!(call.cx.target, crate::hir_view::Callee::Direct(_))
        {
            return false;
        }
        let Some(guard) = word_ast::index_guard::resolve(call.sig, |owner, name| {
            self.types.struct_decl(owner, name)
        }) else {
            return false;
        };
        let Some(bound) = field_path(guard.upper) else {
            return false;
        };
        let expected = format!("{}.{}", guard.receiver, guard.fields.join("."));
        self.resolve_model_path(view, None, &bound, guard.upper.span)
            .is_some_and(|(ty, expr)| ty == Type::I64 && field_path(&expr) == Some(expected))
    }

    fn judge_resolved_call(&mut self, call: &UserCall<'_>, st: &mut VerifyState) -> ExprInfo {
        let CallCx {
            f, expr, callee, ..
        } = *call.cx;
        let sig = call.sig;
        if !self.admit_user_call(call) {
            return ExprInfo::none();
        }

        let before = self.diagnostics.len();
        let mut fx = self.judge_user_args(call, st);
        let ranges = self.call_ranges(call, st, &fx.subst);

        self.bind_unbound_params(f, st, sig, &mut fx.subst);
        self.pass_array_args(call, st, &mut fx.subst);
        self.check_array_aliases(call, st);

        self.check_call_preconditions(call, st, &fx.subst);

        let prov = collect_arg_prov(call.cx, st);

        self.apply_callee_frees(call, st);

        let ArgEffects {
            subst,
            mut mutated_struct_args,
            mut mutated_container_args,
            mut mutated_tp_args,
            mut inout_args,
            any_view_slice_arg,
            any_view_struct_arg,
            any_view_enum_arg,
            any_view_tp_arg,
            ..
        } = fx;

        // Invalidate caller field SSA for every mutable struct argument passed by pointer,
        // AND bind post-call `ens_subst` to the NEW post-call SSA!
        let pre_call = subst.clone();
        let mut ens_subst = subst;
        let cell = self.cell_writeback(call, st);
        let is_projection = sig.ret_ownership != Ownership::Copy;
        st.terms.borrow_mut().set_havocking(!is_projection);
        let slot = is_projection
            .then(|| self.project_slot(call, st, &pre_call))
            .flatten();
        let forward =
            slot.is_some() && self.facts.inout_argument && sig.ret_ownership == Ownership::Inout;
        if !forward {
            for info in call.cx.arg_infos {
                if let Some(source) = &info.projection {
                    source.invalidate(st);
                }
            }
        }
        if is_projection {
            if sig.ret_ownership == Ownership::Inout && !forward {
                if let Some(slot) = &slot {
                    slot.invalidate(st);
                } else {
                    for (path, ..) in &mutated_struct_args {
                        self.forget_projected_contents(st, path, &sig.ret_ty);
                    }
                }
            }
            if sig.ret_ownership != Ownership::Inout || !self.inline_projection(sig) {
                mutated_struct_args.clear();
                mutated_container_args.clear();
                mutated_tp_args.clear();
                inout_args.clear();
            } else {
                self.invalidate_cells(st);
            }
        }
        let mut mutated_scalars = Vec::new();
        for (av, param_name) in mutated_tp_args {
            if st.persistent.contains_key(&av) || self.range_at_path(st, &av).is_some() {
                mutated_scalars.push(av.clone());
            }
            let fresh = st.fresh(&av);
            st.bind_ssa(av, fresh.clone());
            ens_subst.insert(param_name, LinExpr::var(&fresh));
        }
        let mut mutated_paths =
            self.havoc_struct_args(call, st, mutated_struct_args, &prov, &mut ens_subst);

        mutated_paths.extend(mutated_scalars);
        self.havoc_container_args(call, st, mutated_container_args, &prov);

        self.havoc_inout_args(call, st, inout_args, &mut ens_subst, &mut mutated_paths);
        self.havoc_written_arrays(call, st, &mut ens_subst, cell);

        let writebacks = self.projected_outputs(call, st, &mut ens_subst);
        if sig.ensures.is_empty()
            && sig.ret_refinement.is_none()
            && (sig.ret_ty.is_integer() || sig.ret_ty == Type::Bool)
        {
            st.terms.borrow_mut().set_havocking(false);
        }
        let (ret, rr_subst) = self.bind_call_result(call, st, &mut ens_subst);

        st.terms.borrow_mut().set_havocking(false);

        if !is_projection && self.diagnostics.len() == before {
            for (key, range) in ranges {
                if let Some(value) = ens_subst.get(&key) {
                    st.path_conds.push(range.contains(value));
                } else {
                    self.emit_fn_diag(
                        f,
                        "E_RANGE_WRITE",
                        &expr.span,
                        format!("missing post-call value for `{key}`"),
                        None,
                        "use a named argument for the writeback".into(),
                    );
                }
            }
        }
        let before_post = (!sig.ensures.is_empty()
            && (sig.is_extern_c
                || matches!(call.cx.target, crate::hir_view::Callee::Direct(id) if self.view.program.extern_by_def(*id).is_some()))
            && !self.inconsistent_entry(f, st)).then(|| st.clone());
        self.assume_call_postconditions(
            call,
            st,
            &ret,
            PostSubst {
                pre_call,
                ens_subst,
                rr_subst,
                is_projection,
            },
        );
        if let Some(previous) = before_post.filter(|_| self.inconsistent_entry(f, st)) {
            *st = previous;
            st.path_conds.push(Formula::False);
            self.emit_fn_diag(
                f, "E_EXTERN_ENS_UNSAT", &expr.span,
                format!("extern postcondition is contradictory at this call site for `{callee}`"),
                None, "check the arguments and relax contradictory `ens` clauses on the extern declaration".into(),
            );
        }
        for (source, update) in writebacks {
            self.commit_slot(st, source, update);
        }
        mutated_paths.sort();
        mutated_paths.dedup();
        for path in &mutated_paths {
            self.check_stored_range(f, st, path, &expr.span);
            let what = format!("`{}` mutated `{}`", callee, path);
            self.prove_invariants_above(f, st, path, &what, &expr.span);
        }

        let any_view_arg =
            any_view_slice_arg || any_view_struct_arg || any_view_enum_arg || any_view_tp_arg;
        let mut info = self.call_result_info(call, st, ret, prov, any_view_arg);
        if let Some(slot) = slot {
            self.read_slot(st, &slot, &info);
            if forward {
                info.projection = Some(std::rc::Rc::new(slot));
            }
        }
        info
    }

    fn check_call_preconditions(
        &mut self,
        call: &UserCall<'_>,
        st: &mut VerifyState,
        subst: &HashMap<String, LinExpr>,
    ) {
        let CallCx {
            f, expr, callee, ..
        } = *call.cx;
        let sig = call.sig;
        let callee_key = call.callee_key;
        let mut req_st_view = st.clone();
        req_st_view.crate_name = sig.crate_name.clone();
        req_st_view.ssa_map = Default::default();
        req_st_view.var_types = sig
            .params
            .iter()
            .map(|p| {
                (
                    p.name.clone(),
                    self.resolve_type(&p.ty, &sig.name, &sig.crate_name, &sig.span),
                )
            })
            .collect();
        if let Some(facts) = self.capture_facts(callee_key, &self.aliases) {
            for goal in facts.formulas(|name| subst.get(name).cloned()) {
                self.check_obligation(
                    f,
                    st,
                    &goal,
                    Obligation {
                        code: "E_PRECOND_FAIL",
                        msg: "captured value may violate a closure assumption",
                        violated: Some("closure capture constraint".into()),
                        span: &expr.span,
                        hint: "establish the capture constraint before calling the closure",
                    },
                );
            }
        }
        for req in word_verify_contracts::requirements(&sig.requires) {
            match self.contract_formula_in(req, st, &mut req_st_view, subst) {
                Some(goal) => {
                    if self.check_with_fallback(
                        f,
                        st,
                        &goal,
                        Obligation {
                            code: "E_PRECOND_FAIL",
                            msg: &format!(
                                "precondition `req {}` of `{}` not satisfied at call site",
                                req.to_source(),
                                callee
                            ),
                            violated: Some(format!("req {}", req.to_source())),
                            span: &expr.span,
                            hint: &format!(
                                "prove `{}` holds before calling `{}`",
                                req.to_source(),
                                callee
                            ),
                        },
                        None,
                        Some(WitnessBinding::Precondition(call, req)),
                    ) {
                        st.path_conds.push(goal);
                        req_st_view.path_conds = st.path_conds.clone();
                    }
                }
                None => self.push_undecidable(f, req),
            }
        }

        // Recursion termination check (direct & mutual recursion via SCC):
        // Every recursive call in a non-`eff { diverge }` function MUST strictly decrease `dec >= 0`.
        let caller_key = fn_canonical_key(f);
        if self
            .call_graph
            .in_same_recursive_scc(&caller_key, callee_key)
            && !f.effects.iter().any(|e| e == "diverge")
        {
            if self.structural_measure(f) || self.structural_measure(sig) {
                if !self.structural_call(f, sig) {
                    self.emit_fn_diag(
                        f,
                        "E_RECURSION_DEC_FAIL",
                        &expr.span,
                        format!(
                            "recursive call to `{callee}` does not prove strict structural descent"
                        ),
                        Some("the argument is a strict descendant of the entry value".into()),
                        "pass an unmodified owned subterm of the parameter named by `dec`".into(),
                    );
                }
            } else if let (Some(callee_dec), Some(entry_dec)) =
                (&sig.decreases, st.fn_dec_entry.clone())
            {
                if let Some(call_dec) = self.expr_to_lin(callee_dec, &req_st_view, subst) {
                    let goal = Formula::And(vec![
                        Formula::ge(call_dec.clone(), LinExpr::constant(0)),
                        Formula::lt(call_dec, entry_dec),
                    ]);
                    self.check_obligation(
                        f,
                        st,
                        &goal,
                        Obligation {
                            code: "E_RECURSION_DEC_FAIL",
                            msg: &format!(
                                "recursive call to `{}` does not strictly decrease termination measure `{}`",
                                callee,
                                callee_dec.to_source()
                            ),
                            violated: Some(format!(
                                "0 <= {}' && {}' < {}",
                                callee_dec.to_source(),
                                callee_dec.to_source(),
                                f.decreases
                                    .as_ref()
                                    .map(|d| d.to_source())
                                    .unwrap_or_else(|| "dec".to_string())
                            )),
                            span: &expr.span,
                            hint: &format!(
                                "ensure arguments to `{}` strictly decrease `dec` while staying >= 0, or declare `eff {{ diverge }}`",
                                callee
                            ),
                        },
                    );
                } else {
                    self.push_undecidable(f, callee_dec);
                }
            } else if sig.decreases.is_none() {
                self.emit_fn_diag(
                    f,
                    "E_RECURSION_NON_TOTAL",
                    &expr.span,
                    format!(
                        "recursive call to `{}` lacks termination measure `dec <expr>`",
                        callee
                    ),
                    Some("totality: dec >= 0 && dec' < dec".to_string()),
                    format!(
                        "add `dec <expr>` to `{}` or declare `eff {{ diverge }}`",
                        callee
                    ),
                );
            }
        }
    }

    fn apply_callee_frees(&mut self, call: &UserCall<'_>, st: &mut VerifyState) {
        let CallCx {
            f,
            callee,
            args,
            arg_infos,
            ..
        } = *call.cx;
        let callee_key = call.callee_key;
        if let Some(summary) = self.view.program.summaries.by_key.get(callee_key) {
            let opaque_inputs = summary.opaque_inputs.clone();
            let frees_param_fields = summary.frees_param_fields.clone();
            let mut freed_idxs = self
                .fn_frees_params
                .get(callee_key)
                .unwrap_or(&summary.frees_params)
                .clone();
            for &idx in &opaque_inputs {
                let has_origin = arg_infos
                    .get(idx)
                    .is_some_and(|info| !info.buf_origins.is_empty());
                let tracked = args.get(idx).is_some_and(|arg| match &arg.kind {
                    ExprKind::Var(name) => {
                        st.buf_caps.contains_key(name)
                            || st.freed_bufs.contains(name)
                            || !st.collect_struct_buf_origins(name).0.is_empty()
                    }
                    _ => false,
                });
                if has_origin || tracked {
                    freed_idxs.insert(idx);
                }
            }
            let replaces = self.fn_replaces_params.get(callee_key).cloned();
            for idx in freed_idxs {
                if let Some(arg_expr) = args.get(idx) {
                    let is_replaced = replaces.as_ref().is_some_and(|r| r.contains(&idx));
                    let selected = frees_param_fields
                        .get(&idx)
                        .filter(|_| !is_replaced && !opaque_inputs.contains(&idx))
                        .and_then(Option::as_ref)
                        .and_then(|fields| {
                            released_fields(fields, arg_expr, arg_infos.get(idx)?, st)
                        });
                    let whole = selected.is_none();
                    let mut origs = selected.unwrap_or_else(|| {
                        arg_infos
                            .get(idx)
                            .map(|ai| ai.buf_origins.clone())
                            .unwrap_or_default()
                    });
                    if let (true, ExprKind::Var(bname)) = (whole, &arg_expr.kind) {
                        if let Some(s) = st.slice_buf_origin.get(bname) {
                            origs.extend(s.iter().cloned());
                        }
                        let (struct_origs, _) = st.collect_struct_buf_origins(bname);
                        origs.extend(struct_origs);
                        for orig in &origs {
                            st.mark_buf_freed(orig);
                        }
                        if is_replaced {
                            let pfx = format!("{}.", bname);
                            st.slice_buf_origin.remove(bname);
                            st.slice_buf_origin.retain(|k, _| !k.starts_with(&pfx));
                        } else {
                            if st.freed_bufs.contains(bname) {
                                self.emit_fn_diag(
                                    f,
                                    "E_USE_AFTER_FREE",
                                    &arg_expr.span,
                                    format!(
                                        "double-free / use-after-free: buffer `{}` already freed before calling `{}`",
                                        bname, callee
                                    ),
                                    Some(format!("`{}` live before {}", bname, callee)),
                                    format!("do not pass already-freed buffer `{}` to `{}`", bname, callee),
                                );
                            }
                            st.mark_buf_freed(bname);
                        }
                    } else {
                        for orig in &origs {
                            if !is_replaced && st.freed_bufs.contains(orig) {
                                self.emit_fn_diag(
                                    f,
                                    "E_USE_AFTER_FREE",
                                    &arg_expr.span,
                                    format!(
                                        "double-free / use-after-free: buffer `{}` already freed before calling `{}`",
                                        orig, callee
                                    ),
                                    Some(format!("`{}` live before {}", orig, callee)),
                                    format!("do not pass already-freed buffer `{}` to `{}`", orig, callee),
                                );
                            }
                            st.mark_buf_freed(orig);
                        }
                    }
                }
            }
        }
    }

    fn bind_unbound_params(
        &mut self,
        f: &FnDecl,
        st: &mut VerifyState,
        sig: &FnDecl,
        subst: &mut HashMap<String, LinExpr>,
    ) {
        for param in &sig.params {
            let p_ty = self.resolve_type(&param.ty, &f.name, &f.crate_name, &param.span);
            self.bind_unbound(st, &param.name, &p_ty, subst, 0);
        }
    }

    fn bind_unbound(
        &self,
        st: &mut VerifyState,
        key: &str,
        ty: &Type,
        subst: &mut HashMap<String, LinExpr>,
        _depth: usize,
    ) {
        let mut visiting = Vec::new();
        self.bind_unbound_inner(st, key, ty, subst, &mut visiting);
    }

    fn bind_unbound_inner(
        &self,
        st: &mut VerifyState,
        key: &str,
        ty: &Type,
        subst: &mut HashMap<String, LinExpr>,
        visiting: &mut Vec<String>,
    ) {
        if !subst.contains_key(key) {
            let fresh = st.fresh("unbound");
            self.assume_range_for_type(st, ty, &fresh);
            subst.insert(key.to_string(), LinExpr::var(fresh));
        }
        match ty {
            Type::Slice(_) => {
                let len_key = format!("{}.len", key);
                subst.entry(len_key).or_insert_with(|| {
                    let fresh = st.fresh("unbound_len");
                    st.assume_slice_len_range(&fresh);
                    LinExpr::var(fresh)
                });
            }
            Type::Struct(sname) => {
                if visiting.iter().any(|k| k == sname) {
                    return;
                }
                if !visiting.is_empty() && !self.expands_into(st, sname, &[]) {
                    Self::mark_unexpanded(subst, key);
                    return;
                }
                visiting.push(sname.clone());
                for (fname, fty, _) in self
                    .struct_fields_substituted(sname, &[])
                    .unwrap_or_default()
                {
                    self.bind_unbound_inner(
                        st,
                        &format!("{}.{}", key, fname),
                        &fty,
                        subst,
                        visiting,
                    );
                }
                visiting.pop();
            }
            Type::Generic { name: sname, args } if self.structs.contains_key(sname) => {
                let tkey = ty.display();
                if visiting.iter().any(|k| k == &tkey) {
                    return;
                }
                if !visiting.is_empty() && !self.expands_into(st, sname, args) {
                    Self::mark_unexpanded(subst, key);
                    return;
                }
                visiting.push(tkey);
                for (fname, fty, _) in self
                    .struct_fields_substituted(sname, args)
                    .unwrap_or_default()
                {
                    self.bind_unbound_inner(
                        st,
                        &format!("{}.{}", key, fname),
                        &fty,
                        subst,
                        visiting,
                    );
                }
                visiting.pop();
            }
            _ => {}
        }
    }
}

fn collect_arg_prov(cx: &CallCx<'_>, st: &VerifyState) -> ArgProv {
    let CallCx {
        args, arg_infos, ..
    } = *cx;
    let any_stack_arg = arg_infos
        .iter()
        .any(|ai| ai.is_stack_slice || !ai.stack_struct_fields.is_empty());
    let mut all_arg_buf_origins: BTreeSet<String> = BTreeSet::new();
    let mut any_freed_arg = false;
    for (idx, ai) in arg_infos.iter().enumerate() {
        all_arg_buf_origins.extend(ai.buf_origins.iter().cloned());
        if ai.is_freed_slice {
            any_freed_arg = true;
        }
        if let Some(Expr {
            kind: ExprKind::Var(bname),
            ..
        }) = args.get(idx)
        {
            if st.buf_caps.contains_key(bname) || st.freed_bufs.contains(bname) {
                all_arg_buf_origins.insert(bname.clone());
                if st.freed_bufs.contains(bname) {
                    any_freed_arg = true;
                }
            }
        }
    }
    ArgProv {
        any_stack_arg,
        all_arg_buf_origins,
        any_freed_arg,
    }
}
