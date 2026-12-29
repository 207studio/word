use crate::call::CallCx;
use crate::call_user::UserCall;
use crate::smt_bridge::{Obligation, WitnessBinding};
use crate::state::{ResourceStatus, VerifyState};
use crate::summary::{field_path, field_root, paths_overlap, place_root_var};
use crate::UnitCx;
use std::collections::HashMap;
use word_ast::ast::*;
use word_smt::LinExpr;

#[derive(Default)]
pub(crate) struct ArgEffects {
    pub(crate) seen_struct_args: Vec<(String, bool)>,
    pub(crate) mutated_struct_args: Vec<(String, String, String, Vec<Type>, usize)>,
    pub(crate) mutated_container_args: Vec<(Option<String>, usize, Type, Span, bool)>,
    pub(crate) mutated_tp_args: Vec<(String, String)>,
    pub(crate) any_view_slice_arg: bool,
    pub(crate) any_view_struct_arg: bool,
    pub(crate) any_view_enum_arg: bool,
    pub(crate) any_view_tp_arg: bool,
    pub(crate) subst: HashMap<String, LinExpr>,
    pub(crate) inout_args: Vec<(usize, Type)>,
}

struct ArgSite<'a> {
    i: usize,
    param: &'a Param,
    arg: &'a Expr,
    p_ty: &'a Type,
}

impl<'a> UnitCx<'_, 'a> {
    pub(crate) fn judge_user_args(
        &mut self,
        call: &UserCall<'_>,
        st: &mut VerifyState,
    ) -> ArgEffects {
        let CallCx { args, .. } = *call.cx;
        let sig = call.sig;
        let mut fx = ArgEffects::default();
        for (i, (param, arg)) in sig.params.iter().zip(args.iter()).enumerate() {
            let p_ty = self.resolve_type(&param.ty, &sig.name, &sig.crate_name, &param.span);
            let site = ArgSite {
                i,
                param,
                arg,
                p_ty: &p_ty,
            };
            self.judge_arg_transfer(call, st, &site, &mut fx);
            self.judge_slice_arg(call, &site, &mut fx);
            self.judge_aggregate_arg(call, st, &site, &mut fx);
            self.judge_value_container_arg(call, &site, &mut fx);
            self.judge_refined_arg(call, st, &site, &mut fx);
            self.judge_linear_arg(call, st, &site);
        }
        fx
    }

    fn judge_arg_transfer(
        &mut self,
        call: &UserCall<'_>,
        st: &mut VerifyState,
        site: &ArgSite<'_>,
        fx: &mut ArgEffects,
    ) {
        let CallCx {
            f,
            callee,
            arg_infos,
            arg_lins,
            ..
        } = *call.cx;
        let ArgSite {
            i,
            param,
            arg,
            p_ty,
        } = *site;
        if p_ty.is_float() {
            let value = arg_infos[i].float_value.as_ref();
            if let Some(bound) = value.and_then(|v| st.float_input(&param.name, p_ty, v)) {
                fx.subst.insert(param.name.clone(), bound);
            }
        } else if let Some(ref le) = arg_lins[i] {
            fx.subst.insert(param.name.clone(), le.clone());
        }
        if param.ownership == Ownership::Inout {
            let exact = arg_infos[i].ty.as_ref().is_some_and(|t| *t == *p_ty);
            if !exact || p_ty.is_linear() {
                self.type_mismatch(
                    f,
                    &arg.span,
                    format!(
                        "`inout` argument `{}` must have exactly the non-linear type `{}`",
                        arg.to_source(),
                        p_ty.display()
                    ),
                );
            }
            if p_ty.is_integer() {
                if let Some(path) = field_path(arg) {
                    fx.subst
                        .insert(param.name.clone(), LinExpr::var(st.current_ssa(&path)));
                }
            }
            fx.inout_args.push((i, p_ty.clone()));
        }
        if arg_infos[i].is_freed_slice {
            self.emit_fn_diag(
                f,
                "E_USE_AFTER_FREE",
                &arg.span,
                format!(
                    "use-after-free: slice `{}` passed to `{}` derives from a freed buffer",
                    arg.to_source(),
                    callee
                ),
                Some(format!("backing buffer of `{}` live", arg.to_source())),
                format!(
                    "do not pass `{}` to `{}` after freeing its backing buffer",
                    arg.to_source(),
                    callee
                ),
            );
        }
        if param.ownership != Ownership::Inout {
            self.check_flow(f, st, p_ty, &arg_infos[i], arg, &arg.span);
        }
    }

    fn judge_slice_arg(&mut self, call: &UserCall<'_>, site: &ArgSite<'_>, fx: &mut ArgEffects) {
        let CallCx {
            f,
            callee,
            arg_infos,
            ..
        } = *call.cx;
        let ArgSite {
            i,
            param,
            arg,
            p_ty,
        } = *site;
        if let Type::Slice(ref p_elem) = p_ty {
            let (arg_slen, arg_is_view) = if let ExprKind::Str(lit) = &arg.kind {
                if **p_elem == Type::U8 {
                    (Some(LinExpr::constant(lit.len() as i128)), true)
                } else {
                    (None, true)
                }
            } else {
                (arg_infos[i].slice_len.clone(), arg_infos[i].is_view)
            };
            if arg_is_view {
                fx.any_view_slice_arg = true;
            }
            let captured_view = param.ownership == Ownership::Copy
                && crate::closures::lengths::captured(call.sig, param)
                && !self.may_write_argument(call, i, param);
            if param.ownership != Ownership::View && !captured_view && arg_is_view {
                self.emit_fn_diag(
                    f,
                    "E_VIEW_MUTATE",
                    &arg.span,
                    format!("cannot pass read-only `view` slice `{}` into mutable parameter `{}` of `{}`", arg.to_source(), param.name, callee),
                    Some(format!("view {}", arg.to_source())),
                    format!("mark parameter `{}` in `{}` as `view Slice<{}>`", param.name, callee, p_elem.display()),
                );
            }
            if let Some(slen) = arg_slen {
                fx.subst.insert(format!("{}.len", param.name), slen);
            }
            if param.ownership != Ownership::View && !captured_view {
                let fp = field_path(arg);
                let is_indexed = fp.is_none();
                let key = fp.or_else(|| place_root_var(arg).map(str::to_string));
                fx.mutated_container_args
                    .push((key, i, p_ty.clone(), arg.span, is_indexed));
            }
        }
    }

    fn judge_aggregate_arg(
        &mut self,
        call: &UserCall<'_>,
        st: &mut VerifyState,
        site: &ArgSite<'_>,
        fx: &mut ArgEffects,
    ) {
        let CallCx {
            f,
            callee,
            arg_infos,
            ..
        } = *call.cx;
        let ArgSite {
            i,
            param,
            arg,
            p_ty,
        } = *site;
        if let Some((sname, sargs)) = match &p_ty {
            Type::Struct(s) => Some((s.clone(), Vec::new())),
            Type::Generic { name: s, args } if self.structs.contains_key(s) => {
                Some((s.clone(), args.clone()))
            }
            _ => None,
        } {
            let writable = param.ownership != Ownership::View;
            let readonly_value = param.ownership == Ownership::Own
                && matches!(call.cx.target, crate::hir_view::Callee::Direct(_))
                && self.equality_fields(&f.crate_name, p_ty).is_some()
                && self
                    .view
                    .program
                    .summaries
                    .by_key
                    .get(call.callee_key)
                    .is_some_and(|summary| !summary.mutates_params.contains(&i));
            let writes_back =
                writable && !self.copies_aggregate(param.ownership, p_ty) && !readonly_value;
            let decl = self.types.struct_decl(&f.crate_name, &sname);
            let arg_has_view = arg_infos[i].is_view
                || arg_infos[i].ro_struct_fields.iter().any(|field| {
                    param.ownership != Ownership::Inout
                        || !decl.is_some_and(|d| d.view_fields.contains(field))
                });
            if arg_has_view {
                fx.any_view_struct_arg = true;
            }
            if writable && arg_has_view {
                self.emit_fn_diag(
                    f,
                    "E_VIEW_MUTATE",
                    &arg.span,
                    format!(
                        "cannot pass struct `{}` containing read-only `view` borrow/field into mutable parameter `{}` of `{}`",
                        arg.to_source(),
                        param.name,
                        callee
                    ),
                    Some(format!("view {}", arg.to_source())),
                    format!("mark parameter `{}` in `{}` as `view`", param.name, callee),
                );
            }
            if let Some(arg_path) = field_path(arg) {
                if !self.isolated_copy(call.sig, param) {
                    if fx.seen_struct_args.iter().any(|(path, mutable)| {
                        paths_overlap(path, &arg_path) && (*mutable || writable)
                    }) {
                        self.emit_fn_diag(
                            f,
                            "E_ALIAS_CONFLICT",
                            &arg.span,
                            format!("mutable struct alias conflict: `{}` aliases another argument passed to `{}`", arg_path, callee),
                            Some(format!("no mutable aliasing of {}", arg_path)),
                            format!("mark read-only struct parameters of `{}` as `view` or pass disjoint structs", callee),
                        );
                    }
                    fx.seen_struct_args.push((arg_path.clone(), writable));
                }
                if writes_back {
                    fx.mutated_struct_args.push((
                        arg_path.clone(),
                        param.name.clone(),
                        sname.clone(),
                        sargs.clone(),
                        i,
                    ));
                }
                self.bind_struct_arg_subst_generic(
                    st,
                    &arg_path,
                    &param.name,
                    &sname,
                    &sargs,
                    &mut fx.subst,
                );
            } else if let ExprKind::StructLit {
                name: lit_name,
                fields: lit_fields,
                type_args: lit_targs,
            } = &arg.kind
            {
                let eff_args = if lit_targs.is_empty() {
                    sargs.as_slice()
                } else {
                    lit_targs.as_slice()
                };
                self.bind_struct_lit_subst_generic(
                    st,
                    &param.name,
                    lit_name,
                    eff_args,
                    lit_fields,
                    &mut fx.subst,
                );
                for (path, ssa) in &arg_infos[i].struct_field_ssas {
                    fx.subst
                        .insert(format!("{}.{path}", param.name), LinExpr::var(ssa));
                }
                st.bind_float_fields(&param.name, &arg_infos[i].struct_field_ssas, &mut fx.subst);
                if writes_back {
                    fx.mutated_container_args
                        .push((None, i, p_ty.clone(), arg.span, false));
                }
            } else {
                if writes_back {
                    let key = place_root_var(arg).map(str::to_string);
                    fx.mutated_container_args
                        .push((key, i, p_ty.clone(), arg.span, true));
                }
                for (path, ssa) in &arg_infos[i].struct_field_ssas {
                    fx.subst
                        .insert(format!("{}.{path}", param.name), LinExpr::var(ssa));
                }
            }
        } else if matches!(&p_ty, Type::TypeParam(_)) {
            let is_mut_param = param.ownership != Ownership::View;
            let arg_is_view = arg_infos[i].is_view
                || !arg_infos[i].ro_struct_fields.is_empty()
                || field_root(arg)
                    .is_some_and(|r| st.var_ownership.get(r) == Some(&Ownership::View));
            if arg_is_view {
                fx.any_view_tp_arg = true;
            }
            if is_mut_param && arg_is_view {
                self.emit_fn_diag(
                    f,
                    "E_VIEW_MUTATE",
                    &arg.span,
                    format!(
                        "cannot pass read-only `view` generic value `{}` into mutable parameter `{}` of `{}`",
                        arg.to_source(),
                        param.name,
                        callee
                    ),
                    Some(format!("view {}", arg.to_source())),
                    format!("mark parameter `{}` in `{}` as `view`", param.name, callee),
                );
            }
            if let Some(arg_path) = field_path(arg) {
                let mut alias_conflict = false;
                for (prev_path, prev_mut) in &fx.seen_struct_args {
                    if paths_overlap(prev_path, &arg_path) && (*prev_mut || is_mut_param) {
                        alias_conflict = true;
                        break;
                    }
                }
                if alias_conflict {
                    self.emit_fn_diag(
                        f,
                        "E_ALIAS_CONFLICT",
                        &arg.span,
                        format!("mutable generic alias conflict: `{}` aliases another argument passed to `{}`", arg_path, callee),
                        Some(format!("no mutable aliasing of {}", arg_path)),
                        format!("mark read-only parameters of `{}` as `view` or pass disjoint values", callee),
                    );
                }
                fx.seen_struct_args.push((arg_path.clone(), is_mut_param));
                if is_mut_param {
                    fx.mutated_tp_args.push((arg_path, param.name.clone()));
                }
            }
        }
    }

    fn judge_value_container_arg(
        &mut self,
        call: &UserCall<'_>,
        site: &ArgSite<'_>,
        fx: &mut ArgEffects,
    ) {
        let CallCx {
            f,
            callee,
            arg_infos,
            ..
        } = *call.cx;
        let ArgSite {
            i,
            param,
            arg,
            p_ty,
        } = *site;
        let container = matches!(p_ty, Type::Enum(_) | Type::Array(..) | Type::NamedArray(..))
            || self.is_generic_enum(p_ty);
        let writes = if self.copies_aggregate(param.ownership, p_ty) {
            self.ty_contains_slice_of_slice(p_ty)
        } else {
            container && param.ownership != Ownership::View
        };
        if writes {
            let fp = field_path(arg);
            let is_indexed = fp.is_none();
            let key = fp.or_else(|| place_root_var(arg).map(str::to_string));
            fx.mutated_container_args
                .push((key, i, p_ty.clone(), arg.span, is_indexed));
        }
        if container && arg_infos[i].is_view && !self.isolated_copy(call.sig, param) {
            fx.any_view_enum_arg = true;
            if param.ownership != Ownership::View {
                self.emit_fn_diag(
                        f,
                        "E_VIEW_MUTATE",
                        &arg.span,
                        format!(
                            "cannot pass value `{}` carrying a read-only `view` payload into mutable parameter `{}` of `{}`",
                            arg.to_source(),
                            param.name,
                            callee
                        ),
                        Some(format!("view {}", arg.to_source())),
                        format!("mark parameter `{}` in `{}` as `view`", param.name, callee),
                    );
            }
        }
    }

    fn judge_refined_arg(
        &mut self,
        call: &UserCall<'_>,
        st: &mut VerifyState,
        site: &ArgSite<'_>,
        fx: &mut ArgEffects,
    ) {
        let CallCx {
            f,
            callee,
            arg_lins,
            ..
        } = *call.cx;
        let sig = call.sig;
        let ArgSite {
            i,
            param,
            arg,
            p_ty,
        } = *site;
        for p_ref in param
            .refinement
            .iter()
            .flat_map(word_verify_contracts::free_predicates)
        {
            let bound_value = fx
                .subst
                .get(&param.name)
                .filter(|_| p_ty.is_float() || param.ownership == Ownership::Inout)
                .cloned();
            if let Some(le) = bound_value.or_else(|| arg_lins[i].clone()) {
                let mut p_subst = fx.subst.clone();
                p_subst.insert(param.name.clone(), le.clone());
                p_subst.insert("v".to_string(), le.clone());
                let mut pref_st_view = st.clone();
                pref_st_view.crate_name = sig.crate_name.clone();
                pref_st_view.ssa_map = Default::default();
                pref_st_view.var_types = sig
                    .params
                    .iter()
                    .map(|p| {
                        (
                            p.name.clone(),
                            self.resolve_type(&p.ty, &sig.name, &sig.crate_name, &sig.span),
                        )
                    })
                    .collect();
                pref_st_view.var_types.insert("v".to_string(), p_ty.clone());
                match self.contract_formula_in(p_ref, st, &mut pref_st_view, &p_subst) {
                    Some(goal) => {
                        self.check_with_fallback(
                            f,
                            st,
                            &goal,
                            Obligation {
                                code: "E_PRECOND_FAIL",
                                msg: &format!(
                                    "argument `{}` violates parameter refinement `{}` of `{}`",
                                    arg.to_source(),
                                    p_ref.to_source(),
                                    callee
                                ),
                                violated: Some(p_ref.to_source()),
                                span: &arg.span,
                                hint: &format!(
                                    "guard `{}` to satisfy `{}` before calling `{}`",
                                    arg.to_source(),
                                    p_ref.to_source(),
                                    callee
                                ),
                            },
                            None,
                            Some(WitnessBinding::Arguments(call)),
                        );
                    }
                    None => self.push_undecidable(f, p_ref),
                }
            } else {
                self.push_undecidable(f, p_ref);
            }
        }
    }

    pub(crate) fn check_linear_borrow(&mut self, f: &FnDecl, callee: &str, arg: &Expr, ty: &Type) {
        if place_root_var(arg).is_none() {
            self.emit_fn_diag(
                f,
                "E_RESOURCE_LEAK",
                &arg.span,
                format!(
                    "linear resource leak: temporary `{}` is only borrowed by `{}`",
                    arg.to_source(),
                    callee
                ),
                Some(format!("linear value `{}` consumed", ty.display())),
                "bind it with `let` and consume it".to_string(),
            );
        }
    }

    fn judge_linear_arg(&mut self, call: &UserCall<'_>, st: &mut VerifyState, site: &ArgSite<'_>) {
        let CallCx { f, callee, .. } = *call.cx;
        let ArgSite {
            param, arg, p_ty, ..
        } = *site;
        if p_ty.is_linear() && param.ownership != Ownership::Own {
            self.check_linear_borrow(f, callee, arg, p_ty);
        }
        if let Type::Enum(ref en) = p_ty {
            if is_builtin_os_result_enum(en) {
                if let ExprKind::Var(vname) = &arg.kind {
                    if let Some((rname, own, status)) = st.linear_state.get(vname).cloned() {
                        if param.ownership == Ownership::Own && own != Ownership::Own {
                            self.emit_fn_diag(
                                f,
                                "E_VIEW_MOVE",
                                &arg.span,
                                format!("cannot move borrowed linear result '{}' into `own` parameter '{}'", vname, param.name),
                                Some(format!("own {}", param.name)),
                                format!("pass an `own` {} value", en),
                            );
                        }
                        if let ResourceStatus::Live(_) = status {
                            if param.ownership == Ownership::Own {
                                st.linear_state.insert(
                                    vname.clone(),
                                    (rname, own, ResourceStatus::Consumed(arg.span.line)),
                                );
                            }
                        }
                    }
                }
            }
        }
        if let Type::Resource {
            name: exp_r,
            state: exp_s,
        } = &p_ty
        {
            if let ExprKind::Var(vname) = &arg.kind {
                if let Some((rname, own, status)) = st.linear_state.get(vname).cloned() {
                    if param.ownership == Ownership::Own && own != Ownership::Own {
                        self.emit_fn_diag(
                            f,
                            "E_VIEW_MOVE",
                            &arg.span,
                            format!(
                                "cannot move borrowed resource '{}' into `own` parameter '{}'",
                                vname, param.name
                            ),
                            Some(format!("own {}", param.name)),
                            format!("change '{}' to `own` or pass to a `view` function", vname),
                        );
                    }
                    if let ResourceStatus::Live(cur_s) = status {
                        if &rname != exp_r || &cur_s != exp_s {
                            self.emit_fn_diag(
                                f,
                                "E_PROTOCOL_VIOLATION",
                                &arg.span,
                                format!("protocol state violation: `{}` is {}@{}, but `{}` requires {}@{}", vname, rname, cur_s, callee, exp_r, exp_s),
                                Some(format!("{}: {}@{}", param.name, exp_r, exp_s)),
                                format!("transition `{}` to `{}` before calling `{}`", vname, exp_s, callee),
                            );
                        }
                        if param.ownership == Ownership::Own {
                            st.linear_state.insert(
                                vname.clone(),
                                (rname, own, ResourceStatus::Consumed(arg.span.line)),
                            );
                        }
                    }
                }
            }
        }
    }
}
