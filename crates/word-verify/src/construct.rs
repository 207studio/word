use crate::array_ssa::{element_of, repeated, repeated_element};
use crate::state::{ConstVal, ExprInfo, ResourceStatus, VerifyState};
use crate::{UnitCx, MAX_SLICE_LEN};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::rc::Rc;
use word_ast::ast::*;
use word_ir::layout::join_element_types;
use word_smt::{Formula, LinExpr};

pub(crate) struct VariantExpr<'a> {
    pub(crate) enum_name: &'a str,
    pub(crate) variant: &'a str,
    pub(crate) payload: Option<&'a Expr>,
    pub(crate) type_args: &'a [Type],
}

impl<'a> UnitCx<'_, 'a> {
    #[inline(never)]
    pub(crate) fn enum_variant(
        &mut self,
        f: &FnDecl,
        expr: &Expr,
        st: &mut VerifyState,
        named: VariantExpr<'_>,
    ) -> ExprInfo {
        let VariantExpr {
            enum_name,
            variant,
            payload,
            type_args,
        } = named;
        if let Some(vdecl) = self
            .enums
            .get(enum_name)
            .and_then(|m| m.get(variant))
            .cloned()
        {
            let enum_decl_tps: Vec<String> = self
                .types
                .enum_decl(&f.crate_name, enum_name)
                .map(|d| d.type_params.clone())
                .unwrap_or_default();
            let ret_enum_ty = |targs: &[Type]| -> Type {
                if !targs.is_empty() {
                    Type::Generic {
                        name: enum_name.to_string(),
                        args: targs.to_vec(),
                    }
                } else {
                    Type::Enum(enum_name.to_string())
                }
            };
            if let Some(ref raw_pty) = vdecl.payload {
                let sub_pty = if !type_args.is_empty() {
                    self.subst_enum_payload(&f.crate_name, enum_name, type_args, raw_pty)
                } else {
                    raw_pty.clone()
                };
                let pty = self.resolve_type(&sub_pty, &f.name, &f.crate_name, &expr.span);
                if let Some(pexpr) = payload {
                    let mut pinfo = self.with_child(0, |cx| cx.verify_value(f, pexpr, &pty, st));
                    if let (Type::Slice(ref elem), ExprKind::Str(lit)) = (&pty, &pexpr.kind) {
                        if **elem == Type::U8 {
                            pinfo.ty = Some(Type::Slice(Box::new(Type::U8)));
                            pinfo.slice_len = Some(LinExpr::constant(lit.len() as i128));
                            pinfo.is_view = true;
                        }
                    }
                    if let (Type::Slice(_), ExprKind::ArrayLit(elems)) = (&pty, &pexpr.kind) {
                        if elems.is_empty() {
                            pinfo.ty = Some(pty.clone());
                            pinfo.slice_len = Some(LinExpr::constant(0));
                        }
                    }
                    let eff_targs: Vec<Type> = if !type_args.is_empty() {
                        type_args.to_vec()
                    } else if !enum_decl_tps.is_empty() {
                        let mut map = HashMap::new();
                        if let Some(ref aty) = pinfo.ty {
                            unify_expr_ty(raw_pty, aty, &mut map);
                        }
                        enum_decl_tps
                            .iter()
                            .map(|tp| map.get(tp).cloned().unwrap_or(Type::TypeParam(tp.clone())))
                            .collect()
                    } else {
                        Vec::new()
                    };
                    if let Some(ref actual_ty) = pinfo.ty {
                        if !Self::types_compatible(&pty, actual_ty) {
                            self.emit_fn_diag(
                                f,
                                "E_TYPE_MISMATCH",
                                &pexpr.span,
                                format!(
                                    "payload `{}` of type `{}` does not match variant `{}::{}` payload type `{}`",
                                    pexpr.to_source(),
                                    actual_ty.display(),
                                    enum_name,
                                    variant,
                                    pty.display()
                                ),
                                None,
                                format!("pass a payload of type `{}` to `{}::{}`", pty.display(), enum_name, variant),
                            );
                        }
                    } else if matches!(pexpr.kind, ExprKind::Str(_)) {
                        self.emit_fn_diag(
                            f,
                            "E_TYPE_MISMATCH",
                            &pexpr.span,
                            format!(
                                "string literal cannot be used as payload of type `{}` for `{}::{}`",
                                pty.display(),
                                enum_name,
                                variant
                            ),
                            None,
                            format!("pass a payload of type `{}` to `{}::{}`", pty.display(), enum_name, variant),
                        );
                    }
                    self.check_flow(f, st, &pty, &pinfo, pexpr, &pexpr.span);
                    if pinfo.is_freed_slice {
                        self.emit_fn_diag(
                            f,
                            "E_USE_AFTER_FREE",
                            &pexpr.span,
                            format!(
                                "use-after-free: payload `{}` in `{}::{}` derives from a freed buffer",
                                pexpr.to_source(),
                                enum_name,
                                variant
                            ),
                            Some(format!("backing buffer of `{}` live", pexpr.to_source())),
                            "construct payload enum before freeing the backing buffer".to_string(),
                        );
                    }
                    if pty.is_linear() {
                        if let ExprKind::Var(vname) = &pexpr.kind {
                            if let Some((rname, own, status)) = st.linear_state.get(vname).cloned()
                            {
                                if own != Ownership::Own {
                                    self.emit_fn_diag(
                                        f,
                                        "E_VIEW_MOVE",
                                        &pexpr.span,
                                        format!(
                                            "cannot move borrowed linear value '{}' into `{}::{}`",
                                            vname, enum_name, variant
                                        ),
                                        Some(format!("own {}", vname)),
                                        format!(
                                            "pass an `own` value to `{}::{}`",
                                            enum_name, variant
                                        ),
                                    );
                                }
                                if let ResourceStatus::Live(_) = status {
                                    st.linear_state.insert(
                                        vname.clone(),
                                        (rname, own, ResourceStatus::Consumed(pexpr.span.line)),
                                    );
                                }
                            }
                        }
                    }
                    let payload_is_ro = pinfo.is_view || !pinfo.ro_struct_fields.is_empty();
                    let payload_is_stack =
                        pinfo.is_stack_slice || !pinfo.stack_struct_fields.is_empty();
                    let disc = LinExpr::constant(vdecl.discriminant as i128);
                    let resolved = if matches!(pty, Type::TypeParam(_)) {
                        pinfo.ty.clone().unwrap_or(pty.clone())
                    } else {
                        pty.clone()
                    };
                    let aggregate = if self.record_type(&resolved) {
                        self.record_payload(st, pexpr, &pinfo, &resolved)
                    } else if matches!(resolved, Type::Slice(_)) {
                        pinfo.slice_len.clone().map(|len| {
                            let token = self.opaque_value();
                            st.path_conds.push(Formula::eq(
                                self.select("$slice_length", token.clone()),
                                len,
                            ));
                            token
                        })
                    } else if let Type::Array(_, n) = &resolved {
                        crate::summary::field_path(pexpr)
                            .and_then(|path| self.array_snapshot(st, &path))
                            .or_else(|| self.literal_cells(&pinfo))
                            .map(|array| {
                                self.sequence_atom(st, &array, LinExpr::constant(*n as i128))
                            })
                    } else if self.is_payload_enum_ty(&resolved) {
                        pinfo
                            .lin
                            .as_ref()
                            .map(|tag| self.observe_enum_value(st, tag))
                    } else {
                        None
                    };
                    let value = if self.is_comparable_payload(&resolved) || aggregate.is_some() {
                        let handle = st.fresh("en");
                        st.equate(&handle, disc);
                        let float =
                            word_verify_logic::float::Width::of(&resolved).and_then(|width| {
                                crate::float_order::storage_term(
                                    pinfo.float_value.as_ref()?,
                                    Some(width),
                                )
                            });
                        if let Some(lin) =
                            float.as_ref().or(aggregate.as_ref()).or(pinfo.lin.as_ref())
                        {
                            st.bind_value(&format!("{}!p", handle), lin);
                        }
                        LinExpr::var(handle)
                    } else {
                        disc
                    };
                    return ExprInfo {
                        lin: Some(value),
                        ty: Some(ret_enum_ty(&eff_targs)),
                        is_view: payload_is_ro,
                        buf_origins: pinfo.buf_origins,
                        is_freed_slice: pinfo.is_freed_slice,
                        is_stack_slice: payload_is_stack,
                        ..ExprInfo::none()
                    };
                } else {
                    self.emit_fn_diag(
                        f,
                        "E_TYPE_MISMATCH",
                        &expr.span,
                        format!(
                            "enum variant `{}::{}` requires a payload of type `{}`",
                            enum_name,
                            variant,
                            pty.display()
                        ),
                        None,
                        format!(
                            "construct `{}::{}(<{}>)` with a payload",
                            enum_name,
                            variant,
                            pty.display()
                        ),
                    );
                    return ExprInfo::with_lin(
                        LinExpr::constant(vdecl.discriminant as i128),
                        ret_enum_ty(type_args),
                    );
                }
            } else {
                if let Some(pexpr) = payload {
                    let _ = self.with_child(0, |cx| cx.verify_expr_info(f, pexpr, st));
                    self.emit_fn_diag(
                        f,
                        "E_TYPE_MISMATCH",
                        &pexpr.span,
                        format!(
                            "unit enum variant `{}::{}` does not take a payload",
                            enum_name, variant
                        ),
                        None,
                        format!("construct `{}::{}` without arguments", enum_name, variant),
                    );
                }
                return ExprInfo::with_lin(
                    LinExpr::constant(vdecl.discriminant as i128),
                    ret_enum_ty(type_args),
                );
            }
        }
        if let Some(pexpr) = payload {
            let _ = self.with_child(0, |cx| cx.verify_expr_info(f, pexpr, st));
        }
        self.emit_fn_diag(
            f,
            "E_UNKNOWN_VARIANT",
            &expr.span,
            format!("unknown enum variant `{}::{}`", enum_name, variant),
            None,
            crate::names::suggest(
                format!("check declared variants of enum `{}`", enum_name),
                variant,
                self.enums
                    .get(enum_name)
                    .into_iter()
                    .flat_map(|variants| variants.keys().map(String::as_str)),
            ),
        );
        ExprInfo::none()
    }

    #[inline(never)]
    pub(crate) fn struct_lit(
        &mut self,
        f: &FnDecl,
        expr: &Expr,
        st: &mut VerifyState,
        sname: &str,
        fields: &[(String, Expr)],
        type_args: &[Type],
    ) -> ExprInfo {
        if let Some(decl_fields) = self.struct_fields_substituted(sname, type_args) {
            let mut provided_map: HashMap<&str, (usize, &Expr)> = HashMap::new();
            for (i, (fname, fexpr)) in fields.iter().enumerate() {
                if provided_map.insert(fname.as_str(), (i, fexpr)).is_some() {
                    self.emit_fn_diag(
                        f,
                        "E_STRUCT_FIELDS",
                        &fexpr.span,
                        format!("duplicate field `{}` in struct literal `{}`", fname, sname),
                        None,
                        format!("remove duplicate initializer for field `{}`", fname),
                    );
                }
                if !decl_fields.iter().any(|(dn, _, _)| dn == fname) {
                    self.emit_fn_diag(
                        f,
                        "E_STRUCT_FIELDS",
                        &fexpr.span,
                        format!("unknown field `{}` in struct literal `{}`", fname, sname),
                        None,
                        self.suggest_field(
                            f,
                            sname,
                            fname,
                            format!(
                                "remove `{}` or check fields declared on `struct {}`",
                                fname, sname
                            ),
                        ),
                    );
                }
            }

            let mut ro_struct_fields = BTreeSet::new();
            let mut stack_struct_fields = BTreeSet::new();
            let mut buf_origins = BTreeSet::new();
            let mut raw_fields = BTreeMap::new();
            let mut is_freed_slice = false;
            let mut field_ssas = BTreeMap::new();
            let infer_tuple = type_args.is_empty()
                && tuple_arity(sname) == Some(decl_fields.len())
                && decl_fields
                    .iter()
                    .all(|(_, ty, _)| matches!(ty, Type::TypeParam(_)));
            let mut inferred_map: HashMap<String, Type> = HashMap::new();
            for (dfname, dfty, default_opt) in &decl_fields {
                let finfo_opt = if let Some(&(i, fexpr)) = provided_map.get(dfname.as_str()) {
                    let mut finfo = self.with_child(i, |cx| cx.verify_value(f, fexpr, dfty, st));
                    if let (Type::Slice(ref elem), ExprKind::Str(lit)) = (dfty, &fexpr.kind) {
                        if **elem == Type::U8 {
                            finfo.ty = Some(Type::Slice(Box::new(Type::U8)));
                            finfo.slice_len = Some(LinExpr::constant(lit.len() as i128));
                            finfo.is_view = true;
                        }
                    }
                    let dfty = if infer_tuple {
                        finfo.ty.as_ref().unwrap_or(dfty)
                    } else {
                        dfty
                    };
                    self.check_flow(f, st, dfty, &finfo, fexpr, &fexpr.span);
                    self.consume_stored_linear(f, st, dfty, fexpr);
                    Some(finfo)
                } else if let Some(def_expr) = default_opt {
                    let finfo = self.default_field_value(
                        f,
                        st,
                        (sname, type_args, dfname),
                        dfty,
                        def_expr,
                        &expr.span,
                    );
                    Some(finfo)
                } else {
                    self.emit_fn_diag(
                        f,
                        "E_STRUCT_FIELDS",
                        &expr.span,
                        format!(
                            "struct '{}' missing required field '{}' (no default value)",
                            sname, dfname
                        ),
                        None,
                        format!(
                            "add `{}: <{}>` to `{}` literal or define a default in `struct {}`",
                            dfname,
                            dfty.display(),
                            sname,
                            sname
                        ),
                    );
                    None
                };
                if let Some(finfo) = finfo_opt {
                    if type_args.is_empty() {
                        if let Some(ref aty) = finfo.ty {
                            unify_expr_ty(dfty, aty, &mut inferred_map);
                        }
                    }
                    let dfty = if infer_tuple {
                        finfo.ty.as_ref().unwrap_or(dfty)
                    } else {
                        dfty
                    };
                    let source = provided_map
                        .get(dfname.as_str())
                        .map(|(_, e)| *e)
                        .or(default_opt.as_ref());
                    if let Some(range) = self.field_range(&f.crate_name, sname, dfname) {
                        let at = source.map_or(&expr.span, |e| &e.span);
                        self.check_range_assignment(f, st, &range, finfo.lin.as_ref(), at, source);
                    }
                    self.record_literal_field(st, dfname, dfty, source, &finfo, &mut field_ssas);
                    buf_origins.extend(finfo.buf_origins.iter().cloned());
                    if let Some(Expr {
                        kind: ExprKind::Var(bv),
                        ..
                    }) = source
                    {
                        if st.buf_caps.contains_key(bv) || st.freed_bufs.contains(bv) {
                            raw_fields.insert(dfname.clone(), bv.clone());
                        }
                    }
                    if finfo.is_freed_slice {
                        is_freed_slice = true;
                    }
                    match dfty {
                        Type::Slice(_)
                        | Type::Enum(_)
                        | Type::Array(_, _)
                        | Type::NamedArray(_, _)
                        | Type::TypeParam(_) => {
                            if finfo.is_view || !finfo.ro_struct_fields.is_empty() {
                                ro_struct_fields.insert(dfname.clone());
                            }
                            if finfo.is_stack_slice || !finfo.stack_struct_fields.is_empty() {
                                stack_struct_fields.insert(dfname.clone());
                            }
                        }
                        Type::Struct(sub_sname) => {
                            for sub_rel in &finfo.ro_struct_fields {
                                ro_struct_fields.insert(format!("{}.{}", dfname, sub_rel));
                            }
                            for sub_rel in &finfo.stack_struct_fields {
                                stack_struct_fields.insert(format!("{}.{}", dfname, sub_rel));
                            }
                            if finfo.is_view {
                                self.collect_all_struct_slice_fields_generic(
                                    sub_sname,
                                    &[],
                                    dfname,
                                    &mut ro_struct_fields,
                                );
                            }
                            if finfo.is_stack_slice {
                                self.collect_all_struct_slice_fields_generic(
                                    sub_sname,
                                    &[],
                                    dfname,
                                    &mut stack_struct_fields,
                                );
                            }
                        }
                        Type::Generic {
                            name: sub_sname,
                            args: sub_args,
                        } => {
                            if self.structs.contains_key(sub_sname) {
                                for sub_rel in &finfo.ro_struct_fields {
                                    ro_struct_fields.insert(format!("{}.{}", dfname, sub_rel));
                                }
                                for sub_rel in &finfo.stack_struct_fields {
                                    stack_struct_fields.insert(format!("{}.{}", dfname, sub_rel));
                                }
                                if finfo.is_view {
                                    self.collect_all_struct_slice_fields_generic(
                                        sub_sname,
                                        sub_args,
                                        dfname,
                                        &mut ro_struct_fields,
                                    );
                                }
                                if finfo.is_stack_slice {
                                    self.collect_all_struct_slice_fields_generic(
                                        sub_sname,
                                        sub_args,
                                        dfname,
                                        &mut stack_struct_fields,
                                    );
                                }
                            } else {
                                if finfo.is_view || !finfo.ro_struct_fields.is_empty() {
                                    ro_struct_fields.insert(dfname.clone());
                                }
                                if finfo.is_stack_slice || !finfo.stack_struct_fields.is_empty() {
                                    stack_struct_fields.insert(dfname.clone());
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
            let eff_ty = if !type_args.is_empty() {
                Type::Generic {
                    name: sname.to_string(),
                    args: type_args.to_vec(),
                }
            } else if let Some(decl) = self
                .types
                .struct_decl(&f.crate_name, sname)
                .filter(|d| !d.type_params.is_empty())
            {
                let args: Vec<Type> = decl
                    .type_params
                    .iter()
                    .map(|tp| {
                        inferred_map
                            .get(tp)
                            .cloned()
                            .unwrap_or(Type::TypeParam(tp.clone()))
                    })
                    .collect();
                Type::Generic {
                    name: sname.to_string(),
                    args,
                }
            } else {
                Type::Struct(sname.to_string())
            };
            if self.drop_info.needs_drop(&eff_ty) && self.drop_may_free(&eff_ty, 0) {
                self.absorb_into_droppable(f, st, fields);
                raw_fields.clear();
            } else {
                buf_origins.extend(raw_fields.values().cloned());
            }
            self.init_ghost_fields(f, st, sname, &mut field_ssas);
            let what = "this struct literal".to_string();
            let value = |_: &VerifyState, rel: &str| field_ssas.get(rel).map(LinExpr::var);
            self.prove_invariants(f, st, sname, &value, &what, &expr.span);
            ExprInfo {
                struct_field_ssas: field_ssas,
                buffer_fields: raw_fields,
                ty: Some(eff_ty),
                ro_struct_fields,
                buf_origins,
                is_freed_slice,
                stack_struct_fields,
                ..ExprInfo::none()
            }
        } else {
            for (i, (_, fe)) in fields.iter().enumerate() {
                let _ = self.with_child(i, |cx| cx.verify_expr_info(f, fe, st));
            }
            self.emit_fn_diag(
                f,
                "E_UNKNOWN_STRUCT",
                &expr.span,
                format!("unknown struct `{}`", sname),
                None,
                self.suggest_struct(
                    f,
                    sname,
                    format!("declare `struct {} {{ ... }}` at top level", sname),
                ),
            );
            ExprInfo::none()
        }
    }

    #[inline(never)]
    pub(crate) fn array_lit(
        &mut self,
        f: &FnDecl,
        st: &mut VerifyState,
        elems: &[Expr],
        span: &Span,
    ) -> ExprInfo {
        let mut infos = Vec::with_capacity(elems.len());
        let mut any_view = false;
        let mut any_stack = false;
        let mut any_freed = false;
        let mut buf_origins = BTreeSet::new();
        for (i, el) in elems.iter().enumerate() {
            let mut info = self.with_child(i, |cx| cx.verify_expr_info(f, el, st));
            if let ExprKind::Str(lit) = &el.kind {
                info.ty = Some(Type::Slice(Box::new(Type::U8)));
                info.slice_len = Some(LinExpr::constant(lit.len() as i128));
                info.is_view = true;
            }
            any_view |= info.is_view || !info.ro_struct_fields.is_empty();
            any_stack |= info.is_stack_slice || !info.stack_struct_fields.is_empty();
            any_freed |= info.is_freed_slice;
            buf_origins.extend(info.buf_origins.iter().cloned());
            infos.push(info);
        }
        let joined = join_element_types(elems.iter().zip(&infos).map(|(e, i)| (e, i.ty.clone())));
        let disjoint = joined.is_none() && infos.iter().all(|i| i.ty.is_some());
        if disjoint {
            let types: BTreeSet<String> = infos
                .iter()
                .filter_map(|i| Some(i.ty.as_ref()?.display()))
                .collect();
            self.type_mismatch(
                f,
                span,
                format!(
                    "array elements have no common type: `{}`",
                    types.into_iter().collect::<Vec<_>>().join("`, `")
                ),
            );
        }
        let elem_ty = joined
            .or_else(|| infos.iter().find_map(|i| i.ty.clone()))
            .unwrap_or(Type::I64);
        for (el, info) in elems.iter().zip(&infos).filter(|_| !disjoint) {
            self.check_element(f, st, &elem_ty, info, el);
        }
        ExprInfo {
            elements: Some(Rc::new(infos.iter().map(element_of).collect())),
            ty: Some(Type::Array(Box::new(elem_ty), elems.len())),
            is_view: any_view,
            buf_origins,
            is_freed_slice: any_freed,
            is_stack_slice: any_stack,
            ..ExprInfo::none()
        }
    }

    #[inline(never)]
    pub(crate) fn array_repeat(
        &mut self,
        f: &FnDecl,
        st: &mut VerifyState,
        val: &Expr,
        n: usize,
    ) -> ExprInfo {
        let mut val_info = self.with_child(0, |cx| cx.verify_expr_info(f, val, st));
        if let ExprKind::Str(lit) = &val.kind {
            val_info.ty = Some(Type::Slice(Box::new(Type::U8)));
            val_info.slice_len = Some(LinExpr::constant(lit.len() as i128));
            val_info.is_view = true;
        }
        let is_view = val_info.is_view || !val_info.ro_struct_fields.is_empty();
        let is_stack_slice = val_info.is_stack_slice || !val_info.stack_struct_fields.is_empty();
        let elements = repeated(&val_info, n);
        let elem_ty = val_info.ty.unwrap_or(Type::I64);
        ExprInfo {
            elements,
            ty: Some(Type::Array(Box::new(elem_ty), n)),
            is_view,
            buf_origins: val_info.buf_origins,
            is_freed_slice: val_info.is_freed_slice,
            is_stack_slice,
            ..ExprInfo::none()
        }
    }

    #[inline(never)]
    pub(crate) fn array_repeat_const(
        &mut self,
        f: &FnDecl,
        expr: &Expr,
        st: &mut VerifyState,
        val: &Expr,
        const_name: &str,
    ) -> ExprInfo {
        let mut val_info = self.with_child(0, |cx| cx.verify_expr_info(f, val, st));
        if let ExprKind::Str(lit) = &val.kind {
            val_info.ty = Some(Type::Slice(Box::new(Type::U8)));
            val_info.slice_len = Some(LinExpr::constant(lit.len() as i128));
            val_info.is_view = true;
        }
        let is_view = val_info.is_view || !val_info.ro_struct_fields.is_empty();
        let is_stack_slice = val_info.is_stack_slice || !val_info.stack_struct_fields.is_empty();
        let held = element_of(&val_info);
        let elem_ty = val_info.ty.unwrap_or(Type::I64);
        match self.const_value(&f.crate_name, const_name) {
            Some(ConstVal::Int(n)) if (0..=MAX_SLICE_LEN).contains(&n) => ExprInfo {
                elements: repeated_element(held, n as usize),
                ty: Some(Type::Array(Box::new(elem_ty), n as usize)),
                is_view,
                buf_origins: val_info.buf_origins,
                is_freed_slice: val_info.is_freed_slice,
                is_stack_slice,
                ..ExprInfo::none()
            },
            Some(ConstVal::Int(n)) => {
                self.emit_fn_diag(
                    f,
                    "E_UNRESOLVED_CONST",
                    &expr.span,
                    format!(
                        "array repeat length const `{}` = {} must be in [0, {}]",
                        const_name, n, MAX_SLICE_LEN
                    ),
                    Some(format!("0 <= {} <= {}", const_name, MAX_SLICE_LEN)),
                    format!(
                        "set `const {}` to a non-negative integer <= {}",
                        const_name, MAX_SLICE_LEN
                    ),
                );
                ExprInfo::none()
            }
            _ => {
                self.emit_fn_diag(
                    f,
                    "E_UNRESOLVED_CONST",
                    &expr.span,
                    format!(
                        "unresolved constant `{}` in array repeat `[ {}; {} ]`",
                        const_name,
                        val.to_source(),
                        const_name
                    ),
                    None,
                    format!(
                        "define `const {}: i64 = <N>` before using it in array repeat",
                        const_name
                    ),
                );
                ExprInfo::none()
            }
        }
    }
}

fn unify_expr_ty(pat: &Type, actual: &Type, map: &mut HashMap<String, Type>) {
    match (pat, actual) {
        (Type::TypeParam(tp), _) => {
            map.entry(tp.clone()).or_insert_with(|| actual.clone());
        }
        (Type::Slice(a), Type::Slice(b))
        | (Type::Array(a, _), Type::Array(b, _))
        | (Type::NamedArray(a, _), Type::NamedArray(b, _)) => unify_expr_ty(a, b, map),
        (
            Type::Generic {
                name: pa,
                args: pargs,
            },
            Type::Generic {
                name: aa,
                args: aargs,
            },
        ) if pa == aa && pargs.len() == aargs.len() => {
            for (p, a) in pargs.iter().zip(aargs.iter()) {
                unify_expr_ty(p, a, map);
            }
        }
        _ => {}
    }
}
