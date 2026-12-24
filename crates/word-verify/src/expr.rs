use std::collections::{BTreeMap, BTreeSet, HashMap};
use word_ast::ast::*;
use word_smt::{Formula, LinExpr};
use crate::typecheck::known_type;
use crate::old::{bind_old, rewrite_old};
use crate::cap::fn_canonical_key;
use crate::state::{ConstVal, ExprInfo, ResourceStatus, VerifyState};
use crate::summary::{
    enum_may_contain_slice, field_path, field_root, paths_overlap, place_root_var,
};
use crate::{Verifier, MAX_SLICE_LEN};

impl<'a> Verifier<'a> {
    pub(crate) fn verify_expr(&mut self, f: &FnDecl, expr: &Expr, st: &mut VerifyState) -> Option<LinExpr> {
        self.verify_expr_info(f, expr, st).lin
    }

    /// Evaluates a boolean expression: (holds when it is true, holds when it is false).
    pub(crate) fn eval_condition(&mut self, f: &FnDecl, cond: &Expr, st: &mut VerifyState) -> Option<(Formula, Formula)> {
        let info = self.verify_expr_info(f, cond, st);
        self.require_bool(f, &info, cond);
        match info.lin {
            Some(lin) if info.ty == Some(Type::Bool) => Some(st.bool_meaning(&lin)),
            _ => self.bool_meaning_of(cond, st, &HashMap::new()),
        }
    }

    pub(crate) fn verify_expr_info(&mut self, f: &FnDecl, expr: &Expr, st: &mut VerifyState) -> ExprInfo {
        let mut info = self.verify_expr_kind(f, expr, st);
        if info.ty.as_ref().is_some_and(Type::is_float) {
            info.lin = None;
        }
        // Every `bool` value is a named 0/1 variable, so contracts can tell it from an integer.
        if info.ty == Some(Type::Bool) && info.lin.as_ref().is_none_or(|l| l.as_const().is_some()) {
            let value = info.lin.as_ref().and_then(LinExpr::as_const);
            let meaning = value.map(|c| st.bool_meaning(&LinExpr::constant(c)));
            let lin = self.fresh_bool(st, meaning);
            if let Some(c) = value {
                st.path_conds.push(Formula::eq(lin.clone(), LinExpr::constant(c)));
            }
            info.lin = Some(lin);
        }
        info
    }

    fn verify_expr_kind(&mut self, f: &FnDecl, expr: &Expr, st: &mut VerifyState) -> ExprInfo {
        match &expr.kind {
            ExprKind::Float(_) => ExprInfo::with_ty(Type::F64),
            ExprKind::Cast(inner, to) => self.verify_cast(f, st, inner, to, expr),
            ExprKind::Int(n) => ExprInfo::with_lin(LinExpr::constant(*n as i128), Type::I64),
            ExprKind::Bool(b) => ExprInfo::with_lin(LinExpr::constant(if *b { 1 } else { 0 }), Type::Bool),
            ExprKind::Str(_) => ExprInfo {
                is_view: true,
                ..ExprInfo::none()
            },
            ExprKind::Unit => ExprInfo::with_ty(Type::Unit),
            ExprKind::NewResource { name, state } => {
                if is_builtin_os_resource(name) || name == crate::thread::THREAD {
                    self.emit_fn_diag(
                        f,
                        "E_HANDLE_FORGERY",
                        &expr.span,
                        format!(
                            "cannot forge built-in OS handle `{}@{}` with `new`",
                            name, state
                        ),
                        Some(format!("{} acquired from OS intrinsic", name)),
                        None,
                        "acquire OS handles via `fs.open`, `net.tcp_listen`, `net.tcp_accept`, or `net.tcp_connect`".to_string(),
                    );
                }
                ExprInfo::with_ty(Type::Resource {
                    name: name.clone(),
                    state: state.clone(),
                })
            }
            ExprKind::EnumVariant { enum_name, variant, payload, type_args } => {
                if let Some(vdecl) = self.enums.get(enum_name).and_then(|m| m.get(variant)).cloned() {
                    let enum_decl_tps: Vec<String> = self
                        .types
                        .enum_decl(&f.crate_name, enum_name)
                        .map(|d| d.type_params.clone())
                        .unwrap_or_default();
                    let ret_enum_ty = |targs: &[Type]| -> Type {
                        if !targs.is_empty() {
                            Type::Generic {
                                name: enum_name.clone(),
                                args: targs.to_vec(),
                            }
                        } else {
                            Type::Enum(enum_name.clone())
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
                            let mut pinfo = self.verify_value(f, pexpr, &pty, st);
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
                                type_args.clone()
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
                                    None,
                                    "construct payload enum before freeing the backing buffer".to_string(),
                                );
                            }
                            if pty.is_linear() {
                                if let ExprKind::Var(vname) = &pexpr.kind {
                                    if let Some((rname, own, status)) = st.linear_state.get(vname).cloned() {
                                        if own == Ownership::View {
                                            self.emit_fn_diag(
                                                f,
                                                "E_VIEW_MOVE",
                                                &pexpr.span,
                                                format!("cannot move `view` linear value '{}' into `{}::{}`", vname, enum_name, variant),
                                                Some(format!("own {}", vname)),
                                                None,
                                                format!("pass an `own` value to `{}::{}`", enum_name, variant),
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
                            let resolved = if matches!(pty, Type::TypeParam(_)) { pinfo.ty.clone().unwrap_or(pty.clone()) } else { pty.clone() };
                            let value = if self.is_comparable_payload(&resolved) {
                                let handle = st.fresh("en");
                                st.path_conds.push(Formula::eq(LinExpr::var(&handle), disc));
                                if let Some(ref lin) = pinfo.lin {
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
                                None,
                                format!("construct `{}::{}(<{}>)` with a payload", enum_name, variant, pty.display()),
                            );
                            return ExprInfo::with_lin(
                                LinExpr::constant(vdecl.discriminant as i128),
                                ret_enum_ty(type_args),
                            );
                        }
                    } else {
                        if let Some(pexpr) = payload {
                            let _ = self.verify_expr_info(f, pexpr, st);
                            self.emit_fn_diag(
                                f,
                                "E_TYPE_MISMATCH",
                                &pexpr.span,
                                format!(
                                    "unit enum variant `{}::{}` does not take a payload",
                                    enum_name, variant
                                ),
                                None,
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
                    let _ = self.verify_expr_info(f, pexpr, st);
                }
                self.emit_fn_diag(
                    f,
                    "E_UNKNOWN_VARIANT",
                    &expr.span,
                    format!("unknown enum variant `{}::{}`", enum_name, variant),
                    None,
                    None,
                    format!("check declared variants of enum `{}`", enum_name),
                );
                ExprInfo::none()
            }
            ExprKind::StructLit { name: sname, fields, type_args } => {
                if let Some(decl_fields) = self.struct_fields_substituted(sname, type_args) {
                    let mut provided_map: HashMap<&str, &Expr> = HashMap::new();
                    for (fname, fexpr) in fields {
                        if provided_map.insert(fname.as_str(), fexpr).is_some() {
                            self.emit_fn_diag(
                                f,
                                "E_STRUCT_FIELDS",
                                &fexpr.span,
                                format!("duplicate field `{}` in struct literal `{}`", fname, sname),
                                None,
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
                                None,
                                format!("remove `{}` or check fields declared on `struct {}`", fname, sname),
                            );
                        }
                    }

                    let mut ro_struct_fields = BTreeSet::new();
                    let mut stack_struct_fields = BTreeSet::new();
                    let mut buf_origins = BTreeSet::new();
                    let mut is_freed_slice = false;
                    let mut field_ssas = BTreeMap::new();
                    let mut inferred_map: HashMap<String, Type> = HashMap::new();
                    for (dfname, dfty, default_opt) in &decl_fields {
                        let finfo_opt = if let Some(&fexpr) = provided_map.get(dfname.as_str()) {
                            let mut finfo = self.verify_value(f, fexpr, dfty, st);
                            if let (Type::Slice(ref elem), ExprKind::Str(lit)) = (dfty, &fexpr.kind) {
                                if **elem == Type::U8 {
                                    finfo.ty = Some(Type::Slice(Box::new(Type::U8)));
                                    finfo.slice_len = Some(LinExpr::constant(lit.len() as i128));
                                    finfo.is_view = true;
                                }
                            }
                            self.check_flow(f, st, dfty, &finfo, fexpr, &fexpr.span);
                            self.consume_stored_linear(f, st, dfty, fexpr);
                            Some(finfo)
                        } else if let Some(def_expr) = default_opt {
                            let mut finfo = self.verify_value(f, def_expr, dfty, st);
                            if let (Type::Slice(ref elem), ExprKind::Str(lit)) = (dfty, &def_expr.kind) {
                                if **elem == Type::U8 {
                                    finfo.ty = Some(Type::Slice(Box::new(Type::U8)));
                                    finfo.slice_len = Some(LinExpr::constant(lit.len() as i128));
                                    finfo.is_view = true;
                                }
                            }
                            self.check_flow(f, st, dfty, &finfo, def_expr, &expr.span);
                            Some(finfo)
                        } else {
                            self.emit_fn_diag(
                                f,
                                "E_STRUCT_FIELDS",
                                &expr.span,
                                format!("struct '{}' missing required field '{}' (no default value)", sname, dfname),
                                None,
                                None,
                                format!("add `{}: <{}>` to `{}` literal or define a default in `struct {}`", dfname, dfty.display(), sname, sname),
                            );
                            None
                        };
                        if let Some(finfo) = finfo_opt {
                            if type_args.is_empty() {
                                if let Some(ref aty) = finfo.ty {
                                    unify_expr_ty(dfty, aty, &mut inferred_map);
                                }
                            }
                            let source = provided_map.get(dfname.as_str()).copied().or(default_opt.as_ref());
                            self.record_literal_field(st, dfname, dfty, source, &finfo, &mut field_ssas);
                            buf_origins.extend(finfo.buf_origins.iter().cloned());
                            if let Some(Expr { kind: ExprKind::Var(bv), .. }) = source {
                                if st.buf_caps.contains_key(bv) || st.freed_bufs.contains(bv) {
                                    buf_origins.insert(bv.clone());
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
                                Type::Generic { name: sub_sname, args: sub_args } => {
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
                            name: sname.clone(),
                            args: type_args.clone(),
                        }
                    } else if let Some(decl) = self.types.struct_decl(&f.crate_name, sname).filter(|d| !d.type_params.is_empty()) {
                        let args: Vec<Type> = decl
                            .type_params
                            .iter()
                            .map(|tp| inferred_map.get(tp).cloned().unwrap_or(Type::TypeParam(tp.clone())))
                            .collect();
                        Type::Generic {
                            name: sname.clone(),
                            args,
                        }
                    } else {
                        Type::Struct(sname.clone())
                    };
                    if self.drop_info.needs_drop(&eff_ty) && self.drop_may_free(&eff_ty, 0) {
                        self.absorb_into_droppable(f, st, fields);
                    }
                    let what = "this struct literal".to_string();
                    let value = |_: &VerifyState, rel: &str| field_ssas.get(rel).map(LinExpr::var);
                    self.prove_invariants(f, st, sname, &value, &what, &expr.span);
                    ExprInfo {
                        struct_field_ssas: field_ssas,
                        ty: Some(eff_ty),
                        ro_struct_fields,
                        buf_origins,
                        is_freed_slice,
                        stack_struct_fields,
                        ..ExprInfo::none()
                    }
                } else {
                    for (_, fe) in fields {
                        let _ = self.verify_expr_info(f, fe, st);
                    }
                    self.emit_fn_diag(
                        f,
                        "E_UNKNOWN_STRUCT",
                        &expr.span,
                        format!("unknown struct `{}`", sname),
                        None,
                        None,
                        format!("declare `struct {} {{ ... }}` at top level", sname),
                    );
                    ExprInfo::none()
                }
            }
            ExprKind::FieldAccess(base, field) => {
                // Fast & exact path for variable/nested field chains: `s.len`, `a.b.c`, `pkt.buf.len`
                if let Some(full_path) = field_path(expr) {
                    if let Some(root) = field_root(expr) {
                        if let Some((_, _, ResourceStatus::Consumed(line))) = st.linear_state.get(root) {
                            self.emit_fn_diag(
                                f,
                                "E_USE_AFTER_CONSUME",
                                &expr.span,
                                format!("use-after-consume: resource '{}' was already consumed at line {}", root, line),
                                Some(format!("{} live", root)),
                                None,
                                format!("do not reference '{}' after consuming/moving it", root),
                            );
                        }
                    }
                    let root_is_view = field_root(expr)
                        .and_then(|r| st.var_ownership.get(r))
                        .map(|o| *o == Ownership::View)
                        .unwrap_or(false)
                        || st.view_fields.contains(&full_path);
                    let fty = self.resolve_ssa_key_type(st, &full_path);
                    match fty {
                        Some(Type::Slice(elem)) => {
                            let len_key = format!("{}.len", full_path);
                            let buf_origins = st
                                .slice_buf_origin
                                .get(&full_path)
                                .cloned()
                                .unwrap_or_default();
                            let is_freed_slice = st.is_slice_freed(&full_path);
                            return ExprInfo {
                                lin: None,
                                ty: Some(Type::Slice(elem)),
                                slice_len: Some(LinExpr::var(st.current_ssa(&len_key))),
                                is_view: root_is_view,
                                buf_origins,
                                is_freed_slice,
                                is_stack_slice: st.stack_slices.contains(&full_path),
                                ..ExprInfo::none()
                            };
                        }
                        Some(Type::Struct(sname)) => {
                            let mut ro_struct_fields = st.collect_struct_ro_fields(&full_path);
                            if root_is_view {
                                self.collect_all_struct_slice_fields_generic(
                                    &sname,
                                    &[],
                                    "",
                                    &mut ro_struct_fields,
                                );
                            }
                            let (buf_origins, is_freed_slice) =
                                st.collect_struct_buf_origins(&full_path);
                            let stack_struct_fields = st.collect_struct_stack_fields(&full_path);
                            return ExprInfo {
                                lin: Some(LinExpr::var(st.current_ssa(&full_path))),
                                ty: Some(Type::Struct(sname)),
                                is_view: root_is_view,
                                ro_struct_fields,
                                buf_origins,
                                is_freed_slice,
                                stack_struct_fields,
                                ..ExprInfo::none()
                            };
                        }
                        Some(Type::Generic { name: sname, args }) if self.structs.contains_key(&sname) => {
                            let mut ro_struct_fields = st.collect_struct_ro_fields(&full_path);
                            if root_is_view {
                                self.collect_all_struct_slice_fields_generic(
                                    &sname,
                                    &args,
                                    "",
                                    &mut ro_struct_fields,
                                );
                            }
                            let (buf_origins, is_freed_slice) =
                                st.collect_struct_buf_origins(&full_path);
                            let stack_struct_fields = st.collect_struct_stack_fields(&full_path);
                            return ExprInfo {
                                lin: Some(LinExpr::var(st.current_ssa(&full_path))),
                                ty: Some(Type::Generic { name: sname, args }),
                                is_view: root_is_view,
                                ro_struct_fields,
                                buf_origins,
                                is_freed_slice,
                                stack_struct_fields,
                                ..ExprInfo::none()
                            };
                        }
                        Some(ty @ (Type::Enum(_) | Type::Generic { .. } | Type::Array(_, _) | Type::NamedArray(_, _) | Type::TypeParam(_))) => {
                            let buf_origins = st
                                .slice_buf_origin
                                .get(&full_path)
                                .cloned()
                                .unwrap_or_default();
                            let is_freed_slice = st.is_slice_freed(&full_path);
                            return ExprInfo {
                                lin: Some(LinExpr::var(st.current_ssa(&full_path))),
                                ty: Some(ty),
                                is_view: root_is_view,
                                buf_origins,
                                is_freed_slice,
                                is_stack_slice: st.stack_slices.contains(&full_path),
                                ..ExprInfo::none()
                            };
                        }
                        Some(ty) => {
                            return ExprInfo {
                                lin: Some(LinExpr::var(st.current_ssa(&full_path))),
                                ty: Some(ty),
                                is_view: root_is_view,
                                ..ExprInfo::none()
                            };
                        }
                        None => {
                            self.unknown_field(f, expr, field);
                            return ExprInfo {
                                lin: Some(LinExpr::var(st.current_ssa(&full_path))),
                                ty: Some(Type::I64),
                                is_view: root_is_view,
                                ..ExprInfo::none()
                            };
                        }
                    }
                }
                let base_info = self.verify_expr_info(f, base, st);
                if field == "len" {
                    if let Some(Type::Slice(_)) = base_info.ty {
                        if let Some(slen) = base_info.slice_len {
                            return ExprInfo::with_lin(slen, Type::I64);
                        }
                        let tmp = st.fresh("slice_len");
                        st.assume_slice_len_range(&tmp);
                        return ExprInfo::with_lin(LinExpr::var(tmp), Type::I64);
                    }
                }
                let base_struct = match &base_info.ty {
                    Some(Type::Struct(sname)) => Some((sname.as_str(), &[][..])),
                    Some(Type::Generic { name: sname, args }) if self.structs.contains_key(sname) => {
                        Some((sname.as_str(), args.as_slice()))
                    }
                    _ => None,
                };
                if let Some((sname, sargs)) = base_struct {
                    if let Some(decl_fields) = self.struct_fields_substituted(sname, sargs) {
                        if let Some((_, fty, _)) = decl_fields.iter().find(|(n, _, _)| n == field) {
                            if let Type::Slice(_) = fty {
                                let len_rel = format!("{}.len", field);
                                let slen = if let Some(lssa) = base_info.struct_field_ssas.get(&len_rel) {
                                    LinExpr::var(lssa)
                                } else {
                                    let ltmp = st.fresh("field_slice_len");
                                    st.assume_slice_len_range(&ltmp);
                                    LinExpr::var(ltmp)
                                };
                                return ExprInfo {
                                    lin: None,
                                    ty: Some(fty.clone()),
                                    slice_len: Some(slen),
                                    is_view: base_info.is_view
                                        || base_info.ro_struct_fields.contains(field),
                                    buf_origins: base_info.buf_origins,
                                    is_freed_slice: base_info.is_freed_slice,
                                    is_stack_slice: base_info.is_stack_slice
                                        || base_info.stack_struct_fields.contains(field),
                                    ..ExprInfo::none()
                                };
                            }
                            let sub_struct = match fty {
                                Type::Struct(sub) => Some((sub.as_str(), &[][..])),
                                Type::Generic { name: sub, args: sub_args } if self.structs.contains_key(sub) => {
                                    Some((sub.as_str(), sub_args.as_slice()))
                                }
                                _ => None,
                            };
                            if let Some((sub_sname, sub_args)) = sub_struct {
                                let dot = format!("{}.", field);
                                let mut sub_ro = BTreeSet::new();
                                for r in &base_info.ro_struct_fields {
                                    if let Some(rest) = r.strip_prefix(&dot) {
                                        sub_ro.insert(rest.to_string());
                                    }
                                }
                                let mut sub_stack = BTreeSet::new();
                                for r in &base_info.stack_struct_fields {
                                    if let Some(rest) = r.strip_prefix(&dot) {
                                        sub_stack.insert(rest.to_string());
                                    }
                                }
                                if base_info.is_view {
                                    self.collect_all_struct_slice_fields_generic(
                                        sub_sname,
                                        sub_args,
                                        "",
                                        &mut sub_ro,
                                    );
                                }
                                if base_info.is_stack_slice {
                                    self.collect_all_struct_slice_fields_generic(
                                        sub_sname,
                                        sub_args,
                                        "",
                                        &mut sub_stack,
                                    );
                                }
                                let mut sub_ssas = BTreeMap::new();
                                for (k, v) in &base_info.struct_field_ssas {
                                    if let Some(rest) = k.strip_prefix(&dot) {
                                        sub_ssas.insert(rest.to_string(), v.clone());
                                    }
                                }
                                return ExprInfo {
                                    ty: Some(fty.clone()),
                                    is_view: base_info.is_view,
                                    ro_struct_fields: sub_ro,
                                    struct_field_ssas: sub_ssas,
                                    buf_origins: base_info.buf_origins,
                                    is_freed_slice: base_info.is_freed_slice,
                                    stack_struct_fields: sub_stack,
                                    ..ExprInfo::none()
                                };
                            }
                            let field_is_view =
                                base_info.is_view || base_info.ro_struct_fields.contains(field);
                            let field_is_stack =
                                base_info.is_stack_slice || base_info.stack_struct_fields.contains(field);
                            let carries_taint = matches!(
                                fty,
                                Type::Enum(_)
                                    | Type::Generic { .. }
                                    | Type::Array(_, _)
                                    | Type::NamedArray(_, _)
                                    | Type::TypeParam(_)
                            );
                            if let Some(fssa) = base_info.struct_field_ssas.get(field) {
                                return ExprInfo {
                                    lin: Some(LinExpr::var(fssa)),
                                    ty: Some(fty.clone()),
                                    is_view: field_is_view && carries_taint,
                                    buf_origins: if carries_taint { base_info.buf_origins } else { BTreeSet::new() },
                                    is_freed_slice: carries_taint && base_info.is_freed_slice,
                                    is_stack_slice: field_is_stack && carries_taint,
                                    ..ExprInfo::none()
                                };
                            }
                            let tmp = st.fresh("field");
                            self.assume_range_for_type(st, fty, &tmp);
                            return ExprInfo {
                                lin: Some(LinExpr::var(tmp)),
                                ty: Some(fty.clone()),
                                is_view: field_is_view && carries_taint,
                                buf_origins: if carries_taint { base_info.buf_origins } else { BTreeSet::new() },
                                is_freed_slice: carries_taint && base_info.is_freed_slice,
                                is_stack_slice: field_is_stack && carries_taint,
                                ..ExprInfo::none()
                            };
                        }
                    }
                }
                self.unknown_field(f, expr, field);
                let tmp = st.fresh("field");
                st.assume_i64_range(&tmp);
                ExprInfo::with_lin(LinExpr::var(tmp), Type::I64)
            }
            ExprKind::Var(name) => {
                if let Some((_, _, ResourceStatus::Consumed(line))) = st.linear_state.get(name) {
                    self.emit_fn_diag(
                        f,
                        "E_USE_AFTER_CONSUME",
                        &expr.span,
                        format!("use-after-consume: resource '{}' was already consumed at line {}", name, line),
                        Some(format!("{} live", name)),
                        None,
                        format!("do not reference '{}' after consuming/moving it", name),
                    );
                }
                if let Some(vty) = st.var_types.get(name).cloned() {
                    let is_view = st.var_ownership.get(name) == Some(&Ownership::View);
                    if let Type::Slice(_) = vty {
                        let len_key = format!("{}.len", name);
                        let buf_origins = st
                            .slice_buf_origin
                            .get(name)
                            .cloned()
                            .unwrap_or_default();
                        let is_freed_slice = st.is_slice_freed(name);
                        return ExprInfo {
                            lin: Some(LinExpr::var(st.current_ssa(name))),
                            ty: Some(vty),
                            slice_len: Some(LinExpr::var(st.current_ssa(&len_key))),
                            is_view,
                            buf_origins,
                            is_freed_slice,
                            is_stack_slice: st.stack_slices.contains(name),
                            ..ExprInfo::none()
                        };
                    }
                    if let Type::Struct(ref sname) = vty {
                        let mut ro_struct_fields = st.collect_struct_ro_fields(name);
                        if is_view {
                            self.collect_all_struct_slice_fields_generic(
                                sname,
                                &[],
                                "",
                                &mut ro_struct_fields,
                            );
                        }
                        let (buf_origins, is_freed_slice) = st.collect_struct_buf_origins(name);
                        let stack_struct_fields = st.collect_struct_stack_fields(name);
                        return ExprInfo {
                            lin: Some(LinExpr::var(st.current_ssa(name))),
                            ty: Some(vty),
                            is_view,
                            ro_struct_fields,
                            buf_origins,
                            is_freed_slice,
                            stack_struct_fields,
                            ..ExprInfo::none()
                        };
                    }
                    if let Type::Generic { name: ref sname, args: ref sargs } = vty {
                        if self.structs.contains_key(sname) {
                            let mut ro_struct_fields = st.collect_struct_ro_fields(name);
                            if is_view {
                                self.collect_all_struct_slice_fields_generic(
                                    sname,
                                    sargs,
                                    "",
                                    &mut ro_struct_fields,
                                );
                            }
                            let (buf_origins, is_freed_slice) = st.collect_struct_buf_origins(name);
                            let stack_struct_fields = st.collect_struct_stack_fields(name);
                            return ExprInfo {
                                lin: Some(LinExpr::var(st.current_ssa(name))),
                                ty: Some(vty),
                                is_view,
                                ro_struct_fields,
                                buf_origins,
                                is_freed_slice,
                                stack_struct_fields,
                                ..ExprInfo::none()
                            };
                        }
                    }
                    if matches!(
                        vty,
                        Type::Enum(_)
                            | Type::Generic { .. }
                            | Type::Array(_, _)
                            | Type::NamedArray(_, _)
                            | Type::TypeParam(_)
                    ) {
                        let buf_origins = st
                            .slice_buf_origin
                            .get(name)
                            .cloned()
                            .unwrap_or_default();
                        let is_freed_slice = st.is_slice_freed(name);
                        return ExprInfo {
                            lin: Some(LinExpr::var(st.current_ssa(name))),
                            ty: Some(vty),
                            is_view: is_view || st.ro_enum_vars.contains(name),
                            buf_origins,
                            is_freed_slice,
                            is_stack_slice: st.stack_slices.contains(name),
                            ..ExprInfo::none()
                        };
                    }
                    return ExprInfo {
                        lin: Some(LinExpr::var(st.current_ssa(name))),
                        ty: Some(vty),
                        is_view,
                        ..ExprInfo::none()
                    };
                }
                // Check evaluated top-level constants!
                if let Some(&cval) = self.const_env.get(name) {
                    let cty = self.const_types.get(name).cloned().unwrap_or(Type::I64);
                    let n = match cval {
                        ConstVal::Int(v) => v,
                        ConstVal::Bool(b) => if b { 1 } else { 0 },
                        ConstVal::Float(_) => return ExprInfo::with_ty(cty),
                    };
                    return ExprInfo::with_lin(LinExpr::constant(n), cty);
                }
                ExprInfo::with_lin(LinExpr::var(st.current_ssa(name)), Type::I64)
            }
            ExprKind::UnOp(UnOp::Neg, inner) => {
                let info = self.verify_expr_info(f, inner, st);
                if info.ty.as_ref().is_some_and(Type::is_float) {
                    return ExprInfo { lin: None, ..info };
                }
                self.require_numeric(f, &info, inner);
                let ty = info.ty.filter(|t| t.is_integer() && *t != Type::U8).unwrap_or(Type::I64);
                let Some(inner_e) = info.lin else {
                    return ExprInfo::none();
                };
                let neg = inner_e.checked_scale(-1);
                let checked = self.check_int_overflow(f, st, &ty, neg, expr);
                ExprInfo {
                    lin: checked,
                    ty: Some(ty),
                    ..ExprInfo::none()
                }
            }
            ExprKind::UnOp(UnOp::Not, inner) => {
                let meaning = self.eval_condition(f, inner, st).map(|(yes, no)| (no, yes));
                let lin = self.fresh_bool(st, meaning);
                ExprInfo::with_lin(lin, Type::Bool)
            }
            ExprKind::BinOp(BinOp::And, _, _) | ExprKind::BinOp(BinOp::Or, _, _) => {
                let mut cur = expr;
                let mut steps: Vec<(bool, Span, &Expr)> = Vec::new();
                while let ExprKind::BinOp(op @ (BinOp::And | BinOp::Or), l, r) = &cur.kind {
                    steps.push((*op == BinOp::And, cur.span, r.as_ref()));
                    cur = l;
                }
                let mut left = self.eval_condition(f, cur, st);
                for (is_and, step_span, r) in steps.into_iter().rev() {
                    let mut rhs_st = st.clone();
                    if let Some((yes, no)) = &left {
                        rhs_st.path_conds.push(if is_and { yes.clone() } else { no.clone() });
                    }
                    let mark = rhs_st.path_conds.len();
                    let right = self.eval_condition(f, r, &mut rhs_st);
                    if let (Some((ly, ln)), true) = (&left, crate::stmt::has_call(r)) {
                        let skipped = if is_and { ln.clone() } else { ly.clone() };
                        let facts = Formula::And(rhs_st.path_conds[mark..].to_vec());
                        st.path_conds.push(Formula::Or(vec![skipped, facts]));
                    }
                    left = left.zip(right).map(|((ly, ln), (ry, rn))| {
                        if crate::prove::same_formula(&ly, &ry) && crate::prove::same_formula(&ln, &rn) {
                            (ly, ln)
                        } else if is_and {
                            let failed = Formula::And(vec![ly.clone(), rn]);
                            (Formula::And(vec![ly, ry]), Formula::Or(vec![ln, failed]))
                        } else {
                            let passed = Formula::And(vec![ln.clone(), ry]);
                            (Formula::Or(vec![ly, passed]), Formula::And(vec![ln, rn]))
                        }
                    });
                    for (k, (_, _, pre_s)) in &st.linear_state {
                        if let Some((_, _, post_s)) = rhs_st.linear_state.get(k) {
                            if !pre_s.same_state(post_s) {
                                self.emit_fn_diag(
                                    f,
                                    "E_LINEAR_BRANCH_DIVERGE",
                                    &step_span,
                                    format!("linear resource '{}' conditionally mutated/consumed on RHS of short-circuit boolean operator", k),
                                    Some(format!("linear state agreement for {}", k)),
                                    None,
                                    format!("avoid consuming/transitioning '{}' inside `&&`/`||` RHS", k),
                                );
                            }
                        }
                    }
                    let mut mutated_keys = Vec::new();
                    for (k, v) in &rhs_st.ssa_map {
                        if st.ssa_map.get(k) != Some(v) {
                            mutated_keys.push(k.clone());
                        }
                    }
                    st.ssa_counter = st.ssa_counter.max(rhs_st.ssa_counter);
                    for k in mutated_keys {
                        let hv = st.fresh(&k);
                        st.bind_ssa(k.clone(), hv.clone());
                        self.assume_range_for_ssa_key(st, &k, &hv);
                    }
                    for fb in &rhs_st.freed_bufs {
                        if st.var_types.contains_key(fb) || st.buf_caps.contains_key(fb) {
                            st.mark_buf_freed(fb);
                        }
                    }
                    st.proven_obligations += rhs_st.proven_obligations - st.proven_obligations;
                    st.eliminated_bounds_checks += rhs_st.eliminated_bounds_checks - st.eliminated_bounds_checks;
                    st.eliminated_div_checks += rhs_st.eliminated_div_checks - st.eliminated_div_checks;
                }
                let lin = self.fresh_bool(st, left);
                ExprInfo::with_lin(lin, Type::Bool)
            }
            ExprKind::BinOp(op, l, r) => self.verify_binop_chain(f, st, *op, expr, l, r),
            ExprKind::ArrayLit(elems) => {
                let mut elem_ty = Type::I64;
                let mut any_view = false;
                let mut any_stack = false;
                let mut any_freed = false;
                let mut buf_origins = BTreeSet::new();
                for (i, el) in elems.iter().enumerate() {
                    let mut info = self.verify_expr_info(f, el, st);
                    if let ExprKind::Str(lit) = &el.kind {
                        info.ty = Some(Type::Slice(Box::new(Type::U8)));
                        info.slice_len = Some(LinExpr::constant(lit.len() as i128));
                        info.is_view = true;
                    }
                    any_view |= info.is_view || !info.ro_struct_fields.is_empty();
                    any_stack |= info.is_stack_slice || !info.stack_struct_fields.is_empty();
                    any_freed |= info.is_freed_slice;
                    buf_origins.extend(info.buf_origins.iter().cloned());
                    if i == 0 {
                        if let Some(t) = info.ty {
                            elem_ty = t;
                        }
                    } else {
                        self.check_flow(f, st, &elem_ty, &info, el, &el.span);
                    }
                }
                ExprInfo {
                    ty: Some(Type::Array(Box::new(elem_ty), elems.len())),
                    is_view: any_view,
                    buf_origins,
                    is_freed_slice: any_freed,
                    is_stack_slice: any_stack,
                    ..ExprInfo::none()
                }
            }
            ExprKind::ArrayRepeat(val, n) => {
                let mut val_info = self.verify_expr_info(f, val, st);
                if let ExprKind::Str(lit) = &val.kind {
                    val_info.ty = Some(Type::Slice(Box::new(Type::U8)));
                    val_info.slice_len = Some(LinExpr::constant(lit.len() as i128));
                    val_info.is_view = true;
                }
                let is_view = val_info.is_view || !val_info.ro_struct_fields.is_empty();
                let is_stack_slice = val_info.is_stack_slice || !val_info.stack_struct_fields.is_empty();
                let elem_ty = val_info.ty.unwrap_or(Type::I64);
                ExprInfo {
                    ty: Some(Type::Array(Box::new(elem_ty), *n)),
                    is_view,
                    buf_origins: val_info.buf_origins,
                    is_freed_slice: val_info.is_freed_slice,
                    is_stack_slice,
                    ..ExprInfo::none()
                }
            }
            ExprKind::ArrayRepeatConst(val, const_name) => {
                let mut val_info = self.verify_expr_info(f, val, st);
                if let ExprKind::Str(lit) = &val.kind {
                    val_info.ty = Some(Type::Slice(Box::new(Type::U8)));
                    val_info.slice_len = Some(LinExpr::constant(lit.len() as i128));
                    val_info.is_view = true;
                }
                let is_view = val_info.is_view || !val_info.ro_struct_fields.is_empty();
                let is_stack_slice = val_info.is_stack_slice || !val_info.stack_struct_fields.is_empty();
                let elem_ty = val_info.ty.unwrap_or(Type::I64);
                match self.const_env.get(const_name) {
                    Some(ConstVal::Int(n)) if *n >= 0 && *n <= MAX_SLICE_LEN => ExprInfo {
                        ty: Some(Type::Array(Box::new(elem_ty), *n as usize)),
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
                            format!("array repeat length const `{}` = {} must be in [0, {}]", const_name, n, MAX_SLICE_LEN),
                            Some(format!("0 <= {} <= {}", const_name, MAX_SLICE_LEN)),
                            None,
                            format!("set `const {}` to a non-negative integer <= {}", const_name, MAX_SLICE_LEN),
                        );
                        ExprInfo::none()
                    }
                    _ => {
                        self.emit_fn_diag(
                            f,
                            "E_UNRESOLVED_CONST",
                            &expr.span,
                            format!("unresolved constant `{}` in array repeat `[ {}; {} ]`", const_name, val.to_source(), const_name),
                            None,
                            None,
                            format!("define `const {}: i64 = <N>` before using it in array repeat", const_name),
                        );
                        ExprInfo::none()
                    }
                }
            }
            ExprKind::Index(arr_expr, idx_expr) => {
                let arr_info = self.verify_expr_info(f, arr_expr, st);
                let idx_info = self.verify_expr_info(f, idx_expr, st);
                self.require_numeric(f, &idx_info, idx_expr);
                match arr_info.ty.clone() {
                    Some(Type::Array(elem_ty, n)) => {
                        if let Some(idx_e) = idx_info.lin {
                            let bounds_goal = Formula::And(vec![
                                Formula::ge(idx_e.clone(), LinExpr::constant(0)),
                                Formula::lt(idx_e, LinExpr::constant(n as i128)),
                            ]);
                            if self.check_obligation(
                                f,
                                st,
                                &bounds_goal,
                                "E_BOUNDS_UNPROVEN",
                                &format!("array index `{}[{}]` out-of-bounds (len = {})", arr_expr.to_source(), idx_expr.to_source(), n),
                                Some(format!("0 <= {} < {}", idx_expr.to_source(), n)),
                                &expr.span,
                                &format!("add `req {} >= 0 && {} < {}` or loop invariant", idx_expr.to_source(), idx_expr.to_source(), n),
                            ) {
                                st.eliminated_bounds_checks += 1;
                            }
                        } else {
                            self.emit_fn_diag(
                                f,
                                "E_BOUNDS_UNPROVEN",
                                &expr.span,
                                format!("non-linear array index `{}` cannot be proven in [0, {})", idx_expr.to_source(), n),
                                Some(format!("0 <= {} < {}", idx_expr.to_source(), n)),
                                None,
                                "mask or guard index with a decidable linear bound".to_string(),
                            );
                        }
                        self.load_element_info(&arr_info, *elem_ty, st, "elem")
                    }
                    Some(Type::Slice(elem_ty)) => {
                        if arr_info.is_freed_slice {
                            self.emit_fn_diag(
                                f,
                                "E_USE_AFTER_FREE",
                                &expr.span,
                                format!(
                                    "use-after-free: slice `{}` derives from a buffer freed via `mem.free`",
                                    arr_expr.to_source()
                                ),
                                Some(format!("backing buffer of `{}` live", arr_expr.to_source())),
                                None,
                                format!("do not index `{}` after freeing its backing buffer", arr_expr.to_source()),
                            );
                        }
                        if let (Some(idx_e), Some(slen)) = (idx_info.lin, arr_info.slice_len.clone()) {
                            let bounds_goal = Formula::And(vec![
                                Formula::ge(idx_e.clone(), LinExpr::constant(0)),
                                Formula::lt(idx_e, slen),
                            ]);
                            if self.check_obligation(
                                f,
                                st,
                                &bounds_goal,
                                "E_SLICE_BOUNDS",
                                &format!("slice index `{}[{}]` out of bounds (must prove `0 <= idx && idx < {}.len`)", arr_expr.to_source(), idx_expr.to_source(), arr_expr.to_source()),
                                Some(format!("0 <= {} && {} < {}.len", idx_expr.to_source(), idx_expr.to_source(), arr_expr.to_source())),
                                &expr.span,
                                &format!("guard `if {0} >= 0 && {0} < {1}.len` or iterate with `for {0} in 0..{1}.len`", idx_expr.to_source(), arr_expr.to_source()),
                            ) {
                                st.eliminated_bounds_checks += 1;
                            }
                        } else {
                            self.emit_fn_diag(
                                f,
                                "E_SLICE_BOUNDS",
                                &expr.span,
                                format!("non-linear slice index `{}` cannot be proven in [0, {}.len)", idx_expr.to_source(), arr_expr.to_source()),
                                Some(format!("0 <= {} && {} < {}.len", idx_expr.to_source(), idx_expr.to_source(), arr_expr.to_source())),
                                None,
                                format!("guard index with `0 <= idx && idx < {}.len`", arr_expr.to_source()),
                            );
                        }
                        self.load_element_info(&arr_info, *elem_ty, st, "slice_elem")
                    }
                    _ => {
                        self.type_mismatch(f, &expr.span, format!("`{}` cannot be indexed", arr_expr.to_source()));
                        let elem = st.fresh("elem");
                        st.assume_i64_range(&elem);
                        ExprInfo::with_lin(LinExpr::var(elem), Type::I64)
                    }
                }
            }
            ExprKind::Call { callee, args, type_args } => {
                match callee.as_str() {
                    "thread.spawn" => return self.verify_spawn(f, expr, args, st),
                    "thread.join" => return self.verify_join(f, expr, args, st),
                    _ => {}
                }
                let mut expected: Vec<Type> = match self
                    .resolve_callee_sig(f, callee)
                    .or_else(|| self.iface_method_sig_for_fn(f, callee, type_args))
                {
                    Some(sig) => sig
                        .params
                        .iter()
                        .map(|p| self.resolve_type(&p.ty, &sig.name, &sig.crate_name, &p.span))
                        .collect(),
                    None => Vec::new(),
                };
                if callee == "mem.put" && type_args.len() == 1 {
                    let ty = self.resolve_type(&type_args[0], &f.name, &f.crate_name, &expr.span);
                    expected = vec![Type::I64, Type::I64, ty];
                }
                let mut arg_infos = Vec::with_capacity(args.len());
                for (i, a) in args.iter().enumerate() {
                    arg_infos.push(match expected.get(i) {
                        Some(ty) => self.verify_value(f, a, ty, st),
                        None => self.verify_expr_info(f, a, st),
                    });
                }
                let arg_lins: Vec<Option<LinExpr>> = arg_infos.iter().map(|i| i.lin.clone()).collect();

                if callee.contains('.') && !callee.starts_with("slice.") && callee != "mem.put" {
                    for (info, a) in arg_infos.iter().zip(args) {
                        if info.ty.as_ref().is_some_and(Type::is_float) {
                            self.type_mismatch(f, &a.span, format!("`{}` does not accept the float `{}`", callee, a.to_source()));
                        }
                    }
                }

                if matches!(callee.as_str(), "wrapping_add" | "wrapping_sub" | "wrapping_mul" | "min" | "max" | "sat_sub")
                    && args.len() == 2
                    && self.resolve_callee_sig(f, callee).is_none()
                {
                    for (info, a) in arg_infos.iter().zip(args) {
                        if info.ty.as_ref().is_some_and(Type::is_float) {
                            self.type_mismatch(f, &a.span, format!("`{}` does not accept the float `{}`", callee, a.to_source()));
                        }
                    }
                    let ty = self.common_int_type(f, (&arg_infos[0], &args[0]), (&arg_infos[1], &args[1]), &expr.span);
                    let r = st.fresh(match callee.as_str() {
                        "min" => "min",
                        "max" => "max",
                        "sat_sub" => "satsub",
                        _ => "wrap",
                    });
                    self.assume_range_for_type(st, &ty, &r);
                    let result = LinExpr::var(&r);
                    if let (Some(a), Some(b)) = (&arg_lins[0], &arg_lins[1]) {
                        let pick = |first: Formula, x: &LinExpr, second: Formula, y: &LinExpr| {
                            Formula::Or(vec![
                                Formula::And(vec![first, Formula::eq(result.clone(), x.clone())]),
                                Formula::And(vec![second, Formula::eq(result.clone(), y.clone())]),
                            ])
                        };
                        match callee.as_str() {
                            "min" => st.path_conds.push(pick(
                                Formula::le(a.clone(), b.clone()),
                                a,
                                Formula::gt(a.clone(), b.clone()),
                                b,
                            )),
                            "max" => st.path_conds.push(pick(
                                Formula::ge(a.clone(), b.clone()),
                                a,
                                Formula::lt(a.clone(), b.clone()),
                                b,
                            )),
                            "sat_sub" => {
                                if let Some(diff) = a.checked_sub(b) {
                                    let max = ty.int_bounds().map_or(i64::MAX as i128, |(_, hi)| hi);
                                    let no_ovf = Formula::Or(vec![
                                        Formula::lt(a.clone(), b.clone()),
                                        Formula::le(diff.clone(), LinExpr::constant(max)),
                                    ]);
                                    self.check_obligation(
                                        f,
                                        st,
                                        &no_ovf,
                                        "E_INT_OVERFLOW",
                                        &format!("`{}` overflow possible in `sat_sub({}, {})`", ty.display(), args[0].to_source(), args[1].to_source()),
                                        Some(format!("{} < {} || {} - {} <= {}", args[0].to_source(), args[1].to_source(), args[0].to_source(), args[1].to_source(), max)),
                                        &expr.span,
                                        "ensure second argument to `sat_sub` is non-negative (`req b >= 0`)",
                                    );
                                    st.path_conds.push(pick(
                                        Formula::ge(a.clone(), b.clone()),
                                        &diff,
                                        Formula::lt(a.clone(), b.clone()),
                                        &LinExpr::constant(0),
                                    ));
                                }
                            }
                            _ => {}
                        }
                    }
                    return ExprInfo::with_lin(result, ty);
                }
                if callee == "io.print_i64" {
                    for (info, a) in arg_infos.iter().zip(args) {
                        if known_type(info, a).is_some_and(|t| matches!(t, Type::Slice(_) | Type::Struct(_))) {
                            self.type_mismatch(f, &a.span, format!("`{}` is not a number", a.to_source()));
                        }
                    }
                }
                if callee == "str.ptr" || callee == "str.len" {
                    if callee == "str.len" {
                        if let Some(Expr { kind: ExprKind::Str(s), .. }) = args.first() {
                            return ExprInfo::with_lin(LinExpr::constant(s.len() as i128), Type::I64);
                        }
                    }
                    let r = st.fresh("str");
                    st.assume_i64_range(&r);
                    return ExprInfo::with_lin(LinExpr::var(r), Type::I64);
                }

                // =========================================================================
                // WORD v2.0 First-Class Verified Zero-Copy Slice Intrinsics (ZERO raw_mem!)
                // =========================================================================
                if callee.starts_with("slice.") {
                    return self.verify_slice_intrinsic(f, callee, args, &arg_infos, &arg_lins, &expr.span, st);
                }

                if callee.contains('.') && self.resolve_callee_sig(f, callee).is_none() {
                    self.check_target(f, callee, &expr.span);
                    if let Some(info) =
                        self.verify_sys_intrinsic(f, expr, callee, type_args, args, &arg_infos, &arg_lins, st)
                    {
                        return info;
                    }
                }

                if callee == "io.println"
                    || callee == "io.print"
                    || callee == "io.write_str"
                    || callee == "io.write_slice"
                    || callee == "io.write"
                    || callee == "io.print_i64"
                {
                    self.require_effect(f, "io", callee, &expr.span);
                    if callee == "io.write_slice" {
                        if args.len() != 2 {
                            self.emit_fn_diag(
                                f,
                                "E_ARITY_MISMATCH",
                                &expr.span,
                                format!("`io.write_slice` expects 2 args (fd, slice), got {}", args.len()),
                                None,
                                None,
                                "call `io.write_slice(fd, s)` with an fd and a `Slice<u8>`".to_string(),
                            );
                        } else {
                            if arg_infos[1].is_freed_slice {
                                self.emit_fn_diag(
                                    f,
                                    "E_USE_AFTER_FREE",
                                    &args[1].span,
                                    format!(
                                        "use-after-free: slice `{}` passed to `io.write_slice` derives from a freed buffer",
                                        args[1].to_source()
                                    ),
                                    Some(format!("backing buffer of `{}` live", args[1].to_source())),
                                    None,
                                    "call `io.write_slice` before freeing the backing buffer".to_string(),
                                );
                            }
                            if !matches!(arg_infos[1].ty, Some(Type::Slice(_)))
                                && !matches!(args[1].kind, ExprKind::Str(_))
                            {
                                self.emit_fn_diag(
                                    f,
                                    "E_TYPE_MISMATCH",
                                    &args[1].span,
                                    "`io.write_slice` second argument must be a `Slice<u8>`".to_string(),
                                    None,
                                    None,
                                    "pass a `Slice<u8>` (e.g. `slice.from_str(...)` or `slice.from_buf(...)`)".to_string(),
                                );
                            }
                        }
                    }
                    let r = st.fresh("io");
                    st.assume_i64_range(&r);
                    return ExprInfo::with_lin(LinExpr::var(r), Type::I64);
                }
                if callee == "clock.now_ns" {
                    self.require_effect(f, "clock", callee, &expr.span);
                    let r = st.fresh("ns");
                    st.assume_i64_range(&r);
                    st.path_conds.push(Formula::ge(LinExpr::var(&r), LinExpr::constant(0)));
                    return ExprInfo::with_lin(LinExpr::var(r), Type::I64);
                }
                if callee.starts_with("mem.") {
                    if callee == "mem.alloc" && args.len() == 1 {
                        self.require_effect(f, "mem", callee, &expr.span);
                        if let Some(ref cap) = arg_lins[0] {
                            let cap_goal = Formula::And(vec![
                                Formula::gt(cap.clone(), LinExpr::constant(0)),
                                Formula::le(cap.clone(), LinExpr::constant(MAX_SLICE_LEN)),
                            ]);
                            self.check_obligation(
                                f,
                                st,
                                &cap_goal,
                                "E_MEM_BOUNDS_UNPROVEN",
                                &format!("`mem.alloc({})` capacity must be proven in (0, 268435456]", args[0].to_source()),
                                Some(format!("0 < {} <= 268435456", args[0].to_source())),
                                &expr.span,
                                "pass a statically bounded positive allocation size",
                            );
                        } else {
                            self.emit_fn_diag(
                                f,
                                "E_MEM_BOUNDS_UNPROVEN",
                                &expr.span,
                                format!("non-linear `mem.alloc({})` capacity cannot be proven positive/bounded", args[0].to_source()),
                                Some(format!("0 < {} <= 268435456", args[0].to_source())),
                                None,
                                "pass a linear statically bounded allocation size".to_string(),
                            );
                        }
                    } else if callee == "mem.free" {
                        self.require_effect(f, "mem", callee, &expr.span);
                        if !self.frees_owned_buffer(args, &arg_lins, &expr.span, st) {
                            self.require_effect(f, "raw_mem", "mem.free of an untracked pointer or size", &expr.span);
                        }
                        if args.len() != 2 {
                            self.emit_fn_diag(
                                f,
                                "E_ARITY_MISMATCH",
                                &expr.span,
                                format!("`mem.free` expects 2 args (ptr, size), got {}", args.len()),
                                None,
                                None,
                                "call `mem.free(ptr, size)` with size > 0".to_string(),
                            );
                        } else {
                            if let Some(ref sz) = arg_lins[1] {
                                let goal = Formula::gt(sz.clone(), LinExpr::constant(0));
                                self.check_obligation(
                                    f,
                                    st,
                                    &goal,
                                    "E_MEM_BOUNDS_UNPROVEN",
                                    &format!("`mem.free` size `{}` must be proven > 0", args[1].to_source()),
                                    Some(format!("{} > 0", args[1].to_source())),
                                    &expr.span,
                                    &format!("prove `{} > 0` before calling `mem.free`", args[1].to_source()),
                                );
                            } else {
                                self.emit_fn_diag(
                                    f,
                                    "E_MEM_BOUNDS_UNPROVEN",
                                    &expr.span,
                                    format!("non-linear `mem.free` size `{}` cannot be proven > 0", args[1].to_source()),
                                    Some(format!("{} > 0", args[1].to_source())),
                                    None,
                                    "pass a proven positive linear size to `mem.free`".to_string(),
                                );
                            }
                            if let ExprKind::Var(ptr_var) = &args[0].kind {
                                if st.freed_bufs.contains(ptr_var) {
                                    self.emit_fn_diag(
                                        f,
                                        "E_USE_AFTER_FREE",
                                        &expr.span,
                                        format!(
                                            "double-free / use-after-free: buffer `{}` was already freed (or possibly freed in an earlier branch/iteration)",
                                            ptr_var
                                        ),
                                        Some(format!("`{}` live before mem.free", ptr_var)),
                                        None,
                                        format!("free `{}` at most once and outside repeating loops", ptr_var),
                                    );
                                }
                                // Invalidate tracked buffer capacity AND every derived slice!
                                let aliases: Vec<String> = st
                                    .slice_buf_origin
                                    .get(ptr_var)
                                    .map(|s| s.iter().cloned().collect())
                                    .unwrap_or_default();
                                for orig in aliases {
                                    st.mark_buf_freed(&orig);
                                }
                                st.mark_buf_freed(ptr_var);
                            }
                        }
                    } else if matches!(callee.as_str(), "mem.load_u8" | "mem.store_u8" | "mem.load_i64" | "mem.store_i64" | "mem.load_u64" | "mem.store_u64") {
                        let expected_arity = if callee.starts_with("mem.store_") { 3 } else { 2 };
                        if args.len() != expected_arity {
                            self.emit_fn_diag(
                                f,
                                "E_ARITY_MISMATCH",
                                &expr.span,
                                format!("`{}` expects {} arguments, got {}", callee, expected_arity, args.len()),
                                None,
                                None,
                                format!("pass {} arguments to `{}`", expected_arity, callee),
                            );
                        }
                        if args.len() >= 2 {
                            let width: i128 = if callee.ends_with("64") { 8 } else { 1 };
                            if let ExprKind::Var(bname) = &args[0].kind {
                                if st.freed_bufs.contains(bname) {
                                    self.emit_fn_diag(
                                        f,
                                        "E_USE_AFTER_FREE",
                                        &expr.span,
                                        format!(
                                            "use-after-free: buffer `{}` was freed (or possibly freed along a branch/loop) before `{}`",
                                            bname, callee
                                        ),
                                        Some(format!("`{}` live before {}", bname, callee)),
                                        None,
                                        format!("access `{}` before calling `mem.free({}, ...)`", bname, bname),
                                    );
                                }
                            }
                            let tracked_cap = if let ExprKind::Var(bname) = &args[0].kind {
                                st.buf_caps.get(bname).cloned().filter(|_| !self.untracked.contains(&expr.span))
                            } else {
                                None
                            };
                            if tracked_cap.is_some() {
                                self.require_effect(f, "mem", callee, &expr.span);
                            } else {
                                self.require_effect(f, "raw_mem", callee, &expr.span);
                            }
                            if let Some(ref off) = arg_lins[1] {
                                let (goal, cap_desc) = if let Some(cap) = tracked_cap {
                                    if let Some(end_off) = off.checked_add(&LinExpr::constant(width)) {
                                        (
                                            Formula::And(vec![
                                                Formula::ge(off.clone(), LinExpr::constant(0)),
                                                Formula::le(end_off, cap),
                                            ]),
                                            format!("0 <= {} && {} + {} <= cap({})", args[1].to_source(), args[1].to_source(), width, args[0].to_source()),
                                        )
                                    } else {
                                        (Formula::Unknown("i128 overflow in memory offset".to_string()), format!("0 <= {}", args[1].to_source()))
                                    }
                                } else {
                                    (Formula::ge(off.clone(), LinExpr::constant(0)), format!("{} >= 0", args[1].to_source()))
                                };
                                if self.check_obligation(
                                    f,
                                    st,
                                    &goal,
                                    "E_MEM_BOUNDS_UNPROVEN",
                                    &format!("memory access `{}` offset `{}` out of bounds", callee, args[1].to_source()),
                                    Some(cap_desc),
                                    &expr.span,
                                    "prove `0 <= offset` (and `< capacity` for allocated buffers) via `req`/`inv`/`if`",
                                ) {
                                    st.eliminated_bounds_checks += 1;
                                }
                            } else {
                                self.emit_fn_diag(
                                    f,
                                    "E_MEM_BOUNDS_UNPROVEN",
                                    &expr.span,
                                    format!("non-linear memory offset `{}` in `{}` cannot be proven non-negative/in-bounds", args[1].to_source(), callee),
                                    Some(format!("{} >= 0", args[1].to_source())),
                                    None,
                                    "guard memory offset with linear bounds".to_string(),
                                );
                            }
                        } else {
                            self.require_effect(f, "raw_mem", callee, &expr.span);
                        }
                        let stored = match callee.as_str() {
                            "mem.store_i64" => Some(Type::I64),
                            "mem.store_u64" => Some(Type::U64),
                            _ => None,
                        };
                        if let (Some(ty), Some(info), Some(a)) = (stored, arg_infos.get(2), args.get(2)) {
                            if info.ty.as_ref().is_some_and(|t| t.is_float() || (ty == Type::I64 && *t != Type::I64)) {
                                self.check_flow(f, st, &ty, info, a, &a.span);
                            }
                        }
                        if callee == "mem.store_u8" && args.len() >= 3 {
                            self.check_u8_narrowing(f, st, &arg_infos[2], &args[2], &args[2].span);
                        }
                    } else {
                        self.require_effect(f, "mem", callee, &expr.span);
                    }
                    let r = st.fresh("mem");
                    st.assume_i64_range(&r);
                    if callee == "mem.alloc" {
                        st.path_conds.push(Formula::ge(LinExpr::var(&r), LinExpr::constant(1)));
                    }
                    if callee == "mem.load_u8" {
                        st.assume_u8_range(&r);
                        return ExprInfo::with_lin(LinExpr::var(r), Type::U8);
                    }
                    return ExprInfo::with_lin(LinExpr::var(r), Type::I64);
                }
                // =========================================================================
                // WORD v2.1 Verified POSIX `fs.*` and `net.*` Intrinsics (ZERO raw_mem!)
                // =========================================================================
                if callee.starts_with("fs.") {
                    self.require_effect(f, "fs", callee, &expr.span);
                    match callee.as_str() {
                        "fs.open" => {
                            if args.len() != 3 {
                                self.emit_fn_diag(
                                    f,
                                    "E_ARITY_MISMATCH",
                                    &expr.span,
                                    format!("`fs.open` expects 3 args (path, flags, mode), got {}", args.len()),
                                    None,
                                    None,
                                    "call `fs.open(path, flags, mode)` with a `Slice<u8>` path".to_string(),
                                );
                            } else {
                                if arg_infos[0].is_freed_slice {
                                    self.emit_fn_diag(
                                        f,
                                        "E_USE_AFTER_FREE",
                                        &args[0].span,
                                        format!("use-after-free: path slice `{}` passed to `fs.open` derives from a freed buffer", args[0].to_source()),
                                        Some(format!("backing buffer of `{}` live", args[0].to_source())),
                                        None,
                                        "call `fs.open` before freeing the backing buffer".to_string(),
                                    );
                                }
                                let is_u8_slice = matches!(&arg_infos[0].ty, Some(Type::Slice(elem)) if **elem == Type::U8)
                                    || matches!(args[0].kind, ExprKind::Str(_));
                                if !is_u8_slice {
                                    self.emit_fn_diag(
                                        f,
                                        "E_TYPE_MISMATCH",
                                        &args[0].span,
                                        "`fs.open` first argument `path` must be a `Slice<u8>` or string literal".to_string(),
                                        None,
                                        None,
                                        "pass a `Slice<u8>` (e.g. `slice.from_str(\"/tmp/a\")`) to `fs.open`".to_string(),
                                    );
                                }
                            }
                            let r = st.fresh("fs_open");
                            self.assume_enum_range(st, &r, "FileResult");
                            return ExprInfo::with_lin(LinExpr::var(r), Type::Enum("FileResult".to_string()));
                        }
                        "fs.read" => {
                            self.require_effect(f, "mem", callee, &expr.span);
                            let mut out_len: Option<LinExpr> = None;
                            if args.len() != 2 {
                                self.emit_fn_diag(
                                    f,
                                    "E_ARITY_MISMATCH",
                                    &expr.span,
                                    format!("`fs.read` expects 2 args (file, out), got {}", args.len()),
                                    None,
                                    None,
                                    "call `fs.read(file, out)` with a live `File@Open` and mutable `Slice<u8>`".to_string(),
                                );
                            } else {
                                self.check_os_handle_arg(f, st, &args[0], &arg_infos[0], &["File"], false, callee);
                                if arg_infos[1].is_freed_slice {
                                    self.emit_fn_diag(
                                        f,
                                        "E_USE_AFTER_FREE",
                                        &args[1].span,
                                        format!("use-after-free: output slice `{}` passed to `fs.read` derives from a freed buffer", args[1].to_source()),
                                        Some(format!("backing buffer of `{}` live", args[1].to_source())),
                                        None,
                                        "call `fs.read` before freeing the backing buffer".to_string(),
                                    );
                                }
                                if arg_infos[1].is_view || matches!(args[1].kind, ExprKind::Str(_)) {
                                    self.emit_fn_diag(
                                        f,
                                        "E_VIEW_MUTATE",
                                        &args[1].span,
                                        format!("cannot read into read-only `view` slice `{}` via `fs.read`", args[1].to_source()),
                                        Some(format!("mutable Slice<u8> for {}", args[1].to_source())),
                                        None,
                                        "pass a mutable `Slice<u8>` buffer (e.g. from `slice.from_buf` or `slice.from_array`) to `fs.read`".to_string(),
                                    );
                                }
                                let is_u8_slice = matches!(&arg_infos[1].ty, Some(Type::Slice(elem)) if **elem == Type::U8);
                                if !is_u8_slice && !matches!(args[1].kind, ExprKind::Str(_)) {
                                    self.emit_fn_diag(
                                        f,
                                        "E_TYPE_MISMATCH",
                                        &args[1].span,
                                        "`fs.read` second argument `out` must be a mutable `Slice<u8>`".to_string(),
                                        None,
                                        None,
                                        "pass a mutable `Slice<u8>` buffer to `fs.read`".to_string(),
                                    );
                                }
                                out_len = arg_infos[1].slice_len.clone();
                            }
                            let r = st.fresh("fs_read");
                            st.assume_i64_range(&r);
                            st.path_conds.push(Formula::ge(LinExpr::var(&r), LinExpr::constant(-4095)));
                            if let Some(olen) = out_len {
                                st.path_conds.push(Formula::le(LinExpr::var(&r), olen));
                            }
                            return ExprInfo::with_lin(LinExpr::var(r), Type::I64);
                        }
                        "fs.write" => {
                            let mut data_len: Option<LinExpr> = None;
                            if args.len() != 2 {
                                self.emit_fn_diag(
                                    f,
                                    "E_ARITY_MISMATCH",
                                    &expr.span,
                                    format!("`fs.write` expects 2 args (file, data), got {}", args.len()),
                                    None,
                                    None,
                                    "call `fs.write(file, data)` with a live `File@Open` and a `Slice<u8>`".to_string(),
                                );
                            } else {
                                self.check_os_handle_arg(f, st, &args[0], &arg_infos[0], &["File"], false, callee);
                                if arg_infos[1].is_freed_slice {
                                    self.emit_fn_diag(
                                        f,
                                        "E_USE_AFTER_FREE",
                                        &args[1].span,
                                        format!("use-after-free: data slice `{}` passed to `fs.write` derives from a freed buffer", args[1].to_source()),
                                        Some(format!("backing buffer of `{}` live", args[1].to_source())),
                                        None,
                                        "call `fs.write` before freeing the backing buffer".to_string(),
                                    );
                                }
                                if let ExprKind::Str(lit) = &args[1].kind {
                                    data_len = Some(LinExpr::constant(lit.len() as i128));
                                } else if matches!(&arg_infos[1].ty, Some(Type::Slice(elem)) if **elem == Type::U8) {
                                    data_len = arg_infos[1].slice_len.clone();
                                } else {
                                    self.emit_fn_diag(
                                        f,
                                        "E_TYPE_MISMATCH",
                                        &args[1].span,
                                        "`fs.write` second argument `data` must be a `Slice<u8>` or string literal".to_string(),
                                        None,
                                        None,
                                        "pass a `Slice<u8>` (e.g. `slice.from_str(...)` or `slice.from_buf(...)`) to `fs.write`".to_string(),
                                    );
                                }
                            }
                            let r = st.fresh("fs_write");
                            st.assume_i64_range(&r);
                            st.path_conds.push(Formula::ge(LinExpr::var(&r), LinExpr::constant(-4095)));
                            if let Some(dlen) = data_len {
                                st.path_conds.push(Formula::le(LinExpr::var(&r), dlen));
                            }
                            return ExprInfo::with_lin(LinExpr::var(r), Type::I64);
                        }
                        "fs.close" => {
                            if args.len() != 1 {
                                self.emit_fn_diag(
                                    f,
                                    "E_ARITY_MISMATCH",
                                    &expr.span,
                                    format!("`fs.close` expects 1 arg (file), got {}", args.len()),
                                    None,
                                    None,
                                    "call `fs.close(file)` with an owned `File@Open` handle".to_string(),
                                );
                            } else {
                                self.check_os_handle_arg(f, st, &args[0], &arg_infos[0], &["File"], true, callee);
                            }
                            let r = st.fresh("fs_close");
                            st.assume_i64_range(&r);
                            return ExprInfo::with_lin(LinExpr::var(r), Type::I64);
                        }
                        _ => {
                            self.emit_fn_diag(
                                f,
                                "E_UNKNOWN_FN",
                                &expr.span,
                                format!("unknown filesystem intrinsic `{}`", callee),
                                None,
                                None,
                                "use `fs.open`, `fs.read`, `fs.write`, or `fs.close`".to_string(),
                            );
                            return ExprInfo::none();
                        }
                    }
                }
                if callee.starts_with("net.") {
                    self.require_effect(f, "net", callee, &expr.span);
                    match callee.as_str() {
                        "net.tcp_listen" => {
                            if args.len() != 1 {
                                self.emit_fn_diag(
                                    f,
                                    "E_ARITY_MISMATCH",
                                    &expr.span,
                                    format!("`net.tcp_listen` expects 1 arg (port), got {}", args.len()),
                                    None,
                                    None,
                                    "call `net.tcp_listen(port)` with `0 <= port && port <= 65535`".to_string(),
                                );
                            } else if let Some(ref port_lin) = arg_lins[0] {
                                let port_goal = Formula::And(vec![
                                    Formula::ge(port_lin.clone(), LinExpr::constant(0)),
                                    Formula::le(port_lin.clone(), LinExpr::constant(65535)),
                                ]);
                                self.check_obligation(
                                    f,
                                    st,
                                    &port_goal,
                                    "E_PORT_RANGE",
                                    &format!("`net.tcp_listen({})` port out of valid range [0, 65535]", args[0].to_source()),
                                    Some(format!("0 <= {} && {} <= 65535", args[0].to_source(), args[0].to_source())),
                                    &args[0].span,
                                    &format!("prove `0 <= {0} && {0} <= 65535` via `req` or `if` before calling `net.tcp_listen`", args[0].to_source()),
                                );
                            } else {
                                self.emit_fn_diag(
                                    f,
                                    "E_PORT_RANGE",
                                    &args[0].span,
                                    format!("cannot prove non-linear port `{}` in [0, 65535] for `net.tcp_listen`", args[0].to_source()),
                                    Some(format!("0 <= {} && {} <= 65535", args[0].to_source(), args[0].to_source())),
                                    None,
                                    "pass a statically bounded port in [0, 65535]".to_string(),
                                );
                            }
                            let r = st.fresh("net_listen");
                            self.assume_enum_range(st, &r, "TcpListenerResult");
                            return ExprInfo::with_lin(LinExpr::var(r), Type::Enum("TcpListenerResult".to_string()));
                        }
                        "net.tcp_accept" => {
                            if args.len() != 1 {
                                self.emit_fn_diag(
                                    f,
                                    "E_ARITY_MISMATCH",
                                    &expr.span,
                                    format!("`net.tcp_accept` expects 1 arg (listener), got {}", args.len()),
                                    None,
                                    None,
                                    "call `net.tcp_accept(listener)` with a live `TcpListener@Open`".to_string(),
                                );
                            } else {
                                self.check_os_handle_arg(f, st, &args[0], &arg_infos[0], &["TcpListener"], false, callee);
                            }
                            let r = st.fresh("net_accept");
                            self.assume_enum_range(st, &r, "TcpStreamResult");
                            return ExprInfo::with_lin(LinExpr::var(r), Type::Enum("TcpStreamResult".to_string()));
                        }
                        "net.tcp_connect" => {
                            if args.len() != 2 {
                                self.emit_fn_diag(
                                    f,
                                    "E_ARITY_MISMATCH",
                                    &expr.span,
                                    format!("`net.tcp_connect` expects 2 args (ip_packed, port), got {}", args.len()),
                                    None,
                                    None,
                                    "call `net.tcp_connect(ip_packed, port)` with `1 <= port && port <= 65535`".to_string(),
                                );
                            } else if let Some(ref port_lin) = arg_lins[1] {
                                let port_goal = Formula::And(vec![
                                    Formula::ge(port_lin.clone(), LinExpr::constant(1)),
                                    Formula::le(port_lin.clone(), LinExpr::constant(65535)),
                                ]);
                                self.check_obligation(
                                    f,
                                    st,
                                    &port_goal,
                                    "E_PORT_RANGE",
                                    &format!("`net.tcp_connect(..., {})` port out of valid range [1, 65535]", args[1].to_source()),
                                    Some(format!("1 <= {} && {} <= 65535", args[1].to_source(), args[1].to_source())),
                                    &args[1].span,
                                    &format!("prove `1 <= {0} && {0} <= 65535` via `req` or `if` before calling `net.tcp_connect`", args[1].to_source()),
                                );
                            } else {
                                self.emit_fn_diag(
                                    f,
                                    "E_PORT_RANGE",
                                    &args[1].span,
                                    format!("cannot prove non-linear port `{}` in [1, 65535] for `net.tcp_connect`", args[1].to_source()),
                                    Some(format!("1 <= {} && {} <= 65535", args[1].to_source(), args[1].to_source())),
                                    None,
                                    "pass a statically bounded port in [1, 65535]".to_string(),
                                );
                            }
                            let r = st.fresh("net_connect");
                            self.assume_enum_range(st, &r, "TcpStreamResult");
                            return ExprInfo::with_lin(LinExpr::var(r), Type::Enum("TcpStreamResult".to_string()));
                        }
                        "net.send" => {
                            let mut data_len: Option<LinExpr> = None;
                            if args.len() != 2 {
                                self.emit_fn_diag(
                                    f,
                                    "E_ARITY_MISMATCH",
                                    &expr.span,
                                    format!("`net.send` expects 2 args (stream, data), got {}", args.len()),
                                    None,
                                    None,
                                    "call `net.send(stream, data)` with a live `TcpStream@Open` and `Slice<u8>`".to_string(),
                                );
                            } else {
                                self.check_os_handle_arg(f, st, &args[0], &arg_infos[0], &["TcpStream"], false, callee);
                                if arg_infos[1].is_freed_slice {
                                    self.emit_fn_diag(
                                        f,
                                        "E_USE_AFTER_FREE",
                                        &args[1].span,
                                        format!("use-after-free: data slice `{}` passed to `net.send` derives from a freed buffer", args[1].to_source()),
                                        Some(format!("backing buffer of `{}` live", args[1].to_source())),
                                        None,
                                        "call `net.send` before freeing the backing buffer".to_string(),
                                    );
                                }
                                if let ExprKind::Str(lit) = &args[1].kind {
                                    data_len = Some(LinExpr::constant(lit.len() as i128));
                                } else if matches!(&arg_infos[1].ty, Some(Type::Slice(elem)) if **elem == Type::U8) {
                                    data_len = arg_infos[1].slice_len.clone();
                                } else {
                                    self.emit_fn_diag(
                                        f,
                                        "E_TYPE_MISMATCH",
                                        &args[1].span,
                                        "`net.send` second argument `data` must be a `Slice<u8>` or string literal".to_string(),
                                        None,
                                        None,
                                        "pass a `Slice<u8>` to `net.send`".to_string(),
                                    );
                                }
                            }
                            let r = st.fresh("net_send");
                            st.assume_i64_range(&r);
                            st.path_conds.push(Formula::ge(LinExpr::var(&r), LinExpr::constant(-4095)));
                            if let Some(dlen) = data_len {
                                st.path_conds.push(Formula::le(LinExpr::var(&r), dlen));
                            }
                            return ExprInfo::with_lin(LinExpr::var(r), Type::I64);
                        }
                        "net.recv" => {
                            self.require_effect(f, "mem", callee, &expr.span);
                            let mut out_len: Option<LinExpr> = None;
                            if args.len() != 2 {
                                self.emit_fn_diag(
                                    f,
                                    "E_ARITY_MISMATCH",
                                    &expr.span,
                                    format!("`net.recv` expects 2 args (stream, out), got {}", args.len()),
                                    None,
                                    None,
                                    "call `net.recv(stream, out)` with a live `TcpStream@Open` and mutable `Slice<u8>`".to_string(),
                                );
                            } else {
                                self.check_os_handle_arg(f, st, &args[0], &arg_infos[0], &["TcpStream"], false, callee);
                                if arg_infos[1].is_freed_slice {
                                    self.emit_fn_diag(
                                        f,
                                        "E_USE_AFTER_FREE",
                                        &args[1].span,
                                        format!("use-after-free: output slice `{}` passed to `net.recv` derives from a freed buffer", args[1].to_source()),
                                        Some(format!("backing buffer of `{}` live", args[1].to_source())),
                                        None,
                                        "call `net.recv` before freeing the backing buffer".to_string(),
                                    );
                                }
                                if arg_infos[1].is_view || matches!(args[1].kind, ExprKind::Str(_)) {
                                    self.emit_fn_diag(
                                        f,
                                        "E_VIEW_MUTATE",
                                        &args[1].span,
                                        format!("cannot receive into read-only `view` slice `{}` via `net.recv`", args[1].to_source()),
                                        Some(format!("mutable Slice<u8> for {}", args[1].to_source())),
                                        None,
                                        "pass a mutable `Slice<u8>` buffer to `net.recv`".to_string(),
                                    );
                                }
                                let is_u8_slice = matches!(&arg_infos[1].ty, Some(Type::Slice(elem)) if **elem == Type::U8);
                                if !is_u8_slice && !matches!(args[1].kind, ExprKind::Str(_)) {
                                    self.emit_fn_diag(
                                        f,
                                        "E_TYPE_MISMATCH",
                                        &args[1].span,
                                        "`net.recv` second argument `out` must be a mutable `Slice<u8>`".to_string(),
                                        None,
                                        None,
                                        "pass a mutable `Slice<u8>` buffer to `net.recv`".to_string(),
                                    );
                                }
                                out_len = arg_infos[1].slice_len.clone();
                            }
                            let r = st.fresh("net_recv");
                            st.assume_i64_range(&r);
                            st.path_conds.push(Formula::ge(LinExpr::var(&r), LinExpr::constant(-4095)));
                            if let Some(olen) = out_len {
                                st.path_conds.push(Formula::le(LinExpr::var(&r), olen));
                            }
                            return ExprInfo::with_lin(LinExpr::var(r), Type::I64);
                        }
                        "net.close" => {
                            if args.len() != 1 {
                                self.emit_fn_diag(
                                    f,
                                    "E_ARITY_MISMATCH",
                                    &expr.span,
                                    format!("`net.close` expects 1 arg (handle), got {}", args.len()),
                                    None,
                                    None,
                                    "call `net.close(handle)` with an owned `TcpStream@Open` or `TcpListener@Open`".to_string(),
                                );
                            } else {
                                self.check_os_handle_arg(f, st, &args[0], &arg_infos[0], &["TcpStream", "TcpListener"], true, callee);
                            }
                            let r = st.fresh("net_close");
                            st.assume_i64_range(&r);
                            return ExprInfo::with_lin(LinExpr::var(r), Type::I64);
                        }
                        _ => {
                            self.emit_fn_diag(
                                f,
                                "E_UNKNOWN_FN",
                                &expr.span,
                                format!("unknown network intrinsic `{}`", callee),
                                None,
                                None,
                                "use `net.tcp_listen`, `net.tcp_accept`, `net.tcp_connect`, `net.send`, `net.recv`, or `net.close`".to_string(),
                            );
                            return ExprInfo::none();
                        }
                    }
                }
                if callee.starts_with("os.") {
                    self.require_effect(f, "os", callee, &expr.span);
                    if callee == "os.exec_sh" {
                        if args.len() != 1 {
                            self.emit_fn_diag(
                                f,
                                "E_ARITY_MISMATCH",
                                &expr.span,
                                format!("`os.exec_sh` expects 1 arg (cmd), got {}", args.len()),
                                None,
                                None,
                                "call `os.exec_sh(cmd)` with a `Slice<u8>` command (len <= 4096)".to_string(),
                            );
                        } else {
                            if arg_infos[0].is_freed_slice {
                                self.emit_fn_diag(
                                    f,
                                    "E_USE_AFTER_FREE",
                                    &args[0].span,
                                    format!("use-after-free: command slice `{}` passed to `os.exec_sh` derives from a freed buffer", args[0].to_source()),
                                    Some(format!("backing buffer of `{}` live", args[0].to_source())),
                                    None,
                                    "call `os.exec_sh` before freeing the backing buffer".to_string(),
                                );
                            }
                            let cmd_len = if let ExprKind::Str(lit) = &args[0].kind {
                                Some(LinExpr::constant(lit.len() as i128))
                            } else if matches!(&arg_infos[0].ty, Some(Type::Slice(elem)) if **elem == Type::U8) {
                                arg_infos[0].slice_len.clone()
                            } else {
                                self.emit_fn_diag(
                                    f,
                                    "E_TYPE_MISMATCH",
                                    &args[0].span,
                                    "`os.exec_sh` argument `cmd` must be a `Slice<u8>` or string literal".to_string(),
                                    None,
                                    None,
                                    "pass a `Slice<u8>` command (e.g. `slice.from_str(\"echo hi\")`) to `os.exec_sh`".to_string(),
                                );
                                None
                            };
                            if let Some(clen) = cmd_len {
                                let len_goal = Formula::le(clen, LinExpr::constant(4096));
                                self.check_obligation(
                                    f,
                                    st,
                                    &len_goal,
                                    "E_SLICE_BOUNDS",
                                    &format!("`os.exec_sh({})` command length must be proven <= 4096", args[0].to_source()),
                                    Some(format!("{}.len <= 4096", args[0].to_source())),
                                    &args[0].span,
                                    &format!("guard `if {}.len <= 4096` or add `req {}.len <= 4096` before `os.exec_sh`", args[0].to_source(), args[0].to_source()),
                                );
                            } else if matches!(&arg_infos[0].ty, Some(Type::Slice(elem)) if **elem == Type::U8) {
                                self.emit_fn_diag(
                                    f,
                                    "E_SLICE_BOUNDS",
                                    &args[0].span,
                                    format!("cannot prove `{}.len <= 4096` for `os.exec_sh`", args[0].to_source()),
                                    Some(format!("{}.len <= 4096", args[0].to_source())),
                                    None,
                                    "pass a `Slice<u8>` with statically bounded length <= 4096".to_string(),
                                );
                            }
                        }
                        let r = st.fresh("os_exec");
                        st.assume_i64_range(&r);
                        return ExprInfo::with_lin(LinExpr::var(r), Type::I64);
                    }
                    if callee == "os.argv" && args.len() == 1 {
                        if let (Some(ref idx), Some(ref argc_v)) = (&arg_lins[0], &st.argc_ssa) {
                            let goal = Formula::And(vec![
                                Formula::ge(idx.clone(), LinExpr::constant(0)),
                                Formula::lt(idx.clone(), LinExpr::var(argc_v)),
                            ]);
                            if self.check_obligation(
                                f,
                                st,
                                &goal,
                                "E_ARGV_BOUNDS",
                                &format!("`os.argv({})` index out of bounds (must prove `0 <= idx < os.argc()`)", args[0].to_source()),
                                Some(format!("0 <= {} < argc", args[0].to_source())),
                                &expr.span,
                                "guard `if idx >= 0 && idx < argc` before `os.argv(idx)`",
                            ) {
                                st.eliminated_bounds_checks += 1;
                            }
                        } else {
                            self.emit_fn_diag(
                                f,
                                "E_ARGV_BOUNDS",
                                &expr.span,
                                format!("`os.argv({})` requires binding `let argc = os.argc()` and proving `0 <= idx < argc`", args[0].to_source()),
                                Some(format!("0 <= {} < os.argc()", args[0].to_source())),
                                None,
                                "bind `let argc = os.argc()` and guard `if idx >= 0 && idx < argc` before calling `os.argv(idx)`".to_string(),
                            );
                        }
                    }
                    if callee == "os.argv" {
                        let len = st.fresh("argv.len");
                        st.assume_slice_len_range(&len);
                        return ExprInfo {
                            ty: Some(Type::Slice(Box::new(Type::U8))),
                            slice_len: Some(LinExpr::var(len)),
                            is_view: true,
                            ..ExprInfo::none()
                        };
                    }
                    let r = st.fresh("os");
                    st.assume_i64_range(&r);
                    if callee == "os.argc" {
                        st.path_conds.push(Formula::ge(LinExpr::var(&r), LinExpr::constant(0)));
                    }
                    return ExprInfo::with_lin(LinExpr::var(r), Type::I64);
                }
                if callee.starts_with("hw.") {
                    if !matches!(
                        self.target.as_str(),
                        "baremetal-x64" | "linux-x64" | "linux-arm64" | "android-arm64"
                    ) {
                        self.emit_fn_diag(
                            f,
                            "E_TARGET_UNSUPPORTED",
                            &expr.span,
                            format!("bare-metal hardware intrinsic `{}` is forbidden on target `{}`", callee, self.target),
                            Some(format!("target {} forbids hw.*", self.target)),
                            None,
                            "restrict `hw.*` calls to baremetal-x64/linux-x64/linux-arm64 targets".to_string(),
                        );
                    }
                    self.require_effect(f, "hw", callee, &expr.span);
                    let r = st.fresh("hw");
                    st.assume_i64_range(&r);
                    return ExprInfo::with_lin(LinExpr::var(r), Type::I64);
                }

                // Resolve user function callee (prefer same-crate match when unqualified)
                let resolved_sig = self
                    .resolve_callee_sig(f, callee)
                    .or_else(|| self.iface_method_sig_for_fn(f, callee, type_args));

                if let Some(sig) = resolved_sig {
                    let is_mono_pub_iface_dispatch = f.mono_origin.is_some()
                        && self.program.iface_impls.iter().any(|imp| {
                            imp.method_fns.iter().any(|(_, m)| m == &sig.name)
                                && self
                                    .find_iface_decl(&imp.iface_name)
                                    .is_some_and(|i| i.is_pub)
                        });
                    if !f.crate_name.is_empty()
                        && !sig.crate_name.is_empty()
                        && f.crate_name != sig.crate_name
                        && !sig.is_pub
                        && !is_mono_pub_iface_dispatch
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
                            None,
                            format!("mark `fn {}` in crate `{}` as `pub fn`", sig.name, sig.crate_name),
                        );
                    }

                    let callee_key = fn_canonical_key(&sig);
                    let required = self.required_from(f, &callee_key).unwrap_or_else(|| {
                        let declared = sig.effects.iter();
                        declared.filter(|e| !self.cap_policy.hides(&f.crate_name, &sig.crate_name, e)).cloned().collect()
                    });
                    for req_eff in &required {
                        if !f.effects.iter().any(|e| e == req_eff || (req_eff == "io" && e == "io.out")) {
                            self.emit_fn_diag(
                                f,
                                "E_EFFECT_DENIED",
                                &expr.span,
                                format!("capability violation: calling '{}' requires effect `{}` not declared in '{}'", callee, req_eff, f.name),
                                Some(format!("eff {{ {} }}", req_eff)),
                                None,
                                format!("declare `eff {{ {} }}` on `{}` or inject a pure handler", req_eff, f.name),
                            );
                        }
                        self.check_crate_cap_budget(f, req_eff, Some(callee), &expr.span);
                    }

                    if args.len() != sig.params.len() {
                        self.emit_fn_diag(
                            f,
                            "E_ARITY_MISMATCH",
                            &expr.span,
                            format!("'{}' expects {} args, got {}", callee, sig.params.len(), args.len()),
                            None,
                            None,
                            format!("pass {} arguments to '{}'", sig.params.len(), callee),
                        );
                        return ExprInfo::none();
                    }

                    let mut seen_struct_args: Vec<(String, bool)> = Vec::new();
                    let mut mutated_struct_args: Vec<(String, String, String, Vec<Type>, usize)> = Vec::new();
                    let mut mutated_container_args: Vec<(Option<String>, usize, Type, Span, bool)> = Vec::new();
                    let mut mutated_tp_args: Vec<(String, String)> = Vec::new();
                    let mut any_view_slice_arg = false;
                    let mut any_view_struct_arg = false;
                    let mut any_view_enum_arg = false;
                    let mut any_view_tp_arg = false;

                    let mut subst = HashMap::new();
                    let mut inout_args: Vec<(usize, Type)> = Vec::new();
                    let mut float_args: Vec<(String, String)> = Vec::new();
                    for (i, (param, arg)) in sig.params.iter().zip(args.iter()).enumerate() {
                        let p_ty = self.resolve_type(&param.ty, &sig.name, &sig.crate_name, &param.span);
                        if p_ty.is_float() {
                            if let Some(key) = self.float_term(arg, st, &HashMap::new()) {
                                float_args.push((param.name.clone(), key));
                            }
                        } else if let Some(ref le) = arg_lins[i] {
                            subst.insert(param.name.clone(), le.clone());
                        }
                        if param.ownership == Ownership::Inout {
                            let exact = arg_infos[i].ty.as_ref().is_some_and(|t| *t == p_ty);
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
                            inout_args.push((i, p_ty.clone()));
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
                                None,
                                format!("do not pass `{}` to `{}` after freeing its backing buffer", arg.to_source(), callee),
                            );
                        }
                        if param.ownership != Ownership::Inout {
                            self.check_flow(f, st, &p_ty, &arg_infos[i], arg, &arg.span);
                        }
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
                                any_view_slice_arg = true;
                            }
                            if param.ownership != Ownership::View && arg_is_view {
                                self.emit_fn_diag(
                                    f,
                                    "E_VIEW_MUTATE",
                                    &arg.span,
                                    format!("cannot pass read-only `view` slice `{}` into mutable parameter `{}` of `{}`", arg.to_source(), param.name, callee),
                                    Some(format!("view {}", arg.to_source())),
                                    None,
                                    format!("mark parameter `{}` in `{}` as `view Slice<{}>`", param.name, callee, p_elem.display()),
                                );
                            }
                            if let Some(slen) = arg_slen {
                                subst.insert(format!("{}.len", param.name), slen);
                            }
                            if param.ownership != Ownership::View {
                                let fp = field_path(arg);
                                let is_indexed = fp.is_none();
                                let key = fp.or_else(|| place_root_var(arg).map(str::to_string));
                                mutated_container_args.push((key, i, p_ty.clone(), arg.span, is_indexed));
                            }
                        }
                        if let Some((sname, sargs)) = match &p_ty {
                            Type::Struct(s) => Some((s.clone(), Vec::new())),
                            Type::Generic { name: s, args } if self.structs.contains_key(s) => {
                                Some((s.clone(), args.clone()))
                            }
                            _ => None,
                        } {
                            let is_mut_param = param.ownership != Ownership::View;
                            let arg_has_view = arg_infos[i].is_view || !arg_infos[i].ro_struct_fields.is_empty();
                            if arg_has_view {
                                any_view_struct_arg = true;
                            }
                            if is_mut_param && arg_has_view {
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
                                    None,
                                    format!("mark parameter `{}` in `{}` as `view`", param.name, callee),
                                );
                            }
                            if let Some(arg_path) = field_path(arg) {
                                let mut alias_conflict = false;
                                for (prev_path, prev_mut) in &seen_struct_args {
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
                                        format!("mutable struct alias conflict: `{}` aliases another argument passed to `{}`", arg_path, callee),
                                        Some(format!("no mutable aliasing of {}", arg_path)),
                                        None,
                                        format!("mark read-only struct parameters of `{}` as `view` or pass disjoint structs", callee),
                                    );
                                }
                                seen_struct_args.push((arg_path.clone(), is_mut_param));
                                if is_mut_param {
                                    mutated_struct_args.push((arg_path.clone(), param.name.clone(), sname.clone(), sargs.clone(), i));
                                }
                                self.bind_struct_arg_subst_generic(st, &arg_path, &param.name, &sname, &sargs, &mut subst, 0);
                            } else if let ExprKind::StructLit { name: lit_name, fields: lit_fields, type_args: lit_targs } = &arg.kind {
                                let eff_args = if lit_targs.is_empty() { sargs.as_slice() } else { lit_targs.as_slice() };
                                self.bind_struct_lit_subst_generic(st, &param.name, lit_name, eff_args, lit_fields, &mut subst, 0);
                                if is_mut_param {
                                    mutated_container_args.push((None, i, p_ty.clone(), arg.span, false));
                                }
                            } else if is_mut_param {
                                let key = place_root_var(arg).map(str::to_string);
                                mutated_container_args.push((key, i, p_ty.clone(), arg.span, true));
                            }
                        } else if matches!(&p_ty, Type::TypeParam(_)) {
                            let is_mut_param = param.ownership != Ownership::View;
                            let arg_is_view = arg_infos[i].is_view
                                || !arg_infos[i].ro_struct_fields.is_empty()
                                || field_root(arg).is_some_and(|r| st.var_ownership.get(r) == Some(&Ownership::View));
                            if arg_is_view {
                                any_view_tp_arg = true;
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
                                    None,
                                    format!("mark parameter `{}` in `{}` as `view`", param.name, callee),
                                );
                            }
                            if let Some(arg_path) = field_path(arg) {
                                let mut alias_conflict = false;
                                for (prev_path, prev_mut) in &seen_struct_args {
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
                                        None,
                                        format!("mark read-only parameters of `{}` as `view` or pass disjoint values", callee),
                                    );
                                }
                                seen_struct_args.push((arg_path.clone(), is_mut_param));
                                if is_mut_param {
                                    mutated_tp_args.push((arg_path, param.name.clone()));
                                }
                            }
                        }
                        if matches!(&p_ty, Type::Enum(_) | Type::Array(_, _) | Type::NamedArray(_, _))
                            || self.is_generic_enum(&p_ty)
                        {
                            if param.ownership != Ownership::View {
                                let fp = field_path(arg);
                                let is_indexed = fp.is_none();
                                let key = fp.or_else(|| place_root_var(arg).map(str::to_string));
                                mutated_container_args.push((key, i, p_ty.clone(), arg.span, is_indexed));
                            }
                            if arg_infos[i].is_view {
                                any_view_enum_arg = true;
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
                                        None,
                                        format!("mark parameter `{}` in `{}` as `view`", param.name, callee),
                                    );
                                }
                            }
                        }
                        if let Some(ref p_ref) = param.refinement {
                            let float_value = float_args
                                .iter()
                                .find(|(n, _)| *n == param.name)
                                .map(|(_, key)| LinExpr::var(key));
                            if let Some(ref key) = float_value {
                                st.float_ssas.extend(key.coeffs.keys().cloned());
                            }
                            if let Some(le) = float_value.or_else(|| arg_lins[i].clone()) {
                                let mut p_subst = subst.clone();
                                p_subst.insert(param.name.clone(), le.clone());
                                p_subst.insert("v".to_string(), le.clone());
                                let mut pref_st_view = st.clone();
                                pref_st_view.crate_name = sig.crate_name.clone();
                                pref_st_view.ssa_map.clear();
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
                                match self.expr_to_formula(p_ref, &pref_st_view, &p_subst) {
                                    Some(goal) => {
                                        self.check_obligation(
                                            f,
                                            st,
                                            &goal,
                                            "E_PRECOND_FAIL",
                                            &format!("argument `{}` violates parameter refinement `{}` of `{}`", arg.to_source(), p_ref.to_source(), callee),
                                            Some(p_ref.to_source()),
                                            &arg.span,
                                            &format!("guard `{}` to satisfy `{}` before calling `{}`", arg.to_source(), p_ref.to_source(), callee),
                                        );
                                    }
                                    None => self.push_undecidable(f, p_ref),
                                }
                            } else {
                                self.push_undecidable(f, p_ref);
                            }
                        }

                        if let Type::Enum(ref en) = p_ty {
                            if is_builtin_os_result_enum(en) {
                                if let ExprKind::Var(vname) = &arg.kind {
                                    if let Some((rname, own, status)) = st.linear_state.get(vname).cloned() {
                                        if param.ownership == Ownership::Own && own == Ownership::View {
                                            self.emit_fn_diag(
                                                f,
                                                "E_VIEW_MOVE",
                                                &arg.span,
                                                format!("cannot move `view` linear result '{}' into `own` parameter '{}'", vname, param.name),
                                                Some(format!("own {}", param.name)),
                                                None,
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
                        if let Type::Resource { name: exp_r, state: exp_s } = &p_ty {
                            if param.ownership != Ownership::Own && !matches!(arg.kind, ExprKind::Var(_) | ExprKind::FieldAccess(..)) {
                                self.emit_fn_diag(
                                    f,
                                    "E_RESOURCE_LEAK",
                                    &arg.span,
                                    format!("linear resource leak: temporary `{}` is only borrowed by `{}`", arg.to_source(), callee),
                                    Some(format!("linear value `{}` consumed", p_ty.display())),
                                    None,
                                    "bind it with `let` and consume it".to_string(),
                                );
                            }
                            if let ExprKind::Var(vname) = &arg.kind {
                                if let Some((rname, own, status)) = st.linear_state.get(vname).cloned() {
                                    if param.ownership == Ownership::Own && own == Ownership::View {
                                        self.emit_fn_diag(
                                            f,
                                            "E_VIEW_MOVE",
                                            &arg.span,
                                            format!("cannot move `view` resource '{}' into `own` parameter '{}'", vname, param.name),
                                            Some(format!("own {}", param.name)),
                                            None,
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
                                                None,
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

                    for (name, key) in float_args {
                        st.float_ssas.insert(key.clone());
                        subst.insert(name, LinExpr::var(key));
                    }
                    self.bind_unbound_params(f, st, &sig, &mut subst);

                    let mut req_st_view = st.clone();
                    req_st_view.crate_name = sig.crate_name.clone();
                    req_st_view.ssa_map.clear();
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
                    for req in &sig.requires {
                        match self.expr_to_formula(req, &req_st_view, &subst) {
                            Some(goal) => {
                                self.check_obligation(
                                    f,
                                    st,
                                    &goal,
                                    "E_PRECOND_FAIL",
                                    &format!("precondition `req {}` of `{}` not satisfied at call site", req.to_source(), callee),
                                    Some(format!("req {}", req.to_source())),
                                    &expr.span,
                                    &format!("prove `{}` holds before calling `{}`", req.to_source(), callee),
                                );
                            }
                            None => self.push_undecidable(f, req),
                        }
                    }

                    // Recursion termination check (direct & mutual recursion via SCC):
                    // Every recursive call in a non-`eff { diverge }` function MUST strictly decrease `dec >= 0`.
                    let caller_key = fn_canonical_key(f);
                    if self.call_graph.in_same_recursive_scc(&caller_key, &callee_key)
                        && !f.effects.iter().any(|e| e == "diverge")
                    {
                        if let (Some(callee_dec), Some(entry_dec)) =
                            (&sig.decreases, st.fn_dec_entry.clone())
                        {
                            if let Some(call_dec) = self.expr_to_lin(callee_dec, &req_st_view, &subst) {
                                let goal = Formula::And(vec![
                                    Formula::ge(call_dec.clone(), LinExpr::constant(0)),
                                    Formula::lt(call_dec, entry_dec),
                                ]);
                                self.check_obligation(
                                    f,
                                    st,
                                    &goal,
                                    "E_RECURSION_DEC_FAIL",
                                    &format!(
                                        "recursive call to `{}` does not strictly decrease termination measure `{}`",
                                        callee,
                                        callee_dec.to_source()
                                    ),
                                    Some(format!(
                                        "0 <= {}' && {}' < {}",
                                        callee_dec.to_source(),
                                        callee_dec.to_source(),
                                        f.decreases
                                            .as_ref()
                                            .map(|d| d.to_source())
                                            .unwrap_or_else(|| "dec".to_string())
                                    )),
                                    &expr.span,
                                    &format!(
                                        "ensure arguments to `{}` strictly decrease `dec` while staying >= 0, or declare `eff {{ diverge }}`",
                                        callee
                                    ),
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
                                None,
                                format!(
                                    "add `dec <expr>` to `{}` or declare `eff {{ diverge }}`",
                                    callee
                                ),
                            );
                        }
                    }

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
                        if let Some(Expr { kind: ExprKind::Var(bname), .. }) = args.get(idx) {
                            if st.buf_caps.contains_key(bname) || st.freed_bufs.contains(bname) {
                                all_arg_buf_origins.insert(bname.clone());
                                if st.freed_bufs.contains(bname) {
                                    any_freed_arg = true;
                                }
                            }
                        }
                    }

                    if let Some(freed_idxs) = self.fn_frees_params.get(&callee_key).cloned() {
                        let explicit = self.fn_explicit_frees.get(&callee_key).cloned();
                        let replaces = self.fn_replaces_params.get(&callee_key).cloned();
                        for idx in freed_idxs {
                            if let Some(arg_expr) = args.get(idx) {
                                let is_replaced = replaces.as_ref().is_some_and(|r| r.contains(&idx));
                                let mut origs = BTreeSet::new();
                                if let Some(ai) = arg_infos.get(idx) {
                                    origs.extend(ai.buf_origins.iter().cloned());
                                }
                                if let ExprKind::Var(bname) = &arg_expr.kind {
                                    if let Some(s) = st.slice_buf_origin.get(bname) {
                                        origs.extend(s.iter().cloned());
                                    }
                                    let (struct_origs, _) = st.collect_struct_buf_origins(bname);
                                    origs.extend(struct_origs);
                                    let plain = st.var_types.get(bname).is_some_and(Type::is_numeric)
                                        && !st.buf_caps.contains_key(bname)
                                        && !st.freed_bufs.contains(bname)
                                        && origs.is_empty();
                                    if plain && !explicit.as_ref().is_some_and(|e| e.contains(&idx)) {
                                        continue;
                                    }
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
                                                None,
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
                                                None,
                                                format!("do not pass already-freed buffer `{}` to `{}`", orig, callee),
                                            );
                                        }
                                        st.mark_buf_freed(orig);
                                    }
                                }
                            }
                        }
                    }

                    // Invalidate caller field SSA for every mutable struct argument passed by pointer,
                    // AND bind post-call `ens_subst` to the NEW post-call SSA!
                    let pre_call = subst.clone();
                    let mut ens_subst = subst;
                    let is_projection = sig.ret_ownership != Ownership::Copy;
                    if is_projection {
                        mutated_struct_args.clear();
                        mutated_container_args.clear();
                        mutated_tp_args.clear();
                        inout_args.clear();
                    }
                    for (av, param_name) in mutated_tp_args {
                        let fresh = st.fresh(&av);
                        st.bind_ssa(av, fresh.clone());
                        ens_subst.insert(param_name, LinExpr::var(&fresh));
                    }
                    let mut mutated_paths = Vec::new();
                    for (av, param_name, sname, sargs, param_idx) in mutated_struct_args {
                        self.havoc_struct_fields_with_subst_generic(st, &av, &param_name, &sname, &sargs, &mut ens_subst, 0);
                        self.assume_invariants_at_generic(st, &av, &sname, &sargs);
                        mutated_paths.push(av.clone());
                        let mut wrote_ro = false;
                        if let Some(ro_rels) = self
                            .fn_writes_ro_to_param_fields
                            .get(&callee_key)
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
                            Type::Generic { name: sname.clone(), args: sargs.clone() }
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
                                st.propagate_alias_taint(&full, false, false, &all_arg_buf_origins, any_freed_arg);
                            }
                            st.propagate_alias_taint(&av, false, false, &all_arg_buf_origins, any_freed_arg);
                        }
                        let has_compat_stack = self.has_compatible_stack_arg(Some(param_idx), &struct_ty, &arg_infos);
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
                                    None,
                                    "do not store stack-backed slices into caller parameters; use a caller-provided slice or heap buffer".to_string(),
                                );
                            }
                        }
                        if wrote_ro {
                            st.propagate_alias_taint(&av, true, false, &BTreeSet::new(), false);
                        }
                    }

                    for (av_opt, param_idx, p_ty, aspan, is_indexed) in mutated_container_args {
                        let writes_ro = self
                            .hir_summaries
                            .by_key
                            .get(&callee_key)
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
                                st.propagate_alias_taint(av, false, false, &all_arg_buf_origins, any_freed_arg);
                            }
                            if let Some(aexpr) = args.get(param_idx) {
                                let mut embedded = BTreeSet::new();
                                crate::summary::collect_embedded_array_aliases(aexpr, &st.array_slice_aliases, &mut embedded);
                                for r in embedded {
                                    st.slice_buf_origin
                                        .entry(r.clone())
                                        .or_default()
                                        .extend(all_arg_buf_origins.iter().cloned());
                                    if any_freed_arg {
                                        st.freed_slices.insert(r.clone());
                                    }
                                    st.propagate_alias_taint(&r, false, false, &all_arg_buf_origins, any_freed_arg);
                                }
                            }
                        }
                        let has_compat_stack = self.has_compatible_stack_arg(Some(param_idx), &p_ty, &arg_infos);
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
                                crate::summary::collect_embedded_array_aliases(aexpr, &st.array_slice_aliases, &mut embedded);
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
                                    None,
                                    "do not store stack-backed slices into caller parameters or heap slices; use a caller-provided slice or heap buffer".to_string(),
                                );
                            }
                        }
                    }

                    for (i, p_ty) in inout_args {
                        let param = &sig.params[i];
                        self.havoc_inout(st, &args[i], &param.name, &p_ty, &mut ens_subst);
                        match field_path(&args[i]) {
                            Some(path) => mutated_paths.push(path),
                            None => self.reject_opaque_element_mutation(f, &args[i]),
                        }
                    }

                    for i in self.reassigned_enum_params(&sig, type_args) {
                        let Some(path) = args.get(i).and_then(field_path) else { continue };
                        let fresh = st.fresh(&path);
                        if let Some(ty) = arg_infos[i].ty.clone() {
                            self.assume_range_for_type(st, &ty, &fresh);
                        }
                        st.bind_ssa(path.clone(), fresh);
                        let unknown = st.fresh(&sig.params[i].name);
                        ens_subst.insert(sig.params[i].name.clone(), LinExpr::var(unknown));
                        mutated_paths.push(path);
                    }

                    let sig_has_v_param = sig.params.iter().any(|p| p.name == "v");
                    let callee_ret_ty = self.resolve_type(&sig.ret_ty, &sig.name, &sig.crate_name, &sig.span);
                    let ret_var = st.fresh(&format!("ret_{}", callee));
                    self.assume_range_for_type(st, &callee_ret_ty, &ret_var);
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
                    match &callee_ret_ty {
                        Type::Struct(ret_sname) => {
                            self.create_ret_struct_field_ssas(
                                st,
                                &ret_var,
                                "",
                                ret_sname,
                                &mut ens_subst,
                                &mut ret_struct_field_ssas,
                                0,
                            );
                            self.assume_invariants_of(st, ret_sname, &ret_struct_field_ssas);
                        }
                        Type::Generic { name: ret_sname, args: ret_sargs }
                            if self.structs.contains_key(ret_sname) =>
                        {
                            self.create_ret_struct_field_ssas_generic(
                                st,
                                &ret_var,
                                "",
                                ret_sname,
                                ret_sargs,
                                &mut ens_subst,
                                &mut ret_struct_field_ssas,
                                0,
                            );
                            self.assume_invariants_of_generic(st, ret_sname, ret_sargs, &ret_struct_field_ssas);
                        }
                        _ => {}
                    }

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
                    callee_st_view.ssa_map.clear();
                    callee_st_view.var_types = sig_param_tys;
                    if let Some(ref rref) = sig.ret_refinement.as_ref().filter(|_| !is_projection) {
                        let mut rr_st_view = callee_st_view.clone();
                        rr_st_view.var_types = rr_param_tys;
                        if let Some(fact) = self.expr_to_formula(rref, &rr_st_view, &rr_subst) {
                            st.path_conds.push(fact);
                        }
                    }
                    for ens in sig.ensures.iter().filter(|_| !is_projection) {
                        let mut old_paths = Vec::new();
                        let rewritten = rewrite_old(ens, &mut old_paths);
                        for path in &old_paths {
                            let before = pre_call
                                .get(path)
                                .cloned()
                                .or_else(|| {
                                    let (_, expanded) = self.resolve_model_path(
                                        &callee_st_view,
                                        Some(&callee_ret_ty),
                                        path,
                                        expr.span,
                                    )?;
                                    self.expr_to_lin(&expanded, &callee_st_view, &pre_call)
                                })
                                .unwrap_or_else(|| LinExpr::var(st.fresh("old")));
                            bind_old(&mut ens_subst, path, before);
                        }
                        if let Some(fact) = self.expr_to_formula(&rewritten, &callee_st_view, &ens_subst) {
                            st.path_conds.push(fact);
                        }
                    }
                    mutated_paths.sort();
                    mutated_paths.dedup();
                    for path in &mutated_paths {
                        let what = format!("`{}` mutated `{}`", callee, path);
                        self.prove_invariants_above(f, st, path, &what, &expr.span);
                    }

                    let is_iface_call = callee.starts_with("__iface::");
                    let any_view_arg = any_view_slice_arg
                        || any_view_struct_arg
                        || any_view_enum_arg
                        || any_view_tp_arg;
                    let ret_may_borrow = self.types.contains_slice_or_tp(&sig.crate_name, &callee_ret_ty, 0);
                    let ret_borrows_view = ret_may_borrow
                        && sig.params.iter().any(|p| p.ownership == Ownership::View && self.drop_info.needs_drop(&p.ty));
                    let ret_is_view = sig.ret_ownership == Ownership::View
                        || ret_borrows_view
                        || (ret_may_borrow
                            && self.fn_returns_ro_slice.get(&callee_key) == Some(&true))
                        || (ret_may_borrow
                            && matches!(
                                callee_ret_ty,
                                Type::Slice(_)
                                    | Type::Array(_, _)
                                    | Type::NamedArray(_, _)
                                    | Type::TypeParam(_)
                            )
                            && (is_iface_call
                                || self.fn_returns_ro_slice.get(&callee_key) == Some(&true)
                                || any_view_arg))
                        || (ret_may_borrow
                            && (matches!(callee_ret_ty, Type::Enum(_))
                                || self.is_generic_enum(&callee_ret_ty))
                            && (is_iface_call
                                || self.fn_returns_ro_enum.get(&callee_key) == Some(&true)
                                || any_view_arg));
                    let ret_ro_struct_fields = match &callee_ret_ty {
                        Type::Struct(ref ret_sname) => {
                            let mut fields = self
                                .fn_returns_ro_struct_fields
                                .get(&callee_key)
                                .cloned()
                                .unwrap_or_default();
                            if ret_borrows_view || (is_iface_call && ret_may_borrow) {
                                self.collect_all_struct_slice_fields_generic(ret_sname, &[], "", &mut fields);
                            }
                            fields
                        }
                        Type::Generic { name: ref ret_sname, args: ref ret_sargs }
                            if self.structs.contains_key(ret_sname) =>
                        {
                            let mut fields = self
                                .fn_returns_ro_struct_fields
                                .get(&callee_key)
                                .cloned()
                                .unwrap_or_default();
                            if ret_borrows_view || (is_iface_call && ret_may_borrow) || any_view_arg {
                                self.collect_all_struct_slice_fields_generic(ret_sname, ret_sargs, "", &mut fields);
                            }
                            fields
                        }
                        _ => BTreeSet::new(),
                    };
                    let ret_ro_struct_fields = if ret_may_borrow { ret_ro_struct_fields } else { BTreeSet::new() };

                    let ret_is_stack_slice = any_stack_arg
                        && match &callee_ret_ty {
                            Type::Slice(_) | Type::TypeParam(_) => true,
                            Type::Array(_, _) | Type::NamedArray(_, _) => ret_may_borrow,
                            Type::Enum(ename) => {
                                enum_may_contain_slice(ename, &self.structs, &self.enums, 0)
                            }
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
                            Type::Generic { name: ref ret_sname, args: ref ret_sargs }
                                if self.structs.contains_key(ret_sname) =>
                            {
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
                    } else if let Some(ret_idxs) = self.fn_returns_params.get(&callee_key) {
                        let mut out = BTreeSet::new();
                        for &pidx in ret_idxs {
                            if let Some(ai) = arg_infos.get(pidx) {
                                out.extend(ai.buf_origins.iter().cloned());
                            }
                            if let Some(Expr { kind: ExprKind::Var(bname), .. }) = args.get(pidx) {
                                if st.buf_caps.contains_key(bname) || st.freed_bufs.contains(bname) {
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

                    ExprInfo {
                        lin: Some(LinExpr::var(ret_var)),
                        ty: Some(callee_ret_ty),
                        slice_len: ret_slice_len,
                        is_view: ret_is_view,
                        ro_struct_fields: ret_ro_struct_fields,
                        struct_field_ssas: ret_struct_field_ssas,
                        buf_origins: ret_buf_origins,
                        is_freed_slice: ret_is_freed,
                        is_stack_slice: ret_is_stack_slice,
                        stack_struct_fields: ret_stack_struct_fields,
                    }
                } else {
                    self.emit_fn_diag(
                        f,
                        "E_UNKNOWN_FN",
                        &expr.span,
                        format!("undefined function '{}'", callee),
                        None,
                        None,
                        format!("define `fn {}` or check spelling", callee),
                    );
                    ExprInfo::none()
                }
            }
            ExprKind::MethodCall { method, .. } => {
                self.emit_fn_diag(
                    f,
                    "E_UNKNOWN_FN",
                    &expr.span,
                    format!("unresolved method call `.{}()` (run surface resolution before verification)", method),
                    None,
                    None,
                    "run `word_surface::resolve_surface` or `word_mono::monomorphize_program` before verification".to_string(),
                );
                ExprInfo::none()
            }
            ExprKind::Try(_) | ExprKind::IfExpr { .. } | ExprKind::MatchExpr { .. } => {
                self.emit_fn_diag(
                    f,
                    "E_TYPE_MISMATCH",
                    &expr.span,
                    "unresolved control expression reached verifier".to_string(),
                    None,
                    None,
                    "run `word_surface::desugar_control_exprs` before verification".to_string(),
                );
                ExprInfo::none()
            }
        }
    }

    pub(crate) fn check_os_handle_arg(
        &mut self,
        f: &FnDecl,
        st: &mut VerifyState,
        arg: &Expr,
        arg_info: &ExprInfo,
        expected_resources: &[&str],
        consume: bool,
        callee: &str,
    ) {
        let expected_display = expected_resources
            .iter()
            .map(|r| format!("{}@Open", r))
            .collect::<Vec<_>>()
            .join(" or ");
        let Some(Type::Resource { ref name, ref state }) = arg_info.ty else {
            let got = arg_info
                .ty
                .as_ref()
                .map(|t| t.display())
                .unwrap_or_else(|| "unknown".to_string());
            self.emit_fn_diag(
                f,
                "E_TYPE_MISMATCH",
                &arg.span,
                format!(
                    "`{}` expects a linear OS handle ({}), got `{}`",
                    callee, expected_display, got
                ),
                Some(format!("handle: {}", expected_display)),
                None,
                format!("pass a live {} handle obtained by matching the Result enum", expected_display),
            );
            return;
        };
        if !expected_resources.contains(&name.as_str()) || state != "Open" {
            self.emit_fn_diag(
                f,
                "E_TYPE_MISMATCH",
                &arg.span,
                format!(
                    "`{}` expects {}, got `{}@{}`",
                    callee, expected_display, name, state
                ),
                Some(format!("handle: {}", expected_display)),
                None,
                format!("pass a live {} handle to `{}`", expected_display, callee),
            );
            return;
        }
        if let ExprKind::Var(vname) = &arg.kind {
            if let Some((rname, own, status)) = st.linear_state.get(vname).cloned() {
                if consume && own == Ownership::View {
                    self.emit_fn_diag(
                        f,
                        "E_VIEW_MOVE",
                        &arg.span,
                        format!(
                            "cannot close borrowed `view` handle '{}' via `{}`",
                            vname, callee
                        ),
                        Some(format!("own {}@Open", rname)),
                        None,
                        format!("pass an `own {}@Open` handle to `{}`", rname, callee),
                    );
                }
                if let ResourceStatus::Live(_) = status {
                    if consume {
                        st.linear_state.insert(
                            vname.clone(),
                            (rname, own, ResourceStatus::Consumed(arg.span.line)),
                        );
                    }
                }
            }
        }
    }

    fn frees_owned_buffer(
        &self,
        args: &[Expr],
        lins: &[Option<LinExpr>],
        span: &Span,
        st: &VerifyState,
    ) -> bool {
        let (Some(Expr { kind: ExprKind::Var(name), .. }), Some(Some(size))) = (args.first(), lins.get(1)) else {
            return false;
        };
        let Some(cap) = st.buf_caps.get(name) else { return false };
        !self.untracked.contains(span)
            && self.prove(&st.path_conds, &Formula::eq(size.clone(), cap.clone())).is_ok()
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
                if !subst.contains_key(&len_key) {
                    let fresh = st.fresh("unbound_len");
                    st.assume_slice_len_range(&fresh);
                    subst.insert(len_key, LinExpr::var(fresh));
                }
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
                for (fname, fty, _) in self.struct_fields_substituted(sname, &[]).unwrap_or_default() {
                    self.bind_unbound_inner(st, &format!("{}.{}", key, fname), &fty, subst, visiting);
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
                for (fname, fty, _) in self.struct_fields_substituted(sname, args).unwrap_or_default() {
                    self.bind_unbound_inner(st, &format!("{}.{}", key, fname), &fty, subst, visiting);
                }
                visiting.pop();
            }
            _ => {}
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

    pub(crate) fn consume_stored_linear(
        &mut self,
        f: &FnDecl,
        st: &mut VerifyState,
        target: &Type,
        value: &Expr,
    ) {
        if !target.is_linear() {
            return;
        }
        let ExprKind::Var(name) = &value.kind else { return };
        let Some((rname, own, status)) = st.linear_state.get(name).cloned() else { return };
        if own == Ownership::View {
            self.emit_fn_diag(
                f,
                "E_VIEW_MOVE",
                &value.span,
                format!("cannot move `view` linear value '{}' into a struct field", name),
                Some(format!("own {}", name)),
                None,
                "store an `own` value".to_string(),
            );
        }
        if let ResourceStatus::Live(current) = status {
            if let Type::Resource { name: exp_r, state: exp_s } = target {
                if *exp_r != rname || *exp_s != current {
                    self.emit_fn_diag(
                        f,
                        "E_STATE_MISMATCH",
                        &value.span,
                        format!("expected {}@{}, got {}@{}", exp_r, exp_s, rname, current),
                        Some(format!("{}@{}", exp_r, exp_s)),
                        None,
                        format!("transition `{}` to `{}` first", name, exp_s),
                    );
                }
            }
            st.linear_state
                .insert(name.clone(), (rname, own, ResourceStatus::Consumed(value.span.line)));
        }
    }

    pub(crate) fn absorb_into_droppable(
        &mut self,
        f: &FnDecl,
        st: &mut VerifyState,
        fields: &[(String, Expr)],
    ) {
        let mut absorbed = BTreeSet::new();
        for (_, value) in fields {
            let mut names = Vec::new();
            if let ExprKind::Var(name) = &value.kind {
                if st.freed_bufs.contains(name) {
                    names.push(name.clone());
                }
                if st.buf_caps.contains_key(name) {
                    absorbed.insert(name.clone());
                }
            }
            if let ExprKind::Var(name) = &value.kind {
                if let Some(origins) = st.slice_buf_origin.get(name) {
                    absorbed.extend(origins.iter().cloned());
                }
                if st.is_slice_freed(name) {
                    names.push(name.clone());
                }
            }
            for name in names {
                self.emit_fn_diag(
                    f,
                    "E_USE_AFTER_FREE",
                    &value.span,
                    format!("use-after-free: `{}` was already released before being stored", name),
                    Some(format!("`{}` live", name)),
                    None,
                    "move each buffer into exactly one droppable owner".to_string(),
                );
            }
        }
        for name in absorbed {
            st.mark_buf_freed(&name);
        }
    }

    fn drop_may_free(&self, ty: &Type, depth: usize) -> bool {
        if depth > 16 {
            return true;
        }
        if let Type::Struct(n) | Type::Enum(n) = ty {
            if let Some(decl) = self.drop_info.decl(n) {
                if decl.effects.iter().any(|e| e == "mem" || e == "raw_mem") {
                    return true;
                }
            }
        }
        let members: Vec<Type> = match ty {
            Type::Struct(n) => self.structs.get(n).into_iter().flatten().map(|(_, t, _)| t.clone()).collect(),
            Type::Enum(n) => self.enums.get(n).into_iter().flat_map(|m| m.values().filter_map(|v| v.payload.clone())).collect(),
            _ => Vec::new(),
        };
        members
            .iter()
            .any(|m| self.drop_info.needs_drop(m) && self.drop_may_free(m, depth + 1))
    }

    pub(crate) fn ty_can_carry_slice(&self, ty: &Type) -> bool {
        let mut visiting = BTreeSet::new();
        self.ty_can_carry_slice_rec(ty, &mut visiting)
    }

    pub(crate) fn ty_contains_slice_of_slice(&self, ty: &Type) -> bool {
        let mut visiting = BTreeSet::new();
        self.ty_contains_slice_of_slice_rec(ty, &mut visiting)
    }

    fn ty_contains_slice_of_slice_rec(&self, ty: &Type, visiting: &mut BTreeSet<String>) -> bool {
        match ty {
            Type::Slice(inner) => self.ty_can_carry_slice(inner),
            Type::Array(e, _) | Type::NamedArray(e, _) => self.ty_contains_slice_of_slice_rec(e, visiting),
            Type::Struct(name) => {
                if !visiting.insert(name.clone()) {
                    return false;
                }
                self.structs.get(name).is_some_and(|fs| {
                    fs.iter()
                        .any(|(_, ft, _)| self.ty_contains_slice_of_slice_rec(ft, visiting))
                })
            }
            Type::Enum(name) => {
                if !visiting.insert(name.clone()) {
                    return false;
                }
                self.enums.get(name).is_some_and(|vs| {
                    vs.values().any(|v| {
                        v.payload
                            .as_ref()
                            .is_some_and(|pt| self.ty_contains_slice_of_slice_rec(pt, visiting))
                    })
                })
            }
            Type::Generic { name, args } => {
                if args.iter().any(|a| self.ty_contains_slice_of_slice_rec(a, visiting)) {
                    return true;
                }
                if !visiting.insert(ty.display()) {
                    return false;
                }
                if let Some(fs) = self.structs.get(name) {
                    return fs
                        .iter()
                        .any(|(_, ft, _)| self.ty_contains_slice_of_slice_rec(ft, visiting));
                }
                if let Some(vs) = self.enums.get(name) {
                    return vs.values().any(|v| {
                        v.payload
                            .as_ref()
                            .is_some_and(|pt| self.ty_contains_slice_of_slice_rec(pt, visiting))
                    });
                }
                false
            }
            _ => false,
        }
    }

    fn ty_can_carry_slice_rec(&self, ty: &Type, visiting: &mut BTreeSet<String>) -> bool {
        match ty {
            Type::Slice(_) | Type::TypeParam(_) => true,
            Type::Array(e, _) | Type::NamedArray(e, _) => self.ty_can_carry_slice_rec(e, visiting),
            Type::Struct(name) => {
                if !visiting.insert(name.clone()) {
                    return false;
                }
                self.structs.get(name).is_some_and(|fs| {
                    fs.iter()
                        .any(|(_, ft, _)| self.ty_can_carry_slice_rec(ft, visiting))
                })
            }
            Type::Enum(name) => {
                if !visiting.insert(name.clone()) {
                    return false;
                }
                self.enums.get(name).is_some_and(|vs| {
                    vs.values().any(|v| {
                        v.payload
                            .as_ref()
                            .is_some_and(|pt| self.ty_can_carry_slice_rec(pt, visiting))
                    })
                })
            }
            Type::Generic { name, args } => {
                if args.iter().any(|a| self.ty_can_carry_slice_rec(a, visiting)) {
                    return true;
                }
                if !visiting.insert(ty.display()) {
                    return false;
                }
                if let Some(fs) = self.structs.get(name) {
                    return fs
                        .iter()
                        .any(|(_, ft, _)| self.ty_can_carry_slice_rec(ft, visiting));
                }
                if let Some(vs) = self.enums.get(name) {
                    return vs.values().any(|v| {
                        v.payload
                            .as_ref()
                            .is_some_and(|pt| self.ty_can_carry_slice_rec(pt, visiting))
                    });
                }
                true
            }
            _ => false,
        }
    }

    pub(crate) fn load_element_info(
        &self,
        container_info: &ExprInfo,
        elem_ty: Type,
        st: &mut crate::state::VerifyState,
        tag: &str,
    ) -> ExprInfo {
        let elem = st.fresh(tag);
        self.assume_range_for_type(st, &elem_ty, &elem);
        let slice_len = if matches!(elem_ty, Type::Slice(_)) {
            let l = st.fresh("nested_slice_len");
            st.assume_slice_len_range(&l);
            Some(LinExpr::var(l))
        } else {
            None
        };
        if !self.ty_can_carry_slice(&elem_ty) {
            return ExprInfo {
                lin: Some(LinExpr::var(elem)),
                ty: Some(elem_ty),
                slice_len,
                ..ExprInfo::none()
            };
        }
        let mut ro_struct_fields = BTreeSet::new();
        let mut stack_struct_fields = BTreeSet::new();
        match &elem_ty {
            Type::Struct(sub) => {
                if container_info.is_view {
                    self.collect_all_struct_slice_fields_generic(sub, &[], "", &mut ro_struct_fields);
                }
                if container_info.is_stack_slice {
                    self.collect_all_struct_slice_fields_generic(sub, &[], "", &mut stack_struct_fields);
                }
            }
            Type::Generic { name: sub, args } if self.structs.contains_key(sub) => {
                if container_info.is_view {
                    self.collect_all_struct_slice_fields_generic(sub, args, "", &mut ro_struct_fields);
                }
                if container_info.is_stack_slice {
                    self.collect_all_struct_slice_fields_generic(sub, args, "", &mut stack_struct_fields);
                }
            }
            _ => {}
        }
        ExprInfo {
            lin: Some(LinExpr::var(elem)),
            ty: Some(elem_ty),
            slice_len,
            is_view: container_info.is_view,
            ro_struct_fields,
            buf_origins: container_info.buf_origins.clone(),
            is_freed_slice: container_info.is_freed_slice,
            is_stack_slice: container_info.is_stack_slice,
            stack_struct_fields,
            ..ExprInfo::none()
        }
    }

    pub(crate) fn check_slice_element_store(
        &mut self,
        f: &FnDecl,
        target_desc: &str,
        elem_ty: &Type,
        val_info: &ExprInfo,
        span: &Span,
    ) {
        if !self.ty_can_carry_slice(elem_ty) {
            return;
        }
        if val_info.is_view || !val_info.ro_struct_fields.is_empty() {
            self.emit_fn_diag(
                f,
                "E_VIEW_MUTATE",
                span,
                format!(
                    "cannot store read-only `view`/`.rodata` slice into mutable slice `{}`",
                    target_desc
                ),
                Some(format!("mutable element stored into `{}`", target_desc)),
                None,
                "store a mutable heap-backed slice instead of a read-only `view` or string literal".to_string(),
            );
        }
        if val_info.is_freed_slice {
            self.emit_fn_diag(
                f,
                "E_USE_AFTER_FREE",
                span,
                format!(
                    "use-after-free: cannot store freed slice into `{}`",
                    target_desc
                ),
                Some("stored slice backing buffer live".to_string()),
                None,
                "do not store a slice after freeing its backing buffer".to_string(),
            );
        }
        if val_info.is_stack_slice || !val_info.stack_struct_fields.is_empty() {
            self.emit_fn_diag(
                f,
                "E_STACK_ESCAPE",
                span,
                format!(
                    "stack escape: cannot store local stack-backed slice into slice `{}`",
                    target_desc
                ),
                Some("stack-backed slice does not escape via slice write".to_string()),
                None,
                "use a caller-provided slice or heap buffer instead of `slice.from_array`".to_string(),
            );
        }
    }

    fn collect_carried_slice_elems(&self, ty: &Type, out: &mut Vec<Option<Type>>, depth: usize) {
        if depth > 16 {
            out.push(None);
            return;
        }
        match ty {
            Type::TypeParam(_) => out.push(None),
            Type::Slice(elem) => {
                out.push(Some((**elem).clone()));
                self.collect_carried_slice_elems(elem, out, depth + 1);
            }
            Type::Array(elem, _) | Type::NamedArray(elem, _) => {
                self.collect_carried_slice_elems(elem, out, depth + 1);
            }
            Type::Struct(sn) => {
                if let Some(fields) = self.structs.get(sn) {
                    for (_, ft, _) in fields {
                        self.collect_carried_slice_elems(ft, out, depth + 1);
                    }
                }
            }
            Type::Enum(en) => {
                if let Some(vmap) = self.enums.get(en) {
                    for v in vmap.values() {
                        if let Some(ref pty) = v.payload {
                            self.collect_carried_slice_elems(pty, out, depth + 1);
                        }
                    }
                }
            }
            Type::Generic { name, args } => {
                if let Some(fields) = self.struct_fields_substituted(name, args) {
                    for (_, ft, _) in fields {
                        self.collect_carried_slice_elems(&ft, out, depth + 1);
                    }
                } else if let Some(vmap) = self.enums.get(name) {
                    for v in vmap.values() {
                        if let Some(ref pty) = v.payload {
                            let sub = self.subst_enum_payload("", name, args, pty);
                            self.collect_carried_slice_elems(&sub, out, depth + 1);
                        }
                    }
                } else {
                    out.push(None);
                }
            }
            _ => {}
        }
    }

    fn has_compatible_stack_arg(
        &self,
        container_idx: Option<usize>,
        container_ty: &Type,
        arg_infos: &[ExprInfo],
    ) -> bool {
        let mut dst_slices = Vec::new();
        match container_ty {
            Type::Slice(elem) => self.collect_carried_slice_elems(elem, &mut dst_slices, 0),
            other => self.collect_carried_slice_elems(other, &mut dst_slices, 0),
        }
        if dst_slices.is_empty() {
            return false;
        }
        for (j, ai) in arg_infos.iter().enumerate() {
            if container_idx == Some(j) {
                continue;
            }
            if !(ai.is_stack_slice || !ai.stack_struct_fields.is_empty()) {
                continue;
            }
            let Some(ref arg_ty) = ai.ty else {
                return true;
            };
            let mut src_slices = Vec::new();
            self.collect_carried_slice_elems(arg_ty, &mut src_slices, 0);
            if src_slices.is_empty() {
                continue;
            }
            let compat = dst_slices.iter().any(|d| {
                src_slices.iter().any(|s| match (d, s) {
                    (None, _) | (_, None) => true,
                    (Some(dt), Some(st)) => dt == st,
                })
            });
            if compat {
                return true;
            }
        }
        false
    }

    fn verify_binop_chain(
        &mut self,
        f: &FnDecl,
        st: &mut VerifyState,
        top_op: BinOp,
        top_expr: &Expr,
        top_l: &Expr,
        top_r: &Expr,
    ) -> ExprInfo {
        let mut steps: Vec<(BinOp, &Expr, &Expr, &Expr)> = Vec::new();
        steps.push((top_op, top_expr, top_l, top_r));
        let mut cur = top_l;
        while let ExprKind::BinOp(op, l, r) = &cur.kind {
            if matches!(op, BinOp::And | BinOp::Or) {
                break;
            }
            steps.push((*op, cur, l, r));
            cur = l;
        }
        if steps.len() == 1 {
            return self.verify_binop(f, st, top_op, top_expr, top_l, top_r);
        }
        let mut acc = self.verify_expr_info(f, cur, st);
        for (op, node, l_expr, r_expr) in steps.into_iter().rev() {
            let ri = self.verify_expr_info(f, r_expr, st);
            acc = self.verify_binop_evaluated(f, st, op, node, (acc, l_expr), (ri, r_expr));
        }
        acc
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
        (Type::Generic { name: pa, args: pargs }, Type::Generic { name: aa, args: aargs })
            if pa == aa && pargs.len() == aargs.len() =>
        {
            for (p, a) in pargs.iter().zip(aargs.iter()) {
                unify_expr_ty(p, a, map);
            }
        }
        _ => {}
    }
}
