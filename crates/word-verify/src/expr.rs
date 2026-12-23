use std::collections::{BTreeMap, BTreeSet, HashMap};
use word_ast::ast::*;
use word_smt::{prove_implication, Formula, LinExpr};
use crate::cap::fn_canonical_key;
use crate::interval::extract_lin_bounds;
use crate::state::{ConstVal, ExprInfo, ResourceStatus, VerifyState};
use crate::summary::{
    collect_all_struct_slice_fields, enum_may_contain_slice, field_path, field_root, op_kind_of,
    paths_overlap,
};
use crate::{Verifier, MAX_SLICE_LEN};

impl<'a> Verifier<'a> {
    pub(crate) fn verify_expr(&mut self, f: &FnDecl, expr: &Expr, st: &mut VerifyState) -> Option<LinExpr> {
        self.verify_expr_info(f, expr, st).lin
    }

    /// Side-effect-free lookup of an already-verified expression's linear form & inferred type.
    pub(crate) fn verify_expr_info_readonly(&self, expr: &Expr, st: &VerifyState) -> ExprInfo {
        let lin = self.expr_to_lin(expr, st, &HashMap::new());
        let ty = match &expr.kind {
            ExprKind::Int(_) => Some(Type::I64),
            ExprKind::Bool(_) => Some(Type::Bool),
            ExprKind::Unit => Some(Type::Unit),
            ExprKind::Var(v) => st.var_types.get(v).cloned().or_else(|| self.const_types.get(v).cloned()),
            ExprKind::FieldAccess(_, _) => field_path(expr).and_then(|p| self.resolve_ssa_key_type(st, &p)),
            _ => None,
        };
        ExprInfo {
            lin,
            ty,
            slice_len: self.expr_slice_len_static(expr, st),
            ..ExprInfo::none()
        }
    }

    pub(crate) fn verify_expr_info(&mut self, f: &FnDecl, expr: &Expr, st: &mut VerifyState) -> ExprInfo {
        match &expr.kind {
            ExprKind::Int(n) => ExprInfo::with_lin(LinExpr::constant(*n as i128), Type::I64),
            ExprKind::Bool(b) => ExprInfo::with_lin(LinExpr::constant(if *b { 1 } else { 0 }), Type::Bool),
            ExprKind::Str(_) => ExprInfo::none(),
            ExprKind::Unit => ExprInfo::with_ty(Type::Unit),
            ExprKind::NewResource { name, state } => {
                if is_builtin_os_resource(name) {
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
            ExprKind::EnumVariant { enum_name, variant, payload } => {
                if let Some(vdecl) = self.enums.get(enum_name).and_then(|m| m.get(variant)).cloned() {
                    if let Some(ref raw_pty) = vdecl.payload {
                        let pty = self.resolve_type(raw_pty, &f.name, &f.crate_name, &expr.span);
                        if let Some(pexpr) = payload {
                            let mut pinfo = self.verify_expr_info(f, pexpr, st);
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
                            if pty == Type::U8 {
                                self.check_u8_narrowing(f, st, &pinfo, pexpr, &pexpr.span);
                            }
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
                            return ExprInfo {
                                lin: Some(LinExpr::constant(vdecl.discriminant as i128)),
                                ty: Some(Type::Enum(enum_name.clone())),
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
                                Type::Enum(enum_name.clone()),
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
                            Type::Enum(enum_name.clone()),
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
            ExprKind::StructLit { name: sname, fields } => {
                if let Some(decl_fields) = self.structs.get(sname).cloned() {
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
                    for (dfname, dfty, default_opt) in &decl_fields {
                        let finfo_opt = if let Some(&fexpr) = provided_map.get(dfname.as_str()) {
                            let mut finfo = self.verify_expr_info(f, fexpr, st);
                            if let (Type::Slice(ref elem), ExprKind::Str(lit)) = (dfty, &fexpr.kind) {
                                if **elem == Type::U8 {
                                    finfo.ty = Some(Type::Slice(Box::new(Type::U8)));
                                    finfo.slice_len = Some(LinExpr::constant(lit.len() as i128));
                                    finfo.is_view = true;
                                }
                            }
                            if *dfty == Type::U8 {
                                self.check_u8_narrowing(f, st, &finfo, fexpr, &fexpr.span);
                            }
                            Some(finfo)
                        } else if let Some(def_expr) = default_opt {
                            let mut finfo = self.verify_expr_info(f, def_expr, st);
                            if let (Type::Slice(ref elem), ExprKind::Str(lit)) = (dfty, &def_expr.kind) {
                                if **elem == Type::U8 {
                                    finfo.ty = Some(Type::Slice(Box::new(Type::U8)));
                                    finfo.slice_len = Some(LinExpr::constant(lit.len() as i128));
                                    finfo.is_view = true;
                                }
                            }
                            if *dfty == Type::U8 {
                                self.check_u8_narrowing(f, st, &finfo, def_expr, &expr.span);
                            }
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
                            buf_origins.extend(finfo.buf_origins.iter().cloned());
                            if finfo.is_freed_slice {
                                is_freed_slice = true;
                            }
                            match dfty {
                                Type::Slice(_) | Type::Enum(_) => {
                                    if finfo.is_view {
                                        ro_struct_fields.insert(dfname.clone());
                                    }
                                    if finfo.is_stack_slice {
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
                                        collect_all_struct_slice_fields(
                                            sub_sname,
                                            dfname,
                                            &self.structs,
                                            &mut ro_struct_fields,
                                            0,
                                        );
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                    ExprInfo {
                        ty: Some(Type::Struct(sname.clone())),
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
                                collect_all_struct_slice_fields(
                                    &sname,
                                    "",
                                    &self.structs,
                                    &mut ro_struct_fields,
                                    0,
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
                        Some(Type::Enum(en)) => {
                            let buf_origins = st
                                .slice_buf_origin
                                .get(&full_path)
                                .cloned()
                                .unwrap_or_default();
                            let is_freed_slice = st.is_slice_freed(&full_path);
                            return ExprInfo {
                                lin: Some(LinExpr::var(st.current_ssa(&full_path))),
                                ty: Some(Type::Enum(en)),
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
                if let Some(Type::Struct(ref sname)) = base_info.ty {
                    if let Some(decl_fields) = self.structs.get(sname).cloned() {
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
                                    is_stack_slice: base_info.is_stack_slice
                                        || base_info.stack_struct_fields.contains(field),
                                    ..ExprInfo::none()
                                };
                            }
                            if let Type::Struct(sub_sname) = fty {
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
                                    collect_all_struct_slice_fields(
                                        sub_sname,
                                        "",
                                        &self.structs,
                                        &mut sub_ro,
                                        0,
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
                                    stack_struct_fields: sub_stack,
                                    ..ExprInfo::none()
                                };
                            }
                            let field_is_view =
                                base_info.is_view || base_info.ro_struct_fields.contains(field);
                            let field_is_stack =
                                base_info.is_stack_slice || base_info.stack_struct_fields.contains(field);
                            if let Some(fssa) = base_info.struct_field_ssas.get(field) {
                                return ExprInfo {
                                    lin: Some(LinExpr::var(fssa)),
                                    ty: Some(fty.clone()),
                                    is_view: field_is_view && matches!(fty, Type::Enum(_)),
                                    is_stack_slice: field_is_stack && matches!(fty, Type::Enum(_)),
                                    ..ExprInfo::none()
                                };
                            }
                            let tmp = st.fresh("field");
                            self.assume_range_for_type(st, fty, &tmp);
                            return ExprInfo {
                                lin: Some(LinExpr::var(tmp)),
                                ty: Some(fty.clone()),
                                is_view: field_is_view && matches!(fty, Type::Enum(_)),
                                is_stack_slice: field_is_stack && matches!(fty, Type::Enum(_)),
                                ..ExprInfo::none()
                            };
                        }
                    }
                }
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
                            collect_all_struct_slice_fields(
                                sname,
                                "",
                                &self.structs,
                                &mut ro_struct_fields,
                                0,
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
                    if let Type::Enum(_) = vty {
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
                        ConstVal::Int(v) => v as i128,
                        ConstVal::Bool(b) => if b { 1 } else { 0 },
                    };
                    return ExprInfo::with_lin(LinExpr::constant(n), cty);
                }
                ExprInfo::with_lin(LinExpr::var(st.current_ssa(name)), Type::I64)
            }
            ExprKind::UnOp(UnOp::Neg, inner) => {
                let inner_e = match self.verify_expr(f, inner, st) {
                    Some(e) => e,
                    None => return ExprInfo::none(),
                };
                let neg = inner_e.checked_scale(-1);
                let checked = self.check_i64_no_overflow(f, st, neg, expr);
                ExprInfo {
                    lin: checked,
                    ty: Some(Type::I64),
                    ..ExprInfo::none()
                }
            }
            ExprKind::UnOp(UnOp::Not, inner) => {
                let _ = self.verify_expr(f, inner, st);
                ExprInfo::with_ty(Type::Bool)
            }
            ExprKind::BinOp(BinOp::And, l, r) | ExprKind::BinOp(BinOp::Or, l, r) => {
                let _ = self.verify_expr(f, l, st);
                let mut rhs_st = st.clone();
                if let Some(lf) = self.expr_to_formula(l, st, &HashMap::new()) {
                    if matches!(op_kind_of(expr), Some(BinOp::And)) {
                        rhs_st.path_conds.push(lf);
                    } else {
                        rhs_st.path_conds.push(Formula::not(lf));
                    }
                }
                let _ = self.verify_expr(f, r, &mut rhs_st);
                for (k, (_, _, pre_s)) in &st.linear_state {
                    if let Some((_, _, post_s)) = rhs_st.linear_state.get(k) {
                        if !pre_s.same_state(post_s) {
                            self.emit_fn_diag(
                                f,
                                "E_LINEAR_BRANCH_DIVERGE",
                                &expr.span,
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
                    st.ssa_map.insert(k.clone(), hv.clone());
                    self.assume_range_for_ssa_key(st, &k, &hv);
                }
                // Propagate any buffer freed on RHS of `&&`/`||`
                for fb in &rhs_st.freed_bufs {
                    if st.var_types.contains_key(fb) || st.buf_caps.contains_key(fb) {
                        st.mark_buf_freed(fb);
                    }
                }
                st.proven_obligations += rhs_st.proven_obligations - st.proven_obligations;
                st.eliminated_bounds_checks += rhs_st.eliminated_bounds_checks - st.eliminated_bounds_checks;
                st.eliminated_div_checks += rhs_st.eliminated_div_checks - st.eliminated_div_checks;
                ExprInfo::with_ty(Type::Bool)
            }
            ExprKind::BinOp(op, l, r) => {
                let le = self.verify_expr(f, l, st);
                let re = self.verify_expr(f, r, st);
                let lin = match op {
                    BinOp::Add => match (le, re) {
                        (Some(a), Some(b)) => self.check_i64_no_overflow(f, st, a.checked_add(&b), expr),
                        _ => None,
                    },
                    BinOp::Sub => match (le, re) {
                        (Some(a), Some(b)) => self.check_i64_no_overflow(f, st, a.checked_sub(&b), expr),
                        _ => None,
                    },
                    BinOp::Mul => match (le, re) {
                        (Some(a), Some(b)) => {
                            if let Some(c) = a.as_const() {
                                self.check_i64_no_overflow(f, st, b.checked_scale(c), expr)
                            } else if let Some(c) = b.as_const() {
                                self.check_i64_no_overflow(f, st, a.checked_scale(c), expr)
                            } else {
                                let tmp = st.fresh("mul");
                                st.assume_i64_range(&tmp);
                                // DX #4: Nonlinear `a * b` interval propagation into SMT!
                                let mut propagated_bounds = false;
                                if let (Some((a_lo, a_hi)), Some((b_lo, b_hi))) = (
                                    extract_lin_bounds(&st.path_conds, &a),
                                    extract_lin_bounds(&st.path_conds, &b),
                                ) {
                                    if let (Some(p1), Some(p2), Some(p3), Some(p4)) = (
                                        a_lo.checked_mul(b_lo),
                                        a_lo.checked_mul(b_hi),
                                        a_hi.checked_mul(b_lo),
                                        a_hi.checked_mul(b_hi),
                                    ) {
                                        let min_p = p1.min(p2).min(p3).min(p4);
                                        let max_p = p1.max(p2).max(p3).max(p4);
                                        if min_p >= i64::MIN as i128 && max_p <= i64::MAX as i128 {
                                            st.path_conds.push(Formula::ge(
                                                LinExpr::var(&tmp),
                                                LinExpr::constant(min_p),
                                            ));
                                            st.path_conds.push(Formula::le(
                                                LinExpr::var(&tmp),
                                                LinExpr::constant(max_p),
                                            ));
                                            propagated_bounds = true;
                                        }
                                    }
                                }
                                if !propagated_bounds {
                                    let safe_max: i128 = 3_037_000_499;
                                    let a_safe = prove_implication(
                                        &st.path_conds,
                                        &Formula::And(vec![
                                            Formula::ge(a.clone(), LinExpr::constant(0)),
                                            Formula::le(a, LinExpr::constant(safe_max)),
                                        ]),
                                    )
                                    .is_ok();
                                    let b_safe = prove_implication(
                                        &st.path_conds,
                                        &Formula::And(vec![
                                            Formula::ge(b.clone(), LinExpr::constant(0)),
                                            Formula::le(b, LinExpr::constant(safe_max)),
                                        ]),
                                    )
                                    .is_ok();
                                    if a_safe && b_safe {
                                        st.path_conds.push(Formula::ge(LinExpr::var(&tmp), LinExpr::constant(0)));
                                    } else {
                                        self.emit_fn_diag(
                                            f,
                                            "E_INT_OVERFLOW",
                                            &expr.span,
                                            format!(
                                                "potential integer overflow in nonlinear multiplication `{}`",
                                                expr.to_source()
                                            ),
                                            Some("operands bounded so product fits in i64".to_string()),
                                            None,
                                            "add `req` / `inv` bounds on both operands so their product fits in i64".to_string(),
                                        );
                                    }
                                }
                                Some(LinExpr::var(tmp))
                            }
                        }
                        _ => None,
                    },
                    BinOp::Div | BinOp::Mod => {
                        if let Some(ref denom) = re {
                            let nz = Formula::ne(denom.clone(), LinExpr::constant(0));
                            let safe_trap = if let Some(ref num) = le {
                                Formula::And(vec![
                                    nz,
                                    Formula::Or(vec![
                                        Formula::ne(denom.clone(), LinExpr::constant(-1)),
                                        Formula::gt(num.clone(), LinExpr::constant(i64::MIN as i128)),
                                    ]),
                                ])
                            } else {
                                Formula::And(vec![
                                    nz,
                                    Formula::ne(denom.clone(), LinExpr::constant(-1)),
                                ])
                            };
                            if self.check_obligation(
                                f,
                                st,
                                &safe_trap,
                                "E_DIV_BY_ZERO",
                                &format!("division/modulo trap possible (divisor == 0 or INT64_MIN / -1) for `{}`", r.to_source()),
                                Some(format!("{} != 0 && !({} == INT64_MIN && {} == -1)", r.to_source(), l.to_source(), r.to_source())),
                                &expr.span,
                                &format!("add precondition `req {} > 0` or guard `{} != 0` and avoid `INT64_MIN / -1`", r.to_source(), r.to_source()),
                            ) {
                                st.eliminated_div_checks += 1;
                            }
                        } else {
                            self.emit_fn_diag(
                                f,
                                "E_DIV_BY_ZERO",
                                &expr.span,
                                format!("cannot prove non-linear divisor `{}` != 0", r.to_source()),
                                Some(format!("{} != 0", r.to_source())),
                                None,
                                "guard divisor with explicit `if d > 0`".to_string(),
                            );
                        }
                        let tmp = st.fresh("div");
                        st.assume_i64_range(&tmp);
                        if matches!(op, BinOp::Mod) {
                            if let (Some(ref num), Some(ref denom)) = (&le, &re) {
                                let num_nn = prove_implication(&st.path_conds, &Formula::ge(num.clone(), LinExpr::constant(0))).is_ok();
                                // DX #1: Exact modulo bounds for positive constant divisor `c > 0` (and general positive divisor)
                                if let Some(c) = denom.as_const() {
                                    if c > 0 && num_nn {
                                        st.path_conds.push(Formula::ge(LinExpr::var(&tmp), LinExpr::constant(0)));
                                        st.path_conds.push(Formula::lt(LinExpr::var(&tmp), LinExpr::constant(c)));
                                        st.path_conds.push(Formula::le(LinExpr::var(&tmp), num.clone()));
                                    }
                                } else {
                                    let den_pos = prove_implication(&st.path_conds, &Formula::gt(denom.clone(), LinExpr::constant(0))).is_ok();
                                    if num_nn && den_pos {
                                        st.path_conds.push(Formula::ge(LinExpr::var(&tmp), LinExpr::constant(0)));
                                        st.path_conds.push(Formula::lt(LinExpr::var(&tmp), denom.clone()));
                                    }
                                }
                            }
                        } else if let (Some(ref num), Some(ref denom)) = (&le, &re) {
                            // DX #1: Exact QF_LIA Euclidean division axioms for positive constant divisor `0 < c <= 1_000_000_000`
                            let mut handled_const_div = false;
                            if let Some(c) = denom.as_const() {
                                if c > 0 && c <= 1_000_000_000 {
                                    if let (Some(cq), Some(cq_plus), Some(cq_minus)) = (
                                        LinExpr::var(&tmp).checked_scale(c),
                                        LinExpr::var(&tmp)
                                            .checked_scale(c)
                                            .and_then(|e| e.checked_add(&LinExpr::constant(c - 1))),
                                        LinExpr::var(&tmp)
                                            .checked_scale(c)
                                            .and_then(|e| e.checked_sub(&LinExpr::constant(c - 1))),
                                    ) {
                                        let num_nn = prove_implication(
                                            &st.path_conds,
                                            &Formula::ge(num.clone(), LinExpr::constant(0)),
                                        )
                                        .is_ok();
                                        if num_nn {
                                            st.path_conds.push(Formula::le(cq, num.clone()));
                                            st.path_conds.push(Formula::le(num.clone(), cq_plus));
                                            st.path_conds.push(Formula::ge(LinExpr::var(&tmp), LinExpr::constant(0)));
                                        } else {
                                            let num_np = prove_implication(
                                                &st.path_conds,
                                                &Formula::le(num.clone(), LinExpr::constant(0)),
                                            )
                                            .is_ok();
                                            if num_np {
                                                st.path_conds.push(Formula::ge(cq, num.clone()));
                                                st.path_conds.push(Formula::ge(num.clone(), cq_minus));
                                                st.path_conds.push(Formula::le(LinExpr::var(&tmp), LinExpr::constant(0)));
                                            } else {
                                                st.path_conds.push(Formula::Or(vec![
                                                    Formula::And(vec![
                                                        Formula::ge(num.clone(), LinExpr::constant(0)),
                                                        Formula::le(cq.clone(), num.clone()),
                                                        Formula::le(num.clone(), cq_plus),
                                                        Formula::ge(LinExpr::var(&tmp), LinExpr::constant(0)),
                                                    ]),
                                                    Formula::And(vec![
                                                        Formula::lt(num.clone(), LinExpr::constant(0)),
                                                        Formula::ge(cq, num.clone()),
                                                        Formula::ge(num.clone(), cq_minus),
                                                        Formula::le(LinExpr::var(&tmp), LinExpr::constant(0)),
                                                    ]),
                                                ]));
                                            }
                                        }
                                        handled_const_div = true;
                                    }
                                }
                            }
                            if !handled_const_div {
                                let num_nn = prove_implication(&st.path_conds, &Formula::ge(num.clone(), LinExpr::constant(0))).is_ok();
                                let den_pos = prove_implication(&st.path_conds, &Formula::gt(denom.clone(), LinExpr::constant(0))).is_ok();
                                if num_nn && den_pos {
                                    st.path_conds.push(Formula::ge(LinExpr::var(&tmp), LinExpr::constant(0)));
                                    st.path_conds.push(Formula::le(LinExpr::var(&tmp), num.clone()));
                                }
                            }
                        }
                        Some(LinExpr::var(tmp))
                    }
                    BinOp::BitAnd => {
                        let tmp = st.fresh("band");
                        st.assume_i64_range(&tmp);
                        if let Some(ref b) = re {
                            if let Some(mask) = b.as_const() {
                                if mask >= 0 {
                                    st.path_conds.push(Formula::ge(LinExpr::var(&tmp), LinExpr::constant(0)));
                                    st.path_conds.push(Formula::le(LinExpr::var(&tmp), LinExpr::constant(mask)));
                                }
                            }
                        }
                        Some(LinExpr::var(tmp))
                    }
                    BinOp::Shl | BinOp::Shr => {
                        // WORD v2.0 soundness hardening: require SMT proof 0 <= rhs && rhs < 64!
                        if let Some(ref shift_amt) = re {
                            let shift_goal = Formula::And(vec![
                                Formula::ge(shift_amt.clone(), LinExpr::constant(0)),
                                Formula::lt(shift_amt.clone(), LinExpr::constant(64)),
                            ]);
                            self.check_obligation(
                                f,
                                st,
                                &shift_goal,
                                "E_SHIFT_OVERFLOW",
                                &format!("shift amount `{}` out of bounds [0, 64) in `{}`", r.to_source(), expr.to_source()),
                                Some(format!("0 <= {} && {} < 64", r.to_source(), r.to_source())),
                                &expr.span,
                                &format!("add `req {0} >= 0 && {0} < 64` or mask shift amount with `({0} & 63)`", r.to_source()),
                            );
                        } else {
                            self.emit_fn_diag(
                                f,
                                "E_SHIFT_OVERFLOW",
                                &expr.span,
                                format!("cannot prove non-linear shift amount `{}` is in [0, 64)", r.to_source()),
                                Some(format!("0 <= {} && {} < 64", r.to_source(), r.to_source())),
                                None,
                                format!("mask shift amount with `({} & 63)` or prove `0 <= rhs && rhs < 64`", r.to_source()),
                            );
                        }
                        let tmp = st.fresh("bit");
                        st.assume_i64_range(&tmp);
                        if matches!(op, BinOp::Shr) {
                            if let Some(ref a) = le {
                                let a_nn = prove_implication(&st.path_conds, &Formula::ge(a.clone(), LinExpr::constant(0))).is_ok();
                                if a_nn {
                                    st.path_conds.push(Formula::ge(LinExpr::var(&tmp), LinExpr::constant(0)));
                                    st.path_conds.push(Formula::le(LinExpr::var(&tmp), a.clone()));
                                }
                            }
                        }
                        Some(LinExpr::var(tmp))
                    }
                    BinOp::BitOr | BinOp::BitXor => {
                        let tmp = st.fresh("bit");
                        st.assume_i64_range(&tmp);
                        Some(LinExpr::var(tmp))
                    }
                    _ => None,
                };
                let res_ty = match op {
                    BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => Type::Bool,
                    _ => Type::I64,
                };
                ExprInfo {
                    lin,
                    ty: Some(res_ty),
                    ..ExprInfo::none()
                }
            }
            ExprKind::ArrayLit(elems) => {
                let mut elem_ty = Type::I64;
                for (i, el) in elems.iter().enumerate() {
                    let info = self.verify_expr_info(f, el, st);
                    if i == 0 {
                        if let Some(t) = info.ty {
                            elem_ty = t;
                        }
                    }
                }
                ExprInfo::with_ty(Type::Array(Box::new(elem_ty), elems.len()))
            }
            ExprKind::ArrayRepeat(val, n) => {
                let val_info = self.verify_expr_info(f, val, st);
                let elem_ty = val_info.ty.unwrap_or(Type::I64);
                ExprInfo::with_ty(Type::Array(Box::new(elem_ty), *n))
            }
            ExprKind::ArrayRepeatConst(val, const_name) => {
                let val_info = self.verify_expr_info(f, val, st);
                let elem_ty = val_info.ty.unwrap_or(Type::I64);
                match self.const_env.get(const_name) {
                    Some(ConstVal::Int(n)) if *n >= 0 && (*n as i128) <= MAX_SLICE_LEN => {
                        ExprInfo::with_ty(Type::Array(Box::new(elem_ty), *n as usize))
                    }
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
                match arr_info.ty {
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
                        let elem = st.fresh("elem");
                        self.assume_range_for_type(st, &elem_ty, &elem);
                        ExprInfo::with_lin(LinExpr::var(elem), *elem_ty)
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
                        if let (Some(idx_e), Some(slen)) = (idx_info.lin, arr_info.slice_len) {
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
                        let elem = st.fresh("slice_elem");
                        self.assume_range_for_type(st, &elem_ty, &elem);
                        let slice_len = if matches!(*elem_ty, Type::Slice(_)) {
                            let l = st.fresh("nested_slice_len");
                            st.assume_slice_len_range(&l);
                            Some(LinExpr::var(l))
                        } else {
                            None
                        };
                        ExprInfo {
                            lin: Some(LinExpr::var(elem)),
                            ty: Some(*elem_ty),
                            slice_len,
                            is_view: arr_info.is_view,
                            ..ExprInfo::none()
                        }
                    }
                    _ => {
                        let elem = st.fresh("elem");
                        st.assume_i64_range(&elem);
                        ExprInfo::with_lin(LinExpr::var(elem), Type::I64)
                    }
                }
            }
            ExprKind::Call { callee, args } => {
                let mut arg_infos = Vec::with_capacity(args.len());
                for a in args {
                    arg_infos.push(self.verify_expr_info(f, a, st));
                }
                let arg_lins: Vec<Option<LinExpr>> = arg_infos.iter().map(|i| i.lin.clone()).collect();

                // Explicit 64-bit wrapping arithmetic intrinsics
                if matches!(callee.as_str(), "wrapping_add" | "wrapping_sub" | "wrapping_mul") && args.len() == 2 {
                    let r = st.fresh("wrap");
                    st.assume_i64_range(&r);
                    return ExprInfo::with_lin(LinExpr::var(r), Type::I64);
                }

                if callee == "min" && args.len() == 2 {
                    let r = st.fresh("min");
                    st.assume_i64_range(&r);
                    if let (Some(a), Some(b)) = (&arg_lins[0], &arg_lins[1]) {
                        st.path_conds.push(Formula::Or(vec![
                            Formula::And(vec![Formula::le(a.clone(), b.clone()), Formula::eq(LinExpr::var(&r), a.clone())]),
                            Formula::And(vec![Formula::gt(a.clone(), b.clone()), Formula::eq(LinExpr::var(&r), b.clone())]),
                        ]));
                    }
                    return ExprInfo::with_lin(LinExpr::var(r), Type::I64);
                }
                if callee == "max" && args.len() == 2 {
                    let r = st.fresh("max");
                    st.assume_i64_range(&r);
                    if let (Some(a), Some(b)) = (&arg_lins[0], &arg_lins[1]) {
                        st.path_conds.push(Formula::Or(vec![
                            Formula::And(vec![Formula::ge(a.clone(), b.clone()), Formula::eq(LinExpr::var(&r), a.clone())]),
                            Formula::And(vec![Formula::lt(a.clone(), b.clone()), Formula::eq(LinExpr::var(&r), b.clone())]),
                        ]));
                    }
                    return ExprInfo::with_lin(LinExpr::var(r), Type::I64);
                }
                if callee == "sat_sub" && args.len() == 2 {
                    let r = st.fresh("satsub");
                    st.assume_i64_range(&r);
                    if let (Some(a), Some(b)) = (&arg_lins[0], &arg_lins[1]) {
                        if let Some(diff) = a.checked_sub(b) {
                            let no_ovf = Formula::Or(vec![
                                Formula::lt(a.clone(), b.clone()),
                                Formula::le(diff.clone(), LinExpr::constant(i64::MAX as i128)),
                            ]);
                            self.check_obligation(
                                f,
                                st,
                                &no_ovf,
                                "E_INT_OVERFLOW",
                                &format!("signed 64-bit overflow possible in `sat_sub({}, {})`", args[0].to_source(), args[1].to_source()),
                                Some(format!("{} < {} || {} - {} <= INT64_MAX", args[0].to_source(), args[1].to_source(), args[0].to_source(), args[1].to_source())),
                                &expr.span,
                                "ensure second argument to `sat_sub` is non-negative (`req b >= 0`)",
                            );
                            st.path_conds.push(Formula::Or(vec![
                                Formula::And(vec![Formula::ge(a.clone(), b.clone()), Formula::eq(LinExpr::var(&r), diff)]),
                                Formula::And(vec![Formula::lt(a.clone(), b.clone()), Formula::eq(LinExpr::var(&r), LinExpr::constant(0))]),
                            ]));
                        }
                    }
                    return ExprInfo::with_lin(LinExpr::var(r), Type::I64);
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

                if callee == "io.println"
                    || callee == "io.print"
                    || callee == "io.write_str"
                    || callee == "io.write_slice"
                    || callee == "io.write"
                    || callee == "io.print_i64"
                {
                    if matches!(
                        self.target.as_str(),
                        "baremetal-x64" | "wasm32" | "macos-arm64" | "ios-arm64"
                    ) {
                        self.emit_fn_diag(
                            f,
                            "E_TARGET_UNSUPPORTED",
                            &expr.span,
                            format!("`{}` is not supported on target `{}`", callee, self.target),
                            Some(format!("target {} excludes host io.*", self.target)),
                            None,
                            "use pure return values / verified Slice buffers or platform host bridge on baremetal/wasm/apple-object targets".to_string(),
                        );
                    }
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
                    if matches!(
                        self.target.as_str(),
                        "baremetal-x64" | "wasm32" | "macos-arm64" | "ios-arm64"
                    ) {
                        self.emit_fn_diag(
                            f,
                            "E_TARGET_UNSUPPORTED",
                            &expr.span,
                            format!("`{}` is unsupported on target `{}`", callee, self.target),
                            Some(format!("target {} excludes host clock.*", self.target)),
                            None,
                            "use `hw.rdtsc()` on baremetal-x64 or inject timestamps as function arguments".to_string(),
                        );
                    }
                    self.require_effect(f, "clock", callee, &expr.span);
                    let r = st.fresh("ns");
                    st.assume_i64_range(&r);
                    st.path_conds.push(Formula::ge(LinExpr::var(&r), LinExpr::constant(0)));
                    return ExprInfo::with_lin(LinExpr::var(r), Type::I64);
                }
                if callee.starts_with("mem.") {
                    if self.target == "wasm32" {
                        self.emit_fn_diag(
                            f,
                            "E_TARGET_UNSUPPORTED",
                            &expr.span,
                            format!("raw memory intrinsic `{}` is not supported on target `wasm32`", callee),
                            Some("target wasm32 excludes mem.*".to_string()),
                            None,
                            "use verified fixed arrays `[i64; N]`, `Slice<u8>`, or structs on wasm32".to_string(),
                        );
                    } else if matches!(
                        self.target.as_str(),
                        "baremetal-x64" | "macos-arm64" | "ios-arm64"
                    ) && (callee == "mem.alloc" || callee == "mem.free")
                    {
                        self.emit_fn_diag(
                            f,
                            "E_TARGET_UNSUPPORTED",
                            &expr.span,
                            format!("`{}` invokes OS allocation syscall and is forbidden on `{}`", callee, self.target),
                            Some(format!("target {} excludes OS mmap/munmap syscalls", self.target)),
                            None,
                            "use stack arrays/structs, caller-owned `Slice<T>`, or `slice.from_array`".to_string(),
                        );
                    }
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
                                st.buf_caps.get(bname).cloned()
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
                        if callee == "mem.store_u8" && args.len() >= 3 {
                            self.check_u8_narrowing(f, st, &arg_infos[2], &args[2], &args[2].span);
                        }
                    } else {
                        self.require_effect(f, "mem", callee, &expr.span);
                    }
                    let r = st.fresh("mem");
                    st.assume_i64_range(&r);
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
                    if !matches!(
                        self.target.as_str(),
                        "linux-x64" | "linux-arm64" | "android-arm64"
                    ) {
                        self.emit_fn_diag(
                            f,
                            "E_TARGET_UNSUPPORTED",
                            &expr.span,
                            format!("POSIX filesystem intrinsic `{}` is forbidden on target `{}`", callee, self.target),
                            Some(format!("target {} has no Linux POSIX fs.* ABI", self.target)),
                            None,
                            "restrict `fs.*` calls to linux-x64/linux-arm64/android-arm64 targets".to_string(),
                        );
                    }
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
                    if !matches!(
                        self.target.as_str(),
                        "linux-x64" | "linux-arm64" | "android-arm64"
                    ) {
                        self.emit_fn_diag(
                            f,
                            "E_TARGET_UNSUPPORTED",
                            &expr.span,
                            format!("POSIX network intrinsic `{}` is forbidden on target `{}`", callee, self.target),
                            Some(format!("target {} has no Linux POSIX net.* ABI", self.target)),
                            None,
                            "restrict `net.*` calls to linux-x64/linux-arm64/android-arm64 targets".to_string(),
                        );
                    }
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
                    if !matches!(
                        self.target.as_str(),
                        "linux-x64" | "linux-arm64" | "android-arm64"
                    ) {
                        self.emit_fn_diag(
                            f,
                            "E_TARGET_UNSUPPORTED",
                            &expr.span,
                            format!("POSIX/Linux OS syscall `{}` is forbidden on target `{}`", callee, self.target),
                            Some(format!("target {} has no Linux os.* ABI", self.target)),
                            None,
                            "isolate OS calls behind linux-x64/linux-arm64/android-arm64 modules".to_string(),
                        );
                    }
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
                let resolved_sig = self.resolve_callee_sig(f, callee);

                if let Some(sig) = resolved_sig {
                    // Cross-crate visibility check (only when both caller & callee belong to named crates)
                    if !f.crate_name.is_empty()
                        && !sig.crate_name.is_empty()
                        && f.crate_name != sig.crate_name
                        && !sig.is_pub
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

                    // Direct effect check
                    for req_eff in &sig.effects {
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
                    }

                    // Per-crate capability budget check for EVERY direct + transitive effect of callee!
                    let callee_key = fn_canonical_key(sig);
                    let mut all_callee_effs: BTreeSet<String> = sig.effects.iter().cloned().collect();
                    if let Some(trans) = self.fn_trans_effects.get(&callee_key) {
                        all_callee_effs.extend(trans.iter().cloned());
                    }
                    for req_eff in all_callee_effs {
                        self.check_crate_cap_budget(f, &req_eff, Some(callee), &expr.span);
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
                    let mut mutated_struct_args: Vec<(String, String, String, usize)> = Vec::new();
                    let mut any_view_slice_arg = false;
                    let mut any_view_struct_arg = false;
                    let mut any_view_enum_arg = false;

                    let mut subst = HashMap::new();
                    for (i, (param, arg)) in sig.params.iter().zip(args.iter()).enumerate() {
                        let p_ty = self.resolve_type(&param.ty, &sig.name, &sig.crate_name, &param.span);
                        if let Some(ref le) = arg_lins[i] {
                            subst.insert(param.name.clone(), le.clone());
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
                        if p_ty == Type::U8 {
                            self.check_u8_narrowing(f, st, &arg_infos[i], arg, &arg.span);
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
                        }
                        if let Type::Struct(sname) = &p_ty {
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
                                    mutated_struct_args.push((arg_path.clone(), param.name.clone(), sname.clone(), i));
                                }
                                self.bind_struct_arg_subst(st, &arg_path, &param.name, sname, &mut subst, 0);
                            } else if let ExprKind::StructLit { name: lit_name, fields: lit_fields } = &arg.kind {
                                self.bind_struct_lit_subst(st, &param.name, lit_name, lit_fields, &mut subst, 0);
                            }
                        }
                        if let Type::Enum(_) = &p_ty {
                            if arg_infos[i].is_view {
                                any_view_enum_arg = true;
                                if param.ownership != Ownership::View {
                                    self.emit_fn_diag(
                                        f,
                                        "E_VIEW_MUTATE",
                                        &arg.span,
                                        format!(
                                            "cannot pass enum `{}` carrying a read-only `view` payload into mutable parameter `{}` of `{}`",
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
                            if let Some(ref le) = arg_lins[i] {
                                let mut p_subst = subst.clone();
                                p_subst.insert("v".to_string(), le.clone());
                                match self.expr_to_formula(p_ref, st, &p_subst) {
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

                    for req in &sig.requires {
                        match self.expr_to_formula(req, st, &subst) {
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
                            if let Some(call_dec) = self.expr_to_lin(callee_dec, st, &subst) {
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

                    // Invalidate any buffer argument that the callee frees via `mem.free`.
                    if let Some(freed_idxs) = self.fn_frees_params.get(&callee_key).cloned() {
                        for idx in freed_idxs {
                            if let Some(Expr { kind: ExprKind::Var(bname), span: aspan }) = args.get(idx) {
                                if st.freed_bufs.contains(bname) {
                                    self.emit_fn_diag(
                                        f,
                                        "E_USE_AFTER_FREE",
                                        aspan,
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
                        }
                    }

                    // Invalidate caller field SSA for every mutable struct argument passed by pointer,
                    // AND bind post-call `ens_subst` to the NEW post-call SSA!
                    let mut ens_subst = subst;
                    for (av, param_name, sname, param_idx) in mutated_struct_args {
                        self.havoc_struct_fields_with_subst(st, &av, &param_name, &sname, &mut ens_subst, 0);
                        if let Some(ro_rels) = self
                            .fn_writes_ro_to_param_fields
                            .get(&callee_key)
                            .and_then(|m| m.get(&param_idx))
                        {
                            for rel in ro_rels {
                                st.view_fields.insert(format!("{}.{}", av, rel));
                            }
                        }
                        if any_stack_arg {
                            let mut all_slices = BTreeSet::new();
                            collect_all_struct_slice_fields(&sname, "", &self.structs, &mut all_slices, 0);
                            if !all_slices.is_empty() {
                                for rel in &all_slices {
                                    st.stack_slices.insert(format!("{}.{}", av, rel));
                                }
                                let root = av.split('.').next().unwrap_or(&av);
                                if f.params.iter().any(|p| p.name == root) {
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
                        }
                    }

                    let callee_ret_ty = self.resolve_type(&sig.ret_ty, &sig.name, &sig.crate_name, &sig.span);
                    let ret_var = st.fresh(&format!("ret_{}", callee));
                    self.assume_range_for_type(st, &callee_ret_ty, &ret_var);
                    ens_subst.insert("ret".to_string(), LinExpr::var(&ret_var));
                    ens_subst.insert("v".to_string(), LinExpr::var(&ret_var));

                    let ret_slice_len = if matches!(callee_ret_ty, Type::Slice(_)) {
                        let rlen_var = st.fresh(&format!("ret_{}.len", callee));
                        st.assume_slice_len_range(&rlen_var);
                        ens_subst.insert("ret.len".to_string(), LinExpr::var(&rlen_var));
                        ens_subst.insert("v.len".to_string(), LinExpr::var(&rlen_var));
                        Some(LinExpr::var(rlen_var))
                    } else {
                        None
                    };

                    // Opus #3: Bind `ret.<field>` SSAs for struct-returning calls so callers inherit `ens ret.<field>`!
                    let mut ret_struct_field_ssas = BTreeMap::new();
                    if let Type::Struct(ref ret_sname) = callee_ret_ty {
                        self.create_ret_struct_field_ssas(
                            st,
                            &ret_var,
                            "",
                            ret_sname,
                            &mut ens_subst,
                            &mut ret_struct_field_ssas,
                            0,
                        );
                    }

                    if let Some(ref rref) = sig.ret_refinement {
                        if let Some(fact) = self.expr_to_formula(rref, st, &ens_subst) {
                            st.path_conds.push(fact);
                        }
                    }
                    for ens in &sig.ensures {
                        if let Some(fact) = self.expr_to_formula(ens, st, &ens_subst) {
                            st.path_conds.push(fact);
                        }
                    }

                    // Mythos #1: Mark returned Slice as immutable `Ownership::View` if callee may return
                    // `.rodata` or a `view` slice (regardless of whether `eff { mem }` is declared!),
                    // OR if any argument was a `view` slice or struct containing `view` fields!
                    let ret_is_view = (matches!(callee_ret_ty, Type::Slice(_))
                        && (self.fn_returns_ro_slice.get(&callee_key) == Some(&true)
                            || any_view_slice_arg
                            || any_view_struct_arg
                            || any_view_enum_arg))
                        || (matches!(callee_ret_ty, Type::Enum(_))
                            && (self.fn_returns_ro_enum.get(&callee_key) == Some(&true)
                                || any_view_slice_arg
                                || any_view_struct_arg
                                || any_view_enum_arg));
                    let ret_ro_struct_fields = if matches!(callee_ret_ty, Type::Struct(_)) {
                        self.fn_returns_ro_struct_fields
                            .get(&callee_key)
                            .cloned()
                            .unwrap_or_default()
                    } else {
                        BTreeSet::new()
                    };

                    let ret_is_stack_slice = any_stack_arg
                        && match &callee_ret_ty {
                            Type::Slice(_) => true,
                            Type::Enum(ename) => {
                                enum_may_contain_slice(ename, &self.structs, &self.enums, 0)
                            }
                            _ => false,
                        };
                    let mut ret_stack_struct_fields = BTreeSet::new();
                    if any_stack_arg {
                        if let Type::Struct(ref ret_sname) = callee_ret_ty {
                            collect_all_struct_slice_fields(
                                ret_sname,
                                "",
                                &self.structs,
                                &mut ret_stack_struct_fields,
                                0,
                            );
                        }
                    }

                    ExprInfo {
                        lin: Some(LinExpr::var(ret_var)),
                        ty: Some(callee_ret_ty),
                        slice_len: ret_slice_len,
                        is_view: ret_is_view,
                        ro_struct_fields: ret_ro_struct_fields,
                        struct_field_ssas: ret_struct_field_ssas,
                        buf_origins: BTreeSet::new(),
                        is_freed_slice: false,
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

}
