use crate::state::{ExprInfo, ResourceStatus, VerifyState};
use crate::UnitCx;
use std::collections::BTreeSet;
use word_ast::ast::*;
use word_smt::LinExpr;

impl<'a> UnitCx<'_, 'a> {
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
        let ExprKind::Var(name) = &value.kind else {
            return;
        };
        let Some((rname, own, status)) = st.linear_state.get(name).cloned() else {
            return;
        };
        if own != Ownership::Own {
            self.emit_fn_diag(
                f,
                "E_VIEW_MOVE",
                &value.span,
                format!(
                    "cannot move borrowed linear value '{}' into a struct field",
                    name
                ),
                Some(format!("own {}", name)),
                "store an `own` value".to_string(),
            );
        }
        if let ResourceStatus::Live(current) = status {
            if let Type::Resource {
                name: exp_r,
                state: exp_s,
            } = target
            {
                if *exp_r != rname || *exp_s != current {
                    self.emit_fn_diag(
                        f,
                        "E_STATE_MISMATCH",
                        &value.span,
                        format!("expected {}@{}, got {}@{}", exp_r, exp_s, rname, current),
                        Some(format!("{}@{}", exp_r, exp_s)),
                        format!("transition `{}` to `{}` first", name, exp_s),
                    );
                }
            }
            st.linear_state.insert(
                name.clone(),
                (rname, own, ResourceStatus::Consumed(value.span.line)),
            );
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
                    format!(
                        "use-after-free: `{}` was already released before being stored",
                        name
                    ),
                    Some(format!("`{}` live", name)),
                    "move each buffer into exactly one droppable owner".to_string(),
                );
            }
        }
        for name in absorbed {
            st.mark_buf_freed(&name);
        }
    }

    pub(crate) fn drop_may_free(&self, ty: &Type, depth: usize) -> bool {
        if depth > 16 {
            return true;
        }
        if let Type::Struct(n) | Type::Enum(n) | Type::Generic { name: n, .. } = ty {
            if let Some(decl) = self.drop_info.decl(n) {
                if let Some(summary) = self
                    .view
                    .program
                    .summaries
                    .drop_summary(&decl.crate_name, &decl.type_name)
                {
                    if summary.frees_params.contains(&0)
                        || summary.memory.frees.contains(&0)
                        || summary.opaque_inputs.contains(&0)
                    {
                        return true;
                    }
                } else if decl.effects.iter().any(|e| e == "mem" || e == "raw_mem") {
                    return true;
                }
            }
        }
        let members: Vec<Type> = match ty {
            Type::Struct(n) => self
                .structs
                .get(n)
                .into_iter()
                .flatten()
                .map(|(_, t, _)| t.clone())
                .collect(),
            Type::Enum(n) => self
                .enums
                .get(n)
                .into_iter()
                .flat_map(|m| m.values().filter_map(|v| v.payload.clone()))
                .collect(),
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
            Type::Array(e, _) | Type::NamedArray(e, _) => {
                self.ty_contains_slice_of_slice_rec(e, visiting)
            }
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
                if args
                    .iter()
                    .any(|a| self.ty_contains_slice_of_slice_rec(a, visiting))
                {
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
                if args
                    .iter()
                    .any(|a| self.ty_can_carry_slice_rec(a, visiting))
                {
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
                    self.collect_all_struct_slice_fields_generic(
                        sub,
                        &[],
                        "",
                        &mut ro_struct_fields,
                    );
                }
                if container_info.is_stack_slice {
                    self.collect_all_struct_slice_fields_generic(
                        sub,
                        &[],
                        "",
                        &mut stack_struct_fields,
                    );
                }
            }
            Type::Generic { name: sub, args } if self.structs.contains_key(sub) => {
                if container_info.is_view {
                    self.collect_all_struct_slice_fields_generic(
                        sub,
                        args,
                        "",
                        &mut ro_struct_fields,
                    );
                }
                if container_info.is_stack_slice {
                    self.collect_all_struct_slice_fields_generic(
                        sub,
                        args,
                        "",
                        &mut stack_struct_fields,
                    );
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
                "store a mutable heap-backed slice instead of a read-only `view` or string literal"
                    .to_string(),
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
                "use a caller-provided slice or heap buffer instead of `slice.from_array`"
                    .to_string(),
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

    pub(crate) fn has_compatible_stack_arg(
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
}
