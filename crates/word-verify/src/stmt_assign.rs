use crate::escape::StorePath;
use crate::smt_bridge::Obligation;
use crate::state::{ResourceStatus, VerifyState};
use crate::struct_ssa::StructTy;
use crate::summary::{field_path, place_root_var};
use crate::UnitCx;
use std::collections::BTreeSet;
use word_ast::ast::*;
use word_smt::{Formula, LinExpr};

impl<'a> UnitCx<'_, 'a> {
    pub(crate) fn forget_loan_source(&mut self, f: &FnDecl, st: &mut VerifyState, value: &Expr) {
        let Some(root) = place_root_var(value) else {
            return;
        };
        let path = field_path(value).unwrap_or_else(|| root.to_owned());
        if let Some(n) = self.invariant_owner(st, value) {
            self.emit_fn_diag(
                f,
                "E_TYPE_INV",
                &value.span,
                format!("cannot borrow part of invariant-bearing `{n}` for writing"),
                None,
                "borrow the complete value".into(),
            );
        }
        self.invalidate_cells(st);
        self.havoc_aliases(st, root);
        self.havoc_array(st, root);
        st.terms.borrow_mut().disturb(root);
        let Some(ty) = self.resolve_ssa_key_type(st, &path) else {
            return;
        };
        let fresh = st.fresh(&path);
        st.bind_ssa(path.clone(), fresh.clone());
        match ty {
            Type::Struct(ref n) => self.havoc_struct_fields(st, &path, n, 0),
            Type::Generic { ref name, ref args } if self.structs.contains_key(name) => {
                self.havoc_struct_fields_generic(st, &path, name, args, 0)
            }
            _ => self.assume_range_for_type(st, &ty, &fresh),
        }
    }

    pub(crate) fn scalar_writeback(
        &self,
        f: &FnDecl,
        st: &VerifyState,
        name: &str,
    ) -> Option<String> {
        self.scalar_writeback_at(f, st, name, &self.facts.path)
    }

    pub(crate) fn scalar_writeback_at(
        &self,
        f: &FnDecl,
        st: &VerifyState,
        name: &str,
        path: &word_own::HirPath,
    ) -> Option<String> {
        if st.var_ownership.get(name) != Some(&Ownership::Inout) {
            return None;
        }
        let id = st.locals.get(name)?.0;
        let source = st.ssa_map.get(&format!("$scalar_loan:{id}"))?;
        if st.ssa_map.get(&format!("$scalar_origin:{id}"))? != &st.current_ssa(source) {
            return None;
        }
        let mut block = f.body.as_slice();
        let mut parent = word_own::HirPath::default();
        let mut writes = BTreeSet::new();
        for step in path.ordinals().chunks(2) {
            let at = step[0] as usize;
            let stmt = block.get(at)?;
            for (i, next) in block.iter().enumerate().skip(at + 1) {
                self.collect_stmt_mutations(f, next, Some(&parent.child(i)), &mut writes);
                if writes.contains(name) {
                    return None;
                }
            }
            if let Some(&branch) = step.get(1) {
                if matches!(stmt.kind, StmtKind::While { .. }) {
                    return None;
                }
                block = *word_cap::items::child_blocks(stmt).get(branch as usize)?;
                parent = parent.child(at).child(branch as usize);
            }
        }
        Some(source.clone())
    }

    #[inline(never)]
    pub(crate) fn assign(&mut self, f: &FnDecl, stmt: &Stmt, st: &mut VerifyState) -> bool {
        let StmtKind::Assign { name, value } = &stmt.kind else {
            return false;
        };
        let var_ty = st.var_types.get(name).cloned();
        if matches!(value.kind, ExprKind::Call { .. }) {
            self.snapshot_nullary_capture(st);
        }
        let mut val_info = self.verify_value(f, value, var_ty.as_ref().unwrap_or(&Type::Infer), st);

        // Linear resource leak / move check on assignment
        let is_self_assign = matches!(&value.kind, ExprKind::Var(src) if src == name);
        if !is_self_assign {
            if let Some((old_r, Ownership::Own, ResourceStatus::Live(old_s))) =
                st.linear_state.get(name).cloned()
            {
                self.emit_fn_diag(
                    f,
                    "E_RESOURCE_LEAK",
                    &stmt.span,
                    format!(
                        "linear resource leak: overwriting unconsumed `{}: {}@{}`",
                        name, old_r, old_s
                    ),
                    Some(format!(
                        "linear resource {} consumed before assignment",
                        name
                    )),
                    format!("consume `{}` before reassigning it", name),
                );
            }
            if let ExprKind::Var(src) = &value.kind {
                if let Some((sr, sown, sstat)) = st.linear_state.get(src).cloned() {
                    let target_own = st
                        .var_ownership
                        .get(name)
                        .copied()
                        .unwrap_or(Ownership::Own);
                    if sown != Ownership::Own && target_own == Ownership::Own {
                        self.emit_fn_diag(
                            f,
                            "E_VIEW_MOVE",
                            &stmt.span,
                            format!(
                                "cannot move borrowed resource '{}' into `own` variable '{}'",
                                src, name
                            ),
                            Some(format!("own {}", name)),
                            format!("assign an `own` resource to '{}'", name),
                        );
                    }
                    if let ResourceStatus::Live(ss) = sstat {
                        if target_own == Ownership::Own {
                            st.linear_state.insert(
                                src.clone(),
                                (sr.clone(), sown, ResourceStatus::Consumed(stmt.span.line)),
                            );
                        }
                        st.linear_state
                            .insert(name.clone(), (sr, target_own, ResourceStatus::Live(ss)));
                    } else {
                        st.linear_state
                            .insert(name.clone(), (sr, target_own, sstat));
                    }
                }
            } else if let Some(Type::Resource { name: rname, state }) = val_info.ty.as_ref() {
                let target_own = st
                    .var_ownership
                    .get(name)
                    .copied()
                    .unwrap_or(Ownership::Own);
                st.linear_state.insert(
                    name.clone(),
                    (
                        rname.clone(),
                        target_own,
                        ResourceStatus::Live(state.clone()),
                    ),
                );
            }
        }

        if let (Some(Type::Slice(ref elem)), ExprKind::Str(lit)) = (&var_ty, &value.kind) {
            if **elem == Type::U8 {
                val_info.ty = Some(Type::Slice(Box::new(Type::U8)));
                val_info.slice_len = Some(LinExpr::constant(lit.len() as i128));
                val_info.is_view = true;
            }
        }

        if let Some(ref target) = var_ty {
            self.check_flow(f, st, target, &val_info, value, &stmt.span);
        }

        self.check_caller_store(f, name, StorePath::Whole, &val_info, &stmt.span);
        let preserved =
            self.check_range_write(f, st, name, val_info.lin.as_ref(), &stmt.span, Some(value));

        if matches!(var_ty, Some(Type::Slice(_))) && val_info.is_view {
            // Prevent laundering a read-only `view` slice into a mutable slice variable!
            st.var_ownership.insert(name.clone(), Ownership::View);
        }

        let writeback = self.scalar_writeback(f, st, name);
        let ssa = st.fresh(name);
        st.bind_ssa(name.clone(), ssa.clone());
        if let Some(source) = writeback {
            st.bind_ssa(source, ssa.clone());
        }
        if let Some(ty) = &var_ty {
            self.bind_cells(st, name, ty, value, &val_info);
        }
        // SOUNDNESS FIX (Mythos v1.0.1): Reassigning a buffer var MUST invalidate its old tracked capacity!
        st.buf_caps.remove(name);
        st.freed_bufs.remove(name);
        if let ExprKind::Call { callee, args, .. } = &value.kind {
            if let Some(cap) = &val_info.alloc_bytes {
                st.buf_caps.insert(name.clone(), cap.clone());
            } else if callee == "os.argc" && args.is_empty() {
                st.argc_ssa = Some(ssa.clone());
            }
        } else if let ExprKind::Var(src_v) = &value.kind {
            if st.freed_bufs.contains(src_v) {
                st.freed_bufs.insert(name.clone());
            }
        }
        if let Some(ref lin) = val_info.lin {
            self.bind_local_value(st, &ssa, lin, var_ty.as_ref());
        }
        if preserved {
            if let Some(range) = st.persistent.get(name) {
                st.path_conds.push(range.contains(&LinExpr::var(&ssa)));
            }
        }
        match &var_ty {
            Some(Type::Slice(_)) => {
                let len_key = format!("{}.len", name);
                let len_ssa = st.fresh(&len_key);
                st.bind_ssa(len_key.clone(), len_ssa.clone());
                st.slice_len_keys.insert(len_key);
                st.assume_slice_len_range(&len_ssa);
                if let Some(ref slen) = val_info.slice_len {
                    st.equate(&len_ssa, slen.clone());
                }
                if !val_info.buf_origins.is_empty() {
                    st.slice_buf_origin
                        .insert(name.clone(), val_info.buf_origins.clone());
                } else {
                    st.slice_buf_origin.remove(name);
                }
                if val_info.is_freed_slice {
                    st.freed_slices.insert(name.clone());
                } else {
                    st.freed_slices.remove(name);
                }
                if val_info.is_stack_slice {
                    st.stack_slices.insert(name.clone());
                } else {
                    st.stack_slices.remove(name);
                }
                if let ExprKind::Call { callee, args, .. } = &value.kind {
                    if callee == "slice.from_array" {
                        if let Some(arg0) = args.first() {
                            if let Some(fp) = field_path(arg0) {
                                st.record_array_slice_alias(&fp, name);
                            } else if let Some(root) = place_root_var(arg0) {
                                st.record_array_slice_alias(root, name);
                            }
                        }
                    }
                }
            }
            Some(Type::Struct(sname)) => {
                self.bind_struct_value_ssa(f, st, name, sname, value, &val_info);
                let mut embedded = BTreeSet::new();
                crate::summary::collect_embedded_array_aliases(
                    value,
                    &st.array_slice_aliases,
                    &mut embedded,
                );
                for r in embedded {
                    if r != *name {
                        st.record_array_slice_alias(&r, name);
                    }
                }
            }
            Some(Type::Generic { name: sname, args }) if self.structs.contains_key(sname) => {
                self.bind_struct_value_ssa_generic(
                    f,
                    st,
                    name,
                    StructTy { name: sname, args },
                    value,
                    &val_info,
                );
                let mut embedded = BTreeSet::new();
                crate::summary::collect_embedded_array_aliases(
                    value,
                    &st.array_slice_aliases,
                    &mut embedded,
                );
                for r in embedded {
                    if r != *name {
                        st.record_array_slice_alias(&r, name);
                    }
                }
            }
            Some(Type::Enum(ename)) => {
                self.assume_enum_range(st, &ssa, ename);
                if val_info.is_view {
                    st.ro_enum_vars.insert(name.clone());
                } else {
                    st.ro_enum_vars.remove(name);
                }
                if !val_info.buf_origins.is_empty() {
                    st.slice_buf_origin
                        .insert(name.clone(), val_info.buf_origins.clone());
                } else {
                    st.slice_buf_origin.remove(name);
                }
                if val_info.is_freed_slice {
                    st.freed_slices.insert(name.clone());
                } else {
                    st.freed_slices.remove(name);
                }
                if val_info.is_stack_slice {
                    st.stack_slices.insert(name.clone());
                } else {
                    st.stack_slices.remove(name);
                }
            }
            Some(Type::Generic { name: ename, .. }) if self.enums.contains_key(ename) => {
                self.assume_enum_range(st, &ssa, ename);
                if val_info.is_view {
                    st.ro_enum_vars.insert(name.clone());
                } else {
                    st.ro_enum_vars.remove(name);
                }
                if !val_info.buf_origins.is_empty() {
                    st.slice_buf_origin
                        .insert(name.clone(), val_info.buf_origins.clone());
                } else {
                    st.slice_buf_origin.remove(name);
                }
                if val_info.is_freed_slice {
                    st.freed_slices.insert(name.clone());
                } else {
                    st.freed_slices.remove(name);
                }
                if val_info.is_stack_slice {
                    st.stack_slices.insert(name.clone());
                } else {
                    st.stack_slices.remove(name);
                }
            }
            Some(Type::Array(_, _) | Type::NamedArray(_, _)) => {
                if val_info.is_view {
                    st.ro_enum_vars.insert(name.clone());
                } else {
                    st.ro_enum_vars.remove(name);
                }
                if !val_info.buf_origins.is_empty() {
                    st.slice_buf_origin
                        .insert(name.clone(), val_info.buf_origins.clone());
                } else {
                    st.slice_buf_origin.remove(name);
                }
                if val_info.is_freed_slice {
                    st.freed_slices.insert(name.clone());
                } else {
                    st.freed_slices.remove(name);
                }
                if val_info.is_stack_slice {
                    st.stack_slices.insert(name.clone());
                } else {
                    st.stack_slices.remove(name);
                }
                st.propagate_alias_taint(
                    name,
                    val_info.is_view || !val_info.ro_struct_fields.is_empty(),
                    val_info.is_stack_slice || !val_info.stack_struct_fields.is_empty(),
                    &val_info.buf_origins,
                    val_info.is_freed_slice,
                );
                if let Some(ty) = &var_ty {
                    self.bind_array_value(st, name, ty, &val_info);
                }
            }
            Some(ty) => {
                self.declare_value(st, ty, &ssa, &val_info);
                if !val_info.buf_origins.is_empty() {
                    st.slice_buf_origin
                        .insert(name.clone(), val_info.buf_origins.clone());
                } else {
                    st.slice_buf_origin.remove(name);
                }
            }
            None => st.assume_i64_range(&ssa),
        }
        false
    }

    #[inline(never)]
    pub(crate) fn field_assign(&mut self, f: &FnDecl, stmt: &Stmt, st: &mut VerifyState) -> bool {
        let StmtKind::FieldAssign {
            target,
            fields,
            value,
        } = &stmt.kind
        else {
            return false;
        };
        let full_path = if fields.is_empty() {
            target.clone()
        } else {
            format!("{}.{}", target, fields.join("."))
        };
        if st.var_ownership.get(target) == Some(&Ownership::View) {
            self.emit_fn_diag(
                f,
                "E_VIEW_MUTATE",
                &stmt.span,
                format!(
                    "cannot mutate field `{}` through read-only `view` borrow",
                    full_path
                ),
                Some(format!("view {}", target)),
                format!(
                    "remove `view` from parameter `{}` to allow field mutation",
                    target
                ),
            );
        }

        // Resolve nested struct field chain and check existence
        let resolved_field_ty = if let Some(root_ty) = st.var_types.get(target).cloned() {
            let mut cur = root_ty;
            let mut ok = true;
            for fld in fields {
                match cur {
                    Type::Struct(ref sname) => {
                        if let Some(decl_fields) = self.structs.get(sname) {
                            if let Some((_, fty, _)) = decl_fields.iter().find(|(n, _, _)| n == fld)
                            {
                                cur = fty.clone();
                            } else {
                                self.emit_fn_diag(
                                    f,
                                    "E_UNKNOWN_FIELD",
                                    &stmt.span,
                                    format!(
                                        "struct `{}` has no field `{}` in assignment `{}`",
                                        sname, fld, full_path
                                    ),
                                    None,
                                    self.suggest_field(
                                        f,
                                        sname,
                                        fld,
                                        format!("check declared fields of struct `{}`", sname),
                                    ),
                                );
                                ok = false;
                                break;
                            }
                        } else {
                            self.emit_fn_diag(
                                f,
                                "E_UNKNOWN_STRUCT",
                                &stmt.span,
                                format!(
                                    "unknown struct `{}` in field assignment `{}`",
                                    sname, full_path
                                ),
                                None,
                                self.suggest_struct(
                                    f,
                                    sname,
                                    format!(
                                        "declare `struct {}` before mutating its fields",
                                        sname
                                    ),
                                ),
                            );
                            ok = false;
                            break;
                        }
                    }
                    Type::Generic { ref name, ref args } if self.structs.contains_key(name) => {
                        if let Some(decl_fields) = self.struct_fields_substituted(name, args) {
                            if let Some((_, fty, _)) =
                                decl_fields.into_iter().find(|(n, _, _)| n == fld)
                            {
                                cur = fty;
                            } else {
                                self.emit_fn_diag(
                                    f,
                                    "E_UNKNOWN_FIELD",
                                    &stmt.span,
                                    format!(
                                        "struct `{}` has no field `{}` in assignment `{}`",
                                        name, fld, full_path
                                    ),
                                    None,
                                    self.suggest_field(
                                        f,
                                        name,
                                        fld,
                                        format!("check declared fields of struct `{}`", name),
                                    ),
                                );
                                ok = false;
                                break;
                            }
                        } else {
                            ok = false;
                            break;
                        }
                    }
                    ref other => {
                        self.emit_fn_diag(
                            f,
                            "E_UNKNOWN_FIELD",
                            &stmt.span,
                            format!(
                                "cannot access field `{}` on non-struct type `{}` in `{}`",
                                fld,
                                other.display(),
                                full_path
                            ),
                            None,
                            format!("ensure `{}` has a struct type with field `{}`", target, fld),
                        );
                        ok = false;
                        break;
                    }
                }
            }
            if ok {
                Some(cur)
            } else {
                None
            }
        } else {
            None
        };

        let expected = resolved_field_ty.clone().unwrap_or(Type::Infer);
        let mut val_info = self.verify_value(f, value, &expected, st);

        if let (Some(Type::Slice(ref elem)), ExprKind::Str(lit)) = (&resolved_field_ty, &value.kind)
        {
            if **elem == Type::U8 {
                val_info.ty = Some(Type::Slice(Box::new(Type::U8)));
                val_info.slice_len = Some(LinExpr::constant(lit.len() as i128));
                val_info.is_view = true;
            }
        }

        if let Some(ref fty) = resolved_field_ty {
            if fty.is_numeric() || val_info.ty.as_ref().is_some_and(Type::is_float) {
                self.check_flow(f, st, fty, &val_info, value, &stmt.span);
            } else if let Some(ref vty) = val_info.ty {
                if !Self::types_compatible(fty, vty) {
                    self.emit_fn_diag(
                        f,
                        "E_TYPE_MISMATCH",
                        &stmt.span,
                        format!(
                            "cannot assign value of type `{}` to field `{}` of type `{}`",
                            vty.display(),
                            full_path,
                            fty.display()
                        ),
                        None,
                        format!(
                            "assign a value of type `{}` to `{}`",
                            fty.display(),
                            full_path
                        ),
                    );
                }
            }
        }

        self.check_range_write(
            f,
            st,
            &full_path,
            val_info.lin.as_ref(),
            &stmt.span,
            Some(value),
        );
        self.check_caller_store(f, target, StorePath::Inside, &val_info, &stmt.span);

        let ssa = st.fresh(&full_path);
        st.bind_ssa(full_path.clone(), ssa.clone());
        if let Some(ref lin) = val_info.lin {
            self.bind_local_value(st, &ssa, lin, resolved_field_ty.as_ref());
        }
        match &resolved_field_ty {
            Some(Type::Slice(_)) => {
                let len_key = format!("{}.len", full_path);
                let len_ssa = st.fresh(&len_key);
                st.bind_ssa(len_key.clone(), len_ssa.clone());
                st.slice_len_keys.insert(len_key);
                st.assume_slice_len_range(&len_ssa);
                if let Some(ref slen) = val_info.slice_len {
                    st.equate(&len_ssa, slen.clone());
                }
                if val_info.is_view {
                    st.view_fields.insert(full_path.clone());
                } else {
                    st.view_fields.remove(&full_path);
                }
                if !val_info.buf_origins.is_empty() {
                    st.slice_buf_origin
                        .insert(full_path.clone(), val_info.buf_origins.clone());
                } else {
                    st.slice_buf_origin.remove(&full_path);
                }
                if val_info.is_freed_slice {
                    st.freed_slices.insert(full_path.clone());
                } else {
                    st.freed_slices.remove(&full_path);
                }
                if val_info.is_stack_slice {
                    st.stack_slices.insert(full_path.clone());
                } else {
                    st.stack_slices.remove(&full_path);
                }
            }
            Some(Type::Struct(sub_sname)) => {
                self.bind_struct_value_ssa(f, st, &full_path, sub_sname, value, &val_info);
            }
            Some(Type::Generic {
                name: sub_sname,
                args,
            }) if self.structs.contains_key(sub_sname) => {
                self.bind_struct_value_ssa_generic(
                    f,
                    st,
                    &full_path,
                    StructTy {
                        name: sub_sname,
                        args,
                    },
                    value,
                    &val_info,
                );
            }
            Some(Type::Enum(ename)) => {
                self.assume_enum_range(st, &ssa, ename);
                if val_info.is_view {
                    st.view_fields.insert(full_path.clone());
                } else {
                    st.view_fields.remove(&full_path);
                }
                if !val_info.buf_origins.is_empty() {
                    st.slice_buf_origin
                        .insert(full_path.clone(), val_info.buf_origins.clone());
                } else {
                    st.slice_buf_origin.remove(&full_path);
                }
                if val_info.is_freed_slice {
                    st.freed_slices.insert(full_path.clone());
                } else {
                    st.freed_slices.remove(&full_path);
                }
                if val_info.is_stack_slice {
                    st.stack_slices.insert(full_path.clone());
                } else {
                    st.stack_slices.remove(&full_path);
                }
            }
            Some(Type::Generic { name: ename, .. }) if self.enums.contains_key(ename) => {
                self.assume_enum_range(st, &ssa, ename);
                if val_info.is_view {
                    st.view_fields.insert(full_path.clone());
                } else {
                    st.view_fields.remove(&full_path);
                }
                if !val_info.buf_origins.is_empty() {
                    st.slice_buf_origin
                        .insert(full_path.clone(), val_info.buf_origins.clone());
                } else {
                    st.slice_buf_origin.remove(&full_path);
                }
                if val_info.is_freed_slice {
                    st.freed_slices.insert(full_path.clone());
                } else {
                    st.freed_slices.remove(&full_path);
                }
                if val_info.is_stack_slice {
                    st.stack_slices.insert(full_path.clone());
                } else {
                    st.stack_slices.remove(&full_path);
                }
            }
            Some(ty @ (Type::Array(_, _) | Type::NamedArray(_, _))) => {
                self.bind_cells(st, &full_path, ty, value, &val_info);
                if val_info.is_view {
                    st.view_fields.insert(full_path.clone());
                } else {
                    st.view_fields.remove(&full_path);
                }
                if !val_info.buf_origins.is_empty() {
                    st.slice_buf_origin
                        .insert(full_path.clone(), val_info.buf_origins.clone());
                } else {
                    st.slice_buf_origin.remove(&full_path);
                }
                if val_info.is_freed_slice {
                    st.freed_slices.insert(full_path.clone());
                } else {
                    st.freed_slices.remove(&full_path);
                }
                if val_info.is_stack_slice {
                    st.stack_slices.insert(full_path.clone());
                } else {
                    st.stack_slices.remove(&full_path);
                }
                st.propagate_alias_taint(
                    &full_path,
                    val_info.is_view || !val_info.ro_struct_fields.is_empty(),
                    val_info.is_stack_slice || !val_info.stack_struct_fields.is_empty(),
                    &val_info.buf_origins,
                    val_info.is_freed_slice,
                );
            }
            Some(fty) => self.declare_value(st, fty, &ssa, &val_info),
            None => st.assume_i64_range(&ssa),
        }
        let what = format!("assigning `{}`", full_path);
        self.prove_invariants_above(f, st, &full_path, &what, &stmt.span);
        false
    }

    #[inline(never)]
    pub(crate) fn place_assign(
        &mut self,
        f: &FnDecl,
        st: &mut VerifyState,
        target: &Expr,
        value: &Expr,
    ) -> bool {
        let node = match self.facts.stmt(&self.facts.path) {
            Some(word_hir::HirStmtKind::PlaceAssign { target, .. }) => Some(target),
            _ => None,
        };
        let old = self.with_expr(node, |cx| cx.verify_expr_info(f, target, st));
        let place_index = old
            .index_value
            .filter(|_| old.ty.as_ref().is_some_and(crate::array_ssa::flat_element));
        let indexed_field = match &target.kind {
            ExprKind::Index(base, _) if place_index.is_some() => {
                field_path(base).filter(|p| p.contains('.'))
            }
            _ => None,
        };
        let Some(root) = place_root_var(target).filter(|r| st.var_types.contains_key(*r)) else {
            self.type_mismatch(
                f,
                &target.span,
                "assignment requires a local mutable place".into(),
            );
            return false;
        };
        let mut readonly = old.is_view || st.var_ownership.get(root) == Some(&Ownership::View);
        let mut current = target;
        let mut range = None;
        while let ExprKind::FieldAccess(base, _) | ExprKind::Index(base, _) = &current.kind {
            if let Some(path) = field_path(base) {
                readonly |= st.view_fields.contains(&path);
                self.havoc_aliases(st, &path);
                self.havoc_array(st, &path);
                st.terms.borrow_mut().disturb(&path);
            }
            match (self.place_type(st, base), &current.kind) {
                (Some(Type::Slice(_)), ExprKind::Index(..)) => {
                    self.require_effect(f, "mem", "slice.store", &target.span)
                }
                (
                    Some(Type::Struct(name) | Type::Generic { name, .. }),
                    ExprKind::FieldAccess(_, field),
                ) => {
                    if std::ptr::eq(current, target) {
                        range = self.field_range(&f.crate_name, &name, field);
                    }
                    if indexed_field.is_none()
                        && self
                            .contracts()
                            .invariant_decl(&f.crate_name, &name)
                            .is_some()
                    {
                        self.emit_fn_diag(
                            f,
                            "E_TYPE_INV",
                            &target.span,
                            format!(
                                "cannot prove invariants of indexed `{name}` after a field write"
                            ),
                            None,
                            "replace the whole element".into(),
                        );
                    }
                }
                (_, ExprKind::FieldAccess(..)) => {
                    self.type_mismatch(f, &target.span, "expected a writable struct field".into())
                }
                _ => {}
            }
            current = base;
        }
        if readonly {
            self.emit_fn_diag(
                f,
                "E_VIEW_MUTATE",
                &target.span,
                format!("cannot mutate read-only `{}`", target.to_source()),
                None,
                "use a mutable place".into(),
            );
        }
        let ty = self
            .place_type(st, target)
            .or(old.ty)
            .unwrap_or(Type::Infer);
        let v = self.verify_value(f, value, &ty, st);
        self.check_flow(f, st, &ty, &v, value, &value.span);
        if let Some(range) = range {
            self.check_range_assignment(f, st, &range, v.lin.as_ref(), &value.span, Some(value));
        }
        self.check_caller_store(f, root, StorePath::Inside, &v, &value.span);
        self.check_slice_element_store(f, root, &ty, &v, &value.span);
        self.write_place_cells(st, target, place_index, &v);
        if let Some(path) = indexed_field {
            self.prove_invariants_above(f, st, &path, "indexed assignment", &target.span);
        }
        st.propagate_alias_taint(
            root,
            v.is_view || !v.ro_struct_fields.is_empty(),
            v.is_stack_slice || !v.stack_struct_fields.is_empty(),
            &v.buf_origins,
            v.is_freed_slice,
        );
        false
    }

    #[inline(never)]
    pub(crate) fn index_assign(&mut self, f: &FnDecl, stmt: &Stmt, st: &mut VerifyState) -> bool {
        let StmtKind::IndexAssign {
            array,
            index,
            value,
            fields,
        } = &stmt.kind
        else {
            return false;
        };
        st.terms.borrow_mut().disturb(array);
        let node = match self.facts.stmt(&self.facts.path) {
            Some(word_hir::HirStmtKind::ElemStore { index, .. }) => Some(index),
            _ => None,
        };
        let idx_info = self.with_expr(node, |cx| cx.verify_expr_info(f, index, st));
        self.require_numeric(f, &idx_info, index);
        let arr_ty = st.var_types.get(array).cloned();
        if arr_ty.is_none()
            && self
                .const_types
                .contains_key(&self.const_slot(&f.crate_name, array))
        {
            self.emit_fn_diag(
                f,
                "E_VIEW_MUTATE",
                &stmt.span,
                format!("cannot mutate constant array `{array}`"),
                None,
                "copy the array into a local".into(),
            );
        }
        let mut range = None;
        let mut target_ty = match &arr_ty {
            Some(Type::Array(elem, _) | Type::Slice(elem)) => (**elem).clone(),
            _ => Type::Infer,
        };
        for field in fields {
            let owner = match &target_ty {
                Type::Struct(name) | Type::Generic { name, .. } => Some(name),
                _ => None,
            };
            let Some((name, ty)) = owner.and_then(|name| {
                self.resolve_field_chain_type(&target_ty, std::slice::from_ref(field))
                    .map(|ty| (name, ty))
            }) else {
                self.emit_fn_diag(
                    f,
                    "E_UNKNOWN_FIELD",
                    &stmt.span,
                    format!(
                        "type `{}` has no writable field `{field}`",
                        target_ty.display()
                    ),
                    None,
                    owner.map_or_else(
                        || "assign to a declared struct field".into(),
                        |name| {
                            self.suggest_field(
                                f,
                                name,
                                field,
                                "assign to a declared struct field".into(),
                            )
                        },
                    ),
                );
                target_ty = Type::Infer;
                break;
            };
            if self
                .contracts()
                .invariant_decl(&f.crate_name, name)
                .is_some()
            {
                self.emit_fn_diag(
                    f,
                    "E_TYPE_INV",
                    &stmt.span,
                    format!("cannot prove invariants of indexed `{name}` after a field write"),
                    None,
                    "replace the whole element with a verified value".into(),
                );
            }
            range = self.field_range(&f.crate_name, name, field);
            target_ty = ty;
        }
        let val_info = self.verify_value(f, value, &target_ty, st);
        if let Some(range) = range {
            self.check_range_assignment(
                f,
                st,
                &range,
                val_info.lin.as_ref(),
                &stmt.span,
                Some(value),
            );
        }
        if st.var_ownership.get(array) == Some(&Ownership::View) {
            self.emit_fn_diag(
                f,
                "E_VIEW_MUTATE",
                &stmt.span,
                format!(
                    "cannot mutate element `{}[{}]` through read-only `view` borrow",
                    array,
                    index.to_source()
                ),
                Some(format!("view {}", array)),
                format!("remove `view` from `{}` to allow indexed mutation", array),
            );
        }
        if !fields.is_empty() {
            self.havoc_aliases(st, array);
        }
        self.write_cells(st, Some(array), idx_info.lin.as_ref(), &val_info);
        match arr_ty {
            Some(Type::Array(_, n)) => {
                let written_at = idx_info.lin.clone();
                if let Some(idx_e) = idx_info.lin {
                    let bounds_goal = Formula::And(vec![
                        Formula::ge(idx_e.clone(), LinExpr::constant(0)),
                        Formula::lt(idx_e.clone(), LinExpr::constant(n as i128)),
                    ]);
                    if self.check_with_fallback(
                        f,
                        st,
                        &bounds_goal,
                        Obligation {
                            code: "E_BOUNDS_UNPROVEN",
                            msg: &format!(
                                "array write `{}[{}]` out-of-bounds (len = {})",
                                array,
                                index.to_source(),
                                n
                            ),
                            violated: Some(format!("0 <= {} < {}", index.to_source(), n)),
                            span: &stmt.span,
                            hint: &format!(
                                "prove `0 <= {} && {} < {}` via `req`, `inv`, or `if` guard",
                                index.to_source(),
                                index.to_source(),
                                n
                            ),
                        },
                        Some(crate::hir_view::CheckAt::Store),
                        idx_e
                            .as_const()
                            .map(|v| crate::smt_bridge::WitnessBinding::Index(v, n)),
                    ) {
                        st.eliminated_bounds_checks += 1;
                    }
                } else {
                    self.emit_fn_diag(
                        f,
                        "E_BOUNDS_UNPROVEN",
                        &stmt.span,
                        format!(
                            "non-linear array write index `{}` cannot be proven in bounds [0, {})",
                            index.to_source(),
                            n
                        ),
                        Some(format!("0 <= {} < {}", index.to_source(), n)),
                        "mask or guard index with a decidable linear bound".to_string(),
                    );
                }
                self.check_flow(f, st, &target_ty, &val_info, value, &stmt.span);
                let writes_ro = val_info.is_view || !val_info.ro_struct_fields.is_empty();
                let writes_stack =
                    val_info.is_stack_slice || !val_info.stack_struct_fields.is_empty();
                if writes_ro {
                    st.ro_enum_vars.insert(array.clone());
                }
                if !val_info.buf_origins.is_empty() {
                    st.slice_buf_origin
                        .entry(array.clone())
                        .or_default()
                        .extend(val_info.buf_origins.iter().cloned());
                }
                if val_info.is_freed_slice {
                    st.freed_slices.insert(array.clone());
                }
                if writes_stack {
                    st.stack_slices.insert(array.clone());
                }
                self.check_caller_store(f, array, StorePath::Inside, &val_info, &stmt.span);
                st.propagate_alias_taint(
                    array,
                    writes_ro,
                    writes_stack,
                    &val_info.buf_origins,
                    val_info.is_freed_slice,
                );
                if fields.is_empty() {
                    self.write_element(st, array, written_at.as_ref(), &val_info);
                } else {
                    self.havoc_array(st, array);
                }
            }
            Some(Type::Slice(_)) => {
                if st.is_slice_freed(array) {
                    self.emit_fn_diag(
                        f,
                        "E_USE_AFTER_FREE",
                        &stmt.span,
                        format!(
                            "use-after-free: slice `{}` derives from a buffer freed via `mem.free`",
                            array
                        ),
                        Some(format!("backing buffer of `{}` live", array)),
                        format!(
                            "do not write to `{}` after freeing its backing buffer",
                            array
                        ),
                    );
                }
                self.require_effect(f, "mem", "slice.store", &stmt.span);
                let len_e = LinExpr::var(st.current_ssa(&format!("{}.len", array)));
                if let Some(idx_e) = idx_info.lin {
                    let bounds_goal = Formula::And(vec![
                        Formula::ge(idx_e.clone(), LinExpr::constant(0)),
                        Formula::lt(idx_e, len_e),
                    ]);
                    if self.check_executable(
                        crate::hir_view::CheckAt::Store,
                        f,
                        st,
                        &bounds_goal,
                        Obligation {
                            code: "E_SLICE_BOUNDS",
                            msg: &format!("slice write `{}[{}]` out of bounds (must prove `0 <= idx && idx < {}.len`)", array, index.to_source(), array),
                            violated: Some(format!("0 <= {} && {} < {}.len", index.to_source(), index.to_source(), array)),
                            span: &stmt.span,
                            hint: &if matches!(&index.kind, ExprKind::Var(_)) {
                                format!("guard `if {0} >= 0 && {0} < {1}.len` or iterate with `for {0} in 0..{1}.len`", index.to_source(), array)
                            } else {
                                format!("guard `if {0} >= 0 && {0} < {1}.len`", index.to_source(), array)
                            },
                        },
                    ) {
                        st.eliminated_bounds_checks += 1;
                    }
                } else {
                    self.emit_fn_diag(
                        f,
                        "E_SLICE_BOUNDS",
                        &stmt.span,
                        format!(
                            "non-linear slice write index `{}` cannot be proven in [0, {}.len)",
                            index.to_source(),
                            array
                        ),
                        Some(format!(
                            "0 <= {} && {} < {}.len",
                            index.to_source(),
                            index.to_source(),
                            array
                        )),
                        format!("guard index with `0 <= idx && idx < {}.len`", array),
                    );
                }
                self.check_flow(f, st, &target_ty, &val_info, value, &stmt.span);
                self.check_slice_element_store(f, array, &target_ty, &val_info, &stmt.span);
                if !fields.is_empty() && !val_info.buf_origins.is_empty() {
                    st.slice_buf_origin
                        .entry(array.clone())
                        .or_default()
                        .extend(val_info.buf_origins.iter().cloned());
                    st.propagate_alias_taint(
                        array,
                        false,
                        false,
                        &val_info.buf_origins,
                        val_info.is_freed_slice,
                    );
                }
            }
            Some(_) => self.type_mismatch(f, &stmt.span, format!("`{}` cannot be indexed", array)),
            None => {}
        }
        false
    }
}
