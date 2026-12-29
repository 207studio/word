use crate::cap::fn_canonical_key;
use crate::confirm::Term;
use crate::state::{ExprInfo, ResourceStatus, VerifyState};
use crate::summary::{field_path, field_root};
use crate::UnitCx;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use word_ast::ast::*;
use word_smt::{Formula, LinExpr};
mod havoc;

pub(crate) struct Scrutinee<'a> {
    pub(crate) is_view: bool,
    pub(crate) buf_origins: &'a BTreeSet<String>,
    pub(crate) is_freed_slice: bool,
    pub(crate) is_stack_slice: bool,
    pub(crate) value: Option<&'a LinExpr>,
}

#[derive(Clone, Copy)]
pub(crate) struct StructTy<'a> {
    pub(crate) name: &'a str,
    pub(crate) args: &'a [Type],
}

pub(crate) struct RetFields<'a> {
    pub(crate) ret_var: &'a str,
    pub(crate) ens_subst: &'a mut HashMap<String, LinExpr>,
    pub(crate) out_field_ssas: &'a mut BTreeMap<String, String>,
}

impl<'a> UnitCx<'_, 'a> {
    pub(crate) fn is_generic_enum(&self, ty: &Type) -> bool {
        matches!(ty, Type::Generic { name, .. } if self.enums.contains_key(name))
    }

    pub(crate) fn collect_all_struct_slice_fields_generic(
        &self,
        sname: &str,
        type_args: &[Type],
        prefix: &str,
        out: &mut BTreeSet<String>,
    ) {
        let mut visiting = Vec::new();
        self.collect_all_struct_slice_fields_generic_inner(
            sname,
            type_args,
            prefix,
            out,
            &mut visiting,
        );
    }

    fn collect_all_struct_slice_fields_generic_inner(
        &self,
        sname: &str,
        type_args: &[Type],
        prefix: &str,
        out: &mut BTreeSet<String>,
        visiting: &mut Vec<String>,
    ) {
        let tkey = struct_visit_key(sname, type_args);
        if visiting.contains(&tkey) {
            return;
        }
        if !visiting.is_empty() {
            let shape = self.struct_shape(sname, type_args);
            if shape.slice_paths == 0 {
                return;
            }
            if shape.slice_paths > crate::shapes::SLICE_PATH_LIMIT {
                out.insert(prefix.to_string());
                return;
            }
        }
        visiting.push(tkey);
        if let Some(fields) = self.struct_fields_substituted(sname, type_args) {
            for (fname, fty, _) in fields {
                let rel = if prefix.is_empty() {
                    fname.clone()
                } else {
                    format!("{}.{}", prefix, fname)
                };
                match &fty {
                    Type::Slice(_) | Type::Enum(_) | Type::TypeParam(_) => {
                        out.insert(rel);
                    }
                    Type::Array(e, _) | Type::NamedArray(e, _) => {
                        if self.types.contains_slice_or_tp("", e, 0) {
                            out.insert(rel);
                        }
                    }
                    Type::Struct(sub) => {
                        self.collect_all_struct_slice_fields_generic_inner(
                            sub,
                            &[],
                            &rel,
                            out,
                            visiting,
                        );
                    }
                    Type::Generic { name: sub, args } => {
                        if self.structs.contains_key(sub) {
                            self.collect_all_struct_slice_fields_generic_inner(
                                sub, args, &rel, out, visiting,
                            );
                        } else {
                            out.insert(rel);
                        }
                    }
                    _ => {}
                }
            }
        }
        visiting.pop();
    }

    pub(crate) fn assume_enum_range(&self, st: &mut VerifyState, var: &str, ename: &str) {
        if let Some(discs) = self.enum_discs.get(ename) {
            if discs.is_empty() {
                return;
            }
            let mut sorted = discs.clone();
            sorted.sort_unstable();
            sorted.dedup();
            let min_v = sorted[0] as i128;
            let max_v = sorted[sorted.len() - 1] as i128;
            if sorted.len() > 32
                && max_v.checked_sub(min_v).and_then(|d| d.checked_add(1))
                    != Some(sorted.len() as i128)
            {
                st.terms.borrow_mut().forget(var);
            }
            let contiguous = max_v
                .checked_sub(min_v)
                .and_then(|d| d.checked_add(1))
                .map(|span| span == sorted.len() as i128)
                .unwrap_or(false);
            if contiguous || sorted.len() > 32 {
                st.path_conds
                    .push(Formula::ge(LinExpr::var(var), LinExpr::constant(min_v)));
                st.path_conds
                    .push(Formula::le(LinExpr::var(var), LinExpr::constant(max_v)));
            } else {
                let disj: Vec<Formula> = sorted
                    .into_iter()
                    .map(|d| Formula::eq(LinExpr::var(var), LinExpr::constant(d as i128)))
                    .collect();
                st.path_conds.push(Formula::Or(disj));
            }
        }
    }

    pub(crate) fn assume_range_for_type(&self, st: &mut VerifyState, ty: &Type, ssa: &str) {
        match ty {
            Type::I64 => st.assume_i64_range(ssa),
            Type::U8 => st.assume_u8_range(ssa),
            t if t.is_integer() => {
                if let Some((lo, hi)) = t.int_bounds() {
                    if lo == 0 {
                        st.nonneg.insert(ssa.to_string());
                    }
                    st.path_conds
                        .push(Formula::ge(LinExpr::var(ssa), LinExpr::constant(lo)));
                    st.path_conds
                        .push(Formula::le(LinExpr::var(ssa), LinExpr::constant(hi)));
                }
            }
            Type::F32 | Type::F64 => st.declare_float(ssa, ty),
            Type::Enum(ename) => self.assume_enum_range(st, ssa, ename),
            Type::Bool => st.assume_bool_range(ssa),
            Type::Generic { name, .. } if matches!(name.as_str(), "Seq" | "Map") => {
                st.assume_nonneg(ssa);
                st.path_conds.push(Formula::le(
                    LinExpr::var(ssa),
                    LinExpr::constant(i64::MAX as i128),
                ));
            }
            _ => {}
        }
    }

    /// Binds a payload variable extracted by a `match` / `let ... = match` enum variant arm,
    /// enforcing domain invariants (`[0, 255]` for `u8`, `0 <= len <= MAX_SLICE_LEN` for `Slice`,
    /// struct field SSAs for `Struct`, and read-only `Ownership::View` anti-laundering propagation).
    pub(crate) fn bind_match_payload(
        &self,
        st: &mut VerifyState,
        bname: &str,
        pty: &Type,
        scrutinee: Scrutinee<'_>,
    ) {
        let Scrutinee {
            is_view: scr_is_view,
            buf_origins: scr_buf_origins,
            is_freed_slice: scr_is_freed_slice,
            is_stack_slice: scr_is_stack_slice,
            value: scr_value,
        } = scrutinee;
        let ssa = st.fresh(bname);
        if let Some(payload) = scr_value.and_then(crate::enum_eq::payload_var) {
            if self.is_comparable_payload(pty) {
                st.equate(&ssa, payload);
            } else if self.is_payload_enum_ty(pty) {
                let token = self.observe_enum_value(st, &LinExpr::var(&ssa));
                st.path_conds.push(Formula::eq(token, payload));
            }
        }
        st.var_types.insert(bname.to_string(), pty.clone());
        st.bind_ssa(bname.to_string(), ssa.clone());
        let own = if pty.is_linear() {
            Ownership::Own
        } else if scr_is_view
            && matches!(
                pty,
                Type::Slice(_)
                    | Type::Struct(_)
                    | Type::Enum(_)
                    | Type::Generic { .. }
                    | Type::TypeParam(_)
            )
        {
            Ownership::View
        } else {
            Ownership::Copy
        };
        st.var_ownership.insert(bname.to_string(), own);
        st.buf_caps.remove(bname);
        st.freed_bufs.remove(bname);
        match pty {
            Type::Enum(ename) => {
                self.assume_enum_range(st, &ssa, ename);
                if is_builtin_os_result_enum(ename) {
                    st.linear_state.insert(
                        bname.to_string(),
                        (
                            ename.clone(),
                            Ownership::Own,
                            ResourceStatus::Live("Pending".to_string()),
                        ),
                    );
                }
                if scr_is_view {
                    st.ro_enum_vars.insert(bname.to_string());
                } else {
                    st.ro_enum_vars.remove(bname);
                }
                if !scr_buf_origins.is_empty() {
                    st.slice_buf_origin
                        .insert(bname.to_string(), scr_buf_origins.clone());
                } else {
                    st.slice_buf_origin.remove(bname);
                }
                if scr_is_freed_slice {
                    st.freed_slices.insert(bname.to_string());
                } else {
                    st.freed_slices.remove(bname);
                }
                if scr_is_stack_slice {
                    st.stack_slices.insert(bname.to_string());
                } else {
                    st.stack_slices.remove(bname);
                }
            }
            Type::Generic { name: ename, .. } if self.enums.contains_key(ename) => {
                self.assume_enum_range(st, &ssa, ename);
                if scr_is_view {
                    st.ro_enum_vars.insert(bname.to_string());
                } else {
                    st.ro_enum_vars.remove(bname);
                }
                if !scr_buf_origins.is_empty() {
                    st.slice_buf_origin
                        .insert(bname.to_string(), scr_buf_origins.clone());
                } else {
                    st.slice_buf_origin.remove(bname);
                }
                if scr_is_freed_slice {
                    st.freed_slices.insert(bname.to_string());
                } else {
                    st.freed_slices.remove(bname);
                }
                if scr_is_stack_slice {
                    st.stack_slices.insert(bname.to_string());
                } else {
                    st.stack_slices.remove(bname);
                }
            }
            Type::Array(_, _) | Type::NamedArray(_, _) => {
                self.track_array_param(st, bname, pty);
                self.havoc_array(st, bname);
                if let (Type::Array(_, n), Some(array), Some(payload)) = (
                    pty,
                    self.array_snapshot(st, bname),
                    scr_value.and_then(crate::enum_eq::payload_var),
                ) {
                    let token = self.sequence_atom(st, &array, LinExpr::constant(*n as i128));
                    st.path_conds.push(Formula::eq(token, payload));
                }
                if scr_is_view {
                    st.ro_enum_vars.insert(bname.to_string());
                } else {
                    st.ro_enum_vars.remove(bname);
                }
                if !scr_buf_origins.is_empty() {
                    st.slice_buf_origin
                        .insert(bname.to_string(), scr_buf_origins.clone());
                } else {
                    st.slice_buf_origin.remove(bname);
                }
                if scr_is_freed_slice {
                    st.freed_slices.insert(bname.to_string());
                } else {
                    st.freed_slices.remove(bname);
                }
                if scr_is_stack_slice {
                    st.stack_slices.insert(bname.to_string());
                } else {
                    st.stack_slices.remove(bname);
                }
            }
            Type::Slice(_) => {
                let len_key = format!("{}.len", bname);
                let len_ssa = st.fresh(&len_key);
                st.bind_ssa(len_key.clone(), len_ssa.clone());
                st.slice_len_keys.insert(len_key);
                st.assume_slice_len_range(&len_ssa);
                if let Some(token) = scr_value.and_then(crate::enum_eq::payload_var) {
                    st.equate(&len_ssa, self.select("$slice_length", token));
                }
                if !scr_buf_origins.is_empty() {
                    st.slice_buf_origin
                        .insert(bname.to_string(), scr_buf_origins.clone());
                } else {
                    st.slice_buf_origin.remove(bname);
                }
                if scr_is_freed_slice {
                    st.freed_slices.insert(bname.to_string());
                } else {
                    st.freed_slices.remove(bname);
                }
                if scr_is_stack_slice {
                    st.stack_slices.insert(bname.to_string());
                } else {
                    st.stack_slices.remove(bname);
                }
            }
            Type::Struct(sname) => {
                st.clear_struct_prefix_meta(bname);
                self.register_struct_fields_ssa(st, bname, sname, 0);
                if scr_is_view
                    || !scr_buf_origins.is_empty()
                    || scr_is_freed_slice
                    || scr_is_stack_slice
                {
                    let mut all_slices = BTreeSet::new();
                    self.collect_all_struct_slice_fields_generic(sname, &[], "", &mut all_slices);
                    for rel in all_slices {
                        let fkey = format!("{}.{}", bname, rel);
                        if scr_is_view {
                            st.view_fields.insert(fkey.clone());
                        }
                        if !scr_buf_origins.is_empty() {
                            st.slice_buf_origin
                                .insert(fkey.clone(), scr_buf_origins.clone());
                        }
                        if scr_is_freed_slice {
                            st.freed_slices.insert(fkey.clone());
                        }
                        if scr_is_stack_slice {
                            st.stack_slices.insert(fkey);
                        }
                    }
                }
            }
            Type::Generic { name: sname, args } if self.structs.contains_key(sname) => {
                st.clear_struct_prefix_meta(bname);
                self.register_struct_fields_ssa_generic(st, bname, sname, args, 0);
                if scr_is_view
                    || !scr_buf_origins.is_empty()
                    || scr_is_freed_slice
                    || scr_is_stack_slice
                {
                    let mut all_slices = BTreeSet::new();
                    self.collect_all_struct_slice_fields_generic(sname, args, "", &mut all_slices);
                    for rel in all_slices {
                        let fkey = format!("{}.{}", bname, rel);
                        if scr_is_view {
                            st.view_fields.insert(fkey.clone());
                        }
                        if !scr_buf_origins.is_empty() {
                            st.slice_buf_origin
                                .insert(fkey.clone(), scr_buf_origins.clone());
                        }
                        if scr_is_freed_slice {
                            st.freed_slices.insert(fkey.clone());
                        }
                        if scr_is_stack_slice {
                            st.stack_slices.insert(fkey);
                        }
                    }
                }
            }
            Type::Resource { name, state } => {
                st.linear_state.insert(
                    bname.to_string(),
                    (
                        name.clone(),
                        Ownership::Own,
                        ResourceStatus::Live(state.clone()),
                    ),
                );
            }
            _ => self.assume_range_for_type(st, pty, &ssa),
        }
        if self.record_type(pty) {
            if let Some(payload) = scr_value.and_then(crate::enum_eq::payload_var) {
                self.bind_record_payload(st, bname, pty, &payload);
            }
        }
    }

    pub(crate) fn register_struct_fields_ssa(
        &self,
        st: &mut VerifyState,
        prefix: &str,
        sname: &str,
        depth: usize,
    ) {
        self.register_struct_fields_ssa_generic(st, prefix, sname, &[], depth);
    }

    fn copy_struct_fields_ssa_inner(
        &self,
        st: &mut VerifyState,
        dst_prefix: &str,
        src_prefix: &str,
        sname: &str,
        type_args: &[Type],
        visiting: &mut Vec<String>,
    ) {
        let tkey = struct_visit_key(sname, type_args);
        if visiting.contains(&tkey) {
            return;
        }
        if !visiting.is_empty() && !self.expands_into(st, sname, type_args) {
            let version = st.fresh(dst_prefix);
            st.bind_ssa(dst_prefix.to_string(), version);
            return;
        }
        visiting.push(tkey);
        let src_root_is_view = src_prefix
            .split('.')
            .next()
            .and_then(|r| st.var_ownership.get(r))
            .map(|o| *o == Ownership::View)
            .unwrap_or(false);
        if let Some(decl_fields) = self.ssa_fields(sname, type_args) {
            for (fname, fty, _) in decl_fields {
                let dst_key = format!("{}.{}", dst_prefix, fname);
                let src_key = format!("{}.{}", src_prefix, fname);
                match &fty {
                    Type::Struct(sub_sname) => {
                        self.copy_struct_fields_ssa_inner(
                            st,
                            &dst_key,
                            &src_key,
                            sub_sname,
                            &[],
                            visiting,
                        );
                    }
                    Type::Generic {
                        name: sub_sname,
                        args,
                    } if self.structs.contains_key(sub_sname) => {
                        self.copy_struct_fields_ssa_inner(
                            st, &dst_key, &src_key, sub_sname, args, visiting,
                        );
                    }
                    Type::Slice(_) => {
                        let source = crate::quantified::cells(&src_key);
                        let target = crate::quantified::cells(&dst_key);
                        let items = st
                            .ssa_map
                            .get(&source)
                            .cloned()
                            .unwrap_or_else(|| st.fresh(&target));
                        st.bind_ssa(target, items);
                        let src_len = st.current_ssa(&format!("{}.len", src_key));
                        let dst_len_key = format!("{}.len", dst_key);
                        let dst_len_ssa = st.fresh(&dst_len_key);
                        st.bind_ssa(dst_len_key.clone(), dst_len_ssa.clone());
                        st.slice_len_keys.insert(dst_len_key);
                        st.assume_slice_len_range(&dst_len_ssa);
                        st.equate(&dst_len_ssa, LinExpr::var(&src_len));
                        if src_root_is_view || st.view_fields.contains(&src_key) {
                            st.view_fields.insert(dst_key.clone());
                        } else {
                            st.view_fields.remove(&dst_key);
                        }
                        if let Some(origins) = st.slice_buf_origin.get(&src_key).cloned() {
                            st.slice_buf_origin.insert(dst_key.clone(), origins);
                        } else {
                            st.slice_buf_origin.remove(&dst_key);
                        }
                        if st.is_slice_freed(&src_key) {
                            st.freed_slices.insert(dst_key.clone());
                        } else {
                            st.freed_slices.remove(&dst_key);
                        }
                        if st.stack_slices.contains(&src_key) {
                            st.stack_slices.insert(dst_key);
                        } else {
                            st.stack_slices.remove(&dst_key);
                        }
                    }
                    Type::Enum(_)
                    | Type::Generic { .. }
                    | Type::Array(_, _)
                    | Type::NamedArray(_, _)
                    | Type::TypeParam(_) => {
                        let src_ssa = st.current_ssa(&src_key);
                        let dst_ssa = st.fresh(&dst_key);
                        st.bind_ssa(dst_key.clone(), dst_ssa.clone());
                        self.assume_range_for_type(st, &fty, &dst_ssa);
                        st.equate(&dst_ssa, LinExpr::var(&src_ssa));
                        st.carry_models(&dst_ssa, &src_ssa);
                        if matches!(fty, Type::Array(..)) {
                            let from = crate::quantified::cells(&src_key);
                            let dest = crate::quantified::cells(&dst_key);
                            st.bind_ssa(dest, st.current_ssa(&from));
                        }
                        if src_root_is_view || st.view_fields.contains(&src_key) {
                            st.view_fields.insert(dst_key.clone());
                        } else {
                            st.view_fields.remove(&dst_key);
                        }
                        if let Some(origins) = st.slice_buf_origin.get(&src_key).cloned() {
                            st.slice_buf_origin.insert(dst_key.clone(), origins);
                        } else {
                            st.slice_buf_origin.remove(&dst_key);
                        }
                        if st.is_slice_freed(&src_key) {
                            st.freed_slices.insert(dst_key.clone());
                        } else {
                            st.freed_slices.remove(&dst_key);
                        }
                        if st.stack_slices.contains(&src_key) {
                            st.stack_slices.insert(dst_key);
                        } else {
                            st.stack_slices.remove(&dst_key);
                        }
                    }
                    _ => {
                        let src_ssa = st.current_ssa(&src_key);
                        let dst_ssa = st.fresh(&dst_key);
                        st.bind_ssa(dst_key, dst_ssa.clone());
                        self.assume_range_for_type(st, &fty, &dst_ssa);
                        st.bind_value(&dst_ssa, &LinExpr::var(&src_ssa));
                        st.carry_models(&dst_ssa, &src_ssa);
                    }
                }
            }
        }
        visiting.pop();
    }

    fn bind_struct_lit_ssa_inner(
        &self,
        f: &FnDecl,
        st: &mut VerifyState,
        prefix: &str,
        ty: StructTy<'_>,
        provided: &[(String, Expr)],
        visiting: &mut Vec<String>,
    ) {
        let StructTy {
            name: sname,
            args: type_args,
        } = ty;
        let tkey = struct_visit_key(sname, type_args);
        if visiting.contains(&tkey) {
            return;
        }
        if !visiting.is_empty() && !self.expands_into(st, sname, type_args) {
            let version = st.fresh(prefix);
            st.bind_ssa(prefix.to_string(), version);
            return;
        }
        visiting.push(tkey);
        let provided_map: HashMap<&str, &Expr> =
            provided.iter().map(|(k, v)| (k.as_str(), v)).collect();
        if let Some(decl_fields) = self.struct_fields_substituted(sname, type_args) {
            for (fname, fty, default_opt) in decl_fields {
                let key = format!("{}.{}", prefix, fname);
                let init_expr = provided_map
                    .get(fname.as_str())
                    .copied()
                    .or(default_opt.as_ref());
                match &fty {
                    Type::Struct(sub_sname) => {
                        if let Some(Expr {
                            kind:
                                ExprKind::StructLit {
                                    name: lit_name,
                                    fields: lit_fields,
                                    type_args: lit_targs,
                                },
                            ..
                        }) = init_expr
                        {
                            self.bind_struct_lit_ssa_inner(
                                f,
                                st,
                                &key,
                                StructTy {
                                    name: lit_name,
                                    args: lit_targs,
                                },
                                lit_fields,
                                visiting,
                            );
                        } else if let Some(src_path) = init_expr.and_then(field_path) {
                            self.copy_struct_fields_ssa_inner(
                                st,
                                &key,
                                &src_path,
                                sub_sname,
                                &[],
                                visiting,
                            );
                        } else {
                            self.havoc_struct_fields_generic_inner(
                                st,
                                &key,
                                sub_sname,
                                &[],
                                visiting,
                            );
                            if let Some(call) = init_expr {
                                if let Some(sig) = self.resolve_call_sig(f, call) {
                                    let ckey = fn_canonical_key(&sig);
                                    if let Some(ro_flds) =
                                        self.fn_returns_ro_struct_fields.get(&ckey)
                                    {
                                        for rel in ro_flds {
                                            st.view_fields.insert(format!("{}.{}", key, rel));
                                        }
                                    }
                                }
                            }
                        }
                    }
                    Type::Generic {
                        name: sub_sname,
                        args: sub_args,
                    } if self.structs.contains_key(sub_sname) => {
                        if let Some(Expr {
                            kind:
                                ExprKind::StructLit {
                                    name: lit_name,
                                    fields: lit_fields,
                                    type_args: lit_targs,
                                },
                            ..
                        }) = init_expr
                        {
                            let eff_args = if lit_targs.is_empty() {
                                sub_args.as_slice()
                            } else {
                                lit_targs.as_slice()
                            };
                            self.bind_struct_lit_ssa_inner(
                                f,
                                st,
                                &key,
                                StructTy {
                                    name: lit_name,
                                    args: eff_args,
                                },
                                lit_fields,
                                visiting,
                            );
                        } else if let Some(src_path) = init_expr.and_then(field_path) {
                            self.copy_struct_fields_ssa_inner(
                                st, &key, &src_path, sub_sname, sub_args, visiting,
                            );
                        } else {
                            self.havoc_struct_fields_generic_inner(
                                st, &key, sub_sname, sub_args, visiting,
                            );
                            if let Some(call) = init_expr {
                                if let Some(sig) = self.resolve_call_sig(f, call) {
                                    let ckey = fn_canonical_key(&sig);
                                    if let Some(ro_flds) =
                                        self.fn_returns_ro_struct_fields.get(&ckey)
                                    {
                                        for rel in ro_flds {
                                            st.view_fields.insert(format!("{}.{}", key, rel));
                                        }
                                    }
                                }
                            }
                        }
                    }
                    Type::Slice(_) => {
                        let len_key = format!("{}.len", key);
                        let len_ssa = st.fresh(&len_key);
                        st.bind_ssa(len_key.clone(), len_ssa.clone());
                        st.slice_len_keys.insert(len_key);
                        st.assume_slice_len_range(&len_ssa);
                        if let Some(e) = init_expr {
                            if let Some(slen) = self.expr_slice_len_static(e, st) {
                                st.equate(&len_ssa, slen);
                            }
                            if self.expr_is_view_static(f, e, st) {
                                st.view_fields.insert(key.clone());
                            } else {
                                st.view_fields.remove(&key);
                            }
                            let origins = self.expr_buf_origins_static(e, st);
                            if !origins.is_empty() {
                                let freed = origins.iter().any(|b| st.freed_bufs.contains(b));
                                st.slice_buf_origin.insert(key.clone(), origins);
                                if freed {
                                    st.freed_slices.insert(key.clone());
                                } else {
                                    st.freed_slices.remove(&key);
                                }
                            } else {
                                st.slice_buf_origin.remove(&key);
                                st.freed_slices.remove(&key);
                            }
                        }
                    }
                    _ => {
                        let fssa = st.fresh(&key);
                        st.bind_ssa(key, fssa.clone());
                        if let Some(e) = init_expr {
                            if let Some(flin) = self.expr_to_lin(e, st, &HashMap::new()) {
                                st.equate(&fssa, flin);
                            }
                        }
                        self.assume_range_for_type(st, &fty, &fssa);
                    }
                }
            }
        }
        visiting.pop();
    }

    /// Unified struct binding for `let v = expr`, `v = expr`, `a.b = expr`, and `LetMatch` arms.
    /// Preserves `StructLit` fields, struct return `ens ret.<field>` SSAs, struct-copy SSAs,
    /// `view_fields`, and `slice_buf_origin`.
    pub(crate) fn bind_struct_value_ssa(
        &self,
        f: &FnDecl,
        st: &mut VerifyState,
        dst_prefix: &str,
        sname: &str,
        value: &Expr,
        val_info: &ExprInfo,
    ) {
        self.bind_struct_value_ssa_generic(
            f,
            st,
            dst_prefix,
            StructTy {
                name: sname,
                args: &[],
            },
            value,
            val_info,
        );
    }

    pub(crate) fn bind_struct_value_ssa_generic(
        &self,
        f: &FnDecl,
        st: &mut VerifyState,
        dst_prefix: &str,
        ty: StructTy<'_>,
        value: &Expr,
        val_info: &ExprInfo,
    ) {
        let StructTy {
            name: sname,
            args: type_args,
        } = ty;
        let same_path_copy = field_path(value).as_deref() == Some(dst_prefix);
        if !same_path_copy {
            if let ExprKind::StructLit {
                name: lit_name,
                fields: lit_fields,
                type_args: lit_targs,
            } = &value.kind
            {
                let eff_args = if lit_targs.is_empty() {
                    type_args
                } else {
                    lit_targs.as_slice()
                };
                st.clear_struct_prefix_meta(dst_prefix);
                let facts = (st.path_conds.len(), st.nonneg.clone());
                let mut visiting = Vec::new();
                self.bind_struct_lit_ssa_inner(
                    f,
                    st,
                    dst_prefix,
                    StructTy {
                        name: lit_name,
                        args: eff_args,
                    },
                    lit_fields,
                    &mut visiting,
                );
                st.path_conds.truncate(facts.0);
                st.nonneg = facts.1;
                self.bind_evaluated_fields_generic(st, dst_prefix, sname, eff_args, val_info);
            } else if !val_info.struct_field_ssas.is_empty() {
                st.clear_struct_prefix_meta(dst_prefix);
                self.havoc_struct_fields_generic(st, dst_prefix, sname, type_args, 0);
                for (rel_key, ret_ssa) in &val_info.struct_field_ssas {
                    let dst_key = format!("{}.{}", dst_prefix, rel_key);
                    if rel_key.ends_with(".$cells") {
                        st.bind_ssa(dst_key, ret_ssa.clone());
                        continue;
                    }
                    st.define(&st.current_ssa(&dst_key), Term::Input);
                    let fssa = st.fresh(&dst_key);
                    st.bind_ssa(dst_key.clone(), fssa.clone());
                    if rel_key.ends_with(".len") {
                        st.slice_len_keys.insert(dst_key.clone());
                        st.assume_slice_len_range(&fssa);
                    } else {
                        self.assume_range_for_ssa_key(st, &dst_key, &fssa);
                    }
                    st.bind_value(&fssa, &LinExpr::var(ret_ssa));
                    st.carry_models(&fssa, ret_ssa);
                }
            } else if let Some(src_path) = field_path(value) {
                let mut visiting = Vec::new();
                self.copy_struct_fields_ssa_inner(
                    st,
                    dst_prefix,
                    &src_path,
                    sname,
                    type_args,
                    &mut visiting,
                );
            } else {
                st.clear_struct_prefix_meta(dst_prefix);
                self.havoc_struct_fields_generic(st, dst_prefix, sname, type_args, 0);
            }
        }
        if val_info.is_view {
            st.view_fields.insert(dst_prefix.to_string());
        }
        for rel in &val_info.ro_struct_fields {
            st.view_fields.insert(format!("{}.{}", dst_prefix, rel));
        }
        for rel in &val_info.stack_struct_fields {
            st.stack_slices.insert(format!("{}.{}", dst_prefix, rel));
        }
        for (field, buffer) in &val_info.buffer_fields {
            st.slice_buf_origin.insert(
                format!("{dst_prefix}.{field}"),
                BTreeSet::from([buffer.clone()]),
            );
        }
        if !val_info.buf_origins.is_empty() || val_info.is_freed_slice {
            if !val_info.buf_origins.is_empty() {
                st.slice_buf_origin
                    .entry(dst_prefix.to_string())
                    .or_default()
                    .extend(val_info.buf_origins.iter().cloned());
            }
            let mut all_slices = BTreeSet::new();
            self.collect_all_struct_slice_fields_generic(sname, type_args, "", &mut all_slices);
            for rel in all_slices {
                let fkey = format!("{}.{}", dst_prefix, rel);
                if !val_info.buf_origins.is_empty() {
                    st.slice_buf_origin
                        .entry(fkey.clone())
                        .or_default()
                        .extend(val_info.buf_origins.iter().cloned());
                }
                if val_info.is_freed_slice {
                    st.freed_slices.insert(fkey);
                }
            }
        }
        self.assume_invariants_at_generic(st, dst_prefix, sname, type_args);
    }

    pub(crate) fn bind_struct_lit_subst_generic(
        &self,
        st: &VerifyState,
        prefix: &str,
        sname: &str,
        type_args: &[Type],
        provided: &[(String, Expr)],
        subst: &mut HashMap<String, LinExpr>,
    ) {
        let mut visiting = Vec::new();
        self.bind_struct_lit_subst_inner(
            st,
            prefix,
            StructTy {
                name: sname,
                args: type_args,
            },
            provided,
            subst,
            &mut visiting,
        );
    }

    fn bind_struct_lit_subst_inner(
        &self,
        st: &VerifyState,
        prefix: &str,
        ty: StructTy<'_>,
        provided: &[(String, Expr)],
        subst: &mut HashMap<String, LinExpr>,
        visiting: &mut Vec<String>,
    ) {
        let StructTy {
            name: sname,
            args: type_args,
        } = ty;
        let tkey = struct_visit_key(sname, type_args);
        if visiting.contains(&tkey) {
            return;
        }
        if !visiting.is_empty() && !self.expands(sname, type_args) {
            Self::mark_unexpanded(subst, prefix);
            return;
        }
        visiting.push(tkey);
        let provided_map: HashMap<&str, &Expr> =
            provided.iter().map(|(k, v)| (k.as_str(), v)).collect();
        if let Some(decl_fields) = self.struct_fields_substituted(sname, type_args) {
            for (fname, fty, default_opt) in decl_fields {
                let key = format!("{}.{}", prefix, fname);
                let init_expr = provided_map
                    .get(fname.as_str())
                    .copied()
                    .or(default_opt.as_ref());
                match &fty {
                    Type::Struct(sub_sname)
                    | Type::Generic {
                        name: sub_sname, ..
                    } => {
                        let sub_args: &[Type] = match &fty {
                            Type::Generic { args, .. } => args,
                            _ => &[],
                        };
                        if let Some(Expr {
                            kind:
                                ExprKind::StructLit {
                                    name: lit_name,
                                    fields: lit_fields,
                                    type_args: lit_targs,
                                },
                            ..
                        }) = init_expr
                        {
                            let eff_args = if lit_targs.is_empty() {
                                sub_args
                            } else {
                                lit_targs.as_slice()
                            };
                            self.bind_struct_lit_subst_inner(
                                st,
                                &key,
                                StructTy {
                                    name: lit_name,
                                    args: eff_args,
                                },
                                lit_fields,
                                subst,
                                visiting,
                            );
                        } else if let Some(src_path) = init_expr.and_then(field_path) {
                            self.bind_struct_arg_subst_inner(
                                st,
                                &src_path,
                                &key,
                                StructTy {
                                    name: sub_sname,
                                    args: sub_args,
                                },
                                subst,
                                visiting,
                            );
                        }
                    }
                    Type::Slice(_) => {
                        if let Some(e) = init_expr {
                            if let Some(slen) = self.expr_slice_len_static(e, st) {
                                subst.insert(format!("{}.len", key), slen);
                            }
                        }
                    }
                    _ => {
                        if let Some(e) = init_expr {
                            if let Some(flin) = self.expr_to_lin(e, st, &HashMap::new()) {
                                subst.insert(key, flin);
                            }
                        }
                    }
                }
            }
        }
        visiting.pop();
    }

    fn bind_evaluated_fields_generic(
        &self,
        st: &mut VerifyState,
        prefix: &str,
        sname: &str,
        type_args: &[Type],
        value: &ExprInfo,
    ) {
        self.havoc_struct_fields_generic(st, prefix, sname, type_args, 0);
        for (rel, source) in &value.struct_field_ssas {
            let key = format!("{}.{}", prefix, rel);
            if rel.ends_with(".$cells") {
                st.bind_ssa(key, source.clone());
                continue;
            }
            st.define(&st.current_ssa(&key), Term::Input);
            let ssa = st.fresh(&key);
            st.bind_ssa(key.clone(), ssa.clone());
            self.assume_range_for_ssa_key(st, &key, &ssa);
            st.bind_value(&ssa, &LinExpr::var(source));
            st.carry_models(&ssa, source);
        }
    }

    pub(crate) fn record_literal_field(
        &mut self,
        st: &mut VerifyState,
        field: &str,
        ty: &Type,
        source: Option<&Expr>,
        info: &ExprInfo,
        out: &mut BTreeMap<String, String>,
    ) {
        let bind = |st: &mut VerifyState,
                    key: String,
                    value: LinExpr,
                    out: &mut BTreeMap<String, String>| {
            let ssa = st.fresh("lit");
            st.bind_value(&ssa, &value);
            out.insert(key, ssa);
        };
        match ty {
            Type::Struct(sub) | Type::Generic { name: sub, .. }
                if self.structs.contains_key(sub) =>
            {
                let sub_args: &[Type] = match ty {
                    Type::Generic { args, .. } => args,
                    _ => &[],
                };
                let place = source.and_then(field_path);
                let ssas = if !info.struct_field_ssas.is_empty() {
                    info.struct_field_ssas.clone()
                } else if let Some(path) = place {
                    let mut unused = HashMap::new();
                    let mut shape = BTreeMap::new();
                    self.create_ret_struct_field_ssas_generic(
                        st,
                        RetFields {
                            ret_var: "lit",
                            ens_subst: &mut unused,
                            out_field_ssas: &mut shape,
                        },
                        "",
                        StructTy {
                            name: sub,
                            args: sub_args,
                        },
                    );
                    shape
                        .into_keys()
                        .map(|rel| {
                            let current = st.current_ssa(&format!("{}.{}", path, rel));
                            (rel, current)
                        })
                        .collect()
                } else {
                    self.fresh_struct_ssas_generic(st, "lit", sub, sub_args)
                };
                for (rel, ssa) in ssas {
                    out.insert(format!("{}.{}", field, rel), ssa);
                }
            }
            Type::Slice(_) => {
                if let Some(len) = info.slice_len.clone() {
                    bind(st, format!("{}.len", field), len, out);
                }
                if let Some(id) = source.and_then(|e| {
                    self.byte_cells(e).or_else(|| {
                        field_path(e)
                            .and_then(|p| st.ssa_map.get(&crate::quantified::cells(&p)).cloned())
                    })
                }) {
                    out.insert(crate::quantified::cells(field), id);
                }
            }
            Type::Array(..) | Type::NamedArray(..) => {
                let array = info
                    .struct_field_ssas
                    .get("$cells")
                    .cloned()
                    .or_else(|| {
                        source
                            .and_then(field_path)
                            .and_then(|p| self.array_snapshot(st, &p))
                    })
                    .or_else(|| self.literal_cells(info));
                if let Some(array) = array {
                    out.insert(crate::quantified::cells(field), array);
                }
            }
            _ => match info.lin.clone() {
                Some(value) => bind(st, field.to_string(), value, out),
                None => {
                    let ssa = st.fresh("lit");
                    self.declare_value(st, ty, &ssa, info);
                    out.insert(field.to_string(), ssa);
                }
            },
        }
    }

    pub(crate) fn create_ret_struct_field_ssas(
        &self,
        st: &mut VerifyState,
        ret: RetFields<'_>,
        rel_prefix: &str,
        sname: &str,
    ) {
        self.create_ret_struct_field_ssas_generic(
            st,
            ret,
            rel_prefix,
            StructTy {
                name: sname,
                args: &[],
            },
        );
    }

    pub(crate) fn create_ret_struct_field_ssas_generic(
        &self,
        st: &mut VerifyState,
        ret: RetFields<'_>,
        rel_prefix: &str,
        ty: StructTy<'_>,
    ) {
        let StructTy {
            name: sname,
            args: type_args,
        } = ty;
        let mut visiting = Vec::new();
        self.create_ret_struct_field_ssas_inner(
            st,
            ret,
            rel_prefix,
            StructTy {
                name: sname,
                args: type_args,
            },
            &mut visiting,
        );
    }

    fn create_ret_struct_field_ssas_inner(
        &self,
        st: &mut VerifyState,
        ret: RetFields<'_>,
        rel_prefix: &str,
        ty: StructTy<'_>,
        visiting: &mut Vec<String>,
    ) {
        let RetFields {
            ret_var,
            ens_subst,
            out_field_ssas,
        } = ret;
        let StructTy {
            name: sname,
            args: type_args,
        } = ty;
        let tkey = struct_visit_key(sname, type_args);
        if visiting.contains(&tkey) {
            return;
        }
        if !visiting.is_empty() && !self.expands_into(st, sname, type_args) {
            Self::mark_unexpanded(ens_subst, &format!("ret.{}", rel_prefix));
            Self::mark_unexpanded(ens_subst, &format!("v.{}", rel_prefix));
            return;
        }
        visiting.push(tkey);
        if let Some(decl_fields) = self.ssa_fields(sname, type_args) {
            for (fname, fty, _) in decl_fields {
                let rel_key = if rel_prefix.is_empty() {
                    fname.clone()
                } else {
                    format!("{}.{}", rel_prefix, fname)
                };
                match &fty {
                    Type::Struct(sub_sname) => {
                        self.create_ret_struct_field_ssas_inner(
                            st,
                            RetFields {
                                ret_var,
                                ens_subst,
                                out_field_ssas,
                            },
                            &rel_key,
                            StructTy {
                                name: sub_sname,
                                args: &[],
                            },
                            visiting,
                        );
                    }
                    Type::Generic {
                        name: sub_sname,
                        args,
                    } if self.structs.contains_key(sub_sname) => {
                        self.create_ret_struct_field_ssas_inner(
                            st,
                            RetFields {
                                ret_var,
                                ens_subst,
                                out_field_ssas,
                            },
                            &rel_key,
                            StructTy {
                                name: sub_sname,
                                args,
                            },
                            visiting,
                        );
                    }
                    Type::Slice(_) => {
                        let items = crate::quantified::cells(&rel_key);
                        let array = st.fresh(&format!("{ret_var}.{items}"));
                        ens_subst.insert(format!("ret.{items}"), LinExpr::var(&array));
                        ens_subst.insert(format!("v.{items}"), LinExpr::var(&array));
                        out_field_ssas.insert(items, array);
                        let rel_len = format!("{}.len", rel_key);
                        let lssa = st.fresh(&format!("{}.{}", ret_var, rel_len));
                        st.assume_slice_len_range(&lssa);
                        ens_subst.insert(format!("ret.{}", rel_len), LinExpr::var(&lssa));
                        ens_subst.insert(format!("v.{}", rel_len), LinExpr::var(&lssa));
                        out_field_ssas.insert(rel_len, lssa);
                    }
                    _ => {
                        let fssa = st.fresh(&format!("{}.{}", ret_var, rel_key));
                        if matches!(&fty, Type::Array(elem, _) if crate::array_ssa::flat_element(elem))
                        {
                            let items = crate::quantified::cells(&rel_key);
                            let array = crate::quantified::cells(&fssa);
                            ens_subst.insert(format!("ret.{items}"), LinExpr::var(&array));
                            ens_subst.insert(format!("v.{items}"), LinExpr::var(&array));
                            out_field_ssas.insert(items, array);
                        }
                        self.assume_range_for_type(st, &fty, &fssa);
                        ens_subst.insert(format!("ret.{}", rel_key), LinExpr::var(&fssa));
                        ens_subst.insert(format!("v.{}", rel_key), LinExpr::var(&fssa));
                        out_field_ssas.insert(rel_key, fssa);
                    }
                }
            }
        }
        visiting.pop();
    }

    /// Merges buffer capacities, freed buffers, slice origins, and invalidated slices across all
    /// non-diverging control-flow branches (`If`, `Match`, `LetMatch`).
    ///
    /// A buffer remains in `buf_caps` ONLY if it is still live in EVERY non-diverging branch;
    /// if ANY branch freed `b`, `b` is removed from `buf_caps`, added to `freed_bufs`, and EVERY
    /// slice derived from `b` is marked freed.
    pub(crate) fn merge_branch_memory_state(st: &mut VerifyState, branches: &[&VerifyState]) {
        if branches.is_empty() {
            return;
        }
        // Keep only buffers present in ALL non-diverging branches.
        let existing_bufs: Vec<String> = st.buf_caps.keys().cloned().collect();
        for b in existing_bufs {
            if branches.iter().any(|br| !br.buf_caps.contains_key(&b)) {
                st.buf_caps.remove(&b);
            }
        }
        // Union freed buffers, slice origins, and freed slices from every surviving branch.
        for br in branches {
            for fb in &br.freed_bufs {
                if st.var_types.contains_key(fb) || st.freed_bufs.contains(fb) {
                    st.freed_bufs.insert(fb.clone());
                }
            }
            for (sk, origins) in &br.slice_buf_origin {
                if st.var_types.contains_key(sk) || sk.contains('.') {
                    st.slice_buf_origin
                        .entry(sk.clone())
                        .or_default()
                        .extend(origins.iter().cloned());
                }
            }
            for fs in &br.freed_slices {
                if st.var_types.contains_key(fs) || fs.contains('.') {
                    st.freed_slices.insert(fs.clone());
                }
            }
            for ss in &br.stack_slices {
                if st.var_types.contains_key(ss) || ss.contains('.') {
                    st.stack_slices.insert(ss.clone());
                }
            }
            for (ak, peers) in &br.array_slice_aliases {
                st.array_slice_aliases
                    .entry(ak.clone())
                    .or_default()
                    .extend(peers.iter().cloned());
            }
        }
        // Sweep: every freed buffer invalidates its cap and all derived slices!
        let all_freed: Vec<String> = st.freed_bufs.iter().cloned().collect();
        for fb in all_freed {
            st.mark_buf_freed(&fb);
        }
    }

    pub(crate) fn ssa_fields(
        &self,
        sname: &str,
        args: &[Type],
    ) -> Option<Vec<(String, Type, Option<Expr>)>> {
        let mut fields = self.struct_fields_substituted(sname, args)?;
        if let Some(decl) = self.types.struct_decl("", sname) {
            if decl.models.iter().any(|m| m.is_ghost) {
                let subst = decl
                    .type_params
                    .iter()
                    .cloned()
                    .zip(args.iter().cloned())
                    .collect();
                fields.extend(
                    decl.models
                        .iter()
                        .filter(|m| m.is_ghost)
                        .map(|m| (m.name.clone(), subst_struct_ty(&m.ty, &subst), None)),
                );
            }
        }
        Some(fields)
    }

    pub(crate) fn struct_fields_substituted(
        &self,
        sname: &str,
        type_args: &[Type],
    ) -> Option<Vec<(String, Type, Option<Expr>)>> {
        let fields = self.structs.get(sname)?;
        if type_args.is_empty() {
            return Some(fields.clone());
        }
        let decl = self.types.struct_decl("", sname)?;
        if decl.type_params.is_empty() {
            return Some(fields.clone());
        }
        let mut map = HashMap::new();
        for (tp, ta) in decl.type_params.iter().zip(type_args.iter()) {
            map.insert(tp.clone(), ta.clone());
        }
        Some(
            fields
                .iter()
                .map(|(n, ty, def)| (n.clone(), subst_struct_ty(ty, &map), def.clone()))
                .collect(),
        )
    }

    pub(crate) fn register_struct_fields_ssa_generic(
        &self,
        st: &mut VerifyState,
        prefix: &str,
        sname: &str,
        type_args: &[Type],
        depth: usize,
    ) {
        let mut visiting = Vec::new();
        self.register_struct_fields_ssa_generic_inner(
            st,
            prefix,
            sname,
            type_args,
            depth == 0,
            &mut visiting,
        );
    }

    fn register_struct_fields_ssa_generic_inner(
        &self,
        st: &mut VerifyState,
        prefix: &str,
        sname: &str,
        type_args: &[Type],
        assume_inv: bool,
        visiting: &mut Vec<String>,
    ) {
        let tkey = struct_visit_key(sname, type_args);
        if visiting.contains(&tkey) {
            return;
        }
        if !visiting.is_empty() && !self.expands_into(st, sname, type_args) {
            return;
        }
        visiting.push(tkey);
        if let Some(decl_fields) = self.ssa_fields(sname, type_args) {
            for (fname, fty, _) in decl_fields {
                let key = format!("{}.{}", prefix, fname);
                let ssa = if st.ssa_map.contains_key(&key) || st.current_ssa(&key) != key {
                    st.fresh(&key)
                } else {
                    key.clone()
                };
                st.bind_ssa(key.clone(), ssa.clone());
                match &fty {
                    Type::Array(..) => {
                        st.bind_ssa(
                            crate::quantified::cells(&key),
                            crate::quantified::cells(&ssa),
                        );
                    }
                    Type::Slice(_) => {
                        st.bind_ssa(
                            crate::quantified::cells(&key),
                            crate::quantified::cells(&ssa),
                        );
                        let len_key = format!("{}.len", key);
                        let len_ssa = if st.ssa_map.contains_key(&len_key) {
                            st.fresh(&len_key)
                        } else {
                            len_key.clone()
                        };
                        st.bind_ssa(len_key.clone(), len_ssa.clone());
                        st.slice_len_keys.insert(len_key);
                        st.assume_slice_len_range(&len_ssa);
                    }
                    Type::Struct(sub) => {
                        self.register_struct_fields_ssa_generic_inner(
                            st,
                            &key,
                            sub,
                            &[],
                            false,
                            visiting,
                        );
                    }
                    Type::Generic { name: sub, args } if self.structs.contains_key(sub) => {
                        self.register_struct_fields_ssa_generic_inner(
                            st, &key, sub, args, false, visiting,
                        );
                    }
                    _ => self.assume_range_for_type(st, &fty, &ssa),
                }
            }
            if assume_inv {
                self.assume_invariants_at_generic(st, prefix, sname, type_args);
            }
        }
        visiting.pop();
    }

    pub(crate) fn resolve_field_chain_type(
        &self,
        root_ty: &Type,
        fields: &[String],
    ) -> Option<Type> {
        let mut cur = root_ty.clone();
        for fld in fields {
            match cur {
                Type::Struct(ref sname) => {
                    let decl = self.structs.get(sname)?;
                    cur = decl
                        .iter()
                        .find(|(n, _, _)| n == fld)
                        .map(|(_, t, _)| t.clone())
                        .or_else(|| {
                            self.types
                                .struct_decl("", sname)?
                                .models
                                .iter()
                                .find(|m| m.is_ghost && m.name == *fld)
                                .map(|m| m.ty.clone())
                        })?;
                }
                Type::Generic { ref name, ref args } => {
                    let decl = self.ssa_fields(name, args)?;
                    let (_, fty, _) = decl.into_iter().find(|(n, _, _)| n == fld)?;
                    cur = fty;
                }
                Type::Slice(_) | Type::Array(..) if fld == "len" => {
                    cur = Type::I64;
                }
                _ => return None,
            }
        }
        Some(cur)
    }
}

fn subst_struct_ty(ty: &Type, map: &HashMap<String, Type>) -> Type {
    match ty {
        Type::TypeParam(p) => map.get(p).cloned().unwrap_or_else(|| ty.clone()),
        Type::Slice(e) => Type::Slice(Box::new(subst_struct_ty(e, map))),
        Type::Array(e, n) => Type::Array(Box::new(subst_struct_ty(e, map)), *n),
        Type::NamedArray(e, n) => Type::NamedArray(Box::new(subst_struct_ty(e, map)), n.clone()),
        Type::Generic { name, args } => Type::Generic {
            name: name.clone(),
            args: args.iter().map(|a| subst_struct_ty(a, map)).collect(),
        },
        other => other.clone(),
    }
}

impl<'a> UnitCx<'_, 'a> {
    pub(crate) fn assume_range_for_ssa_key(&self, st: &mut VerifyState, key: &str, ssa: &str) {
        if st.slice_len_keys.contains(key) {
            st.assume_slice_len_range(ssa);
            return;
        }
        if let Some(ty) = self.resolve_ssa_key_type(st, key) {
            self.assume_range_for_type(st, &ty, ssa);
        } else {
            st.assume_i64_range(ssa);
        }
    }

    pub(crate) fn expr_slice_len_static(&self, e: &Expr, st: &VerifyState) -> Option<LinExpr> {
        match &e.kind {
            ExprKind::Str(lit) => Some(LinExpr::constant(lit.len() as i128)),
            ExprKind::Var(v) => {
                if matches!(st.var_types.get(v), Some(Type::Slice(_))) {
                    Some(LinExpr::var(st.current_ssa(&format!("{}.len", v))))
                } else {
                    None
                }
            }
            ExprKind::FieldAccess(_, _) => {
                if let Some(path) = field_path(e) {
                    if matches!(self.resolve_ssa_key_type(st, &path), Some(Type::Slice(_))) {
                        return Some(LinExpr::var(st.current_ssa(&format!("{}.len", path))));
                    }
                }
                None
            }
            ExprKind::Call { callee, args, .. } => match callee.as_str() {
                "slice.from_str" if args.len() == 1 => {
                    if let ExprKind::Str(lit) = &args[0].kind {
                        Some(LinExpr::constant(lit.len() as i128))
                    } else {
                        None
                    }
                }
                "slice.from_buf" | "slice.from_array" if args.len() == 3 => {
                    self.expr_to_lin(&args[2], st, &HashMap::new())
                }
                "slice.sub" | "slice.subslice" if args.len() == 3 => {
                    let lo = self.expr_to_lin(&args[1], st, &HashMap::new())?;
                    let hi = self.expr_to_lin(&args[2], st, &HashMap::new())?;
                    hi.checked_sub(&lo)
                }
                _ => None,
            },
            ExprKind::ArrayLit(elems) if elems.is_empty() => Some(LinExpr::constant(0)),
            _ => None,
        }
    }

    pub(crate) fn expr_buf_origins_static(&self, e: &Expr, st: &VerifyState) -> BTreeSet<String> {
        match &e.kind {
            ExprKind::Var(v) => st.slice_buf_origin.get(v).cloned().unwrap_or_default(),
            ExprKind::FieldAccess(_, _) => field_path(e)
                .and_then(|p| st.slice_buf_origin.get(&p).cloned())
                .unwrap_or_default(),
            ExprKind::Call { callee, args, .. } => match callee.as_str() {
                "slice.from_buf" => {
                    let mut out = BTreeSet::new();
                    if let Some(Expr {
                        kind: ExprKind::Var(b),
                        ..
                    }) = args.first()
                    {
                        out.insert(b.clone());
                    }
                    out
                }
                "slice.sub" | "slice.subslice" => args
                    .first()
                    .map(|a| self.expr_buf_origins_static(a, st))
                    .unwrap_or_default(),
                _ => BTreeSet::new(),
            },
            ExprKind::ArrayLit(xs) => {
                let mut out = BTreeSet::new();
                for x in xs {
                    out.extend(self.expr_buf_origins_static(x, st));
                }
                out
            }
            ExprKind::ArrayRepeat(x, _)
            | ExprKind::ArrayRepeatConst(x, _)
            | ExprKind::Index(x, _) => self.expr_buf_origins_static(x, st),
            _ => BTreeSet::new(),
        }
    }

    pub(crate) fn expr_is_view_static(&self, f: &FnDecl, e: &Expr, st: &VerifyState) -> bool {
        match &e.kind {
            ExprKind::Str(_) => true,
            ExprKind::Var(v) => {
                st.var_ownership.get(v) == Some(&Ownership::View) || st.ro_enum_vars.contains(v)
            }
            ExprKind::EnumVariant {
                payload: Some(p), ..
            } => self.expr_is_view_static(f, p, st),
            ExprKind::ArrayLit(xs) => xs.iter().any(|x| self.expr_is_view_static(f, x, st)),
            ExprKind::ArrayRepeat(x, _)
            | ExprKind::ArrayRepeatConst(x, _)
            | ExprKind::Index(x, _) => self.expr_is_view_static(f, x, st),
            ExprKind::FieldAccess(_, _) => {
                if let Some(path) = field_path(e) {
                    if st.view_fields.contains(&path) {
                        return true;
                    }
                }
                field_root(e)
                    .and_then(|r| st.var_ownership.get(r))
                    .map(|o| *o == Ownership::View)
                    .unwrap_or(false)
            }
            ExprKind::Call { callee, args, .. } => match callee.as_str() {
                "slice.from_str" | "os.env" => true,
                "slice.sub" | "slice.subslice" | "slice.from_array" => args
                    .first()
                    .map(|a| self.expr_is_view_static(f, a, st))
                    .unwrap_or(false),
                _ => {
                    if let Some(sig) = self.resolve_call_sig(f, e) {
                        let ckey = fn_canonical_key(&sig);
                        if self.fn_returns_ro_slice.get(&ckey) == Some(&true)
                            || self.fn_returns_ro_enum.get(&ckey) == Some(&true)
                        {
                            return true;
                        }
                        if (matches!(
                            sig.ret_ty,
                            Type::Slice(_)
                                | Type::Enum(_)
                                | Type::Array(_, _)
                                | Type::NamedArray(_, _)
                        ) || self.is_generic_enum(&sig.ret_ty))
                            && (callee.starts_with("__iface::")
                                || args.iter().any(|a| self.expr_is_view_static(f, a, st)))
                        {
                            return true;
                        }
                    }
                    false
                }
            },
            _ => false,
        }
    }
}

fn struct_visit_key(sname: &str, type_args: &[Type]) -> String {
    if type_args.is_empty() {
        sname.to_string()
    } else {
        let args: Vec<String> = type_args.iter().map(Type::display).collect();
        format!("{}<{}>", sname, args.join(","))
    }
}
