use super::{struct_visit_key, StructTy};
use crate::state::VerifyState;
use crate::UnitCx;
use std::collections::{BTreeSet, HashMap};
use word_ast::ast::*;
use word_smt::LinExpr;

impl<'a> UnitCx<'_, 'a> {
    pub(crate) fn havoc_struct_fields(
        &self,
        st: &mut VerifyState,
        prefix: &str,
        sname: &str,
        depth: usize,
    ) {
        self.havoc_struct_fields_generic(st, prefix, sname, &[], depth);
    }

    pub(crate) fn havoc_struct_fields_generic(
        &self,
        st: &mut VerifyState,
        prefix: &str,
        sname: &str,
        type_args: &[Type],
        _depth: usize,
    ) {
        let mut visiting = Vec::new();
        self.havoc_struct_fields_generic_inner(st, prefix, sname, type_args, &mut visiting);
    }

    pub(super) fn havoc_struct_fields_generic_inner(
        &self,
        st: &mut VerifyState,
        prefix: &str,
        sname: &str,
        type_args: &[Type],
        visiting: &mut Vec<String>,
    ) {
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
        if let Some(decl_fields) = self.ssa_fields(sname, type_args) {
            for (fname, fty, _) in decl_fields {
                let key = format!("{}.{}", prefix, fname);
                match &fty {
                    Type::Struct(sub) => {
                        self.havoc_struct_fields_generic_inner(st, &key, sub, &[], visiting);
                    }
                    Type::Generic { name: sub, args } if self.structs.contains_key(sub) => {
                        self.havoc_struct_fields_generic_inner(st, &key, sub, args, visiting);
                    }
                    Type::Slice(_) => {
                        let len_key = format!("{}.len", key);
                        let lssa = st.fresh(&len_key);
                        st.bind_ssa(
                            crate::quantified::cells(&key),
                            crate::quantified::cells(&lssa),
                        );
                        st.bind_ssa(len_key.clone(), lssa.clone());
                        st.slice_len_keys.insert(len_key);
                        st.assume_slice_len_range(&lssa);
                    }
                    _ => {
                        let fssa = st.fresh(&key);
                        st.bind_ssa(key.clone(), fssa.clone());
                        if matches!(fty, Type::Array(..)) {
                            st.bind_ssa(
                                crate::quantified::cells(&key),
                                crate::quantified::cells(&fssa),
                            );
                        }
                        self.assume_range_for_type(st, &fty, &fssa);
                    }
                }
            }
        }
        visiting.pop();
    }

    pub(crate) fn collect_struct_field_keys_generic(
        &self,
        prefix: &str,
        sname: &str,
        type_args: &[Type],
        out: &mut BTreeSet<String>,
        _depth: usize,
    ) {
        let mut visiting = Vec::new();
        self.collect_struct_field_keys_generic_inner(prefix, sname, type_args, out, &mut visiting);
    }

    pub(super) fn collect_struct_field_keys_generic_inner(
        &self,
        prefix: &str,
        sname: &str,
        type_args: &[Type],
        out: &mut BTreeSet<String>,
        visiting: &mut Vec<String>,
    ) {
        let tkey = struct_visit_key(sname, type_args);
        if visiting.contains(&tkey) {
            return;
        }
        if !visiting.is_empty() && !self.expands(sname, type_args) {
            out.insert(prefix.to_string());
            return;
        }
        visiting.push(tkey);
        if let Some(decl_fields) = self.ssa_fields(sname, type_args) {
            for (fname, fty, _) in decl_fields {
                let key = format!("{}.{}", prefix, fname);
                out.insert(key.clone());
                match &fty {
                    Type::Struct(sub) => {
                        self.collect_struct_field_keys_generic_inner(&key, sub, &[], out, visiting);
                    }
                    Type::Generic { name: sub, args } if self.structs.contains_key(sub) => {
                        self.collect_struct_field_keys_generic_inner(
                            &key, sub, args, out, visiting,
                        );
                    }
                    Type::Slice(_) => {
                        out.insert(format!("{}.len", key));
                    }
                    _ => {}
                }
            }
        }
        visiting.pop();
    }

    pub(crate) fn havoc_struct_fields_with_subst_generic(
        &self,
        st: &mut VerifyState,
        arg_prefix: &str,
        param_prefix: &str,
        sname: &str,
        type_args: &[Type],
        ens_subst: &mut HashMap<String, LinExpr>,
    ) {
        let mut visiting = Vec::new();
        self.havoc_struct_fields_with_subst_inner(
            st,
            arg_prefix,
            param_prefix,
            StructTy {
                name: sname,
                args: type_args,
            },
            ens_subst,
            &mut visiting,
        );
    }

    pub(super) fn havoc_struct_fields_with_subst_inner(
        &self,
        st: &mut VerifyState,
        arg_prefix: &str,
        param_prefix: &str,
        ty: StructTy<'_>,
        ens_subst: &mut HashMap<String, LinExpr>,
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
            let version = st.fresh(arg_prefix);
            st.bind_ssa(arg_prefix.to_string(), version);
            Self::mark_unexpanded(ens_subst, param_prefix);
            return;
        }
        visiting.push(tkey);
        if let Some(decl_fields) = self.ssa_fields(sname, type_args) {
            for (fname, fty, _) in decl_fields {
                let akey = format!("{}.{}", arg_prefix, fname);
                let pkey = format!("{}.{}", param_prefix, fname);
                match &fty {
                    Type::Struct(sub) => {
                        self.havoc_struct_fields_with_subst_inner(
                            st,
                            &akey,
                            &pkey,
                            StructTy {
                                name: sub,
                                args: &[],
                            },
                            ens_subst,
                            visiting,
                        );
                    }
                    Type::Generic { name: sub, args } if self.structs.contains_key(sub) => {
                        self.havoc_struct_fields_with_subst_inner(
                            st,
                            &akey,
                            &pkey,
                            StructTy { name: sub, args },
                            ens_subst,
                            visiting,
                        );
                    }
                    Type::Slice(_) => {
                        let alen = format!("{}.len", akey);
                        let plen = format!("{}.len", pkey);
                        let lssa = st.fresh(&alen);
                        let array = crate::quantified::cells(&lssa);
                        st.bind_ssa(crate::quantified::cells(&akey), array.clone());
                        ens_subst.insert(crate::quantified::cells(&pkey), LinExpr::var(array));
                        st.bind_ssa(alen.clone(), lssa.clone());
                        st.slice_len_keys.insert(alen);
                        st.assume_slice_len_range(&lssa);
                        ens_subst.insert(plen, LinExpr::var(&lssa));
                    }
                    _ => {
                        let fssa = st.fresh(&akey);
                        st.bind_ssa(akey.clone(), fssa.clone());
                        if matches!(fty, Type::Array(..)) {
                            let array = crate::quantified::cells(&fssa);
                            st.bind_ssa(crate::quantified::cells(&akey), array.clone());
                            ens_subst.insert(crate::quantified::cells(&pkey), LinExpr::var(array));
                        }
                        self.assume_range_for_type(st, &fty, &fssa);
                        ens_subst.insert(pkey, LinExpr::var(&fssa));
                    }
                }
            }
        }
        visiting.pop();
    }

    pub(crate) fn bind_struct_arg_subst(
        &self,
        st: &VerifyState,
        arg_prefix: &str,
        param_prefix: &str,
        sname: &str,
        subst: &mut HashMap<String, LinExpr>,
    ) {
        self.bind_struct_arg_subst_generic(st, arg_prefix, param_prefix, sname, &[], subst);
    }

    pub(crate) fn bind_struct_arg_subst_generic(
        &self,
        st: &VerifyState,
        arg_prefix: &str,
        param_prefix: &str,
        sname: &str,
        type_args: &[Type],
        subst: &mut HashMap<String, LinExpr>,
    ) {
        let mut visiting = Vec::new();
        self.bind_struct_arg_subst_inner(
            st,
            arg_prefix,
            param_prefix,
            StructTy {
                name: sname,
                args: type_args,
            },
            subst,
            &mut visiting,
        );
    }

    pub(super) fn bind_struct_arg_subst_inner(
        &self,
        st: &VerifyState,
        arg_prefix: &str,
        param_prefix: &str,
        ty: StructTy<'_>,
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
            Self::mark_unexpanded(subst, param_prefix);
            return;
        }
        visiting.push(tkey);
        if let Some(fields) = self.ssa_fields(sname, type_args) {
            for (fname, fty, _) in fields {
                let from_key = format!("{}.{}", arg_prefix, fname);
                let to_key = format!("{}.{}", param_prefix, fname);
                match &fty {
                    Type::Struct(sub) => {
                        self.bind_struct_arg_subst_inner(
                            st,
                            &from_key,
                            &to_key,
                            StructTy {
                                name: sub,
                                args: &[],
                            },
                            subst,
                            visiting,
                        );
                    }
                    Type::Generic { name: sub, args } if self.structs.contains_key(sub) => {
                        self.bind_struct_arg_subst_inner(
                            st,
                            &from_key,
                            &to_key,
                            StructTy { name: sub, args },
                            subst,
                            visiting,
                        );
                    }
                    Type::Slice(_) => {
                        if let Some(array) = st.ssa_map.get(&crate::quantified::cells(&from_key)) {
                            subst.insert(crate::quantified::cells(&to_key), LinExpr::var(array));
                        }
                        let flen = format!("{}.len", from_key);
                        let tlen = format!("{}.len", to_key);
                        subst.insert(tlen, LinExpr::var(st.current_ssa(&flen)));
                    }
                    _ => {
                        if matches!(fty, Type::Array(..)) {
                            let key = crate::quantified::cells(&from_key);
                            if let Some(array) = st.ssa_map.get(&key) {
                                subst
                                    .insert(crate::quantified::cells(&to_key), LinExpr::var(array));
                            }
                        }
                        subst.insert(to_key, LinExpr::var(st.current_ssa(&from_key)));
                    }
                }
            }
        }
        visiting.pop();
    }
}
