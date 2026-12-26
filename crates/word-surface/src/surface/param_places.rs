use std::collections::{HashMap, HashSet};

use word_ast::ast::*;

use super::{
    collect_non_pod_types, compute_mutated_params, is_pod_hoistable_ty, is_pure_value_pod,
    ParamPlaceMap, SurfaceResolver,
};

impl ParamPlaceMap {
    pub(super) fn from_program(program: &Program) -> Self {
        let (non_pod, slice_carrying) = collect_non_pod_types(program);
        let mutated_params = compute_mutated_params(program);
        let mut fn_copy_scalar: HashMap<String, Vec<bool>> = HashMap::new();
        let mut fn_non_mutated_copy_ret: HashMap<String, Vec<bool>> = HashMap::new();
        let mut fn_owned_non_mutated_copy_ret: HashMap<String, Vec<bool>> = HashMap::new();
        let mut fn_not_inout: HashMap<String, Vec<bool>> = HashMap::new();
        let mut method_not_inout: HashMap<String, Vec<bool>> = HashMap::new();
        for builtin in [
            "min",
            "max",
            "sat_sub",
            "wrapping_add",
            "wrapping_sub",
            "wrapping_mul",
        ] {
            fn_copy_scalar.insert(builtin.to_string(), vec![true, true]);
            fn_non_mutated_copy_ret.insert(builtin.to_string(), vec![true, true]);
            fn_owned_non_mutated_copy_ret.insert(builtin.to_string(), vec![true, true]);
            fn_not_inout.insert(builtin.to_string(), vec![true, true]);
        }
        let merge_and = |map: &mut HashMap<String, Vec<bool>>, name: &str, flags: Vec<bool>| {
            map.entry(name.to_string())
                .and_modify(|e| {
                    if e.len() != flags.len() {
                        e.iter_mut().for_each(|v| *v = false);
                    } else {
                        for (a, &b) in e.iter_mut().zip(&flags) {
                            *a &= b;
                        }
                    }
                })
                .or_insert(flags);
        };
        let is_scalar =
            |p: &Param| p.ownership == Ownership::Copy && (p.ty.is_numeric() || p.ty == Type::Bool);
        let has_copy_bound = |bounds: &[(String, Vec<Bound>)], tp: &str| {
            bounds.iter().any(|(t, bs)| {
                t == tp
                    && bs
                        .iter()
                        .filter_map(Bound::interface)
                        .any(|b| b.iface == "Copy")
            })
        };
        for f in &program.functions {
            let muts = mutated_params.get(&f.name);
            let flags: Vec<bool> = f
                .params
                .iter()
                .enumerate()
                .map(|(i, p)| {
                    let is_mut = muts.and_then(|v| v.get(i)).copied().unwrap_or(true);
                    if is_scalar(p) {
                        true
                    } else if f.ret_ownership == Ownership::Copy {
                        match (&p.ty, p.ownership) {
                            (Type::TypeParam(tp), Ownership::View) => {
                                has_copy_bound(&f.type_bounds, tp)
                            }
                            (Type::TypeParam(tp), Ownership::Copy) => {
                                has_copy_bound(&f.type_bounds, tp) && !f.body.is_empty() && !is_mut
                            }
                            (ty, Ownership::View) if is_pod_hoistable_ty(ty, &non_pod) => true,
                            (ty, Ownership::Copy)
                                if is_pure_value_pod(ty, &non_pod, &slice_carrying) =>
                            {
                                true
                            }
                            (ty, Ownership::Copy) if is_pod_hoistable_ty(ty, &non_pod) => {
                                !f.body.is_empty() && !is_mut
                            }
                            _ => false,
                        }
                    } else {
                        false
                    }
                })
                .collect();
            merge_and(&mut fn_copy_scalar, &f.name, flags);
            let non_mut_flags: Vec<bool> = f
                .params
                .iter()
                .enumerate()
                .map(|(i, p)| {
                    let is_mut = muts.and_then(|v| v.get(i)).copied().unwrap_or(true);
                    p.ownership != Ownership::Inout
                        && f.ret_ownership == Ownership::Copy
                        && (p.ownership == Ownership::View || (!f.body.is_empty() && !is_mut))
                })
                .collect();
            merge_and(&mut fn_non_mutated_copy_ret, &f.name, non_mut_flags);
            let owned_non_mut_flags: Vec<bool> = f
                .params
                .iter()
                .enumerate()
                .map(|(i, p)| {
                    let is_mut = muts.and_then(|v| v.get(i)).copied().unwrap_or(true);
                    p.ownership == Ownership::Copy
                        && f.ret_ownership == Ownership::Copy
                        && !f.body.is_empty()
                        && !is_mut
                })
                .collect();
            merge_and(
                &mut fn_owned_non_mutated_copy_ret,
                &f.name,
                owned_non_mut_flags,
            );
            let not_inout: Vec<bool> = f
                .params
                .iter()
                .map(|p| p.ownership != Ownership::Inout)
                .collect();
            merge_and(&mut fn_not_inout, &f.name, not_inout.clone());
            if let Some(ref mname) = f.method_name {
                merge_and(&mut method_not_inout, mname, not_inout);
            }
        }
        for f in &program.extern_fns {
            let flags: Vec<bool> = f.params.iter().map(is_scalar).collect();
            merge_and(&mut fn_copy_scalar, &f.name, flags);
            let non_mut: Vec<bool> = f
                .params
                .iter()
                .map(|p| is_scalar(p) || p.ownership == Ownership::View)
                .collect();
            merge_and(&mut fn_non_mutated_copy_ret, &f.name, non_mut);
            let owned_non_mut: Vec<bool> = f.params.iter().map(is_scalar).collect();
            merge_and(&mut fn_owned_non_mutated_copy_ret, &f.name, owned_non_mut);
            let not_inout: Vec<bool> = f
                .params
                .iter()
                .map(|p| p.ownership != Ownership::Inout)
                .collect();
            merge_and(&mut fn_not_inout, &f.name, not_inout);
        }
        let mut iface_view_tp_idx: HashMap<String, Vec<Option<usize>>> = HashMap::new();
        let mut iface_copy_tp_idx: HashMap<String, Vec<Option<usize>>> = HashMap::new();
        for iface in &program.ifaces {
            for m in &iface.methods {
                let key = format!("__iface::{}::{}", iface.name, m.name);
                let flags: Vec<bool> = m
                    .params
                    .iter()
                    .map(|p| {
                        is_scalar(p)
                            || (m.ret_ownership == Ownership::Copy
                                && p.ownership == Ownership::View
                                && is_pod_hoistable_ty(&p.ty, &non_pod))
                    })
                    .collect();
                merge_and(&mut fn_copy_scalar, &key, flags);
                let muts = mutated_params.get(&key);
                let non_mut: Vec<bool> = m
                    .params
                    .iter()
                    .enumerate()
                    .map(|(i, p)| {
                        let is_mut = muts.and_then(|v| v.get(i)).copied().unwrap_or(true);
                        p.ownership != Ownership::Inout
                            && m.ret_ownership == Ownership::Copy
                            && (is_scalar(p) || p.ownership == Ownership::View || !is_mut)
                    })
                    .collect();
                merge_and(&mut fn_non_mutated_copy_ret, &key, non_mut);
                let owned_non_mut: Vec<bool> = m
                    .params
                    .iter()
                    .enumerate()
                    .map(|(i, p)| {
                        let is_mut = muts.and_then(|v| v.get(i)).copied().unwrap_or(true);
                        p.ownership == Ownership::Copy
                            && m.ret_ownership == Ownership::Copy
                            && (is_scalar(p) || !is_mut)
                    })
                    .collect();
                merge_and(&mut fn_owned_non_mutated_copy_ret, &key, owned_non_mut);
                let not_inout: Vec<bool> = m
                    .params
                    .iter()
                    .map(|p| p.ownership != Ownership::Inout)
                    .collect();
                merge_and(&mut fn_not_inout, &key, not_inout.clone());
                merge_and(&mut method_not_inout, &m.name, not_inout);
                let tp_pos = |ty: &Type| -> Option<usize> {
                    if let Type::TypeParam(tp) = ty {
                        if tp == "Self" {
                            return Some(0);
                        }
                        if let Some(pos) = iface.type_params.iter().position(|x| x == tp) {
                            return Some(pos + 1);
                        }
                    }
                    None
                };
                let view_idxs: Vec<Option<usize>> = m
                    .params
                    .iter()
                    .map(|p| {
                        if m.ret_ownership == Ownership::Copy && p.ownership == Ownership::View {
                            tp_pos(&p.ty)
                        } else {
                            None
                        }
                    })
                    .collect();
                let copy_idxs: Vec<Option<usize>> = m
                    .params
                    .iter()
                    .map(|p| {
                        if m.ret_ownership == Ownership::Copy && p.ownership == Ownership::Copy {
                            tp_pos(&p.ty)
                        } else {
                            None
                        }
                    })
                    .collect();
                iface_view_tp_idx.insert(key.clone(), view_idxs);
                iface_copy_tp_idx.insert(key, copy_idxs);
            }
        }
        let fn_inout = fn_not_inout
            .iter()
            .map(|(name, flags)| (name.clone(), flags.iter().map(|b| !b).collect()))
            .collect();
        Self {
            fn_copy_scalar,
            fn_non_mutated_copy_ret,
            fn_owned_non_mutated_copy_ret,
            fn_not_inout,
            fn_inout,
            types: SurfaceResolver::new(program),
            drops: DropInfo::new(program),
            method_not_inout,
            iface_view_tp_idx,
            iface_copy_tp_idx,
            non_pod,
            slice_carrying,
        }
    }

    pub(super) fn method_arg_is_not_inout(&self, method: &str, idx: usize) -> bool {
        self.method_not_inout
            .get(method)
            .and_then(|v| v.get(idx))
            .copied()
            .unwrap_or(false)
    }

    pub(super) fn fn_arg_is_not_inout(&self, callee: &str, idx: usize) -> bool {
        self.fn_not_inout
            .get(callee)
            .and_then(|v| v.get(idx))
            .copied()
            .unwrap_or(false)
    }

    pub(super) fn fn_arg_is_copy_scalar(&self, callee: &str, idx: usize) -> bool {
        self.fn_copy_scalar
            .get(callee)
            .and_then(|v| v.get(idx))
            .copied()
            .unwrap_or(false)
    }

    pub(super) fn fn_arg_is_non_mutated(&self, callee: &str, idx: usize) -> bool {
        self.fn_non_mutated_copy_ret
            .get(callee)
            .and_then(|v| v.get(idx))
            .copied()
            .unwrap_or(false)
    }

    pub(super) fn fn_arg_is_owned_non_mutated(&self, callee: &str, idx: usize) -> bool {
        self.fn_owned_non_mutated_copy_ret
            .get(callee)
            .and_then(|v| v.get(idx))
            .copied()
            .unwrap_or(false)
    }

    pub(super) fn iface_arg_is_hoistable_copy(
        &self,
        callee: &str,
        idx: usize,
        type_args: &[Type],
        copy_tps: &HashSet<String>,
    ) -> bool {
        if let Some(ta_idx) = self
            .iface_view_tp_idx
            .get(callee)
            .and_then(|v| v.get(idx))
            .copied()
            .flatten()
        {
            if let Some(ty) = type_args.get(ta_idx) {
                return match ty {
                    Type::TypeParam(tp) => copy_tps.contains(tp),
                    other => is_pod_hoistable_ty(other, &self.non_pod),
                };
            }
        }
        if let Some(ta_idx) = self
            .iface_copy_tp_idx
            .get(callee)
            .and_then(|v| v.get(idx))
            .copied()
            .flatten()
        {
            if let Some(ty) = type_args.get(ta_idx) {
                return ty.is_numeric() || *ty == Type::Bool;
            }
        }
        false
    }
}
