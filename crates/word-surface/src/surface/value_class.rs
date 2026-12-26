use std::collections::HashSet;

use word_ast::ast::*;

use super::strip_module_path;

pub(super) fn collect_non_pod_types(program: &Program) -> (HashSet<String>, HashSet<String>) {
    let mut non_pod: HashSet<String> = HashSet::new();
    let mut slice_carrying: HashSet<String> = HashSet::new();
    for d in &program.drops {
        non_pod.insert(d.type_name.clone());
        if d.type_name.contains("::") {
            non_pod.insert(strip_module_path(&d.type_name).to_string());
        }
    }
    let mut changed = true;
    while changed {
        changed = false;
        for s in &program.structs {
            if !non_pod.contains(&s.name)
                && s.fields
                    .iter()
                    .any(|(_, ty)| !is_pod_hoistable_ty(ty, &non_pod))
            {
                non_pod.insert(s.name.clone());
                if s.name.contains("::") {
                    non_pod.insert(strip_module_path(&s.name).to_string());
                }
                changed = true;
            }
            if !slice_carrying.contains(&s.name)
                && s.fields
                    .iter()
                    .any(|(_, ty)| ty_has_slice_ref(ty, &slice_carrying))
            {
                slice_carrying.insert(s.name.clone());
                if s.name.contains("::") {
                    slice_carrying.insert(strip_module_path(&s.name).to_string());
                }
                changed = true;
            }
        }
        for e in &program.enums {
            if !non_pod.contains(&e.name)
                && e.variants
                    .iter()
                    .filter_map(|v| v.payload.as_ref())
                    .any(|ty| !is_pod_hoistable_ty(ty, &non_pod))
            {
                non_pod.insert(e.name.clone());
                if e.name.contains("::") {
                    non_pod.insert(strip_module_path(&e.name).to_string());
                }
                changed = true;
            }
            if !slice_carrying.contains(&e.name)
                && e.variants
                    .iter()
                    .filter_map(|v| v.payload.as_ref())
                    .any(|ty| ty_has_slice_ref(ty, &slice_carrying))
            {
                slice_carrying.insert(e.name.clone());
                if e.name.contains("::") {
                    slice_carrying.insert(strip_module_path(&e.name).to_string());
                }
                changed = true;
            }
        }
    }
    (non_pod, slice_carrying)
}

fn ty_has_slice_ref(ty: &Type, slice_carrying: &HashSet<String>) -> bool {
    match ty {
        Type::Slice(_) | Type::TypeParam(_) | Type::Infer | Type::Resource { .. } => true,
        Type::Array(e, _) | Type::NamedArray(e, _) => ty_has_slice_ref(e, slice_carrying),
        Type::Struct(n) | Type::Enum(n) => slice_carrying.contains(n),
        Type::Generic { name, args } => {
            slice_carrying.contains(name)
                || args.iter().any(|a| ty_has_slice_ref(a, slice_carrying))
        }
        _ => false,
    }
}

pub(super) fn is_pod_hoistable_ty(ty: &Type, non_pod: &HashSet<String>) -> bool {
    match ty {
        Type::Bool | Type::Unit => true,
        t if t.is_numeric() => true,
        Type::Slice(_) => true,
        Type::Resource { .. } | Type::TypeParam(_) | Type::Infer => false,
        Type::Array(e, _) | Type::NamedArray(e, _) => is_pod_hoistable_ty(e, non_pod),
        Type::Struct(n) | Type::Enum(n) => !non_pod.contains(n),
        Type::Generic { name, args } => {
            !non_pod.contains(name) && args.iter().all(|a| is_pod_hoistable_ty(a, non_pod))
        }
        _ => false,
    }
}

pub(super) fn is_copyable_ty(
    ty: &Type,
    non_pod: &HashSet<String>,
    copy_tps: &HashSet<String>,
) -> bool {
    match ty {
        Type::TypeParam(tp) => copy_tps.contains(tp),
        Type::Array(e, _) | Type::NamedArray(e, _) => is_copyable_ty(e, non_pod, copy_tps),
        Type::Generic { name, args } => {
            !non_pod.contains(name) && args.iter().all(|a| is_copyable_ty(a, non_pod, copy_tps))
        }
        other => is_pod_hoistable_ty(other, non_pod),
    }
}

pub(super) fn is_pure_value_pod(
    ty: &Type,
    non_pod: &HashSet<String>,
    slice_carrying: &HashSet<String>,
) -> bool {
    is_pod_hoistable_ty(ty, non_pod) && !ty_has_slice_ref(ty, slice_carrying)
}
