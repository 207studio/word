use std::collections::{BTreeSet, HashMap};

use word_ast::ast::{Ownership, Type};

use crate::hasher::DomainHasher;

pub(crate) fn hash_ownership(h: &mut DomainHasher, ownership: Ownership) {
    let code = match ownership {
        Ownership::Copy => 0u64,
        Ownership::Own => 1u64,
        Ownership::View => 2u64,
        Ownership::Inout => 3u64,
    };
    h.write_u64(code);
}

pub(crate) fn hash_type(h: &mut DomainHasher, ty: &Type) {
    match ty {
        Type::I64 => h.write_tag("ty:i64"),
        Type::U8 => h.write_tag("ty:u8"),
        Type::Bool => h.write_tag("ty:bool"),
        Type::Unit => h.write_tag("ty:unit"),
        Type::Array(elem, n) => {
            h.write_tag("ty:array");
            h.write_u64(*n as u64);
            hash_type(h, elem);
        }
        Type::NamedArray(elem, name) => {
            h.write_tag("ty:named_array");
            h.write_str(name);
            hash_type(h, elem);
        }
        Type::Slice(elem) => {
            h.write_tag("ty:slice");
            hash_type(h, elem);
        }
        Type::Struct(name) => {
            h.write_tag("ty:struct");
            h.write_type_name(name);
        }
        Type::Enum(name) => {
            h.write_tag("ty:enum");
            h.write_type_name(name);
        }
        Type::Resource { name, state } => {
            h.write_tag("ty:resource");
            h.write_str(name);
            h.write_str(state);
        }
        Type::I8 => h.write_tag("ty:i8"),
        Type::I16 => h.write_tag("ty:i16"),
        Type::I32 => h.write_tag("ty:i32"),
        Type::U16 => h.write_tag("ty:u16"),
        Type::U32 => h.write_tag("ty:u32"),
        Type::U64 => h.write_tag("ty:u64"),
        Type::Usize => h.write_tag("ty:usize"),
        Type::F32 => h.write_tag("ty:f32"),
        Type::F64 => h.write_tag("ty:f64"),
        Type::Generic { name, args } => {
            h.write_tag("ty:generic");
            h.write_str(name);
            hash_types(h, args);
        }
        Type::TypeParam(name) => {
            h.write_tag("ty:type_param");
            h.write_str(name);
        }
        Type::Infer => h.write_tag("ty:infer"),
    }
}

pub(crate) fn hash_types(h: &mut DomainHasher, types: &[Type]) {
    h.write_u64(types.len() as u64);
    for ty in types {
        hash_type(h, ty);
    }
}

pub(crate) fn hash_strs(h: &mut DomainHasher, items: &[String]) {
    h.write_u64(items.len() as u64);
    for item in items {
        h.write_str(item);
    }
}

pub(crate) fn hash_opt_str(h: &mut DomainHasher, value: Option<&str>) {
    h.write_bool(value.is_some());
    if let Some(v) = value {
        h.write_str(v);
    }
}

pub(crate) fn hash_effects(h: &mut DomainHasher, effects: &[String]) {
    let effs: BTreeSet<&str> = effects.iter().map(String::as_str).collect();
    h.write_u64(effs.len() as u64);
    for e in effs {
        h.write_str(e);
    }
}

pub(crate) fn hash_var_ref(h: &mut DomainHasher, name: &str, env: &HashMap<String, String>) {
    if let Some(bound) = env.get(name) {
        h.write_bool(true);
        h.write_str(bound);
    } else {
        h.write_bool(false);
        h.write_str(name);
    }
}
