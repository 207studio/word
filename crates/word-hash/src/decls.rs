use std::collections::{BTreeSet, HashMap};

use word_ast::ast::*;

use crate::canon::{hash_effects, hash_opt_str, hash_ownership, hash_strs, hash_type, hash_types};
use crate::contract::{hash_params, hash_type_bounds};
use crate::expr::{hash_expr, walk_refinement};
use crate::hasher::DomainHasher;
use crate::refs::SymbolRefs;

pub(crate) fn hash_struct_decl(h: &mut DomainHasher, s: &StructDecl) {
    h.write_tag("decl:struct");
    h.write_bool(s.is_pub);
    h.write_str(&s.crate_name);
    h.write_type_name(&s.name);
    hash_strs(h, &s.type_params);
    hash_opt_str(h, s.mono_origin.as_deref());
    hash_types(h, &s.instance_args);
    h.write_u64(s.fields.len() as u64);
    for (fname, fty) in &s.fields {
        h.write_str(fname);
        hash_type(h, fty);
    }
    if !s.view_fields.is_empty() {
        h.write_tag("struct:view_fields");
        hash_strs(h, &s.view_fields);
    }
    let empty_env = HashMap::new();
    h.write_u64(s.defaults.len() as u64);
    for def in &s.defaults {
        if let Some(expr) = def {
            h.write_bool(true);
            hash_expr(h, expr, &empty_env);
        } else {
            h.write_bool(false);
        }
    }
    if s.field_ranges.iter().any(Option::is_some) {
        h.write_tag("struct:field_ranges");
        let mut scope = HashMap::new();
        for (i, (name, _)) in s.fields.iter().enumerate() {
            if let Some(Some(range)) = s.field_ranges.get(i) {
                h.write_bool(true);
                hash_expr(h, range, &scope);
            } else {
                h.write_bool(false);
            }
            scope.insert(name.clone(), name.clone());
        }
    }
    h.write_bool(s.is_opaque);
    let inv_env = field_env(s);
    h.write_u64(s.models.len() as u64);
    for m in &s.models {
        h.write_bool(m.is_ghost);
        h.write_bool(m.is_key);
        h.write_str(&m.name);
        hash_type(h, &m.ty);
        hash_expr(h, &m.expr, &inv_env);
    }
    h.write_u64(s.invariants.len() as u64);
    for inv in &s.invariants {
        hash_expr(h, inv, &inv_env);
    }
}

pub(crate) fn field_env(s: &StructDecl) -> HashMap<String, String> {
    let mut env: HashMap<String, String> = s
        .fields
        .iter()
        .map(|(name, _)| (name.clone(), name.clone()))
        .collect();
    for m in &s.models {
        env.insert(m.name.clone(), m.name.clone());
    }
    env
}

pub(crate) fn hash_enum_decl(h: &mut DomainHasher, e: &EnumDecl) {
    h.write_tag("decl:enum");
    h.write_bool(e.is_pub);
    h.write_str(&e.crate_name);
    h.write_type_name(&e.name);
    hash_strs(h, &e.type_params);
    hash_opt_str(h, e.mono_origin.as_deref());
    h.write_u64(e.variants.len() as u64);
    for v in &e.variants {
        h.write_str(&v.name);
        h.write_i64(v.discriminant);
        if let Some(payload_ty) = &v.payload {
            h.write_bool(true);
            hash_type(h, payload_ty);
        } else {
            h.write_bool(false);
        }
    }
}

pub(crate) fn hash_resource_decl(h: &mut DomainHasher, r: &ResourceDecl) {
    h.write_tag("decl:resource");
    h.write_bool(r.is_pub);
    h.write_str(&r.crate_name);
    h.write_str(&r.name);
    let states: BTreeSet<&str> = r.states.iter().map(String::as_str).collect();
    h.write_u64(states.len() as u64);
    for st in states {
        h.write_str(st);
    }
}

pub(crate) fn hash_const_decl(h: &mut DomainHasher, c: &ConstDecl) {
    h.write_tag("decl:const");
    h.write_bool(c.is_pub);
    h.write_str(&c.crate_name);
    h.write_str(&c.name);
    hash_type(h, &c.ty);
    let empty_env = HashMap::new();
    hash_expr(h, &c.value, &empty_env);
}

pub(crate) fn hash_type_alias(h: &mut DomainHasher, ta: &TypeAlias) {
    h.write_tag("decl:type_alias");
    h.write_bool(ta.is_pub);
    h.write_str(&ta.crate_name);
    h.write_str(&ta.name);
    hash_type(h, &ta.base);
    if let Some(r) = &ta.refinement {
        h.write_bool(true);
        let mut env = HashMap::new();
        env.insert("v".to_string(), "$v".to_string());
        hash_expr(h, r, &env);
    } else {
        h.write_bool(false);
    }
}

pub(crate) fn hash_iface_decl(h: &mut DomainHasher, iface: &IfaceDecl) {
    h.write_tag("decl:iface");
    h.write_bool(iface.is_pub);
    h.write_str(&iface.crate_name);
    h.write_str(&iface.name);
    hash_strs(h, &iface.type_params);
    h.write_u64(iface.methods.len() as u64);
    for m in &iface.methods {
        h.write_str(&m.name);
        let env = hash_params(h, &m.params);
        hash_type(h, &m.ret_ty);
        hash_ownership(h, m.ret_ownership);
        if let Some(r) = &m.ret_refinement {
            h.write_bool(true);
            walk_refinement(h, r, &env, Subject::Return(()), &mut SymbolRefs::default());
        } else {
            h.write_bool(false);
        }
        hash_effects(h, &m.effects);
        h.write_u64(m.requires.len() as u64);
        for req in &m.requires {
            hash_expr(h, req, &env);
        }
        let mut ens_env = env.clone();
        ens_env.insert("ret".to_string(), "$ret".to_string());
        h.write_u64(m.ensures.len() as u64);
        for ens in &m.ensures {
            hash_expr(h, ens, &ens_env);
        }
        if let Some(dec) = &m.decreases {
            h.write_bool(true);
            hash_expr(h, dec, &env);
        } else {
            h.write_bool(false);
        }
    }
}

pub(crate) fn hash_iface_impl_decl(h: &mut DomainHasher, imp: &IfaceImplDecl) {
    h.write_tag("decl:iface_impl");
    h.write_str(&imp.crate_name);
    hash_strs(h, &imp.type_params);
    hash_type_bounds(h, &imp.type_bounds);
    h.write_str(&imp.iface_name);
    hash_types(h, &imp.iface_args);
    hash_type(h, &imp.target_ty);
    h.write_str(&imp.target_base);
    h.write_u64(imp.method_fns.len() as u64);
    for (m, f) in &imp.method_fns {
        h.write_str(m);
        h.write_str(f);
    }
}

#[test]
fn struct_abi_distinguishes_instance_arguments_with_the_same_spelling() {
    use word_parse::{lexer::tokenize, parser::Parser};

    let tokens = tokenize("pub opaque struct Cell__slice_i64 { ptr: i64 }").unwrap();
    let mut program = Parser::new(tokens).parse_program().unwrap();
    let abi = |p: &Program| crate::crate_abi_hash("", p, &Default::default(), None);
    program.structs[0].mono_origin = Some("Cell".into());
    let original = abi(&program);
    program.structs[0].instance_args = vec![Type::Struct("slice_i64".into())];
    let nominal = abi(&program);
    assert_ne!(original, nominal);
    program.structs[0].instance_args = vec![Type::Slice(Box::new(Type::I64))];
    assert_ne!(nominal, abi(&program));
}
