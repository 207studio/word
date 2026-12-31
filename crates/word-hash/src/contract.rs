use std::collections::HashMap;

use word_ast::ast::{Bound, DropDecl, Expr, ExternFnDecl, FnDecl, Param, Subject};

use crate::canon::{hash_effects, hash_opt_str, hash_ownership, hash_strs, hash_type, hash_types};
use crate::expr::{walk_expr, walk_refinement};
use crate::hasher::DomainHasher;
use crate::refs::SymbolRefs;
use crate::stmt::hash_stmt;
use crate::DOMAIN_ABI_V2;

pub(crate) fn hash_type_bounds(h: &mut DomainHasher, bounds: &[(String, Vec<Bound>)]) {
    h.write_tag("TYPE_BOUNDS");
    h.write_u64(bounds.len() as u64);
    for (tp, bs) in bounds {
        h.write_str(tp);
        h.write_u64(bs.len() as u64);
        for b in bs {
            match b {
                Bound::Interface(bound) => {
                    h.write_str(&bound.iface);
                    hash_types(h, &bound.args);
                }
                Bound::Callable(sig) => hash_callable(h, sig),
            }
        }
    }
}

pub(crate) fn hash_range(h: &mut DomainHasher, range: Option<word_ast::CallableRange>) {
    h.write_bool(range.is_some());
    if let Some(r) = range {
        h.write_bytes(&r.lower.to_le_bytes());
        h.write_bytes(&r.upper.to_le_bytes());
        h.write_bool(r.upper_closed);
    }
}

pub(crate) fn hash_callable(h: &mut DomainHasher, sig: &word_ast::CallableBound) {
    h.write_tag("bound:callable");
    h.write_u64(sig.kind as u64);
    h.write_u64(sig.inputs.len() as u64);
    for input in &sig.inputs {
        hash_ownership(h, input.ownership);
        hash_type(h, &input.ty);
        hash_range(h, input.refinement);
    }
    hash_type(h, &sig.result.ty);
    hash_range(h, sig.result.refinement);
    hash_effects(h, &sig.allowed_effects);
}

pub fn contract_hash(f: &FnDecl) -> String {
    contract_hash_with_origin(f, f.mono_origin.as_deref())
}

pub(crate) fn contract_hash_with_origin(f: &FnDecl, mono_origin: Option<&str>) -> String {
    hash_contract(f, &f.name, mono_origin, &mut SymbolRefs::default())
}

pub(crate) fn proof_contract(f: &FnDecl, origin: Option<&str>, refs: &mut SymbolRefs) -> String {
    let aliases = refs.aliases.clone();
    hash_contract(
        f,
        &aliases.function(&f.name),
        origin.map(|s| crate::proof_name(aliases.ty(s))).as_deref(),
        refs,
    )
}

fn hash_contract(
    f: &FnDecl,
    name: &str,
    mono_origin: Option<&str>,
    refs: &mut SymbolRefs,
) -> String {
    let mut h = DomainHasher::new(DOMAIN_ABI_V2).with_types(&refs.aliases);
    h.write_tag(if f.is_lemma {
        "LEMMA_CONTRACT"
    } else if f.is_ghost {
        "GHOST_CONTRACT"
    } else {
        "CONTRACT"
    });
    h.write_str(&f.crate_name);
    h.write_bool(f.is_pub);
    h.write_str(name);
    hash_strs(&mut h, &f.type_params);
    hash_type_bounds(&mut h, &f.type_bounds);
    hash_opt_str(&mut h, mono_origin);
    hash_opt_str(&mut h, f.method_of.as_deref().map(|s| refs.aliases.ty(s)));
    hash_opt_str(&mut h, f.method_name.as_deref());
    h.write_bool(f.is_extern_c);

    let params = match refs.aliases.scalar_slot(f) {
        Some(0) => &f.params[1..],
        Some(last) => &f.params[..last],
        None => &f.params[..],
    };
    let env = params_with_refs(&mut h, params, refs);

    hash_type(&mut h, &f.ret_ty);
    hash_ownership(&mut h, f.ret_ownership);
    if let Some(r) = &f.ret_refinement {
        h.write_bool(true);
        walk_refinement(&mut h, r, &env, Subject::Return(()), refs);
    } else {
        h.write_bool(false);
    }

    hash_effects(&mut h, &f.effects);

    hash_clauses(&mut h, &env, &f.requires, &f.ensures, refs);

    if let Some(dec) = &f.decreases {
        h.write_bool(true);
        walk_expr(&mut h, dec, &env, refs);
    } else {
        h.write_bool(false);
    }

    if f.is_ghost {
        h.write_str(&fn_body_hash(f, refs));
    }
    h.finish_hex()
}

pub(crate) fn hash_params(h: &mut DomainHasher, params: &[Param]) -> HashMap<String, String> {
    params_with_refs(h, params, &mut SymbolRefs::default())
}

fn params_with_refs(
    h: &mut DomainHasher,
    params: &[Param],
    refs: &mut SymbolRefs,
) -> HashMap<String, String> {
    let mut env = HashMap::new();
    h.write_u64(params.len() as u64);
    for (idx, p) in params.iter().enumerate() {
        let sym = format!("$p{}", idx);
        hash_ownership(h, p.ownership);
        hash_type(h, &p.ty);
        if let Some(r) = &p.refinement {
            h.write_bool(true);
            walk_refinement(h, r, &env, Subject::Param((&p.name, &sym)), refs);
        } else {
            h.write_bool(false);
        }
        env.insert(p.name.clone(), sym);
    }
    env
}

fn hash_clauses(
    h: &mut DomainHasher,
    env: &HashMap<String, String>,
    requires: &[Expr],
    ensures: &[Expr],
    refs: &mut SymbolRefs,
) {
    h.write_u64(requires.len() as u64);
    for req in requires {
        walk_expr(h, req, env, refs);
    }

    let mut ens_env = env.clone();
    ens_env.insert("ret".to_string(), "$ret".to_string());
    h.write_u64(ensures.len() as u64);
    for ens in ensures {
        walk_expr(h, ens, &ens_env, refs);
    }
}

pub fn extern_contract_hash(f: &ExternFnDecl) -> String {
    let mut h = DomainHasher::new(DOMAIN_ABI_V2);
    h.write_tag("EXTERN_CONTRACT");
    h.write_str(&f.crate_name);
    h.write_bool(f.is_pub);
    h.write_str(&f.name);
    let env = hash_params(&mut h, &f.params);
    hash_type(&mut h, &f.ret_ty);
    hash_effects(&mut h, &f.effects);
    if !f.requires.is_empty() || !f.ensures.is_empty() {
        hash_clauses(
            &mut h,
            &env,
            &f.requires,
            &f.ensures,
            &mut SymbolRefs::default(),
        );
    }
    h.finish_hex()
}

pub(crate) fn fn_body_hash(f: &FnDecl, refs: &mut SymbolRefs) -> String {
    let mut h = DomainHasher::new(DOMAIN_ABI_V2).with_types(&refs.aliases);
    h.write_tag("TEMPLATE_BODY");
    let mut env = HashMap::new();
    let forwarded = refs.aliases.scalar_slot(f);
    for (idx, p) in f.params.iter().enumerate() {
        let symbol = if forwarded == Some(idx) {
            "$forwarded".to_owned()
        } else {
            format!("$p{}", idx)
        };
        env.insert(p.name.clone(), symbol);
    }
    let mut next_local = 0usize;
    h.write_u64(f.body.len() as u64);
    for stmt in &f.body {
        hash_stmt(&mut h, stmt, &mut env, &mut next_local, refs);
    }
    h.finish_hex()
}

pub(crate) fn drop_decl_hash(d: &DropDecl, with_body: bool, refs: &mut SymbolRefs) -> String {
    let mut h = DomainHasher::new(DOMAIN_ABI_V2).with_types(&refs.aliases);
    h.write_tag("DROP");
    h.write_str(&d.crate_name);
    h.write_type_name(&d.type_name);
    hash_strs(&mut h, &d.type_params);
    hash_opt_str(&mut h, d.mono_origin.as_deref());
    hash_effects(&mut h, &d.effects);
    h.write_bool(with_body);
    if with_body {
        let mut env = HashMap::from([(d.self_name.clone(), "$self".to_string())]);
        let mut next_local = 0usize;
        h.write_u64(d.body.len() as u64);
        for stmt in &d.body {
            hash_stmt(&mut h, stmt, &mut env, &mut next_local, refs);
        }
    }
    h.finish_hex()
}
