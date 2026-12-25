use std::collections::{BTreeSet, HashMap};

use word_ast::ast::{Expr, ExternFnDecl, FnDecl, IfaceDecl, Type, TypeBound};

use crate::expr::walk_expr;
use crate::hasher::DomainHasher;

pub(crate) fn collect_iface_refs(iface: &IfaceDecl, refs: &mut SymbolRefs) {
    for m in &iface.methods {
        let mut env = HashMap::new();
        for (idx, p) in m.params.iter().enumerate() {
            let sym = format!("$p{}", idx);
            env.insert(p.name.clone(), sym.clone());
            collect_type_refs(&p.ty, refs);
            if let Some(r) = &p.refinement {
                let mut renv = env.clone();
                renv.insert("v".to_string(), sym);
                collect_expr_refs(r, &renv, refs);
            }
        }
        collect_type_refs(&m.ret_ty, refs);
        if let Some(r) = &m.ret_refinement {
            let mut renv = env.clone();
            renv.insert("v".to_string(), "$ret".to_string());
            renv.insert("ret".to_string(), "$ret".to_string());
            collect_expr_refs(r, &renv, refs);
        }
        for req in &m.requires {
            collect_expr_refs(req, &env, refs);
        }
        if let Some(dec) = &m.decreases {
            collect_expr_refs(dec, &env, refs);
        }
        let mut ens_env = env;
        ens_env.insert("ret".to_string(), "$ret".to_string());
        for ens in &m.ensures {
            collect_expr_refs(ens, &ens_env, refs);
        }
    }
}

pub(crate) fn collect_type_bound_refs(bounds: &[(String, Vec<TypeBound>)], refs: &mut SymbolRefs) {
    for (_, bs) in bounds {
        for b in bs {
            if b.iface != "Copy" {
                refs.ifaces.insert(b.iface.clone());
            }
            for a in &b.args {
                collect_type_refs(a, refs);
            }
        }
    }
}

/// Collected references from a function's signature, contracts, and body.
#[derive(Default)]
pub(crate) struct SymbolRefs {
    pub(crate) callees: BTreeSet<String>,
    pub(crate) types: BTreeSet<String>,
    pub(crate) resources: BTreeSet<String>,
    pub(crate) ifaces: BTreeSet<String>,
    pub(crate) explicit_consts: BTreeSet<String>,
    pub(crate) free_vars: BTreeSet<String>,
}

pub(crate) fn collect_type_refs(ty: &Type, refs: &mut SymbolRefs) {
    match ty {
        Type::I64
        | Type::U8
        | Type::I8
        | Type::I16
        | Type::I32
        | Type::U16
        | Type::U32
        | Type::U64
        | Type::Usize
        | Type::F32
        | Type::F64
        | Type::Bool
        | Type::Unit
        | Type::TypeParam(_)
        | Type::Infer => {}
        Type::Array(elem, _) | Type::Slice(elem) => collect_type_refs(elem, refs),
        Type::NamedArray(elem, const_name) => {
            refs.explicit_consts.insert(const_name.clone());
            collect_type_refs(elem, refs);
        }
        Type::Struct(name) | Type::Enum(name) => {
            refs.types.insert(name.clone());
        }
        Type::Generic { name, args } => {
            refs.types.insert(name.clone());
            for arg in args {
                collect_type_refs(arg, refs);
            }
        }
        Type::Resource { name, .. } => {
            refs.resources.insert(name.clone());
        }
    }
}

pub(crate) fn collect_expr_refs(e: &Expr, env: &HashMap<String, String>, refs: &mut SymbolRefs) {
    walk_expr(&mut DomainHasher::new("DUMMY"), e, env, refs);
}

pub(crate) fn collect_fn_sig_refs(f: &FnDecl, refs: &mut SymbolRefs) {
    collect_type_bound_refs(&f.type_bounds, refs);
    let mut env = HashMap::new();
    for (idx, p) in f.params.iter().enumerate() {
        let sym = format!("$p{}", idx);
        env.insert(p.name.clone(), sym.clone());
        collect_type_refs(&p.ty, refs);
        if let Some(r) = &p.refinement {
            let mut renv = env.clone();
            renv.insert("v".to_string(), sym);
            collect_expr_refs(r, &renv, refs);
        }
    }
    collect_type_refs(&f.ret_ty, refs);
    if let Some(r) = &f.ret_refinement {
        let mut renv = env.clone();
        renv.insert("v".to_string(), "$ret".to_string());
        renv.insert("ret".to_string(), "$ret".to_string());
        collect_expr_refs(r, &renv, refs);
    }
    for req in &f.requires {
        collect_expr_refs(req, &env, refs);
    }
    if let Some(dec) = &f.decreases {
        collect_expr_refs(dec, &env, refs);
    }
    let mut ens_env = env;
    ens_env.insert("ret".to_string(), "$ret".to_string());
    for ens in &f.ensures {
        collect_expr_refs(ens, &ens_env, refs);
    }
}

pub(crate) fn collect_extern_sig_refs(f: &ExternFnDecl, refs: &mut SymbolRefs) {
    let mut env = HashMap::new();
    for (idx, p) in f.params.iter().enumerate() {
        let sym = format!("$p{}", idx);
        env.insert(p.name.clone(), sym.clone());
        collect_type_refs(&p.ty, refs);
        if let Some(r) = &p.refinement {
            let mut renv = env.clone();
            renv.insert("v".to_string(), sym);
            collect_expr_refs(r, &renv, refs);
        }
    }
    collect_type_refs(&f.ret_ty, refs);
}
