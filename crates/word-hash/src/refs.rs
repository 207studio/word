use std::collections::{BTreeSet, HashMap};

use word_ast::ast::{Bound, Expr, ExternFnDecl, FnDecl, IfaceDecl, Param, Subject, Type};

use crate::expr::{walk_expr, walk_refinement};
use crate::hasher::DomainHasher;

fn collect_refinement(
    expr: &Expr,
    env: &HashMap<String, String>,
    subject: Subject<(&str, &str)>,
    refs: &mut SymbolRefs,
) {
    walk_refinement(&mut DomainHasher::new("DUMMY"), expr, env, subject, refs);
}

fn collect_signature(
    params: &[Param],
    ret_ty: &Type,
    ret_refinement: Option<&Expr>,
    refs: &mut SymbolRefs,
) -> HashMap<String, String> {
    let mut env = HashMap::new();
    for (idx, p) in params.iter().enumerate() {
        let sym = format!("$p{}", idx);
        collect_type_refs(&p.ty, refs);
        if let Some(r) = &p.refinement {
            collect_refinement(r, &env, Subject::Param((&p.name, &sym)), refs);
        }
        env.insert(p.name.clone(), sym);
    }
    collect_type_refs(ret_ty, refs);
    if let Some(r) = ret_refinement {
        collect_refinement(r, &env, Subject::Return(()), refs);
    }
    env
}

pub(crate) fn collect_iface_refs(iface: &IfaceDecl, refs: &mut SymbolRefs) {
    for m in &iface.methods {
        let env = collect_signature(&m.params, &m.ret_ty, m.ret_refinement.as_ref(), refs);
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

pub(crate) fn collect_type_bound_refs(bounds: &[(String, Vec<Bound>)], refs: &mut SymbolRefs) {
    for (_, bs) in bounds {
        for b in bs {
            match b {
                Bound::Interface(b) => {
                    if b.iface != "Copy" {
                        refs.ifaces.insert(b.iface.clone());
                    }
                    for a in &b.args {
                        collect_type_refs(a, refs);
                    }
                }
                Bound::Callable(sig) => {
                    for input in &sig.inputs {
                        collect_type_refs(&input.ty, refs);
                    }
                    collect_type_refs(&sig.result.ty, refs);
                }
            }
        }
    }
}

/// Collected references from a function's signature, contracts, and body.
#[derive(Default)]
pub(crate) struct SymbolRefs {
    pub(crate) aliases: crate::ProofTypes,
    pub(crate) names: Option<crate::semantic::ProofNames>,
    pub(crate) owners: BTreeSet<String>,
    pub(crate) has_closure: bool,
    pub(crate) reads_layout: bool,
    pub(crate) callees: BTreeSet<String>,
    pub(crate) types: BTreeSet<String>,
    pub(crate) resources: BTreeSet<String>,
    pub(crate) ifaces: BTreeSet<String>,
    pub(crate) explicit_consts: BTreeSet<String>,
    pub(crate) free_vars: BTreeSet<String>,
}

impl SymbolRefs {
    pub(crate) fn write_callee(&mut self, h: &mut DomainHasher, key: &str) {
        self.reads_layout |= crate::parametric::layout_operation(key);
        if let Some(names) = &mut self.names {
            names.register(key);
            h.write_str(&names.get(key));
        } else {
            h.write_str(key);
        }
    }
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
    let env = collect_signature(
        refs.aliases.proof_params(f),
        &f.ret_ty,
        f.ret_refinement.as_ref(),
        refs,
    );
    collect_clauses(env, &f.requires, &f.ensures, f.decreases.as_ref(), refs);
}

fn collect_clauses(
    env: HashMap<String, String>,
    requires: &[Expr],
    ensures: &[Expr],
    decreases: Option<&Expr>,
    refs: &mut SymbolRefs,
) {
    for req in requires {
        collect_expr_refs(req, &env, refs);
    }
    if let Some(dec) = decreases {
        collect_expr_refs(dec, &env, refs);
    }
    let mut ens_env = env;
    ens_env.insert("ret".to_string(), "$ret".to_string());
    for ens in ensures {
        collect_expr_refs(ens, &ens_env, refs);
    }
}

pub(crate) fn collect_extern_sig_refs(f: &ExternFnDecl, refs: &mut SymbolRefs) {
    let env = collect_signature(&f.params, &f.ret_ty, None, refs);
    collect_clauses(env, &f.requires, &f.ensures, None, refs);
}
