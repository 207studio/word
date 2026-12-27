use std::collections::{BTreeMap, BTreeSet, HashMap};

use word_ast::ast::*;

use crate::contract::{contract_hash, extern_contract_hash, fn_body_hash};
use crate::decls::{
    hash_const_decl, hash_enum_decl, hash_iface_decl, hash_iface_impl_decl, hash_resource_decl,
    hash_struct_decl, hash_type_alias,
};
use crate::expand::Closure;
use crate::hasher::DomainHasher;
use crate::index::ProgramIndex;
use crate::refs::{
    collect_expr_refs, collect_extern_sig_refs, collect_fn_sig_refs, collect_iface_refs,
    collect_type_bound_refs, collect_type_refs, SymbolRefs,
};
use crate::DOMAIN_ABI_V2;

/// Computes the domain-separated SHA-256 hash of a capability / effect allowlist policy.
/// `None` (unrestricted) is strictly distinguished from `Some({})` (pure-only).
pub fn cap_policy_hash(allowed_effects: Option<&BTreeSet<String>>) -> String {
    let mut h = DomainHasher::new(DOMAIN_ABI_V2);
    h.write_tag("CAP_POLICY");
    match allowed_effects {
        None => {
            h.write_bool(false);
        }
        Some(effects) => {
            h.write_bool(true);
            h.write_u64(effects.len() as u64);
            for eff in effects {
                h.write_str(eff);
            }
        }
    }
    h.finish_hex()
}

pub(crate) fn belongs_to_crate(item_crate: &str, crate_name: &str) -> bool {
    item_crate.is_empty() || item_crate == crate_name
}

pub fn crate_abi_hash(
    crate_name: &str,
    prog: &Program,
    dep_abi_hashes: &BTreeMap<String, String>,
    allowed_effects: Option<&BTreeSet<String>>,
) -> String {
    WorkspaceAbi::default().hash(crate_name, prog, dep_abi_hashes, allowed_effects)
}

#[derive(Default)]
pub struct WorkspaceAbi {
    imported: BTreeMap<String, word_hir::FnSummary>,
}

impl WorkspaceAbi {
    pub fn hash(
        &mut self,
        crate_name: &str,
        prog: &Program,
        dep_abi_hashes: &BTreeMap<String, String>,
        allowed_effects: Option<&BTreeSet<String>>,
    ) -> String {
        let summaries = word_hir::SummaryStore::with_imports(prog, crate_name, &self.imported);
        for (key, summary) in &summaries.by_key {
            self.imported
                .entry(key.clone())
                .or_insert_with(|| summary.clone());
        }
        let index = ProgramIndex::with_summaries(prog, summaries.into());
        hash_index(crate_name, &index, dep_abi_hashes, allowed_effects)
    }
}

fn hash_index(
    crate_name: &str,
    index: &ProgramIndex<'_>,
    dep_abi_hashes: &BTreeMap<String, String>,
    allowed_effects: Option<&BTreeSet<String>>,
) -> String {
    let prog = index.program;
    let mut h = DomainHasher::new(DOMAIN_ABI_V2);
    h.write_tag("CRATE_ABI");
    h.write_str(crate_name);
    h.write_str(&cap_policy_hash(allowed_effects));

    h.write_tag("DEPS");
    h.write_u64(dep_abi_hashes.len() as u64);
    for (dep_name, dep_hash) in dep_abi_hashes {
        h.write_str(dep_name);
        h.write_str(dep_hash);
    }

    // Collect transitive references from ONLY the public ABI surface (never function bodies!)
    // so that any const value, enum discriminant, struct default, type alias refinement, or
    // callee contract referenced by a `pub` contract/default/refinement/const is hashed
    // transitively into `crate_abi_hash`.
    let mut abi_refs = SymbolRefs::default();
    let empty_env = HashMap::new();

    let mut pub_fns: BTreeMap<&str, Vec<&FnDecl>> = BTreeMap::new();
    for f in &prog.functions {
        if f.is_pub && belongs_to_crate(&f.crate_name, crate_name) {
            pub_fns.entry(f.name.as_str()).or_default().push(f);
            collect_fn_sig_refs(f, &mut abi_refs);
        }
    }
    h.write_tag("PUB_FNS");
    h.write_u64(pub_fns.len() as u64);
    for (name, fns) in pub_fns {
        h.write_str(name);
        h.write_u64(fns.len() as u64);
        for f in fns {
            h.write_str(&contract_hash(f));
            if let Some(summary) = index.summaries.get_for_callee(&f.crate_name, name) {
                if !summary.derefs_params.is_empty()
                    || !summary.frees_params.is_empty()
                    || !summary.memory.derefs.is_empty()
                    || !summary.memory.frees.is_empty()
                {
                    h.write_tag("MEMORY_ACCESS");
                    h.write_bytes(&summary.access_bytes());
                }
            }
            if f.is_ghost || !f.type_params.is_empty() {
                h.write_str(&fn_body_hash(f, &mut abi_refs));
            }
        }
    }

    let mut pub_externs: BTreeSet<(&str, String)> = BTreeSet::new();
    for f in &prog.extern_fns {
        if f.is_pub && belongs_to_crate(&f.crate_name, crate_name) {
            pub_externs.insert((f.name.as_str(), extern_contract_hash(f)));
            collect_extern_sig_refs(f, &mut abi_refs);
        }
    }
    h.write_tag("PUB_EXTERNS");
    h.write_u64(pub_externs.len() as u64);
    for (name, digest) in pub_externs {
        h.write_str(name);
        h.write_str(&digest);
    }

    // pub structs
    let mut pub_structs: BTreeMap<&str, Vec<&StructDecl>> = BTreeMap::new();
    for s in &prog.structs {
        if s.is_pub
            && belongs_to_crate(&s.crate_name, crate_name)
            && tuple_arity(s.mono_origin.as_deref().unwrap_or(&s.name)).is_none()
        {
            pub_structs.entry(s.name.as_str()).or_default().push(s);
            abi_refs.types.insert(s.name.clone());
            for (_, fty) in &s.fields {
                collect_type_refs(fty, &mut abi_refs);
            }
            for expr in s.defaults.iter().flatten() {
                collect_expr_refs(expr, &empty_env, &mut abi_refs);
            }
        }
    }
    h.write_tag("PUB_STRUCTS");
    h.write_u64(pub_structs.len() as u64);
    for (name, decls) in pub_structs {
        h.write_str(name);
        h.write_u64(decls.len() as u64);
        for s in decls {
            hash_struct_decl(&mut h, s);
        }
    }

    // pub enums
    let mut pub_enums: BTreeMap<&str, Vec<&EnumDecl>> = BTreeMap::new();
    for e in &prog.enums {
        if e.is_pub && belongs_to_crate(&e.crate_name, crate_name) {
            pub_enums.entry(e.name.as_str()).or_default().push(e);
            abi_refs.types.insert(e.name.clone());
            for v in &e.variants {
                if let Some(pty) = &v.payload {
                    collect_type_refs(pty, &mut abi_refs);
                }
            }
        }
    }
    h.write_tag("PUB_ENUMS");
    h.write_u64(pub_enums.len() as u64);
    for (name, decls) in pub_enums {
        h.write_str(name);
        h.write_u64(decls.len() as u64);
        for e in decls {
            hash_enum_decl(&mut h, e);
        }
    }

    // pub resources
    let mut pub_resources: BTreeMap<&str, Vec<&ResourceDecl>> = BTreeMap::new();
    for r in &prog.resources {
        if r.is_pub && belongs_to_crate(&r.crate_name, crate_name) {
            pub_resources.entry(r.name.as_str()).or_default().push(r);
        }
    }
    h.write_tag("PUB_RESOURCES");
    h.write_u64(pub_resources.len() as u64);
    for (name, decls) in pub_resources {
        h.write_str(name);
        h.write_u64(decls.len() as u64);
        for r in decls {
            hash_resource_decl(&mut h, r);
        }
    }

    // pub consts
    let mut pub_consts: BTreeMap<&str, Vec<&ConstDecl>> = BTreeMap::new();
    for c in &prog.consts {
        if c.is_pub && belongs_to_crate(&c.crate_name, crate_name) {
            pub_consts.entry(c.name.as_str()).or_default().push(c);
            collect_type_refs(&c.ty, &mut abi_refs);
            collect_expr_refs(&c.value, &empty_env, &mut abi_refs);
        }
    }
    h.write_tag("PUB_CONSTS");
    h.write_u64(pub_consts.len() as u64);
    for (name, decls) in pub_consts {
        h.write_str(name);
        h.write_u64(decls.len() as u64);
        for c in decls {
            hash_const_decl(&mut h, c);
        }
    }

    // pub type aliases
    let mut pub_aliases: BTreeMap<&str, Vec<&TypeAlias>> = BTreeMap::new();
    for ta in &prog.type_aliases {
        if ta.is_pub && belongs_to_crate(&ta.crate_name, crate_name) {
            pub_aliases.entry(ta.name.as_str()).or_default().push(ta);
            collect_type_refs(&ta.base, &mut abi_refs);
            if let Some(r) = &ta.refinement {
                let mut renv = HashMap::new();
                renv.insert("v".to_string(), "$v".to_string());
                collect_expr_refs(r, &renv, &mut abi_refs);
            }
        }
    }
    h.write_tag("PUB_TYPE_ALIASES");
    h.write_u64(pub_aliases.len() as u64);
    for (name, decls) in pub_aliases {
        h.write_str(name);
        h.write_u64(decls.len() as u64);
        for ta in decls {
            hash_type_alias(&mut h, ta);
        }
    }

    let mut pub_ifaces: BTreeMap<&str, Vec<&IfaceDecl>> = BTreeMap::new();
    for iface in &prog.ifaces {
        if iface.is_pub && belongs_to_crate(&iface.crate_name, crate_name) {
            pub_ifaces
                .entry(iface.name.as_str())
                .or_default()
                .push(iface);
            collect_iface_refs(iface, &mut abi_refs);
        }
    }
    h.write_tag("PUB_IFACES");
    h.write_u64(pub_ifaces.len() as u64);
    for (name, decls) in pub_ifaces {
        h.write_str(name);
        h.write_u64(decls.len() as u64);
        for iface in decls {
            hash_iface_decl(&mut h, iface);
        }
    }

    let mut crate_impls: Vec<&IfaceImplDecl> = prog
        .iface_impls
        .iter()
        .filter(|imp| belongs_to_crate(&imp.crate_name, crate_name))
        .collect();
    crate_impls.sort_by(|a, b| {
        a.iface_name
            .cmp(&b.iface_name)
            .then_with(|| a.target_base.cmp(&b.target_base))
            .then_with(|| a.target_ty.display().cmp(&b.target_ty.display()))
            .then_with(|| a.method_fns.cmp(&b.method_fns))
    });
    h.write_tag("IFACE_IMPLS");
    h.write_u64(crate_impls.len() as u64);
    for imp in crate_impls {
        hash_iface_impl_decl(&mut h, imp);
        abi_refs.ifaces.insert(imp.iface_name.clone());
        collect_type_bound_refs(&imp.type_bounds, &mut abi_refs);
        collect_type_refs(&imp.target_ty, &mut abi_refs);
        for a in &imp.iface_args {
            collect_type_refs(a, &mut abi_refs);
        }
        for (_, fname) in &imp.method_fns {
            abi_refs.callees.insert(fname.clone());
        }
    }

    h.write_tag("ABI_TRANSITIVE_REFS");
    index.expand_and_hash(&mut h, &mut abi_refs, Closure::Abi);

    h.finish_hex()
}
