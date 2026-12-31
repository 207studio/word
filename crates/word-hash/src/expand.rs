use std::collections::{BTreeMap, BTreeSet, HashMap};

use word_ast::ast::Ownership;

use crate::builtins::is_builtin_callee;
use crate::contract::{drop_decl_hash, fn_body_hash};
use crate::decls::{
    field_env, hash_const_decl, hash_enum_decl, hash_iface_decl, hash_iface_impl_decl,
    hash_resource_decl, hash_struct_decl, hash_type_alias,
};
use crate::hasher::DomainHasher;
use crate::index::{last_segment, ProgramIndex};
use crate::refs::{
    collect_expr_refs, collect_extern_sig_refs, collect_fn_sig_refs, collect_iface_refs,
    collect_type_refs, SymbolRefs,
};
use crate::DependencyKind;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Closure {
    Proof,
    Verified,
    Abi,
}

struct Expansion {
    contracts: BTreeMap<String, String>,
    drop_digests: BTreeSet<(String, String)>,
    template_digests: BTreeSet<(String, String)>,
    ref_consts: BTreeSet<String>,
    ref_aliases: BTreeSet<String>,
}

impl<'a> ProgramIndex<'a> {
    pub(crate) fn expand_and_hash(
        &self,
        h: &mut DomainHasher,
        refs: &mut SymbolRefs,
        closure: Closure,
    ) {
        let expansion = self.expand_refs(refs, closure);
        self.hash_expansion(h, refs, closure, expansion);
    }

    fn expand_refs(&self, refs: &mut SymbolRefs, closure: Closure) -> Expansion {
        let mut contracts = BTreeMap::new();
        let mut visited_callees: BTreeSet<String> = BTreeSet::new();
        let mut visited_types: BTreeSet<String> = BTreeSet::new();
        let mut drop_digests: BTreeSet<(String, String)> = BTreeSet::new();
        let mut template_digests: BTreeSet<(String, String)> = BTreeSet::new();
        let mut visited_consts: BTreeSet<String> = BTreeSet::new();
        let mut visited_aliases: BTreeSet<String> = BTreeSet::new();
        let mut visited_ifaces: BTreeSet<String> = BTreeSet::new();
        let mut ref_aliases: BTreeSet<String> = BTreeSet::new();

        let mut ref_consts: BTreeSet<String> = refs.explicit_consts.clone();
        for fv in &refs.free_vars {
            if self.const_map.contains_key(fv.as_str()) {
                ref_consts.insert(fv.clone());
            }
        }

        let empty_env = HashMap::new();
        loop {
            let mut progressed = false;

            let pending_callees: Vec<String> = refs
                .callees
                .iter()
                .filter(|name| !visited_callees.contains(*name))
                .cloned()
                .collect();
            for callee in pending_callees {
                visited_callees.insert(callee.clone());
                progressed = true;
                if let Some(matches) = self.fn_by_name.get(&callee) {
                    for (cf, _) in matches {
                        if closure == Closure::Verified {
                            refs.owners.insert(cf.crate_name.clone());
                            refs.types.extend(cf.method_of.iter().cloned());
                        }
                        let key = word_hir::canonical_key(&cf.crate_name, &cf.name);
                        if refs.names.is_some()
                            && (!refs.aliases.is_empty()
                                || word_ast::is_static_instance_name(&cf.name)
                                || word_ast::is_closure_body_name(&cf.name))
                        {
                            contracts.entry(key).or_insert_with(|| {
                                crate::contract::proof_contract(cf, cf.mono_origin.as_deref(), refs)
                            });
                            crate::refs::collect_type_bound_refs(&cf.type_bounds, refs);
                            for ty in refs
                                .aliases
                                .proof_params(cf)
                                .iter()
                                .map(|p| &p.ty)
                                .chain([&cf.ret_ty])
                            {
                                collect_type_refs(ty, refs);
                            }
                        } else {
                            collect_fn_sig_refs(cf, refs);
                        }
                        if cf.is_ghost
                            || (closure != Closure::Proof && !cf.type_params.is_empty())
                            || (closure == Closure::Verified
                                && cf.ret_ownership == Ownership::Inout)
                        {
                            let digest = fn_body_hash(cf, refs);
                            template_digests.insert((callee.clone(), digest));
                        }
                    }
                }
                if let Some(matches) = self.extern_by_name.get(&callee) {
                    for (ext, _) in matches {
                        if closure == Closure::Verified {
                            refs.owners.insert(ext.crate_name.clone());
                        }
                        collect_extern_sig_refs(ext, refs);
                    }
                }
            }

            let pending_types: Vec<String> = refs
                .types
                .iter()
                .filter(|name| !visited_types.contains(*name))
                .cloned()
                .collect();
            for tname in pending_types {
                visited_types.insert(tname.clone());
                progressed = true;
                if let Some(decls) = self.struct_map.get(tname.as_str()) {
                    for s in decls {
                        if closure == Closure::Verified {
                            refs.owners.insert(s.crate_name.clone());
                            for ty in &s.instance_args {
                                collect_type_refs(ty, refs);
                            }
                        }
                        for (_, fty) in &s.fields {
                            collect_type_refs(fty, refs);
                        }
                        for expr in s.defaults.iter().flatten() {
                            collect_expr_refs(expr, &empty_env, refs);
                        }
                        let mut scope = HashMap::new();
                        for ((name, _), range) in s.fields.iter().zip(&s.field_ranges) {
                            if let Some(range) = range {
                                collect_expr_refs(range, &scope, refs);
                            }
                            scope.insert(name.clone(), name.clone());
                        }
                        let inv_env = field_env(s);
                        for m in &s.models {
                            collect_type_refs(&m.ty, refs);
                            collect_expr_refs(&m.expr, &inv_env, refs);
                        }
                        for inv in &s.invariants {
                            collect_expr_refs(inv, &inv_env, refs);
                        }
                    }
                }
                if let Some(decls) = self.enum_map.get(tname.as_str()) {
                    for e in decls {
                        if closure == Closure::Verified {
                            refs.owners.insert(e.crate_name.clone());
                        }
                        for pty in e.variants.iter().filter_map(|v| v.payload.as_ref()) {
                            collect_type_refs(pty, refs);
                        }
                    }
                }
                if let Some(drops) = self.drop_map.get(last_segment(&tname)) {
                    for d in drops {
                        if closure == Closure::Verified {
                            refs.owners.insert(d.crate_name.clone());
                        }
                        let with_body = closure != Closure::Abi || !d.type_params.is_empty();
                        refs.types.insert(d.type_name.clone());
                        let reads_layout = refs.reads_layout;
                        let digest = drop_decl_hash(d, with_body, refs);
                        refs.reads_layout = reads_layout;
                        drop_digests.insert((d.type_name.clone(), digest));
                    }
                }
                if self.alias_map.contains_key(tname.as_str()) {
                    ref_aliases.insert(tname);
                }
            }

            for ec in &refs.explicit_consts {
                if ref_consts.insert(ec.clone()) {
                    progressed = true;
                }
            }
            for fv in &refs.free_vars {
                if self.const_map.contains_key(fv.as_str()) && ref_consts.insert(fv.clone()) {
                    progressed = true;
                }
            }

            let pending_consts: Vec<String> = ref_consts
                .iter()
                .filter(|name| !visited_consts.contains(*name))
                .cloned()
                .collect();
            for cname in pending_consts {
                visited_consts.insert(cname.clone());
                progressed = true;
                if let Some(decls) = self.const_map.get(cname.as_str()) {
                    for c in decls {
                        if closure == Closure::Verified {
                            refs.owners.insert(c.crate_name.clone());
                        }
                        collect_type_refs(&c.ty, refs);
                        collect_expr_refs(&c.value, &empty_env, refs);
                    }
                }
            }

            let pending_aliases: Vec<String> = ref_aliases
                .iter()
                .filter(|name| !visited_aliases.contains(*name))
                .cloned()
                .collect();
            for aname in pending_aliases {
                visited_aliases.insert(aname.clone());
                progressed = true;
                if let Some(decls) = self.alias_map.get(aname.as_str()) {
                    for ta in decls {
                        if closure == Closure::Verified {
                            refs.owners.insert(ta.crate_name.clone());
                        }
                        collect_type_refs(&ta.base, refs);
                        if let Some(r) = &ta.refinement {
                            let mut renv = HashMap::new();
                            renv.insert("v".to_string(), "$v".to_string());
                            collect_expr_refs(r, &renv, refs);
                        }
                    }
                }
            }

            let pending_ifaces: Vec<String> = refs
                .ifaces
                .iter()
                .filter(|name| !visited_ifaces.contains(*name))
                .cloned()
                .collect();
            for iname in pending_ifaces {
                visited_ifaces.insert(iname.clone());
                progressed = true;
                if let Some(decls) = self.iface_map.get(iname.as_str()) {
                    for iface in decls {
                        if closure == Closure::Verified {
                            refs.owners.insert(iface.crate_name.clone());
                        }
                        collect_iface_refs(iface, refs);
                    }
                }
            }

            if closure == Closure::Verified && progressed {
                for imp in &self.iface_impls {
                    if !refs
                        .ifaces
                        .iter()
                        .any(|name| last_segment(name) == last_segment(&imp.iface_name))
                        && !imp.method_fns.iter().any(|(_, name)| {
                            refs.callees.contains(name)
                                || refs
                                    .callees
                                    .contains(&word_hir::canonical_key(&imp.crate_name, name))
                        })
                    {
                        continue;
                    }
                    refs.owners.insert(imp.crate_name.clone());
                    refs.ifaces.insert(imp.iface_name.clone());
                    collect_type_refs(&imp.target_ty, refs);
                    for arg in &imp.iface_args {
                        collect_type_refs(arg, refs);
                    }
                    crate::refs::collect_type_bound_refs(&imp.type_bounds, refs);
                    refs.callees
                        .extend(imp.method_fns.iter().map(|(_, name)| name.clone()));
                }
            }
            if !progressed {
                break;
            }
        }
        if closure == Closure::Verified {
            for name in &refs.resources {
                for r in self.resource_map.get(name).into_iter().flatten() {
                    refs.owners.insert(r.crate_name.clone());
                }
            }
        }
        Expansion {
            contracts,
            drop_digests,
            template_digests,
            ref_consts,
            ref_aliases,
        }
    }

    fn hash_expansion(
        &self,
        h: &mut DomainHasher,
        refs: &SymbolRefs,
        closure: Closure,
        expansion: Expansion,
    ) {
        let Expansion {
            contracts,
            drop_digests,
            template_digests,
            ref_consts,
            ref_aliases,
        } = expansion;
        let edge = |h: &mut DomainHasher, kind, legacy| {
            if closure == Closure::Verified {
                h.write_dependency(kind);
            } else {
                h.write_tag(legacy);
            }
        };
        h.write_tag("CALLEES");
        h.write_u64(refs.callees.len() as u64);
        let mut callees: Vec<_> = refs
            .callees
            .iter()
            .map(|key| {
                let name = refs
                    .names
                    .as_ref()
                    .map_or_else(|| key.as_str().into(), |n| n.get(key));
                (name, key)
            })
            .collect();
        callees.sort_unstable();
        for (name, callee) in callees {
            if let Some(externs) = self.extern_by_name.get(callee) {
                h.write_tag("callee_extern");
                h.write_str(callee);
                let digests: BTreeSet<&str> = externs.iter().map(|(_, d)| d.as_str()).collect();
                h.write_u64(digests.len() as u64);
                for digest in digests {
                    h.write_str(digest);
                }
            }
            if let Some(matches) = self.fn_by_name.get(callee) {
                edge(h, DependencyKind::Contract, "callee_contract");
                h.write_str(&name);
                h.write_u64(matches.len() as u64);
                for (cf, ch) in matches {
                    let key = word_hir::canonical_key(&cf.crate_name, &cf.name);
                    h.write_str(contracts.get(&key).unwrap_or(ch));
                    if closure != Closure::Abi {
                        if let Some(sum) = self.summaries.by_key.get(&key) {
                            edge(h, DependencyKind::Summary, "callee_summary");
                            if refs.names.is_some() {
                                h.write_bytes(&refs.aliases.summary(sum));
                            } else {
                                h.write_bytes(&sum.canonical_bytes());
                            }
                        }
                    }
                }
            } else if self.extern_by_name.contains_key(callee) {
                continue;
            } else if is_builtin_callee(callee) {
                edge(h, DependencyKind::Builtin, "callee_builtin");
                h.write_str(callee);
            } else {
                h.write_tag("callee_unresolved");
                h.write_str(&format!("UNRESOLVED:{}", name));
            }
        }

        edge(h, DependencyKind::TypeLayout, "REF_TYPES");
        h.write_u64(refs.types.len() as u64);
        let mut ordered_types: Vec<_> = refs.types.iter().collect();
        ordered_types.sort_by_key(|k| refs.aliases.ty(k));
        for tname in ordered_types {
            h.write_type_name(tname);
            if refs.aliases.abstracted(tname) {
                h.write_tag("Parametric");
                if !refs.reads_layout {
                    continue;
                }
                if let Some((size, align)) = refs.aliases.layout(tname) {
                    h.write_tag("Layout");
                    h.write_u64(size);
                    h.write_u64(align);
                    continue;
                }
            }
            let structs = self
                .struct_map
                .get(tname.as_str())
                .map(Vec::as_slice)
                .unwrap_or(&[]);
            let enums = self
                .enum_map
                .get(tname.as_str())
                .map(Vec::as_slice)
                .unwrap_or(&[]);
            h.write_u64(structs.len() as u64);
            for s in structs {
                if closure == Closure::Verified {
                    if s.defaults.iter().any(Option::is_some) {
                        h.write_dependency(DependencyKind::Default);
                    }
                    if !s.models.is_empty() {
                        h.write_dependency(DependencyKind::Model);
                    }
                }
                hash_struct_decl(h, s);
            }
            h.write_u64(enums.len() as u64);
            for e in enums {
                hash_enum_decl(h, e);
            }
            if structs.is_empty() && enums.is_empty() {
                if self.alias_map.contains_key(tname.as_str()) {
                    h.write_str("ALIAS");
                } else {
                    h.write_str(&format!("UNRESOLVED_TYPE:{}", tname));
                }
            }
        }

        for (kind, tag, digests) in [
            (DependencyKind::Drop, "REF_DROPS", &drop_digests),
            (
                DependencyKind::TemplateBody,
                "TEMPLATE_BODIES",
                &template_digests,
            ),
        ] {
            edge(h, kind, tag);
            h.write_u64(digests.len() as u64);
            let mut entries: Vec<_> = digests
                .iter()
                .map(|(name, digest)| {
                    let key = if kind == DependencyKind::TemplateBody {
                        refs.names
                            .as_ref()
                            .map_or_else(|| name.as_str().into(), |n| n.get(name))
                    } else {
                        refs.aliases.ty(name).into()
                    };
                    (key, digest)
                })
                .collect();
            entries.sort_unstable();
            for (key, digest) in entries {
                h.write_str(&key);
                h.write_str(digest);
            }
        }

        h.write_tag("REF_RESOURCES");
        h.write_u64(refs.resources.len() as u64);
        for rname in &refs.resources {
            h.write_str(rname);
            if let Some(decls) = self.resource_map.get(rname.as_str()) {
                h.write_bool(true);
                h.write_u64(decls.len() as u64);
                for r in decls {
                    hash_resource_decl(h, r);
                }
            } else {
                h.write_bool(false);
                h.write_str(&format!("UNRESOLVED_RESOURCE:{}", rname));
            }
        }

        edge(h, DependencyKind::ConstValue, "REF_CONSTS");
        h.write_u64(ref_consts.len() as u64);
        for cname in &ref_consts {
            h.write_str(cname);
            if let Some(decls) = self.const_map.get(cname.as_str()) {
                h.write_bool(true);
                h.write_u64(decls.len() as u64);
                for c in decls {
                    hash_const_decl(h, c);
                }
            } else {
                h.write_bool(false);
                h.write_str(&format!("UNRESOLVED_CONST:{}", cname));
            }
        }

        edge(h, DependencyKind::Alias, "REF_TYPE_ALIASES");
        h.write_u64(ref_aliases.len() as u64);
        for aname in &ref_aliases {
            h.write_str(aname);
            if let Some(decls) = self.alias_map.get(aname.as_str()) {
                h.write_u64(decls.len() as u64);
                for ta in decls {
                    hash_type_alias(h, ta);
                }
            }
        }

        h.write_tag("REF_IFACES");
        h.write_u64(refs.ifaces.len() as u64);
        for iname in &refs.ifaces {
            h.write_str(iname);
            if let Some(decls) = self.iface_map.get(iname.as_str()) {
                h.write_bool(true);
                h.write_u64(decls.len() as u64);
                for iface in decls {
                    hash_iface_decl(h, iface);
                }
            } else {
                h.write_bool(false);
                h.write_str(&format!("UNRESOLVED_IFACE:{}", iname));
            }
        }

        if closure != Closure::Abi && !refs.ifaces.is_empty() {
            edge(h, DependencyKind::ImplSet, "REF_IFACE_IMPLS");
            let candidates = self.iface_impls.iter().filter(|imp| {
                closure == Closure::Proof
                    || refs
                        .ifaces
                        .iter()
                        .any(|name| last_segment(name) == last_segment(&imp.iface_name))
            });
            h.write_u64(candidates.clone().count() as u64);
            for imp in candidates {
                hash_iface_impl_decl(h, imp);
            }
        }
    }
}
