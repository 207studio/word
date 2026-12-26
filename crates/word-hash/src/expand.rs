use std::collections::{BTreeSet, HashMap};

use word_ast::ast::Program;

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

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Closure {
    Proof,
    Abi,
}

struct Expansion {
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
                        collect_fn_sig_refs(cf, refs);
                        if closure == Closure::Abi && !cf.type_params.is_empty() {
                            let digest = fn_body_hash(cf, refs);
                            template_digests.insert((callee.clone(), digest));
                        }
                    }
                }
                if let Some(matches) = self.extern_by_name.get(&callee) {
                    for (ext, _) in matches {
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
                        for pty in e.variants.iter().filter_map(|v| v.payload.as_ref()) {
                            collect_type_refs(pty, refs);
                        }
                    }
                }
                if let Some(drops) = self.drop_map.get(last_segment(&tname)) {
                    for d in drops {
                        let with_body = closure == Closure::Proof || !d.type_params.is_empty();
                        refs.types.insert(d.type_name.clone());
                        let digest = drop_decl_hash(d, with_body, refs);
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
                        collect_iface_refs(iface, refs);
                    }
                }
            }

            if !progressed {
                break;
            }
        }
        Expansion {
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
            drop_digests,
            template_digests,
            ref_consts,
            ref_aliases,
        } = expansion;
        h.write_tag("CALLEES");
        h.write_u64(refs.callees.len() as u64);
        for callee in &refs.callees {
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
                h.write_tag("callee_contract");
                h.write_str(callee);
                h.write_u64(matches.len() as u64);
                for (cf, ch) in matches {
                    h.write_str(ch);
                    if closure == Closure::Proof {
                        let key = word_hir::canonical_key(&cf.crate_name, &cf.name);
                        if let Some(sum) = self.summaries.by_key.get(&key) {
                            h.write_tag("callee_summary");
                            h.write_bytes(&sum.canonical_bytes());
                        }
                    }
                }
            } else if self.extern_by_name.contains_key(callee) {
                continue;
            } else if is_builtin_callee(callee) {
                h.write_tag("callee_builtin");
                h.write_str(callee);
            } else {
                h.write_tag("callee_unresolved");
                h.write_str(&format!("UNRESOLVED:{}", callee));
            }
        }

        h.write_tag("REF_TYPES");
        h.write_u64(refs.types.len() as u64);
        for tname in &refs.types {
            h.write_str(tname);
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

        for (tag, digests) in [
            ("REF_DROPS", &drop_digests),
            ("TEMPLATE_BODIES", &template_digests),
        ] {
            h.write_tag(tag);
            h.write_u64(digests.len() as u64);
            for (name, digest) in digests {
                h.write_str(name);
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

        h.write_tag("REF_CONSTS");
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

        h.write_tag("REF_TYPE_ALIASES");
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

        if closure == Closure::Proof && !refs.ifaces.is_empty() {
            h.write_tag("REF_IFACE_IMPLS");
            h.write_u64(self.iface_impls.len() as u64);
            for imp in &self.iface_impls {
                hash_iface_impl_decl(h, imp);
            }
        }
    }
}

pub(crate) fn expand_and_hash_symbol_refs(
    prog: &Program,
    h: &mut DomainHasher,
    refs: &mut SymbolRefs,
    closure: Closure,
) {
    ProgramIndex::new(prog).expand_and_hash(h, refs, closure);
}
