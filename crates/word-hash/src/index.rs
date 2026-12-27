use std::collections::BTreeMap;
use std::sync::Arc;

use word_ast::ast::*;

use crate::contract::{contract_hash, extern_contract_hash};

pub(crate) fn last_segment(name: &str) -> &str {
    name.rsplit("::").next().unwrap_or(name)
}

/// Pre-indexed symbol table for a `Program`, built once per verification pass so
/// hashing `F` functions runs in `O(F)` instead of rebuilding all symbol maps `F` times.
pub struct ProgramIndex<'a> {
    pub(crate) fn_by_name: BTreeMap<String, Vec<(&'a FnDecl, String)>>,
    pub(crate) extern_by_name: BTreeMap<String, Vec<(&'a ExternFnDecl, String)>>,
    pub(crate) drop_map: BTreeMap<&'a str, Vec<&'a DropDecl>>,
    pub(crate) struct_map: BTreeMap<String, Vec<&'a StructDecl>>,
    pub(crate) enum_map: BTreeMap<String, Vec<&'a EnumDecl>>,
    pub(crate) resource_map: BTreeMap<String, Vec<&'a ResourceDecl>>,
    pub(crate) const_map: BTreeMap<String, Vec<&'a ConstDecl>>,
    pub(crate) alias_map: BTreeMap<String, Vec<&'a TypeAlias>>,
    pub(crate) iface_map: BTreeMap<String, Vec<&'a IfaceDecl>>,
    pub(crate) iface_impls: Vec<&'a IfaceImplDecl>,
    pub(crate) program: &'a Program,
    pub(crate) plans: std::sync::OnceLock<BTreeMap<String, Vec<word_hir::ClosurePlan>>>,
    pub(crate) summaries: Arc<word_hir::SummaryStore>,
}

impl<'a> ProgramIndex<'a> {
    pub fn new(prog: &'a Program) -> Self {
        Self::with_summaries(prog, word_hir::compute_summaries(prog).into())
    }

    pub fn with_hir(prog: &'a Program, hir: &word_hir::HirProgram) -> Self {
        Self::with_summaries(prog, Arc::clone(&hir.summaries))
    }

    pub(crate) fn with_summaries(
        prog: &'a Program,
        summaries: Arc<word_hir::SummaryStore>,
    ) -> Self {
        let mut fn_by_name: BTreeMap<String, Vec<(&'a FnDecl, String)>> = BTreeMap::new();
        for func in &prog.functions {
            let ch = contract_hash(func);
            fn_by_name
                .entry(func.name.clone())
                .or_default()
                .push((func, ch.clone()));
            if !func.crate_name.is_empty() {
                fn_by_name
                    .entry(format!("{}::{}", func.crate_name, func.name))
                    .or_default()
                    .push((func, ch));
            }
        }
        for matches in fn_by_name.values_mut() {
            matches.sort_by(|(a, _), (b, _)| {
                a.crate_name
                    .cmp(&b.crate_name)
                    .then_with(|| a.name.cmp(&b.name))
            });
        }

        let mut extern_by_name: BTreeMap<String, Vec<(&'a ExternFnDecl, String)>> = BTreeMap::new();
        for ext in &prog.extern_fns {
            let ch = extern_contract_hash(ext);
            extern_by_name
                .entry(ext.name.clone())
                .or_default()
                .push((ext, ch.clone()));
            if !ext.crate_name.is_empty() {
                extern_by_name
                    .entry(format!("{}::{}", ext.crate_name, ext.name))
                    .or_default()
                    .push((ext, ch));
            }
        }

        let mut drop_map: BTreeMap<&'a str, Vec<&'a DropDecl>> = BTreeMap::new();
        for d in &prog.drops {
            drop_map
                .entry(last_segment(&d.type_name))
                .or_default()
                .push(d);
        }

        let mut struct_map: BTreeMap<String, Vec<&'a StructDecl>> = BTreeMap::new();
        for s in &prog.structs {
            struct_map.entry(s.name.clone()).or_default().push(s);
            if !s.crate_name.is_empty() {
                struct_map
                    .entry(format!("{}::{}", s.crate_name, s.name))
                    .or_default()
                    .push(s);
            }
        }
        for decls in struct_map.values_mut() {
            decls.sort_by(|a, b| a.crate_name.cmp(&b.crate_name));
        }

        let mut enum_map: BTreeMap<String, Vec<&'a EnumDecl>> = BTreeMap::new();
        for e in &prog.enums {
            enum_map.entry(e.name.clone()).or_default().push(e);
            if !e.crate_name.is_empty() {
                enum_map
                    .entry(format!("{}::{}", e.crate_name, e.name))
                    .or_default()
                    .push(e);
            }
        }
        for decls in enum_map.values_mut() {
            decls.sort_by(|a, b| a.crate_name.cmp(&b.crate_name));
        }

        let mut resource_map: BTreeMap<String, Vec<&'a ResourceDecl>> = BTreeMap::new();
        for r in &prog.resources {
            resource_map.entry(r.name.clone()).or_default().push(r);
            if !r.crate_name.is_empty() {
                resource_map
                    .entry(format!("{}::{}", r.crate_name, r.name))
                    .or_default()
                    .push(r);
            }
        }
        for decls in resource_map.values_mut() {
            decls.sort_by(|a, b| a.crate_name.cmp(&b.crate_name));
        }

        let mut const_map: BTreeMap<String, Vec<&'a ConstDecl>> = BTreeMap::new();
        for c in &prog.consts {
            const_map.entry(c.name.clone()).or_default().push(c);
            if !c.crate_name.is_empty() {
                const_map
                    .entry(format!("{}::{}", c.crate_name, c.name))
                    .or_default()
                    .push(c);
            }
        }
        for decls in const_map.values_mut() {
            decls.sort_by(|a, b| a.crate_name.cmp(&b.crate_name));
        }

        let mut alias_map: BTreeMap<String, Vec<&'a TypeAlias>> = BTreeMap::new();
        for ta in &prog.type_aliases {
            alias_map.entry(ta.name.clone()).or_default().push(ta);
            if !ta.crate_name.is_empty() {
                alias_map
                    .entry(format!("{}::{}", ta.crate_name, ta.name))
                    .or_default()
                    .push(ta);
            }
        }
        for decls in alias_map.values_mut() {
            decls.sort_by(|a, b| a.crate_name.cmp(&b.crate_name));
        }

        let mut iface_map: BTreeMap<String, Vec<&'a IfaceDecl>> = BTreeMap::new();
        for iface in &prog.ifaces {
            iface_map.entry(iface.name.clone()).or_default().push(iface);
            if !iface.crate_name.is_empty() {
                iface_map
                    .entry(format!("{}::{}", iface.crate_name, iface.name))
                    .or_default()
                    .push(iface);
            }
            let short = iface.name.rsplit("::").next().unwrap_or(&iface.name);
            let short = short.rsplit_once("__").map_or(short, |(_, t)| t);
            if short != iface.name {
                iface_map.entry(short.to_string()).or_default().push(iface);
            }
        }
        for decls in iface_map.values_mut() {
            decls.sort_by(|a, b| {
                a.crate_name
                    .cmp(&b.crate_name)
                    .then_with(|| a.name.cmp(&b.name))
            });
            decls.dedup_by(|a, b| std::ptr::eq(*a, *b));
        }

        let mut iface_impls: Vec<&'a IfaceImplDecl> = prog.iface_impls.iter().collect();
        iface_impls.sort_by(|a, b| {
            a.crate_name
                .cmp(&b.crate_name)
                .then_with(|| a.iface_name.cmp(&b.iface_name))
                .then_with(|| a.target_base.cmp(&b.target_base))
                .then_with(|| a.target_ty.display().cmp(&b.target_ty.display()))
                .then_with(|| a.method_fns.cmp(&b.method_fns))
        });

        Self {
            fn_by_name,
            extern_by_name,
            drop_map,
            struct_map,
            enum_map,
            resource_map,
            const_map,
            alias_map,
            iface_map,
            iface_impls,
            program: prog,
            plans: Default::default(),
            summaries,
        }
    }
}
