use std::collections::BTreeSet;

use word_ast::ast::{
    ConstDecl, DropDecl, EnumDecl, ExternFnDecl, FnDecl, IfaceDecl, IfaceImplDecl, Program,
    ResourceDecl, StructDecl, TypeAlias,
};
use word_ast::sourcemap::SourceMap;

use super::errors::span_error;
use super::pipeline::Globals;
use super::symbols::{
    check_raw_symbol, insert_sym_vis, insert_type_vis, mangle, LocalCrateSymbols, RawSymKind,
};
use crate::ffi::extern_signature;
use crate::graph::{CrateSpec, WorkspaceGraph};
use crate::{PkgError, PkgErrorCode};

pub(super) struct RawDecls {
    pub(super) consts: Vec<(usize, ConstDecl)>,
    pub(super) resources: Vec<(usize, ResourceDecl)>,
    pub(super) structs: Vec<(usize, StructDecl)>,
    pub(super) enums: Vec<(usize, EnumDecl)>,
    pub(super) aliases: Vec<(usize, TypeAlias)>,
    pub(super) ifaces: Vec<(usize, IfaceDecl)>,
    pub(super) iface_impls: Vec<(usize, IfaceImplDecl)>,
    pub(super) fns: Vec<(usize, FnDecl)>,
    pub(super) externs: Vec<(usize, ExternFnDecl)>,
    pub(super) drops: Vec<(usize, DropDecl)>,
}

pub(super) fn collect_declarations(
    spec: &CrateSpec,
    graph: &WorkspaceGraph,
    source_map: &SourceMap,
    parsed_files: Vec<(usize, Program)>,
) -> Result<(RawDecls, LocalCrateSymbols), PkgError> {
    // 2d. Merge crate declarations, tag with `crate_name`, and reject intra-crate duplicates.
    let mut local_symbols = LocalCrateSymbols::default();
    let mut raw_consts: Vec<(usize, ConstDecl)> = Vec::new();
    let mut raw_resources: Vec<(usize, ResourceDecl)> = Vec::new();
    let mut tuples = BTreeSet::new();
    let mut raw_structs: Vec<(usize, StructDecl)> = Vec::new();
    let mut raw_enums: Vec<(usize, EnumDecl)> = Vec::new();
    let mut raw_aliases: Vec<(usize, TypeAlias)> = Vec::new();
    let mut raw_ifaces: Vec<(usize, IfaceDecl)> = Vec::new();
    let mut raw_iface_impls: Vec<(usize, IfaceImplDecl)> = Vec::new();
    let mut raw_fns: Vec<(usize, FnDecl)> = Vec::new();
    let mut raw_externs: Vec<(usize, ExternFnDecl)> = Vec::new();
    let mut raw_drops: Vec<(usize, DropDecl)> = Vec::new();

    for (file_idx, prog) in parsed_files {
        raw_externs.extend(prog.extern_fns.into_iter().map(|d| (file_idx, d)));
        raw_drops.extend(prog.drops.into_iter().map(|d| (file_idx, d)));
        for mut iface in prog.ifaces {
            iface.crate_name = spec.name.clone();
            if local_symbols.has_type_name(&iface.name) {
                return Err(span_error(
                    PkgErrorCode::DuplicateSymbol,
                    format!(
                        "duplicate type/interface '{}' in crate '{}'",
                        iface.name, spec.name
                    ),
                    &spec.name,
                    iface.span,
                    source_map,
                    "give each struct, enum, resource, type alias, and interface a unique name within the crate",
                ));
            }
            local_symbols
                .ifaces
                .insert(iface.name.clone(), iface.is_pub);
            raw_ifaces.push((file_idx, iface));
        }
        for mut imp in prog.iface_impls {
            imp.crate_name = spec.name.clone();
            raw_iface_impls.push((file_idx, imp));
        }
        for mut c in prog.consts {
            c.crate_name = spec.name.clone();
            if local_symbols
                .consts
                .insert(c.name.clone(), c.is_pub)
                .is_some()
            {
                return Err(span_error(
                    PkgErrorCode::DuplicateSymbol,
                    format!("duplicate const '{}' in crate '{}'", c.name, spec.name),
                    &spec.name,
                    c.span,
                    source_map,
                    "rename or remove the duplicate const declaration",
                ));
            }
            raw_consts.push((file_idx, c));
        }
        for mut r in prog.resources {
            r.crate_name = spec.name.clone();
            if local_symbols.has_type_name(&r.name) {
                return Err(span_error(
                    PkgErrorCode::DuplicateSymbol,
                    format!("duplicate type/resource '{}' in crate '{}'", r.name, spec.name),
                    &spec.name,
                    r.span,
                    source_map,
                    "give each struct, enum, resource, and type alias a unique name within the crate",
                ));
            }
            let states: BTreeSet<String> = r.states.iter().cloned().collect();
            local_symbols
                .resources
                .insert(r.name.clone(), (r.is_pub, states));
            raw_resources.push((file_idx, r));
        }
        for mut s in prog.structs {
            if let Some(arity) = word_ast::ast::tuple_arity(&s.name) {
                if tuples.insert(arity) {
                    raw_structs.push((file_idx, s));
                }
                continue;
            }
            s.crate_name = spec.name.clone();
            if local_symbols.has_type_name(&s.name) {
                return Err(span_error(
                    PkgErrorCode::DuplicateSymbol,
                    format!("duplicate type/struct '{}' in crate '{}'", s.name, spec.name),
                    &spec.name,
                    s.span,
                    source_map,
                    "give each struct, enum, resource, and type alias a unique name within the crate",
                ));
            }
            local_symbols.structs.insert(s.name.clone(), s.is_pub);
            raw_structs.push((file_idx, s));
        }
        for mut e in prog.enums {
            e.crate_name = spec.name.clone();
            if local_symbols.has_type_name(&e.name) {
                return Err(span_error(
                    PkgErrorCode::DuplicateSymbol,
                    format!("duplicate type/enum '{}' in crate '{}'", e.name, spec.name),
                    &spec.name,
                    e.span,
                    source_map,
                    "give each struct, enum, resource, and type alias a unique name within the crate",
                ));
            }
            let variants: BTreeSet<String> = e.variants.iter().map(|v| v.name.clone()).collect();
            local_symbols
                .enums
                .insert(e.name.clone(), (e.is_pub, variants));
            raw_enums.push((file_idx, e));
        }
        for mut ta in prog.type_aliases {
            ta.crate_name = spec.name.clone();
            if local_symbols.has_type_name(&ta.name) {
                return Err(span_error(
                    PkgErrorCode::DuplicateSymbol,
                    format!("duplicate type alias '{}' in crate '{}'", ta.name, spec.name),
                    &spec.name,
                    ta.span,
                    source_map,
                    "give each struct, enum, resource, and type alias a unique name within the crate",
                ));
            }
            local_symbols
                .type_aliases
                .insert(ta.name.clone(), ta.is_pub);
            raw_aliases.push((file_idx, ta));
        }
        for mut f in prog.functions {
            f.crate_name = spec.name.clone();
            if local_symbols.fns.insert(f.name.clone(), f.is_pub).is_some() {
                return Err(span_error(
                    PkgErrorCode::DuplicateSymbol,
                    format!("duplicate function '{}' in crate '{}'", f.name, spec.name),
                    &spec.name,
                    f.span,
                    source_map,
                    "rename or remove the duplicate function",
                ));
            }
            if f.is_extern_c {
                check_raw_symbol(&f.name, spec, graph, f.span, source_map)?;
                local_symbols.raw_fns.insert(f.name.clone());
            }
            raw_fns.push((file_idx, f));
        }
    }

    let mut unique_externs: Vec<(usize, ExternFnDecl)> = Vec::new();
    for (file_idx, mut d) in raw_externs {
        d.crate_name = spec.name.clone();
        check_raw_symbol(&d.name, spec, graph, d.span, source_map)?;
        if let Some((_, prev)) = unique_externs.iter_mut().find(|(_, p)| p.name == d.name) {
            if extern_signature(prev) == extern_signature(&d) {
                prev.is_pub |= d.is_pub;
                local_symbols.fns.insert(d.name.clone(), prev.is_pub);
                continue;
            }
        }
        if local_symbols.fns.insert(d.name.clone(), d.is_pub).is_some() {
            return Err(span_error(
                PkgErrorCode::DuplicateSymbol,
                format!(
                    "duplicate or conflicting function '{}' in crate '{}'",
                    d.name, spec.name
                ),
                &spec.name,
                d.span,
                source_map,
                "declare each C symbol once per crate with a single signature",
            ));
        }
        local_symbols.raw_fns.insert(d.name.clone());
        unique_externs.push((file_idx, d));
    }

    Ok((
        RawDecls {
            consts: raw_consts,
            resources: raw_resources,
            structs: raw_structs,
            enums: raw_enums,
            aliases: raw_aliases,
            ifaces: raw_ifaces,
            iface_impls: raw_iface_impls,
            fns: raw_fns,
            externs: unique_externs,
            drops: raw_drops,
        },
        local_symbols,
    ))
}

pub(super) fn record_local_visibility(
    spec: &CrateSpec,
    local_symbols: &LocalCrateSymbols,
    globals: &mut Globals,
) -> Result<(), PkgError> {
    let Globals {
        type_vis: global_type_vis,
        const_vis: global_const_vis,
        fn_vis: global_fn_vis,
        ..
    } = globals;
    // Record authoritative crate-local mangled visibility entries for E_PRIVATE_IN_PUBLIC
    // and alias / anti-spoofing checking.
    for (sname, &is_pub) in &local_symbols.structs {
        insert_type_vis(
            global_type_vis,
            mangle(&spec.ident, sname),
            spec.name.clone(),
            sname.clone(),
            is_pub,
            RawSymKind::Struct,
        )?;
    }
    for (ename, &(is_pub, _)) in &local_symbols.enums {
        insert_type_vis(
            global_type_vis,
            mangle(&spec.ident, ename),
            spec.name.clone(),
            ename.clone(),
            is_pub,
            RawSymKind::Enum,
        )?;
    }
    for (rname, &(is_pub, _)) in &local_symbols.resources {
        insert_type_vis(
            global_type_vis,
            mangle(&spec.ident, rname),
            spec.name.clone(),
            rname.clone(),
            is_pub,
            RawSymKind::Resource,
        )?;
    }
    for (iname, &is_pub) in &local_symbols.ifaces {
        insert_type_vis(
            global_type_vis,
            mangle(&spec.ident, iname),
            spec.name.clone(),
            iname.clone(),
            is_pub,
            RawSymKind::Iface,
        )?;
    }
    for (cname_sym, &is_pub) in &local_symbols.consts {
        insert_sym_vis(
            global_const_vis,
            mangle(&spec.ident, cname_sym),
            spec.name.clone(),
            cname_sym.clone(),
            is_pub,
        )?;
    }
    for (fname, &is_pub) in &local_symbols.fns {
        if local_symbols.raw_fns.contains(fname) {
            continue;
        }
        insert_sym_vis(
            global_fn_vis,
            mangle(&spec.ident, fname),
            spec.name.clone(),
            fname.clone(),
            is_pub,
        )?;
    }
    Ok(())
}
