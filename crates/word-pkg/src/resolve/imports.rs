use std::collections::{BTreeMap, HashMap, HashSet};

use word_ast::ast::{Type, Expr, UseDecl};
use word_ast::sourcemap::SourceMap;

use crate::builtins::reject_builtin_name;
use crate::graph::{CrateSpec, WorkspaceGraph};
use crate::{normalize_crate_ident, PkgError, PkgErrorCode};
use super::symbols::{RawSymKind, RawCatalog, FileScope, ResolvedExports};
use super::sources::resolve_declared_dep_crate;
use super::aliases::AliasMap;
use super::errors::span_error;

pub(super) fn build_file_scope(
    spec: &CrateSpec,
    uses: &[UseDecl],
    graph: &WorkspaceGraph,
    raw_catalogs: &BTreeMap<String, RawCatalog>,
    source_map: &SourceMap,
) -> Result<FileScope, PkgError> {
    let mut scope = FileScope::default();

    for u in uses {
        let target_ident = normalize_crate_ident(&u.crate_name);
        let target_crate = if target_ident == spec.ident {
            spec.name.clone()
        } else {
            resolve_declared_dep_crate(spec, &u.crate_name, u.span, graph, source_map)?
        };
        let is_cross_crate = target_crate != spec.name;
        let catalog = &raw_catalogs[&target_crate];

        if u.symbols.len() == 1 && u.symbols[0] == "*" {
            if scope.wildcard_crates.insert(target_crate.clone()) {
                for (sym, entries) in &catalog.symbols {
                    for &(kind, is_pub) in entries {
                        if !is_cross_crate || is_pub {
                            scope
                                .wildcard
                                .entry(sym.clone())
                                .or_default()
                                .push((target_crate.clone(), sym.clone(), kind));
                        }
                    }
                }
            }
            continue;
        }

        for sym in &u.symbols {
            let Some(entries) = catalog.symbols.get(sym) else {
                return Err(span_error(
                    PkgErrorCode::UnresolvedSymbol,
                    format!(
                        "symbol '{}' does not exist in crate '{}'",
                        sym, target_crate
                    ),
                    &spec.name,
                    u.span,
                    source_map,
                    &format!(
                        "check the symbol spelling in crate '{}'",
                        target_crate
                    ),
                ));
            };

            if entries.iter().any(|(kind, _)| *kind == RawSymKind::Fn) {
                reject_builtin_name("imported function", sym, &spec.name, u.span, source_map)?;
            }

            let accessible: Vec<RawSymKind> = entries
                .iter()
                .filter(|(_, is_pub)| !is_cross_crate || *is_pub)
                .map(|(k, _)| *k)
                .collect();

            if accessible.is_empty() {
                return Err(span_error(
                    PkgErrorCode::VisibilityDenied,
                    format!(
                        "cannot import private symbol '{}::{}' from crate '{}'",
                        u.crate_name, sym, target_crate
                    ),
                    &spec.name,
                    u.span,
                    source_map,
                    &format!("mark '{}' as `pub` in crate '{}'", sym, target_crate),
                ));
            }

            if let Some(prev_list) = scope.explicit.get(sym) {
                if let Some((prev_crate, _, _)) =
                    prev_list.iter().find(|(pc, _, _)| pc != &target_crate)
                {
                    return Err(span_error(
                        PkgErrorCode::DuplicateSymbol,
                        format!(
                            "symbol '{}' is imported from both '{}' and '{}'",
                            sym, prev_crate, target_crate
                        ),
                        &spec.name,
                        u.span,
                        source_map,
                        "use qualified paths `crate_name::Symbol` to disambiguate",
                    ));
                }
            }
            let slot = scope.explicit.entry(sym.clone()).or_default();
            for kind in accessible {
                let item = (target_crate.clone(), sym.clone(), kind);
                if !slot.contains(&item) {
                    slot.push(item);
                }
            }
        }
    }

    Ok(scope)
}

pub(super) fn build_base_known_types(
    spec: &CrateSpec,
    graph: &WorkspaceGraph,
    raw_catalogs: &BTreeMap<String, RawCatalog>,
    dep_pub_aliases_qualified: &HashMap<String, (Type, Option<Expr>)>,
) -> (HashSet<String>, HashSet<String>) {
    let mut structs = HashSet::new();
    let mut enums = HashSet::new();

    if let Some(local) = raw_catalogs.get(&spec.name) {
        for s in local.structs.keys() {
            structs.insert(s.clone());
        }
        for e in local.enums.keys() {
            enums.insert(e.clone());
        }
    }

    // Register all workspace qualified types (`crate_ident::Type`) so that even private or
    // undeclared cross-crate type references parse into AST nodes and receive exact
    // `E_VISIBILITY_DENIED` or `E_DEP_MISSING` diagnostics during resolution.
    for (other_name, other_cat) in raw_catalogs {
        let other_ident = &graph.crates[other_name].ident;
        for s in other_cat.structs.keys() {
            structs.insert(format!("{}::{}", other_ident, s));
        }
        for e in other_cat.enums.keys() {
            enums.insert(format!("{}::{}", other_ident, e));
        }
        for ta in other_cat.type_aliases.keys() {
            let qual = format!("{}::{}", other_ident, ta);
            if !dep_pub_aliases_qualified.contains_key(&qual) {
                structs.insert(qual);
            }
        }
    }

    (structs, enums)
}

pub(super) struct CrateTypes<'a> {
    pub(super) base_structs: &'a HashSet<String>,
    pub(super) base_enums: &'a HashSet<String>,
    pub(super) dep_pub_aliases_qualified: &'a AliasMap,
    pub(super) raw_catalogs: &'a BTreeMap<String, RawCatalog>,
    pub(super) crate_exports: &'a BTreeMap<String, ResolvedExports>,
}

pub(super) struct KnownTypes {
    pub(super) structs: HashSet<String>,
    pub(super) enums: HashSet<String>,
    pub(super) aliases: AliasMap,
}

pub(super) fn augment_known_types_for_file(
    crate_types: &CrateTypes,
    crate_local_aliases: &AliasMap,
    mentioned: &HashSet<String>,
    scope: &FileScope,
) -> KnownTypes {
    let CrateTypes {
        base_structs,
        base_enums,
        dep_pub_aliases_qualified,
        raw_catalogs,
        crate_exports,
    } = *crate_types;
    let mut known = KnownTypes {
        structs: base_structs.clone(),
        enums: base_enums.clone(),
        aliases: dep_pub_aliases_qualified
            .iter()
            .chain(crate_local_aliases)
            .filter(|(name, _)| mentioned.contains(*name))
            .map(|(name, alias)| (name.clone(), alias.clone()))
            .collect(),
    };

    fn register_imported(
        known: &mut KnownTypes,
        mentioned: &HashSet<String>,
        crate_exports: &BTreeMap<String, ResolvedExports>,
        sym: &str,
        dep_crate: &str,
        kind: RawSymKind,
    ) {
        match kind {
            RawSymKind::Struct => {
                known.structs.insert(sym.to_string());
            }
            RawSymKind::Enum => {
                known.enums.insert(sym.to_string());
            }
            RawSymKind::TypeAlias if mentioned.contains(sym) => {
                if let Some(exp) = crate_exports.get(dep_crate) {
                    if let Some(ta) = exp.pub_type_aliases.get(sym) {
                        known
                            .aliases
                            .insert(sym.to_string(), (ta.base.clone(), ta.refinement.clone()));
                    }
                }
            }
            RawSymKind::TypeAlias
            | RawSymKind::Fn
            | RawSymKind::Const
            | RawSymKind::Resource
            | RawSymKind::Iface => {}
        }
    }

    for (sym, candidates) in &scope.wildcard {
        let type_cands: Vec<_> = candidates
            .iter()
            .filter(|(_, _, k)| {
                matches!(
                    k,
                    RawSymKind::Struct | RawSymKind::Enum | RawSymKind::TypeAlias
                )
            })
            .collect();
        if type_cands.len() == 1 {
            let (dep_crate, _, kind) = type_cands[0];
            if !known.structs.contains(sym)
                && !known.enums.contains(sym)
                && !known.aliases.contains_key(sym)
            {
                register_imported(
                    &mut known,
                    mentioned,
                    crate_exports,
                    sym,
                    dep_crate,
                    *kind,
                );
            }
        }
    }

    for (sym, entries) in &scope.explicit {
        if !base_structs.contains(sym)
            && !base_enums.contains(sym)
            && !crate_local_aliases.contains_key(sym)
        {
            for (dep_crate, _, kind) in entries {
                register_imported(
                    &mut known,
                    mentioned,
                    crate_exports,
                    sym,
                    dep_crate,
                    *kind,
                );
            }
        }
    }

    // Also register private structs/enums from wildcard-imported crates ONLY if not already defined
    // locally or explicitly imported, so referencing them parses cleanly and gets E_VISIBILITY_DENIED.
    for wc_crate in &scope.wildcard_crates {
        if let Some(cat) = raw_catalogs.get(wc_crate) {
            for (s, &is_pub) in &cat.structs {
                if !is_pub
                    && !known.structs.contains(s)
                    && !known.enums.contains(s)
                    && !known.aliases.contains_key(s)
                {
                    known.structs.insert(s.clone());
                }
            }
            for (e, &is_pub) in &cat.enums {
                if !is_pub
                    && !known.structs.contains(e)
                    && !known.enums.contains(e)
                    && !known.aliases.contains_key(e)
                {
                    known.enums.insert(e.clone());
                }
            }
        }
    }

    known
}
