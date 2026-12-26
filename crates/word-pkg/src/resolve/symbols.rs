use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::PathBuf;

use word_ast::ast::{Span, TypeAlias, UseDecl};
use word_ast::sourcemap::SourceMap;
use word_parse::lexer::{Token, TokenKind};

use super::consts::ConstValues;
use super::errors::span_error;
use crate::graph::{CrateSpec, WorkspaceGraph};
use crate::manifest::CrateKind;
use crate::{PkgError, PkgErrorCode};

// ---------------------------------------------------------------------------
// Internal structures & helpers
// ---------------------------------------------------------------------------

pub(super) struct TokenizedFile {
    pub(super) file_id: u32,
    pub(super) path: PathBuf,
    pub(super) tokens: Vec<Token>,
    pub(super) ranges: Vec<word_ast::ByteRange>,
    pub(super) raw_uses: Vec<UseDecl>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum RawSymKind {
    Fn,
    Struct,
    Enum,
    Resource,
    Const,
    TypeAlias,
    Iface,
}

#[derive(Debug, Default)]
pub(super) struct RawCatalog {
    pub(super) symbols: BTreeMap<String, Vec<(RawSymKind, bool)>>,
    pub(super) structs: BTreeMap<String, bool>,
    pub(super) enums: BTreeMap<String, bool>,
    pub(super) resources: BTreeMap<String, bool>,
    pub(super) consts: BTreeMap<String, bool>,
    pub(super) type_aliases: BTreeMap<String, bool>,
    pub(super) ifaces: BTreeMap<String, bool>,
    pub(super) fns: BTreeMap<String, bool>,
    pub(super) raw_fns: BTreeSet<String>,
}

impl RawCatalog {
    pub(super) fn record_symbol(&mut self, name: String, kind: RawSymKind, is_pub: bool) {
        let entry = self.symbols.entry(name).or_default();
        if let Some(existing) = entry.iter_mut().find(|(k, _)| *k == kind) {
            existing.1 |= is_pub;
        } else {
            entry.push((kind, is_pub));
        }
    }
}

#[derive(Debug, Default)]
pub(super) struct FileScope {
    pub(super) file_id: u32,
    pub(super) const_names: BTreeSet<String>,
    pub(super) explicit: BTreeMap<String, Vec<(String, String, RawSymKind)>>,
    pub(super) wildcard: BTreeMap<String, Vec<(String, String, RawSymKind)>>,
    pub(super) wildcard_crates: BTreeSet<String>,
}

#[derive(Debug, Default)]
pub(super) struct LocalCrateSymbols {
    pub(super) structs: BTreeMap<String, bool>,
    pub(super) enums: BTreeMap<String, (bool, BTreeSet<String>)>,
    pub(super) resources: BTreeMap<String, (bool, BTreeSet<String>)>,
    pub(super) consts: BTreeMap<String, bool>,
    pub(super) type_aliases: BTreeMap<String, bool>,
    pub(super) ifaces: BTreeMap<String, bool>,
    pub(super) fns: BTreeMap<String, bool>,
    pub(super) raw_fns: BTreeSet<String>,
}

impl LocalCrateSymbols {
    pub(super) fn symbol_name(&self, spec: &CrateSpec, name: &str) -> String {
        if self.raw_fns.contains(name) {
            name.to_string()
        } else {
            mangled_fn_name(spec, name)
        }
    }

    pub(super) fn has_type_name(&self, name: &str) -> bool {
        self.structs.contains_key(name)
            || self.enums.contains_key(name)
            || self.resources.contains_key(name)
            || self.type_aliases.contains_key(name)
            || self.ifaces.contains_key(name)
    }
}

#[derive(Debug, Default)]
pub(super) struct ResolvedExports {
    pub(super) pub_fns: BTreeMap<String, String>,
    pub(super) pub_structs: BTreeMap<String, String>,
    pub(super) pub_enums: BTreeMap<String, (String, BTreeSet<String>)>,
    pub(super) pub_resources: BTreeMap<String, (String, BTreeSet<String>)>,
    pub(super) pub_consts: BTreeMap<String, String>,
    pub(super) pub_const_values: ConstValues,
    pub(super) pub_type_aliases: BTreeMap<String, TypeAlias>,
    pub(super) alias_nodes: BTreeMap<String, usize>,
    pub(super) pub_ifaces: BTreeMap<String, String>,
}

pub(super) fn mangle(crate_ident: &str, sym: &str) -> String {
    format!("{}__{}", crate_ident, sym)
}

pub(super) type TypeVis = BTreeMap<String, (String, String, bool, RawSymKind)>;
pub(super) type SymVis = BTreeMap<String, (String, String, bool)>;

pub(super) fn mangled_fn_name(spec: &CrateSpec, name: &str) -> String {
    if spec.kind == CrateKind::Bin && name == "main" {
        "main".to_string()
    } else {
        mangle(&spec.ident, name)
    }
}

pub(super) fn insert_type_vis(
    table: &mut BTreeMap<String, (String, String, bool, RawSymKind)>,
    key: String,
    owner_crate: String,
    orig_name: String,
    is_pub: bool,
    kind: RawSymKind,
) -> Result<(), PkgError> {
    if let Some((prev_crate, prev_orig, _, prev_kind)) = table.get(&key) {
        if prev_crate != &owner_crate || prev_kind != &kind {
            return Err(PkgError::new(
                PkgErrorCode::DuplicateSymbol,
                format!(
                    "mangled symbol '{}' collides between '{}::{}' and '{}::{}'",
                    key, prev_crate, prev_orig, owner_crate, orig_name
                ),
            )
            .with_crate(&owner_crate)
            .with_hint("rename one of the colliding crates or symbols"));
        }
    }
    table.insert(key, (owner_crate, orig_name, is_pub, kind));
    Ok(())
}

pub(super) fn insert_sym_vis(
    table: &mut BTreeMap<String, (String, String, bool)>,
    key: String,
    owner_crate: String,
    orig_name: String,
    is_pub: bool,
) -> Result<(), PkgError> {
    if let Some((prev_crate, prev_orig, _)) = table.get(&key) {
        if prev_crate != &owner_crate {
            return Err(PkgError::new(
                PkgErrorCode::DuplicateSymbol,
                format!(
                    "mangled symbol '{}' collides between '{}::{}' and '{}::{}'",
                    key, prev_crate, prev_orig, owner_crate, orig_name
                ),
            )
            .with_crate(&owner_crate)
            .with_hint("rename one of the colliding crates or symbols"));
        }
    }
    table.insert(key, (owner_crate, orig_name, is_pub));
    Ok(())
}

pub(super) fn check_raw_symbol(
    name: &str,
    spec: &CrateSpec,
    graph: &WorkspaceGraph,
    span: Span,
    source_map: &SourceMap,
) -> Result<(), PkgError> {
    let shadows_mangled = graph.crates.values().any(|c| {
        name.strip_prefix(c.ident.as_str())
            .is_some_and(|rest| rest.starts_with("__"))
    });
    if name == "main" || shadows_mangled {
        return Err(span_error(
            PkgErrorCode::DuplicateSymbol,
            format!("C symbol '{}' is reserved by WORD", name),
            &spec.name,
            span,
            source_map,
            "C symbols may not be `main` or start with `<crate_name>__`",
        ));
    }
    Ok(())
}

pub(super) fn reserved_link_names(
    graph: &WorkspaceGraph,
    raw_catalogs: &BTreeMap<String, RawCatalog>,
) -> HashMap<String, (String, String)> {
    let mut reserved = HashMap::new();
    for (crate_name, catalog) in raw_catalogs {
        let ident = &graph.crates[crate_name].ident;
        for symbol in catalog.symbols.keys() {
            reserved.insert(mangle(ident, symbol), (crate_name.clone(), symbol.clone()));
        }
    }
    reserved
}

pub(super) fn reject_reserved_identifiers(
    files: &[TokenizedFile],
    reserved: &HashMap<String, (String, String)>,
    crate_name: &str,
    source_map: &SourceMap,
) -> Result<(), PkgError> {
    for tf in files {
        for token in &tf.tokens {
            let TokenKind::Ident(word) = &token.kind else {
                continue;
            };
            if let Some((owner, symbol)) = reserved.get(word) {
                return Err(span_error(
                    PkgErrorCode::DuplicateSymbol,
                    format!(
                        "identifier '{word}' is reserved: it is the linked name of '{owner}::{symbol}'"
                    ),
                    crate_name,
                    token.span,
                    source_map,
                    "rename the identifier; refer to imported items by their source name",
                ));
            }
        }
    }
    Ok(())
}
