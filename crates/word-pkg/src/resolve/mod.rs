use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use word_ast::ast::Program;
use word_ast::sourcemap::SourceMap;

use crate::graph::WorkspaceGraph;
use crate::manifest::CrateKind;
use crate::{PkgError, PkgErrorCode};

pub(crate) mod alias_budget;
mod aliases;
mod collect;
mod consts;
mod decls;
mod enum_variant;
mod errors;
mod expr;
mod format;
mod front_end;
mod functions;
mod iface_decls;
mod imports;
mod link;
mod pipeline;
mod pub_vis;
mod pub_vis_expr;
mod pub_vis_stmts;
mod scan;
mod scan_impl;
mod sources;
mod stmt;
mod symbols;
mod types;
mod verify;

use aliases::AliasDecl;
pub(crate) use errors::span_error;
pub use sources::{selected_sources, single_file_graph};
pub use stmt::{collection_constructor_hint, method_hint, unresolved_constructor};
use symbols::{FileScope, RawCatalog, RawSymKind, ResolvedExports, TokenizedFile};

#[derive(Debug, Clone)]
pub struct ResolvedCrate {
    pub name: String,
    pub ident: String,
    pub kind: CrateKind,
    pub targets: Option<BTreeSet<String>>,
    pub allowed_effects: Option<BTreeSet<String>>,
    pub deps: BTreeSet<String>,
    /// Standalone resolved program containing ONLY this crate's declarations (mangled names,
    /// concrete array lengths, empty `uses`).
    pub own_program: Program,
    pub resolved_program: Program,
    pub verify_program: Program,
    /// Domain-separated SHA-256 public ABI Merkle root for this crate.
    pub crate_abi_hash: String,
    /// Direct dependency canonical crate name -> dependency `crate_abi_hash`.
    pub dep_abi_hashes: BTreeMap<String, String>,
    /// Source files loaded for this crate in deterministic order `(file_id, path)`.
    pub source_files: Vec<(u32, PathBuf)>,
}

impl ResolvedCrate {
    pub fn has_stored_functions(&self) -> bool {
        self.resolved_program
            .enums
            .iter()
            .any(|e| word_ast::ast::stored_family(&e.name))
    }

    fn composition_input(&self) -> &Program {
        if self.has_stored_functions() {
            &self.own_program
        } else {
            &self.resolved_program
        }
    }
}

/// Complete resolved workspace containing all crates, shared `SourceMap`, and dependency graph.
#[derive(Debug, Clone)]
pub struct ResolvedWorkspace {
    pub graph: WorkspaceGraph,
    pub source_map: SourceMap,
    pub crates: BTreeMap<String, ResolvedCrate>,
}

impl ResolvedWorkspace {
    /// Loads a workspace from `root_dir`, validates its crate DAG, resolves all namespaces,
    /// enforces visibility & crate boundaries, folds cross-crate consts, and computes per-crate
    /// Merkle ABI hashes in topological order.
    pub fn load(root_dir: &Path) -> Result<Self, PkgError> {
        let graph = WorkspaceGraph::load(root_dir)?;
        Self::from_graph(graph)
    }

    /// Like [`Self::load`] for one of the supported targets, resolving unknown dependency names
    /// against `std_root`.
    pub fn load_for_target(
        root: &Path,
        target: &str,
        std_root: Option<&Path>,
    ) -> Result<Self, PkgError> {
        Self::from_graph(WorkspaceGraph::load_for_target(root, target, std_root)?)
    }

    pub fn load_with_source(
        root: &Path,
        target: &str,
        std_root: Option<&Path>,
        entry: &Path,
        source: &str,
    ) -> Result<Self, PkgError> {
        let graph = WorkspaceGraph::load_for_target(root, target, std_root)?;
        Self::from_graph_with_source(graph, entry, source)
    }

    pub fn from_graph_with_source(
        graph: WorkspaceGraph,
        entry: &Path,
        source: &str,
    ) -> Result<Self, PkgError> {
        Self::resolve_graph(graph, None, Some((entry, source)))
    }

    /// Builds a virtual workspace holding one crate named `root` made of `entry`, depending on
    /// the std crates named by its `use` items.
    pub fn from_single_file(entry: &Path, target: &str, std_root: &Path) -> Result<Self, PkgError> {
        let source = std::fs::read_to_string(entry).map_err(|e| {
            PkgError::new(
                PkgErrorCode::InvalidEntry,
                format!("failed to read source file: {e}"),
            )
            .with_file(entry.display().to_string())
        })?;
        Self::from_single_source(entry, target, std_root, &source)
    }

    pub fn from_single_source(
        entry: &Path,
        target: &str,
        std_root: &Path,
        source: &str,
    ) -> Result<Self, PkgError> {
        let graph = single_file_graph(entry, target, std_root, source)?;
        Self::resolve_graph(graph, Some("root"), Some((entry, source)))
    }
}
