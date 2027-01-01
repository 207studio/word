use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::{Path, PathBuf};

use word_ast::ast::{ConstDecl, Program};
use word_ast::sourcemap::SourceMap;

use super::collect::{collect_declarations, record_local_visibility};
use super::consts::{check_folded_bounds, eval_local_consts_iteratively, EvaluatedConsts};
use super::decls::{
    finish_consts, resolve_const_values, resolve_enums, resolve_resources, resolve_structs,
    resolve_type_aliases,
};
use super::front_end::{parse_crate, CrateInput, FrontEnd};
use super::functions::{resolve_drops, resolve_externs, resolve_functions};
use super::iface_decls::{apply_impl_visibility, resolve_iface_impls, resolve_ifaces};
use super::pub_vis::PubItem;
use super::sources::tokenize_workspace;
use super::symbols::{
    insert_sym_vis, insert_type_vis, mangle, reject_reserved_identifiers, reserved_link_names,
    FileScope, LocalCrateSymbols, RawCatalog, RawSymKind, ResolvedExports, SymVis, TokenizedFile,
    TypeVis,
};
use super::types::ResolveCtx;
use super::verify::build_verify_program;
use super::ResolvedCrate;
use super::ResolvedWorkspace;
use crate::graph::{CrateSpec, WorkspaceGraph};
use crate::PkgError;

pub(super) struct Globals {
    lemmas: BTreeSet<String>,
    pub(super) const_values: EvaluatedConsts,
    pub(super) type_vis: TypeVis,
    pub(super) const_vis: SymVis,
    pub(super) fn_vis: SymVis,
}

#[derive(Clone, Copy)]
pub(super) struct CrateScope<'a> {
    pub(super) spec: &'a CrateSpec,
    pub(super) file_scopes: &'a [FileScope],
    pub(super) local: &'a LocalCrateSymbols,
    pub(super) graph: &'a WorkspaceGraph,
    pub(super) raw_catalogs: &'a BTreeMap<String, RawCatalog>,
    pub(super) exports: &'a BTreeMap<String, ResolvedExports>,
    pub(super) globals: &'a Globals,
    pub(super) source_map: &'a SourceMap,
}

impl<'a> CrateScope<'a> {
    pub(super) fn ctx<'b>(&self, file_idx: usize, active_tps: &'b [String]) -> ResolveCtx<'b>
    where
        'a: 'b,
    {
        ResolveCtx {
            proof: false,
            lemmas: &self.globals.lemmas,
            spec: self.spec,
            scope: &self.file_scopes[file_idx],
            file_scopes: self.file_scopes,
            local: self.local,
            graph: self.graph,
            raw_catalogs: self.raw_catalogs,
            exports: self.exports,
            const_values: &self.globals.const_values.integers,
            type_vis: &self.globals.type_vis,
            const_vis: &self.globals.const_vis,
            fn_vis: &self.globals.fn_vis,
            source_map: self.source_map,
            active_tps,
        }
    }

    pub(super) fn pub_item<'b>(&self, name: &'b str, kind: &'b str) -> PubItem<'b>
    where
        'a: 'b,
    {
        PubItem {
            name,
            kind,
            spec: self.spec,
            local: self.local,
            type_vis: &self.globals.type_vis,
            const_vis: &self.globals.const_vis,
            fn_vis: &self.globals.fn_vis,
            source_map: self.source_map,
        }
    }
}

struct Workspace<'g> {
    graph: &'g WorkspaceGraph,
    linked_root: Option<&'g str>,
    source_map: SourceMap,
    raw_catalogs: BTreeMap<String, RawCatalog>,
    crate_exports: BTreeMap<String, ResolvedExports>,
    globals: Globals,
    resolved_crates: BTreeMap<String, ResolvedCrate>,
    abi: word_hash::WorkspaceAbi,
    reserved: HashMap<String, (String, String)>,
}

impl ResolvedWorkspace {
    /// Resolves all crates in an already-loaded [`WorkspaceGraph`].
    pub fn from_graph(graph: WorkspaceGraph) -> Result<Self, PkgError> {
        Self::resolve_graph(graph, None, None)
    }

    pub(super) fn resolve_graph(
        graph: WorkspaceGraph,
        linked_root: Option<&str>,
        overlay: Option<(&Path, &str)>,
    ) -> Result<Self, PkgError> {
        let mut source_map = SourceMap::new();
        let (mut tokenized_crates, raw_catalogs) =
            tokenize_workspace(&graph, &mut source_map, overlay)?;
        let reserved = reserved_link_names(&graph, &raw_catalogs);

        // Phase 2: Parse, resolve, validate visibility/boundaries, evaluate consts, check
        // E_PRIVATE_IN_PUBLIC, and compute crate_abi_hash in deterministic topological order.
        let globals = seed_global_visibility(&graph, &raw_catalogs)?;
        let mut workspace = Workspace {
            graph: &graph,
            linked_root,
            source_map,
            raw_catalogs,
            crate_exports: BTreeMap::new(),
            globals,
            resolved_crates: BTreeMap::new(),
            abi: word_hash::WorkspaceAbi::default(),
            reserved,
        };

        for cname in &graph.topo_order {
            let files = tokenized_crates.remove(cname).unwrap_or_default();
            workspace.resolve_crate(cname, files)?;
        }

        let Workspace {
            source_map,
            resolved_crates,
            ..
        } = workspace;
        Ok(Self {
            graph,
            source_map,
            crates: resolved_crates,
        })
    }
}

impl<'g> Workspace<'g> {
    fn scope<'a>(
        &'a self,
        spec: &'a CrateSpec,
        file_scopes: &'a [FileScope],
        local: &'a LocalCrateSymbols,
    ) -> CrateScope<'a> {
        CrateScope {
            spec,
            file_scopes,
            local,
            graph: self.graph,
            raw_catalogs: &self.raw_catalogs,
            exports: &self.crate_exports,
            globals: &self.globals,
            source_map: &self.source_map,
        }
    }

    fn resolve_crate(&mut self, cname: &str, files: Vec<TokenizedFile>) -> Result<(), PkgError> {
        let spec = &self.graph.crates[cname];
        let FrontEnd {
            file_scopes,
            parsed_files,
            source_files,
            bound_aliases,
            alias_nodes,
            crate_consts,
        } = parse_crate(CrateInput {
            cname,
            spec,
            graph: self.graph,
            files: &files,
            raw_catalogs: &self.raw_catalogs,
            exports: &self.crate_exports,
            source_map: &mut self.source_map,
        })?;
        let (decls, mut local_symbols) =
            collect_declarations(spec, self.graph, &self.source_map, parsed_files)?;
        self.globals.lemmas.extend(
            decls
                .fns
                .iter()
                .filter(|(_, f)| f.is_lemma)
                .map(|(_, f)| local_symbols.symbol_name(spec, &f.name)),
        );

        let type_arity: BTreeMap<String, usize> = decls
            .structs
            .iter()
            .map(|(_, s)| (s.name.clone(), s.type_params.len()))
            .chain(
                decls
                    .enums
                    .iter()
                    .map(|(_, e)| (e.name.clone(), e.type_params.len())),
            )
            .collect();

        record_local_visibility(spec, &local_symbols, &mut self.globals)?;

        let prelim_consts = resolve_const_values(
            &self.scope(spec, &file_scopes, &local_symbols),
            decls.consts,
        )?;
        let local_const_exprs: BTreeMap<String, (ConstDecl, usize)> = prelim_consts
            .iter()
            .map(|(fidx, c)| (mangle(&spec.ident, &c.name), (c.clone(), *fidx)))
            .collect();
        eval_local_consts_iteratively(
            &local_const_exprs,
            &mut self.globals.const_values,
            &self.globals.const_vis,
            spec,
            &self.source_map,
        )?;

        let mut exports = ResolvedExports {
            alias_nodes,
            ..ResolvedExports::default()
        };
        let scope = self.scope(spec, &file_scopes, &local_symbols);
        check_folded_bounds(&scope, &files)?;
        let consts = finish_consts(&scope, prelim_consts, &crate_consts, &mut exports)?;
        let resources = resolve_resources(spec, decls.resources, &mut exports);
        let enums = resolve_enums(&scope, decls.enums, &mut exports)?;
        let structs = resolve_structs(&scope, decls.structs, &mut exports)?;
        let type_aliases =
            resolve_type_aliases(&scope, decls.aliases, &bound_aliases, &mut exports)?;
        let (iface_impl_fn_vis, iface_impls) = resolve_iface_impls(&scope, decls.iface_impls)?;
        apply_impl_visibility(
            &iface_impl_fn_vis,
            spec,
            cname,
            &mut local_symbols,
            &mut self.globals.fn_vis,
            &mut self.raw_catalogs,
        );

        let scope = self.scope(spec, &file_scopes, &local_symbols);
        let functions = resolve_functions(&scope, decls.fns, &iface_impl_fn_vis, &mut exports)?;
        let extern_fns = resolve_externs(&scope, decls.externs, &mut exports)?;
        let drops = resolve_drops(&scope, decls.drops, &type_arity)?;
        let ifaces = resolve_ifaces(&scope, decls.ifaces, &mut exports)?;

        reject_reserved_identifiers(&files, &self.reserved, &spec.name, &self.source_map)?;

        let own_program = Program {
            imports: Vec::new(),
            uses: Vec::new(),
            consts,
            resources,
            structs,
            enums,
            type_aliases,
            ifaces,
            iface_impls,
            functions,
            dispatch_tables: Default::default(),
            drops,
            extern_fns,
        };
        self.publish_crate(cname, own_program, exports, source_files)
    }

    fn publish_crate(
        &mut self,
        cname: &str,
        own_program: Program,
        exports: ResolvedExports,
        source_files: Vec<(u32, PathBuf)>,
    ) -> Result<(), PkgError> {
        let spec = &self.graph.crates[cname];
        if spec.pal.is_some()
            && !own_program
                .functions
                .iter()
                .any(|f| f.is_pub && f.is_extern_c && f.name == "word_pal_v1_step")
        {
            return Err(PkgError::new(
                crate::PkgErrorCode::InvalidEntry,
                "`[pal]` requires a public C export word_pal_v1_step",
            )
            .with_crate(cname)
            .with_file(spec.manifest_path.display().to_string()));
        }
        let mut dep_abi_hashes = BTreeMap::new();
        for dep in &spec.deps {
            let dep_hash = self.resolved_crates[dep].crate_abi_hash.clone();
            dep_abi_hashes.insert(dep.clone(), dep_hash);
        }
        let (verify_program, resolved_program) = build_verify_program(
            cname,
            &own_program,
            self.graph,
            &self.resolved_crates,
            &self.source_map,
            self.linked_root == Some(cname),
        )?;
        let crate_abi_hash = self.abi.hash(
            &spec.name,
            &verify_program,
            &dep_abi_hashes,
            spec.allowed_effects.as_ref(),
        );

        self.crate_exports.insert(cname.to_string(), exports);
        self.resolved_crates.insert(
            cname.to_string(),
            ResolvedCrate {
                name: spec.name.clone(),
                ident: spec.ident.clone(),
                kind: spec.kind,
                targets: spec.targets.clone(),
                allowed_effects: spec.allowed_effects.clone(),
                deps: spec.deps.clone(),
                own_program,
                resolved_program,
                verify_program,
                crate_abi_hash,
                dep_abi_hashes,
                source_files,
            },
        );
        Ok(())
    }
}

fn seed_global_visibility(
    graph: &WorkspaceGraph,
    raw_catalogs: &BTreeMap<String, RawCatalog>,
) -> Result<Globals, PkgError> {
    // Pre-populate global mangled symbol visibility tables across ALL workspace crates from
    // Phase 1 raw catalogs so anti-spoofing and crate-boundary checks are 100% deterministic
    // regardless of topological ordering:
    // - mangled type name (struct/enum/resource) -> (owner_crate, orig_name, is_pub, kind)
    // - mangled const name -> (owner_crate, orig_name, is_pub)
    // - mangled fn name -> (owner_crate, orig_name, is_pub)
    let mut global_type_vis: BTreeMap<String, (String, String, bool, RawSymKind)> = BTreeMap::new();
    let mut global_const_vis: BTreeMap<String, (String, String, bool)> = BTreeMap::new();
    let mut global_fn_vis: BTreeMap<String, (String, String, bool)> = BTreeMap::new();
    for (other_name, cat) in raw_catalogs {
        let other_ident = &graph.crates[other_name].ident;
        for (sname, &is_pub) in &cat.structs {
            insert_type_vis(
                &mut global_type_vis,
                mangle(other_ident, sname),
                other_name.clone(),
                sname.clone(),
                is_pub,
                RawSymKind::Struct,
            )?;
        }
        for (ename, &is_pub) in &cat.enums {
            insert_type_vis(
                &mut global_type_vis,
                mangle(other_ident, ename),
                other_name.clone(),
                ename.clone(),
                is_pub,
                RawSymKind::Enum,
            )?;
        }
        for (rname, &is_pub) in &cat.resources {
            insert_type_vis(
                &mut global_type_vis,
                mangle(other_ident, rname),
                other_name.clone(),
                rname.clone(),
                is_pub,
                RawSymKind::Resource,
            )?;
        }
        for (iname, &is_pub) in &cat.ifaces {
            insert_type_vis(
                &mut global_type_vis,
                mangle(other_ident, iname),
                other_name.clone(),
                iname.clone(),
                is_pub,
                RawSymKind::Iface,
            )?;
        }
        for (cname_sym, &is_pub) in &cat.consts {
            insert_sym_vis(
                &mut global_const_vis,
                mangle(other_ident, cname_sym),
                other_name.clone(),
                cname_sym.clone(),
                is_pub,
            )?;
        }
        for (fname, &is_pub) in &cat.fns {
            if cat.raw_fns.contains(fname) {
                continue;
            }
            insert_sym_vis(
                &mut global_fn_vis,
                mangle(other_ident, fname),
                other_name.clone(),
                fname.clone(),
                is_pub,
            )?;
        }
    }
    Ok(Globals {
        lemmas: BTreeSet::new(),
        const_values: EvaluatedConsts::default(),
        type_vis: global_type_vis,
        const_vis: global_const_vis,
        fn_vis: global_fn_vis,
    })
}
