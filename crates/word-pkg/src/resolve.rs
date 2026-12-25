use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};

use word_ast::ast::*;
use word_parse::lexer::{tokenize_with_file, Token, TokenKind};
use word_parse::parser::Parser;
use word_parse::{fold_module_consts, MAX_PARSE_DEPTH};
use word_ast::sourcemap::SourceMap;

use crate::builtins::{reject_builtin_name, reject_builtin_names};
use crate::dce::{eliminate_dead_code, reachable, retain_live, DceStats};
use crate::ffi::{extern_signature, unify_foreign_symbols};
use crate::graph::{check_target_name, std_crate_dirs, Assembly, CrateSpec, WorkspaceGraph};
use crate::manifest::{is_safe_relative_subpath, CrateKind, DepSpec};
use crate::opaque;
use crate::{normalize_crate_ident, PkgError, PkgErrorCode};

pub(crate) mod alias_budget;

use alias_budget::AliasScope;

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

    /// Builds a virtual workspace holding one crate named `root` made of `entry`, depending on
    /// the std crates named by its `use` items.
    pub fn from_single_file(
        entry: &Path,
        target: &str,
        std_root: &Path,
    ) -> Result<Self, PkgError> {
        Self::from_graph(single_file_graph(entry, target, std_root)?)
    }

    /// Resolves all crates in an already-loaded [`WorkspaceGraph`].
    pub fn from_graph(graph: WorkspaceGraph) -> Result<Self, PkgError> {
        let mut source_map = SourceMap::new();

        // Phase 1: Discover and tokenize all source files for every crate in topological order,
        // and build a lightweight raw symbol catalog across the workspace so that even illegal
        // cross-crate references parse cleanly into AST nodes and receive exact diagnostic codes.
        let mut tokenized_crates: BTreeMap<String, Vec<TokenizedFile>> = BTreeMap::new();
        let mut raw_catalogs: BTreeMap<String, RawCatalog> = BTreeMap::new();

        for cname in &graph.topo_order {
            let spec = &graph.crates[cname];
            let paths = discover_crate_source_files(spec, &graph.target)?;
            let mut files = Vec::with_capacity(paths.len());
            let mut catalog = RawCatalog::default();

            for path in paths {
                let path_str = path.display().to_string();
                let file_id = source_map.add_file(&spec.name, &path_str);
                let src = fs::read_to_string(&path).map_err(|e| {
                    PkgError::new(
                        PkgErrorCode::ManifestIo,
                        format!("failed to read source file: {}", e),
                    )
                    .with_crate(&spec.name)
                    .with_file(&path_str)
                })?;
                let tokens = tokenize_with_file(&src, file_id).map_err(|e| {
                    syntax_error(&e, true, &spec.name, &path_str)
                })?;

                let raw_uses = scan_top_level_symbols(&tokens, &mut catalog);
                files.push(TokenizedFile {
                    file_id,
                    path,
                    tokens,
                    raw_uses,
                });
            }

            tokenized_crates.insert(cname.clone(), files);
            raw_catalogs.insert(cname.clone(), catalog);
        }

        let reserved = reserved_link_names(&graph, &raw_catalogs);

        // Phase 2: Parse, resolve, validate visibility/boundaries, evaluate consts, check
        // E_PRIVATE_IN_PUBLIC, and compute crate_abi_hash in deterministic topological order.
        let mut resolved_crates: BTreeMap<String, ResolvedCrate> = BTreeMap::new();
        let mut crate_exports: BTreeMap<String, ResolvedExports> = BTreeMap::new();
        let mut global_const_values: BTreeMap<String, i64> = BTreeMap::new();
        // Pre-populate global mangled symbol visibility tables across ALL workspace crates from
        // Phase 1 raw catalogs so anti-spoofing and crate-boundary checks are 100% deterministic
        // regardless of topological ordering:
        // - mangled type name (struct/enum/resource) -> (owner_crate, orig_name, is_pub, kind)
        // - mangled const name -> (owner_crate, orig_name, is_pub)
        // - mangled fn name -> (owner_crate, orig_name, is_pub)
        let mut global_type_vis: BTreeMap<String, (String, String, bool, RawSymKind)> =
            BTreeMap::new();
        let mut global_const_vis: BTreeMap<String, (String, String, bool)> = BTreeMap::new();
        let mut global_fn_vis: BTreeMap<String, (String, String, bool)> = BTreeMap::new();
        for (other_name, cat) in &raw_catalogs {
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

        for cname in &graph.topo_order {
            let spec = &graph.crates[cname];
            let files = tokenized_crates.remove(cname).unwrap_or_default();

            // 2a. Validate all `use` statements per file and construct each file's import scope.
            let mut file_scopes = Vec::with_capacity(files.len());
            for tf in &files {
                let scope = build_file_scope(
                    spec,
                    &tf.raw_uses,
                    &graph,
                    &raw_catalogs,
                    &source_map,
                )?;
                file_scopes.push(scope);
            }

            // 2b. Pre-parse intra-crate type aliases so multi-file crates can reference aliases
            // defined in any `src/*.word` file regardless of filename order.
            let mut crate_local_aliases: HashMap<String, (Type, Option<Expr>)> = HashMap::new();
            let mut dep_pub_aliases_qualified: HashMap<String, (Type, Option<Expr>)> =
                HashMap::new();
            for dep_name in &spec.deps {
                let dep_ident = &graph.crates[dep_name].ident;
                if let Some(exp) = crate_exports.get(dep_name) {
                    for (aname, alias) in &exp.pub_type_aliases {
                        dep_pub_aliases_qualified.insert(
                            format!("{}::{}", dep_ident, aname),
                            (alias.base.clone(), alias.refinement.clone()),
                        );
                    }
                }
            }

            // Build baseline known structs/enums shared across the crate.
            let (base_structs, base_enums) = build_base_known_types(
                spec,
                &graph,
                &raw_catalogs,
                &dep_pub_aliases_qualified,
            );

            let alias_decls: Vec<AliasDecl> = files
                .iter()
                .enumerate()
                .flat_map(|(i, tf)| alias_decls(i, tf.file_id, &tf.tokens))
                .collect();
            let alias_nodes = AliasScope {
                spec,
                graph: &graph,
                own: &raw_catalogs[cname],
                file_scopes: &file_scopes,
                exports: &crate_exports,
                source_map: &source_map,
            }
            .expanded_sizes(&files, &alias_decls)?;
            let mentioned: Vec<HashSet<String>> = files
                .iter()
                .map(|tf| referenced_names(&tf.tokens).into_iter().map(|(name, _)| name).collect())
                .collect();

            let (crate_consts, visible_consts) =
                module_const_scopes(spec, &graph, &files, &file_scopes, &crate_exports);

            order_local_aliases(
                &files,
                &alias_decls,
                &mentioned,
                &file_scopes,
                &base_structs,
                &base_enums,
                &dep_pub_aliases_qualified,
                &raw_catalogs,
                &crate_exports,
                &visible_consts,
                &mut crate_local_aliases,
            );

            let mut bound_aliases: HashMap<String, (Type, Option<Expr>)> = HashMap::new();

            // 2c. Full parse of each file in crate `cname`.
            let mut parsed_files: Vec<(usize, Program)> = Vec::with_capacity(files.len());
            let mut source_files: Vec<(u32, PathBuf)> = Vec::with_capacity(files.len());

            for (file_idx, (tf, scope)) in files.iter().zip(file_scopes.iter()).enumerate() {
                source_files.push((tf.file_id, tf.path.clone()));
                let (f_structs, f_enums, f_aliases) = augment_known_types_for_file(
                    &base_structs,
                    &base_enums,
                    &dep_pub_aliases_qualified,
                    &crate_local_aliases,
                    &mentioned[file_idx],
                    scope,
                    &raw_catalogs,
                    &crate_exports,
                );
                let mut parser = Parser::with_known_types_and_file(
                    tf.tokens.clone(),
                    f_aliases,
                    f_structs,
                    f_enums,
                    tf.file_id,
                );
                parser.bind_module_consts(visible_consts[file_idx].clone());
                let prog = parser.parse_program_raw().map_err(|e| {
                    unfoldable_const_error(
                        &e,
                        spec,
                        &files,
                        &file_scopes,
                        &raw_catalogs,
                        &source_map,
                    )
                    .unwrap_or_else(|| {
                        let mut error =
                            syntax_error(&e, false, &spec.name, &tf.path.display().to_string());
                        if names_negative_bound_length(&e, &tf.tokens) {
                            error.code = PkgErrorCode::ConstEval;
                        }
                        error
                    })
                })?;
                reject_builtin_names(&prog, &spec.name, &source_map)?;
                for ta in &prog.type_aliases {
                    if let Some(bound) = parser.bound_alias(&ta.name) {
                        bound_aliases.insert(ta.name.clone(), bound.clone());
                    }
                }
                parsed_files.push((file_idx, prog));
            }

            // 2d. Merge crate declarations, tag with `crate_name`, and reject intra-crate duplicates.
            let mut local_symbols = LocalCrateSymbols::default();
            let mut raw_consts: Vec<(usize, ConstDecl)> = Vec::new();
            let mut raw_resources: Vec<(usize, ResourceDecl)> = Vec::new();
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
                            &source_map,
                            "give each struct, enum, resource, type alias, and interface a unique name within the crate",
                        ));
                    }
                    local_symbols.ifaces.insert(iface.name.clone(), iface.is_pub);
                    raw_ifaces.push((file_idx, iface));
                }
                for mut imp in prog.iface_impls {
                    imp.crate_name = spec.name.clone();
                    raw_iface_impls.push((file_idx, imp));
                }
                for mut c in prog.consts {
                    c.crate_name = spec.name.clone();
                    if local_symbols.consts.insert(c.name.clone(), c.is_pub).is_some() {
                        return Err(span_error(
                            PkgErrorCode::DuplicateSymbol,
                            format!("duplicate const '{}' in crate '{}'", c.name, spec.name),
                            &spec.name,
                            c.span,
                            &source_map,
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
                            &source_map,
                            "give each struct, enum, resource, and type alias a unique name within the crate",
                        ));
                    }
                    let states: BTreeSet<String> = r.states.iter().cloned().collect();
                    local_symbols.resources.insert(r.name.clone(), (r.is_pub, states));
                    raw_resources.push((file_idx, r));
                }
                for mut s in prog.structs {
                    s.crate_name = spec.name.clone();
                    if local_symbols.has_type_name(&s.name) {
                        return Err(span_error(
                            PkgErrorCode::DuplicateSymbol,
                            format!("duplicate type/struct '{}' in crate '{}'", s.name, spec.name),
                            &spec.name,
                            s.span,
                            &source_map,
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
                            &source_map,
                            "give each struct, enum, resource, and type alias a unique name within the crate",
                        ));
                    }
                    let variants: BTreeSet<String> =
                        e.variants.iter().map(|v| v.name.clone()).collect();
                    local_symbols.enums.insert(e.name.clone(), (e.is_pub, variants));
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
                            &source_map,
                            "give each struct, enum, resource, and type alias a unique name within the crate",
                        ));
                    }
                    local_symbols.type_aliases.insert(ta.name.clone(), ta.is_pub);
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
                            &source_map,
                            "rename or remove the duplicate function",
                        ));
                    }
                    if f.is_extern_c {
                        check_raw_symbol(&f.name, spec, &graph, f.span, &source_map)?;
                        local_symbols.raw_fns.insert(f.name.clone());
                    }
                    raw_fns.push((file_idx, f));
                }
            }

            let mut unique_externs: Vec<(usize, ExternFnDecl)> = Vec::new();
            for (file_idx, mut d) in raw_externs {
                d.crate_name = spec.name.clone();
                check_raw_symbol(&d.name, spec, &graph, d.span, &source_map)?;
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
                        format!("duplicate or conflicting function '{}' in crate '{}'", d.name, spec.name),
                        &spec.name,
                        d.span,
                        &source_map,
                        "declare each C symbol once per crate with a single signature",
                    ));
                }
                local_symbols.raw_fns.insert(d.name.clone());
                unique_externs.push((file_idx, d));
            }

            let type_arity: BTreeMap<String, usize> = raw_structs
                .iter()
                .map(|(_, s)| (s.name.clone(), s.type_params.len()))
                .chain(raw_enums.iter().map(|(_, e)| (e.name.clone(), e.type_params.len())))
                .collect();

            // Record authoritative crate-local mangled visibility entries for E_PRIVATE_IN_PUBLIC
            // and alias / anti-spoofing checking.
            for (sname, &is_pub) in &local_symbols.structs {
                insert_type_vis(
                    &mut global_type_vis,
                    mangle(&spec.ident, sname),
                    spec.name.clone(),
                    sname.clone(),
                    is_pub,
                    RawSymKind::Struct,
                )?;
            }
            for (ename, &(is_pub, _)) in &local_symbols.enums {
                insert_type_vis(
                    &mut global_type_vis,
                    mangle(&spec.ident, ename),
                    spec.name.clone(),
                    ename.clone(),
                    is_pub,
                    RawSymKind::Enum,
                )?;
            }
            for (rname, &(is_pub, _)) in &local_symbols.resources {
                insert_type_vis(
                    &mut global_type_vis,
                    mangle(&spec.ident, rname),
                    spec.name.clone(),
                    rname.clone(),
                    is_pub,
                    RawSymKind::Resource,
                )?;
            }
            for (iname, &is_pub) in &local_symbols.ifaces {
                insert_type_vis(
                    &mut global_type_vis,
                    mangle(&spec.ident, iname),
                    spec.name.clone(),
                    iname.clone(),
                    is_pub,
                    RawSymKind::Iface,
                )?;
            }
            for (cname_sym, &is_pub) in &local_symbols.consts {
                insert_sym_vis(
                    &mut global_const_vis,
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
                    &mut global_fn_vis,
                    mangle(&spec.ident, fname),
                    spec.name.clone(),
                    fname.clone(),
                    is_pub,
                )?;
            }

            // 2e. Resolve & evaluate crate-local consts first (so NamedArray & ArrayRepeatConst
            // can resolve against both upstream pub consts and local consts in any order!).
            let mut prelim_consts: Vec<(usize, ConstDecl)> = Vec::with_capacity(raw_consts.len());
            for (file_idx, mut c) in raw_consts {
                let ctx = ResolveCtx {
                    spec,
                    scope: &file_scopes[file_idx],
                    local: &local_symbols,
                    graph: &graph,
                    raw_catalogs: &raw_catalogs,
                    exports: &crate_exports,
                    const_values: &global_const_values,
                    type_vis: &global_type_vis,
                    const_vis: &global_const_vis,
                    fn_vis: &global_fn_vis,
                    source_map: &source_map,
                    active_tps: &[],
                };
                let empty_locals = BTreeSet::new();
                ctx.resolve_expr(&mut c.value, &empty_locals)?;
                prelim_consts.push((file_idx, c));
            }

            let local_const_exprs: BTreeMap<String, (ConstDecl, usize)> = prelim_consts
                .iter()
                .map(|(fidx, c)| (mangle(&spec.ident, &c.name), (c.clone(), *fidx)))
                .collect();
            eval_local_consts_iteratively(
                &local_const_exprs,
                &mut global_const_values,
                &global_const_vis,
                spec,
                &source_map,
            )?;

            let mut resolved_consts = Vec::with_capacity(prelim_consts.len());
            let mut exports = ResolvedExports {
                alias_nodes,
                ..ResolvedExports::default()
            };

            for (file_idx, mut c) in prelim_consts {
                let orig_name = c.name.clone();
                let mangled = mangle(&spec.ident, &orig_name);
                let ctx = ResolveCtx {
                    spec,
                    scope: &file_scopes[file_idx],
                    local: &local_symbols,
                    graph: &graph,
                    raw_catalogs: &raw_catalogs,
                    exports: &crate_exports,
                    const_values: &global_const_values,
                    type_vis: &global_type_vis,
                    const_vis: &global_const_vis,
                    fn_vis: &global_fn_vis,
                    source_map: &source_map,
                    active_tps: &[],
                };
                ctx.resolve_type(&mut c.ty, c.span)?;
                if let Some(&val) = global_const_values.get(&mangled) {
                    c.value = Expr {
                        kind: ExprKind::Int(val),
                        span: c.value.span,
                    };
                }
                if c.is_pub {
                    check_type_visibility_for_pub(
                        &c.ty,
                        &orig_name,
                        "const",
                        c.span,
                        spec,
                        &global_type_vis,
                        &source_map,
                    )?;
                    let empty_locals = BTreeSet::new();
                    check_expr_visibility_for_pub(
                        &c.value,
                        &empty_locals,
                        &orig_name,
                        "const",
                        c.value.span,
                        spec,
                        &local_symbols,
                        &global_type_vis,
                        &global_const_vis,
                        &global_fn_vis,
                        &source_map,
                    )?;
                }
                c.name = mangled.clone();
                if c.is_pub {
                    if let Some(value) = crate_consts.get(&orig_name) {
                        exports
                            .pub_const_values
                            .insert(orig_name.clone(), value.clone());
                    }
                    exports.pub_consts.insert(orig_name, mangled);
                }
                resolved_consts.push(c);
            }

            // 2f. Resolve resources.
            let mut resolved_resources = Vec::with_capacity(raw_resources.len());
            for (_file_idx, mut r) in raw_resources {
                let orig_name = r.name.clone();
                let mangled = mangle(&spec.ident, &orig_name);
                let states: BTreeSet<String> = r.states.iter().cloned().collect();
                r.name = mangled.clone();
                if r.is_pub {
                    exports.pub_resources.insert(orig_name, (mangled, states));
                }
                resolved_resources.push(r);
            }

            // 2g. Resolve enums (variant payload types + E_PRIVATE_IN_PUBLIC).
            let mut resolved_enums = Vec::with_capacity(raw_enums.len());
            for (file_idx, mut e) in raw_enums {
                let orig_name = e.name.clone();
                let mangled = mangle(&spec.ident, &orig_name);
                let ctx = ResolveCtx {
                    spec,
                    scope: &file_scopes[file_idx],
                    local: &local_symbols,
                    graph: &graph,
                    raw_catalogs: &raw_catalogs,
                    exports: &crate_exports,
                    const_values: &global_const_values,
                    type_vis: &global_type_vis,
                    const_vis: &global_const_vis,
                    fn_vis: &global_fn_vis,
                    source_map: &source_map,
                    active_tps: &e.type_params,
                };
                for v in &mut e.variants {
                    if let Some(ref mut pty) = v.payload {
                        ctx.resolve_type(pty, e.span)?;
                        if e.is_pub {
                            check_type_visibility_for_pub(
                                pty,
                                &orig_name,
                                "enum",
                                e.span,
                                spec,
                                &global_type_vis,
                                &source_map,
                            )?;
                        }
                    }
                }
                let variants: BTreeSet<String> =
                    e.variants.iter().map(|v| v.name.clone()).collect();
                e.name = mangled.clone();
                if e.is_pub {
                    exports.pub_enums.insert(orig_name, (mangled, variants));
                }
                resolved_enums.push(e);
            }

            // 2h. Resolve structs (field types, default expressions, E_PRIVATE_IN_PUBLIC).
            let mut resolved_structs = Vec::with_capacity(raw_structs.len());
            for (file_idx, mut s) in raw_structs {
                let orig_name = s.name.clone();
                let mangled = mangle(&spec.ident, &orig_name);
                let ctx = ResolveCtx {
                    spec,
                    scope: &file_scopes[file_idx],
                    local: &local_symbols,
                    graph: &graph,
                    raw_catalogs: &raw_catalogs,
                    exports: &crate_exports,
                    const_values: &global_const_values,
                    type_vis: &global_type_vis,
                    const_vis: &global_const_vis,
                    fn_vis: &global_fn_vis,
                    source_map: &source_map,
                    active_tps: &s.type_params,
                };
                for (_, fty) in &mut s.fields {
                    ctx.resolve_type(fty, s.span)?;
                    if s.is_pub {
                        check_type_visibility_for_pub(
                            fty,
                            &orig_name,
                            "struct",
                            s.span,
                            spec,
                            &global_type_vis,
                            &source_map,
                        )?;
                    }
                }
                let mut field_locals: BTreeSet<String> =
                    s.fields.iter().map(|(n, _)| n.clone()).collect();
                for m in &mut s.models {
                    ctx.resolve_type(&mut m.ty, m.span)?;
                    if s.is_pub {
                        check_type_visibility_for_pub(
                            &m.ty,
                            &orig_name,
                            "struct",
                            m.span,
                            spec,
                            &global_type_vis,
                            &source_map,
                        )?;
                    }
                    ctx.resolve_expr(&mut m.expr, &field_locals)?;
                    if s.is_pub {
                        check_expr_visibility_for_pub(
                            &m.expr,
                            &field_locals,
                            &orig_name,
                            "struct",
                            m.span,
                            spec,
                            &local_symbols,
                            &global_type_vis,
                            &global_const_vis,
                            &global_fn_vis,
                            &source_map,
                        )?;
                    }
                    field_locals.insert(m.name.clone());
                }
                for inv in &mut s.invariants {
                    ctx.resolve_expr(inv, &field_locals)?;
                    if s.is_pub {
                        check_expr_visibility_for_pub(
                            inv,
                            &field_locals,
                            &orig_name,
                            "struct",
                            inv.span,
                            spec,
                            &local_symbols,
                            &global_type_vis,
                            &global_const_vis,
                            &global_fn_vis,
                            &source_map,
                        )?;
                    }
                }
                let empty_locals = BTreeSet::new();
                for def in &mut s.defaults {
                    if let Some(expr) = def {
                        ctx.resolve_expr(expr, &empty_locals)?;
                        if s.is_pub {
                            check_expr_visibility_for_pub(
                                expr,
                                &empty_locals,
                                &orig_name,
                                "struct",
                                expr.span,
                                spec,
                                &local_symbols,
                                &global_type_vis,
                                &global_const_vis,
                                &global_fn_vis,
                                &source_map,
                            )?;
                        }
                    }
                }
                s.name = mangled.clone();
                if s.is_pub {
                    exports.pub_structs.insert(orig_name, mangled);
                }
                resolved_structs.push(s);
            }

            // 2i. Resolve type aliases (base type, refinement, E_PRIVATE_IN_PUBLIC).
            let mut resolved_aliases = Vec::with_capacity(raw_aliases.len());
            for (file_idx, mut ta) in raw_aliases {
                let orig_name = ta.name.clone();
                let mangled = mangle(&spec.ident, &orig_name);
                let ctx = ResolveCtx {
                    spec,
                    scope: &file_scopes[file_idx],
                    local: &local_symbols,
                    graph: &graph,
                    raw_catalogs: &raw_catalogs,
                    exports: &crate_exports,
                    const_values: &global_const_values,
                    type_vis: &global_type_vis,
                    const_vis: &global_const_vis,
                    fn_vis: &global_fn_vis,
                    source_map: &source_map,
                    active_tps: &[],
                };
                ctx.resolve_type(&mut ta.base, ta.span)?;
                if ta.is_pub {
                    check_type_visibility_for_pub(
                        &ta.base,
                        &orig_name,
                        "type alias",
                        ta.span,
                        spec,
                        &global_type_vis,
                        &source_map,
                    )?;
                }
                if let Some(ref mut r) = ta.refinement {
                    let mut locals = BTreeSet::new();
                    locals.insert("v".to_string());
                    ctx.resolve_refinement_expr(r, &locals)?;
                    if ta.is_pub {
                        check_expr_visibility_for_pub(
                            r,
                            &locals,
                            &orig_name,
                            "type alias",
                            r.span,
                            spec,
                            &local_symbols,
                            &global_type_vis,
                            &global_const_vis,
                            &global_fn_vis,
                            &source_map,
                        )?;
                    }
                }
                ta.name = mangled;
                if ta.is_pub {
                    let mut exported = ta.clone();
                    if let Some((_, bound)) = bound_aliases.get(&orig_name) {
                        exported.refinement = bound.clone();
                        if let Some(r) = &mut exported.refinement {
                            let locals = BTreeSet::from(["v".to_string()]);
                            ctx.resolve_refinement_expr(r, &locals)?;
                        }
                    }
                    exports.pub_type_aliases.insert(orig_name, exported);
                }
                resolved_aliases.push(ta);
            }

            // 2j-pre. Resolve iface impls first to derive ONE authoritative effective visibility
            // (`iface_is_pub && target_ty_is_pub && iface_args_are_pub`) for every impl method.
            let mut iface_impl_fn_vis: BTreeMap<String, bool> = BTreeMap::new();
            let mut resolved_iface_impls = Vec::with_capacity(raw_iface_impls.len());
            for (file_idx, mut imp) in raw_iface_impls {
                let ctx = ResolveCtx {
                    spec,
                    scope: &file_scopes[file_idx],
                    local: &local_symbols,
                    graph: &graph,
                    raw_catalogs: &raw_catalogs,
                    exports: &crate_exports,
                    const_values: &global_const_values,
                    type_vis: &global_type_vis,
                    const_vis: &global_const_vis,
                    fn_vis: &global_fn_vis,
                    source_map: &source_map,
                    active_tps: &imp.type_params,
                };
                imp.iface_name = ctx.resolve_iface_name(&imp.iface_name, imp.span)?;
                ctx.resolve_type(&mut imp.target_ty, imp.span)?;
                imp.target_base = match &imp.target_ty {
                    Type::Struct(ref m) | Type::Enum(ref m) | Type::Generic { name: ref m, .. } => {
                        m.clone()
                    }
                    Type::Resource { ref name, .. } => name.clone(),
                    other => other.display(),
                };
                for a in &mut imp.iface_args {
                    ctx.resolve_type(a, imp.span)?;
                }
                let iface_is_pub = global_type_vis
                    .get(&imp.iface_name)
                    .map_or(true, |(_, _, is_pub, _)| *is_pub);
                let target_is_pub = check_type_visibility_for_pub(
                    &imp.target_ty,
                    &imp.iface_name,
                    "impl",
                    imp.span,
                    spec,
                    &global_type_vis,
                    &source_map,
                )
                .is_ok();
                let args_are_pub = imp.iface_args.iter().all(|a| {
                    check_type_visibility_for_pub(
                        a,
                        &imp.iface_name,
                        "impl",
                        imp.span,
                        spec,
                        &global_type_vis,
                        &source_map,
                    )
                    .is_ok()
                });
                let effective_vis = iface_is_pub && target_is_pub && args_are_pub;
                ctx.resolve_type_bounds(
                    &mut imp.type_bounds,
                    imp.span,
                    effective_vis,
                    &imp.iface_name,
                    "impl",
                )?;
                for (_, fname) in &mut imp.method_fns {
                    let orig_fn = fname.clone();
                    iface_impl_fn_vis.insert(orig_fn, effective_vis);
                    *fname = mangle(&spec.ident, fname);
                }
                resolved_iface_impls.push(imp);
            }
            for (orig_fn, &eff_vis) in &iface_impl_fn_vis {
                local_symbols.fns.insert(orig_fn.clone(), eff_vis);
                let mangled_fn = local_symbols.symbol_name(spec, orig_fn);
                if let Some(entry) = global_fn_vis.get_mut(&mangled_fn) {
                    entry.2 = eff_vis;
                }
                if let Some(cat) = raw_catalogs.get_mut(cname) {
                    cat.fns.insert(orig_fn.clone(), eff_vis);
                    cat.record_symbol(orig_fn.clone(), RawSymKind::Fn, eff_vis);
                }
            }

            // 2j. Resolve functions (params, return type, contracts, body, E_PRIVATE_IN_PUBLIC).
            let mut resolved_fns = Vec::with_capacity(raw_fns.len());
            for (file_idx, mut f) in raw_fns {
                let orig_name = f.name.clone();
                if let Some(&eff_vis) = iface_impl_fn_vis.get(&orig_name) {
                    f.is_pub = eff_vis;
                }
                let mangled = local_symbols.symbol_name(spec, &orig_name);
                let active_tps = f.type_params.clone();
                let ctx = ResolveCtx {
                    spec,
                    scope: &file_scopes[file_idx],
                    local: &local_symbols,
                    graph: &graph,
                    raw_catalogs: &raw_catalogs,
                    exports: &crate_exports,
                    const_values: &global_const_values,
                    type_vis: &global_type_vis,
                    const_vis: &global_const_vis,
                    fn_vis: &global_fn_vis,
                    source_map: &source_map,
                    active_tps: &active_tps,
                };
                let check_pub_vis = f.is_pub;

                ctx.resolve_type_bounds(&mut f.type_bounds, f.span, check_pub_vis, &orig_name, "fn")?;

                let mut bound_locals = BTreeSet::new();
                for p in &mut f.params {
                    ctx.resolve_type(&mut p.ty, p.span)?;
                    if check_pub_vis {
                        check_type_visibility_for_pub(
                            &p.ty,
                            &orig_name,
                            "fn",
                            p.span,
                            spec,
                            &global_type_vis,
                            &source_map,
                        )?;
                    }
                    bound_locals.insert(p.name.clone());
                    if let Some(ref mut r) = p.refinement {
                        let mut rl = bound_locals.clone();
                        rl.insert("v".to_string());
                        ctx.resolve_refinement_expr(r, &rl)?;
                        if check_pub_vis {
                            check_expr_visibility_for_pub(
                                r,
                                &rl,
                                &orig_name,
                                "fn",
                                r.span,
                                spec,
                                &local_symbols,
                                &global_type_vis,
                                &global_const_vis,
                                &global_fn_vis,
                                &source_map,
                            )?;
                        }
                    }
                }

                ctx.resolve_type(&mut f.ret_ty, f.span)?;
                if check_pub_vis {
                    check_type_visibility_for_pub(
                        &f.ret_ty,
                        &orig_name,
                        "fn",
                        f.span,
                        spec,
                        &global_type_vis,
                        &source_map,
                    )?;
                }

                if let Some(ref mut r) = f.ret_refinement {
                    let mut rl = bound_locals.clone();
                    rl.insert("v".to_string());
                    rl.insert("ret".to_string());
                    ctx.resolve_refinement_expr(r, &rl)?;
                    if check_pub_vis {
                        check_expr_visibility_for_pub(
                            r,
                            &rl,
                            &orig_name,
                            "fn",
                            r.span,
                            spec,
                            &local_symbols,
                            &global_type_vis,
                            &global_const_vis,
                            &global_fn_vis,
                            &source_map,
                        )?;
                    }
                }

                for req in &mut f.requires {
                    ctx.resolve_expr(req, &bound_locals)?;
                    if check_pub_vis {
                        check_expr_visibility_for_pub(
                            req,
                            &bound_locals,
                            &orig_name,
                            "fn",
                            req.span,
                            spec,
                            &local_symbols,
                            &global_type_vis,
                            &global_const_vis,
                            &global_fn_vis,
                            &source_map,
                        )?;
                    }
                }

                let mut ens_locals = bound_locals.clone();
                ens_locals.insert("ret".to_string());
                for ens in &mut f.ensures {
                    ctx.resolve_expr(ens, &ens_locals)?;
                    if check_pub_vis {
                        check_expr_visibility_for_pub(
                            ens,
                            &ens_locals,
                            &orig_name,
                            "fn",
                            ens.span,
                            spec,
                            &local_symbols,
                            &global_type_vis,
                            &global_const_vis,
                            &global_fn_vis,
                            &source_map,
                        )?;
                    }
                }

                if let Some(ref mut dec) = f.decreases {
                    ctx.resolve_expr(dec, &bound_locals)?;
                    if check_pub_vis {
                        check_expr_visibility_for_pub(
                            dec,
                            &bound_locals,
                            &orig_name,
                            "fn",
                            dec.span,
                            spec,
                            &local_symbols,
                            &global_type_vis,
                            &global_const_vis,
                            &global_fn_vis,
                            &source_map,
                        )?;
                    }
                }

                ctx.resolve_stmts(&mut f.body, &mut bound_locals)?;

                if let Some(ref mut owner) = f.method_of {
                    *owner = resolve_method_owner(&ctx, owner, &f.type_params, f.span);
                }
                f.name = mangled;
                if f.is_pub {
                    let exported_name = if f.is_extern_c {
                        orig_name.clone()
                    } else {
                        mangle(&spec.ident, &orig_name)
                    };
                    exports.pub_fns.insert(orig_name, exported_name);
                }
                resolved_fns.push(f);
            }

            let mut resolved_externs = Vec::with_capacity(unique_externs.len());
            for (file_idx, mut d) in unique_externs {
                let ctx = ResolveCtx {
                    spec,
                    scope: &file_scopes[file_idx],
                    local: &local_symbols,
                    graph: &graph,
                    raw_catalogs: &raw_catalogs,
                    exports: &crate_exports,
                    const_values: &global_const_values,
                    type_vis: &global_type_vis,
                    const_vis: &global_const_vis,
                    fn_vis: &global_fn_vis,
                    source_map: &source_map,
                    active_tps: &[],
                };
                let mut bound_locals = BTreeSet::new();
                for p in &mut d.params {
                    ctx.resolve_type(&mut p.ty, p.span)?;
                    if d.is_pub {
                        check_type_visibility_for_pub(
                            &p.ty,
                            &d.name,
                            "extern fn",
                            p.span,
                            spec,
                            &global_type_vis,
                            &source_map,
                        )?;
                    }
                    bound_locals.insert(p.name.clone());
                    if let Some(ref mut r) = p.refinement {
                        let mut rl = bound_locals.clone();
                        rl.insert("v".to_string());
                        ctx.resolve_refinement_expr(r, &rl)?;
                        if d.is_pub {
                            check_expr_visibility_for_pub(
                                r,
                                &rl,
                                &d.name,
                                "extern fn",
                                r.span,
                                spec,
                                &local_symbols,
                                &global_type_vis,
                                &global_const_vis,
                                &global_fn_vis,
                                &source_map,
                            )?;
                        }
                    }
                }
                ctx.resolve_type(&mut d.ret_ty, d.span)?;
                if d.is_pub {
                    check_type_visibility_for_pub(
                        &d.ret_ty,
                        &d.name,
                        "extern fn",
                        d.span,
                        spec,
                        &global_type_vis,
                        &source_map,
                    )?;
                    exports.pub_fns.insert(d.name.clone(), d.name.clone());
                }
                resolved_externs.push(d);
            }

            let mut resolved_drops: Vec<DropDecl> = Vec::with_capacity(raw_drops.len());
            for (file_idx, mut d) in raw_drops {
                let fail = |code, message: String, hint: &str| {
                    span_error(code, message, &spec.name, d.span, &source_map, hint)
                };
                let Some(&arity) = type_arity.get(&d.type_name) else {
                    return Err(fail(
                        PkgErrorCode::UnresolvedSymbol,
                        format!(
                            "`drop {}` requires a struct or enum declared in crate '{}'",
                            d.type_name, spec.name
                        ),
                        "move the drop declaration into the crate that owns the type",
                    ));
                };
                if arity != d.type_params.len() {
                    return Err(fail(
                        PkgErrorCode::UnresolvedSymbol,
                        format!(
                            "`drop {}` has {} type parameters but the type declares {}",
                            d.type_name,
                            d.type_params.len(),
                            arity
                        ),
                        "repeat the type parameters of the type declaration",
                    ));
                }
                let mangled = mangle(&spec.ident, &d.type_name);
                if resolved_drops.iter().any(|x| x.type_name == mangled) {
                    return Err(fail(
                        PkgErrorCode::DuplicateSymbol,
                        format!("duplicate drop declaration for type '{}'", d.type_name),
                        "keep exactly one `drop` per type",
                    ));
                }
                let active_tps = d.type_params.clone();
                let ctx = ResolveCtx {
                    spec,
                    scope: &file_scopes[file_idx],
                    local: &local_symbols,
                    graph: &graph,
                    raw_catalogs: &raw_catalogs,
                    exports: &crate_exports,
                    const_values: &global_const_values,
                    type_vis: &global_type_vis,
                    const_vis: &global_const_vis,
                    fn_vis: &global_fn_vis,
                    source_map: &source_map,
                    active_tps: &active_tps,
                };
                let mut bound_locals = BTreeSet::from([d.self_name.clone()]);
                ctx.resolve_stmts(&mut d.body, &mut bound_locals)?;
                d.crate_name = spec.name.clone();
                d.type_name = mangled;
                resolved_drops.push(d);
            }

            let mut resolved_ifaces = Vec::with_capacity(raw_ifaces.len());
            for (file_idx, mut iface) in raw_ifaces {
                let orig_name = iface.name.clone();
                let mangled = mangle(&spec.ident, &orig_name);
                let active_tps = iface.type_params.clone();
                let ctx = ResolveCtx {
                    spec,
                    scope: &file_scopes[file_idx],
                    local: &local_symbols,
                    graph: &graph,
                    raw_catalogs: &raw_catalogs,
                    exports: &crate_exports,
                    const_values: &global_const_values,
                    type_vis: &global_type_vis,
                    const_vis: &global_const_vis,
                    fn_vis: &global_fn_vis,
                    source_map: &source_map,
                    active_tps: &active_tps,
                };
                for m in &mut iface.methods {
                    let mut m_locals = BTreeSet::new();
                    for p in &mut m.params {
                        ctx.resolve_type(&mut p.ty, p.span)?;
                        if iface.is_pub {
                            check_type_visibility_for_pub(
                                &p.ty,
                                &orig_name,
                                "iface",
                                p.span,
                                spec,
                                &global_type_vis,
                                &source_map,
                            )?;
                        }
                        m_locals.insert(p.name.clone());
                        if let Some(ref mut r) = p.refinement {
                            let mut rl = m_locals.clone();
                            rl.insert("v".to_string());
                            ctx.resolve_refinement_expr(r, &rl)?;
                            if iface.is_pub {
                                check_expr_visibility_for_pub(
                                    r,
                                    &rl,
                                    &orig_name,
                                    "iface",
                                    r.span,
                                    spec,
                                    &local_symbols,
                                    &global_type_vis,
                                    &global_const_vis,
                                    &global_fn_vis,
                                    &source_map,
                                )?;
                            }
                        }
                    }
                    ctx.resolve_type(&mut m.ret_ty, m.span)?;
                    if iface.is_pub {
                        check_type_visibility_for_pub(
                            &m.ret_ty,
                            &orig_name,
                            "iface",
                            m.span,
                            spec,
                            &global_type_vis,
                            &source_map,
                        )?;
                    }
                    if let Some(ref mut r) = m.ret_refinement {
                        let mut rl = m_locals.clone();
                        rl.insert("v".to_string());
                        rl.insert("ret".to_string());
                        ctx.resolve_refinement_expr(r, &rl)?;
                        if iface.is_pub {
                            check_expr_visibility_for_pub(
                                r,
                                &rl,
                                &orig_name,
                                "iface",
                                r.span,
                                spec,
                                &local_symbols,
                                &global_type_vis,
                                &global_const_vis,
                                &global_fn_vis,
                                &source_map,
                            )?;
                        }
                    }
                    for req in &mut m.requires {
                        ctx.resolve_expr(req, &m_locals)?;
                        if iface.is_pub {
                            check_expr_visibility_for_pub(
                                req,
                                &m_locals,
                                &orig_name,
                                "iface",
                                req.span,
                                spec,
                                &local_symbols,
                                &global_type_vis,
                                &global_const_vis,
                                &global_fn_vis,
                                &source_map,
                            )?;
                        }
                    }
                    let mut ens_locals = m_locals.clone();
                    ens_locals.insert("ret".to_string());
                    for ens in &mut m.ensures {
                        ctx.resolve_expr(ens, &ens_locals)?;
                        if iface.is_pub {
                            check_expr_visibility_for_pub(
                                ens,
                                &ens_locals,
                                &orig_name,
                                "iface",
                                ens.span,
                                spec,
                                &local_symbols,
                                &global_type_vis,
                                &global_const_vis,
                                &global_fn_vis,
                                &source_map,
                            )?;
                        }
                    }
                    if let Some(ref mut dec) = m.decreases {
                        ctx.resolve_expr(dec, &m_locals)?;
                        if iface.is_pub {
                            check_expr_visibility_for_pub(
                                dec,
                                &m_locals,
                                &orig_name,
                                "iface",
                                dec.span,
                                spec,
                                &local_symbols,
                                &global_type_vis,
                                &global_const_vis,
                                &global_fn_vis,
                                &source_map,
                            )?;
                        }
                    }
                }
                iface.name = mangled.clone();
                if iface.is_pub {
                    exports.pub_ifaces.insert(orig_name, mangled);
                }
                resolved_ifaces.push(iface);
            }

            reject_reserved_identifiers(&files, &reserved, &spec.name, &source_map)?;

            let own_program = Program {
                imports: Vec::new(),
                uses: Vec::new(),
                consts: resolved_consts,
                resources: resolved_resources,
                structs: resolved_structs,
                enums: resolved_enums,
                type_aliases: resolved_aliases,
                ifaces: resolved_ifaces,
                iface_impls: resolved_iface_impls,
                functions: resolved_fns,
                drops: resolved_drops,
                extern_fns: resolved_externs,
            };

            let mut dep_abi_hashes = BTreeMap::new();
            for dep in &spec.deps {
                let dep_hash = resolved_crates[dep].crate_abi_hash.clone();
                dep_abi_hashes.insert(dep.clone(), dep_hash);
            }
            let crate_abi_hash = word_hash::crate_abi_hash(
                &spec.name,
                &own_program,
                &dep_abi_hashes,
                spec.allowed_effects.as_ref(),
            );

            let (verify_program, resolved_program) =
                build_verify_program(cname, &own_program, &graph, &resolved_crates, &source_map)?;

            crate_exports.insert(cname.clone(), exports);
            resolved_crates.insert(
                cname.clone(),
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
        }

        Ok(Self {
            graph,
            source_map,
            crates: resolved_crates,
        })
    }

    /// Merges `bin_crate` and all of its transitive dependencies into a single linked [`Program`]
    /// ready for `word-codegen`, validating target compatibility across the dependency closure
    /// and ensuring `main` is preserved unmangled exclusively for `bin_crate`.
    pub fn linked_program(&self, bin_crate: &str, target: &str) -> Result<Program, PkgError> {
        let canonical_bin = self
            .graph
            .resolve_crate_name(bin_crate)
            .ok_or_else(|| {
                PkgError::new(
                    PkgErrorCode::UnknownCrate,
                    format!("unknown binary crate '{}'", bin_crate),
                )
                .with_hint(format!(
                    "available crates: {}",
                    self.graph
                        .crates
                        .keys()
                        .cloned()
                        .collect::<Vec<_>>()
                        .join(", ")
                ))
            })?
            .to_string();

        let closure = self.graph.transitive_closure(&canonical_bin)?;

        // Validate every crate in the linked transitive closure supports `target`.
        for cname in &closure {
            let spec = &self.graph.crates[cname];
            if !spec.supports_target(target) {
                let supported = spec
                    .targets
                    .as_ref()
                    .map(|t| t.iter().cloned().collect::<Vec<_>>().join(", "))
                    .unwrap_or_else(|| "all".to_string());
                return Err(PkgError::new(
                    PkgErrorCode::TargetUnsupported,
                    format!(
                        "cannot link '{}' for target '{}': crate '{}' only supports [{}]",
                        canonical_bin, target, cname, supported
                    ),
                )
                .with_crate(cname)
                .with_file(spec.manifest_path.display().to_string())
                .with_hint(format!(
                    "add \"{}\" to `targets` in {} or build for a supported target",
                    target,
                    spec.manifest_path.display()
                )));
            }
        }

        if target != self.graph.target {
            if let Some(cname) = closure
                .iter()
                .find(|c| !self.graph.crates[*c].target_entries.is_empty())
            {
                return Err(PkgError::new(
                    PkgErrorCode::TargetUnsupported,
                    format!(
                        "workspace was loaded for '{}' but crate '{}' has per-target sources; reload it for '{}'",
                        self.graph.target, cname, target
                    ),
                )
                .with_crate(cname));
            }
        }

        let mut merged = Program::default();

        for cname in &closure {
            let rc = &self.crates[cname];
            let mut prog = rc.resolved_program.clone();
            let is_target_bin = cname == &canonical_bin;
            let mangled_main = mangle(&rc.ident, "main");

            if is_target_bin {
                // Ensure target bin crate's entry `main` is unmangled.
                let has_unmangled_main = prog.functions.iter().any(|f| f.name == "main");
                if !has_unmangled_main && prog.functions.iter().any(|f| f.name == mangled_main) {
                    rename_fn_in_program(&mut prog, &mangled_main, "main");
                }
            } else {
                // Ensure non-target dependency crates never collide on unmangled `"main"`.
                if prog.functions.iter().any(|f| f.name == "main") {
                    rename_fn_in_program(&mut prog, "main", &mangled_main);
                }
            }

            extend_consts(&mut merged.consts, prog.consts);
            merged.resources.extend(prog.resources);
            merged.structs.extend(prog.structs);
            merged.enums.extend(prog.enums);
            merged.type_aliases.extend(prog.type_aliases);
            merged.ifaces.extend(prog.ifaces);
            merged.iface_impls.extend(prog.iface_impls);
            merged.functions.extend(prog.functions);
            merged.drops.extend(prog.drops);
            merged.extern_fns.extend(prog.extern_fns);
        }

        unify_foreign_symbols(&mut merged, &BTreeSet::new())?;
        Ok(merged)
    }

    /// Convenience helper combining [`Self::linked_program`] and [`eliminate_dead_code`] rooted at `"main"`.
    pub fn linked_program_with_dce(
        &self,
        bin_crate: &str,
        target: &str,
    ) -> Result<(Program, DceStats), PkgError> {
        let mut prog = self.linked_program(bin_crate, target)?;
        let stats = eliminate_dead_code(&mut prog, &["main"]);
        Ok((prog, stats))
    }
}

// ---------------------------------------------------------------------------
// Internal structures & helpers
// ---------------------------------------------------------------------------

struct TokenizedFile {
    file_id: u32,
    path: PathBuf,
    tokens: Vec<Token>,
    raw_uses: Vec<UseDecl>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum RawSymKind {
    Fn,
    Struct,
    Enum,
    Resource,
    Const,
    TypeAlias,
    Iface,
}

#[derive(Debug, Default)]
struct RawCatalog {
    symbols: BTreeMap<String, Vec<(RawSymKind, bool)>>,
    structs: BTreeMap<String, bool>,
    enums: BTreeMap<String, bool>,
    resources: BTreeMap<String, bool>,
    consts: BTreeMap<String, bool>,
    type_aliases: BTreeMap<String, bool>,
    ifaces: BTreeMap<String, bool>,
    fns: BTreeMap<String, bool>,
    raw_fns: BTreeSet<String>,
}

impl RawCatalog {
    fn record_symbol(&mut self, name: String, kind: RawSymKind, is_pub: bool) {
        let entry = self.symbols.entry(name).or_default();
        if let Some(existing) = entry.iter_mut().find(|(k, _)| *k == kind) {
            existing.1 |= is_pub;
        } else {
            entry.push((kind, is_pub));
        }
    }
}

#[derive(Debug, Default)]
struct FileScope {
    explicit: BTreeMap<String, Vec<(String, String, RawSymKind)>>,
    wildcard: BTreeMap<String, Vec<(String, String, RawSymKind)>>,
    wildcard_crates: BTreeSet<String>,
}

#[derive(Debug, Default)]
struct LocalCrateSymbols {
    structs: BTreeMap<String, bool>,
    enums: BTreeMap<String, (bool, BTreeSet<String>)>,
    resources: BTreeMap<String, (bool, BTreeSet<String>)>,
    consts: BTreeMap<String, bool>,
    type_aliases: BTreeMap<String, bool>,
    ifaces: BTreeMap<String, bool>,
    fns: BTreeMap<String, bool>,
    raw_fns: BTreeSet<String>,
}

impl LocalCrateSymbols {
    fn symbol_name(&self, spec: &CrateSpec, name: &str) -> String {
        if self.raw_fns.contains(name) {
            name.to_string()
        } else {
            mangled_fn_name(spec, name)
        }
    }

    fn has_type_name(&self, name: &str) -> bool {
        self.structs.contains_key(name)
            || self.enums.contains_key(name)
            || self.resources.contains_key(name)
            || self.type_aliases.contains_key(name)
            || self.ifaces.contains_key(name)
    }
}

#[derive(Debug, Default)]
struct ResolvedExports {
    pub_fns: BTreeMap<String, String>,
    pub_structs: BTreeMap<String, String>,
    pub_enums: BTreeMap<String, (String, BTreeSet<String>)>,
    pub_resources: BTreeMap<String, (String, BTreeSet<String>)>,
    pub_consts: BTreeMap<String, String>,
    pub_const_values: ConstValues,
    pub_type_aliases: BTreeMap<String, TypeAlias>,
    alias_nodes: BTreeMap<String, usize>,
    pub_ifaces: BTreeMap<String, String>,
}

fn mangle(crate_ident: &str, sym: &str) -> String {
    format!("{}__{}", crate_ident, sym)
}

fn resolve_method_owner(
    ctx: &ResolveCtx<'_>,
    raw: &str,
    type_params: &[String],
    span: Span,
) -> String {
    let raw = raw.trim();
    if type_params.iter().any(|tp| tp == raw) {
        return raw.to_string();
    }
    if let Some(inner) = raw.strip_prefix('[').and_then(|s| s.strip_suffix(']')) {
        if let Some((elem, len)) = split_array_owner(inner) {
            let len_s = len.trim();
            let resolved_len = if len_s.chars().all(|c| c.is_ascii_digit()) {
                len_s.to_string()
            } else {
                match ctx.resolve_const_name(len_s, span) {
                    Ok(mangled_c) => match ctx.const_values.get(&mangled_c) {
                        Some(&v) if v >= 0 => v.to_string(),
                        _ => mangled_c,
                    },
                    Err(_) => len_s.to_string(),
                }
            };
            return format!(
                "[{}; {}]",
                resolve_method_owner(ctx, elem, type_params, span),
                resolved_len
            );
        }
        return format!("[{}]", resolve_method_owner(ctx, inner, type_params, span));
    }
    if let Some((head, rest)) = raw.split_once('<') {
        if let Some(inner) = rest.strip_suffix('>') {
            let resolved_head = resolve_method_owner(ctx, head, type_params, span);
            let mut parts = Vec::new();
            let mut depth = 0usize;
            let mut start = 0usize;
            for (i, ch) in inner.char_indices() {
                match ch {
                    '<' | '[' => depth += 1,
                    '>' | ']' => depth = depth.saturating_sub(1),
                    ',' if depth == 0 => {
                        parts.push(resolve_method_owner(ctx, &inner[start..i], type_params, span));
                        start = i + 1;
                    }
                    _ => {}
                }
            }
            parts.push(resolve_method_owner(ctx, &inner[start..], type_params, span));
            return format!("{}<{}>", resolved_head, parts.join(", "));
        }
    }
    if let Ok(resolved_ty) = ctx.resolve_type_name(raw, span) {
        match resolved_ty {
            Type::Struct(m) | Type::Enum(m) => return m,
            _ => {}
        }
    }
    raw.to_string()
}

fn split_array_owner(s: &str) -> Option<(&str, &str)> {
    let mut depth = 0usize;
    for (i, ch) in s.char_indices() {
        match ch {
            '<' | '[' => depth += 1,
            '>' | ']' => depth = depth.saturating_sub(1),
            ';' if depth == 0 => return Some((&s[..i], &s[i + 1..])),
            _ => {}
        }
    }
    None
}

fn mangled_fn_name(spec: &CrateSpec, name: &str) -> String {
    if spec.kind == CrateKind::Bin && name == "main" {
        "main".to_string()
    } else {
        mangle(&spec.ident, name)
    }
}

fn insert_type_vis(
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

fn insert_sym_vis(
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

fn check_raw_symbol(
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

fn checked_entry(
    spec: &CrateSpec,
    canon_root: &Path,
    entry_rel: &Path,
) -> Result<PathBuf, PkgError> {
    if !is_safe_relative_subpath(entry_rel) {
        return Err(PkgError::new(
            PkgErrorCode::InvalidEntry,
            format!(
                "entry path '{}' for crate '{}' must be a relative path within the crate directory without '..'",
                entry_rel.display(),
                spec.name
            ),
        )
        .with_crate(&spec.name)
        .with_file(spec.manifest_path.display().to_string())
        .with_hint("use a crate-relative path such as `entry = \"src/lib.word\"`"));
    }
    let full = spec.root_dir.join(entry_rel);
    if !full.is_file() {
        return Err(PkgError::new(
            PkgErrorCode::InvalidEntry,
            format!(
                "entry file '{}' for crate '{}' does not exist",
                full.display(),
                spec.name
            ),
        )
        .with_crate(&spec.name)
        .with_file(spec.manifest_path.display().to_string())
        .with_hint(format!(
            "create {} or remove `entry` to auto-scan `src/*.word`",
            full.display()
        )));
    }
    let canon_full = fs::canonicalize(&full).map_err(|e| {
        PkgError::new(
            PkgErrorCode::InvalidEntry,
            format!(
                "failed to canonicalize entry file '{}' for crate '{}': {}",
                full.display(),
                spec.name,
                e
            ),
        )
        .with_crate(&spec.name)
        .with_file(spec.manifest_path.display().to_string())
    })?;
    if !canon_full.starts_with(canon_root) {
        return Err(PkgError::new(
            PkgErrorCode::InvalidEntry,
            format!(
                "entry file '{}' for crate '{}' resolves outside crate root {}",
                entry_rel.display(),
                spec.name,
                canon_root.display()
            ),
        )
        .with_crate(&spec.name)
        .with_file(spec.manifest_path.display().to_string())
        .with_hint("keep crate entry files inside the crate root directory"));
    }
    Ok(full)
}

fn discover_crate_source_files(
    spec: &CrateSpec,
    target: &str,
) -> Result<Vec<PathBuf>, PkgError> {
    let canon_root = fs::canonicalize(&spec.root_dir).map_err(|e| {
        PkgError::new(
            PkgErrorCode::InvalidEntry,
            format!(
                "failed to canonicalize crate root '{}' for crate '{}': {}",
                spec.root_dir.display(),
                spec.name,
                e
            ),
        )
        .with_crate(&spec.name)
        .with_file(spec.manifest_path.display().to_string())
    })?;

    let extra = match spec.target_entries.get(target) {
        Some(rel) => Some(checked_entry(spec, &canon_root, rel)?),
        None => None,
    };

    if let Some(entry_rel) = &spec.entry {
        let full = checked_entry(spec, &canon_root, entry_rel)?;
        let mut files = vec![full];
        files.extend(extra.filter(|x| fs::canonicalize(x).ok() != fs::canonicalize(&files[0]).ok()));
        return Ok(files);
    }

    let src_dir = spec.root_dir.join("src");
    if !src_dir.is_dir() {
        return Err(PkgError::new(
            PkgErrorCode::InvalidEntry,
            format!(
                "crate '{}' has no `src/` directory at {}",
                spec.name,
                src_dir.display()
            ),
        )
        .with_crate(&spec.name)
        .with_file(spec.manifest_path.display().to_string())
        .with_hint(format!(
            "create {}/lib.word or specify `entry` in {}",
            src_dir.display(),
            spec.manifest_path.display()
        )));
    }
    let canon_src = fs::canonicalize(&src_dir).map_err(|e| {
        PkgError::new(
            PkgErrorCode::InvalidEntry,
            format!(
                "failed to canonicalize source directory '{}' for crate '{}': {}",
                src_dir.display(),
                spec.name,
                e
            ),
        )
        .with_crate(&spec.name)
        .with_file(spec.manifest_path.display().to_string())
    })?;
    if !canon_src.starts_with(&canon_root) {
        return Err(PkgError::new(
            PkgErrorCode::InvalidEntry,
            format!(
                "source directory '{}' for crate '{}' resolves outside crate root {}",
                src_dir.display(),
                spec.name,
                canon_root.display()
            ),
        )
        .with_crate(&spec.name)
        .with_file(spec.manifest_path.display().to_string()));
    }

    let mut files: Vec<(String, PathBuf)> = Vec::new();
    collect_word_files(&src_dir, &canon_root, &spec.name, &mut files)?;
    files.sort_by(|a, b| a.0.cmp(&b.0));

    let per_target: BTreeSet<PathBuf> = spec
        .target_entries
        .values()
        .filter_map(|rel| fs::canonicalize(spec.root_dir.join(rel)).ok())
        .collect();
    files.retain(|(_, p)| !fs::canonicalize(p).is_ok_and(|c| per_target.contains(&c)));
    if let Some(path) = &extra {
        files.push((String::new(), path.clone()));
    }

    if files.is_empty() {
        return Err(PkgError::new(
            PkgErrorCode::InvalidEntry,
            format!(
                "crate '{}' has no `.word` files in {}",
                spec.name,
                src_dir.display()
            ),
        )
        .with_crate(&spec.name)
        .with_file(spec.manifest_path.display().to_string())
        .with_hint(format!("add at least one `.word` source file in {}", src_dir.display())));
    }

    Ok(files.into_iter().map(|(_, p)| p).collect())
}

fn collect_word_files(
    base_src: &Path,
    canon_root: &Path,
    crate_name: &str,
    out: &mut Vec<(String, PathBuf)>,
) -> Result<(), PkgError> {
    let io_error = |what: &str, path: &Path, e: std::io::Error| {
        PkgError::new(
            PkgErrorCode::ManifestIo,
            format!("failed to {what} {}: {}", path.display(), e),
        )
        .with_crate(crate_name)
    };
    let contained = |what: &str, path: &Path| -> Result<PathBuf, PkgError> {
        let canon = fs::canonicalize(path).map_err(|e| io_error("canonicalize", path, e))?;
        if !canon.starts_with(canon_root) {
            return Err(PkgError::new(
                PkgErrorCode::InvalidEntry,
                format!(
                    "source {what} '{}' in crate '{}' resolves outside crate root {}",
                    path.display(),
                    crate_name,
                    canon_root.display()
                ),
            )
            .with_crate(crate_name));
        }
        Ok(canon)
    };

    let mut visited: HashSet<PathBuf> = HashSet::new();
    let mut real_dirs = vec![base_src.to_path_buf()];
    let mut linked_dirs: std::collections::VecDeque<PathBuf> = Default::default();
    while let Some(dir) = real_dirs.pop().or_else(|| linked_dirs.pop_front()) {
        if !visited.insert(contained("directory", &dir)?) {
            continue;
        }
        let mut entries = fs::read_dir(&dir)
            .and_then(Iterator::collect::<Result<Vec<_>, _>>)
            .map_err(|e| io_error("read source directory", &dir, e))?;
        entries.sort_by_key(|entry| entry.file_name());
        for entry in entries {
            let fname = entry.file_name();
            let Some(fname_str) = fname.to_str() else {
                continue;
            };
            if fname_str.starts_with('.') {
                continue;
            }
            let path = entry.path();
            if path.is_dir() {
                contained("directory", &path)?;
                if entry.file_type().map_err(|e| io_error("inspect", &path, e))?.is_symlink() {
                    linked_dirs.push_back(path);
                } else {
                    real_dirs.push(path);
                }
            } else if path.is_file() && fname_str.ends_with(".word") {
                contained("file", &path)?;
                let rel = path
                    .strip_prefix(base_src)
                    .unwrap_or(&path)
                    .to_string_lossy()
                    .replace('\\', "/");
                out.push((rel, path));
            }
        }
    }
    Ok(())
}

/// Scans top-level declarations and `use` imports from a token stream at brace depth 0.
fn scan_top_level_symbols(tokens: &[Token], catalog: &mut RawCatalog) -> Vec<UseDecl> {
    let mut uses = Vec::new();
    let mut i = 0;
    let mut brace_depth: usize = 0;

    while i < tokens.len() {
        match &tokens[i].kind {
            TokenKind::LBrace => {
                brace_depth += 1;
                i += 1;
                continue;
            }
            TokenKind::RBrace => {
                brace_depth = brace_depth.saturating_sub(1);
                i += 1;
                continue;
            }
            TokenKind::Eof => break,
            _ => {}
        }

        if brace_depth > 0 {
            i += 1;
            continue;
        }

        if tokens[i].kind == TokenKind::Use {
            let use_span = tokens[i].span;
            i += 1;
            if let Some(Token {
                kind: TokenKind::Ident(cname),
                ..
            }) = tokens.get(i)
            {
                let crate_name = cname.clone();
                i += 1;
                if matches!(tokens.get(i).map(|t| &t.kind), Some(TokenKind::ColonColon)) {
                    i += 1;
                    let mut symbols = Vec::new();
                    match tokens.get(i).map(|t| &t.kind) {
                        Some(TokenKind::Star) => {
                            symbols.push("*".to_string());
                            i += 1;
                        }
                        Some(TokenKind::LBrace) => {
                            i += 1;
                            while i < tokens.len() && tokens[i].kind != TokenKind::RBrace {
                                if let TokenKind::Ident(sym) = &tokens[i].kind {
                                    symbols.push(sym.clone());
                                }
                                i += 1;
                            }
                            if i < tokens.len() && tokens[i].kind == TokenKind::RBrace {
                                i += 1;
                            }
                        }
                        Some(TokenKind::Ident(sym)) => {
                            symbols.push(sym.clone());
                            i += 1;
                        }
                        _ => {}
                    }
                    if !symbols.is_empty() {
                        uses.push(UseDecl {
                            crate_name,
                            symbols,
                            span: use_span,
                        });
                    }
                }
            }
            continue;
        }

        let is_pub = if tokens[i].kind == TokenKind::Pub {
            i += 1;
            true
        } else {
            false
        };

        if i >= tokens.len() {
            break;
        }

        if matches!(&tokens[i].kind, TokenKind::Ident(s) if s == "extern")
            && matches!(tokens.get(i + 1).map(|t| &t.kind), Some(TokenKind::Str(_)))
        {
            i += 2;
            if tokens.get(i).map(|t| &t.kind) == Some(&TokenKind::LBrace) {
                let mut depth = 0usize;
                i += 1;
                while i < tokens.len() {
                    match tokens[i].kind {
                        TokenKind::LBrace => depth += 1,
                        TokenKind::RBrace if depth == 0 => {
                            i += 1;
                            break;
                        }
                        TokenKind::RBrace => depth -= 1,
                        TokenKind::Fn if depth == 0 => scan_raw_fn(tokens.get(i + 1), is_pub, catalog),
                        _ => {}
                    }
                    i += 1;
                }
            } else if tokens.get(i).map(|t| &t.kind) == Some(&TokenKind::Fn) {
                scan_raw_fn(tokens.get(i + 1), is_pub, catalog);
                i += 2;
            }
            continue;
        }

        if matches!(&tokens[i].kind, TokenKind::Ident(s) if s == "iface") {
            if let Some(TokenKind::Ident(iname)) = tokens.get(i + 1).map(|t| &t.kind) {
                catalog.record_symbol(iname.clone(), RawSymKind::Iface, is_pub);
                catalog.ifaces.entry(iname.clone()).or_insert(is_pub);
            }
            while i < tokens.len() && tokens[i].kind != TokenKind::LBrace {
                i += 1;
            }
            if tokens.get(i).map(|t| &t.kind) == Some(&TokenKind::LBrace) {
                let mut depth = 0usize;
                i += 1;
                while i < tokens.len() {
                    match tokens[i].kind {
                        TokenKind::LBrace => depth += 1,
                        TokenKind::RBrace if depth == 0 => {
                            i += 1;
                            break;
                        }
                        TokenKind::RBrace => depth -= 1,
                        _ => {}
                    }
                    i += 1;
                }
            }
            continue;
        }

        if matches!(&tokens[i].kind, TokenKind::Ident(s) if s == "impl") {
            i += 1;
            let mut impl_tps: BTreeSet<String> = BTreeSet::new();
            if tokens.get(i).map(|t| &t.kind) == Some(&TokenKind::Lt) {
                let mut angle = 0usize;
                let mut expect_tp = true;
                while i < tokens.len() {
                    match &tokens[i].kind {
                        TokenKind::Lt => {
                            angle += 1;
                            if angle == 1 {
                                expect_tp = true;
                            }
                        }
                        TokenKind::Gt => {
                            angle = angle.saturating_sub(1);
                            i += 1;
                            if angle == 0 {
                                break;
                            }
                            continue;
                        }
                        TokenKind::Shr => {
                            angle = angle.saturating_sub(2);
                            i += 1;
                            if angle == 0 {
                                break;
                            }
                            continue;
                        }
                        TokenKind::Comma if angle == 1 => {
                            expect_tp = true;
                        }
                        TokenKind::Colon if angle == 1 => {
                            expect_tp = false;
                        }
                        TokenKind::Ident(tp) if angle == 1 && expect_tp => {
                            impl_tps.insert(tp.clone());
                            expect_tp = false;
                        }
                        _ => {}
                    }
                    i += 1;
                }
            }
            fn consume_gt(tokens: &[Token], i: &mut usize, pending_gt: &mut bool) -> bool {
                if *pending_gt {
                    *pending_gt = false;
                    return true;
                }
                match tokens.get(*i).map(|t| &t.kind) {
                    Some(TokenKind::Gt) => {
                        *i += 1;
                        true
                    }
                    Some(TokenKind::Shr) => {
                        *i += 1;
                        *pending_gt = true;
                        true
                    }
                    _ => false,
                }
            }
            fn at_gt(tokens: &[Token], i: usize, pending_gt: bool) -> bool {
                pending_gt
                    || matches!(
                        tokens.get(i).map(|t| &t.kind),
                        Some(TokenKind::Gt | TokenKind::Shr)
                    )
            }
            fn scan_one_mangled_type(
                tokens: &[Token],
                i: &mut usize,
                pending_gt: &mut bool,
                depth: usize,
            ) -> String {
                if depth >= MAX_PARSE_DEPTH {
                    return String::new();
                }
                match tokens.get(*i).map(|t| &t.kind) {
                    Some(TokenKind::LBracket) => {
                        *i += 1;
                        let elem = scan_one_mangled_type(tokens, i, pending_gt, depth + 1);
                        let mut len_str = String::new();
                        if tokens.get(*i).map(|t| &t.kind) == Some(&TokenKind::Semi) {
                            *i += 1;
                            match tokens.get(*i).map(|t| &t.kind) {
                                Some(TokenKind::Int(n)) => {
                                    len_str = n.to_string();
                                    *i += 1;
                                }
                                Some(TokenKind::Ident(s)) => {
                                    len_str = s.clone();
                                    *i += 1;
                                    while tokens.get(*i).map(|t| &t.kind) == Some(&TokenKind::ColonColon) {
                                        *i += 1;
                                        if let Some(TokenKind::Ident(sub)) = tokens.get(*i).map(|t| &t.kind) {
                                            len_str.push_str("__");
                                            len_str.push_str(sub);
                                            *i += 1;
                                        } else {
                                            break;
                                        }
                                    }
                                }
                                _ => {}
                            }
                        }
                        if tokens.get(*i).map(|t| &t.kind) == Some(&TokenKind::RBracket) {
                            *i += 1;
                        }
                        if len_str.is_empty() {
                            format!("Slice__{}t{}", elem.len(), elem)
                        } else {
                            format!("Arr{}__{}t{}", len_str, elem.len(), elem)
                        }
                    }
                    Some(TokenKind::I64) => {
                        *i += 1;
                        "i64".to_string()
                    }
                    Some(TokenKind::Bool) => {
                        *i += 1;
                        "bool".to_string()
                    }
                    Some(TokenKind::Ident(name)) => {
                        let mut base = name.clone();
                        *i += 1;
                        while tokens.get(*i).map(|t| &t.kind) == Some(&TokenKind::ColonColon) {
                            *i += 1;
                            if let Some(TokenKind::Ident(seg)) = tokens.get(*i).map(|t| &t.kind) {
                                base.push_str("__");
                                base.push_str(seg);
                                *i += 1;
                            }
                        }
                        if !*pending_gt && tokens.get(*i).map(|t| &t.kind) == Some(&TokenKind::Lt) {
                            *i += 1;
                            let mut sub_args = Vec::new();
                            while *i < tokens.len()
                                && !at_gt(tokens, *i, *pending_gt)
                                && tokens[*i].kind != TokenKind::Eof
                            {
                                let a = scan_one_mangled_type(tokens, i, pending_gt, depth + 1);
                                if !a.is_empty() {
                                    sub_args.push(a);
                                }
                                if !*pending_gt && tokens.get(*i).map(|t| &t.kind) == Some(&TokenKind::Comma) {
                                    *i += 1;
                                } else {
                                    break;
                                }
                            }
                            let _ = consume_gt(tokens, i, pending_gt);
                            if base == "Slice" && sub_args.len() == 1 {
                                format!("Slice__{}t{}", sub_args[0].len(), sub_args[0])
                            } else {
                                let parts: Vec<String> = sub_args
                                    .iter()
                                    .map(|a| format!("{}t{}", a.len(), a))
                                    .collect();
                                format!("{}__g_{}", base, parts.join("_"))
                            }
                        } else {
                            base
                        }
                    }
                    _ => String::new(),
                }
            }
            let scan_impl_head = |tokens: &[Token], i: &mut usize, impl_tps: &BTreeSet<String>| -> String {
                let mut pending_gt = false;
                if tokens.get(*i).map(|t| &t.kind) == Some(&TokenKind::LBracket) {
                    return scan_one_mangled_type(tokens, i, &mut pending_gt, 0);
                }
                let base = match tokens.get(*i).map(|t| &t.kind) {
                    Some(TokenKind::Ident(name)) => {
                        *i += 1;
                        let mut full = name.clone();
                        while tokens.get(*i).map(|t| &t.kind) == Some(&TokenKind::ColonColon) {
                            *i += 1;
                            if let Some(TokenKind::Ident(seg)) = tokens.get(*i).map(|t| &t.kind) {
                                full.push_str("__");
                                full.push_str(seg);
                                *i += 1;
                            }
                        }
                        full
                    }
                    Some(TokenKind::I64) => {
                        *i += 1;
                        "i64".to_string()
                    }
                    Some(TokenKind::Bool) => {
                        *i += 1;
                        "bool".to_string()
                    }
                    _ => return String::new(),
                };
                if tokens.get(*i).map(|t| &t.kind) != Some(&TokenKind::Lt) {
                    return base;
                }
                *i += 1;
                let mut args: Vec<String> = Vec::new();
                while *i < tokens.len()
                    && !at_gt(tokens, *i, pending_gt)
                    && tokens[*i].kind != TokenKind::Eof
                {
                    let a = scan_one_mangled_type(tokens, i, &mut pending_gt, 0);
                    if !a.is_empty() {
                        args.push(a);
                    }
                    if !pending_gt && tokens.get(*i).map(|t| &t.kind) == Some(&TokenKind::Comma) {
                        *i += 1;
                    } else {
                        break;
                    }
                }
                let _ = consume_gt(tokens, i, &mut pending_gt);
                if base == "Slice" && args.len() == 1 {
                    return format!("Slice__{}t{}", args[0].len(), args[0]);
                }
                let mut distinct_seen: BTreeSet<&str> = BTreeSet::new();
                let all_distinct_tps = !args.is_empty()
                    && args
                        .iter()
                        .all(|a| impl_tps.contains(a) && distinct_seen.insert(a.as_str()));
                if args.is_empty() || all_distinct_tps {
                    base
                } else {
                    let parts: Vec<String> = args
                        .iter()
                        .map(|a| format!("{}t{}", a.len(), a))
                        .collect();
                    format!("{}__a_{}", base, parts.join("_"))
                }
            };
            let first_full = scan_impl_head(tokens, &mut i, &impl_tps);
            let (iface_name, target_base) = if tokens.get(i).map(|t| &t.kind) == Some(&TokenKind::For) {
                i += 1;
                let tfull = scan_impl_head(tokens, &mut i, &impl_tps);
                (Some(first_full), tfull)
            } else {
                (None, first_full)
            };
            while i < tokens.len() && tokens[i].kind != TokenKind::LBrace {
                i += 1;
            }
            if !target_base.is_empty() && tokens.get(i).map(|t| &t.kind) == Some(&TokenKind::LBrace)
            {
                let mut depth = 0usize;
                i += 1;
                let mut m_pub = false;
                while i < tokens.len() {
                    match &tokens[i].kind {
                        TokenKind::LBrace => {
                            depth += 1;
                            m_pub = false;
                        }
                        TokenKind::RBrace if depth == 0 => {
                            i += 1;
                            break;
                        }
                        TokenKind::RBrace => {
                            depth -= 1;
                            m_pub = false;
                        }
                        TokenKind::Pub if depth == 0 => {
                            m_pub = true;
                        }
                        TokenKind::Fn if depth == 0 => {
                            let mname = match tokens.get(i + 1).map(|t| &t.kind) {
                                Some(TokenKind::Ident(s)) => Some(s.as_str()),
                                Some(TokenKind::New) => Some("new"),
                                _ => None,
                            };
                            if let Some(mname) = mname {
                                let eff_pub = m_pub || iface_name.is_some();
                                let mangled = if let Some(ref iname) = iface_name {
                                    format!("{}__i_{}__m_{}", target_base, iname, mname)
                                } else {
                                    format!("{}__m_{}", target_base, mname)
                                };
                                catalog.record_symbol(mangled.clone(), RawSymKind::Fn, eff_pub);
                                catalog.fns.entry(mangled).or_insert(eff_pub);
                            }
                            m_pub = false;
                        }
                        _ if depth == 0 => {
                            m_pub = false;
                        }
                        _ => {}
                    }
                    i += 1;
                }
            }
            continue;
        }

        if matches!(&tokens[i].kind, TokenKind::Ident(s) if s == "opaque")
            && tokens.get(i + 1).map(|t| &t.kind) == Some(&TokenKind::Struct)
        {
            i += 1;
        }

        let decl_kind = match tokens[i].kind {
            TokenKind::Fn => Some(RawSymKind::Fn),
            TokenKind::Struct => Some(RawSymKind::Struct),
            TokenKind::Enum => Some(RawSymKind::Enum),
            TokenKind::Resource => Some(RawSymKind::Resource),
            TokenKind::Const => Some(RawSymKind::Const),
            TokenKind::Type => Some(RawSymKind::TypeAlias),
            _ => None,
        };

        if let Some(kind) = decl_kind {
            if let Some(Token {
                kind: TokenKind::Ident(name),
                ..
            }) = tokens.get(i + 1)
            {
                catalog.record_symbol(name.clone(), kind, is_pub);
                match kind {
                    RawSymKind::Fn => {
                        catalog.fns.entry(name.clone()).or_insert(is_pub);
                    }
                    RawSymKind::Struct => {
                        catalog.structs.entry(name.clone()).or_insert(is_pub);
                    }
                    RawSymKind::Enum => {
                        catalog.enums.entry(name.clone()).or_insert(is_pub);
                    }
                    RawSymKind::Resource => {
                        catalog.resources.entry(name.clone()).or_insert(is_pub);
                    }
                    RawSymKind::Const => {
                        catalog.consts.entry(name.clone()).or_insert(is_pub);
                    }
                    RawSymKind::TypeAlias => {
                        catalog.type_aliases.entry(name.clone()).or_insert(is_pub);
                    }
                    RawSymKind::Iface => {
                        catalog.ifaces.entry(name.clone()).or_insert(is_pub);
                    }
                }
                i += 2;
                continue;
            }
        }

        if !is_pub {
            i += 1;
        }
    }

    uses
}

fn scan_raw_fn(name: Option<&Token>, is_pub: bool, catalog: &mut RawCatalog) {
    if let Some(Token {
        kind: TokenKind::Ident(name),
        ..
    }) = name
    {
        catalog.record_symbol(name.clone(), RawSymKind::Fn, is_pub);
        *catalog.fns.entry(name.clone()).or_insert(is_pub) |= is_pub;
        catalog.raw_fns.insert(name.clone());
    }
}

fn build_file_scope(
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

fn build_base_known_types(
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

fn augment_known_types_for_file(
    base_structs: &HashSet<String>,
    base_enums: &HashSet<String>,
    dep_pub_aliases_qualified: &HashMap<String, (Type, Option<Expr>)>,
    crate_local_aliases: &HashMap<String, (Type, Option<Expr>)>,
    mentioned: &HashSet<String>,
    scope: &FileScope,
    raw_catalogs: &BTreeMap<String, RawCatalog>,
    crate_exports: &BTreeMap<String, ResolvedExports>,
) -> (
    HashSet<String>,
    HashSet<String>,
    HashMap<String, (Type, Option<Expr>)>,
) {
    let mut structs = base_structs.clone();
    let mut enums = base_enums.clone();
    let mut aliases: HashMap<String, (Type, Option<Expr>)> = dep_pub_aliases_qualified
        .iter()
        .chain(crate_local_aliases)
        .filter(|(name, _)| mentioned.contains(*name))
        .map(|(name, alias)| (name.clone(), alias.clone()))
        .collect();

    fn register_imported(
        structs: &mut HashSet<String>,
        enums: &mut HashSet<String>,
        aliases: &mut HashMap<String, (Type, Option<Expr>)>,
        mentioned: &HashSet<String>,
        crate_exports: &BTreeMap<String, ResolvedExports>,
        sym: &str,
        dep_crate: &str,
        kind: RawSymKind,
    ) {
        match kind {
            RawSymKind::Struct => {
                structs.insert(sym.to_string());
            }
            RawSymKind::Enum => {
                enums.insert(sym.to_string());
            }
            RawSymKind::TypeAlias if mentioned.contains(sym) => {
                if let Some(exp) = crate_exports.get(dep_crate) {
                    if let Some(ta) = exp.pub_type_aliases.get(sym) {
                        aliases.insert(sym.to_string(), (ta.base.clone(), ta.refinement.clone()));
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
            if !structs.contains(sym) && !enums.contains(sym) && !aliases.contains_key(sym) {
                register_imported(
                    &mut structs,
                    &mut enums,
                    &mut aliases,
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
                    &mut structs,
                    &mut enums,
                    &mut aliases,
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
                if !is_pub && !structs.contains(s) && !enums.contains(s) && !aliases.contains_key(s)
                {
                    structs.insert(s.clone());
                }
            }
            for (e, &is_pub) in &cat.enums {
                if !is_pub && !structs.contains(e) && !enums.contains(e) && !aliases.contains_key(e)
                {
                    enums.insert(e.clone());
                }
            }
        }
    }

    (structs, enums, aliases)
}

/// Extracts and parses top-level `pub? type Name = ...` declarations from a token stream so
/// multi-file crates can reference crate-local type aliases across files in any order.
struct AliasDecl {
    file: usize,
    name: String,
    tokens: Vec<Token>,
}

fn alias_decls(file: usize, file_id: u32, tokens: &[Token]) -> Vec<AliasDecl> {
    let mut out = Vec::new();
    let mut i = 0;
    let mut brace_depth: usize = 0;

    while i < tokens.len() {
        match tokens[i].kind {
            TokenKind::LBrace => {
                brace_depth += 1;
                i += 1;
                continue;
            }
            TokenKind::RBrace => {
                brace_depth = brace_depth.saturating_sub(1);
                i += 1;
                continue;
            }
            TokenKind::Eof => break,
            _ => {}
        }

        if brace_depth > 0 {
            i += 1;
            continue;
        }

        let start = i;
        let is_type_decl = if tokens[i].kind == TokenKind::Pub {
            matches!(tokens.get(i + 1).map(|t| &t.kind), Some(TokenKind::Type))
        } else {
            tokens[i].kind == TokenKind::Type
        };

        if !is_type_decl {
            i += 1;
            continue;
        }

        // Advance until the next top-level declaration keyword or Eof at depth 0.
        let mut j = if tokens[i].kind == TokenKind::Pub {
            i + 2
        } else {
            i + 1
        };
        let mut d_brace = 0usize;
        let mut d_paren = 0usize;
        let mut d_brack = 0usize;
        while j < tokens.len() {
            match tokens[j].kind {
                TokenKind::Eof => break,
                TokenKind::LBrace => d_brace += 1,
                TokenKind::RBrace => d_brace = d_brace.saturating_sub(1),
                TokenKind::LParen => d_paren += 1,
                TokenKind::RParen => d_paren = d_paren.saturating_sub(1),
                TokenKind::LBracket => d_brack += 1,
                TokenKind::RBracket => d_brack = d_brack.saturating_sub(1),
                TokenKind::Semi if d_brace == 0 && d_paren == 0 && d_brack == 0 => {
                    j += 1;
                    break;
                }
                TokenKind::Pub
                | TokenKind::Const
                | TokenKind::Resource
                | TokenKind::Struct
                | TokenKind::Enum
                | TokenKind::Type
                | TokenKind::Fn
                | TokenKind::Use
                | TokenKind::Import
                    if d_brace == 0 && d_paren == 0 && d_brack == 0 =>
                {
                    break;
                }
                TokenKind::Ident(ref word)
                    if d_brace == 0
                        && d_paren == 0
                        && d_brack == 0
                        && matches!(
                            (word.as_str(), tokens.get(j + 1).map(|t| &t.kind)),
                            ("drop", Some(TokenKind::Ident(_)))
                                | ("extern", Some(TokenKind::Str(_)))
                                | ("opaque", Some(TokenKind::Struct))
                                | ("iface", Some(TokenKind::Ident(_)))
                                | ("impl", _)
                        ) =>
                {
                    break;
                }
                _ => {}
            }
            j += 1;
        }

        let name_at = if tokens[i].kind == TokenKind::Pub {
            i + 2
        } else {
            i + 1
        };
        if let Some(TokenKind::Ident(name)) = tokens.get(name_at).map(|t| &t.kind) {
            let mut slice = tokens[start..j].to_vec();
            let eof_span = slice
                .last()
                .map(|t| t.span)
                .unwrap_or_else(|| Span::with_file(file_id, 1, 1));
            slice.push(Token {
                kind: TokenKind::Eof,
                span: eof_span,
            });
            out.push(AliasDecl {
                file,
                name: name.clone(),
                tokens: slice,
            });
        }

        i = j;
    }

    out
}

fn referenced_names(tokens: &[Token]) -> Vec<(String, bool)> {
    let mut out = Vec::new();
    let mut path: Vec<&str> = Vec::new();
    for (i, token) in tokens.iter().enumerate() {
        let TokenKind::Ident(word) = &token.kind else {
            continue;
        };
        let qualified = i >= 2 && tokens[i - 1].kind == TokenKind::ColonColon;
        if !qualified {
            path.clear();
        }
        path.push(word);
        let qualifies = tokens.get(i + 1).map(|t| &t.kind) == Some(&TokenKind::ColonColon);
        out.push((word.clone(), !qualified && !qualifies));
        if path.len() > 1 {
            out.push((path.join("::"), false));
        }
    }
    out
}

type ConstValues = BTreeMap<String, ExprKind>;

fn declared_const_names(tokens: &[Token]) -> BTreeSet<String> {
    tokens
        .windows(2)
        .filter_map(|pair| match (&pair[0].kind, &pair[1].kind) {
            (TokenKind::Const, TokenKind::Ident(name)) => Some(name.clone()),
            _ => None,
        })
        .collect()
}

fn imported_const_values(
    spec: &CrateSpec,
    graph: &WorkspaceGraph,
    scope: &FileScope,
    crate_exports: &BTreeMap<String, ResolvedExports>,
) -> ConstValues {
    let exported = |dep: &str, sym: &str| {
        crate_exports
            .get(dep)
            .and_then(|exp| exp.pub_const_values.get(sym))
    };
    let mut values = ConstValues::new();
    for dep in &spec.deps {
        let ident = &graph.crates[dep].ident;
        for (name, value) in crate_exports.get(dep).iter().flat_map(|e| &e.pub_const_values) {
            values.insert(format!("{ident}::{name}"), value.clone());
        }
    }
    for (name, candidates) in &scope.wildcard {
        let mut consts = candidates
            .iter()
            .filter(|(dep, _, kind)| *kind == RawSymKind::Const && dep != &spec.name);
        if let (Some((dep, sym, _)), None) = (consts.next(), consts.next()) {
            if let Some(value) = exported(dep, sym) {
                values.insert(name.clone(), value.clone());
            }
        }
    }
    for (name, entries) in &scope.explicit {
        if let Some((dep, sym, _)) = entries
            .iter()
            .find(|(dep, _, kind)| *kind == RawSymKind::Const && dep != &spec.name)
        {
            match exported(dep, sym) {
                Some(value) => values.insert(name.clone(), value.clone()),
                None => values.remove(name),
            };
        }
    }
    values
}

fn bind_crate_consts(into: &mut ConstValues, ident: &str, crate_consts: &ConstValues) {
    for (name, value) in crate_consts {
        into.insert(name.clone(), value.clone());
        into.insert(format!("{ident}::{name}"), value.clone());
    }
}

fn module_const_scopes(
    spec: &CrateSpec,
    graph: &WorkspaceGraph,
    files: &[TokenizedFile],
    file_scopes: &[FileScope],
    crate_exports: &BTreeMap<String, ResolvedExports>,
) -> (ConstValues, Vec<ConstValues>) {
    let declared: Vec<BTreeSet<String>> = files
        .iter()
        .map(|tf| declared_const_names(&tf.tokens))
        .collect();
    let mut imported: Vec<ConstValues> = file_scopes
        .iter()
        .map(|scope| imported_const_values(spec, graph, scope, crate_exports))
        .collect();
    for values in &mut imported {
        values.retain(|name, _| !declared.iter().any(|names| names.contains(name)));
    }
    let mut crate_consts = ConstValues::new();
    loop {
        let before = crate_consts.len();
        for ((tf, names), imports) in files.iter().zip(&declared).zip(&imported) {
            if names.iter().all(|name| crate_consts.contains_key(name)) {
                continue;
            }
            let mut known = imports.clone();
            bind_crate_consts(&mut known, &spec.ident, &crate_consts);
            for (name, value) in fold_module_consts(&[&tf.tokens], &known) {
                crate_consts.entry(name).or_insert(value);
            }
        }
        if crate_consts.len() == before {
            break;
        }
    }
    for values in &mut imported {
        bind_crate_consts(values, &spec.ident, &crate_consts);
    }
    (crate_consts, imported)
}

fn names_negative_bound_length(parse_error: &str, tokens: &[Token]) -> bool {
    parse_error
        .split_once("negative array ")
        .and_then(|(_, rest)| rest.split('\'').nth(1))
        .is_some_and(|name| !declared_const_names(tokens).contains(name))
}

fn unfoldable_const_error(
    parse_error: &str,
    spec: &CrateSpec,
    files: &[TokenizedFile],
    file_scopes: &[FileScope],
    raw_catalogs: &BTreeMap<String, RawCatalog>,
    source_map: &SourceMap,
) -> Option<PkgError> {
    let (_, rest) = parse_error.split_once("cannot fold module const '")?;
    let (blamed, _) = rest.split_once('\'')?;
    let mut pending = vec![blamed.to_string()];
    let mut seen = BTreeSet::new();
    while let Some(wanted) = pending.pop() {
        if !seen.insert(wanted.clone()) {
            continue;
        }
        for (tf, scope) in files.iter().zip(file_scopes) {
            for (at, pair) in tf.tokens.windows(2).enumerate() {
                if pair[0].kind != TokenKind::Const
                    || !matches!(&pair[1].kind, TokenKind::Ident(name) if *name == wanted)
                {
                    continue;
                }
                let initializer: Vec<Token> = tf.tokens[at + 2..]
                    .iter()
                    .take_while(|t| {
                        !matches!(
                            t.kind,
                            TokenKind::Semi
                                | TokenKind::Pub
                                | TokenKind::Const
                                | TokenKind::Type
                                | TokenKind::Struct
                                | TokenKind::Enum
                                | TokenKind::Resource
                                | TokenKind::Fn
                                | TokenKind::Use
                                | TokenKind::Eof
                        )
                    })
                    .cloned()
                    .collect();
                for (word, bare) in referenced_names(&initializer) {
                    let Some((head, sym)) = word.split_once("::") else {
                        if bare {
                            pending.push(word);
                        }
                        continue;
                    };
                    let private = spec.deps.iter().find(|dep| {
                        normalize_crate_ident(dep) == head
                            && raw_catalogs[*dep].consts.get(sym) == Some(&false)
                    });
                    if let Some(dep) = private {
                        return Some(span_error(
                            PkgErrorCode::VisibilityDenied,
                            format!("symbol '{}' in crate '{}' is private", sym, dep),
                            &spec.name,
                            pair[1].span,
                            source_map,
                            &format!("mark '{}' as `pub` in crate '{}'", sym, dep),
                        ));
                    }
                }
            }
            if raw_catalogs[&spec.name].consts.contains_key(&wanted)
                || scope.explicit.contains_key(&wanted)
            {
                continue;
            }
            let Some(token) = tf
                .tokens
                .iter()
                .find(|t| matches!(&t.kind, TokenKind::Ident(name) if *name == wanted))
            else {
                continue;
            };
            let candidates = scope
                .wildcard
                .get(&wanted)
                .into_iter()
                .flatten()
                .filter(|(_, _, kind)| *kind == RawSymKind::Const)
                .count();
            if candidates > 1 {
                return Some(span_error(
                    PkgErrorCode::DuplicateSymbol,
                    format!("ambiguous wildcard-imported constant '{}'", wanted),
                    &spec.name,
                    token.span,
                    source_map,
                    "qualify the constant with its crate name",
                ));
            }
            let private = scope.wildcard_crates.iter().find(|dep| {
                **dep != spec.name && raw_catalogs[*dep].consts.get(&wanted) == Some(&false)
            });
            if let (0, Some(dep)) = (candidates, private) {
                return Some(span_error(
                    PkgErrorCode::VisibilityDenied,
                    format!("symbol '{}' in crate '{}' is private", wanted, dep),
                    &spec.name,
                    token.span,
                    source_map,
                    &format!("mark '{}' as `pub` in crate '{}'", wanted, dep),
                ));
            }
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn order_local_aliases(
    files: &[TokenizedFile],
    decls: &[AliasDecl],
    mentioned: &[HashSet<String>],
    file_scopes: &[FileScope],
    base_structs: &HashSet<String>,
    base_enums: &HashSet<String>,
    dep_pub_aliases_qualified: &HashMap<String, (Type, Option<Expr>)>,
    raw_catalogs: &BTreeMap<String, RawCatalog>,
    crate_exports: &BTreeMap<String, ResolvedExports>,
    visible_consts: &[ConstValues],
    crate_local_aliases: &mut HashMap<String, (Type, Option<Expr>)>,
) {
    if decls.is_empty() {
        return;
    }
    let known: Vec<_> = file_scopes
        .iter()
        .zip(mentioned)
        .map(|(scope, mentioned)| {
            augment_known_types_for_file(
                base_structs,
                base_enums,
                dep_pub_aliases_qualified,
                &HashMap::new(),
                mentioned,
                scope,
                raw_catalogs,
                crate_exports,
            )
        })
        .collect();
    let mut declared: HashMap<&str, Vec<usize>> = HashMap::new();
    for (i, decl) in decls.iter().enumerate() {
        declared.entry(&decl.name).or_default().push(i);
    }
    let references: Vec<Vec<(String, bool)>> = decls
        .iter()
        .map(|d| referenced_names(&d.tokens))
        .collect();
    let mut waiting: Vec<usize> = vec![0; decls.len()];
    let mut dependents: HashMap<&str, Vec<usize>> = HashMap::new();
    for (i, decl) in decls.iter().enumerate() {
        let mut needs: BTreeSet<&str> = BTreeSet::new();
        let mut own_name_seen = false;
        for (word, bare) in &references[i] {
            if !bare {
                continue;
            }
            if !own_name_seen && *word == decl.name {
                own_name_seen = true;
                continue;
            }
            if let Some((&name, _)) = declared.get_key_value(word.as_str()) {
                needs.insert(name);
            }
        }
        waiting[i] = needs.len();
        for name in needs {
            dependents.entry(name).or_default().push(i);
        }
    }
    let mut ready: Vec<usize> = (0..decls.len()).rev().filter(|&i| waiting[i] == 0).collect();
    while let Some(i) = ready.pop() {
        let decl = &decls[i];
        let (structs, enums, aliases) = &known[decl.file];
        let mut used_structs = HashSet::new();
        let mut used_enums = HashSet::new();
        let mut used_aliases = HashMap::new();
        for (word, _) in &references[i] {
            if structs.contains(word) {
                used_structs.insert(word.clone());
            }
            if enums.contains(word) {
                used_enums.insert(word.clone());
            }
            if let Some(found) = crate_local_aliases.get(word).or_else(|| aliases.get(word)) {
                used_aliases.insert(word.clone(), found.clone());
            }
        }
        used_aliases.remove(&decl.name);
        let mut parser = Parser::with_known_types_and_file(
            decl.tokens.clone(),
            used_aliases,
            used_structs,
            used_enums,
            files[decl.file].file_id,
        );
        parser.bind_module_consts(references[i].iter().filter_map(|(word, _)| {
            visible_consts[decl.file]
                .get_key_value(word)
                .map(|(name, value)| (name.clone(), value.clone()))
        }));
        let Ok(program) = parser.parse_program() else {
            continue;
        };
        for ta in program.type_aliases {
            if crate_local_aliases.contains_key(&ta.name) {
                continue;
            }
            for &next in dependents.get(ta.name.as_str()).into_iter().flatten() {
                waiting[next] -= 1;
                if waiting[next] == 0 {
                    ready.push(next);
                }
            }
            let bound = parser
                .bound_alias(&ta.name)
                .cloned()
                .unwrap_or((ta.base, ta.refinement));
            crate_local_aliases.insert(ta.name, bound);
        }
    }
}

fn reserved_link_names(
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

fn reject_reserved_identifiers(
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

struct ResolveCtx<'a> {
    spec: &'a CrateSpec,
    scope: &'a FileScope,
    local: &'a LocalCrateSymbols,
    graph: &'a WorkspaceGraph,
    raw_catalogs: &'a BTreeMap<String, RawCatalog>,
    exports: &'a BTreeMap<String, ResolvedExports>,
    const_values: &'a BTreeMap<String, i64>,
    type_vis: &'a BTreeMap<String, (String, String, bool, RawSymKind)>,
    const_vis: &'a BTreeMap<String, (String, String, bool)>,
    fn_vis: &'a BTreeMap<String, (String, String, bool)>,
    source_map: &'a SourceMap,
    active_tps: &'a [String],
}

impl<'a> ResolveCtx<'a> {
    fn resolve_type(&self, ty: &mut Type, span: Span) -> Result<(), PkgError> {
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
            | Type::Infer => Ok(()),
            Type::Generic { name, args } => {
                for a in args {
                    self.resolve_type(a, span)?;
                }
                let is_enum = !self.local.has_type_name(name.as_str())
                    && matches!(
                        self.type_vis.get(name.as_str()),
                        Some((_, _, _, RawSymKind::Enum))
                    );
                let mut head = if is_enum {
                    Type::Enum(name.clone())
                } else {
                    Type::Struct(name.clone())
                };
                self.resolve_type(&mut head, span)?;
                match head {
                    Type::Struct(canonical) | Type::Enum(canonical) => {
                        *name = canonical;
                        Ok(())
                    }
                    _ => Err(span_error(
                        PkgErrorCode::UnresolvedSymbol,
                        format!("'{}' does not take type arguments", name),
                        &self.spec.name,
                        span,
                        self.source_map,
                        "apply type arguments only to a generic struct or enum",
                    )),
                }
            }
            Type::Array(elem, _) | Type::Slice(elem) => self.resolve_type(elem, span),
            Type::NamedArray(elem, const_name) => {
                self.resolve_type(elem, span)?;
                let mangled_const = self.resolve_const_name(const_name, span)?;
                let val = self.eval_const_len(&mangled_const, const_name, span)?;
                let resolved_elem = elem.clone();
                *ty = Type::Array(resolved_elem, val);
                Ok(())
            }
            Type::Struct(name) => {
                // Local declarations always take precedence over any pre-mangled alias expansion.
                if !self.local.has_type_name(name.as_str()) {
                    if let Some((owner_crate, orig_name, is_pub, kind)) =
                        self.type_vis.get(name.as_str())
                    {
                        self.verify_mangled_crate_access(owner_crate, orig_name, *is_pub, span)?;
                        if *kind != RawSymKind::Struct {
                            return Err(span_error(
                                PkgErrorCode::UnresolvedSymbol,
                                format!("'{}' is not a struct type", name),
                                &self.spec.name,
                                span,
                                self.source_map,
                                "use a valid struct type",
                            ));
                        }
                        return Ok(());
                    }
                }
                let resolved = self.resolve_type_name(name, span)?;
                *ty = resolved;
                Ok(())
            }
            Type::Enum(name) => {
                if is_builtin_os_result_enum(name.as_str()) {
                    return Ok(());
                }
                if !self.local.has_type_name(name.as_str()) {
                    if let Some((owner_crate, orig_name, is_pub, kind)) =
                        self.type_vis.get(name.as_str())
                    {
                        self.verify_mangled_crate_access(owner_crate, orig_name, *is_pub, span)?;
                        if *kind != RawSymKind::Enum {
                            return Err(span_error(
                                PkgErrorCode::UnresolvedSymbol,
                                format!("'{}' is not an enum type", name),
                                &self.spec.name,
                                span,
                                self.source_map,
                                "use a valid enum type",
                            ));
                        }
                        return Ok(());
                    }
                }
                let resolved = self.resolve_type_name(name, span)?;
                *ty = resolved;
                Ok(())
            }
            Type::Resource { name, state } => {
                if name == "Thread" && !self.local.has_type_name(name) {
                    if state != "Running" && state != "Joined" {
                        return Err(span_error(
                            PkgErrorCode::UnresolvedSymbol,
                            format!("unknown state '{}' for built-in resource 'Thread'", state),
                            &self.spec.name,
                            span,
                            self.source_map,
                            "`Thread` has the states `Running` and `Joined`",
                        ));
                    }
                    return Ok(());
                }
                if is_builtin_os_resource(name.as_str()) {
                    if state != "Open" {
                        return Err(span_error(
                            PkgErrorCode::UnresolvedSymbol,
                            format!("unknown state '{}' for built-in OS handle '{}'", state, name),
                            &self.spec.name,
                            span,
                            self.source_map,
                            "built-in OS handles only have state `Open`",
                        ));
                    }
                    return Ok(());
                }
                if !self.local.has_type_name(name.as_str()) {
                    if let Some((owner_crate, orig_name, is_pub, kind)) =
                        self.type_vis.get(name.as_str())
                    {
                        self.verify_mangled_crate_access(owner_crate, orig_name, *is_pub, span)?;
                        if *kind != RawSymKind::Resource {
                            return Err(span_error(
                                PkgErrorCode::UnresolvedSymbol,
                                format!("'{}' is not a resource type", name),
                                &self.spec.name,
                                span,
                                self.source_map,
                                "use a valid resource type",
                            ));
                        }
                        // ALWAYS validate that `state` is in the declared `ResourceDecl.states`!
                        let states_opt = if owner_crate == &self.spec.name {
                            self.local
                                .resources
                                .get(orig_name.as_str())
                                .map(|(_, st)| st)
                        } else {
                            self.exports
                                .get(owner_crate.as_str())
                                .and_then(|exp| exp.pub_resources.get(orig_name.as_str()))
                                .map(|(_, st)| st)
                        };
                        let Some(states) = states_opt else {
                            return Err(span_error(
                                PkgErrorCode::UnresolvedSymbol,
                                format!("unknown resource '{}'", name),
                                &self.spec.name,
                                span,
                                self.source_map,
                                "declare the resource locally or import it from a declared dependency",
                            ));
                        };
                        if !states.contains(state.as_str()) {
                            return Err(span_error(
                                PkgErrorCode::UnresolvedSymbol,
                                format!("unknown state '{}' for resource '{}'", state, name),
                                &self.spec.name,
                                span,
                                self.source_map,
                                &format!(
                                    "valid states: {}",
                                    states.iter().cloned().collect::<Vec<_>>().join(", ")
                                ),
                            ));
                        }
                        return Ok(());
                    }
                }
                let (mangled, states) = self.resolve_resource_name(name, span)?;
                if !states.contains(state.as_str()) {
                    return Err(span_error(
                        PkgErrorCode::UnresolvedSymbol,
                        format!("unknown state '{}' for resource '{}'", state, name),
                        &self.spec.name,
                        span,
                        self.source_map,
                        &format!(
                            "valid states: {}",
                            states.iter().cloned().collect::<Vec<_>>().join(", ")
                        ),
                    ));
                }
                *name = mangled;
                Ok(())
            }
        }
    }

    fn verify_mangled_crate_access(
        &self,
        owner_crate: &str,
        orig_name: &str,
        is_pub: bool,
        span: Span,
    ) -> Result<(), PkgError> {
        if owner_crate == self.spec.name {
            return Ok(());
        }
        if !self.spec.deps.contains(owner_crate) {
            return Err(self.dep_missing_for_crate(owner_crate, span));
        }
        if !is_pub {
            return Err(self.vis_denied(owner_crate, orig_name, span));
        }
        Ok(())
    }

    fn dep_missing_for_crate(&self, target_crate: &str, span: Span) -> PkgError {
        span_error(
            PkgErrorCode::DepMissing,
            format!(
                "crate '{}' references '{}' which is not declared in its dependencies",
                self.spec.name, target_crate
            ),
            &self.spec.name,
            span,
            self.source_map,
            &format!(
                "add \"{}\" to `deps` or `[dependencies]` in {}",
                target_crate,
                self.spec.manifest_path.display()
            ),
        )
    }

    fn resolve_type_name(&self, raw_name: &str, span: Span) -> Result<Type, PkgError> {
        if let Some((crate_part, sym)) = raw_name.split_once("::") {
            if sym.contains("::") {
                return Err(span_error(
                    PkgErrorCode::UnresolvedSymbol,
                    format!("invalid qualified type path '{}'", raw_name),
                    &self.spec.name,
                    span,
                    self.source_map,
                    "use `crate_name::TypeName`",
                ));
            }
            let target_crate = self.resolve_target_crate(crate_part, span)?;
            if target_crate == self.spec.name {
                if self.local.structs.contains_key(sym) {
                    return Ok(Type::Struct(mangle(&self.spec.ident, sym)));
                }
                if self.local.enums.contains_key(sym) {
                    return Ok(Type::Enum(mangle(&self.spec.ident, sym)));
                }
                return Err(span_error(
                    PkgErrorCode::UnresolvedSymbol,
                    format!("unknown type '{}' in crate '{}'", sym, self.spec.name),
                    &self.spec.name,
                    span,
                    self.source_map,
                    "check the type name spelling",
                ));
            }

            let target_cat = &self.raw_catalogs[&target_crate];
            let target_exp = &self.exports[&target_crate];
            if let Some(&is_pub) = target_cat.structs.get(sym) {
                if !is_pub {
                    return Err(self.vis_denied(&target_crate, sym, span));
                }
                return Ok(Type::Struct(target_exp.pub_structs[sym].clone()));
            }
            if let Some(&is_pub) = target_cat.enums.get(sym) {
                if !is_pub {
                    return Err(self.vis_denied(&target_crate, sym, span));
                }
                return Ok(Type::Enum(target_exp.pub_enums[sym].0.clone()));
            }
            if let Some(&is_pub) = target_cat.type_aliases.get(sym) {
                if !is_pub {
                    return Err(self.vis_denied(&target_crate, sym, span));
                }
                return Ok(target_exp.pub_type_aliases[sym].base.clone());
            }
            return Err(span_error(
                PkgErrorCode::UnresolvedSymbol,
                format!("type '{}' not found in crate '{}'", sym, target_crate),
                &self.spec.name,
                span,
                self.source_map,
                &format!("check the exported types of crate '{}'", target_crate),
            ));
        }

        // Unqualified: local crate takes precedence over wildcard imports.
        if self.local.structs.contains_key(raw_name) {
            return Ok(Type::Struct(mangle(&self.spec.ident, raw_name)));
        }
        if self.local.enums.contains_key(raw_name) {
            return Ok(Type::Enum(mangle(&self.spec.ident, raw_name)));
        }

        if let Some(entries) = self.scope.explicit.get(raw_name) {
            if let Some((dep_crate, orig_sym, kind)) = entries.iter().find(|(_, _, k)| {
                matches!(
                    k,
                    RawSymKind::Struct | RawSymKind::Enum | RawSymKind::TypeAlias
                )
            }) {
                return self.imported_type(dep_crate, orig_sym, *kind, span);
            }
            if let Some((dep_crate, orig_sym, kind)) = entries.first() {
                return self.imported_type(dep_crate, orig_sym, *kind, span);
            }
        }

        if let Some(cands) = self.scope.wildcard.get(raw_name) {
            let type_cands: Vec<_> = cands
                .iter()
                .filter(|(_, _, k)| {
                    matches!(
                        k,
                        RawSymKind::Struct | RawSymKind::Enum | RawSymKind::TypeAlias
                    )
                })
                .collect();
            if type_cands.len() == 1 {
                let (dep_crate, orig_sym, kind) = type_cands[0];
                return self.imported_type(dep_crate, orig_sym, *kind, span);
            }
            if type_cands.len() > 1 {
                return Err(span_error(
                    PkgErrorCode::DuplicateSymbol,
                    format!("ambiguous wildcard-imported type '{}'", raw_name),
                    &self.spec.name,
                    span,
                    self.source_map,
                    "qualify the type as `crate_name::TypeName`",
                ));
            }
        }

        // Check if it's a private type in a wildcard-imported dep for a helpful E_VISIBILITY_DENIED.
        if let Some(dep_crate) = self.find_private_in_wildcards(raw_name, |cat| {
            cat.structs.get(raw_name).copied().or_else(|| cat.enums.get(raw_name).copied())
        }) {
            return Err(self.vis_denied(&dep_crate, raw_name, span));
        }

        // Anti-spoofing: reject direct references to mangled cross-crate type names.
        if let Some((owner_crate, orig_name, is_pub, _)) = self.type_vis.get(raw_name) {
            if owner_crate != &self.spec.name {
                self.verify_mangled_crate_access(owner_crate, orig_name, *is_pub, span)?;
                return Err(span_error(
                    PkgErrorCode::VisibilityDenied,
                    format!(
                        "cannot reference internal mangled type '{}' directly",
                        raw_name
                    ),
                    &self.spec.name,
                    span,
                    self.source_map,
                    &format!(
                        "use '{}::{}' or `use {}::{};` instead",
                        self.graph.crates[owner_crate].ident,
                        orig_name,
                        self.graph.crates[owner_crate].ident,
                        orig_name
                    ),
                ));
            }
        }

        Err(span_error(
            PkgErrorCode::UnresolvedSymbol,
            format!("unknown type '{}'", raw_name),
            &self.spec.name,
            span,
            self.source_map,
            "import the type with `use dep_crate::TypeName;` or define it locally",
        ))
    }

    fn imported_type(
        &self,
        dep_crate: &str,
        orig_sym: &str,
        kind: RawSymKind,
        span: Span,
    ) -> Result<Type, PkgError> {
        if dep_crate == self.spec.name {
            return match kind {
                RawSymKind::Struct => Ok(Type::Struct(mangle(&self.spec.ident, orig_sym))),
                RawSymKind::Enum => Ok(Type::Enum(mangle(&self.spec.ident, orig_sym))),
                _ => Err(span_error(
                    PkgErrorCode::UnresolvedSymbol,
                    format!("'{}' is not a struct or enum type", orig_sym),
                    &self.spec.name,
                    span,
                    self.source_map,
                    "use a valid type name",
                )),
            };
        }
        let exp = &self.exports[dep_crate];
        match kind {
            RawSymKind::Struct => Ok(Type::Struct(exp.pub_structs[orig_sym].clone())),
            RawSymKind::Enum => Ok(Type::Enum(exp.pub_enums[orig_sym].0.clone())),
            RawSymKind::TypeAlias => Ok(exp.pub_type_aliases[orig_sym].base.clone()),
            _ => Err(span_error(
                PkgErrorCode::UnresolvedSymbol,
                format!("imported symbol '{}' is not a type", orig_sym),
                &self.spec.name,
                span,
                self.source_map,
                "reference a struct, enum, or type alias",
            )),
        }
    }

    fn resolve_iface_name(&self, raw_name: &str, span: Span) -> Result<String, PkgError> {
        if let Some((crate_part, sym)) = raw_name.split_once("::") {
            let target_crate = self.resolve_target_crate(crate_part, span)?;
            if target_crate == self.spec.name {
                if self.local.ifaces.contains_key(sym) {
                    return Ok(mangle(&self.spec.ident, sym));
                }
                return Err(span_error(
                    PkgErrorCode::UnresolvedSymbol,
                    format!("unknown interface '{}' in crate '{}'", sym, self.spec.name),
                    &self.spec.name,
                    span,
                    self.source_map,
                    "check the interface name",
                ));
            }
            let target_cat = &self.raw_catalogs[&target_crate];
            if let Some(&is_pub) = target_cat.ifaces.get(sym) {
                if !is_pub {
                    return Err(self.vis_denied(&target_crate, sym, span));
                }
                return Ok(self.exports[&target_crate].pub_ifaces[sym].clone());
            }
            return Err(span_error(
                PkgErrorCode::UnresolvedSymbol,
                format!("interface '{}' not found in crate '{}'", sym, target_crate),
                &self.spec.name,
                span,
                self.source_map,
                &format!("check interface declarations in crate '{}'", target_crate),
            ));
        }

        if self.local.ifaces.contains_key(raw_name) {
            return Ok(mangle(&self.spec.ident, raw_name));
        }
        if let Some(entries) = self.scope.explicit.get(raw_name) {
            if let Some((dep_crate, orig_sym, _)) =
                entries.iter().find(|(_, _, k)| *k == RawSymKind::Iface)
            {
                if dep_crate == &self.spec.name {
                    return Ok(mangle(&self.spec.ident, orig_sym));
                }
                return Ok(self.exports[dep_crate].pub_ifaces[orig_sym].clone());
            }
        }
        if let Some(cands) = self.scope.wildcard.get(raw_name) {
            let iface_cands: Vec<_> = cands
                .iter()
                .filter(|(_, _, k)| *k == RawSymKind::Iface)
                .collect();
            if iface_cands.len() == 1 {
                let (dep_crate, orig_sym, _) = iface_cands[0];
                return Ok(self.exports[dep_crate].pub_ifaces[orig_sym].clone());
            }
        }
        if let Some(dep_crate) = self.find_private_in_wildcards(raw_name, |cat| {
            cat.ifaces.get(raw_name).copied()
        }) {
            return Err(self.vis_denied(&dep_crate, raw_name, span));
        }
        if let Some((owner_crate, orig_name, is_pub, RawSymKind::Iface)) =
            self.type_vis.get(raw_name)
        {
            if owner_crate != &self.spec.name {
                self.verify_mangled_crate_access(owner_crate, orig_name, *is_pub, span)?;
                return Err(span_error(
                    PkgErrorCode::VisibilityDenied,
                    format!(
                        "cannot reference internal mangled interface '{}' directly",
                        raw_name
                    ),
                    &self.spec.name,
                    span,
                    self.source_map,
                    &format!(
                        "use '{}::{}' or `use {}::{};` instead",
                        self.graph.crates[owner_crate].ident,
                        orig_name,
                        self.graph.crates[owner_crate].ident,
                        orig_name
                    ),
                ));
            }
        }
        Err(span_error(
            PkgErrorCode::UnresolvedSymbol,
            format!("unknown interface '{}'", raw_name),
            &self.spec.name,
            span,
            self.source_map,
            "declare the interface in this crate or import it with `use dep::Iface;`",
        ))
    }

    fn resolve_type_bounds(
        &self,
        bounds: &mut [(String, Vec<TypeBound>)],
        span: Span,
        owner_is_pub: bool,
        owner_name: &str,
        owner_kind: &str,
    ) -> Result<(), PkgError> {
        for (_, bs) in bounds {
            for b in bs {
                if b.iface != "Copy" {
                    b.iface = self.resolve_iface_name(&b.iface, b.span)?;
                    if owner_is_pub {
                        if let Some((owner_crate, orig_name, is_pub, RawSymKind::Iface)) =
                            self.type_vis.get(&b.iface)
                        {
                            if owner_crate == &self.spec.name && !*is_pub {
                                return Err(span_error(
                                    PkgErrorCode::PrivateInPublic,
                                    format!(
                                        "private interface '{}' cannot appear in public {} '{}'",
                                        orig_name, owner_kind, owner_name
                                    ),
                                    &self.spec.name,
                                    b.span,
                                    self.source_map,
                                    &format!("mark `pub iface {}`", orig_name),
                                ));
                            }
                        }
                    }
                }
                for a in &mut b.args {
                    self.resolve_type(a, span)?;
                    if owner_is_pub {
                        check_type_visibility_for_pub(
                            a,
                            owner_name,
                            owner_kind,
                            span,
                            self.spec,
                            self.type_vis,
                            self.source_map,
                        )?;
                    }
                }
            }
        }
        Ok(())
    }

    fn resolve_resource_name(
        &self,
        raw_name: &str,
        span: Span,
    ) -> Result<(String, BTreeSet<String>), PkgError> {
        if let Some((crate_part, sym)) = raw_name.split_once("::") {
            let target_crate = self.resolve_target_crate(crate_part, span)?;
            if target_crate == self.spec.name {
                if let Some((_, states)) = self.local.resources.get(sym) {
                    return Ok((mangle(&self.spec.ident, sym), states.clone()));
                }
                return Err(span_error(
                    PkgErrorCode::UnresolvedSymbol,
                    format!("unknown resource '{}' in crate '{}'", sym, self.spec.name),
                    &self.spec.name,
                    span,
                    self.source_map,
                    "check the resource name",
                ));
            }
            let target_cat = &self.raw_catalogs[&target_crate];
            if let Some(&is_pub) = target_cat.resources.get(sym) {
                if !is_pub {
                    return Err(self.vis_denied(&target_crate, sym, span));
                }
                let (mangled, states) = &self.exports[&target_crate].pub_resources[sym];
                return Ok((mangled.clone(), states.clone()));
            }
            return Err(span_error(
                PkgErrorCode::UnresolvedSymbol,
                format!("resource '{}' not found in crate '{}'", sym, target_crate),
                &self.spec.name,
                span,
                self.source_map,
                &format!("check resource declarations in crate '{}'", target_crate),
            ));
        }

        if let Some((_, states)) = self.local.resources.get(raw_name) {
            return Ok((mangle(&self.spec.ident, raw_name), states.clone()));
        }
        if let Some(entries) = self.scope.explicit.get(raw_name) {
            if let Some((dep_crate, orig_sym, _)) =
                entries.iter().find(|(_, _, k)| *k == RawSymKind::Resource)
            {
                if dep_crate == &self.spec.name {
                    let (_, states) = &self.local.resources[orig_sym];
                    return Ok((mangle(&self.spec.ident, orig_sym), states.clone()));
                }
                let (mangled, states) = &self.exports[dep_crate].pub_resources[orig_sym];
                return Ok((mangled.clone(), states.clone()));
            }
        }
        if let Some(cands) = self.scope.wildcard.get(raw_name) {
            let res_cands: Vec<_> = cands
                .iter()
                .filter(|(_, _, k)| *k == RawSymKind::Resource)
                .collect();
            if res_cands.len() == 1 {
                let (dep_crate, orig_sym, _) = res_cands[0];
                let (mangled, states) = &self.exports[dep_crate].pub_resources[orig_sym];
                return Ok((mangled.clone(), states.clone()));
            }
        }
        if let Some(dep_crate) = self.find_private_in_wildcards(raw_name, |cat| {
            cat.resources.get(raw_name).copied()
        }) {
            return Err(self.vis_denied(&dep_crate, raw_name, span));
        }

        // Anti-spoofing: reject direct references to mangled cross-crate resource names.
        if let Some((owner_crate, orig_name, is_pub, _)) = self.type_vis.get(raw_name) {
            if owner_crate != &self.spec.name {
                self.verify_mangled_crate_access(owner_crate, orig_name, *is_pub, span)?;
                return Err(span_error(
                    PkgErrorCode::VisibilityDenied,
                    format!(
                        "cannot reference internal mangled resource '{}' directly",
                        raw_name
                    ),
                    &self.spec.name,
                    span,
                    self.source_map,
                    &format!(
                        "use '{}::{}' or `use {}::{};` instead",
                        self.graph.crates[owner_crate].ident,
                        orig_name,
                        self.graph.crates[owner_crate].ident,
                        orig_name
                    ),
                ));
            }
        }

        Err(span_error(
            PkgErrorCode::UnresolvedSymbol,
            format!("unknown resource '{}'", raw_name),
            &self.spec.name,
            span,
            self.source_map,
            "declare the resource locally or import it via `use dep_crate::Resource;`",
        ))
    }

    fn resolve_const_name(&self, raw_name: &str, span: Span) -> Result<String, PkgError> {
        if let Some((crate_part, sym)) = raw_name.split_once("::") {
            let target_crate = self.resolve_target_crate(crate_part, span)?;
            if target_crate == self.spec.name {
                if self.local.consts.contains_key(sym) {
                    return Ok(mangle(&self.spec.ident, sym));
                }
                return Err(span_error(
                    PkgErrorCode::UnresolvedSymbol,
                    format!("unknown const '{}' in crate '{}'", sym, self.spec.name),
                    &self.spec.name,
                    span,
                    self.source_map,
                    "check the const name",
                ));
            }
            let target_cat = &self.raw_catalogs[&target_crate];
            if let Some(&is_pub) = target_cat.consts.get(sym) {
                if !is_pub {
                    return Err(self.vis_denied(&target_crate, sym, span));
                }
                return Ok(self.exports[&target_crate].pub_consts[sym].clone());
            }
            return Err(span_error(
                PkgErrorCode::UnresolvedSymbol,
                format!("const '{}' not found in crate '{}'", sym, target_crate),
                &self.spec.name,
                span,
                self.source_map,
                &format!("check const declarations in crate '{}'", target_crate),
            ));
        }

        if self.local.consts.contains_key(raw_name) {
            return Ok(mangle(&self.spec.ident, raw_name));
        }
        if let Some(entries) = self.scope.explicit.get(raw_name) {
            if let Some((dep_crate, orig_sym, _)) =
                entries.iter().find(|(_, _, k)| *k == RawSymKind::Const)
            {
                if dep_crate == &self.spec.name {
                    return Ok(mangle(&self.spec.ident, orig_sym));
                }
                return Ok(self.exports[dep_crate].pub_consts[orig_sym].clone());
            }
        }
        if let Some(cands) = self.scope.wildcard.get(raw_name) {
            let const_cands: Vec<_> = cands
                .iter()
                .filter(|(_, _, k)| *k == RawSymKind::Const)
                .collect();
            if const_cands.len() == 1 {
                let (dep_crate, orig_sym, _) = const_cands[0];
                return Ok(self.exports[dep_crate].pub_consts[orig_sym].clone());
            }
        }
        if let Some(dep_crate) = self.find_private_in_wildcards(raw_name, |cat| {
            cat.consts.get(raw_name).copied()
        }) {
            return Err(self.vis_denied(&dep_crate, raw_name, span));
        }

        // Anti-spoofing: reject direct references to mangled cross-crate constants.
        if let Some((owner_crate, orig_name, is_pub)) = self.const_vis.get(raw_name) {
            if owner_crate != &self.spec.name {
                self.verify_mangled_crate_access(owner_crate, orig_name, *is_pub, span)?;
                return Err(span_error(
                    PkgErrorCode::VisibilityDenied,
                    format!(
                        "cannot reference internal mangled constant '{}' directly",
                        raw_name
                    ),
                    &self.spec.name,
                    span,
                    self.source_map,
                    &format!(
                        "use '{}::{}' or `use {}::{};` instead",
                        self.graph.crates[owner_crate].ident,
                        orig_name,
                        self.graph.crates[owner_crate].ident,
                        orig_name
                    ),
                ));
            }
        }

        Err(span_error(
            PkgErrorCode::UnresolvedSymbol,
            format!("unknown const '{}'", raw_name),
            &self.spec.name,
            span,
            self.source_map,
            "import the const via `use dep_crate::CONST_NAME;` or declare it locally",
        ))
    }

    fn eval_const_len(
        &self,
        mangled_const: &str,
        display_name: &str,
        span: Span,
    ) -> Result<usize, PkgError> {
        let Some(&val) = self.const_values.get(mangled_const) else {
            return Err(span_error(
                PkgErrorCode::ConstEval,
                format!("constant '{}' is not a compile-time integer", display_name),
                &self.spec.name,
                span,
                self.source_map,
                "array length constants must evaluate to a non-negative `i64` integer",
            ));
        };
        if val < 0 {
            return Err(span_error(
                PkgErrorCode::ConstEval,
                format!(
                    "negative array length constant '{}' = {}",
                    display_name, val
                ),
                &self.spec.name,
                span,
                self.source_map,
                "array length constants must be >= 0",
            ));
        }
        usize::try_from(val).map_err(|_| {
            span_error(
                PkgErrorCode::ConstEval,
                format!(
                    "array length constant '{}' = {} overflows usize",
                    display_name, val
                ),
                &self.spec.name,
                span,
                self.source_map,
                "use a smaller non-negative constant",
            )
        })
    }

    fn resolve_stmts(
        &self,
        stmts: &mut [Stmt],
        bound_locals: &mut BTreeSet<String>,
    ) -> Result<(), PkgError> {
        for stmt in stmts {
            let span = stmt.span;
            match &mut stmt.kind {
                StmtKind::Let {
                    name,
                    ty,
                    refinement,
                    value,
                    ..
                } => {
                    self.resolve_type(ty, span)?;
                    self.resolve_expr(value, bound_locals)?;
                    if let Some(ref mut r) = refinement {
                        let mut rl = bound_locals.clone();
                        rl.insert(name.clone());
                        rl.insert("v".to_string());
                        self.resolve_refinement_expr(r, &rl)?;
                    }
                    bound_locals.insert(name.clone());
                }
                StmtKind::LetMatch {
                    name,
                    ty,
                    refinement,
                    scrutinee,
                    arms,
                    ..
                } => {
                    self.resolve_type(ty, span)?;
                    self.resolve_expr(scrutinee, bound_locals)?;
                    for arm in arms {
                        if let Some(ref mut pat) = arm.pattern {
                            self.resolve_expr(pat, bound_locals)?;
                        }
                        let mut arm_locals = bound_locals.clone();
                        if let Some(ref bind) = arm.binding {
                            arm_locals.insert(bind.clone());
                        }
                        self.resolve_stmts(&mut arm.body, &mut arm_locals)?;
                    }
                    if let Some(ref mut r) = refinement {
                        let mut rl = bound_locals.clone();
                        rl.insert(name.clone());
                        rl.insert("v".to_string());
                        self.resolve_refinement_expr(r, &rl)?;
                    }
                    bound_locals.insert(name.clone());
                }
                StmtKind::Assign { value, .. } | StmtKind::FieldAssign { value, .. } => {
                    self.resolve_expr(value, bound_locals)?;
                }
                StmtKind::IndexAssign { index, value, .. } => {
                    self.resolve_expr(index, bound_locals)?;
                    self.resolve_expr(value, bound_locals)?;
                }
                StmtKind::If {
                    cond,
                    then_body,
                    else_body,
                } => {
                    self.resolve_expr(cond, bound_locals)?;
                    let mut then_locals = bound_locals.clone();
                    self.resolve_stmts(then_body, &mut then_locals)?;
                    let mut else_locals = bound_locals.clone();
                    self.resolve_stmts(else_body, &mut else_locals)?;
                }
                StmtKind::Match { scrutinee, arms } => {
                    self.resolve_expr(scrutinee, bound_locals)?;
                    for arm in arms {
                        if let Some(ref mut pat) = arm.pattern {
                            self.resolve_expr(pat, bound_locals)?;
                        }
                        let mut arm_locals = bound_locals.clone();
                        if let Some(ref bind) = arm.binding {
                            arm_locals.insert(bind.clone());
                        }
                        self.resolve_stmts(&mut arm.body, &mut arm_locals)?;
                    }
                }
                StmtKind::While {
                    cond,
                    invariants,
                    decreases,
                    body,
                } => {
                    self.resolve_expr(cond, bound_locals)?;
                    for inv in invariants {
                        self.resolve_expr(inv, bound_locals)?;
                    }
                    if let Some(ref mut dec) = decreases {
                        self.resolve_expr(dec, bound_locals)?;
                    }
                    let mut body_locals = bound_locals.clone();
                    self.resolve_stmts(body, &mut body_locals)?;
                }
                StmtKind::Return(e) | StmtKind::Expr(e) => {
                    self.resolve_expr(e, bound_locals)?;
                }
                StmtKind::Break | StmtKind::Transition { .. } | StmtKind::Consume { .. } => {}
            }
        }
        Ok(())
    }

    fn resolve_expr(
        &self,
        expr: &mut Expr,
        bound_locals: &BTreeSet<String>,
    ) -> Result<(), PkgError> {
        self.resolve_expr_inner(expr, bound_locals, false)
    }

    fn resolve_refinement_expr(
        &self,
        expr: &mut Expr,
        bound_locals: &BTreeSet<String>,
    ) -> Result<(), PkgError> {
        self.resolve_expr_inner(expr, bound_locals, true)
    }

    fn resolve_expr_inner(
        &self,
        expr: &mut Expr,
        bound_locals: &BTreeSet<String>,
        allow_expanded_mangled: bool,
    ) -> Result<(), PkgError> {
        let span = expr.span;
        match &mut expr.kind {
            ExprKind::Int(_)
            | ExprKind::Float(_)
            | ExprKind::Bool(_)
            | ExprKind::Str(_)
            | ExprKind::Unit => Ok(()),
            ExprKind::Cast(x, ty) => {
                self.resolve_type(ty, span)?;
                self.resolve_expr_inner(x, bound_locals, allow_expanded_mangled)
            }
            ExprKind::Var(name) => {
                if bound_locals.contains(name.as_str()) {
                    return Ok(());
                }
                if self.local.consts.contains_key(name.as_str()) {
                    *name = mangle(&self.spec.ident, name);
                    return Ok(());
                }
                if let Some(entries) = self.scope.explicit.get(name.as_str()) {
                    if let Some((dep_crate, orig_sym, _)) =
                        entries.iter().find(|(_, _, k)| *k == RawSymKind::Const)
                    {
                        *name = if dep_crate == &self.spec.name {
                            mangle(&self.spec.ident, orig_sym)
                        } else {
                            self.exports[dep_crate].pub_consts[orig_sym].clone()
                        };
                        return Ok(());
                    }
                }
                if let Some(cands) = self.scope.wildcard.get(name.as_str()) {
                    let const_cands: Vec<_> = cands
                        .iter()
                        .filter(|(_, _, k)| *k == RawSymKind::Const)
                        .collect();
                    if const_cands.len() == 1 {
                        let (dep_crate, orig_sym, _) = const_cands[0];
                        *name = self.exports[dep_crate].pub_consts[orig_sym].clone();
                        return Ok(());
                    }
                    if const_cands.len() > 1 {
                        return Err(span_error(
                            PkgErrorCode::DuplicateSymbol,
                            format!("ambiguous wildcard-imported constant '{}'", name),
                            &self.spec.name,
                            span,
                            self.source_map,
                            "qualify the constant as `crate_name::CONST_NAME`",
                        ));
                    }
                }
                if let Some(dep_crate) = self.find_private_in_wildcards(name, |cat| {
                    cat.consts.get(name.as_str()).copied()
                }) {
                    return Err(self.vis_denied(&dep_crate, name, span));
                }
                // Anti-spoofing & crate isolation: NEVER allow accessing a mangled constant from
                // another crate that is private or not in `spec.deps` (and reject direct mangled
                // spoofing outside expanded `pub type` refinements).
                if let Some((owner_crate, orig_name, is_pub)) = self.const_vis.get(name.as_str()) {
                    if owner_crate != &self.spec.name {
                        self.verify_mangled_crate_access(owner_crate, orig_name, *is_pub, span)?;
                        if !allow_expanded_mangled {
                            return Err(span_error(
                                PkgErrorCode::VisibilityDenied,
                                format!(
                                    "cannot reference internal mangled constant '{}' directly",
                                    name
                                ),
                                &self.spec.name,
                                span,
                                self.source_map,
                                &format!(
                                    "use '{}::{}' or `use {}::{};` instead",
                                    self.graph.crates[owner_crate].ident,
                                    orig_name,
                                    self.graph.crates[owner_crate].ident,
                                    orig_name
                                ),
                            ));
                        }
                    }
                }
                Ok(())
            }
            ExprKind::BinOp(_, _, _) => {
                let mut stack: Vec<&mut Expr> = vec![expr];
                while let Some(cur) = stack.pop() {
                    if matches!(&cur.kind, ExprKind::BinOp(_, _, _)) {
                        if let ExprKind::BinOp(_, l, r) = &mut cur.kind {
                            stack.push(r.as_mut());
                            stack.push(l.as_mut());
                        }
                    } else {
                        self.resolve_expr_inner(cur, bound_locals, allow_expanded_mangled)?;
                    }
                }
                Ok(())
            }
            ExprKind::UnOp(_, x) | ExprKind::FieldAccess(x, _) => {
                self.resolve_expr_inner(x, bound_locals, allow_expanded_mangled)
            }
            ExprKind::Call {
                callee,
                args,
                type_args,
            } => {
                for t in type_args {
                    self.resolve_type(t, span)?;
                }
                let mut skip = 0;
                if callee == "thread.spawn" {
                    if let Some(first) = args.first_mut() {
                        if let Some(mut name) = spawn_target_name(first) {
                            self.resolve_callee(&mut name, first.span, allow_expanded_mangled)?;
                            first.kind = ExprKind::Var(name);
                            skip = 1;
                        }
                    }
                }
                for a in args.iter_mut().skip(skip) {
                    self.resolve_expr_inner(a, bound_locals, allow_expanded_mangled)?;
                }
                if word_hash::is_builtin_callee(callee) {
                    return Ok(());
                }
                self.resolve_callee(callee, span, allow_expanded_mangled)
            }
            ExprKind::ArrayLit(elems) => {
                for e in elems {
                    self.resolve_expr_inner(e, bound_locals, allow_expanded_mangled)?;
                }
                Ok(())
            }
            ExprKind::ArrayRepeat(val, _) => {
                self.resolve_expr_inner(val, bound_locals, allow_expanded_mangled)
            }
            ExprKind::ArrayRepeatConst(val, const_name) => {
                self.resolve_expr_inner(val, bound_locals, allow_expanded_mangled)?;
                let mangled_const = self.resolve_const_name(const_name, span)?;
                let len = self.eval_const_len(&mangled_const, const_name, span)?;
                let resolved_val = val.clone();
                expr.kind = ExprKind::ArrayRepeat(resolved_val, len);
                Ok(())
            }
            ExprKind::Index(arr, idx) => {
                self.resolve_expr_inner(arr, bound_locals, allow_expanded_mangled)?;
                self.resolve_expr_inner(idx, bound_locals, allow_expanded_mangled)
            }
            ExprKind::StructLit {
                name,
                fields,
                type_args,
            } => {
                for t in type_args {
                    self.resolve_type(t, span)?;
                }
                for (_, v) in fields {
                    self.resolve_expr_inner(v, bound_locals, allow_expanded_mangled)?;
                }
                if allow_expanded_mangled && !self.local.has_type_name(name.as_str()) {
                    if let Some((owner_crate, orig_name, is_pub, RawSymKind::Struct)) =
                        self.type_vis.get(name.as_str())
                    {
                        self.verify_mangled_crate_access(owner_crate, orig_name, *is_pub, span)?;
                        return Ok(());
                    }
                }
                let resolved_ty = self.resolve_type_name(name, span)?;
                match resolved_ty {
                    Type::Struct(mangled) => {
                        if let Some((owner_crate, orig_name, is_pub, _)) =
                            self.type_vis.get(&mangled)
                        {
                            self.verify_mangled_crate_access(owner_crate, orig_name, *is_pub, span)?;
                        }
                        *name = mangled;
                        Ok(())
                    }
                    _ => Err(span_error(
                        PkgErrorCode::UnresolvedSymbol,
                        format!("'{}' is not a struct", name),
                        &self.spec.name,
                        span,
                        self.source_map,
                        "struct literal must refer to a struct type",
                    )),
                }
            }
            ExprKind::EnumVariant {
                enum_name,
                variant,
                payload,
                type_args,
            } => {
                for t in type_args.iter_mut() {
                    self.resolve_type(t, span)?;
                }
                if let Some(p) = payload {
                    self.resolve_expr_inner(p, bound_locals, allow_expanded_mangled)?;
                }
                if enum_name.is_empty() {
                    return Ok(());
                }
                self.reject_ambiguous_path_head(enum_name, variant, span)?;
                // Case 1: 3-segment path `crate_ident::EnumName::Variant`
                if let Some((crate_part, orig_enum)) = enum_name.split_once("::") {
                    let target_crate = self.resolve_target_crate(crate_part, span)?;
                    if target_crate == self.spec.name {
                        let Some((_, variants)) = self.local.enums.get(orig_enum) else {
                            return Err(span_error(
                                PkgErrorCode::UnresolvedSymbol,
                                format!("enum '{}' not found in crate '{}'", orig_enum, self.spec.name),
                                &self.spec.name,
                                span,
                                self.source_map,
                                "check the enum name",
                            ));
                        };
                        if !variants.contains(variant.as_str()) {
                            return Err(span_error(
                                PkgErrorCode::UnresolvedSymbol,
                                format!("enum '{}' has no variant '{}'", orig_enum, variant),
                                &self.spec.name,
                                span,
                                self.source_map,
                                "check the enum variant spelling",
                            ));
                        }
                        *enum_name = mangle(&self.spec.ident, orig_enum);
                        return Ok(());
                    }
                    let target_cat = &self.raw_catalogs[&target_crate];
                    if let Some(&is_pub) = target_cat.enums.get(orig_enum) {
                        if !is_pub {
                            return Err(self.vis_denied(&target_crate, orig_enum, span));
                        }
                        let (mangled, variants) = &self.exports[&target_crate].pub_enums[orig_enum];
                        if !variants.contains(variant.as_str()) {
                            return Err(span_error(
                                PkgErrorCode::UnresolvedSymbol,
                                format!(
                                    "enum '{}::{}' has no variant '{}'",
                                    crate_part, orig_enum, variant
                                ),
                                &self.spec.name,
                                span,
                                self.source_map,
                                "check the enum variant spelling",
                            ));
                        }
                        *enum_name = mangled.clone();
                        return Ok(());
                    }
                    return Err(span_error(
                        PkgErrorCode::UnresolvedSymbol,
                        format!("enum '{}' not found in crate '{}'", orig_enum, target_crate),
                        &self.spec.name,
                        span,
                        self.source_map,
                        &format!("check public enums in crate '{}'", target_crate),
                    ));
                }

                // Built-in OS handle Result enums (`FileResult`, `TcpListenerResult`, `TcpStreamResult`)
                if is_builtin_os_result_enum(enum_name.as_str()) {
                    if variant != "Ok" && variant != "Err" {
                        return Err(span_error(
                            PkgErrorCode::UnresolvedSymbol,
                            format!("built-in enum '{}' has no variant '{}'", enum_name, variant),
                            &self.spec.name,
                            span,
                            self.source_map,
                            "use `Ok` or `Err`",
                        ));
                    }
                    return Ok(());
                }

                // Case 2a: Local enum `EnumName::Variant`
                if let Some((_, variants)) = self.local.enums.get(enum_name.as_str()) {
                    if !variants.contains(variant.as_str()) {
                        return Err(span_error(
                            PkgErrorCode::UnresolvedSymbol,
                            format!("enum '{}' has no variant '{}'", enum_name, variant),
                            &self.spec.name,
                            span,
                            self.source_map,
                            "check the enum variant spelling",
                        ));
                    }
                    *enum_name = mangle(&self.spec.ident, enum_name);
                    return Ok(());
                }

                if let Some(entries) = self.scope.explicit.get(enum_name.as_str()) {
                    if let Some((dep_crate, orig_enum, _)) =
                        entries.iter().find(|(_, _, k)| *k == RawSymKind::Enum)
                    {
                        if dep_crate == &self.spec.name {
                            let (_, variants) = &self.local.enums[orig_enum];
                            if !variants.contains(variant.as_str()) {
                                return Err(span_error(
                                    PkgErrorCode::UnresolvedSymbol,
                                    format!("enum '{}' has no variant '{}'", orig_enum, variant),
                                    &self.spec.name,
                                    span,
                                    self.source_map,
                                    "check the enum variant spelling",
                                ));
                            }
                            *enum_name = mangle(&self.spec.ident, orig_enum);
                            return Ok(());
                        }
                        let (mangled, variants) = &self.exports[dep_crate].pub_enums[orig_enum];
                        if !variants.contains(variant.as_str()) {
                            return Err(span_error(
                                PkgErrorCode::UnresolvedSymbol,
                                format!("enum '{}' has no variant '{}'", orig_enum, variant),
                                &self.spec.name,
                                span,
                                self.source_map,
                                "check the enum variant spelling",
                            ));
                        }
                        *enum_name = mangled.clone();
                        return Ok(());
                    }
                }
                if let Some(cands) = self.scope.wildcard.get(enum_name.as_str()) {
                    let enum_cands: Vec<_> = cands
                        .iter()
                        .filter(|(_, _, k)| *k == RawSymKind::Enum)
                        .collect();
                    if enum_cands.len() == 1 {
                        let (dep_crate, orig_enum, _) = enum_cands[0];
                        let (mangled, variants) = &self.exports[dep_crate].pub_enums[orig_enum];
                        if !variants.contains(variant.as_str()) {
                            return Err(span_error(
                                PkgErrorCode::UnresolvedSymbol,
                                format!("enum '{}' has no variant '{}'", orig_enum, variant),
                                &self.spec.name,
                                span,
                                self.source_map,
                                "check the enum variant spelling",
                            ));
                        }
                        *enum_name = mangled.clone();
                        return Ok(());
                    }
                }

                // Case 2c: Qualified cross-crate constant `crate_ident::CONST_NAME`
                // (`word-ast` parses two-segment `a::b` without `(` as `EnumVariant { enum_name: "a", variant: "b", payload: None }`).
                let norm_head = normalize_crate_ident(enum_name);
                if payload.is_none()
                    && type_args.is_empty()
                    && (norm_head == self.spec.ident
                        || self.graph.resolve_crate_name(enum_name).is_some())
                {
                    let target_crate = self.resolve_target_crate(enum_name, span)?;
                    if target_crate == self.spec.name {
                        if self.local.consts.contains_key(variant.as_str()) {
                            let mangled = mangle(&self.spec.ident, variant);
                            expr.kind = ExprKind::Var(mangled);
                            return Ok(());
                        }
                        return Err(span_error(
                            PkgErrorCode::UnresolvedSymbol,
                            format!("const '{}' not found in crate '{}'", variant, self.spec.name),
                            &self.spec.name,
                            span,
                            self.source_map,
                            "check the constant name",
                        ));
                    }
                    let target_cat = &self.raw_catalogs[&target_crate];
                    if let Some(&is_pub) = target_cat.consts.get(variant.as_str()) {
                        if !is_pub {
                            return Err(self.vis_denied(&target_crate, variant, span));
                        }
                        let mangled = self.exports[&target_crate].pub_consts[variant.as_str()].clone();
                        expr.kind = ExprKind::Var(mangled);
                        return Ok(());
                    }
                    return Err(span_error(
                        PkgErrorCode::UnresolvedSymbol,
                        format!("const '{}' not found in crate '{}'", variant, target_crate),
                        &self.spec.name,
                        span,
                        self.source_map,
                        &format!("check public constants in crate '{}'", target_crate),
                    ));
                }

                // Private enum in wildcard-imported dep?
                if let Some(dep_crate) = self.find_private_in_wildcards(enum_name, |cat| {
                    cat.enums.get(enum_name.as_str()).copied()
                }) {
                    return Err(self.vis_denied(&dep_crate, enum_name, span));
                }

                // Anti-spoofing & expanded `pub type` refinement handling for mangled enum names.
                if let Some((owner_crate, orig_enum, is_pub, RawSymKind::Enum)) =
                    self.type_vis.get(enum_name.as_str())
                {
                    self.verify_mangled_crate_access(owner_crate, orig_enum, *is_pub, span)?;
                    if !allow_expanded_mangled && owner_crate != &self.spec.name {
                        return Err(span_error(
                            PkgErrorCode::VisibilityDenied,
                            format!(
                                "cannot reference internal mangled enum '{}' directly",
                                enum_name
                            ),
                            &self.spec.name,
                            span,
                            self.source_map,
                            &format!(
                                "use '{}::{}::{}' or `use {}::{};` instead",
                                self.graph.crates[owner_crate].ident,
                                orig_enum,
                                variant,
                                self.graph.crates[owner_crate].ident,
                                orig_enum
                            ),
                        ));
                    }
                    let variants_opt = if owner_crate == &self.spec.name {
                        self.local.enums.get(orig_enum.as_str()).map(|(_, v)| v)
                    } else {
                        self.exports
                            .get(owner_crate.as_str())
                            .and_then(|exp| exp.pub_enums.get(orig_enum.as_str()))
                            .map(|(_, v)| v)
                    };
                    if let Some(variants) = variants_opt {
                        if !variants.contains(variant.as_str()) {
                            return Err(span_error(
                                PkgErrorCode::UnresolvedSymbol,
                                format!("enum '{}' has no variant '{}'", orig_enum, variant),
                                &self.spec.name,
                                span,
                                self.source_map,
                                "check the enum variant spelling",
                            ));
                        }
                        return Ok(());
                    }
                }

                Err(span_error(
                    PkgErrorCode::UnresolvedSymbol,
                    format!("unresolved enum or crate path '{}::{}'", enum_name, variant),
                    &self.spec.name,
                    span,
                    self.source_map,
                    "declare the enum locally, import it via `use`, or add the crate to `deps`",
                ))
            }
            ExprKind::NewResource { name, state } => {
                let (mangled, states) = self.resolve_resource_name(name, span)?;
                if !states.contains(state.as_str()) {
                    return Err(span_error(
                        PkgErrorCode::UnresolvedSymbol,
                        format!("unknown state '{}' for resource '{}'", state, name),
                        &self.spec.name,
                        span,
                        self.source_map,
                        &format!(
                            "valid states: {}",
                            states.iter().cloned().collect::<Vec<_>>().join(", ")
                        ),
                    ));
                }
                *name = mangled;
                Ok(())
            }
            ExprKind::MethodCall {
                receiver,
                args,
                type_args,
                ..
            } => {
                self.resolve_expr_inner(receiver, bound_locals, allow_expanded_mangled)?;
                for t in type_args {
                    self.resolve_type(t, span)?;
                }
                for a in args {
                    self.resolve_expr_inner(a, bound_locals, allow_expanded_mangled)?;
                }
                Ok(())
            }
            ExprKind::Try(x) => self.resolve_expr_inner(x, bound_locals, allow_expanded_mangled),
            ExprKind::IfExpr {
                cond,
                then_body,
                else_body,
            } => {
                self.resolve_expr_inner(cond, bound_locals, allow_expanded_mangled)?;
                let mut then_locals = bound_locals.clone();
                self.resolve_stmts(then_body, &mut then_locals)?;
                let mut else_locals = bound_locals.clone();
                self.resolve_stmts(else_body, &mut else_locals)
            }
            ExprKind::MatchExpr { scrutinee, arms } => {
                self.resolve_expr_inner(scrutinee, bound_locals, allow_expanded_mangled)?;
                for arm in arms {
                    if let Some(ref mut pat) = arm.pattern {
                        self.resolve_expr_inner(pat, bound_locals, allow_expanded_mangled)?;
                    }
                    let mut arm_locals = bound_locals.clone();
                    if let Some(ref bind) = arm.binding {
                        arm_locals.insert(bind.clone());
                    }
                    self.resolve_stmts(&mut arm.body, &mut arm_locals)?;
                }
                Ok(())
            }
        }
    }

    fn resolve_callee(
        &self,
        callee: &mut String,
        span: Span,
        allow_expanded_mangled: bool,
    ) -> Result<(), PkgError> {
        if let Some((type_part, method_name)) = callee.rsplit_once("::") {
            if self.active_tps.iter().any(|tp| tp == type_part) {
                return Ok(());
            }
            self.reject_ambiguous_path_head(type_part, method_name, span)?;
            if let Ok(Type::Struct(mangled_ty) | Type::Enum(mangled_ty)) =
                self.resolve_type_name(type_part, span)
            {
                if type_part.contains("::") || self.resolve_target_crate(type_part, span).is_err() {
                    *callee = format!("{}::{}", mangled_ty, method_name);
                    return Ok(());
                }
            }
        }
        if let Some((crate_part, fn_name)) = callee.split_once("::") {
                    if fn_name.contains("::") {
                        return Err(span_error(
                            PkgErrorCode::UnresolvedSymbol,
                            format!("invalid qualified function path '{}'", callee),
                            &self.spec.name,
                            span,
                            self.source_map,
                            "use `crate_name::fn_name(...)`",
                        ));
                    }
                    let target_crate = self.resolve_target_crate(crate_part, span)?;
                    if target_crate == self.spec.name {
                        if self.local.fns.contains_key(fn_name) {
                            *callee = self.local.symbol_name(self.spec, fn_name);
                            return Ok(());
                        }
                        return Err(span_error(
                            PkgErrorCode::UnresolvedSymbol,
                            format!("unknown function '{}' in crate '{}'", fn_name, self.spec.name),
                            &self.spec.name,
                            span,
                            self.source_map,
                            "check the function name spelling",
                        ));
                    }
                    let target_cat = &self.raw_catalogs[&target_crate];
                    if let Some(&is_pub) = target_cat.fns.get(fn_name) {
                        if !is_pub {
                            return Err(self.vis_denied(&target_crate, fn_name, span));
                        }
                        if let Some(mangled) = self.exports[&target_crate].pub_fns.get(fn_name) {
                            *callee = mangled.clone();
                            return Ok(());
                        }
                        return Err(span_error(
                            PkgErrorCode::UnresolvedSymbol,
                            format!(
                                "function '{}' is not directly exported by crate '{}'",
                                fn_name, target_crate
                            ),
                            &self.spec.name,
                            span,
                            self.source_map,
                            "call interface/type methods using method syntax instead of internal mangled names",
                        ));
                    }
                    return Err(span_error(
                        PkgErrorCode::UnresolvedSymbol,
                        format!("function '{}' not found in crate '{}'", fn_name, target_crate),
                        &self.spec.name,
                        span,
                        self.source_map,
                        &format!("check public functions in crate '{}'", target_crate),
                    ));
                }

                // Unqualified call
                if self.local.fns.contains_key(callee.as_str()) {
                    *callee = self.local.symbol_name(self.spec, callee);
                    return Ok(());
                }
                if let Some(entries) = self.scope.explicit.get(callee.as_str()) {
                    if let Some((dep_crate, orig_sym, _)) =
                        entries.iter().find(|(_, _, k)| *k == RawSymKind::Fn)
                    {
                        *callee = if dep_crate == &self.spec.name {
                            self.local.symbol_name(self.spec, orig_sym)
                        } else if let Some(mangled) = self.exports[dep_crate].pub_fns.get(orig_sym) {
                            mangled.clone()
                        } else {
                            return Err(span_error(
                                PkgErrorCode::UnresolvedSymbol,
                                format!(
                                    "function '{}' is not exported by crate '{}'",
                                    orig_sym, dep_crate
                                ),
                                &self.spec.name,
                                span,
                                self.source_map,
                                "check the imported function name",
                            ));
                        };
                        return Ok(());
                    }
                }
                if let Some(cands) = self.scope.wildcard.get(callee.as_str()) {
                    let fn_cands: Vec<_> = cands
                        .iter()
                        .filter(|(_, _, k)| *k == RawSymKind::Fn)
                        .collect();
                    if fn_cands.len() == 1 {
                        let (dep_crate, orig_sym, _) = fn_cands[0];
                        if let Some(mangled) = self.exports[dep_crate].pub_fns.get(orig_sym) {
                            *callee = mangled.clone();
                            return Ok(());
                        }
                        return Err(span_error(
                            PkgErrorCode::UnresolvedSymbol,
                            format!(
                                "function '{}' is not exported by crate '{}'",
                                orig_sym, dep_crate
                            ),
                            &self.spec.name,
                            span,
                            self.source_map,
                            "check the imported function name",
                        ));
                    }
                    if fn_cands.len() > 1 {
                        return Err(span_error(
                            PkgErrorCode::DuplicateSymbol,
                            format!("ambiguous wildcard-imported function '{}'", callee),
                            &self.spec.name,
                            span,
                            self.source_map,
                            "qualify the call as `crate_name::fn_name(...)`",
                        ));
                    }
                }
                if let Some(dep_crate) = self.find_private_in_wildcards(callee, |cat| {
                    cat.fns.get(callee.as_str()).copied()
                }) {
                    return Err(self.vis_denied(&dep_crate, callee, span));
                }

                if let Some((owner_crate, orig_name, is_pub)) =
                    self.fn_vis.get(callee.as_str())
                {
                    if owner_crate != &self.spec.name {
                        self.verify_mangled_crate_access(owner_crate, orig_name, *is_pub, span)?;
                        if !allow_expanded_mangled {
                            return Err(span_error(
                                PkgErrorCode::VisibilityDenied,
                                format!(
                                    "cannot call internal mangled function '{}' directly",
                                    callee
                                ),
                                &self.spec.name,
                                span,
                                self.source_map,
                                &format!(
                                    "use '{}::{}' or `use {}::{};` instead",
                                    self.graph.crates[owner_crate].ident,
                                    orig_name,
                                    self.graph.crates[owner_crate].ident,
                                    orig_name
                                ),
                            ));
                        }
                        return Ok(());
                    } else if allow_expanded_mangled {
                        return Ok(());
                    }
                }

                Err(span_error(
                    PkgErrorCode::UnresolvedSymbol,
                    format!("unresolved function '{}'", callee),
                    &self.spec.name,
                    span,
                    self.source_map,
                    "define the function in this crate or import it with `use dep_crate::fn_name;`",
                ))
    }

    fn reject_ambiguous_path_head(
        &self,
        head: &str,
        item: &str,
        span: Span,
    ) -> Result<(), PkgError> {
        if head.contains("::") {
            return Ok(());
        }
        let Ok(crate_name) = self.resolve_target_crate(head, span) else {
            return Ok(());
        };
        let is_type = |k: &RawSymKind| {
            matches!(
                k,
                RawSymKind::Struct
                    | RawSymKind::Enum
                    | RawSymKind::Resource
                    | RawSymKind::TypeAlias
                    | RawSymKind::Iface
            )
        };
        let type_owner = if self.local.has_type_name(head) {
            Some(self.spec.name.clone())
        } else {
            self.scope
                .explicit
                .get(head)
                .into_iter()
                .chain(self.scope.wildcard.get(head))
                .flatten()
                .find(|(_, _, kind)| is_type(kind))
                .map(|(owner, _, _)| owner.clone())
        };
        let Some(type_owner) = type_owner else {
            return Ok(());
        };
        Err(span_error(
            PkgErrorCode::DuplicateSymbol,
            format!(
                "ambiguous path '{head}::{item}': '{head}' names both crate '{crate_name}' and type '{head}' from crate '{type_owner}'"
            ),
            &self.spec.name,
            span,
            self.source_map,
            "rename the local type, or import it under another name, so the path has one meaning",
        ))
    }

    fn resolve_target_crate(&self, raw_ident: &str, span: Span) -> Result<String, PkgError> {
        let norm = normalize_crate_ident(raw_ident);
        if norm == self.spec.ident {
            return Ok(self.spec.name.clone());
        }
        resolve_declared_dep_crate(self.spec, raw_ident, span, self.graph, self.source_map)
    }

    fn find_private_in_wildcards<F>(&self, _sym: &str, lookup: F) -> Option<String>
    where
        F: Fn(&RawCatalog) -> Option<bool>,
    {
        for wc_crate in &self.scope.wildcard_crates {
            if let Some(cat) = self.raw_catalogs.get(wc_crate) {
                if lookup(cat) == Some(false) {
                    return Some(wc_crate.clone());
                }
            }
        }
        None
    }

    fn vis_denied(&self, target_crate: &str, sym: &str, span: Span) -> PkgError {
        span_error(
            PkgErrorCode::VisibilityDenied,
            format!(
                "symbol '{}' in crate '{}' is private",
                sym, target_crate
            ),
            &self.spec.name,
            span,
            self.source_map,
            &format!("mark '{}' as `pub` in crate '{}'", sym, target_crate),
        )
    }
}

fn spawn_target_name(arg: &Expr) -> Option<String> {
    match &arg.kind {
        ExprKind::Var(name) => Some(name.clone()),
        ExprKind::EnumVariant {
            enum_name,
            variant,
            payload: None,
            ..
        } => Some(format!("{}::{}", enum_name, variant)),
        _ => None,
    }
}

fn single_file_graph(
    entry: &Path,
    target: &str,
    std_root: &Path,
) -> Result<WorkspaceGraph, PkgError> {
    check_target_name(target)?;
    let fail = |message: String| {
        PkgError::new(PkgErrorCode::InvalidEntry, message).with_file(entry.display().to_string())
    };
    let io = |e: std::io::Error| fail(format!("failed to read source file: {}", e));
    let mut path = entry.to_path_buf();
    if fs::symlink_metadata(&path).map_err(io)?.file_type().is_symlink() {
        path = fs::canonicalize(&path).map_err(io)?;
    }
    let file_name = path
        .file_name()
        .map(PathBuf::from)
        .ok_or_else(|| fail("entry is not a file".to_string()))?;
    let dir = match path.parent() {
        Some(p) if !p.as_os_str().is_empty() => p.to_path_buf(),
        _ => PathBuf::from("."),
    };

    let src = fs::read_to_string(&path).map_err(io)?;
    let path_str = path.display().to_string();
    let tokens = tokenize_with_file(&src, 0)
        .map_err(|e| syntax_error(&e, true, "root", &path_str))?;
    if let Some(tok) = tokens.iter().find(|t| t.kind == TokenKind::Import) {
        let mut err = fail(
            "`import \"...\"` is not supported in a single file that uses std crates".to_string(),
        )
        .with_crate("root")
        .with_hint("create a workspace with Word.toml and `use` the imported crate");
        err.line = Some(tok.span.line as usize);
        err.col = Some(tok.span.col as usize);
        return Err(err);
    }

    let mut catalog = RawCatalog::default();
    let uses = scan_top_level_symbols(&tokens, &mut catalog);
    let std_crates = std_crate_dirs(std_root)?;
    let mut dep_specs = BTreeMap::new();
    for u in &uses {
        let ident = normalize_crate_ident(&u.crate_name);
        if ident == "root" {
            continue;
        }
        let Some(name) = std_crates.get(&ident) else {
            return Err(PkgError::new(
                PkgErrorCode::DepMissing,
                format!("`use {}::...` does not name a std crate", u.crate_name),
            )
            .with_crate("root")
            .with_file(&path_str)
            .with_hint(format!("std crates are found under {}", std_root.display())));
        };
        dep_specs.insert(
            name.clone(),
            DepSpec {
                name: name.clone(),
                path: None,
            },
        );
    }

    let kind = if catalog.fns.contains_key("main") {
        CrateKind::Bin
    } else {
        CrateKind::Lib
    };
    let canon_dir = fs::canonicalize(&dir).map_err(io)?;
    let spec = CrateSpec {
        name: "root".to_string(),
        ident: "root".to_string(),
        root_dir: dir.clone(),
        manifest_path: path.clone(),
        kind,
        entry: Some(file_name),
        targets: None,
        allowed_effects: None,
        deps: BTreeSet::new(),
        dep_specs,
        sealed_effects: BTreeSet::new(),
        target_entries: BTreeMap::new(),
    };
    WorkspaceGraph::assemble(Assembly {
        root_dir: dir,
        manifest_path: path,
        canon_root: canon_dir.clone(),
        crates: BTreeMap::from([("root".to_string(), spec)]),
        ident_to_name: BTreeMap::from([("root".to_string(), "root".to_string())]),
        canon_dir_to_name: BTreeMap::new(),
        trusted_seals: BTreeSet::new(),
        std_root: Some(std_root.to_path_buf()),
        target: target.to_string(),
    })
}

fn resolve_declared_dep_crate(
    spec: &CrateSpec,
    raw_ident: &str,
    span: Span,
    graph: &WorkspaceGraph,
    source_map: &SourceMap,
) -> Result<String, PkgError> {
    let norm = normalize_crate_ident(raw_ident);
    for dep_name in &spec.deps {
        if graph.crates[dep_name].ident == norm {
            return Ok(dep_name.clone());
        }
    }

    let hint = if let Some(existing_crate) = graph.resolve_crate_name(raw_ident) {
        format!(
            "add \"{}\" to `deps` or `[dependencies]` in {}",
            existing_crate,
            spec.manifest_path.display()
        )
    } else {
        format!(
            "crate '{}' is not declared in {} and does not exist in workspace",
            raw_ident,
            spec.manifest_path.display()
        )
    };

    Err(span_error(
        PkgErrorCode::DepMissing,
        format!(
            "crate '{}' references '{}' which is not declared in its dependencies",
            spec.name, raw_ident
        ),
        &spec.name,
        span,
        source_map,
        &hint,
    ))
}

fn collect_const_expr_deps(expr: &Expr, out: &mut Vec<String>) {
    let mut stack = vec![expr];
    while let Some(cur) = stack.pop() {
        match &cur.kind {
            ExprKind::Var(name) => out.push(name.clone()),
            ExprKind::BinOp(_, l, r) => {
                stack.push(r);
                stack.push(l);
            }
            ExprKind::UnOp(_, inner) | ExprKind::Cast(inner, _) => stack.push(inner),
            _ => {}
        }
    }
}

fn eval_local_consts_iteratively(
    local_consts: &BTreeMap<String, (ConstDecl, usize)>,
    values: &mut BTreeMap<String, i64>,
    const_vis: &BTreeMap<String, (String, String, bool)>,
    spec: &CrateSpec,
    source_map: &SourceMap,
) -> Result<(), PkgError> {
    let mut state: BTreeMap<String, u8> = BTreeMap::new();
    let mut order: Vec<String> = Vec::with_capacity(local_consts.len());

    for (root_name, (root_decl, _)) in local_consts {
        if !root_decl.ty.is_integer() || values.contains_key(root_name) || state.contains_key(root_name) {
            continue;
        }
        let mut stack: Vec<(String, bool)> = vec![(root_name.clone(), false)];
        while let Some((name, expanded)) = stack.pop() {
            if expanded {
                if state.get(&name).copied() == Some(1) {
                    state.insert(name.clone(), 2);
                    order.push(name);
                }
                continue;
            }
            match state.get(&name).copied() {
                Some(2) => continue,
                Some(1) => {
                    let decl = &local_consts[&name].0;
                    return Err(span_error(
                        PkgErrorCode::ConstEval,
                        format!("cyclic constant definition involving '{}'", decl.name),
                        &spec.name,
                        decl.span,
                        source_map,
                        "break the circular constant reference",
                    ));
                }
                _ => {}
            }
            if values.contains_key(&name) {
                state.insert(name, 2);
                continue;
            }
            let Some((decl, _)) = local_consts.get(&name) else {
                continue;
            };
            state.insert(name.clone(), 1);
            stack.push((name.clone(), true));
            let mut deps = Vec::new();
            collect_const_expr_deps(&decl.value, &mut deps);
            for dep in deps.into_iter().rev() {
                if local_consts.contains_key(&dep) {
                    match state.get(&dep).copied() {
                        Some(2) => {}
                        Some(1) => {
                            let ddecl = &local_consts[&dep].0;
                            return Err(span_error(
                                PkgErrorCode::ConstEval,
                                format!("cyclic constant definition involving '{}'", ddecl.name),
                                &spec.name,
                                ddecl.span,
                                source_map,
                                "break the circular constant reference",
                            ));
                        }
                        _ => stack.push((dep, false)),
                    }
                }
            }
        }
    }

    for mangled_name in order {
        if values.contains_key(&mangled_name) {
            continue;
        }
        let (decl, _) = &local_consts[&mangled_name];
        let val = eval_const_expr_iter(&decl.value, values, const_vis, spec, source_map)?;
        if let Some((lo, hi)) = decl.ty.int_bounds() {
            if !(lo..=hi).contains(&i128::from(val)) {
                return Err(span_error(
                    PkgErrorCode::ConstEval,
                    format!(
                        "{} const '{}' value {} out of range {}..={}",
                        decl.ty.display(),
                        decl.name,
                        val,
                        lo,
                        hi
                    ),
                    &spec.name,
                    decl.span,
                    source_map,
                    "ensure the constant fits its declared type",
                ));
            }
        }
        values.insert(mangled_name, val);
    }
    Ok(())
}

fn eval_const_expr_iter(
    root: &Expr,
    values: &BTreeMap<String, i64>,
    const_vis: &BTreeMap<String, (String, String, bool)>,
    spec: &CrateSpec,
    source_map: &SourceMap,
) -> Result<i64, PkgError> {
    enum Work<'a> {
        Eval(&'a Expr),
        ApplyNeg(Span),
        ApplyCast(&'a Type, Span),
        ApplyBin(BinOp, Span),
    }

    let mut work = vec![Work::Eval(root)];
    let mut vals: Vec<i64> = Vec::new();

    while let Some(step) = work.pop() {
        match step {
            Work::Eval(expr) => match &expr.kind {
                ExprKind::Int(n) => vals.push(*n),
                ExprKind::Var(name) => {
                    if let Some((owner_crate, orig_name, is_pub)) = const_vis.get(name) {
                        if owner_crate != &spec.name {
                            if !spec.deps.contains(owner_crate) {
                                return Err(span_error(
                                    PkgErrorCode::DepMissing,
                                    format!(
                                        "crate '{}' references constant '{}' from '{}' which is not declared in its dependencies",
                                        spec.name, orig_name, owner_crate
                                    ),
                                    &spec.name,
                                    expr.span,
                                    source_map,
                                    &format!(
                                        "add \"{}\" to `deps` or `[dependencies]` in {}",
                                        owner_crate,
                                        spec.manifest_path.display()
                                    ),
                                ));
                            }
                            if !*is_pub {
                                return Err(span_error(
                                    PkgErrorCode::VisibilityDenied,
                                    format!(
                                        "symbol '{}' in crate '{}' is private",
                                        orig_name, owner_crate
                                    ),
                                    &spec.name,
                                    expr.span,
                                    source_map,
                                    &format!(
                                        "mark '{}' as `pub` in crate '{}'",
                                        orig_name, owner_crate
                                    ),
                                ));
                            }
                        }
                    }
                    if let Some(&v) = values.get(name) {
                        vals.push(v);
                    } else {
                        return Err(span_error(
                            PkgErrorCode::ConstEval,
                            format!("unknown constant '{}' in const expression", name),
                            &spec.name,
                            expr.span,
                            source_map,
                            "const expressions may only reference compile-time integer constants",
                        ));
                    }
                }
                ExprKind::UnOp(UnOp::Neg, inner) => {
                    work.push(Work::ApplyNeg(expr.span));
                    work.push(Work::Eval(inner));
                }
                ExprKind::Cast(x, ty) => {
                    work.push(Work::ApplyCast(ty, expr.span));
                    work.push(Work::Eval(x));
                }
                ExprKind::BinOp(op, l, r) => {
                    work.push(Work::ApplyBin(*op, expr.span));
                    work.push(Work::Eval(r));
                    work.push(Work::Eval(l));
                }
                _ => {
                    return Err(span_error(
                        PkgErrorCode::ConstEval,
                        format!(
                            "unsupported expression '{}' in integer const",
                            expr.to_source()
                        ),
                        &spec.name,
                        expr.span,
                        source_map,
                        "use integer literals, other integer consts, and checked arithmetic operators",
                    ));
                }
            },
            Work::ApplyNeg(span) => {
                let v = vals.pop().unwrap_or(0);
                let res = v.checked_neg().ok_or_else(|| {
                    span_error(
                        PkgErrorCode::ConstEval,
                        "signed 64-bit overflow in const negation",
                        &spec.name,
                        span,
                        source_map,
                        "avoid negating i64::MIN",
                    )
                })?;
                vals.push(res);
            }
            Work::ApplyCast(ty, span) => {
                let v = vals.pop().unwrap_or(0);
                match ty.int_bounds() {
                    Some((lo, hi)) if (lo..=hi).contains(&i128::from(v)) => vals.push(v),
                    _ => {
                        return Err(span_error(
                            PkgErrorCode::ConstEval,
                            format!(
                                "cast of constant {} to {} is not value-preserving",
                                v,
                                ty.display()
                            ),
                            &spec.name,
                            span,
                            source_map,
                            "cast only to an integer type that holds the value",
                        ));
                    }
                }
            }
            Work::ApplyBin(op, span) => {
                let rv = vals.pop().unwrap_or(0);
                let lv = vals.pop().unwrap_or(0);
                let res = match op {
                    BinOp::Add => lv.checked_add(rv),
                    BinOp::Sub => lv.checked_sub(rv),
                    BinOp::Mul => lv.checked_mul(rv),
                    BinOp::Div => {
                        if rv == 0 {
                            None
                        } else {
                            lv.checked_div(rv)
                        }
                    }
                    BinOp::Mod => {
                        if rv == 0 {
                            None
                        } else {
                            lv.checked_rem(rv)
                        }
                    }
                    BinOp::BitAnd => Some(lv & rv),
                    BinOp::BitOr => Some(lv | rv),
                    BinOp::BitXor => Some(lv ^ rv),
                    BinOp::Shl => u32::try_from(rv)
                        .ok()
                        .and_then(|s| if s < 64 { lv.checked_shl(s) } else { None }),
                    BinOp::Shr => u32::try_from(rv)
                        .ok()
                        .and_then(|s| if s < 64 { lv.checked_shr(s) } else { None }),
                    _ => None,
                };
                let val = res.ok_or_else(|| {
                    span_error(
                        PkgErrorCode::ConstEval,
                        format!(
                            "checked arithmetic failure in const expression ({} {} {})",
                            lv,
                            op.sym(),
                            rv
                        ),
                        &spec.name,
                        span,
                        source_map,
                        "avoid overflow, division by zero, or invalid shifts in const expressions",
                    )
                })?;
                vals.push(val);
            }
        }
    }
    Ok(vals.pop().unwrap_or(0))
}

fn check_type_visibility_for_pub(
    ty: &Type,
    pub_item_name: &str,
    pub_item_kind: &str,
    span: Span,
    spec: &CrateSpec,
    type_vis: &BTreeMap<String, (String, String, bool, RawSymKind)>,
    source_map: &SourceMap,
) -> Result<(), PkgError> {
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
        | Type::Infer => Ok(()),
        Type::Generic { name, args } => {
            for t in args.iter().chain([&Type::Struct(name.clone())]) {
                check_type_visibility_for_pub(
                    t,
                    pub_item_name,
                    pub_item_kind,
                    span,
                    spec,
                    type_vis,
                    source_map,
                )?;
            }
            Ok(())
        }
        Type::Array(elem, _) | Type::Slice(elem) | Type::NamedArray(elem, _) => {
            check_type_visibility_for_pub(
                elem,
                pub_item_name,
                pub_item_kind,
                span,
                spec,
                type_vis,
                source_map,
            )
        }
        Type::Struct(mangled) | Type::Enum(mangled) | Type::Resource { name: mangled, .. } => {
            if let Some((owner_crate, orig_name, is_pub, _)) = type_vis.get(mangled) {
                if !is_pub {
                    return Err(span_error(
                        PkgErrorCode::PrivateInPublic,
                        format!(
                            "public {} '{}' exposes private type '{}' from crate '{}'",
                            pub_item_kind, pub_item_name, orig_name, owner_crate
                        ),
                        &spec.name,
                        span,
                        source_map,
                        &format!(
                            "mark '{}' as `pub` in crate '{}' or make '{}' private",
                            orig_name, owner_crate, pub_item_name
                        ),
                    ));
                }
            }
            Ok(())
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn check_expr_visibility_for_pub(
    expr: &Expr,
    bound_locals: &BTreeSet<String>,
    pub_item_name: &str,
    pub_item_kind: &str,
    span: Span,
    spec: &CrateSpec,
    local: &LocalCrateSymbols,
    type_vis: &BTreeMap<String, (String, String, bool, RawSymKind)>,
    const_vis: &BTreeMap<String, (String, String, bool)>,
    fn_vis: &BTreeMap<String, (String, String, bool)>,
    source_map: &SourceMap,
) -> Result<(), PkgError> {
    let err_span = if expr.span.line > 0 { expr.span } else { span };
    let type_refs: Vec<&Type> = match &expr.kind {
        ExprKind::Cast(_, ty) => vec![ty],
        ExprKind::Call { type_args, .. }
        | ExprKind::MethodCall { type_args, .. }
        | ExprKind::StructLit { type_args, .. }
        | ExprKind::EnumVariant { type_args, .. } => type_args.iter().collect(),
        _ => Vec::new(),
    };
    for ty in type_refs {
        check_type_visibility_for_pub(
            ty,
            pub_item_name,
            pub_item_kind,
            err_span,
            spec,
            type_vis,
            source_map,
        )?;
    }
    match &expr.kind {
        ExprKind::Cast(x, _) => check_expr_visibility_for_pub(
            x,
            bound_locals,
            pub_item_name,
            pub_item_kind,
            err_span,
            spec,
            local,
            type_vis,
            const_vis,
            fn_vis,
            source_map,
        ),
        ExprKind::Int(_)
        | ExprKind::Float(_) | ExprKind::Bool(_) | ExprKind::Str(_) | ExprKind::Unit => Ok(()),
        ExprKind::Var(name) => {
            if bound_locals.contains(name.as_str()) {
                return Ok(());
            }
            if let Some((owner_crate, orig_name, is_pub)) = const_vis.get(name.as_str()) {
                if !is_pub {
                    return Err(span_error(
                        PkgErrorCode::PrivateInPublic,
                        format!(
                            "public {} '{}' references private const '{}' from crate '{}'",
                            pub_item_kind, pub_item_name, orig_name, owner_crate
                        ),
                        &spec.name,
                        err_span,
                        source_map,
                        &format!(
                            "mark const '{}' as `pub` in crate '{}' or make '{}' private",
                            orig_name, owner_crate, pub_item_name
                        ),
                    ));
                }
            }
            Ok(())
        }
        ExprKind::BinOp(_, _, _) => {
            let mut stack = vec![expr];
            while let Some(cur) = stack.pop() {
                if let ExprKind::BinOp(_, l, r) = &cur.kind {
                    stack.push(r);
                    stack.push(l);
                } else {
                    check_expr_visibility_for_pub(
                        cur,
                        bound_locals,
                        pub_item_name,
                        pub_item_kind,
                        err_span,
                        spec,
                        local,
                        type_vis,
                        const_vis,
                        fn_vis,
                        source_map,
                    )?;
                }
            }
            Ok(())
        }
        ExprKind::UnOp(_, x) | ExprKind::FieldAccess(x, _) => check_expr_visibility_for_pub(
            x,
            bound_locals,
            pub_item_name,
            pub_item_kind,
            err_span,
            spec,
            local,
            type_vis,
            const_vis,
            fn_vis,
            source_map,
        ),
        ExprKind::Call { callee, args, .. } => {
            for a in args {
                check_expr_visibility_for_pub(
                    a,
                    bound_locals,
                    pub_item_name,
                    pub_item_kind,
                    err_span,
                    spec,
                    local,
                    type_vis,
                    const_vis,
                    fn_vis,
                    source_map,
                )?;
            }
            if local.raw_fns.contains(callee) && local.fns.get(callee) == Some(&false) {
                return Err(span_error(
                    PkgErrorCode::PrivateInPublic,
                    format!(
                        "public {} '{}' references private fn '{}' from crate '{}'",
                        pub_item_kind, pub_item_name, callee, spec.name
                    ),
                    &spec.name,
                    err_span,
                    source_map,
                    &format!("mark fn '{}' as `pub` or make '{}' private", callee, pub_item_name),
                ));
            }
            if !word_hash::is_builtin_callee(callee) {
                if callee == "main" && spec.kind == CrateKind::Bin {
                    if let Some(&is_pub) = local.fns.get("main") {
                        if !is_pub {
                            return Err(span_error(
                                PkgErrorCode::PrivateInPublic,
                                format!(
                                    "public {} '{}' references private fn 'main' from crate '{}'",
                                    pub_item_kind, pub_item_name, spec.name
                                ),
                                &spec.name,
                                err_span,
                                source_map,
                                &format!(
                                    "mark fn 'main' as `pub` in crate '{}' or make '{}' private",
                                    spec.name, pub_item_name
                                ),
                            ));
                        }
                    }
                } else if let Some((owner_crate, orig_name, is_pub)) = fn_vis.get(callee.as_str()) {
                    if !is_pub {
                        return Err(span_error(
                            PkgErrorCode::PrivateInPublic,
                            format!(
                                "public {} '{}' references private fn '{}' from crate '{}'",
                                pub_item_kind, pub_item_name, orig_name, owner_crate
                            ),
                            &spec.name,
                            err_span,
                            source_map,
                            &format!(
                                "mark fn '{}' as `pub` in crate '{}' or make '{}' private",
                                orig_name, owner_crate, pub_item_name
                            ),
                        ));
                    }
                }
            }
            Ok(())
        }
        ExprKind::ArrayLit(elems) => {
            for e in elems {
                check_expr_visibility_for_pub(
                    e,
                    bound_locals,
                    pub_item_name,
                    pub_item_kind,
                    err_span,
                    spec,
                    local,
                    type_vis,
                    const_vis,
                    fn_vis,
                    source_map,
                )?;
            }
            Ok(())
        }
        ExprKind::ArrayRepeat(val, _) => check_expr_visibility_for_pub(
            val,
            bound_locals,
            pub_item_name,
            pub_item_kind,
            err_span,
            spec,
            local,
            type_vis,
            const_vis,
            fn_vis,
            source_map,
        ),
        ExprKind::ArrayRepeatConst(val, const_name) => {
            check_expr_visibility_for_pub(
                val,
                bound_locals,
                pub_item_name,
                pub_item_kind,
                err_span,
                spec,
                local,
                type_vis,
                const_vis,
                fn_vis,
                source_map,
            )?;
            if let Some((owner_crate, orig_name, is_pub)) = const_vis.get(const_name.as_str()) {
                if !is_pub {
                    return Err(span_error(
                        PkgErrorCode::PrivateInPublic,
                        format!(
                            "public {} '{}' references private const '{}' from crate '{}'",
                            pub_item_kind, pub_item_name, orig_name, owner_crate
                        ),
                        &spec.name,
                        err_span,
                        source_map,
                        &format!(
                            "mark const '{}' as `pub` in crate '{}' or make '{}' private",
                            orig_name, owner_crate, pub_item_name
                        ),
                    ));
                }
            }
            Ok(())
        }
        ExprKind::Index(arr, idx) => {
            check_expr_visibility_for_pub(
                arr,
                bound_locals,
                pub_item_name,
                pub_item_kind,
                err_span,
                spec,
                local,
                type_vis,
                const_vis,
                fn_vis,
                source_map,
            )?;
            check_expr_visibility_for_pub(
                idx,
                bound_locals,
                pub_item_name,
                pub_item_kind,
                err_span,
                spec,
                local,
                type_vis,
                const_vis,
                fn_vis,
                source_map,
            )
        }
        ExprKind::StructLit { name, fields, .. } => {
            if let Some((owner_crate, orig_name, is_pub, _)) = type_vis.get(name.as_str()) {
                if !is_pub {
                    return Err(span_error(
                        PkgErrorCode::PrivateInPublic,
                        format!(
                            "public {} '{}' references private struct '{}' from crate '{}'",
                            pub_item_kind, pub_item_name, orig_name, owner_crate
                        ),
                        &spec.name,
                        err_span,
                        source_map,
                        &format!(
                            "mark struct '{}' as `pub` in crate '{}' or make '{}' private",
                            orig_name, owner_crate, pub_item_name
                        ),
                    ));
                }
            }
            for (_, v) in fields {
                check_expr_visibility_for_pub(
                    v,
                    bound_locals,
                    pub_item_name,
                    pub_item_kind,
                    err_span,
                    spec,
                    local,
                    type_vis,
                    const_vis,
                    fn_vis,
                    source_map,
                )?;
            }
            Ok(())
        }
        ExprKind::EnumVariant {
            enum_name,
            payload,
            ..
        } => {
            if let Some((owner_crate, orig_name, is_pub, _)) = type_vis.get(enum_name.as_str()) {
                if !is_pub {
                    return Err(span_error(
                        PkgErrorCode::PrivateInPublic,
                        format!(
                            "public {} '{}' references private enum '{}' from crate '{}'",
                            pub_item_kind, pub_item_name, orig_name, owner_crate
                        ),
                        &spec.name,
                        err_span,
                        source_map,
                        &format!(
                            "mark enum '{}' as `pub` in crate '{}' or make '{}' private",
                            orig_name, owner_crate, pub_item_name
                        ),
                    ));
                }
            }
            if let Some(p) = payload {
                check_expr_visibility_for_pub(
                    p,
                    bound_locals,
                    pub_item_name,
                    pub_item_kind,
                    err_span,
                    spec,
                    local,
                    type_vis,
                    const_vis,
                    fn_vis,
                    source_map,
                )?;
            }
            Ok(())
        }
        ExprKind::NewResource { name, .. } => {
            if let Some((owner_crate, orig_name, is_pub, _)) = type_vis.get(name.as_str()) {
                if !is_pub {
                    return Err(span_error(
                        PkgErrorCode::PrivateInPublic,
                        format!(
                            "public {} '{}' references private resource '{}' from crate '{}'",
                            pub_item_kind, pub_item_name, orig_name, owner_crate
                        ),
                        &spec.name,
                        err_span,
                        source_map,
                        &format!(
                            "mark resource '{}' as `pub` in crate '{}' or make '{}' private",
                            orig_name, owner_crate, pub_item_name
                        ),
                    ));
                }
            }
            Ok(())
        }
        ExprKind::MethodCall {
            receiver,
            method: _,
            args,
            ..
        } => {
            check_expr_visibility_for_pub(
                receiver,
                bound_locals,
                pub_item_name,
                pub_item_kind,
                err_span,
                spec,
                local,
                type_vis,
                const_vis,
                fn_vis,
                source_map,
            )?;
            for a in args {
                check_expr_visibility_for_pub(
                    a,
                    bound_locals,
                    pub_item_name,
                    pub_item_kind,
                    err_span,
                    spec,
                    local,
                    type_vis,
                    const_vis,
                    fn_vis,
                    source_map,
                )?;
            }
            Ok(())
        }
        ExprKind::Try(x) => check_expr_visibility_for_pub(
            x,
            bound_locals,
            pub_item_name,
            pub_item_kind,
            err_span,
            spec,
            local,
            type_vis,
            const_vis,
            fn_vis,
            source_map,
        ),
        ExprKind::IfExpr {
            cond,
            then_body,
            else_body,
        } => {
            check_expr_visibility_for_pub(
                cond,
                bound_locals,
                pub_item_name,
                pub_item_kind,
                err_span,
                spec,
                local,
                type_vis,
                const_vis,
                fn_vis,
                source_map,
            )?;
            let mut tl = bound_locals.clone();
            check_stmts_visibility_for_pub(
                then_body,
                &mut tl,
                pub_item_name,
                pub_item_kind,
                err_span,
                spec,
                local,
                type_vis,
                const_vis,
                fn_vis,
                source_map,
            )?;
            let mut el = bound_locals.clone();
            check_stmts_visibility_for_pub(
                else_body,
                &mut el,
                pub_item_name,
                pub_item_kind,
                err_span,
                spec,
                local,
                type_vis,
                const_vis,
                fn_vis,
                source_map,
            )
        }
        ExprKind::MatchExpr { scrutinee, arms } => {
            check_expr_visibility_for_pub(
                scrutinee,
                bound_locals,
                pub_item_name,
                pub_item_kind,
                err_span,
                spec,
                local,
                type_vis,
                const_vis,
                fn_vis,
                source_map,
            )?;
            for arm in arms {
                if let Some(pat) = &arm.pattern {
                    check_expr_visibility_for_pub(
                        pat,
                        bound_locals,
                        pub_item_name,
                        pub_item_kind,
                        err_span,
                        spec,
                        local,
                        type_vis,
                        const_vis,
                        fn_vis,
                        source_map,
                    )?;
                }
                let mut al = bound_locals.clone();
                if let Some(bind) = &arm.binding {
                    al.insert(bind.clone());
                }
                check_stmts_visibility_for_pub(
                    &arm.body,
                    &mut al,
                    pub_item_name,
                    pub_item_kind,
                    err_span,
                    spec,
                    local,
                    type_vis,
                    const_vis,
                    fn_vis,
                    source_map,
                )?;
            }
            Ok(())
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn check_stmts_visibility_for_pub(
    stmts: &[Stmt],
    bound_locals: &mut BTreeSet<String>,
    pub_item_name: &str,
    pub_item_kind: &str,
    err_span: Span,
    spec: &CrateSpec,
    local: &LocalCrateSymbols,
    type_vis: &BTreeMap<String, (String, String, bool, RawSymKind)>,
    const_vis: &BTreeMap<String, (String, String, bool)>,
    fn_vis: &BTreeMap<String, (String, String, bool)>,
    source_map: &SourceMap,
) -> Result<(), PkgError> {
    for stmt in stmts {
        match &stmt.kind {
            StmtKind::Let {
                name,
                ty,
                refinement,
                value,
                ..
            } => {
                check_type_visibility_for_pub(
                    ty,
                    pub_item_name,
                    pub_item_kind,
                    err_span,
                    spec,
                    type_vis,
                    source_map,
                )?;
                check_expr_visibility_for_pub(
                    value,
                    bound_locals,
                    pub_item_name,
                    pub_item_kind,
                    err_span,
                    spec,
                    local,
                    type_vis,
                    const_vis,
                    fn_vis,
                    source_map,
                )?;
                bound_locals.insert(name.clone());
                if let Some(r) = refinement {
                    let mut rl = bound_locals.clone();
                    rl.insert("v".to_string());
                    check_expr_visibility_for_pub(
                        r,
                        &rl,
                        pub_item_name,
                        pub_item_kind,
                        err_span,
                        spec,
                        local,
                        type_vis,
                        const_vis,
                        fn_vis,
                        source_map,
                    )?;
                }
            }
            StmtKind::LetMatch {
                name,
                ty,
                refinement,
                scrutinee,
                arms,
                ..
            } => {
                check_type_visibility_for_pub(
                    ty,
                    pub_item_name,
                    pub_item_kind,
                    err_span,
                    spec,
                    type_vis,
                    source_map,
                )?;
                check_expr_visibility_for_pub(
                    scrutinee,
                    bound_locals,
                    pub_item_name,
                    pub_item_kind,
                    err_span,
                    spec,
                    local,
                    type_vis,
                    const_vis,
                    fn_vis,
                    source_map,
                )?;
                for arm in arms {
                    if let Some(pat) = &arm.pattern {
                        check_expr_visibility_for_pub(
                            pat,
                            bound_locals,
                            pub_item_name,
                            pub_item_kind,
                            err_span,
                            spec,
                            local,
                            type_vis,
                            const_vis,
                            fn_vis,
                            source_map,
                        )?;
                    }
                    let mut al = bound_locals.clone();
                    if let Some(bind) = &arm.binding {
                        al.insert(bind.clone());
                    }
                    check_stmts_visibility_for_pub(
                        &arm.body,
                        &mut al,
                        pub_item_name,
                        pub_item_kind,
                        err_span,
                        spec,
                        local,
                        type_vis,
                        const_vis,
                        fn_vis,
                        source_map,
                    )?;
                }
                bound_locals.insert(name.clone());
                if let Some(r) = refinement {
                    let mut rl = bound_locals.clone();
                    rl.insert("v".to_string());
                    check_expr_visibility_for_pub(
                        r,
                        &rl,
                        pub_item_name,
                        pub_item_kind,
                        err_span,
                        spec,
                        local,
                        type_vis,
                        const_vis,
                        fn_vis,
                        source_map,
                    )?;
                }
            }
            StmtKind::Assign { value, .. }
            | StmtKind::FieldAssign { value, .. }
            | StmtKind::Return(value)
            | StmtKind::Expr(value) => {
                check_expr_visibility_for_pub(
                    value,
                    bound_locals,
                    pub_item_name,
                    pub_item_kind,
                    err_span,
                    spec,
                    local,
                    type_vis,
                    const_vis,
                    fn_vis,
                    source_map,
                )?;
            }
            StmtKind::IndexAssign { index, value, .. } => {
                check_expr_visibility_for_pub(
                    index,
                    bound_locals,
                    pub_item_name,
                    pub_item_kind,
                    err_span,
                    spec,
                    local,
                    type_vis,
                    const_vis,
                    fn_vis,
                    source_map,
                )?;
                check_expr_visibility_for_pub(
                    value,
                    bound_locals,
                    pub_item_name,
                    pub_item_kind,
                    err_span,
                    spec,
                    local,
                    type_vis,
                    const_vis,
                    fn_vis,
                    source_map,
                )?;
            }
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                check_expr_visibility_for_pub(
                    cond,
                    bound_locals,
                    pub_item_name,
                    pub_item_kind,
                    err_span,
                    spec,
                    local,
                    type_vis,
                    const_vis,
                    fn_vis,
                    source_map,
                )?;
                let mut tl = bound_locals.clone();
                check_stmts_visibility_for_pub(
                    then_body,
                    &mut tl,
                    pub_item_name,
                    pub_item_kind,
                    err_span,
                    spec,
                    local,
                    type_vis,
                    const_vis,
                    fn_vis,
                    source_map,
                )?;
                let mut el = bound_locals.clone();
                check_stmts_visibility_for_pub(
                    else_body,
                    &mut el,
                    pub_item_name,
                    pub_item_kind,
                    err_span,
                    spec,
                    local,
                    type_vis,
                    const_vis,
                    fn_vis,
                    source_map,
                )?;
            }
            StmtKind::Match { scrutinee, arms } => {
                check_expr_visibility_for_pub(
                    scrutinee,
                    bound_locals,
                    pub_item_name,
                    pub_item_kind,
                    err_span,
                    spec,
                    local,
                    type_vis,
                    const_vis,
                    fn_vis,
                    source_map,
                )?;
                for arm in arms {
                    if let Some(pat) = &arm.pattern {
                        check_expr_visibility_for_pub(
                            pat,
                            bound_locals,
                            pub_item_name,
                            pub_item_kind,
                            err_span,
                            spec,
                            local,
                            type_vis,
                            const_vis,
                            fn_vis,
                            source_map,
                        )?;
                    }
                    let mut al = bound_locals.clone();
                    if let Some(bind) = &arm.binding {
                        al.insert(bind.clone());
                    }
                    check_stmts_visibility_for_pub(
                        &arm.body,
                        &mut al,
                        pub_item_name,
                        pub_item_kind,
                        err_span,
                        spec,
                        local,
                        type_vis,
                        const_vis,
                        fn_vis,
                        source_map,
                    )?;
                }
            }
            StmtKind::While {
                cond,
                invariants,
                decreases,
                body,
            } => {
                check_expr_visibility_for_pub(
                    cond,
                    bound_locals,
                    pub_item_name,
                    pub_item_kind,
                    err_span,
                    spec,
                    local,
                    type_vis,
                    const_vis,
                    fn_vis,
                    source_map,
                )?;
                for inv in invariants {
                    check_expr_visibility_for_pub(
                        inv,
                        bound_locals,
                        pub_item_name,
                        pub_item_kind,
                        err_span,
                        spec,
                        local,
                        type_vis,
                        const_vis,
                        fn_vis,
                        source_map,
                    )?;
                }
                if let Some(dec) = decreases {
                    check_expr_visibility_for_pub(
                        dec,
                        bound_locals,
                        pub_item_name,
                        pub_item_kind,
                        err_span,
                        spec,
                        local,
                        type_vis,
                        const_vis,
                        fn_vis,
                        source_map,
                    )?;
                }
                let mut bl = bound_locals.clone();
                check_stmts_visibility_for_pub(
                    body,
                    &mut bl,
                    pub_item_name,
                    pub_item_kind,
                    err_span,
                    spec,
                    local,
                    type_vis,
                    const_vis,
                    fn_vis,
                    source_map,
                )?;
            }
            StmtKind::Break | StmtKind::Transition { .. } | StmtKind::Consume { .. } => {}
        }
    }
    Ok(())
}

fn extend_consts(into: &mut Vec<ConstDecl>, more: Vec<ConstDecl>) {
    let seen: HashSet<String> = into.iter().map(|c| c.name.clone()).collect();
    into.extend(more.into_iter().filter(|c| !seen.contains(&c.name)));
}

fn build_verify_program(
    target_crate: &str,
    own_program: &Program,
    graph: &WorkspaceGraph,
    resolved_crates: &BTreeMap<String, ResolvedCrate>,
    source_map: &SourceMap,
) -> Result<(Program, Program), PkgError> {
    let closure = graph.transitive_closure(target_crate)?;
    let mut upstream = Program::default();
    let mut roots: Vec<String> = Vec::new();

    for dep in &closure {
        if dep == target_crate {
            continue;
        }
        let mut dep_own = resolved_crates[dep].resolved_program.clone();
        let mangled_main = mangle(&graph.crates[dep].ident, "main");
        if dep_own.functions.iter().any(|f| f.name == "main") {
            rename_fn_in_program(&mut dep_own, "main", &mangled_main);
        }

        let public = |is_pub: bool, name: &String| is_pub.then(|| name.clone());
        roots.extend(dep_own.consts.iter().filter_map(|c| public(c.is_pub, &c.name)));
        roots.extend(dep_own.resources.iter().filter_map(|r| public(r.is_pub, &r.name)));
        roots.extend(dep_own.structs.iter().filter_map(|x| public(x.is_pub, &x.name)));
        roots.extend(dep_own.enums.iter().filter_map(|e| public(e.is_pub, &e.name)));
        roots.extend(dep_own.type_aliases.iter().filter_map(|t| public(t.is_pub, &t.name)));
        roots.extend(dep_own.ifaces.iter().filter_map(|i| public(i.is_pub, &i.name)));
        roots.extend(dep_own.functions.iter().filter_map(|f| public(f.is_pub, &f.name)));
        roots.extend(dep_own.extern_fns.iter().filter_map(|f| public(f.is_pub, &f.name)));

        extend_consts(&mut upstream.consts, dep_own.consts);
        upstream.resources.extend(dep_own.resources);
        upstream.structs.extend(dep_own.structs);
        upstream.enums.extend(dep_own.enums);
        upstream.type_aliases.extend(dep_own.type_aliases);
        upstream.ifaces.extend(dep_own.ifaces);
        upstream.iface_impls.extend(dep_own.iface_impls);
        upstream.functions.extend(dep_own.functions);
        upstream.drops.extend(dep_own.drops);
        upstream.extern_fns.extend(dep_own.extern_fns);
    }

    let roots: Vec<&str> = roots.iter().map(String::as_str).collect();
    let live = reachable(&upstream, &roots);
    retain_live(&mut upstream, &live);

    let mut prog = upstream;
    let upstream_consts = prog.consts.len();
    let upstream_structs = prog.structs.len();
    let upstream_enums = prog.enums.len();
    let upstream_resources = prog.resources.len();
    let upstream_aliases = prog.type_aliases.len();
    let upstream_ifaces = prog.ifaces.len();
    let upstream_impls = prog.iface_impls.len();
    let upstream_drops = prog.drops.len();
    prog.consts.extend(own_program.consts.clone());
    prog.resources.extend(own_program.resources.clone());
    prog.structs.extend(own_program.structs.clone());
    prog.enums.extend(own_program.enums.clone());
    prog.type_aliases.extend(own_program.type_aliases.clone());
    prog.ifaces.extend(own_program.ifaces.clone());
    prog.iface_impls.extend(own_program.iface_impls.clone());
    prog.functions.extend(own_program.functions.clone());
    prog.drops.extend(own_program.drops.clone());
    prog.extern_fns.extend(own_program.extern_fns.clone());

    let own_imports = own_program
        .extern_fns
        .iter()
        .map(|f| f.name.clone())
        .collect();
    unify_foreign_symbols(&mut prog, &own_imports)?;
    word_surface::resolve_surface(&mut prog).map_err(|msg| {
        PkgError::new(PkgErrorCode::UnresolvedSymbol, msg).with_crate(target_crate)
    })?;
    opaque::check_resolved_program(&prog, &own_program.extern_fns, target_crate, source_map)?;
    check_resolved_pub_contract_calls(&prog, target_crate, source_map)?;

    let own_functions = prog.functions.len() - own_program.functions.len();
    let resolved = Program {
        imports: Vec::new(),
        uses: Vec::new(),
        consts: prog.consts[upstream_consts..].to_vec(),
        resources: prog.resources[upstream_resources..].to_vec(),
        structs: prog.structs[upstream_structs..].to_vec(),
        enums: prog.enums[upstream_enums..].to_vec(),
        type_aliases: prog.type_aliases[upstream_aliases..].to_vec(),
        ifaces: prog.ifaces[upstream_ifaces..].to_vec(),
        iface_impls: prog.iface_impls[upstream_impls..].to_vec(),
        functions: prog.functions[own_functions..].to_vec(),
        drops: prog.drops[upstream_drops..].to_vec(),
        extern_fns: own_program.extern_fns.clone(),
    };
    Ok((prog, resolved))
}

fn check_resolved_pub_contract_calls(
    prog: &Program,
    crate_name: &str,
    source_map: &SourceMap,
) -> Result<(), PkgError> {
    let mut fn_vis: BTreeMap<&str, (&str, bool)> = BTreeMap::new();
    for f in &prog.functions {
        fn_vis.insert(f.name.as_str(), (f.crate_name.as_str(), f.is_pub));
    }
    for f in &prog.extern_fns {
        fn_vis.insert(f.name.as_str(), (f.crate_name.as_str(), f.is_pub));
    }
    let check_expr = |e: &Expr, item_kind: &str, item_name: &str| -> Result<(), PkgError> {
        check_resolved_expr_pub_calls(e, crate_name, item_kind, item_name, &fn_vis, source_map)
    };
    for s in &prog.structs {
        if s.crate_name == crate_name && s.is_pub {
            for inv in &s.invariants {
                check_expr(inv, "struct", &s.name)?;
            }
            for m in &s.models {
                check_expr(&m.expr, "struct", &s.name)?;
            }
            for def in s.defaults.iter().flatten() {
                check_expr(def, "struct", &s.name)?;
            }
        }
    }
    for iface in &prog.ifaces {
        if iface.crate_name == crate_name && iface.is_pub {
            for m in &iface.methods {
                for p in &m.params {
                    if let Some(ref r) = p.refinement {
                        check_expr(r, "iface", &iface.name)?;
                    }
                }
                if let Some(ref r) = m.ret_refinement {
                    check_expr(r, "iface", &iface.name)?;
                }
                for r in &m.requires {
                    check_expr(r, "iface", &iface.name)?;
                }
                for e in &m.ensures {
                    check_expr(e, "iface", &iface.name)?;
                }
                if let Some(ref d) = m.decreases {
                    check_expr(d, "iface", &iface.name)?;
                }
            }
        }
    }
    for f in &prog.functions {
        if f.crate_name == crate_name && f.is_pub {
            for p in &f.params {
                if let Some(ref r) = p.refinement {
                    check_expr(r, "fn", &f.name)?;
                }
            }
            if let Some(ref r) = f.ret_refinement {
                check_expr(r, "fn", &f.name)?;
            }
            for r in &f.requires {
                check_expr(r, "fn", &f.name)?;
            }
            for e in &f.ensures {
                check_expr(e, "fn", &f.name)?;
            }
            if let Some(ref d) = f.decreases {
                check_expr(d, "fn", &f.name)?;
            }
        }
    }
    Ok(())
}

fn check_resolved_expr_pub_calls(
    expr: &Expr,
    crate_name: &str,
    item_kind: &str,
    item_name: &str,
    fn_vis: &BTreeMap<&str, (&str, bool)>,
    source_map: &SourceMap,
) -> Result<(), PkgError> {
    match &expr.kind {
        ExprKind::Call { callee, args, .. } => {
            if let Some(&(owner_crate, is_pub)) = fn_vis.get(callee.as_str()) {
                if !is_pub {
                    return Err(span_error(
                        PkgErrorCode::PrivateInPublic,
                        format!(
                            "public {} '{}' references private function/method '{}' from crate '{}'",
                            item_kind, item_name, callee, owner_crate
                        ),
                        crate_name,
                        expr.span,
                        source_map,
                        &format!(
                            "mark '{}' as `pub` in crate '{}' or make '{}' private",
                            callee, owner_crate, item_name
                        ),
                    ));
                }
            }
            for a in args {
                check_resolved_expr_pub_calls(a, crate_name, item_kind, item_name, fn_vis, source_map)?;
            }
            Ok(())
        }
        ExprKind::MethodCall { receiver, args, .. } => {
            check_resolved_expr_pub_calls(receiver, crate_name, item_kind, item_name, fn_vis, source_map)?;
            for a in args {
                check_resolved_expr_pub_calls(a, crate_name, item_kind, item_name, fn_vis, source_map)?;
            }
            Ok(())
        }
        ExprKind::BinOp(_, _, _) => {
            let mut stack = vec![expr];
            while let Some(cur) = stack.pop() {
                if let ExprKind::BinOp(_, l, r) = &cur.kind {
                    stack.push(r);
                    stack.push(l);
                } else {
                    check_resolved_expr_pub_calls(
                        cur,
                        crate_name,
                        item_kind,
                        item_name,
                        fn_vis,
                        source_map,
                    )?;
                }
            }
            Ok(())
        }
        ExprKind::Index(l, r) => {
            check_resolved_expr_pub_calls(l, crate_name, item_kind, item_name, fn_vis, source_map)?;
            check_resolved_expr_pub_calls(r, crate_name, item_kind, item_name, fn_vis, source_map)
        }
        ExprKind::UnOp(_, x)
        | ExprKind::Cast(x, _)
        | ExprKind::FieldAccess(x, _)
        | ExprKind::Try(x)
        | ExprKind::ArrayRepeat(x, _)
        | ExprKind::ArrayRepeatConst(x, _) => {
            check_resolved_expr_pub_calls(x, crate_name, item_kind, item_name, fn_vis, source_map)
        }
        ExprKind::ArrayLit(xs) => {
            for x in xs {
                check_resolved_expr_pub_calls(x, crate_name, item_kind, item_name, fn_vis, source_map)?;
            }
            Ok(())
        }
        ExprKind::StructLit { fields, .. } => {
            for (_, v) in fields {
                check_resolved_expr_pub_calls(v, crate_name, item_kind, item_name, fn_vis, source_map)?;
            }
            Ok(())
        }
        ExprKind::EnumVariant { payload: Some(p), .. } => {
            check_resolved_expr_pub_calls(p, crate_name, item_kind, item_name, fn_vis, source_map)
        }
        _ => Ok(()),
    }
}

fn rename_fn_in_program(prog: &mut Program, old_name: &str, new_name: &str) {
    for f in &mut prog.functions {
        if f.name == old_name {
            f.name = new_name.to_string();
        }
        for p in &mut f.params {
            if let Some(ref mut r) = p.refinement {
                rename_callee_in_expr(r, old_name, new_name);
            }
        }
        if let Some(ref mut r) = f.ret_refinement {
            rename_callee_in_expr(r, old_name, new_name);
        }
        for req in &mut f.requires {
            rename_callee_in_expr(req, old_name, new_name);
        }
        for ens in &mut f.ensures {
            rename_callee_in_expr(ens, old_name, new_name);
        }
        if let Some(ref mut dec) = f.decreases {
            rename_callee_in_expr(dec, old_name, new_name);
        }
        rename_callee_in_stmts(&mut f.body, old_name, new_name);
    }
    for d in &mut prog.drops {
        rename_callee_in_stmts(&mut d.body, old_name, new_name);
    }
}

fn rename_callee_in_stmts(stmts: &mut [Stmt], old_name: &str, new_name: &str) {
    for stmt in stmts {
        match &mut stmt.kind {
            StmtKind::Let {
                refinement, value, ..
            } => {
                rename_callee_in_expr(value, old_name, new_name);
                if let Some(ref mut r) = refinement {
                    rename_callee_in_expr(r, old_name, new_name);
                }
            }
            StmtKind::LetMatch {
                refinement,
                scrutinee,
                arms,
                ..
            } => {
                rename_callee_in_expr(scrutinee, old_name, new_name);
                for arm in arms {
                    if let Some(ref mut p) = arm.pattern {
                        rename_callee_in_expr(p, old_name, new_name);
                    }
                    rename_callee_in_stmts(&mut arm.body, old_name, new_name);
                }
                if let Some(ref mut r) = refinement {
                    rename_callee_in_expr(r, old_name, new_name);
                }
            }
            StmtKind::Assign { value, .. } | StmtKind::FieldAssign { value, .. } => {
                rename_callee_in_expr(value, old_name, new_name);
            }
            StmtKind::IndexAssign { index, value, .. } => {
                rename_callee_in_expr(index, old_name, new_name);
                rename_callee_in_expr(value, old_name, new_name);
            }
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                rename_callee_in_expr(cond, old_name, new_name);
                rename_callee_in_stmts(then_body, old_name, new_name);
                rename_callee_in_stmts(else_body, old_name, new_name);
            }
            StmtKind::Match { scrutinee, arms } => {
                rename_callee_in_expr(scrutinee, old_name, new_name);
                for arm in arms {
                    if let Some(ref mut p) = arm.pattern {
                        rename_callee_in_expr(p, old_name, new_name);
                    }
                    rename_callee_in_stmts(&mut arm.body, old_name, new_name);
                }
            }
            StmtKind::While {
                cond,
                invariants,
                decreases,
                body,
            } => {
                rename_callee_in_expr(cond, old_name, new_name);
                for inv in invariants {
                    rename_callee_in_expr(inv, old_name, new_name);
                }
                if let Some(ref mut dec) = decreases {
                    rename_callee_in_expr(dec, old_name, new_name);
                }
                rename_callee_in_stmts(body, old_name, new_name);
            }
            StmtKind::Return(e) | StmtKind::Expr(e) => {
                rename_callee_in_expr(e, old_name, new_name);
            }
            StmtKind::Break | StmtKind::Transition { .. } | StmtKind::Consume { .. } => {}
        }
    }
}

fn rename_callee_in_expr(expr: &mut Expr, old_name: &str, new_name: &str) {
    match &mut expr.kind {
        ExprKind::Call { callee, args, .. } => {
            if callee == old_name {
                *callee = new_name.to_string();
            }
            if callee == "thread.spawn" {
                if let Some(ExprKind::Var(spawned)) = args.first_mut().map(|a| &mut a.kind) {
                    if spawned == old_name {
                        *spawned = new_name.to_string();
                    }
                }
            }
            for a in args {
                rename_callee_in_expr(a, old_name, new_name);
            }
        }
        ExprKind::BinOp(_, _, _) => {
            let mut stack: Vec<&mut Expr> = vec![expr];
            while let Some(cur) = stack.pop() {
                if matches!(&cur.kind, ExprKind::BinOp(_, _, _)) {
                    if let ExprKind::BinOp(_, l, r) = &mut cur.kind {
                        stack.push(r.as_mut());
                        stack.push(l.as_mut());
                    }
                } else {
                    rename_callee_in_expr(cur, old_name, new_name);
                }
            }
        }
        ExprKind::UnOp(_, x) | ExprKind::FieldAccess(x, _) | ExprKind::Cast(x, _) => {
            rename_callee_in_expr(x, old_name, new_name);
        }
        ExprKind::ArrayLit(elems) => {
            for e in elems {
                rename_callee_in_expr(e, old_name, new_name);
            }
        }
        ExprKind::ArrayRepeat(v, _) | ExprKind::ArrayRepeatConst(v, _) => {
            rename_callee_in_expr(v, old_name, new_name);
        }
        ExprKind::Index(a, i) => {
            rename_callee_in_expr(a, old_name, new_name);
            rename_callee_in_expr(i, old_name, new_name);
        }
        ExprKind::StructLit { fields, .. } => {
            for (_, v) in fields {
                rename_callee_in_expr(v, old_name, new_name);
            }
        }
        ExprKind::EnumVariant { payload, .. } => {
            if let Some(p) = payload {
                rename_callee_in_expr(p, old_name, new_name);
            }
        }
        ExprKind::Int(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Str(_)
        | ExprKind::Unit
        | ExprKind::Var(_)
        | ExprKind::NewResource { .. } => {}
        ExprKind::MethodCall { receiver, args, .. } => {
            rename_callee_in_expr(receiver, old_name, new_name);
            for a in args {
                rename_callee_in_expr(a, old_name, new_name);
            }
        }
        ExprKind::Try(x) => rename_callee_in_expr(x, old_name, new_name),
        ExprKind::IfExpr {
            cond,
            then_body,
            else_body,
        } => {
            rename_callee_in_expr(cond, old_name, new_name);
            rename_callee_in_stmts(then_body, old_name, new_name);
            rename_callee_in_stmts(else_body, old_name, new_name);
        }
        ExprKind::MatchExpr { scrutinee, arms } => {
            rename_callee_in_expr(scrutinee, old_name, new_name);
            for arm in arms {
                if let Some(ref mut p) = arm.pattern {
                    rename_callee_in_expr(p, old_name, new_name);
                }
                rename_callee_in_stmts(&mut arm.body, old_name, new_name);
            }
        }
    }
}

fn extract_line_col(msg: &str) -> Option<(usize, usize)> {
    let rest = msg.strip_prefix("line ")?;
    let (line_str, after_line) = rest.split_once(':')?;
    let (col_str, _) = after_line.split_once(':')?;
    let line = line_str.trim().parse::<usize>().ok()?;
    let col = col_str.trim().parse::<usize>().ok()?;
    Some((line, col))
}

fn syntax_error(raw: &str, is_lexer: bool, crate_name: &str, file_path: &str) -> PkgError {
    let message = if is_lexer {
        format!("lexer error: {}", raw)
    } else {
        raw.to_string()
    };
    let hint = if is_lexer {
        if raw.contains("unterminated") {
            "close the string or character literal before end of file"
        } else if raw.contains("invalid hex") || raw.contains("invalid integer") {
            "use valid integer literal syntax (e.g. `42` or `0xff`)"
        } else if raw.contains("unexpected character") {
            "remove or escape the unexpected character"
        } else {
            "check lexical syntax at the reported line and column"
        }
    } else if raw.contains("unknown type") {
        "declare the type locally, import it via `use crate_name::Type;`, or qualify it as `crate_name::Type`"
    } else if raw.contains("duplicate enum") {
        "give each enum variant a unique name and discriminant"
    } else if raw.contains("empty symbol list") {
        "list at least one symbol in `use crate_name::{Sym};`"
    } else if raw.contains("expected") {
        "check WORD syntax near the reported line and column (missing delimiter, keyword, or expression)"
    } else {
        "fix the syntax error at the reported line and column"
    };

    let mut err = PkgError::new(PkgErrorCode::ParseError, message)
        .with_crate(crate_name)
        .with_hint(hint);
    if let Some((line, col)) = extract_line_col(raw) {
        err = err.with_location(file_path, line, col);
    } else {
        err = err.with_file(file_path);
    }
    err
}

pub(crate) fn span_error(
    code: PkgErrorCode,
    msg: impl Into<String>,
    crate_name: &str,
    span: Span,
    source_map: &SourceMap,
    hint: &str,
) -> PkgError {
    let mut err = PkgError::new(code, msg)
        .with_crate(crate_name)
        .with_hint(hint);
    if let Some((_, file_path)) = source_map.get(span.file_id) {
        err = err.with_location(file_path, span.line, span.col);
    } else {
        err.line = Some(span.line);
        err.col = Some(span.col);
    }
    err
}
