use std::collections::{BTreeMap, HashMap, HashSet};
use std::path::PathBuf;

use word_ast::ast::{Expr, Program, Type};
use word_ast::sourcemap::SourceMap;
use word_parse::parser::Parser;

use super::alias_budget::AliasScope;
use super::aliases::{alias_decls, order_local_aliases, referenced_names, AliasDecl, AliasMap};
use super::consts::{module_const_scopes, unfoldable_const_error, ConstValues};
use super::errors::syntax_error;
use super::imports::{
    augment_known_types_for_file, build_base_known_types, build_file_scope, CrateTypes, KnownTypes,
};
use super::symbols::{FileScope, RawCatalog, RawSymKind, ResolvedExports, TokenizedFile};
use crate::builtins::reject_builtin_names;
use crate::graph::{CrateSpec, WorkspaceGraph};
use crate::{PkgError, PkgErrorCode};

pub(super) struct CrateInput<'a> {
    pub(super) cname: &'a str,
    pub(super) spec: &'a CrateSpec,
    pub(super) graph: &'a WorkspaceGraph,
    pub(super) files: &'a [TokenizedFile],
    pub(super) raw_catalogs: &'a BTreeMap<String, RawCatalog>,
    pub(super) exports: &'a BTreeMap<String, ResolvedExports>,
    pub(super) source_map: &'a mut SourceMap,
}

pub(super) struct FrontEnd {
    pub(super) file_scopes: Vec<FileScope>,
    pub(super) parsed_files: Vec<(usize, Program)>,
    pub(super) source_files: Vec<(u32, PathBuf)>,
    pub(super) bound_aliases: AliasMap,
    pub(super) alias_nodes: BTreeMap<String, usize>,
    pub(super) crate_consts: ConstValues,
}

pub(super) fn parse_crate(input: CrateInput<'_>) -> Result<FrontEnd, PkgError> {
    let CrateInput {
        cname,
        spec,
        graph,
        files,
        raw_catalogs,
        exports: crate_exports,
        source_map,
    } = input;
    // 2a. Validate all `use` statements per file and construct each file's import scope.
    let mut file_scopes = Vec::with_capacity(files.len());
    for tf in files {
        let scope = build_file_scope(spec, &tf.raw_uses, graph, raw_catalogs, source_map)?;
        file_scopes.push(scope);
    }

    // 2b. Pre-parse intra-crate type aliases so multi-file crates can reference aliases
    // defined in any `src/*.word` file regardless of filename order.
    let mut crate_local_aliases: HashMap<String, (Type, Option<Expr>)> = HashMap::new();
    let mut dep_pub_aliases_qualified: HashMap<String, (Type, Option<Expr>)> = HashMap::new();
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
    let (base_structs, base_enums) =
        build_base_known_types(spec, graph, raw_catalogs, &dep_pub_aliases_qualified);

    let alias_decls: Vec<AliasDecl> = files
        .iter()
        .enumerate()
        .flat_map(|(i, tf)| alias_decls(i, tf.file_id, &tf.tokens))
        .collect();
    let alias_nodes = AliasScope {
        spec,
        graph,
        own: &raw_catalogs[cname],
        file_scopes: &file_scopes,
        exports: crate_exports,
        source_map,
    }
    .expanded_sizes(files, &alias_decls)?;
    let mentioned: Vec<HashSet<String>> = files
        .iter()
        .map(|tf| {
            referenced_names(&tf.tokens)
                .into_iter()
                .map(|(name, _)| name)
                .collect()
        })
        .collect();

    let mut names = HashSet::new();
    for owner in std::iter::once(&spec.name).chain(&spec.deps) {
        for (name, is_pub) in &raw_catalogs[owner].consts {
            if owner == &spec.name {
                names.insert(name.clone());
            } else if !is_pub {
                continue;
            }
            names.insert(format!("{}::{name}", graph.crates[owner].ident));
        }
    }
    for ((scope, tf), used) in file_scopes.iter_mut().zip(files).zip(&mentioned) {
        scope.file_id = tf.file_id;
        for name in used {
            if names.contains(name)
                || scope
                    .explicit
                    .get(name)
                    .or_else(|| scope.wildcard.get(name))
                    .is_some_and(|entries| {
                        entries
                            .iter()
                            .any(|(_, _, kind)| *kind == RawSymKind::Const)
                    })
            {
                scope.const_names.insert(name.clone());
            }
        }
    }

    let (crate_consts, visible_consts) =
        module_const_scopes(spec, graph, files, &file_scopes, crate_exports);

    let crate_types = CrateTypes {
        base_structs: &base_structs,
        base_enums: &base_enums,
        dep_pub_aliases_qualified: &dep_pub_aliases_qualified,
        raw_catalogs,
        crate_exports,
    };

    order_local_aliases(
        files,
        &alias_decls,
        &mentioned,
        &file_scopes,
        &crate_types,
        &visible_consts,
        &mut crate_local_aliases,
    );

    let mut bound_aliases: HashMap<String, (Type, Option<Expr>)> = HashMap::new();

    // 2c. Full parse of each file in crate `cname`.
    let mut parsed_files: Vec<(usize, Program)> = Vec::with_capacity(files.len());
    let mut source_files: Vec<(u32, PathBuf)> = Vec::with_capacity(files.len());

    for (file_idx, (tf, scope)) in files.iter().zip(file_scopes.iter()).enumerate() {
        source_files.push((tf.file_id, tf.path.clone()));
        let KnownTypes {
            structs: f_structs,
            enums: f_enums,
            aliases: f_aliases,
        } = augment_known_types_for_file(
            &crate_types,
            &crate_local_aliases,
            &mentioned[file_idx],
            scope,
        );
        let mut parser = Parser::with_known_types_and_file(
            tf.tokens.clone(),
            f_aliases,
            f_structs,
            f_enums,
            tf.file_id,
        );
        parser.bind_module_const_names(scope.const_names.iter().cloned());
        parser.bind_module_consts(visible_consts[file_idx].clone());
        parser.track_ranges(tf.ranges.clone());
        let prog = parser.parse_program_raw().map_err(|e| {
            unfoldable_const_error(
                &e,
                tf.file_id,
                spec,
                files,
                &file_scopes,
                raw_catalogs,
                source_map,
            )
            .unwrap_or_else(|| {
                let file = tf.path.to_string_lossy();
                let mut error = syntax_error(&e, false, &spec.name, &file);
                if let Some(name) = e
                    .split_once(": negative array ")
                    .and_then(|(_, rest)| rest.split('\'').nth(1))
                {
                    error.code = PkgErrorCode::ConstEval;
                    error.message =
                        format!("array length constant '{name}' must be a non-negative integer");
                    return error
                        .with_hint("use a valid non-negative integer for the array length");
                }
                let Some(snapshot) = source_map.snapshot(tf.file_id) else {
                    return error;
                };
                let hash = word_hash::sha256_hex(snapshot.text().as_bytes());
                let issue = parser.issue(e, snapshot, tf.path.to_str().unwrap_or_default(), &hash);
                crate::with_parse_issue(error, issue)
            })
        })?;
        reject_builtin_names(&prog, &spec.name, source_map)?;
        for ta in &prog.type_aliases {
            if let Some(bound) = parser.bound_alias(&ta.name) {
                bound_aliases.insert(ta.name.clone(), bound.clone());
            }
        }
        source_map.set_origins(tf.file_id, parser.into_origins().unwrap());
        parsed_files.push((file_idx, prog));
    }

    Ok(FrontEnd {
        file_scopes,
        parsed_files,
        source_files,
        bound_aliases,
        alias_nodes,
        crate_consts,
    })
}

#[cfg(test)]
mod tests {
    use crate::test_support::TempDir;
    use crate::{diagnostic_edits, PkgErrorCode, ResolvedWorkspace};
    use word_ast::Applicability;

    #[test]
    fn parse_edit_uses_the_failing_file_snapshot() {
        let dir = TempDir::new("mapped_parse");
        dir.write("Word.toml", "[workspace]\nmembers = [\"lib\"]\n");
        dir.write(
            "lib/Word.toml",
            "[package]\nname = \"lib\"\nkind = \"lib\"\n",
        );
        dir.write("lib/src/a.word", "fn ok() {}\n");
        let source = "fn f() -> i64 { ret (1 }\n";
        dir.write("lib/src/b.word", source);
        let err = ResolvedWorkspace::load(dir.path()).unwrap_err();
        assert_eq!(err.code, PkgErrorCode::ParseError);
        assert_eq!((err.line, err.col), (Some(1), Some(24)));
        let edits = diagnostic_edits(&err);
        assert_eq!(edits.len(), 1, "{err:?}");
        let edit = &edits[0];
        assert!(edit.file.ends_with("b.word"));
        assert_eq!(err.file.as_deref(), Some(edit.file.as_str()));
        assert_eq!(edit.source_sha256, word_hash::sha256_hex(source.as_bytes()));
        assert_eq!(
            (edit.start_byte, edit.end_byte, edit.start_col),
            (22, 22, 23)
        );
        assert_eq!(edit.replacement, ")");
        assert_eq!(edit.applicability, Applicability::Certain);
    }
}
