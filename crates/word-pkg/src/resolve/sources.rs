use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::fs;
use std::path::{Path, PathBuf};

use word_ast::ast::Span;
use word_ast::sourcemap::SourceMap;
use word_parse::lexer::{tokenize_with_issues, TokenKind};

use super::errors::{span_error, syntax_error};
use super::scan::scan_top_level_symbols;
use super::symbols::{RawCatalog, TokenizedFile};
use crate::graph::{check_target_name, std_crate_dirs, Assembly, CrateSpec, WorkspaceGraph};
use crate::manifest::{is_safe_relative_subpath, CrateKind, DepSpec};
use crate::{normalize_crate_ident, PkgError, PkgErrorCode};

pub(super) fn checked_entry(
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

pub(super) fn discover_crate_source_files(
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
        files
            .extend(extra.filter(|x| fs::canonicalize(x).ok() != fs::canonicalize(&files[0]).ok()));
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
        .with_hint(format!(
            "add at least one `.word` source file in {}",
            src_dir.display()
        )));
    }

    Ok(files.into_iter().map(|(_, p)| p).collect())
}

pub(super) fn collect_word_files(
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
                if entry
                    .file_type()
                    .map_err(|e| io_error("inspect", &path, e))?
                    .is_symlink()
                {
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

pub fn selected_sources(graph: &WorkspaceGraph) -> Result<Vec<PathBuf>, PkgError> {
    let mut files = Vec::new();
    for name in &graph.topo_order {
        files.extend(discover_crate_source_files(
            &graph.crates[name],
            &graph.target,
        )?);
    }
    Ok(files)
}

pub fn single_file_graph(
    entry: &Path,
    target: &str,
    std_root: &Path,
    source: &str,
) -> Result<WorkspaceGraph, PkgError> {
    check_target_name(target)?;
    let fail = |message: String| {
        PkgError::new(PkgErrorCode::InvalidEntry, message).with_file(entry.display().to_string())
    };
    let io = |e: std::io::Error| fail(format!("failed to read source file: {}", e));
    let mut path = entry.to_path_buf();
    if fs::symlink_metadata(&path)
        .map_err(io)?
        .file_type()
        .is_symlink()
    {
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

    let path_str = path.display().to_string();
    let (tokens, _) =
        tokenize_with_issues(source, 0).map_err(|issue| lexical_error(issue, "root", &path_str))?;
    if let Some(tok) = tokens.iter().find(|t| t.kind == TokenKind::Import) {
        let mut err = fail(
            "`import \"...\"` is not supported in a single file that uses std crates".to_string(),
        )
        .with_crate("root")
        .with_hint("create a workspace with Word.toml and `use` the imported crate");
        err.line = Some(tok.span.line);
        err.col = Some(tok.span.col);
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
        pal: None,
        link: None,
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
        kits: Default::default(),
        target: target.to_string(),
    })
    .map_err(Into::into)
}

fn lexical_error(issue: word_parse::ParseIssue, name: &str, path: &str) -> PkgError {
    crate::with_parse_issue(syntax_error(&issue.message, true, name, path), issue)
}

pub(super) fn resolve_declared_dep_crate(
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

pub(super) type TokenizedWorkspace = (
    BTreeMap<String, Vec<TokenizedFile>>,
    BTreeMap<String, RawCatalog>,
);

fn canonical_source(path: &Path) -> Result<PathBuf, PkgError> {
    fs::canonicalize(path).map_err(|e| {
        PkgError::new(
            PkgErrorCode::ManifestIo,
            format!("cannot resolve source: {e}"),
        )
        .with_file(path.display().to_string())
    })
}

pub(super) fn tokenize_workspace(
    graph: &WorkspaceGraph,
    source_map: &mut SourceMap,
    overlay: Option<(&Path, &str)>,
) -> Result<TokenizedWorkspace, PkgError> {
    // Phase 1: Discover and tokenize all source files for every crate in topological order,
    // and build a lightweight raw symbol catalog across the workspace so that even illegal
    // cross-crate references parse cleanly into AST nodes and receive exact diagnostic codes.
    let mut tokenized_crates: BTreeMap<String, Vec<TokenizedFile>> = BTreeMap::new();
    let mut raw_catalogs: BTreeMap<String, RawCatalog> = BTreeMap::new();
    let overlay = overlay
        .map(|(entry, text)| canonical_source(entry).map(|path| (path, text)))
        .transpose()?;
    let mut replaced = false;

    for cname in &graph.topo_order {
        let spec = &graph.crates[cname];
        let paths = discover_crate_source_files(spec, &graph.target)?;
        let mut files = Vec::with_capacity(paths.len());
        let mut catalog = RawCatalog::default();

        for path in paths {
            let path_str = path.display().to_string();
            let replacement = match &overlay {
                Some((entry, text)) if canonical_source(&path)? == *entry => {
                    if replaced {
                        return Err(PkgError::new(
                            PkgErrorCode::InvalidEntry,
                            "source is selected more than once",
                        )
                        .with_file(&path_str));
                    }
                    replaced = true;
                    Some(*text)
                }
                _ => None,
            };
            let file_id = if let Some(text) = replacement {
                source_map.add_source(&spec.name, &path_str, text)
            } else {
                let src = fs::read_to_string(&path).map_err(|e| {
                    PkgError::new(
                        PkgErrorCode::ManifestIo,
                        format!("failed to read source file: {}", e),
                    )
                    .with_crate(&spec.name)
                    .with_file(&path_str)
                })?;
                source_map.add_source(&spec.name, &path_str, src)
            };
            let snapshot = source_map.snapshot(file_id).unwrap();
            let (tokens, ranges) = tokenize_with_issues(snapshot.text(), file_id)
                .map_err(|issue| lexical_error(issue, &spec.name, &path_str))?;

            let raw_uses = scan_top_level_symbols(&tokens, &mut catalog);
            files.push(TokenizedFile {
                file_id,
                path,
                tokens,
                ranges,
                raw_uses,
            });
        }

        tokenized_crates.insert(cname.clone(), files);
        raw_catalogs.insert(cname.clone(), catalog);
    }

    if let Some((path, _)) = overlay.filter(|_| !replaced) {
        return Err(PkgError::new(
            PkgErrorCode::InvalidEntry,
            "source is not selected by the workspace for this target",
        )
        .with_file(path.display().to_string()));
    }
    Ok((tokenized_crates, raw_catalogs))
}
