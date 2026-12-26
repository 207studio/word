use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fs;
use std::path::{Path, PathBuf};

use word_parse::lexer::{self, TokenKind};
use word_pkg::resolve::ResolvedWorkspace;
use word_pkg::{
    find_std_root, normalize_crate_ident, KitRoots, PkgError, PkgErrorCode, WorkspaceGraph,
};

use crate::source;

fn std_root_error(dir: &Path, origin: &str) -> PkgError {
    PkgError::new(
        PkgErrorCode::ManifestIo,
        format!("{} '{}' has no Word.toml", origin, dir.display()),
    )
    .with_hint("point `--std=DIR` (or WORD_STD) at the std workspace, e.g. std/word-std")
}

pub fn std_root(start: &Path, explicit: Option<&Path>) -> Result<Option<PathBuf>, PkgError> {
    let env_dir = env::var_os("WORD_STD")
        .filter(|v| !v.is_empty())
        .map(PathBuf::from);
    let chosen = explicit
        .map(|d| (d.to_path_buf(), "--std directory"))
        .or_else(|| env_dir.map(|d| (d, "WORD_STD directory")));
    if let Some((dir, origin)) = chosen {
        if !dir.join("Word.toml").is_file() {
            return Err(std_root_error(&dir, origin));
        }
    }
    let start = if start.as_os_str().is_empty() {
        Path::new(".")
    } else {
        start
    };
    Ok(find_std_root(start, explicit).map(|d| fs::canonicalize(&d).unwrap_or(d)))
}

pub struct LoadedWorkspace {
    pub ws: ResolvedWorkspace,
    pub std_used: Option<String>,
}

fn std_used(ws: &ResolvedWorkspace, root: Option<&Path>) -> Option<String> {
    let root = root?;
    ws.graph
        .crates
        .values()
        .any(|spec| fs::canonicalize(&spec.root_dir).is_ok_and(|dir| dir.starts_with(root)))
        .then(|| root.display().to_string())
}

pub fn workspace(
    dir: &Path,
    target: &str,
    explicit: Option<&Path>,
) -> Result<LoadedWorkspace, PkgError> {
    let root = std_root(dir, explicit)?;
    let graph = workspace_graph(dir, target, root.as_deref())?;
    let ws = ResolvedWorkspace::from_graph(graph)?;
    let std_used = std_used(&ws, root.as_deref());
    Ok(LoadedWorkspace { ws, std_used })
}

pub fn workspace_graph(
    dir: &Path,
    target: &str,
    std_root: Option<&Path>,
) -> Result<WorkspaceGraph, PkgError> {
    Ok(WorkspaceGraph::load_with_kits(
        dir,
        target,
        std_root,
        kit_roots()?,
    )?)
}

fn kit_roots() -> Result<KitRoots, PkgError> {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let Ok(repo) = fs::canonicalize(repo) else {
        return Ok(KitRoots::default());
    };
    let package = |relative: &str| {
        let dir = repo.join(relative);
        match fs::canonicalize(&dir) {
            Ok(path) if path == dir => Ok(Some(path)),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
            _ => Err(PkgError::new(
                PkgErrorCode::ManifestIo,
                format!("invalid canonical kit directory {}", dir.display()),
            )),
        }
    };
    Ok(KitRoots {
        ui_core: package("std/word-ui/crates/word-ui-core")?,
        pal: package("std/word-pal/crates/word-pal")?,
    })
}

pub fn pal_constructors(ws: &ResolvedWorkspace) -> word_cap::pal::Constructors {
    if ws.graph.is_kit("word-pal") {
        word_cap::pal::constructors(&ws.crates["word-pal"].resolved_program)
    } else {
        Default::default()
    }
}

fn entry_uses(src: &str) -> Option<(Vec<String>, bool)> {
    let tokens = lexer::tokenize_with_file(src, 0).ok()?;
    let uses = tokens
        .windows(2)
        .filter(|w| w[0].kind == TokenKind::Use)
        .filter_map(|w| match &w[1].kind {
            TokenKind::Ident(name) => Some(normalize_crate_ident(name)),
            _ => None,
        })
        .collect();
    Some((uses, tokens.iter().any(|t| t.kind == TokenKind::Import)))
}

fn std_crate_idents(root: &Path) -> BTreeSet<String> {
    fs::read_dir(root.join("crates"))
        .into_iter()
        .flatten()
        .flatten()
        .filter(|e| e.path().join("Word.toml").is_file())
        .filter_map(|e| e.file_name().to_str().map(normalize_crate_ident))
        .collect()
}

pub fn uses_std(text: &str, root: &Path) -> bool {
    let Some((uses, _)) = entry_uses(text) else {
        return false;
    };
    let names = std_crate_idents(root);
    uses.iter().any(|name| names.contains(name))
}

pub fn single_file(
    file: &str,
    target: &str,
    explicit: Option<&Path>,
) -> Result<Option<LoadedWorkspace>, PkgError> {
    single_input(file, target, explicit, None)
}

pub fn single_input(
    file: &str,
    target: &str,
    explicit: Option<&Path>,
    replacement: Option<&str>,
) -> Result<Option<LoadedWorkspace>, PkgError> {
    let entry = Path::new(file);
    let original = if replacement.is_none() {
        source::read(entry).ok()
    } else {
        None
    };
    let Some((uses, has_import)) = replacement.or(original.as_deref()).and_then(entry_uses) else {
        return Ok(None);
    };
    if uses.is_empty() {
        return Ok(None);
    }
    let parent = entry.parent().unwrap_or(Path::new("."));
    let Some(root) = std_root(parent, explicit)? else {
        if !has_import && uses.iter().any(|u| u.starts_with("std_")) {
            return Err(PkgError::new(
                PkgErrorCode::DepMissing,
                "source file uses a std crate but no std root was found",
            )
            .with_file(file)
            .with_hint("pass `--std=DIR` or set WORD_STD to the std workspace"));
        }
        return Ok(None);
    };
    let std_names = std_crate_idents(&root);
    if !uses.iter().any(|u| std_names.contains(u)) {
        return Ok(None);
    }
    let mut ws = match replacement {
        Some(text) => ResolvedWorkspace::from_single_source(entry, target, &root, text)?,
        None => {
            let (entry, spool) = source::reopenable(entry)
                .map_err(|e| PkgError::new(PkgErrorCode::ManifestIo, e).with_file(file))?;
            let mut ws = ResolvedWorkspace::from_single_file(&entry, target, &root).map_err(
                |mut error| {
                    if spool.is_some()
                        && error.file.as_deref().is_some_and(|name| {
                            Path::new(name) == entry
                                || fs::canonicalize(&entry).is_ok_and(|p| p == Path::new(name))
                        })
                    {
                        error.file = Some(file.to_owned());
                        error.edits.clear();
                    }
                    error
                },
            )?;
            if spool.is_some() {
                ws.source_map.remap_path(&entry.display().to_string(), file);
                if let Ok(canon) = fs::canonicalize(&entry) {
                    ws.source_map.remap_path(&canon.display().to_string(), file);
                }
            }
            ws
        }
    };
    let std_used = std_used(&ws, Some(&root));
    ws.graph.root_dir = PathBuf::from(".");
    Ok(Some(LoadedWorkspace { ws, std_used }))
}

pub fn declarations(
    file: &str,
    target: &str,
    explicit: Option<&Path>,
) -> Result<word_ast::Program, crate::LoadError> {
    match single_file(file, target, explicit).map_err(crate::LoadError::pkg)? {
        Some(mut loaded) => Ok(loaded.ws.crates.remove("root").unwrap().resolved_program),
        None => crate::load_program_with_imports(file).map(|(program, _)| program),
    }
}

pub fn sealed_sets(ws: &ResolvedWorkspace) -> BTreeMap<String, BTreeSet<String>> {
    ws.graph
        .crates
        .values()
        .filter(|s| !s.sealed_effects.is_empty())
        .map(|s| (s.name.clone(), s.sealed_effects.clone()))
        .collect()
}
