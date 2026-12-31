use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

use word_parse::lexer::{self, TokenKind};
use word_pkg::resolve::ResolvedWorkspace;
use word_pkg::{normalize_crate_ident, KitRoots, PkgError, PkgErrorCode, WorkspaceGraph};

use crate::source;

static OVERRIDES: OnceLock<KitRoots> = OnceLock::new();

pub fn take_kit_flags(args: &[String]) -> Result<Vec<String>, String> {
    let mut roots = KitRoots::default();
    let mut rest = Vec::with_capacity(args.len());
    let mut iter = args.iter();
    while let Some(arg) = iter.next() {
        if arg == "--" {
            rest.push(arg.clone());
            rest.extend(iter.cloned());
            break;
        }
        let (flag, value) = arg
            .split_once('=')
            .map_or((arg.as_str(), None), |(k, v)| (k, Some(v)));
        let slot = match flag {
            "--pal" => &mut roots.pal,
            "--ui" => &mut roots.ui_core,
            _ => {
                rest.push(arg.clone());
                continue;
            }
        };
        let dir = value
            .or_else(|| iter.next().map(String::as_str))
            .filter(|dir| !dir.is_empty() && !dir.starts_with("--"))
            .ok_or_else(|| format!("missing value for `{flag}`"))?;
        *slot = Some(PathBuf::from(dir));
    }
    OVERRIDES
        .set(roots)
        .expect("one workspace command per process");
    Ok(rest)
}

struct Kit {
    flag: &'static str,
    variable: &'static str,
    workspace: &'static str,
    package: Option<&'static str>,
}

impl Kit {
    fn locate(&self, start: &Path, std_root: Option<&Path>) -> Option<PathBuf> {
        let exe = env::current_exe().ok();
        let bin = exe.as_deref().and_then(Path::parent);
        let prefix = bin.filter(|p| p.ends_with("bin")).and_then(Path::parent);
        let installed = [
            bin.map(|p| p.join("std")),
            prefix.map(|p| p.join("std")),
            prefix.map(|p| p.join("share/word/std")),
            prefix.map(|p| p.join("share/word")),
        ];
        let under = |base: PathBuf| {
            let dir = base.join(self.workspace);
            dir.join("Word.toml").is_file().then_some(dir)
        };
        installed
            .into_iter()
            .flatten()
            .find_map(under)
            .or_else(|| {
                let start = if start.as_os_str().is_empty() {
                    Path::new(".")
                } else {
                    start
                };
                let root = fs::canonicalize(start).ok()?;
                root.ancestors()
                    .find_map(|dir| under(dir.join("std")))
                    .or_else(|| {
                        (root.ends_with(self.workspace)
                            && root.join("crates").is_dir()
                            && root.join("Word.toml").is_file())
                        .then_some(root)
                    })
            })
            .or_else(|| under(std_root?.parent()?.to_owned()))
    }

    fn discover(
        &self,
        start: &Path,
        explicit: Option<&Path>,
        std_root: Option<&Path>,
    ) -> Result<Option<PathBuf>, PkgError> {
        let selected = explicit.map(|p| (p.to_owned(), self.flag)).or_else(|| {
            env::var_os(self.variable)
                .filter(|v| !v.is_empty())
                .map(|v| (PathBuf::from(v), self.variable))
        });
        let Some((mut path, origin)) = selected.or_else(|| {
            self.locate(start, std_root)
                .map(|dir| (dir, self.workspace))
        }) else {
            return Ok(None);
        };
        if let Some(name) = self.package {
            if path.join("crates").is_dir() {
                path = path.join("crates").join(name);
            }
            if path.is_symlink() {
                return Err(PkgError::new(
                    PkgErrorCode::ManifestIo,
                    format!("kit root {} cannot be a symlink", path.display()),
                ));
            }
        }
        if path.as_os_str().is_empty() || !path.join("Word.toml").is_file() {
            return Err(PkgError::new(
                PkgErrorCode::ManifestIo,
                format!("{origin} directory '{}' has no Word.toml", path.display()),
            )
            .with_hint(format!(
                "point `{}=DIR` (or {}) at std/{}",
                self.flag, self.variable, self.workspace
            )));
        }
        fs::canonicalize(&path).map(Some).map_err(|e| {
            PkgError::new(
                PkgErrorCode::ManifestIo,
                format!("invalid {origin} directory {}: {e}", path.display()),
            )
        })
    }
}

pub fn std_root(start: &Path, explicit: Option<&Path>) -> Result<Option<PathBuf>, PkgError> {
    Kit {
        flag: "--std",
        variable: "WORD_STD",
        workspace: "word-std",
        package: None,
    }
    .discover(start, explicit, None)
}

pub struct LoadedWorkspace {
    pub ws: ResolvedWorkspace,
    pub std_used: Option<String>,
}

pub(crate) fn std_used(graph: &WorkspaceGraph, root: Option<&Path>) -> Option<String> {
    let root = root?;
    graph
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
    let std_used = std_used(&ws.graph, root.as_deref());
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
        kit_roots(dir, std_root)?,
    )?)
}

fn kit_roots(dir: &Path, std_root: Option<&Path>) -> Result<KitRoots, PkgError> {
    let flags = OVERRIDES.get_or_init(KitRoots::default);
    let pal = Kit {
        flag: "--pal",
        variable: "WORD_PAL",
        workspace: "word-pal",
        package: Some("word-pal"),
    };
    let ui = Kit {
        flag: "--ui",
        variable: "WORD_UI",
        workspace: "word-ui",
        package: Some("word-ui-core"),
    };
    Ok(KitRoots {
        pal: pal.discover(dir, flags.pal.as_deref(), std_root)?,
        ui_core: ui.discover(dir, flags.ui_core.as_deref(), std_root)?,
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
    let std_used = std_used(&ws.graph, Some(&root));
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
