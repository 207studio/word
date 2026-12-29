use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Component, Path, PathBuf};

use crate::{is_valid_crate_name, PkgError, PkgErrorCode};

/// Crate artifact kind.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CrateKind {
    Lib,
    Bin,
}

/// Workspace root `[workspace]` configuration.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WorkspaceManifest {
    pub members: Vec<String>,
    pub trusted_seals: BTreeSet<String>,
}

pub const TARGET_NAMES: [&str; 8] = [
    "linux-x64",
    "linux-arm64",
    "android-arm64",
    "macos-arm64",
    "ios-arm64",
    "windows-x64",
    "wasm32",
    "baremetal-x64",
];

pub fn check_target_name(target: &str) -> Result<(), PkgError> {
    if TARGET_NAMES.contains(&target) {
        return Ok(());
    }
    Err(PkgError::new(
        PkgErrorCode::TargetUnsupported,
        format!("unknown target '{}'", target),
    )
    .with_hint(format!("supported targets are {}", TARGET_NAMES.join(", "))))
}

fn check_manifest_target(
    target: &str,
    place: &str,
    file: Option<&str>,
    line: Option<usize>,
) -> Result<(), PkgError> {
    check_target_name(target).map_err(|mut e| {
        e.code = PkgErrorCode::ManifestParse;
        e.message = format!("{} in {place}", e.message);
        e.file = file.map(str::to_string);
        e.line = line;
        e
    })
}

const SEALABLE_EFFECTS: [&str; 3] = ["raw_mem", "ffi", "sync"];

/// Dependency specification declared via `deps = [...]` or `[dependencies]`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DepSpec {
    pub name: String,
    pub path: Option<PathBuf>,
}

/// Package `Word.toml` configuration.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PackageManifest {
    pub name: String,
    pub kind: CrateKind,
    pub entry: Option<PathBuf>,
    /// Supported compilation targets. `None` means all targets are supported.
    pub targets: Option<BTreeSet<String>>,
    /// Explicit capability/effect budget.
    /// - `Some(empty)` enforces a strictly pure crate (no effects allowed).
    /// - `Some(set)` enforces the exact effect allowlist.
    /// - `None` indicates no manifest override was specified.
    pub allowed_effects: Option<BTreeSet<String>>,
    /// Direct dependencies keyed deterministically by declared name.
    pub deps: BTreeMap<String, DepSpec>,
    pub sealed_effects: BTreeSet<String>,
    pub target_entries: BTreeMap<String, PathBuf>,
    pub pal: Option<PalManifest>,
    pub link: Option<LinkManifest>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LinkManifest {
    pub libs: Vec<String>,
    pub search: Vec<PathBuf>,
}

/// Parsed contents of a `Word.toml` file (may contain `[workspace]`, `[package]`/`[crate]`, or both).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ManifestFile {
    pub workspace: Option<WorkspaceManifest>,
    pub package: Option<PackageManifest>,
}

pub(crate) fn canonical_in_workspace(
    path: &Path,
    canon_root: &Path,
    kind: &str,
    manifest: &Path,
) -> Result<PathBuf, PkgError> {
    let canonical = fs::canonicalize(path).map_err(|e| {
        PkgError::new(
            PkgErrorCode::ManifestIo,
            format!("failed to canonicalize {kind} {}: {e}", path.display()),
        )
        .with_file(manifest.display().to_string())
    })?;
    if !canonical.starts_with(canon_root) {
        return Err(PkgError::new(
            PkgErrorCode::ManifestIo,
            format!(
                "{kind} '{}' resolves outside workspace root {}",
                path.display(),
                canon_root.display()
            ),
        )
        .with_file(manifest.display().to_string()));
    }
    Ok(canonical)
}

pub(crate) fn manifest_is_file(path: &Path) -> Result<bool, PkgError> {
    match fs::symlink_metadata(path) {
        Ok(meta) if meta.is_symlink() => Err(PkgError::new(
            PkgErrorCode::ManifestIo,
            "Word.toml must not be a symlink",
        )
        .with_file(path.display().to_string())),
        Ok(meta) => Ok(meta.is_file()),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(false),
        Err(e) => Err(PkgError::new(
            PkgErrorCode::ManifestIo,
            format!("failed to inspect manifest: {e}"),
        )
        .with_file(path.display().to_string())),
    }
}

impl ManifestFile {
    /// Loads and parses a `Word.toml` file from disk.
    pub fn load(manifest_path: &Path) -> Result<Self, PkgError> {
        let dir = manifest_path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new("."));
        let root = fs::canonicalize(dir).map_err(|e| {
            PkgError::new(
                PkgErrorCode::ManifestIo,
                format!("failed to open manifest directory: {e}"),
            )
            .with_file(manifest_path.display().to_string())
        })?;
        Self::load_in(manifest_path, &root)
    }

    pub(crate) fn load_in(manifest_path: &Path, canon_root: &Path) -> Result<Self, PkgError> {
        if !manifest_is_file(manifest_path)? {
            return Err(PkgError::new(
                PkgErrorCode::ManifestIo,
                "expected a regular Word.toml file",
            )
            .with_file(manifest_path.display().to_string()));
        }
        let path = canonical_in_workspace(manifest_path, canon_root, "manifest", manifest_path)?;
        let src = fs::read_to_string(path).map_err(|e| {
            PkgError::new(
                PkgErrorCode::ManifestIo,
                format!("failed to read manifest: {}", e),
            )
            .with_file(manifest_path.display().to_string())
            .with_hint("ensure Word.toml exists and is readable")
        })?;
        parse_manifest(&src, manifest_path.parent(), Some(manifest_path))
    }
}

const WORKSPACE_KEYS: &[&str] = &["members", "trusted_seals"];
const PACKAGE_KEYS: &[&str] = &[
    "name",
    "kind",
    "entry",
    "targets",
    "allowed_effects",
    "sealed_effects",
    "deps",
    "version",
    "edition",
];
const TARGET_KEYS: &[&str] = &["entry"];
const DEPENDENCY_KEYS: &[&str] = &["path"];

fn validate_keys<'a>(
    section: &str,
    keys: impl Iterator<Item = (&'a str, usize)>,
    allowed: &[&str],
    file: Option<&str>,
) -> Result<(), PkgError> {
    for (key, line) in keys {
        if !allowed.contains(&key) {
            return Err(make_parse_err(
                file,
                Some(line),
                &format!("unknown key `{key}` in `[{section}]`"),
                &format!("allowed keys are `{}`", allowed.join("`, `")),
            ));
        }
    }
    Ok(())
}

fn validate_manifest_keys(doc: &TomlDoc, file: Option<&str>) -> Result<(), PkgError> {
    let sections = doc
        .sections
        .iter()
        .map(|(name, table)| (name.as_str(), table));
    for (section, table) in sections.chain([("package", &doc.root)]) {
        let allowed = match section {
            "workspace" => WORKSPACE_KEYS,
            "link" => &["libs", "search"],
            "pal" => &["abi", "app", "fonts", "assets", "services"],
            "package" | "crate" => PACKAGE_KEYS,
            "dependencies" => continue,
            name if name.starts_with("target.") => TARGET_KEYS,
            _ => {
                return Err(make_parse_err(
                    file,
                    None,
                    &format!("unknown manifest section `[{section}]`"),
                    "supported sections are `[workspace]`, `[package]`, `[crate]`, `[dependencies]`, `[target.*]`, `[pal]`, `[link]`",
                ));
            }
        };
        validate_keys(
            section,
            table.iter().map(|(k, (_, line))| (k.as_str(), *line)),
            allowed,
            file,
        )?;
    }
    Ok(())
}

/// Parses a `Word.toml` string (supports `[workspace]`, `[package]`, `[crate]`, `[dependencies]`,
/// and compact headerless 3-line package manifests).
pub fn parse_manifest(
    src: &str,
    crate_dir: Option<&Path>,
    manifest_path: Option<&Path>,
) -> Result<ManifestFile, PkgError> {
    let file_str = manifest_path.map(|p| p.display().to_string());
    let doc = parse_toml_doc(src, file_str.as_deref())?;
    validate_manifest_keys(&doc, file_str.as_deref())?;

    let mut workspace: Option<WorkspaceManifest> = None;
    if let Some(ws_tbl) = doc.sections.get("workspace") {
        let members = match ws_tbl.get("members") {
            Some((TomlValue::Array(items), _)) => {
                let mut out = Vec::with_capacity(items.len());
                let members_line = ws_tbl.get("members").map(|(_, l)| *l);
                for item in items {
                    match item {
                        TomlValue::Str(s) => {
                            let trimmed = s.trim();
                            if trimmed.is_empty() || !is_safe_relative_subpath(Path::new(trimmed)) {
                                return Err(make_parse_err(
                                    file_str.as_deref(),
                                    members_line,
                                    &format!(
                                        "invalid workspace member path '{}': must be a relative path inside the workspace without '..'",
                                        s
                                    ),
                                    "use workspace-relative paths such as `members = [\"crates/*\"]`",
                                ));
                            }
                            out.push(s.clone());
                        }
                        _ => {
                            return Err(make_parse_err(
                                file_str.as_deref(),
                                members_line,
                                "`workspace.members` must be an array of strings",
                                "use `members = [\"crates/*\"]`",
                            ));
                        }
                    }
                }
                out
            }
            Some((_, line)) => {
                return Err(make_parse_err(
                    file_str.as_deref(),
                    Some(*line),
                    "`workspace.members` must be an array of strings",
                    "use `members = [\"crates/*\"]`",
                ));
            }
            None => {
                return Err(make_parse_err(
                    file_str.as_deref(),
                    None,
                    "`[workspace]` is missing required key `members`",
                    "add `members = [\"crates/*\"]` under `[workspace]`",
                ));
            }
        };
        let trusted_seals = match ws_tbl.get("trusted_seals") {
            Some((val, line)) => {
                expect_string_set(val, "trusted_seals", file_str.as_deref(), *line)?
            }
            None => BTreeSet::new(),
        };
        workspace = Some(WorkspaceManifest {
            members,
            trusted_seals,
        });
    }

    // Collect package keys from `[package]`, `[crate]`, or top-level (compact 3-line style).
    let has_package_section = doc.sections.contains_key("package");
    let has_crate_section = doc.sections.contains_key("crate");
    if has_package_section && has_crate_section {
        return Err(make_parse_err(
            file_str.as_deref(),
            None,
            "manifest cannot define both `[package]` and `[crate]` sections",
            "use either `[package]` or `[crate]`",
        ));
    }

    let pkg_tbl_opt = if has_package_section {
        doc.sections.get("package")
    } else if has_crate_section {
        doc.sections.get("crate")
    } else if !doc.root.is_empty() {
        Some(&doc.root)
    } else {
        None
    };

    if (has_package_section || has_crate_section) && !doc.root.is_empty() {
        let line = doc.root.values().next().map(|(_, l)| *l);
        return Err(make_parse_err(
            file_str.as_deref(),
            line,
            "unexpected top-level keys alongside `[package]`/`[crate]` section",
            "move package keys under `[package]` or `[crate]`",
        ));
    }

    let dep_tbl = doc.sections.get("dependencies");

    let mut target_entries = BTreeMap::new();
    for (sec, table) in &doc.sections {
        let Some(target) = sec.strip_prefix("target.") else {
            continue;
        };
        let (name, entry) = parse_target_section(target, table, file_str.as_deref())?;
        target_entries.insert(name, entry);
    }
    if !target_entries.is_empty() && pkg_tbl_opt.is_none() {
        return Err(make_parse_err(
            file_str.as_deref(),
            None,
            "`[target.*]` specified without a `[package]` or `[crate]` definition",
            "add `[package]` with `name = \"...\"`",
        ));
    }

    let package = if let Some(pkg_tbl) = pkg_tbl_opt {
        let mut pkg = build_package_manifest(pkg_tbl, dep_tbl, crate_dir, file_str.as_deref())?;
        pkg.target_entries = target_entries;
        if let Some(table) = doc.sections.get("link") {
            pkg.link = Some(parse_link(table, crate_dir, file_str.as_deref())?);
        }
        if let Some(table) = doc.sections.get("pal") {
            pkg.pal = Some(parse_pal(table, &pkg, file_str.as_deref())?);
        }
        Some(pkg)
    } else if doc.sections.contains_key("link") {
        return Err(make_parse_err(
            file_str.as_deref(),
            None,
            "`[link]` requires a package",
            "put `[link]` in a package manifest",
        ));
    } else if doc.sections.contains_key("pal") {
        return Err(make_parse_err(
            file_str.as_deref(),
            None,
            "`[pal]` requires a package",
            "put `[pal]` in a library manifest",
        ));
    } else if dep_tbl.is_some() {
        return Err(make_parse_err(
            file_str.as_deref(),
            None,
            "`[dependencies]` specified without a `[package]` or `[crate]` definition",
            "add `[package]` with `name = \"...\"`",
        ));
    } else {
        None
    };

    if workspace.is_none() && package.is_none() {
        return Err(make_parse_err(
            file_str.as_deref(),
            None,
            "empty Word.toml manifest",
            "define `[workspace]` or `[package]` with `name = \"...\"`",
        ));
    }

    Ok(ManifestFile { workspace, package })
}

const PAL_SERVICES: [&str; 7] = [
    "timer",
    "read",
    "write",
    "net",
    "clipboard",
    "image",
    "window",
];

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PalManifest {
    pub abi: i64,
    pub app: String,
    pub fonts: BTreeMap<i64, String>,
    pub assets: BTreeMap<i64, String>,
    pub services: BTreeSet<String>,
}

impl PalManifest {
    pub fn grants(&self, verified: &BTreeSet<String>) -> i64 {
        PAL_SERVICES
            .iter()
            .enumerate()
            .filter(|(_, service)| {
                self.services.contains(**service) && verified.contains(**service)
            })
            .filter(|(_, service)| **service != "image" || !self.assets.is_empty())
            .fold(0, |bits, (index, _)| bits | (1 << index))
    }
}

pub fn valid_link_search(value: &str) -> bool {
    !value.trim().is_empty() && !value.starts_with(['-', '@']) && !value.contains('\0')
}

pub fn valid_link_lib(value: &str) -> bool {
    valid_link_search(value) && !value.contains(char::is_whitespace)
}

fn parse_link(
    table: &BTreeMap<String, (TomlValue, usize)>,
    crate_dir: Option<&Path>,
    file: Option<&str>,
) -> Result<LinkManifest, PkgError> {
    let list = |key: &str, valid: fn(&str) -> bool, hint: &str| {
        let Some((value, line)) = table.get(key) else {
            return Ok(Vec::new());
        };
        let items = expect_string_list(value, key, file, *line)?;
        if items.iter().any(|s| !valid(s)) {
            return Err(make_parse_err(
                file,
                Some(*line),
                &format!("invalid value in [link].{key}"),
                hint,
            ));
        }
        Ok(items)
    };
    let libs = list(
        "libs",
        valid_link_lib,
        "use non-empty library names without whitespace, NUL or a leading '-' or '@'",
    )?;
    let search = list(
        "search",
        valid_link_search,
        "use non-empty directories without NUL or a leading '-' or '@'",
    )?
    .into_iter()
    .map(|path| crate_dir.unwrap_or(Path::new("")).join(path))
    .collect();
    Ok(LinkManifest { libs, search })
}

fn parse_pal(
    table: &BTreeMap<String, (TomlValue, usize)>,
    pkg: &PackageManifest,
    file: Option<&str>,
) -> Result<PalManifest, PkgError> {
    let error = |key: &str, hint: &str| {
        make_parse_err(
            file,
            table.get(key).map(|(_, line)| *line),
            &format!("missing or invalid `[pal].{key}`"),
            hint,
        )
    };
    if pkg.kind != CrateKind::Lib || !pkg.sealed_effects.is_empty() {
        return Err(error("app", "use a library with no sealed effects"));
    }
    if !matches!(table.get("abi"), Some((TomlValue::Int(1), _))) {
        return Err(error("abi", "use integer ABI version 1"));
    }
    let Some((TomlValue::Str(app), _)) = table.get("app") else {
        return Err(error("app", "use the package name"));
    };
    if app != &pkg.name {
        return Err(error("app", "use the package name"));
    }
    let list = |key: &str| {
        let (value, line) = table
            .get(key)
            .ok_or_else(|| error(key, "use a string array, or [] if empty"))?;
        expect_string_list(value, key, file, *line)
    };
    let slots = |key: &str, max: i64| {
        let mut result = BTreeMap::new();
        for item in list(key)? {
            let invalid = || {
                error(
                    key,
                    &format!("expected unique slot:name entries with slot in 1..={max}"),
                )
            };
            let (slot, name) = item.split_once(':').ok_or_else(invalid)?;
            let id = slot.parse::<i64>().map_err(|_| invalid())?;
            if !(1..=max).contains(&id)
                || slot != id.to_string()
                || !is_valid_crate_name(name)
                || result.insert(id, name.to_owned()).is_some()
            {
                return Err(invalid());
            }
        }
        Ok(result)
    };
    let mut services = BTreeSet::new();
    for service in list("services")? {
        if !PAL_SERVICES.contains(&service.as_str()) || !services.insert(service) {
            return Err(error(
                "services",
                &format!("use unique services from {}", PAL_SERVICES.join(", ")),
            ));
        }
    }
    Ok(PalManifest {
        abi: 1,
        app: app.clone(),
        fonts: slots("fonts", 32767)?,
        assets: slots("assets", i64::MAX)?,
        services,
    })
}

fn parse_target_section(
    target: &str,
    table: &BTreeMap<String, (TomlValue, usize)>,
    file_str: Option<&str>,
) -> Result<(String, PathBuf), PkgError> {
    check_manifest_target(
        target,
        &format!("section `[target.{}]`", target),
        file_str,
        None,
    )?;
    match table.get("entry") {
        Some((TomlValue::Str(s), line)) => {
            let path = PathBuf::from(s);
            if s.trim().is_empty() || !is_safe_relative_subpath(&path) {
                return Err(make_parse_err(
                    file_str,
                    Some(*line),
                    &format!(
                        "`entry` path '{}' must be a relative path within the crate directory without '..'",
                        s
                    ),
                    "use a crate-relative path such as `entry = \"src/linux.word\"`",
                ));
            }
            Ok((target.to_string(), path))
        }
        _ => Err(make_parse_err(
            file_str,
            None,
            &format!("`[target.{}]` requires a string `entry`", target),
            "use `entry = \"src/linux.word\"`",
        )),
    }
}

/// Returns `true` iff `p` is a relative path containing no `..`, root dir, or platform prefix.
pub fn is_safe_relative_subpath(p: &Path) -> bool {
    if p.is_absolute() {
        return false;
    }
    !p.components().any(|c| {
        matches!(
            c,
            Component::ParentDir | Component::RootDir | Component::Prefix(_)
        )
    })
}

/// Expands workspace `members` patterns (supports explicit paths, `dir/*`, `*`, and `dir/prefix*suffix`)
/// into a deterministically sorted, deduplicated list of crate root directories.
pub fn expand_workspace_members(
    workspace_root: &Path,
    members: &[String],
) -> Result<Vec<PathBuf>, PkgError> {
    let ws_manifest = workspace_root.join("Word.toml");
    let ws_manifest_str = ws_manifest.display().to_string();
    let canon_root = fs::canonicalize(workspace_root).map_err(|e| {
        PkgError::new(
            PkgErrorCode::ManifestIo,
            format!(
                "failed to canonicalize workspace root {}: {}",
                workspace_root.display(),
                e
            ),
        )
        .with_file(&ws_manifest_str)
    })?;

    let mut dirs = BTreeSet::new();

    for pattern in members {
        let trimmed = pattern.trim().trim_end_matches('/');
        if trimmed.is_empty() {
            return Err(PkgError::new(
                PkgErrorCode::ManifestParse,
                "empty member path in `[workspace].members`",
            )
            .with_file(&ws_manifest_str)
            .with_hint("specify a directory path or glob such as `crates/*`"));
        }
        if !is_safe_relative_subpath(Path::new(trimmed)) {
            return Err(PkgError::new(
                PkgErrorCode::ManifestParse,
                format!(
                    "invalid workspace member path '{}': must be a relative path inside the workspace without '..'",
                    pattern
                ),
            )
            .with_file(&ws_manifest_str)
            .with_hint("use workspace-relative paths such as `crates/*`"));
        }

        if trimmed.contains('*') {
            let expanded = expand_glob_pattern(workspace_root, &canon_root, trimmed)?;
            for p in expanded {
                dirs.insert(p);
            }
        } else {
            let member_dir = workspace_root.join(trimmed);
            let manifest_file = member_dir.join("Word.toml");
            if !manifest_is_file(&manifest_file)? {
                return Err(PkgError::new(
                    PkgErrorCode::ManifestIo,
                    format!(
                        "workspace member '{}' does not contain Word.toml (expected {})",
                        trimmed,
                        manifest_file.display()
                    ),
                )
                .with_file(&ws_manifest_str)
                .with_hint(format!(
                    "create {} or remove '{}' from `[workspace].members`",
                    manifest_file.display(),
                    trimmed
                )));
            }
            canonical_in_workspace(&member_dir, &canon_root, "workspace member", &ws_manifest)?;
            dirs.insert(member_dir);
        }
    }

    Ok(dirs.into_iter().collect())
}

fn expand_glob_pattern(
    workspace_root: &Path,
    canon_root: &Path,
    pattern: &str,
) -> Result<Vec<PathBuf>, PkgError> {
    let ws_manifest = workspace_root.join("Word.toml");
    let ws_manifest_str = ws_manifest.display().to_string();
    // Split into parent directory (must not contain '*') and final component containing '*'.
    let (parent_rel, leaf_pat) = match pattern.rfind('/') {
        Some(idx) => (&pattern[..idx], &pattern[idx + 1..]),
        None => ("", pattern),
    };
    if parent_rel.contains('*') {
        return Err(PkgError::new(
            PkgErrorCode::ManifestParse,
            format!(
                "unsupported nested wildcard in workspace member pattern '{}'",
                pattern
            ),
        )
        .with_file(&ws_manifest_str)
        .with_hint("use single-level globs such as `crates/*` or explicit member paths"));
    }

    let search_dir = if parent_rel.is_empty() {
        workspace_root.to_path_buf()
    } else {
        workspace_root.join(parent_rel)
    };

    if !search_dir.is_dir() {
        return Err(PkgError::new(
            PkgErrorCode::ManifestIo,
            format!(
                "workspace member glob '{}' directory does not exist: {}",
                pattern,
                search_dir.display()
            ),
        )
        .with_file(&ws_manifest_str)
        .with_hint(format!("create directory {}", search_dir.display())));
    }

    canonical_in_workspace(
        &search_dir,
        canon_root,
        "workspace member glob",
        &ws_manifest,
    )?;

    let mut matched = Vec::new();
    let entries = fs::read_dir(&search_dir).map_err(|e| {
        PkgError::new(
            PkgErrorCode::ManifestIo,
            format!("failed to read directory {}: {}", search_dir.display(), e),
        )
    })?;

    for entry in entries {
        let entry = entry.map_err(|e| {
            PkgError::new(
                PkgErrorCode::ManifestIo,
                format!(
                    "failed to read directory entry in {}: {}",
                    search_dir.display(),
                    e
                ),
            )
        })?;
        let path = entry.path();
        if !path.is_dir() {
            continue;
        }
        let Some(fname) = entry.file_name().to_str().map(str::to_string) else {
            continue;
        };
        if fname.starts_with('.') {
            continue;
        }
        if glob_match_component(leaf_pat, &fname) && manifest_is_file(&path.join("Word.toml"))? {
            canonical_in_workspace(&path, canon_root, "workspace member", &ws_manifest)?;
            matched.push(path);
        }
    }

    matched.sort();
    Ok(matched)
}

fn glob_match_component(pattern: &str, text: &str) -> bool {
    if pattern == "*" {
        return true;
    }
    let parts: Vec<&str> = pattern.split('*').collect();
    if parts.len() == 2 {
        let (prefix, suffix) = (parts[0], parts[1]);
        return text.len() >= prefix.len() + suffix.len()
            && text.starts_with(prefix)
            && text.ends_with(suffix);
    }
    // General multi-* wildcard match
    let mut rest = text;
    for (idx, part) in parts.iter().enumerate() {
        if part.is_empty() {
            continue;
        }
        if idx == 0 {
            if let Some(after) = rest.strip_prefix(part) {
                rest = after;
            } else {
                return false;
            }
        } else if idx + 1 == parts.len() {
            return rest.ends_with(part);
        } else if let Some(pos) = rest.find(part) {
            rest = &rest[pos + part.len()..];
        } else {
            return false;
        }
    }
    true
}

fn build_package_manifest(
    pkg_tbl: &BTreeMap<String, (TomlValue, usize)>,
    dep_tbl: Option<&BTreeMap<String, (TomlValue, usize)>>,
    crate_dir: Option<&Path>,
    file_str: Option<&str>,
) -> Result<PackageManifest, PkgError> {
    for key in ["version", "edition"] {
        if let Some((TomlValue::Array(_) | TomlValue::InlineTable(_), line)) = pkg_tbl.get(key) {
            return Err(make_parse_err(
                file_str,
                Some(*line),
                &format!("package `{key}` cannot be an array or table"),
                "use a scalar package metadata value",
            ));
        }
    }

    let name = match pkg_tbl.get("name") {
        Some((TomlValue::Str(s), line)) => {
            if !is_valid_crate_name(s) {
                return Err(make_parse_err(
                    file_str,
                    Some(*line),
                    &format!("invalid crate name '{}'", s),
                    "crate names must start with an ASCII letter, end with an ASCII alphanumeric, contain only ASCII alphanumerics, '-', or '_', and not contain consecutive '-'/'_' separators",
                ));
            }
            s.clone()
        }
        Some((_, line)) => {
            return Err(make_parse_err(
                file_str,
                Some(*line),
                "`name` must be a string",
                "use `name = \"my-crate\"`",
            ));
        }
        None => {
            return Err(make_parse_err(
                file_str,
                None,
                "package manifest is missing required key `name`",
                "add `name = \"my-crate\"`",
            ));
        }
    };

    let kind = match pkg_tbl.get("kind") {
        Some((TomlValue::Str(k), line)) => match k.as_str() {
            "lib" => CrateKind::Lib,
            "bin" => CrateKind::Bin,
            other => {
                return Err(make_parse_err(
                    file_str,
                    Some(*line),
                    &format!("invalid crate kind '{}'", other),
                    "use `kind = \"lib\"` or `kind = \"bin\"`",
                ));
            }
        },
        Some((_, line)) => {
            return Err(make_parse_err(
                file_str,
                Some(*line),
                "`kind` must be a string",
                "use `kind = \"lib\"` or `kind = \"bin\"`",
            ));
        }
        None => {
            if crate_dir
                .map(|dir| dir.join("src").join("main.word").is_file())
                .unwrap_or(false)
            {
                CrateKind::Bin
            } else {
                CrateKind::Lib
            }
        }
    };

    let entry = match pkg_tbl.get("entry") {
        Some((TomlValue::Str(s), line)) => {
            if s.trim().is_empty() {
                return Err(make_parse_err(
                    file_str,
                    Some(*line),
                    "`entry` cannot be empty",
                    "omit `entry` to auto-scan `src/*.word` or provide a path like `entry = \"src/lib.word\"`",
                ));
            }
            let entry_path = PathBuf::from(s);
            if !is_safe_relative_subpath(&entry_path) {
                return Err(make_parse_err(
                    file_str,
                    Some(*line),
                    &format!(
                        "`entry` path '{}' must be a relative path within the crate directory without '..'",
                        s
                    ),
                    "use a crate-relative path such as `entry = \"src/lib.word\"`",
                ));
            }
            Some(entry_path)
        }
        Some((_, line)) => {
            return Err(make_parse_err(
                file_str,
                Some(*line),
                "`entry` must be a string path",
                "use `entry = \"src/lib.word\"`",
            ));
        }
        None => None,
    };

    let targets = match pkg_tbl.get("targets") {
        Some((val, line)) => {
            let set = expect_string_set(val, "targets", file_str, *line)?;
            if set.is_empty() {
                return Err(make_parse_err(
                    file_str,
                    Some(*line),
                    "`targets` cannot be empty",
                    &format!(
                        "omit `targets` to support every target, or list any of {}",
                        TARGET_NAMES.join(", ")
                    ),
                ));
            }
            for target in &set {
                check_manifest_target(target, "`targets`", file_str, Some(*line))?;
            }
            Some(set)
        }
        None => None,
    };

    let allowed_effects = match pkg_tbl.get("allowed_effects") {
        Some((val, line)) => Some(expect_string_set(val, "allowed_effects", file_str, *line)?),
        None => None,
    };

    let mut deps: BTreeMap<String, DepSpec> = BTreeMap::new();

    if let Some((val, line)) = pkg_tbl.get("deps") {
        let dep_names = expect_string_list(val, "deps", file_str, *line)?;
        for d in dep_names {
            if !is_valid_crate_name(&d) {
                return Err(make_parse_err(
                    file_str,
                    Some(*line),
                    &format!("invalid dependency crate name '{}'", d),
                    "use valid crate names in `deps = [...]`",
                ));
            }
            deps.entry(d.clone()).or_insert(DepSpec {
                name: d,
                path: None,
            });
        }
    }

    if let Some(dtbl) = dep_tbl {
        for (dep_name, (val, line)) in dtbl {
            if !is_valid_crate_name(dep_name) {
                return Err(make_parse_err(
                    file_str,
                    Some(*line),
                    &format!("invalid dependency crate name '{}'", dep_name),
                    "dependency keys under `[dependencies]` must be valid crate names",
                ));
            }
            let dep_path = match val {
                TomlValue::Str(s) => Some(PathBuf::from(s)),
                TomlValue::InlineTable(tbl) => {
                    validate_keys(
                        &format!("dependencies.{dep_name}"),
                        tbl.keys().map(|k| (k.as_str(), *line)),
                        DEPENDENCY_KEYS,
                        file_str,
                    )?;
                    match tbl.get("path") {
                        Some(TomlValue::Str(p)) => Some(PathBuf::from(p)),
                        Some(_) => {
                            return Err(make_parse_err(
                                file_str,
                                Some(*line),
                                &format!("dependency `{}` `path` must be a string", dep_name),
                                "use `dep = { path = \"../dep\" }`",
                            ));
                        }
                        None => None,
                    }
                }
                _ => {
                    return Err(make_parse_err(
                        file_str,
                        Some(*line),
                        &format!(
                            "dependency `{}` must be a path string or inline table `{{ path = \"...\" }}`",
                            dep_name
                        ),
                        "use `dep = { path = \"../dep\" }` or `dep = \"../dep\"`",
                    ));
                }
            };
            deps.insert(
                dep_name.clone(),
                DepSpec {
                    name: dep_name.clone(),
                    path: dep_path,
                },
            );
        }
    }

    let sealed_effects = match pkg_tbl.get("sealed_effects") {
        Some((val, line)) => {
            let set = expect_string_set(val, "sealed_effects", file_str, *line)?;
            for effect in &set {
                if !SEALABLE_EFFECTS.contains(&effect.as_str()) {
                    return Err(make_parse_err(
                        file_str,
                        Some(*line),
                        &format!("effect '{}' cannot be sealed", effect),
                        "`sealed_effects` accepts raw_mem, ffi and sync (diverge/block cannot be sealed)",
                    ));
                }
                let budgeted = allowed_effects.as_ref().is_some_and(|a| a.contains(effect));
                if !budgeted {
                    return Err(make_parse_err(
                        file_str,
                        Some(*line),
                        &format!("sealed effect '{}' is not in `allowed_effects`", effect),
                        "`sealed_effects` must be a subset of a declared `allowed_effects`",
                    ));
                }
            }
            set
        }
        None => BTreeSet::new(),
    };

    Ok(PackageManifest {
        name,
        kind,
        entry,
        targets,
        allowed_effects,
        deps,
        sealed_effects,
        target_entries: BTreeMap::new(),
        pal: None,
        link: None,
    })
}

fn expect_string_list(
    val: &TomlValue,
    key: &str,
    file_str: Option<&str>,
    line: usize,
) -> Result<Vec<String>, PkgError> {
    match val {
        TomlValue::Array(items) => {
            let mut out = Vec::with_capacity(items.len());
            for item in items {
                match item {
                    TomlValue::Str(s) => out.push(s.clone()),
                    _ => {
                        return Err(make_parse_err(
                            file_str,
                            Some(line),
                            &format!("`{}` must be an array of strings", key),
                            &format!("use `{} = [\"...\"]`", key),
                        ));
                    }
                }
            }
            Ok(out)
        }
        _ => Err(make_parse_err(
            file_str,
            Some(line),
            &format!("`{}` must be an array of strings", key),
            &format!("use `{} = [\"...\"]`", key),
        )),
    }
}

fn expect_string_set(
    val: &TomlValue,
    key: &str,
    file_str: Option<&str>,
    line: usize,
) -> Result<BTreeSet<String>, PkgError> {
    let list = expect_string_list(val, key, file_str, line)?;
    Ok(list.into_iter().collect())
}

fn make_parse_err(file: Option<&str>, line: Option<usize>, msg: &str, hint: &str) -> PkgError {
    let mut err = PkgError::new(PkgErrorCode::ManifestParse, msg).with_hint(hint);
    if let Some(f) = file {
        err.file = Some(f.to_string());
    }
    err.line = line;
    err
}

// ---------------------------------------------------------------------------
// Zero-dependency structured TOML subset parser
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
enum TomlValue {
    Str(String),
    Bool,
    Int(i64),
    Array(Vec<TomlValue>),
    InlineTable(BTreeMap<String, TomlValue>),
}

#[derive(Debug, Default)]
struct TomlDoc {
    root: BTreeMap<String, (TomlValue, usize)>,
    sections: BTreeMap<String, BTreeMap<String, (TomlValue, usize)>>,
}

const MAX_TOML_DEPTH: usize = 64;

struct TomlParser<'a> {
    bytes: &'a [u8],
    pos: usize,
    line: usize,
    file: Option<&'a str>,
    depth: usize,
}

impl<'a> TomlParser<'a> {
    fn new(src: &'a str, file: Option<&'a str>) -> Self {
        Self {
            bytes: src.as_bytes(),
            pos: 0,
            line: 1,
            file,
            depth: 0,
        }
    }

    fn err(&self, msg: impl Into<String>, hint: impl Into<String>) -> PkgError {
        self.err_at_line(self.line, msg, hint)
    }

    fn err_at_line(
        &self,
        line: usize,
        msg: impl Into<String>,
        hint: impl Into<String>,
    ) -> PkgError {
        let mut e = PkgError::new(PkgErrorCode::ManifestParse, msg).with_hint(hint);
        if let Some(f) = self.file {
            e.file = Some(f.to_string());
        }
        e.line = Some(line);
        e
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn advance(&mut self) -> Option<u8> {
        let b = self.peek()?;
        self.pos += 1;
        if b == b'\n' {
            self.line += 1;
        }
        Some(b)
    }

    fn skip_inline_ws(&mut self) {
        while let Some(b) = self.peek() {
            if b == b' ' || b == b'\t' || b == b'\r' {
                self.pos += 1;
            } else {
                break;
            }
        }
    }

    fn skip_ws_and_comments(&mut self) {
        loop {
            while let Some(b) = self.peek() {
                if b == b' ' || b == b'\t' || b == b'\r' || b == b'\n' {
                    self.advance();
                } else {
                    break;
                }
            }
            if self.peek() == Some(b'#') {
                while let Some(b) = self.advance() {
                    if b == b'\n' {
                        break;
                    }
                }
            } else {
                break;
            }
        }
    }

    fn skip_rest_of_line(&mut self) -> Result<(), PkgError> {
        self.skip_inline_ws();
        match self.peek() {
            None => Ok(()),
            Some(b'\n') => {
                self.advance();
                Ok(())
            }
            Some(b'#') => {
                while let Some(b) = self.advance() {
                    if b == b'\n' {
                        break;
                    }
                }
                Ok(())
            }
            Some(other) => Err(self.err(
                format!("unexpected trailing character '{}'", other as char),
                "place each key = value pair on its own line",
            )),
        }
    }

    fn parse_key(&mut self) -> Result<String, PkgError> {
        self.skip_inline_ws();
        match self.peek() {
            Some(b'"') => self.parse_basic_string(),
            Some(b'\'') => self.parse_literal_string(),
            Some(_) => {
                let start = self.pos;
                while let Some(b) = self.peek() {
                    if b.is_ascii_alphanumeric() || b == b'_' || b == b'-' {
                        self.pos += 1;
                    } else {
                        break;
                    }
                }
                if self.pos == start {
                    return Err(self.err(
                        "expected key identifier",
                        "keys must be bare identifiers or quoted strings",
                    ));
                }
                let s = std::str::from_utf8(&self.bytes[start..self.pos]).map_err(|_| {
                    self.err("invalid UTF-8 in key", "use valid UTF-8 in Word.toml")
                })?;
                Ok(s.to_string())
            }
            None => Err(self.err(
                "unexpected end of file while parsing key",
                "check Word.toml syntax",
            )),
        }
    }

    fn parse_basic_string(&mut self) -> Result<String, PkgError> {
        let start_line = self.line;
        if self.advance() != Some(b'"') {
            return Err(self.err("expected '\"'", "strings must be quoted"));
        }
        let mut out = Vec::new();
        while let Some(b) = self.advance() {
            match b {
                b'"' => {
                    return String::from_utf8(out).map_err(|_| {
                        self.err("invalid UTF-8 in string", "use valid UTF-8 in Word.toml")
                    });
                }
                b'\\' => {
                    let esc = self.advance().ok_or_else(|| {
                        self.err(
                            "unterminated escape sequence in string",
                            "close the string with '\"'",
                        )
                    })?;
                    match esc {
                        b'"' => out.push(b'"'),
                        b'\\' => out.push(b'\\'),
                        b'n' => out.push(b'\n'),
                        b'r' => out.push(b'\r'),
                        b't' => out.push(b'\t'),
                        other => {
                            return Err(self.err(
                                format!("unsupported escape sequence '\\{}'", other as char),
                                "supported escapes are \\\", \\\\, \\n, \\r, \\t",
                            ));
                        }
                    }
                }
                b'\n' => {
                    return Err(self.err_at_line(
                        start_line,
                        "unterminated string literal",
                        "close quoted string before end of line",
                    ));
                }
                other => out.push(other),
            }
        }
        Err(self.err_at_line(
            start_line,
            "unterminated string literal",
            "close quoted string with '\"'",
        ))
    }

    fn parse_literal_string(&mut self) -> Result<String, PkgError> {
        let start_line = self.line;
        if self.advance() != Some(b'\'') {
            return Err(self.err("expected '''", "strings must be quoted"));
        }
        let start = self.pos;
        while let Some(b) = self.advance() {
            if b == b'\'' {
                let s = std::str::from_utf8(&self.bytes[start..self.pos - 1]).map_err(|_| {
                    self.err("invalid UTF-8 in string", "use valid UTF-8 in Word.toml")
                })?;
                return Ok(s.to_string());
            }
            if b == b'\n' {
                return Err(self.err_at_line(
                    start_line,
                    "unterminated literal string",
                    "close single-quoted string before end of line",
                ));
            }
        }
        Err(self.err_at_line(
            start_line,
            "unterminated literal string",
            "close single-quoted string with '''",
        ))
    }

    fn parse_value(&mut self) -> Result<TomlValue, PkgError> {
        self.skip_inline_ws();
        match self.peek() {
            Some(b'"') => Ok(TomlValue::Str(self.parse_basic_string()?)),
            Some(b'\'') => Ok(TomlValue::Str(self.parse_literal_string()?)),
            Some(b'[') => self.parse_array(),
            Some(b'{') => self.parse_inline_table(),
            Some(_) => {
                let start = self.pos;
                while let Some(b) = self.peek() {
                    if b.is_ascii_alphanumeric() || b == b'_' || b == b'-' || b == b'+' {
                        self.pos += 1;
                    } else {
                        break;
                    }
                }
                let raw = std::str::from_utf8(&self.bytes[start..self.pos])
                    .map_err(|_| self.err("invalid UTF-8 in value", "check Word.toml syntax"))?;
                if raw == "true" || raw == "false" {
                    Ok(TomlValue::Bool)
                } else if let Ok(n) = raw.replace('_', "").parse::<i64>() {
                    let digits = raw.trim_start_matches(['+', '-']);
                    if digits.starts_with('_')
                        || digits.ends_with('_')
                        || digits.contains("__")
                        || (digits.len() > 1 && digits.starts_with('0'))
                    {
                        return Err(self.err(
                            "invalid integer",
                            "use decimal digits without leading zeros",
                        ));
                    }
                    Ok(TomlValue::Int(n))
                } else {
                    Err(self.err(
                        format!("invalid value '{}'", raw),
                        "quote strings with \"...\" or use valid TOML values",
                    ))
                }
            }
            None => Err(self.err("expected value", "provide a value after '='")),
        }
    }

    fn parse_array(&mut self) -> Result<TomlValue, PkgError> {
        if self.depth >= MAX_TOML_DEPTH {
            return Err(self.err(
                format!("TOML nesting depth exceeds limit ({})", MAX_TOML_DEPTH),
                "simplify nested arrays/tables in Word.toml",
            ));
        }
        self.depth += 1;
        self.advance(); // '['
        let mut items = Vec::new();
        loop {
            self.skip_ws_and_comments();
            if self.peek() == Some(b']') {
                self.advance();
                self.depth -= 1;
                return Ok(TomlValue::Array(items));
            }
            let val = match self.parse_value() {
                Ok(v) => v,
                Err(e) => {
                    self.depth -= 1;
                    return Err(e);
                }
            };
            items.push(val);
            self.skip_ws_and_comments();
            match self.peek() {
                Some(b',') => {
                    self.advance();
                }
                Some(b']') => {
                    self.advance();
                    self.depth -= 1;
                    return Ok(TomlValue::Array(items));
                }
                _ => {
                    self.depth -= 1;
                    return Err(self.err(
                        "expected ',' or ']' in array",
                        "separate array elements with commas and close with ']'",
                    ));
                }
            }
        }
    }

    fn parse_inline_table(&mut self) -> Result<TomlValue, PkgError> {
        if self.depth >= MAX_TOML_DEPTH {
            return Err(self.err(
                format!("TOML nesting depth exceeds limit ({})", MAX_TOML_DEPTH),
                "simplify nested arrays/tables in Word.toml",
            ));
        }
        self.depth += 1;
        self.advance(); // '{'
        let res = (|| {
            let mut tbl = BTreeMap::new();
            loop {
                self.skip_inline_ws();
                if self.peek() == Some(b'}') {
                    self.advance();
                    return Ok(TomlValue::InlineTable(tbl));
                }
                let key = self.parse_key()?;
                self.skip_inline_ws();
                if self.advance() != Some(b'=') {
                    return Err(self.err(
                        format!("expected '=' after key '{}' in inline table", key),
                        "use `{ path = \"../crate\" }`",
                    ));
                }
                let val = self.parse_value()?;
                if tbl.insert(key.clone(), val).is_some() {
                    return Err(self.err(
                        format!("duplicate key '{}' in inline table", key),
                        "remove the duplicate key",
                    ));
                }
                self.skip_inline_ws();
                match self.peek() {
                    Some(b',') => {
                        self.advance();
                    }
                    Some(b'}') => {
                        self.advance();
                        return Ok(TomlValue::InlineTable(tbl));
                    }
                    _ => {
                        return Err(self.err(
                            "expected ',' or '}' in inline table",
                            "close inline table with '}'",
                        ));
                    }
                }
            }
        })();
        self.depth -= 1;
        res
    }

    fn parse_doc(&mut self) -> Result<TomlDoc, PkgError> {
        let mut doc = TomlDoc::default();
        let mut current_section: Option<String> = None;

        loop {
            self.skip_ws_and_comments();
            let Some(b) = self.peek() else {
                break;
            };
            if b == b'[' {
                let sec_line = self.line;
                self.advance();
                self.skip_inline_ws();
                let mut sec = self.parse_key()?;
                self.skip_inline_ws();
                while self.peek() == Some(b'.') {
                    self.advance();
                    self.skip_inline_ws();
                    sec.push('.');
                    sec.push_str(&self.parse_key()?);
                    self.skip_inline_ws();
                }
                if self.advance() != Some(b']') {
                    return Err(self.err_at_line(
                        sec_line,
                        format!("expected ']' after section name '{}'", sec),
                        "close section header with ']'",
                    ));
                }
                self.skip_rest_of_line()?;
                if doc.sections.contains_key(&sec) {
                    return Err(self.err_at_line(
                        sec_line,
                        format!("duplicate section `[{}]`", sec),
                        "combine all keys for a section under a single header",
                    ));
                }
                doc.sections.insert(sec.clone(), BTreeMap::new());
                current_section = Some(sec);
            } else {
                let key_line = self.line;
                let key = self.parse_key()?;
                self.skip_inline_ws();
                if self.advance() != Some(b'=') {
                    return Err(self.err(
                        format!("expected '=' after key '{}'", key),
                        "use `key = value` syntax in Word.toml",
                    ));
                }
                let val = self.parse_value()?;
                self.skip_rest_of_line()?;

                let target_map = match &current_section {
                    Some(sec) => doc.sections.get_mut(sec).unwrap(),
                    None => &mut doc.root,
                };
                if target_map.insert(key.clone(), (val, key_line)).is_some() {
                    return Err(self.err_at_line(
                        key_line,
                        format!("duplicate key '{}'", key),
                        "remove the duplicate key from Word.toml",
                    ));
                }
            }
        }

        Ok(doc)
    }
}

fn parse_toml_doc(src: &str, file: Option<&str>) -> Result<TomlDoc, PkgError> {
    let mut parser = TomlParser::new(src, file);
    parser.parse_doc()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::WorkspaceGraph;

    #[test]
    fn workspace_rejects_unknown_keys_at_their_source() {
        for key in [
            "allowed_effects",
            "sealed_effects",
            "bogus_key",
            "trusted_seal",
        ] {
            let src = format!("[workspace]\nmembers = []\n{key} = []\n");
            let err = parse_manifest(&src, None, Some(Path::new("Word.toml"))).unwrap_err();
            assert_eq!(err.code, PkgErrorCode::ManifestParse);
            assert_eq!(err.file.as_deref(), Some("Word.toml"));
            assert_eq!(err.line, Some(3));
            assert_eq!(err.message, format!("unknown key `{key}` in `[workspace]`"));
        }
    }

    #[test]
    fn package_metadata_cannot_hide_policy_tables() {
        for key in ["version", "edition"] {
            let src = format!("[crate]\nname = 'p'\n{key} = {{ allowed_effects = [] }}");
            let err = parse_manifest(&src, None, None).unwrap_err();
            assert_eq!(err.code, PkgErrorCode::ManifestParse);
            assert!(err.message.contains(key));
        }
    }

    struct Fixture(PathBuf);

    impl Fixture {
        fn new(label: &str) -> Self {
            let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
                .join(format!(".test-{label}-{}", std::process::id()));
            fs::create_dir(&dir).unwrap();
            Self(dir)
        }
    }

    impl Drop for Fixture {
        fn drop(&mut self) {
            fs::remove_dir_all(&self.0).unwrap();
        }
    }

    #[test]
    fn only_root_can_grant_trust_to_known_members() {
        let dir = Fixture::new("trust");
        let member = dir.0.join("member");
        fs::create_dir(&member).unwrap();
        fs::write(
            member.join("Word.toml"),
            "[workspace]\nmembers = []\ntrusted_seals = ['a']\n[package]\nname = 'a'",
        )
        .unwrap();
        let root = dir.0.join("Word.toml");
        let workspace = "[workspace]\nmembers = ['member']\n";
        fs::write(&root, workspace).unwrap();
        let err = WorkspaceGraph::load(&dir.0).unwrap_err();
        assert_eq!(err.code, PkgErrorCode::SealUntrusted);
        fs::write(
            &root,
            format!("{workspace}trusted_seals = ['a', 'missing']"),
        )
        .unwrap();
        let err = WorkspaceGraph::load(&dir.0).unwrap_err();
        assert_eq!(err.code, PkgErrorCode::ManifestParse);
        assert!(err.message.contains("trusted_seals"));
        fs::write(&root, format!("{workspace}trusted_seals = ['a']")).unwrap();
        assert_eq!(WorkspaceGraph::load(&dir.0).unwrap().topo_order, ["a"]);
    }

    #[cfg(unix)]
    #[test]
    fn rejects_root_and_member_manifest_symlinks_even_inside_root() {
        use std::os::unix::fs::symlink;

        let fixture = Fixture::new("links");
        let root = fixture.0.join("ws");
        let member = root.join("member");
        fs::create_dir_all(&member).unwrap();
        let outside = fixture.0.join("policy");
        let inside = root.join("policy");
        let root_file = root.join("Word.toml");
        let member_file = member.join("Word.toml");
        for target in [outside, inside] {
            fs::write(&target, "[package]\nname = 'a'\nallowed_effects = ['io']").unwrap();
            symlink(&target, &root_file).unwrap();
            let err = ManifestFile::load(&root_file).unwrap_err();
            assert_eq!(err.code, PkgErrorCode::ManifestIo);
            assert!(err.message.contains("symlink"));
            assert_eq!(WorkspaceGraph::load(&root).unwrap_err().code, err.code);
            fs::remove_file(&root_file).unwrap();
            symlink(&target, &member_file).unwrap();
            for pattern in ["member", "*"] {
                fs::write(&root_file, format!("[workspace]\nmembers = ['{pattern}']")).unwrap();
                let err = WorkspaceGraph::load(&root).unwrap_err();
                assert_eq!(err.code, PkgErrorCode::ManifestIo);
                assert!(err.message.contains("symlink"));
                assert_eq!(err.file, Some(member_file.display().to_string()));
            }
            fs::remove_file(&member_file).unwrap();
            fs::remove_file(&root_file).unwrap();
        }
    }

    #[cfg(unix)]
    #[test]
    fn rejects_escaped_std_manifest_before_parsing() {
        use std::os::unix::fs::symlink;

        let fixture = Fixture::new("std");
        let root = &fixture.0;
        let std_root = root.join("std");
        fs::create_dir_all(std_root.join("crates")).unwrap();
        fs::write(
            root.join("Word.toml"),
            "[package]\nname = 'a'\ndeps = ['b']",
        )
        .unwrap();
        fs::create_dir(root.join("b")).unwrap();
        fs::write(root.join("b/Word.toml"), "invalid").unwrap();
        symlink(root.join("b"), std_root.join("crates/b")).unwrap();
        let err = WorkspaceGraph::load_for_target(root, "linux-x64", Some(&std_root)).unwrap_err();
        assert_eq!(err.code, PkgErrorCode::ManifestIo);
        assert!(err.message.contains("outside workspace root"));
    }
}
