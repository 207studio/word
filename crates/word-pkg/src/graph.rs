use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use crate::manifest::{
    expand_workspace_members, CrateKind, DepSpec, ManifestFile, PackageManifest, TARGET_NAMES,
};
use crate::{is_valid_crate_name, normalize_crate_ident, PkgError, PkgErrorCode};

/// Resolved metadata and direct dependency edges for a single crate in a workspace.
#[derive(Debug, Clone)]
pub struct CrateSpec {
    pub name: String,
    pub ident: String,
    pub root_dir: PathBuf,
    pub manifest_path: PathBuf,
    pub kind: CrateKind,
    pub entry: Option<PathBuf>,
    pub targets: Option<BTreeSet<String>>,
    pub allowed_effects: Option<BTreeSet<String>>,
    /// Direct dependency canonical crate names in deterministic sorted order.
    pub deps: BTreeSet<String>,
    /// Original dependency specifications from `Word.toml`.
    pub dep_specs: BTreeMap<String, DepSpec>,
    pub sealed_effects: BTreeSet<String>,
    pub target_entries: BTreeMap<String, PathBuf>,
}

impl CrateSpec {
    /// Returns `true` iff this crate supports `target` (omitted `targets` means all targets).
    pub fn supports_target(&self, target: &str) -> bool {
        match &self.targets {
            None => true,
            Some(set) => set.contains(target),
        }
    }
}

/// Deterministic, cycle-free dependency DAG for a WORD workspace or package.
#[derive(Debug, Clone)]
pub struct WorkspaceGraph {
    pub root_dir: PathBuf,
    pub crates: BTreeMap<String, CrateSpec>,
    pub ident_to_name: BTreeMap<String, String>,
    /// Deterministic Kahn topological order (dependencies strictly before dependents).
    pub topo_order: Vec<String>,
    /// Target whose per-target entries were selected.
    pub target: String,
}

impl WorkspaceGraph {
    /// Loads a workspace (or standalone package) rooted at `root_dir`, validates all
    /// dependencies, rejects cycles, and computes a deterministic Kahn topological order.
    pub fn load(root_dir: &Path) -> Result<Self, PkgError> {
        Self::load_for_target(root_dir, DEFAULT_TARGET, None)
    }

    /// Like [`Self::load`], selecting per-target entries for `target` and resolving unknown
    /// dependency names against `std_root`.
    pub fn load_for_target(
        root_dir: &Path,
        target: &str,
        std_root: Option<&Path>,
    ) -> Result<Self, PkgError> {
        check_target_name(target)?;
        let root_manifest_path = root_dir.join("Word.toml");
        let root_manifest = ManifestFile::load(&root_manifest_path)?;
        let canon_ws_root = fs::canonicalize(root_dir).map_err(|e| {
            PkgError::new(
                PkgErrorCode::ManifestIo,
                format!(
                    "failed to canonicalize workspace root {}: {}",
                    root_dir.display(),
                    e
                ),
            )
            .with_file(root_manifest_path.display().to_string())
        })?;

        let mut crates: BTreeMap<String, CrateSpec> = BTreeMap::new();
        let mut ident_to_name: BTreeMap<String, String> = BTreeMap::new();
        let mut canon_dir_to_name: BTreeMap<PathBuf, String> = BTreeMap::new();

        if let Some(ws) = &root_manifest.workspace {
            let member_dirs = expand_workspace_members(root_dir, &ws.members)?;
            for dir in member_dirs {
                let mpath = dir.join("Word.toml");
                let mfile = ManifestFile::load(&mpath)?;
                let pkg = mfile.package.ok_or_else(|| {
                    PkgError::new(
                        PkgErrorCode::ManifestParse,
                        format!(
                            "workspace member {} does not define `[package]` or `[crate]`",
                            dir.display()
                        ),
                    )
                    .with_file(mpath.display().to_string())
                    .with_hint("add `[package]` with `name = \"...\"`")
                })?;
                insert_crate_spec(
                    &mut crates,
                    &mut ident_to_name,
                    &mut canon_dir_to_name,
                    dir,
                    mpath,
                    pkg,
                )?;
            }
            if let Some(root_pkg) = root_manifest.package.clone() {
                let canon_root = canonicalize_or_self(root_dir);
                if !canon_dir_to_name.contains_key(&canon_root) {
                    insert_crate_spec(
                        &mut crates,
                        &mut ident_to_name,
                        &mut canon_dir_to_name,
                        root_dir.to_path_buf(),
                        root_manifest_path.clone(),
                        root_pkg,
                    )?;
                }
            }
        } else if let Some(root_pkg) = root_manifest.package.clone() {
            // Standalone package: load root and recursively discover any explicit path dependencies.
            insert_crate_spec(
                &mut crates,
                &mut ident_to_name,
                &mut canon_dir_to_name,
                root_dir.to_path_buf(),
                root_manifest_path.clone(),
                root_pkg,
            )?;

            let mut queue: Vec<String> = crates.keys().cloned().collect();
            let mut idx = 0;
            while idx < queue.len() {
                let cname = queue[idx].clone();
                idx += 1;
                let (c_root, c_mpath, dep_specs) = {
                    let spec = &crates[&cname];
                    (
                        spec.root_dir.clone(),
                        spec.manifest_path.clone(),
                        spec.dep_specs.clone(),
                    )
                };
                for (dep_key, dep_spec) in dep_specs {
                    if let Some(rel_path) = &dep_spec.path {
                        let (dep_dir, canon) = resolve_dep_dir_in_workspace(
                            &c_root,
                            rel_path,
                            &canon_ws_root,
                            &cname,
                            &dep_key,
                            &c_mpath,
                        )?;
                        let dep_mpath = dep_dir.join("Word.toml");
                        if !canon_dir_to_name.contains_key(&canon) {
                            let dep_mfile = ManifestFile::load(&dep_mpath)?;
                            let dep_pkg = dep_mfile.package.ok_or_else(|| {
                                PkgError::new(
                                    PkgErrorCode::ManifestParse,
                                    format!(
                                        "dependency {} does not define `[package]` or `[crate]`",
                                        dep_dir.display()
                                    ),
                                )
                                .with_file(dep_mpath.display().to_string())
                            })?;
                            let dep_name = dep_pkg.name.clone();
                            insert_crate_spec(
                                &mut crates,
                                &mut ident_to_name,
                                &mut canon_dir_to_name,
                                dep_dir,
                                dep_mpath,
                                dep_pkg,
                            )?;
                            queue.push(dep_name);
                        }
                    }
                }
            }
        }

        let trusted_seals = root_manifest
            .workspace
            .as_ref()
            .map(|ws| ws.trusted_seals.clone())
            .unwrap_or_default();
        Self::assemble(Assembly {
            root_dir: root_dir.to_path_buf(),
            manifest_path: root_manifest_path,
            canon_root: canon_ws_root,
            crates,
            ident_to_name,
            canon_dir_to_name,
            trusted_seals,
            std_root: std_root.map(Path::to_path_buf),
            target: target.to_string(),
        })
    }

    pub(crate) fn assemble(parts: Assembly) -> Result<Self, PkgError> {
        let Assembly {
            root_dir,
            manifest_path: root_manifest_path,
            canon_root: canon_ws_root,
            mut crates,
            mut ident_to_name,
            mut canon_dir_to_name,
            trusted_seals,
            std_root,
            target,
        } = parts;
        let std_root = match std_root {
            Some(dir) => Some(fs::canonicalize(&dir).map_err(|e| {
                PkgError::new(
                    PkgErrorCode::ManifestIo,
                    format!("failed to open std root {}: {}", dir.display(), e),
                )
                .with_hint("pass `--std=DIR` pointing at a directory containing Word.toml")
            })?),
            None => None,
        };
        let external = match &std_root {
            Some(std_root) => load_std_crates(
                std_root,
                &mut crates,
                &mut ident_to_name,
                &mut canon_dir_to_name,
            )?,
            None => BTreeSet::new(),
        };
        let under_std = |spec: &CrateSpec| {
            std_root.as_ref().is_some_and(|std_root| {
                fs::canonicalize(&spec.root_dir).is_ok_and(|dir| dir.starts_with(std_root))
            })
        };

        // Resolve and validate all dependency edges in deterministic crate order.
        let trusted: BTreeSet<String> = trusted_seals
            .iter()
            .map(|n| normalize_crate_ident(n))
            .collect();
        for spec in crates.values() {
            if !spec.sealed_effects.is_empty() && !trusted.contains(&spec.ident) && !under_std(spec)
            {
                return Err(PkgError::new(
                    PkgErrorCode::SealUntrusted,
                    format!(
                        "crate '{}' declares `sealed_effects` but is not a trusted crate",
                        spec.name
                    ),
                )
                .with_crate(&spec.name)
                .with_file(spec.manifest_path.display().to_string())
                .with_hint(format!(
                    "add \"{}\" to `trusted_seals` under `[workspace]` in the root manifest, or remove `sealed_effects`",
                    spec.name
                )));
            }
        }

        let crate_names: Vec<String> = crates.keys().cloned().collect();
        for cname in &crate_names {
            let (c_root, c_mpath, dep_specs) = {
                let spec = &crates[cname];
                (
                    spec.root_dir.clone(),
                    spec.manifest_path.clone(),
                    spec.dep_specs.clone(),
                )
            };

            let mut resolved_deps = BTreeSet::new();
            for (dep_key, dep_spec) in &dep_specs {
                if external.contains(cname) {
                    let resolved = ident_to_name
                        .get(&normalize_crate_ident(dep_key))
                        .filter(|name| dep_spec.path.is_none() && under_std(&crates[*name]));
                    let Some(name) = resolved else {
                        return Err(PkgError::new(
                            PkgErrorCode::DepMissing,
                            format!(
                                "std crate '{}' must depend on std crate '{}' by name",
                                cname, dep_key
                            ),
                        )
                        .with_crate(cname)
                        .with_file(c_mpath.display().to_string())
                        .with_hint("rename any workspace crate that shadows a std crate"));
                    };
                    resolved_deps.insert(name.clone());
                    continue;
                }
                let target_name = if let Some(rel_path) = &dep_spec.path {
                    let (dep_dir, canon) = resolve_dep_dir_in_workspace(
                        &c_root,
                        rel_path,
                        &canon_ws_root,
                        cname,
                        dep_key,
                        &c_mpath,
                    )?;
                    if let Some(existing_name) = canon_dir_to_name.get(&canon) {
                        if normalize_crate_ident(existing_name) != normalize_crate_ident(dep_key) {
                            return Err(PkgError::new(
                                PkgErrorCode::DepMissing,
                                format!(
                                    "dependency '{}' of crate '{}' points to crate '{}' at {}",
                                    dep_key,
                                    cname,
                                    existing_name,
                                    dep_dir.display()
                                ),
                            )
                            .with_crate(cname)
                            .with_file(c_mpath.display().to_string())
                            .with_hint(format!(
                                "rename the dependency key to '{}' in {}",
                                existing_name,
                                c_mpath.display()
                            )));
                        }
                        existing_name.clone()
                    } else {
                        return Err(PkgError::new(
                            PkgErrorCode::DepMissing,
                            format!(
                                "dependency '{}' at {} is not a member of workspace {}",
                                dep_key,
                                dep_dir.display(),
                                root_dir.display()
                            ),
                        )
                        .with_crate(cname)
                        .with_file(c_mpath.display().to_string())
                        .with_hint(format!(
                            "add '{}' to `[workspace].members` in {}",
                            rel_path.display(),
                            root_manifest_path.display()
                        )));
                    }
                } else {
                    match lookup_crate_name(&crates, &ident_to_name, dep_key) {
                        Some(found) => found.to_string(),
                        None => {
                            let hint = suggest_missing_dep_hint(
                                dep_key,
                                &crates,
                                &c_mpath,
                                &root_manifest_path,
                            );
                            return Err(PkgError::new(
                                PkgErrorCode::DepMissing,
                                format!(
                                    "crate '{}' depends on unknown crate '{}'",
                                    cname, dep_key
                                ),
                            )
                            .with_crate(cname)
                            .with_file(c_mpath.display().to_string())
                            .with_hint(hint));
                        }
                    }
                };
                resolved_deps.insert(target_name);
            }

            crates.get_mut(cname).unwrap().deps = resolved_deps;
        }

        let topo_order = kahn_topological_sort(&crates)?;

        Ok(Self {
            root_dir: root_dir.to_path_buf(),
            crates,
            ident_to_name,
            topo_order,
            target,
        })
    }

    /// Resolves either a canonical crate name (`aether-core`) or normalized identifier
    /// (`aether_core`) to its canonical crate name.
    pub fn resolve_crate_name(&self, name_or_ident: &str) -> Option<&str> {
        lookup_crate_name(&self.crates, &self.ident_to_name, name_or_ident)
    }

    /// Returns `true` iff `crate_name` supports `target`.
    pub fn crate_supports_target(&self, crate_name: &str, target: &str) -> bool {
        self.crates
            .get(crate_name)
            .map(|c| c.supports_target(target))
            .unwrap_or(false)
    }

    /// Filters workspace crates supporting `target` (preserving deterministic topological order).
    /// Fails closed with `E_TARGET_UNSUPPORTED` if any crate supporting `target` depends on a
    /// crate excluded from `target`.
    pub fn filter_for_target(&self, target: &str) -> Result<Vec<String>, PkgError> {
        let mut included = BTreeSet::new();
        let mut ordered = Vec::new();

        for cname in &self.topo_order {
            let spec = &self.crates[cname];
            if spec.supports_target(target) {
                for dep in &spec.deps {
                    if !included.contains(dep) {
                        let dep_spec = &self.crates[dep];
                        let supported_list = dep_spec
                            .targets
                            .as_ref()
                            .map(|t| t.iter().cloned().collect::<Vec<_>>().join(", "))
                            .unwrap_or_else(|| "all".to_string());
                        return Err(PkgError::new(
                            PkgErrorCode::TargetUnsupported,
                            format!(
                                "crate '{}' supports target '{}' but depends on '{}' which only supports [{}]",
                                cname, target, dep, supported_list
                            ),
                        )
                        .with_crate(cname)
                        .with_file(spec.manifest_path.display().to_string())
                        .with_hint(format!(
                            "either restrict `{}` targets in {} or add \"{}\" to `{}` targets in {}",
                            cname,
                            spec.manifest_path.display(),
                            target,
                            dep,
                            dep_spec.manifest_path.display()
                        )));
                    }
                }
                included.insert(cname.clone());
                ordered.push(cname.clone());
            }
        }

        Ok(ordered)
    }

    /// Returns `root_crate` and all of its transitive dependencies in deterministic topological order.
    pub fn transitive_closure(&self, root_crate: &str) -> Result<Vec<String>, PkgError> {
        let canonical = self.resolve_crate_name(root_crate).ok_or_else(|| {
            PkgError::new(
                PkgErrorCode::UnknownCrate,
                format!("unknown crate '{}'", root_crate),
            )
            .with_hint(format!(
                "available crates: {}",
                self.crates.keys().cloned().collect::<Vec<_>>().join(", ")
            ))
        })?;

        let mut needed = BTreeSet::new();
        let mut stack = vec![canonical.to_string()];
        while let Some(curr) = stack.pop() {
            if needed.insert(curr.clone()) {
                if let Some(spec) = self.crates.get(&curr) {
                    for dep in &spec.deps {
                        if !needed.contains(dep) {
                            stack.push(dep.clone());
                        }
                    }
                }
            }
        }

        let ordered: Vec<String> = self
            .topo_order
            .iter()
            .filter(|name| needed.contains(*name))
            .cloned()
            .collect();
        Ok(ordered)
    }
}

pub(crate) const DEFAULT_TARGET: &str = "linux-x64";

pub(crate) struct Assembly {
    pub root_dir: PathBuf,
    pub manifest_path: PathBuf,
    pub canon_root: PathBuf,
    pub crates: BTreeMap<String, CrateSpec>,
    pub ident_to_name: BTreeMap<String, String>,
    pub canon_dir_to_name: BTreeMap<PathBuf, String>,
    pub trusted_seals: BTreeSet<String>,
    pub std_root: Option<PathBuf>,
    pub target: String,
}

pub(crate) fn check_target_name(target: &str) -> Result<(), PkgError> {
    if TARGET_NAMES.contains(&target) {
        return Ok(());
    }
    Err(PkgError::new(
        PkgErrorCode::TargetUnsupported,
        format!("unknown target '{}'", target),
    )
    .with_hint(format!("supported targets are {}", TARGET_NAMES.join(", "))))
}

/// Locates the std workspace: `explicit`, else `WORD_STD`, else the nearest ancestor of `start`
/// containing `std/word-std/Word.toml`. An explicit or environment directory without a
/// `Word.toml` yields `None` rather than falling through.
pub fn find_std_root(start: &Path, explicit: Option<&Path>) -> Option<PathBuf> {
    let chosen = explicit.map(Path::to_path_buf).or_else(|| {
        std::env::var_os("WORD_STD")
            .filter(|v| !v.is_empty())
            .map(PathBuf::from)
    });
    if let Some(dir) = chosen {
        return dir.join("Word.toml").is_file().then_some(dir);
    }
    let start = fs::canonicalize(start).ok()?;
    start
        .ancestors()
        .map(|dir| dir.join("std").join("word-std"))
        .find(|dir| dir.join("Word.toml").is_file())
}

/// Maps normalized identifier to directory name for every crate under `<std_root>/crates`.
pub(crate) fn std_crate_dirs(std_root: &Path) -> Result<BTreeMap<String, String>, PkgError> {
    let crates_dir = std_root.join("crates");
    let fail = |e: std::io::Error| {
        PkgError::new(
            PkgErrorCode::ManifestIo,
            format!("failed to read std crates in {}: {}", crates_dir.display(), e),
        )
    };
    let mut out = BTreeMap::new();
    for entry in fs::read_dir(&crates_dir).map_err(fail)? {
        let entry = entry.map_err(fail)?;
        if let Some(name) = entry.file_name().to_str() {
            if is_valid_crate_name(name) && entry.path().join("Word.toml").is_file() {
                out.insert(normalize_crate_ident(name), name.to_string());
            }
        }
    }
    Ok(out)
}

/// Loads, transitively, every dependency named without a path that no known crate provides and
/// that exists in the std root. Returns the names of the crates loaded this way.
fn load_std_crates(
    std_root: &Path,
    crates: &mut BTreeMap<String, CrateSpec>,
    ident_to_name: &mut BTreeMap<String, String>,
    canon_dir_to_name: &mut BTreeMap<PathBuf, String>,
) -> Result<BTreeSet<String>, PkgError> {
    let mut loaded = BTreeSet::new();
    let mut available: Option<BTreeMap<String, String>> = None;
    let mut queue: Vec<String> = crates.keys().cloned().collect();
    let mut idx = 0;
    while idx < queue.len() {
        let wanted: Vec<String> = crates[&queue[idx]]
            .dep_specs
            .iter()
            .filter(|(_, dep)| dep.path.is_none())
            .map(|(key, _)| normalize_crate_ident(key))
            .filter(|ident| !ident_to_name.contains_key(ident))
            .collect();
        idx += 1;
        for ident in wanted {
            if ident_to_name.contains_key(&ident) {
                continue;
            }
            if available.is_none() {
                available = Some(std_crate_dirs(std_root)?);
            }
            let Some(dir_name) = available.as_ref().and_then(|m| m.get(&ident)) else {
                continue;
            };
            let dir = std_root.join("crates").join(dir_name);
            let mpath = dir.join("Word.toml");
            let inside = fs::canonicalize(&dir).is_ok_and(|d| d.starts_with(std_root));
            let pkg = ManifestFile::load(&mpath)?.package.filter(|p| {
                inside && normalize_crate_ident(&p.name) == ident
            });
            let Some(pkg) = pkg else {
                return Err(PkgError::new(
                    PkgErrorCode::DepMissing,
                    format!(
                        "std crate directory {} must stay inside the std root and declare package '{}'",
                        dir.display(),
                        dir_name
                    ),
                )
                .with_file(mpath.display().to_string()));
            };
            let name = pkg.name.clone();
            insert_crate_spec(crates, ident_to_name, canon_dir_to_name, dir, mpath, pkg)?;
            loaded.insert(name.clone());
            queue.push(name);
        }
    }
    Ok(loaded)
}

fn insert_crate_spec(
    crates: &mut BTreeMap<String, CrateSpec>,
    ident_to_name: &mut BTreeMap<String, String>,
    canon_dir_to_name: &mut BTreeMap<PathBuf, String>,
    root_dir: PathBuf,
    manifest_path: PathBuf,
    pkg: PackageManifest,
) -> Result<(), PkgError> {
    let ident = normalize_crate_ident(&pkg.name);
    if let Some(existing) = crates.get(&pkg.name) {
        return Err(PkgError::new(
            PkgErrorCode::DuplicateCrate,
            format!(
                "duplicate crate '{}' defined in {} and {}",
                pkg.name,
                existing.manifest_path.display(),
                manifest_path.display()
            ),
        )
        .with_crate(&pkg.name)
        .with_file(manifest_path.display().to_string())
        .with_hint("give each crate in the workspace a unique name"));
    }
    if let Some(other_name) = ident_to_name.get(&ident) {
        return Err(PkgError::new(
            PkgErrorCode::DuplicateCrate,
            format!(
                "crate '{}' collides with '{}' under normalized identifier '{}'",
                pkg.name, other_name, ident
            ),
        )
        .with_crate(&pkg.name)
        .with_file(manifest_path.display().to_string())
        .with_hint("avoid crate names that only differ by '-' vs '_'"));
    }

    let canon = canonicalize_or_self(&root_dir);
    canon_dir_to_name.insert(canon, pkg.name.clone());
    ident_to_name.insert(ident.clone(), pkg.name.clone());
    crates.insert(
        pkg.name.clone(),
        CrateSpec {
            name: pkg.name,
            ident,
            root_dir,
            manifest_path,
            kind: pkg.kind,
            entry: pkg.entry,
            targets: pkg.targets,
            allowed_effects: pkg.allowed_effects,
            deps: BTreeSet::new(),
            dep_specs: pkg.deps,
            sealed_effects: pkg.sealed_effects,
            target_entries: pkg.target_entries,
        },
    );
    Ok(())
}

fn canonicalize_or_self(path: &Path) -> PathBuf {
    fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf())
}

fn resolve_dep_dir_in_workspace(
    crate_root: &Path,
    rel_path: &Path,
    canon_ws_root: &Path,
    crate_name: &str,
    dep_key: &str,
    manifest_path: &Path,
) -> Result<(PathBuf, PathBuf), PkgError> {
    if rel_path.is_absolute() {
        return Err(PkgError::new(
            PkgErrorCode::ManifestParse,
            format!(
                "dependency '{}' of crate '{}' cannot use absolute path '{}'",
                dep_key,
                crate_name,
                rel_path.display()
            ),
        )
        .with_crate(crate_name)
        .with_file(manifest_path.display().to_string())
        .with_hint("use a workspace-relative dependency path such as `../other-crate`"));
    }

    let dep_dir = crate_root.join(rel_path);
    if let Ok(canon) = fs::canonicalize(&dep_dir) {
        if !canon.starts_with(canon_ws_root) {
            return Err(PkgError::new(
                PkgErrorCode::ManifestIo,
                format!(
                    "dependency '{}' of crate '{}' path '{}' resolves outside workspace root {}",
                    dep_key,
                    crate_name,
                    rel_path.display(),
                    canon_ws_root.display()
                ),
            )
            .with_crate(crate_name)
            .with_file(manifest_path.display().to_string())
            .with_hint("keep all path dependencies inside the workspace root directory"));
        }
    }

    let dep_mpath = dep_dir.join("Word.toml");
    if !dep_mpath.is_file() {
        return Err(PkgError::new(
            PkgErrorCode::DepMissing,
            format!(
                "dependency '{}' of crate '{}' points to missing manifest {}",
                dep_key,
                crate_name,
                dep_mpath.display()
            ),
        )
        .with_crate(crate_name)
        .with_file(manifest_path.display().to_string())
        .with_hint(format!(
            "verify `{} = {{ path = \"{}\" }}` in {} or create the crate",
            dep_key,
            rel_path.display(),
            manifest_path.display()
        )));
    }

    let canon = fs::canonicalize(&dep_dir).map_err(|e| {
        PkgError::new(
            PkgErrorCode::ManifestIo,
            format!(
                "failed to canonicalize dependency '{}' path {}: {}",
                dep_key,
                dep_dir.display(),
                e
            ),
        )
        .with_crate(crate_name)
        .with_file(manifest_path.display().to_string())
    })?;

    if !canon.starts_with(canon_ws_root) {
        return Err(PkgError::new(
            PkgErrorCode::ManifestIo,
            format!(
                "dependency '{}' of crate '{}' path '{}' resolves outside workspace root {}",
                dep_key,
                crate_name,
                rel_path.display(),
                canon_ws_root.display()
            ),
        )
        .with_crate(crate_name)
        .with_file(manifest_path.display().to_string())
        .with_hint("keep all path dependencies inside the workspace root directory"));
    }

    Ok((dep_dir, canon))
}

fn lookup_crate_name<'a>(
    crates: &'a BTreeMap<String, CrateSpec>,
    ident_to_name: &'a BTreeMap<String, String>,
    name_or_ident: &str,
) -> Option<&'a str> {
    if let Some(spec) = crates.get(name_or_ident) {
        return Some(spec.name.as_str());
    }
    let norm = normalize_crate_ident(name_or_ident);
    ident_to_name.get(&norm).map(String::as_str)
}

fn suggest_missing_dep_hint(
    missing: &str,
    crates: &BTreeMap<String, CrateSpec>,
    manifest_path: &Path,
    root_manifest_path: &Path,
) -> String {
    if crates.is_empty() {
        return format!(
            "add crate '{}' to `[workspace].members` in {}",
            missing,
            root_manifest_path.display()
        );
    }
    let available: Vec<&str> = crates.keys().map(String::as_str).collect();
    format!(
        "add crate '{}' to `[workspace].members` in {} or fix dependency name in {} (available crates: {})",
        missing,
        root_manifest_path.display(),
        manifest_path.display(),
        available.join(", ")
    )
}

/// Runs Kahn's topological sort with deterministic lexicographical `BTreeSet` tie-breaking.
/// Dependencies appear strictly before dependents. Returns `E_CYCLE` with the exact cycle path
/// if the graph contains a cycle.
fn kahn_topological_sort(crates: &BTreeMap<String, CrateSpec>) -> Result<Vec<String>, PkgError> {
    let mut in_degree: BTreeMap<String, usize> = BTreeMap::new();
    let mut dependents: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();

    for (name, spec) in crates {
        in_degree.insert(name.clone(), spec.deps.len());
        dependents.entry(name.clone()).or_default();
    }
    for (name, spec) in crates {
        for dep in &spec.deps {
            dependents
                .entry(dep.clone())
                .or_default()
                .insert(name.clone());
        }
    }

    let mut ready: BTreeSet<String> = BTreeSet::new();
    for (name, &deg) in &in_degree {
        if deg == 0 {
            ready.insert(name.clone());
        }
    }

    let mut order = Vec::with_capacity(crates.len());
    while let Some(u) = ready.pop_first() {
        order.push(u.clone());
        if let Some(children) = dependents.get(&u) {
            for v in children {
                let deg = in_degree.get_mut(v).unwrap();
                *deg -= 1;
                if *deg == 0 {
                    ready.insert(v.clone());
                }
            }
        }
    }

    if order.len() == crates.len() {
        return Ok(order);
    }

    // Cycle detected: find deterministic exact cycle path over remaining nodes.
    let done: BTreeSet<&str> = order.iter().map(String::as_str).collect();
    let cycle_path = find_cycle_path(crates, &done);
    let cycle_str = cycle_path.join(" -> ");
    let first_crate = cycle_path.first().cloned();
    let mut err = PkgError::new(
        PkgErrorCode::Cycle,
        format!("cyclic crate dependency detected: {}", cycle_str),
    )
    .with_hint("break the dependency cycle by extracting shared types into a lower-level crate");
    if let Some(c) = first_crate {
        if let Some(spec) = crates.get(&c) {
            err = err
                .with_crate(&c)
                .with_file(spec.manifest_path.display().to_string());
        }
    }
    Err(err)
}

fn find_cycle_path(crates: &BTreeMap<String, CrateSpec>, done: &BTreeSet<&str>) -> Vec<String> {
    let mut state: BTreeMap<&str, u8> = BTreeMap::new(); // 0=unvisited, 1=visiting, 2=visited
    let mut stack: Vec<String> = Vec::new();

    for name in crates.keys() {
        if done.contains(name.as_str()) {
            continue;
        }
        if *state.get(name.as_str()).unwrap_or(&0) == 0 {
            if let Some(cycle) = dfs_cycle(name, crates, done, &mut state, &mut stack) {
                return cycle;
            }
        }
    }
    Vec::new()
}

fn dfs_cycle<'a>(
    node: &'a str,
    crates: &'a BTreeMap<String, CrateSpec>,
    done: &BTreeSet<&str>,
    state: &mut BTreeMap<&'a str, u8>,
    stack: &mut Vec<String>,
) -> Option<Vec<String>> {
    state.insert(node, 1);
    stack.push(node.to_string());

    if let Some(spec) = crates.get(node) {
        for dep in &spec.deps {
            if done.contains(dep.as_str()) {
                continue;
            }
            match *state.get(dep.as_str()).unwrap_or(&0) {
                1 => {
                    if let Some(pos) = stack.iter().position(|x| x == dep) {
                        let mut cycle = stack[pos..].to_vec();
                        cycle.push(dep.clone());
                        return Some(cycle);
                    }
                }
                0 => {
                    if let Some(found) = dfs_cycle(dep, crates, done, state, stack) {
                        return Some(found);
                    }
                }
                _ => {}
            }
        }
    }

    stack.pop();
    state.insert(node, 2);
    None
}
