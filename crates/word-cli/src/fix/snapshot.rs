use std::collections::BTreeMap;
use std::fs;
use std::io::{self, Read};
use std::path::{Component, Path, PathBuf};

use word_ast::SourceMap;
use word_hash::sha256_hex;
use word_parse::lexer::{tokenize, TokenKind};
use word_pkg::ManifestFile;

use crate::{load, single, source};

fn invalid(message: impl Into<String>) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidInput, message.into())
}

fn safe_path(path: &Path) -> io::Result<()> {
    let mut current = PathBuf::new();
    for component in path.components() {
        if component == Component::ParentDir {
            return Err(invalid("parent traversal is not permitted"));
        }
        current.push(component);
        if !matches!(component, Component::Normal(_)) {
            continue;
        }
        #[cfg(target_os = "macos")]
        if matches!(current.to_str(), Some("/tmp" | "/var" | "/etc")) {
            continue;
        }
        let metadata = fs::symlink_metadata(&current)?;
        #[cfg(windows)]
        if std::os::windows::fs::MetadataExt::file_attributes(&metadata)
            & source::windows::REPARSE_POINT
            != 0
        {
            return Err(invalid(format!("reparse point in '{}'", path.display())));
        }
        if metadata.is_symlink() {
            return Err(invalid(format!("symlink in '{}'", path.display())));
        }
    }
    Ok(())
}

#[derive(PartialEq, Eq)]
struct Version {
    digest: String,
    modified: std::time::SystemTime,
    permissions: fs::Permissions,
    #[cfg(unix)]
    identity: (u64, u64, i64, i64),
    #[cfg(windows)]
    identity: (u32, [u32; 2]),
}

impl Version {
    fn read(path: &Path) -> io::Result<(Self, String)> {
        safe_path(path)?;
        let meta = fs::symlink_metadata(path)?;
        if !meta.is_file() {
            return Err(invalid("expected a regular source file"));
        }
        #[cfg(unix)]
        let identity = {
            use std::os::unix::fs::MetadataExt;
            if meta.nlink() != 1 {
                return Err(invalid("hard-linked files cannot be repaired"));
            }
            (meta.dev(), meta.ino(), meta.ctime(), meta.ctime_nsec())
        };
        let mut file = fs::File::open(path)?;
        #[cfg(windows)]
        let identity = source::windows::identity(&file)?;
        #[cfg(unix)]
        {
            use std::os::unix::fs::MetadataExt;
            let opened = file.metadata()?;
            if (
                opened.dev(),
                opened.ino(),
                opened.ctime(),
                opened.ctime_nsec(),
            ) != identity
            {
                return Err(io::Error::other("file changed while opening source"));
            }
        }
        let mut text = String::new();
        file.read_to_string(&mut text)?;
        Ok((
            Self {
                digest: sha256_hex(text.as_bytes()),
                modified: meta.modified()?,
                permissions: meta.permissions(),
                #[cfg(any(unix, windows))]
                identity,
            },
            text,
        ))
    }
}

#[derive(PartialEq, Eq)]
pub struct Snapshot {
    pub entry: PathBuf,
    pub text: String,
    pub root: Option<PathBuf>,
    pub std_root: Option<PathBuf>,
    version: Version,
    dependencies: BTreeMap<PathBuf, Version>,
    selected: Vec<PathBuf>,
}

impl Snapshot {
    pub fn read(req: &single::Request) -> io::Result<Self> {
        Self::read_for(req, None)
    }

    fn read_for(req: &single::Request, overlay: Option<&str>) -> io::Result<Self> {
        let path = Path::new(req.file);
        let (version, text) = Version::read(path)?;
        let entry = path.canonicalize()?;
        let dir = entry
            .parent()
            .ok_or_else(|| invalid("missing base directory"))?;
        let mut root = None;
        for parent in dir.ancestors() {
            let manifest = parent.join("Word.toml");
            match fs::symlink_metadata(&manifest) {
                Ok(_) => {
                    safe_path(&manifest)?;
                    let parsed =
                        ManifestFile::load(&manifest).map_err(|e| invalid(e.to_string()))?;
                    if parsed.workspace.is_some() {
                        root = Some(parent.to_owned());
                        break;
                    }
                    root.get_or_insert_with(|| parent.to_owned());
                }
                Err(e) if e.kind() == io::ErrorKind::NotFound => (),
                Err(e) => return Err(e),
            }
        }
        let std_root = load::std_root(dir, req.std_dir).map_err(|e| invalid(e.to_string()))?;
        if let Some(chosen) = word_pkg::find_std_root(dir, req.std_dir) {
            safe_path(&chosen)?;
        }
        let mut snapshot = Self {
            entry,
            text: String::new(),
            root: root.clone(),
            std_root: std_root.clone(),
            version,
            dependencies: BTreeMap::new(),
            selected: Vec::new(),
        };
        let source = overlay.unwrap_or(&text);
        let graph = if let Some(root) = &root {
            snapshot.record(&root.join("Word.toml"))?;
            Some(load::workspace_graph(root, req.target, std_root.as_deref()))
        } else if let Some(root) = std_root
            .as_deref()
            .filter(|dir| load::uses_std(source, dir))
        {
            snapshot.record(&root.join("Word.toml"))?;
            Some(word_pkg::resolve::single_file_graph(
                path, req.target, root, source,
            ))
        } else {
            snapshot.imports(path, &text)?;
            None
        };
        if let Some(graph) = graph {
            let graph = graph.map_err(|e| invalid(e.to_string()))?;
            for spec in graph.crates.values() {
                snapshot.record(&spec.manifest_path)?;
            }
            for file in
                word_pkg::resolve::selected_sources(&graph).map_err(|e| invalid(e.to_string()))?
            {
                snapshot.record(&file)?;
                snapshot.selected.push(file.canonicalize()?);
            }
        }
        snapshot.text = text;
        Ok(snapshot)
    }

    fn record(&mut self, path: &Path) -> io::Result<Option<String>> {
        safe_path(path)?;
        let path = fs::canonicalize(path)?;
        if path == self.entry || self.dependencies.contains_key(&path) {
            return Ok(None);
        }
        let (version, text) = Version::read(&path)?;
        self.dependencies.insert(path, version);
        Ok(Some(text))
    }

    fn imports(&mut self, path: &Path, text: &str) -> io::Result<()> {
        let Ok(tokens) = tokenize(text) else {
            return Ok(());
        };
        for pair in tokens.windows(2) {
            if let (TokenKind::Import, TokenKind::Str(rel)) = (&pair[0].kind, &pair[1].kind) {
                let rel = Path::new(rel);
                if rel.is_absolute() {
                    return Err(invalid("absolute import path"));
                }
                let next = path.parent().unwrap_or(Path::new(".")).join(rel);
                if let Some(text) = self.record(&next)? {
                    self.imports(&next, &text)?;
                }
            }
        }
        Ok(())
    }

    pub fn sources_for(&self, map: &SourceMap, overlay: &str) -> io::Result<Vec<PathBuf>> {
        let mut paths = Vec::new();
        let mut found = false;
        for id in 0.. {
            let Some((_, name)) = map.get(id) else { break };
            let Some(source) = map.snapshot(id) else {
                return Err(invalid("missing mapped source"));
            };
            let path = Path::new(name).canonicalize()?;
            let same = if path == self.entry {
                let unique = !found;
                found = true;
                unique && source.text().as_ref() == overlay
            } else {
                self.dependencies
                    .get(&path)
                    .is_some_and(|version| version.digest == sha256_hex(source.text().as_bytes()))
            };
            if !same {
                return Err(io::Error::other(
                    "verification source differs from snapshot",
                ));
            }
            paths.push(path);
        }
        if !found {
            return Err(invalid("entry was not verified"));
        }
        if !self.selected.is_empty() && paths != self.selected {
            return Err(io::Error::other("source selection changed during repair"));
        }
        Ok(paths)
    }

    pub fn matches(&self, file: &str) -> bool {
        let path = Path::new(file);
        safe_path(path).is_ok() && path.canonicalize().is_ok_and(|p| p == self.entry)
    }

    pub fn with_imports(&self, req: &single::Request, text: &str) -> io::Result<Self> {
        let next = Self::read_for(req, Some(text))?;
        if self.version != next.version
            || self.std_root != next.std_root
            || self.root != next.root
            || self
                .dependencies
                .iter()
                .any(|(path, version)| next.dependencies.get(path) != Some(version))
        {
            return Err(io::Error::other(
                "source or dependencies changed during repair",
            ));
        }
        Ok(next)
    }

    pub fn validate(&self, req: &single::Request, text: &str) -> io::Result<()> {
        if *self != Self::read_for(req, Some(text))?
            || self.version != Version::read(&self.entry)?.0
        {
            return Err(io::Error::other(
                "source or dependencies changed during repair",
            ));
        }
        Ok(())
    }

    pub fn publish(&self, req: &single::Request, text: &str) -> io::Result<()> {
        let _original = source::lock(&self.entry)?;
        self.validate(req, text)?;
        source::replace(
            &self.entry,
            text,
            self.version.permissions.clone(),
            ".fix.tmp",
            || self.validate(req, text),
        )
    }
}
