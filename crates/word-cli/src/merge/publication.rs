use super::FileSet;
use std::fs;
use std::io::{self, ErrorKind, Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};
use std::process;
use std::time::{SystemTime, UNIX_EPOCH};

struct Scratch {
    path: PathBuf,
    owned: bool,
}

impl Scratch {
    fn create(parent: &Path, kind: &str) -> io::Result<Self> {
        let pid = process::id();
        let stamp = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap_or_default()
            .as_nanos();
        let builder = &mut fs::DirBuilder::new();
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt;
            builder.mode(0o700);
        }
        for n in 0..64 {
            let path = parent.join(format!(".word-merge.{kind}.{pid}.{stamp}.{n}"));
            match builder.create(&path) {
                Ok(()) => return Ok(Self { path, owned: true }),
                Err(e) if e.kind() == ErrorKind::AlreadyExists => continue,
                Err(e) => return Err(e),
            }
        }
        Err(io::Error::other("cannot reserve a unique merge directory"))
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        if self.owned {
            if let Err(e) = fs::remove_dir_all(&self.path) {
                eprintln!("warning: failed to remove '{}': {e}", self.path.display());
            }
        }
    }
}

fn destination(path: &Path) -> io::Result<(PathBuf, bool)> {
    let name = path
        .file_name()
        .ok_or_else(|| io::Error::other("expected a named output directory"))?;
    let mut parent = std::env::current_dir()?.join(path.parent().unwrap());
    let mut missing = Vec::new();
    let mut canonical = loop {
        match fs::canonicalize(&parent) {
            Ok(dir) => break dir,
            Err(e) if e.kind() == ErrorKind::NotFound => {
                missing.push(parent.file_name().ok_or(e)?.to_owned());
                parent.pop();
            }
            Err(e) => return Err(e),
        }
    };
    canonical.extend(missing.into_iter().rev());
    canonical.push(name);
    match fs::symlink_metadata(&canonical) {
        Ok(meta) if meta.is_symlink() => Err(io::Error::other(
            "refusing to write to symlink output directory",
        )),
        Ok(meta) if meta.is_dir() => Ok((fs::canonicalize(canonical)?, true)),
        Ok(_) => Err(io::Error::other("output path is not a directory")),
        Err(e) if e.kind() == ErrorKind::NotFound => Ok((canonical, false)),
        Err(e) => Err(e),
    }
}

fn check_tree(root: &Path, dir: &Path, files: &FileSet, in_place: bool) -> io::Result<()> {
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        let path = entry.path();
        let rel = path.strip_prefix(root).unwrap();
        let kind = entry.file_type()?;
        let name = entry.file_name();
        if kind.is_symlink() {
            return Err(io::Error::other(format!(
                "refusing to replace symlink '{}'",
                path.display()
            )));
        }
        if name == ".git" || name == "target" || (!kind.is_file() && !kind.is_dir()) {
            return Err(io::Error::other(format!(
                "refusing to replace '{}'",
                path.display()
            )));
        }
        if kind.is_dir() {
            check_tree(root, &path, files, in_place)?;
        } else if name == "Word.toml" || path.extension().is_some_and(|e| e == "word") {
            if !in_place && !files.contains_key(rel) {
                return Err(io::Error::other(format!(
                    "output directory '{}' already holds '{}', which is not part of the merge result",
                    root.display(), rel.display()
                )));
            }
        } else if in_place
            && !rel.starts_with(".wordcache")
            && !files.get(rel).is_some_and(|file| file.in_base)
        {
            return Err(io::Error::other(format!(
                "refusing to remove unrelated input file '{}'",
                path.display()
            )));
        }
    }
    Ok(())
}

pub(super) struct StagedMerge {
    output: PathBuf,
    existed: bool,
    in_place: bool,
    staging: Scratch,
}

impl StagedMerge {
    pub(super) fn create(out: &Path, inputs: [&Path; 3], files: &FileSet) -> io::Result<Self> {
        let (output, existed) = destination(out)?;
        if std::env::current_dir()?
            .canonicalize()?
            .starts_with(&output)
        {
            return Err(io::Error::other(
                "output would replace the working directory",
            ));
        }
        let mut in_place = false;
        for input in inputs {
            let input = fs::canonicalize(input)?;
            if input == output {
                in_place = true;
            } else if input.starts_with(&output) || output.starts_with(input) {
                return Err(io::Error::other(
                    "output directory overlaps an input workspace",
                ));
            }
        }
        if existed {
            check_tree(&output, &output, files, in_place)?;
        }
        let parent = output
            .parent()
            .ok_or_else(|| io::Error::other("cannot replace filesystem root"))?;
        fs::create_dir_all(parent)?;
        let staging = Scratch::create(parent, "staging")?;
        for (rel, content) in files {
            let dst = staging.path.join(rel);
            fs::create_dir_all(dst.parent().unwrap())?;
            let mut file = fs::File::create_new(dst)?;
            file.write_all(&content.bytes)?;
            file.set_permissions(content.permissions.clone())?;
        }
        Ok(Self {
            output,
            existed,
            in_place,
            staging,
        })
    }

    pub(super) fn path(&self) -> &Path {
        &self.staging.path
    }

    pub(super) fn check_standard_library(&self, root: &Path) -> io::Result<()> {
        if root.starts_with(&self.output) || self.output.starts_with(root) {
            return Err(io::Error::other("output overlaps the standard library"));
        }
        Ok(())
    }

    pub(super) fn publish(mut self, files: &FileSet) -> io::Result<()> {
        let out = &self.output;
        if destination(out)? != (out.clone(), self.existed) {
            return Err(io::Error::other("output changed during verification"));
        }
        if self.existed {
            check_tree(out, out, files, self.in_place)?;
            replace(self.path(), out)?;
        } else {
            fs::rename(self.path(), out)?;
        }
        self.staging.owned = false;
        Ok(())
    }
}

struct Recovery {
    path: PathBuf,
    bytes: fs::File,
    entries: Vec<(PathBuf, fs::Metadata, u64)>,
    owned: bool,
}

impl Recovery {
    fn prepare(root: &Path, backup: &Path) -> io::Result<Self> {
        let mut path = backup.as_os_str().to_owned();
        path.push(".restore");
        let path = PathBuf::from(path);
        let mut options = fs::OpenOptions::new();
        #[cfg(unix)]
        {
            use std::os::unix::fs::OpenOptionsExt;
            options.mode(0o600);
        }
        let bytes = options
            .read(true)
            .write(true)
            .create_new(true)
            .open(&path)?;
        let mut recovery = Self {
            path,
            bytes,
            entries: Vec::new(),
            owned: true,
        };
        recovery.save(root, Path::new(""))?;
        recovery.bytes.sync_all()?;
        Ok(recovery)
    }

    fn save(&mut self, root: &Path, relative: &Path) -> io::Result<()> {
        let path = root.join(relative);
        let meta = fs::symlink_metadata(&path)?;
        let directory = meta.is_dir();
        if !directory && !meta.is_file() {
            return Err(io::Error::other("unexpected entry in existing output"));
        }
        let name = relative.as_os_str().as_encoded_bytes();
        let size = if directory { 0 } else { meta.len() };
        let kind = if directory { "directory" } else { "file" };
        writeln!(self.bytes, "{kind} {} {size}", name.len())?;
        self.bytes.write_all(name)?;
        let offset = self.bytes.stream_position()?;
        let permissions = meta.permissions();
        self.entries.push((relative.to_owned(), meta, offset));
        if directory {
            for entry in fs::read_dir(&path)? {
                if cfg!(unix) && permissions.readonly() {
                    return Err(io::Error::new(
                        ErrorKind::PermissionDenied,
                        "read-only backup directory",
                    ));
                }
                self.save(root, &relative.join(entry?.file_name()))?;
            }
        } else if io::copy(&mut fs::File::open(path)?, &mut self.bytes)? != size {
            return Err(io::Error::other("existing output changed during backup"));
        }
        Ok(())
    }

    fn restore(&mut self, root: &Path) -> io::Result<()> {
        let mut recreated = Vec::new();
        for (relative, meta, offset) in &self.entries {
            let path = root.join(relative);
            if path.try_exists()? {
                continue;
            }
            if meta.is_dir() {
                fs::create_dir_all(&path)?;
            } else {
                self.bytes.seek(SeekFrom::Start(*offset))?;
                let mut file = fs::File::create_new(&path)?;
                let written = io::copy(&mut (&mut self.bytes).take(meta.len()), &mut file)?;
                if written != meta.len() {
                    return Err(io::Error::other("incomplete backup recovery"));
                }
            }
            recreated.push((path, meta.permissions()));
        }
        for (path, permissions) in recreated.into_iter().rev() {
            fs::set_permissions(path, permissions)?;
        }
        Ok(())
    }

    fn discard(&mut self) -> io::Result<()> {
        fs::remove_file(&self.path)?;
        self.owned = false;
        Ok(())
    }
}

impl Drop for Recovery {
    fn drop(&mut self) {
        if self.owned {
            if let Err(e) = self.discard() {
                eprintln!("warning: failed to remove '{}': {e}", self.path.display());
            }
        }
    }
}

fn replace(staging: &Path, out: &Path) -> io::Result<()> {
    let mut backup = Scratch::create(out.parent().unwrap(), "backup")?;
    let original = backup.path.join("original");
    let mut recovery = Recovery::prepare(out, &backup.path)?;
    fs::rename(out, &original)?;
    backup.owned = false;
    let mut published = false;
    let result = fs::rename(staging, out).and_then(|()| {
        published = true;
        fs::remove_dir_all(&backup.path)?;
        recovery.discard()
    });
    if let Err(error) = result {
        let mut restore = || -> io::Result<()> {
            if published {
                recovery.restore(&original)?;
                fs::rename(out, staging)?;
            }
            fs::rename(&original, out)
        };
        if let Err(restore) = restore() {
            recovery.owned = false;
            return Err(io::Error::other(format!(
                "publication failed: {error}; restore failed: {restore}; backup at '{}', recovery archive at '{}'",
                original.display(), recovery.path.display()
            )));
        }
        backup.owned = true;
        return Err(error);
    }
    Ok(())
}

#[test]
fn undo_partial_cleanup_restores_nested_binary_files_and_empty_directories() {
    let sandbox = Scratch::create(&std::env::temp_dir(), "test").unwrap();
    let root = sandbox.path.join("old");
    fs::create_dir_all(root.join("dir/empty")).unwrap();
    fs::write(root.join("Word.toml"), b"manifest").unwrap();
    fs::write(root.join("dir/file"), [0, 254, 255]).unwrap();
    let mut recovery = Recovery::prepare(&root, &sandbox.path.join("backup")).unwrap();
    fs::remove_dir_all(root.join("dir")).unwrap();
    recovery.restore(&root).unwrap();
    assert_eq!(fs::read(root.join("Word.toml")).unwrap(), b"manifest");
    assert_eq!(fs::read(root.join("dir/file")).unwrap(), [0, 254, 255]);
    assert!(root.join("dir/empty").is_dir());
}

#[test]
fn failed_second_rename_restores_the_original_workspace() {
    let sandbox = Scratch::create(&std::env::temp_dir(), "test").unwrap();
    let output = sandbox.path.join("out");
    fs::create_dir(&output).unwrap();
    fs::write(output.join("Word.toml"), b"original").unwrap();
    let error = replace(&sandbox.path.join("missing"), &output).unwrap_err();
    assert_eq!(error.kind(), ErrorKind::NotFound);
    assert_eq!(fs::read(output.join("Word.toml")).unwrap(), b"original");
    assert_eq!(fs::read_dir(&sandbox.path).unwrap().count(), 1);
}
