use std::collections::BTreeMap;
use std::fs;
use std::io::{self, Read, Seek, Write};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};

use crate::link::TempDir;
use word_ast::SourceSnapshot;

#[cfg(windows)]
pub(crate) mod windows;

static SOURCES: Mutex<BTreeMap<PathBuf, SourceSnapshot>> = Mutex::new(BTreeMap::new());

fn sources() -> MutexGuard<'static, BTreeMap<PathBuf, SourceSnapshot>> {
    SOURCES.lock().unwrap_or_else(PoisonError::into_inner)
}

fn key(path: &Path) -> PathBuf {
    fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf())
}

pub fn read(path: &Path) -> io::Result<Arc<str>> {
    Ok(snapshot(path, 0)?.text().clone())
}

pub fn snapshot(path: &Path, file_id: u32) -> io::Result<SourceSnapshot> {
    let key = key(path);
    if let Some(src) = sources().get(&key) {
        return Ok(src.with_file_id(file_id));
    }
    let src = SourceSnapshot::new(file_id, fs::read_to_string(path)?);
    sources().insert(key, src.clone());
    Ok(src)
}

pub fn written(path: &Path, content: &str) {
    sources().insert(key(path), SourceSnapshot::new(0, content));
}

pub fn lock(path: &Path) -> io::Result<fs::File> {
    let mut options = fs::OpenOptions::new();
    options.read(true);
    #[cfg(windows)]
    {
        use std::os::windows::fs::OpenOptionsExt;
        options.write(true).share_mode(1 | 4);
    }
    let file = options.open(path)?;
    #[cfg(windows)]
    file.try_lock_shared().map_err(io::Error::other)?;
    #[cfg(not(windows))]
    file.try_lock().map_err(io::Error::other)?;
    Ok(file)
}

struct Pending {
    path: PathBuf,
    committed: bool,
    file: fs::File,
}

impl Pending {
    #[cfg(unix)]
    fn owned(&self) -> io::Result<bool> {
        use std::os::unix::fs::MetadataExt;
        let meta = fs::symlink_metadata(&self.path)?;
        let original = self.file.metadata()?;
        Ok(meta.dev() == original.dev() && meta.ino() == original.ino())
    }

    #[cfg(windows)]
    fn owned(&self) -> io::Result<bool> {
        use std::os::windows::fs::MetadataExt;
        if fs::symlink_metadata(&self.path)?.file_attributes() & windows::REPARSE_POINT != 0 {
            return Ok(false);
        }
        Ok(windows::identity(&self.file)? == windows::identity(&fs::File::open(&self.path)?)?)
    }

    #[cfg(not(any(unix, windows)))]
    fn owned(&self) -> io::Result<bool> {
        Ok(!fs::symlink_metadata(&self.path)?.is_symlink())
    }
}

impl Drop for Pending {
    fn drop(&mut self) {
        if !self.committed && self.owned().unwrap_or(false) {
            let _ = fs::remove_file(&self.path);
        }
    }
}

pub fn replace(
    target: &Path,
    content: &str,
    permissions: fs::Permissions,
    suffix: &str,
    validate: impl FnOnce() -> io::Result<()>,
) -> io::Result<()> {
    replace_with(
        target,
        content,
        permissions,
        suffix,
        validate,
        |from, to| fs::rename(from, to),
    )
}

pub(crate) fn replace_with(
    target: &Path,
    content: &str,
    permissions: fs::Permissions,
    suffix: &str,
    validate: impl FnOnce() -> io::Result<()>,
    publish: impl FnOnce(&Path, &Path) -> io::Result<()>,
) -> io::Result<()> {
    let mut name = target.file_name().unwrap_or_default().to_os_string();
    name.push(suffix);
    let tmp = target.with_file_name(name);
    let mut options = fs::OpenOptions::new();
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        options.mode(0o600);
    }
    let file = options.create_new(true).write(true).read(true).open(&tmp)?;
    let mut pending = Pending {
        path: tmp,
        committed: false,
        file,
    };
    pending.file.write_all(content.as_bytes())?;
    pending.file.set_permissions(permissions.clone())?;
    pending.file.sync_all()?;
    validate()?;
    let metadata = pending.file.metadata()?;
    #[cfg(unix)]
    if std::os::unix::fs::MetadataExt::nlink(&metadata) != 1 {
        return Err(io::Error::other("staged file linked"));
    }
    pending.file.rewind()?;
    let mut bytes = Vec::with_capacity(content.len());
    (&mut pending.file)
        .take(content.len() as u64 + 1)
        .read_to_end(&mut bytes)?;
    if bytes != content.as_bytes() || permissions != metadata.permissions() || !pending.owned()? {
        return Err(io::Error::other("staged file changed"));
    }
    publish(&pending.path, target)?;
    pending.committed = true;
    #[cfg(unix)]
    if let Some(parent) = target.parent() {
        let _ = fs::File::open(parent).and_then(|dir| dir.sync_all());
    }
    written(target, content);
    Ok(())
}

fn is_reopenable(path: &Path) -> bool {
    let device = |p: &Path| p.starts_with("/dev") || p.starts_with("/proc");
    !device(path) && !device(&key(path)) && fs::metadata(path).is_ok_and(|m| m.is_file())
}

pub fn reopenable(path: &Path) -> Result<(PathBuf, Option<TempDir>), String> {
    if is_reopenable(path) {
        return Ok((path.to_path_buf(), None));
    }
    let src = read(path).map_err(|e| format!("cannot read '{}': {}", path.display(), e))?;
    let dir = TempDir::create()?;
    let spooled = dir.path.join("main.word");
    fs::write(&spooled, src.as_bytes())
        .map_err(|e| format!("failed to write '{}': {}", spooled.display(), e))?;
    written(&spooled, &src);
    Ok((spooled, Some(dir)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use word_ast::ExpansionRole;

    #[test]
    fn imported_loop_origins_survive_entry_replacement_and_path_remapping() {
        let dir = TempDir::create().unwrap();
        let entry = dir.path.join("entry.word");
        let imported = dir.path.join("imported.word");
        let source = "// λ\r\nfn helper() {\r\n\tfor i in 0..2 {}\r\n}";
        fs::write(&imported, source).unwrap();
        let replacement = "import \"imported.word\"\nfn main() { helper() }";
        let (program, mut map) =
            crate::load_source_with_imports(entry.to_str().unwrap(), Some(replacement)).unwrap();
        let id = program
            .functions
            .iter()
            .find(|f| f.name == "helper")
            .unwrap()
            .span
            .file_id;
        assert_ne!(id, 0);
        assert_eq!(&**map.snapshot(0).unwrap().text(), replacement);
        map.remap_path(imported.to_str().unwrap(), "original.word");
        assert_eq!(map.get(id), Some(("", "original.word")));
        let table = map.origins(id).unwrap();
        let (key, _) = table
            .iter()
            .find(|(k, _)| k.expansion_role == ExpansionRole::ForLoop)
            .unwrap();
        let range = table.range(key).unwrap();
        assert_eq!(
            map.snapshot(id).unwrap().slice(range),
            Some("for i in 0..2 {}")
        );
        assert_eq!(map.snapshot(0).unwrap().slice(range), None);
    }
}
