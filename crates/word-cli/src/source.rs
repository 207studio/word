use std::collections::BTreeMap;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};

use crate::link::TempDir;
use word_ast::SourceSnapshot;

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

fn is_reopenable(path: &Path) -> bool {
    let device = |p: &Path| p.starts_with("/dev") || p.starts_with("/proc");
    !device(path) && !device(&key(path)) && fs::metadata(path).is_ok_and(|m| m.is_file())
}

pub fn reopenable(
    path: &Path,
    replacement: Option<&str>,
) -> Result<(PathBuf, Option<TempDir>), String> {
    if replacement.is_none() && is_reopenable(path) {
        return Ok((path.to_path_buf(), None));
    }
    let src = match replacement {
        Some(text) => Arc::from(text),
        None => read(path).map_err(|e| format!("cannot read '{}': {}", path.display(), e))?,
    };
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
