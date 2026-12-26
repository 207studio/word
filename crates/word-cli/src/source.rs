use std::collections::BTreeMap;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};

use crate::link::TempDir;

static SOURCES: Mutex<BTreeMap<PathBuf, Arc<str>>> = Mutex::new(BTreeMap::new());

fn sources() -> MutexGuard<'static, BTreeMap<PathBuf, Arc<str>>> {
    SOURCES.lock().unwrap_or_else(PoisonError::into_inner)
}

fn key(path: &Path) -> PathBuf {
    fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf())
}

pub fn read(path: &Path) -> io::Result<Arc<str>> {
    let key = key(path);
    if let Some(src) = sources().get(&key) {
        return Ok(src.clone());
    }
    let src: Arc<str> = fs::read_to_string(path)?.into();
    sources().insert(key, src.clone());
    Ok(src)
}

pub fn written(path: &Path, content: &str) {
    sources().insert(key(path), content.into());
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
