use crate::hasher::DomainHasher;
use crate::{sha256_bytes, DOMAIN_PROOF};
use std::fs::{self, File, Metadata, OpenOptions};
use std::io::{self, Read, Write};
use std::path::{Component, Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::OnceLock;

mod batch;
pub use batch::{ProofBundle, Store};

pub const TEST_RECEIPT: &str = "WORD_TEST_RECEIPT_1";
const SCHEMA: &[u8] = b"WORD-CACHE\x03";
const SUCCESS: u8 = 1;
const LIMIT: usize = 32 * 1024 * 1024;
static NEXT: AtomicU64 = AtomicU64::new(0);
const DEFAULT_BUILD_ID: &str = "0000000000000000000000000000000000000000000000000000000000000000";
static BUILD_ID: OnceLock<&'static str> = OnceLock::new();

#[derive(Debug, PartialEq, Eq)]
pub struct Record {
    pub counts: [usize; 3],
    pub payload: Vec<u8>,
}

fn valid_digest(value: &str) -> bool {
    value.len() == 64
        && value
            .bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

pub fn set_build_id(id: &'static str) {
    assert!(valid_digest(id));
    assert_eq!(*BUILD_ID.get_or_init(|| id), id);
}

pub fn build_id() -> &'static str {
    BUILD_ID.get().copied().unwrap_or(DEFAULT_BUILD_ID)
}

pub fn digest(domain: &str, fields: &[&[u8]]) -> String {
    let mut hash = DomainHasher::new(domain);
    hash.write_u64(fields.len() as u64);
    for field in fields {
        hash.write_bytes(field);
    }
    hash.finish_hex()
}

fn valid_root(root: &Path) -> bool {
    root.is_absolute()
        && root.parent().is_some()
        && !root.components().any(|part| {
            part == Component::ParentDir
                || part.as_os_str().eq_ignore_ascii_case(".wordcache")
                || part.as_os_str().eq_ignore_ascii_case(".git")
        })
}

fn normalized_root(path: PathBuf) -> io::Result<PathBuf> {
    match path.canonicalize() {
        Ok(existing) => Ok(existing),
        Err(error) if error.kind() == io::ErrorKind::NotFound => {
            let mut normalized = PathBuf::new();
            for part in path.components() {
                match part {
                    Component::ParentDir => {
                        normalized.pop();
                    }
                    Component::CurDir => {}
                    _ => normalized.push(part),
                }
            }
            Ok(normalized)
        }
        Err(error) => Err(error),
    }
}

pub fn root() -> io::Result<PathBuf> {
    let path = if let Some(override_dir) = std::env::var_os("WORD_CACHE_DIR") {
        normalized_root(std::path::absolute(override_dir)?)?
    } else {
        #[cfg(windows)]
        let base = PathBuf::from(std::env::var_os("LOCALAPPDATA").ok_or(io::ErrorKind::NotFound)?);
        #[cfg(not(windows))]
        let base = std::env::home_dir()
            .ok_or(io::ErrorKind::NotFound)?
            .join(".cache");
        base.join("word").join("v3")
    };
    if !valid_root(&path) || path.to_str().is_none() {
        return Err(io::ErrorKind::InvalidInput.into());
    }
    for dir in path.ancestors() {
        match fs::symlink_metadata(dir) {
            Ok(meta) => {
                if !meta.is_dir() && !matches!(dir.to_str(), Some("/tmp" | "/var")) {
                    return Err(io::ErrorKind::NotADirectory.into());
                }
                if dir.join(".git").try_exists()? {
                    return Err(io::Error::other(
                        "choose a private directory outside a checkout",
                    ));
                }
            }
            Err(e) if e.kind() == io::ErrorKind::NotFound => {}
            Err(e) => return Err(e),
        }
    }
    directory(&path, true)?;
    directory(&path.join(DOMAIN_PROOF), true)?;
    Ok(path)
}

#[derive(Debug, Clone)]
pub struct ProofSource(PathBuf);

fn standard_cache(root: &Path) -> io::Result<PathBuf> {
    if !valid_root(root) || fs::canonicalize(root)? != root {
        return Err(io::ErrorKind::InvalidInput.into());
    }
    Ok(root.join(".wordcache"))
}

impl ProofSource {
    pub fn open(root: &Path) -> Option<Self> {
        let path = standard_cache(root).ok()?;
        directory(&path, false).ok()?;
        Some(Self(path))
    }

    pub fn read(&self, key: &str, dependencies: &[u8]) -> Option<Record> {
        let path = record_path(&self.0, DOMAIN_PROOF, key, false).ok()?;
        read_path(path, DOMAIN_PROOF, key, dependencies)
    }
}

pub fn seed_proof(root: &Path, key: &str, dependencies: &[u8], payload: &[u8]) -> io::Result<()> {
    let path = record_path(&standard_cache(root)?, DOMAIN_PROOF, key, true)?;
    write_path(path, DOMAIN_PROOF, key, dependencies, [0; 3], payload)
}

pub fn clear_legacy_markers(root: &Path) -> io::Result<()> {
    let mut pending = vec![standard_cache(root)?];
    while let Some(dir) = pending.pop() {
        directory(&dir, false)?;
        for entry in fs::read_dir(dir)? {
            let entry = entry?;
            let kind = entry.file_type()?;
            let path = entry.path();
            if kind.is_dir() {
                pending.push(path);
            } else if kind.is_file() && path.extension().is_some_and(|ext| ext == "ok") {
                match fs::remove_file(path) {
                    Err(e) if e.kind() == io::ErrorKind::NotFound => {}
                    result => result?,
                }
            }
        }
    }
    Ok(())
}

#[cfg(unix)]
fn owned(meta: &Metadata) -> bool {
    use std::os::unix::fs::MetadataExt;
    unsafe extern "C" {
        fn geteuid() -> u32;
    }
    meta.uid() == unsafe { geteuid() }
        && meta.mode() & 0o022 == 0
        && (meta.is_dir() || meta.nlink() == 1)
}

#[cfg(windows)]
fn owned(meta: &Metadata) -> bool {
    use std::os::windows::fs::MetadataExt;
    meta.file_attributes() & 0x400 == 0
}

#[cfg(not(any(unix, windows)))]
fn owned(_: &Metadata) -> bool {
    false
}

fn directory(path: &Path, create: bool) -> io::Result<()> {
    let meta = match fs::symlink_metadata(path) {
        Err(e) if create && e.kind() == io::ErrorKind::NotFound => {
            let mut builder = fs::DirBuilder::new();
            #[cfg(unix)]
            {
                use std::os::unix::fs::DirBuilderExt;
                builder.mode(0o700);
            }
            builder.recursive(true).create(path)?;
            fs::symlink_metadata(path)?
        }
        result => result?,
    };
    if !meta.is_dir() || !owned(&meta) {
        return Err(io::ErrorKind::PermissionDenied.into());
    }
    Ok(())
}

fn location(root: &Path, domain: &str, key: &str, create: bool) -> io::Result<PathBuf> {
    if !valid_root(root) {
        return Err(io::ErrorKind::InvalidInput.into());
    }
    record_path(root, domain, key, create)
}

fn record_path(root: &Path, domain: &str, key: &str, create: bool) -> io::Result<PathBuf> {
    if !matches!(
        domain,
        DOMAIN_PROOF | "WORD_LOWER_3" | "WORD_OPT_3" | TEST_RECEIPT
    ) || !valid_digest(key)
    {
        return Err(io::ErrorKind::InvalidInput.into());
    }
    directory(root, create)?;
    let shard = root.join(domain);
    directory(&shard, create)?;
    if domain == TEST_RECEIPT {
        let path = shard.join(format!("{key}.v1"));
        #[cfg(unix)]
        {
            use std::os::unix::fs::MetadataExt;
            if fs::symlink_metadata(&shard)?.mode() & 0o7777 != 0o700 {
                return Err(io::ErrorKind::PermissionDenied.into());
            }
            match fs::symlink_metadata(&path) {
                Ok(m) if m.is_file() && owned(&m) && m.mode() & 0o7777 == 0o600 => (),
                Err(e) if create && e.kind() == io::ErrorKind::NotFound => (),
                _ => return Err(io::ErrorKind::PermissionDenied.into()),
            }
        }
        return Ok(path);
    }
    Ok(shard.join(format!("{key}.v3")))
}

fn header(domain: &str, key: &str, dependencies: &[u8]) -> Vec<u8> {
    let mut bytes = Vec::with_capacity(192);
    bytes.extend_from_slice(SCHEMA);
    bytes.push(domain.len() as u8);
    bytes.extend_from_slice(domain.as_bytes());
    bytes.extend_from_slice(key.as_bytes());
    bytes.extend_from_slice(build_id().as_bytes());
    bytes.extend_from_slice(&sha256_bytes(dependencies));
    bytes.push(SUCCESS);
    bytes
}

fn counts_valid(domain: &str, counts: [usize; 3]) -> bool {
    match domain {
        DOMAIN_PROOF | TEST_RECEIPT => counts.into_iter().all(|n| u32::try_from(n).is_ok()),
        _ => counts == [0; 3],
    }
}

pub fn read(root: &Path, domain: &str, key: &str, dependencies: &[u8]) -> Option<Record> {
    let path = location(root, domain, key, false).ok()?;
    read_path(path, domain, key, dependencies)
}

fn read_path(path: PathBuf, domain: &str, key: &str, dependencies: &[u8]) -> Option<Record> {
    let meta = fs::symlink_metadata(&path).ok()?;
    if !meta.is_file() || !owned(&meta) || meta.len() > LIMIT as u64 {
        return None;
    }
    let file = File::open(path).ok()?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        let actual = file.metadata().ok()?;
        if actual.dev() != meta.dev()
            || actual.ino() != meta.ino()
            || !owned(&actual)
            || actual.mode() != meta.mode()
        {
            return None;
        }
    }
    let mut bytes = Vec::with_capacity(meta.len() as usize + 1);
    file.take(meta.len() + 1).read_to_end(&mut bytes).ok()?;
    if bytes.len() as u64 != meta.len() {
        return None;
    }
    let (data, checksum) = bytes.split_at_checked(bytes.len().checked_sub(32)?)?;
    let mut body = data.strip_prefix(header(domain, key, dependencies).as_slice())?;
    let mut next = || {
        let (value, rest) = body.split_first_chunk::<8>()?;
        body = rest;
        usize::try_from(u64::from_le_bytes(*value)).ok()
    };
    let counts = [next()?, next()?, next()?];
    if !counts_valid(domain, counts) || next()? != body.len() || sha256_bytes(data) != checksum {
        return None;
    }
    Some(Record {
        counts,
        payload: body.to_vec(),
    })
}

thread_local! {
    static CAPTURE: std::cell::RefCell<Option<ProofBundle>> = const { std::cell::RefCell::new(None) };
}

impl ProofBundle {
    pub fn capture_crate<T>(
        &mut self,
        name: &str,
        run: impl FnOnce(&crate::CrateProofCache) -> T,
    ) -> T {
        struct Capture<'a> {
            bundle: &'a mut ProofBundle,
            previous: Option<ProofBundle>,
        }

        impl Drop for Capture<'_> {
            fn drop(&mut self) {
                *self.bundle = CAPTURE
                    .replace(self.previous.take())
                    .expect("active proof capture");
            }
        }

        let _capture = Capture {
            previous: CAPTURE.replace(Some(std::mem::take(self))),
            bundle: self,
        };
        run(&crate::CrateProofCache::new("", name))
    }
}

pub fn write(
    root: &Path,
    domain: &str,
    key: &str,
    dependencies: &[u8],
    counts: [usize; 3],
    payload: &[u8],
) -> io::Result<()> {
    if root.as_os_str().is_empty() && domain == DOMAIN_PROOF {
        return CAPTURE.with_borrow_mut(|capture| {
            let bundle = capture.as_mut().ok_or(io::ErrorKind::InvalidInput)?;
            bundle.put(key, dependencies, counts, payload);
            Ok(())
        });
    }
    let path = location(root, domain, key, true)?;
    write_path(path, domain, key, dependencies, counts, payload)
}

fn write_path(
    path: PathBuf,
    domain: &str,
    key: &str,
    dependencies: &[u8],
    counts: [usize; 3],
    payload: &[u8],
) -> io::Result<()> {
    let mut bytes = header(domain, key, dependencies);
    if !counts_valid(domain, counts) || payload.len() > LIMIT - bytes.len() - 64 {
        return Err(io::ErrorKind::InvalidInput.into());
    }
    bytes.reserve_exact(64 + payload.len());
    for n in counts.into_iter().chain([payload.len()]) {
        bytes.extend_from_slice(&(n as u64).to_le_bytes());
    }
    bytes.extend_from_slice(payload);
    bytes.extend_from_slice(&sha256_bytes(&bytes));
    let seq = NEXT.fetch_add(1, Ordering::Relaxed);
    let temp = path.with_extension(format!("{}.{}.tmp", std::process::id(), seq));
    let mut options = OpenOptions::new();
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        options.mode(0o600);
    }
    let mut file = options.create_new(true).write(true).open(&temp)?;
    let written = file.write_all(&bytes);
    drop(file);
    written
        .and_then(|()| fs::rename(&temp, path))
        .inspect_err(|_| {
            let _ = fs::remove_file(&temp);
        })
}

#[cfg(test)]
mod tests;
