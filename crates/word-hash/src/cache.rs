use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::{fs, io};

use crate::record;

pub const DOMAIN_PROOF: &str = "WORD_PROOF_3";

fn manual_key(hash: &str) -> String {
    record::digest("WORD_MANUAL_3", &[hash.as_bytes()])
}

pub(crate) static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct LockFileGuard {
    path: String,
}

impl Drop for LockFileGuard {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.path);
    }
}

pub struct ProofCache {
    pub(crate) path: String,
    root: PathBuf,
    verified_hashes: BTreeSet<String>,
}

impl ProofCache {
    pub fn load(cache_dir: &str) -> Self {
        let path = Path::new(cache_dir)
            .join("proofs.db")
            .to_string_lossy()
            .into_owned();
        Self {
            root: PathBuf::from(cache_dir),
            path,
            verified_hashes: BTreeSet::new(),
        }
    }

    pub fn record_root(&self) -> &Path {
        &self.root
    }

    pub fn is_verified(&self, hash: &str) -> bool {
        self.verified_hashes.contains(hash)
            || record::read(&self.root, DOMAIN_PROOF, &manual_key(hash), hash.as_bytes()).is_some()
    }

    pub fn mark_verified(&mut self, hash: String) {
        self.verified_hashes.insert(hash);
    }

    pub fn save(&self) -> io::Result<()> {
        if self.verified_hashes.is_empty() {
            return Ok(());
        }
        if let Some(parent) = Path::new(&self.path).parent() {
            if !parent.as_os_str().is_empty() {
                fs::create_dir_all(parent)?;
            }
        }

        const STALE_LOCK_AGE: std::time::Duration = std::time::Duration::from_secs(30);
        let lock_path = format!("{}.lock", self.path);
        let mut acquired = false;
        for _ in 0..50 {
            match fs::OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(&lock_path)
            {
                Ok(_) => {
                    acquired = true;
                    break;
                }
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => {
                    std::thread::sleep(std::time::Duration::from_millis(2));
                }
                Err(e) => return Err(e),
            }
        }
        if !acquired {
            let is_stale = fs::metadata(&lock_path)
                .and_then(|m| m.modified())
                .ok()
                .and_then(|mtime| std::time::SystemTime::now().duration_since(mtime).ok())
                .map(|age| age > STALE_LOCK_AGE)
                .unwrap_or(false);
            if is_stale {
                let _ = fs::remove_file(&lock_path);
                match fs::OpenOptions::new()
                    .write(true)
                    .create_new(true)
                    .open(&lock_path)
                {
                    Ok(_) => acquired = true,
                    Err(e) if e.kind() == io::ErrorKind::AlreadyExists => {}
                    Err(e) => return Err(e),
                }
            }
        }
        if !acquired {
            return Err(io::Error::new(
                io::ErrorKind::WouldBlock,
                format!("failed to acquire proof cache lock '{}'", lock_path),
            ));
        }
        let _guard = LockFileGuard { path: lock_path };

        for hash in &self.verified_hashes {
            record::write(
                &self.root,
                DOMAIN_PROOF,
                &manual_key(hash),
                hash.as_bytes(),
                [0; 3],
                &[],
            )?;
        }
        Ok(())
    }
}

fn is_safe_path_segment(s: &str) -> bool {
    !s.is_empty()
        && s != "."
        && s != ".."
        && !s.contains('/')
        && !s.contains('\\')
        && !s.contains('\0')
        && !s.contains("..")
}

/// Sharded, lock-free atomic per-crate proof cache stored under
/// `<cache_dir>/crates/<crate_name>/<proof_hash>.ok`.
///
/// Each proof entry is committed via temp-file + atomic `rename` within the crate's
/// shard directory, providing zero cross-crate lock contention for parallel builds.
#[derive(Debug, Clone)]
pub struct CrateProofCache {
    crate_name: String,
    crate_dir: PathBuf,
    fallback: Option<record::ProofSource>,
    root: PathBuf,
}

impl CrateProofCache {
    pub fn new(cache_dir: impl AsRef<Path>, crate_name: impl Into<String>) -> Self {
        let crate_name = crate_name.into();
        let crate_dir = cache_dir.as_ref().join("crates").join(&crate_name);
        Self {
            root: cache_dir.as_ref().into(),
            crate_name,
            crate_dir,
            fallback: None,
        }
    }

    pub fn with_fallback(mut self, source: Option<&record::ProofSource>) -> Self {
        self.fallback = source.cloned();
        self
    }

    pub fn fallback(&self) -> Option<&record::ProofSource> {
        self.fallback.as_ref()
    }

    pub fn crate_name(&self) -> &str {
        &self.crate_name
    }

    pub fn cache_dir(&self) -> &Path {
        &self.crate_dir
    }

    /// Returns the `.ok` marker path for `proof_hash`, or `None` if `crate_name` or
    /// `proof_hash` is not a safe single path segment.
    pub fn entry_path(&self, proof_hash: &str) -> Option<PathBuf> {
        if !is_safe_path_segment(&self.crate_name) || !is_safe_path_segment(proof_hash) {
            return None;
        }
        Some(self.crate_dir.join(format!("{}.ok", proof_hash)))
    }

    pub fn record_root(&self) -> Option<&Path> {
        is_safe_path_segment(&self.crate_name).then_some(&self.root)
    }

    pub fn is_verified(&self, proof_hash: &str) -> bool {
        match self.entry_path(proof_hash) {
            Some(path) => {
                path.is_file()
                    && record::read(
                        &self.crate_dir,
                        DOMAIN_PROOF,
                        &manual_key(proof_hash),
                        proof_hash.as_bytes(),
                    )
                    .is_some()
            }
            None => false,
        }
    }

    /// Atomically persists `<cache_dir>/crates/<crate_name>/<proof_hash>.ok` via
    /// same-directory temp file + `rename`.
    pub fn mark_verified(&self, proof_hash: &str) -> io::Result<()> {
        let final_path = self.entry_path(proof_hash).ok_or_else(|| {
            io::Error::new(
                io::ErrorKind::InvalidInput,
                format!(
                    "unsafe crate name '{}' or proof hash '{}'",
                    self.crate_name, proof_hash
                ),
            )
        })?;
        record::write(
            &self.crate_dir,
            DOMAIN_PROOF,
            &manual_key(proof_hash),
            proof_hash.as_bytes(),
            [0; 3],
            &[],
        )?;

        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let tmp_name = format!(".tmp.{}.{}.{}", std::process::id(), seq, proof_hash);
        let tmp_path = self.crate_dir.join(tmp_name);
        if let Err(e) = fs::write(&tmp_path, manual_key(proof_hash)) {
            let _ = fs::remove_file(&tmp_path);
            return Err(e);
        }
        if let Err(e) = fs::rename(&tmp_path, &final_path) {
            let _ = fs::remove_file(&tmp_path);
            return Err(e);
        }
        Ok(())
    }

    /// Returns the number of persisted `.ok` proof certificates in this crate's shard.
    pub fn count_verified(&self) -> usize {
        if !is_safe_path_segment(&self.crate_name) {
            return 0;
        }
        let Ok(entries) = fs::read_dir(&self.crate_dir) else {
            return 0;
        };
        entries
            .filter_map(|e| e.ok())
            .filter(|e| {
                e.path()
                    .extension()
                    .and_then(|ext| ext.to_str())
                    .map(|ext| {
                        ext == "ok"
                            && e.path()
                                .file_stem()
                                .and_then(|s| s.to_str())
                                .is_some_and(|hash| self.is_verified(hash))
                    })
                    .unwrap_or(false)
            })
            .count()
    }

    /// Removes this crate's proof shard directory if present.
    pub fn clear(&self) -> io::Result<()> {
        if !is_safe_path_segment(&self.crate_name) {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                format!("unsafe crate name '{}'", self.crate_name),
            ));
        }
        if self.crate_dir.exists() {
            fs::remove_dir_all(&self.crate_dir)?;
        }
        Ok(())
    }
}
