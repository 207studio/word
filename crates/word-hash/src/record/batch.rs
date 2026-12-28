use super::{counts_valid, digest, header, read, sha256_bytes, write, ProofSource, Record, LIMIT};
use std::collections::BTreeMap;
use std::io;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

const VERSION: &[u8] = b"WORD_BATCH_3";
const ENTRY: usize = 64 + 32 + 3 * 4 + 4;

#[derive(Debug)]
struct Entry {
    dependencies: [u8; 32],
    counts: [usize; 3],
    payload: Vec<u8>,
    used: std::sync::atomic::AtomicBool,
}

type Index = BTreeMap<[u8; 64], Entry>;

#[derive(Debug, Default)]
pub struct ProofBundle(Index);

impl ProofBundle {
    pub fn load(source: &ProofSource, key: &str, inputs: &[u8]) -> Option<Self> {
        let record = source.read(key, inputs)?;
        if record.counts != [0; 3] {
            return None;
        }
        unpack(super::DOMAIN_PROOF, &record.payload).map(Self)
    }

    pub fn get(&self, key: &str, dependencies: &[u8]) -> Option<Record> {
        Batch::lookup(&self.0, key, dependencies)
    }

    pub fn put(&mut self, key: &str, dependencies: &[u8], counts: [usize; 3], payload: &[u8]) {
        insert(
            &mut self.0,
            super::DOMAIN_PROOF,
            key,
            dependencies,
            counts,
            payload,
        );
    }

    pub fn seed(&mut self, root: &Path, key: &str, inputs: &[u8]) -> io::Result<()> {
        let limit = LIMIT - header(super::DOMAIN_PROOF, key, inputs).len() - 64;
        super::seed_proof(root, key, inputs, &pack(&mut self.0, limit)?)
    }
}

#[derive(Debug)]
pub struct Batch {
    root: PathBuf,
    domain: &'static str,
    key: String,
    entries: Index,
    dirty: bool,
    fallback: OnceLock<Index>,
}

fn take<const N: usize>(input: &mut &[u8]) -> Option<[u8; N]> {
    let (value, rest) = input.split_first_chunk()?;
    *input = rest;
    Some(*value)
}

fn unpack(domain: &str, mut bytes: &[u8]) -> Option<Index> {
    let mut entries = Index::new();
    while !bytes.is_empty() {
        let key = take(&mut bytes)?;
        let dependencies = take(&mut bytes)?;
        let mut number = || Some(u32::from_le_bytes(take(&mut bytes)?) as usize);
        let counts = [number()?, number()?, number()?];
        let length = number()?;
        let (payload, rest) = bytes.split_at_checked(length)?;
        if !counts_valid(domain, counts) || entries.contains_key(&key) {
            return None;
        }
        entries.insert(
            key,
            Entry {
                dependencies,
                counts,
                payload: payload.to_vec(),
                used: false.into(),
            },
        );
        bytes = rest;
    }
    Some(entries)
}

impl Batch {
    pub fn open(root: &Path, domain: &'static str, scope: &str, count: usize) -> Option<Self> {
        if count < 32 {
            return None;
        }
        let key = digest("WORD_BATCH_3", &[domain.as_bytes(), scope.as_bytes()]);
        let entries = read(root, domain, &key, VERSION)
            .and_then(|record| unpack(domain, &record.payload))
            .unwrap_or_default();
        Some(Self {
            root: root.into(),
            domain,
            key,
            entries,
            dirty: false,
            fallback: OnceLock::new(),
        })
    }

    pub fn get(&self, key: &str, dependencies: &[u8]) -> Option<Record> {
        Self::lookup(&self.entries, key, dependencies)
    }

    fn lookup(entries: &Index, key: &str, dependencies: &[u8]) -> Option<Record> {
        let entry = entries.get(key.as_bytes())?;
        if entry.dependencies != sha256_bytes(dependencies) {
            return None;
        }
        entry.used.store(true, std::sync::atomic::Ordering::Relaxed);
        Some(Record {
            counts: entry.counts,
            payload: entry.payload.clone(),
        })
    }

    pub fn put(&mut self, key: &str, dependencies: &[u8], counts: [usize; 3], payload: &[u8]) {
        self.dirty |= insert(
            &mut self.entries,
            self.domain,
            key,
            dependencies,
            counts,
            payload,
        );
    }

    pub fn commit(&mut self) -> io::Result<()> {
        if !self.dirty {
            return Ok(());
        }
        let limit = LIMIT - header(self.domain, &self.key, VERSION).len() - 64;
        let bytes = pack(&mut self.entries, limit)?;
        write(&self.root, self.domain, &self.key, VERSION, [0; 3], &bytes)?;
        self.dirty = false;
        Ok(())
    }
}

fn insert(
    entries: &mut Index,
    domain: &str,
    key: &str,
    dependencies: &[u8],
    counts: [usize; 3],
    payload: &[u8],
) -> bool {
    let Ok(key) = key.as_bytes().try_into() else {
        return false;
    };
    if !counts_valid(domain, counts) || payload.len() > LIMIT {
        return false;
    }
    entries.insert(
        key,
        Entry {
            dependencies: sha256_bytes(dependencies),
            counts,
            payload: payload.to_vec(),
            used: true.into(),
        },
    );
    true
}

fn pack(entries: &mut Index, limit: usize) -> io::Result<Vec<u8>> {
    let mut bytes = Vec::new();
    for active in [true, false] {
        for (key, entry) in &mut *entries {
            if *entry.used.get_mut() != active {
                continue;
            }
            if bytes.len() + ENTRY + entry.payload.len() > limit {
                if active {
                    return Err(io::ErrorKind::FileTooLarge.into());
                }
                continue;
            }
            bytes.extend(key);
            bytes.extend(entry.dependencies);
            for n in entry.counts.into_iter().chain([entry.payload.len()]) {
                bytes.extend((n as u32).to_le_bytes());
            }
            bytes.extend_from_slice(&entry.payload);
        }
    }
    Ok(bytes)
}

#[derive(Debug)]
pub struct Store {
    root: PathBuf,
    domain: &'static str,
    batch: Option<Batch>,
    fallback: Option<ProofSource>,
}

impl Store {
    pub fn new(root: &Path, domain: &'static str, scope: &str, count: usize) -> Self {
        Self {
            root: root.into(),
            domain,
            batch: Batch::open(root, domain, scope, count),
            fallback: None,
        }
    }

    pub fn with_fallback(mut self, source: Option<&ProofSource>) -> Self {
        if self.domain == super::DOMAIN_PROOF {
            self.fallback = source.cloned();
        }
        self
    }

    pub fn get(&self, key: &str, dependencies: &[u8]) -> Option<Record> {
        match &self.batch {
            Some(batch) => batch.get(key, dependencies).or_else(|| {
                let source = self.fallback.as_ref()?;
                let entries = batch.fallback.get_or_init(|| {
                    source
                        .read(&batch.key, VERSION)
                        .and_then(|record| unpack(self.domain, &record.payload))
                        .unwrap_or_default()
                });
                Batch::lookup(entries, key, dependencies)
            }),
            None => read(&self.root, self.domain, key, dependencies)
                .or_else(|| self.fallback.as_ref()?.read(key, dependencies)),
        }
    }

    pub fn put(&mut self, key: &str, dependencies: &[u8], counts: [usize; 3], payload: &[u8]) {
        match &mut self.batch {
            Some(batch) => batch.put(key, dependencies, counts, payload),
            None => {
                let _ = write(&self.root, self.domain, key, dependencies, counts, payload);
            }
        }
    }

    pub fn commit(&mut self) {
        if let Some(batch) = &mut self.batch {
            let _ = batch.commit();
        }
    }
}
