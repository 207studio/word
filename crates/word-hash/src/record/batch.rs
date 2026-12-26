use super::{counts_valid, digest, read, sha256_bytes, write, Record, LIMIT};
use std::collections::BTreeMap;
use std::io;
use std::path::{Path, PathBuf};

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

#[derive(Debug)]
pub struct Batch {
    root: PathBuf,
    domain: &'static str,
    key: String,
    entries: Index,
    dirty: bool,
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
        })
    }

    pub fn get(&self, key: &str, dependencies: &[u8]) -> Option<Record> {
        let entry = self.entries.get(key.as_bytes())?;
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
        let Ok(key) = key.as_bytes().try_into() else {
            return;
        };
        if !counts_valid(self.domain, counts) || payload.len() > LIMIT {
            return;
        }
        self.entries.insert(
            key,
            Entry {
                dependencies: sha256_bytes(dependencies),
                counts,
                payload: payload.to_vec(),
                used: true.into(),
            },
        );
        self.dirty = true;
    }

    pub fn commit(&mut self) -> io::Result<()> {
        if !self.dirty {
            return Ok(());
        }
        let mut bytes = Vec::new();
        for (key, entry) in &mut self.entries {
            if !*entry.used.get_mut() {
                continue;
            }
            if bytes.len() + ENTRY + entry.payload.len() > LIMIT {
                return Err(io::ErrorKind::FileTooLarge.into());
            }
            bytes.extend(key);
            bytes.extend(entry.dependencies);
            for n in entry.counts.into_iter().chain([entry.payload.len()]) {
                bytes.extend((n as u32).to_le_bytes());
            }
            bytes.extend_from_slice(&entry.payload);
        }
        write(&self.root, self.domain, &self.key, VERSION, [0; 3], &bytes)?;
        self.dirty = false;
        Ok(())
    }
}

#[derive(Debug)]
pub struct Store {
    root: PathBuf,
    domain: &'static str,
    batch: Option<Batch>,
}

impl Store {
    pub fn new(root: &Path, domain: &'static str, scope: &str, count: usize) -> Self {
        Self {
            root: root.into(),
            domain,
            batch: Batch::open(root, domain, scope, count),
        }
    }

    pub fn get(&self, key: &str, dependencies: &[u8]) -> Option<Record> {
        match &self.batch {
            Some(batch) => batch.get(key, dependencies),
            None => read(&self.root, self.domain, key, dependencies),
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
