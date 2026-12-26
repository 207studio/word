use super::batch::Batch;
use super::*;

struct Cache(PathBuf);

#[test]
fn batched_records_validate_each_key_and_publish_together() {
    let cache = Cache::new();
    let first = digest(DOMAIN_PROOF, &[b"first"]);
    let second = digest(DOMAIN_PROOF, &[b"second"]);
    let open = || Batch::open(&cache.0, DOMAIN_PROOF, "fixture", 50).unwrap();
    let mut batch = open();
    batch.put(&first, b"a", [1, 2, 3], b"first");
    batch.put(&second, b"b", [4, 5, 6], b"second");
    assert!(open().get(&first, b"a").is_none());
    batch.commit().unwrap();
    let mut snapshot = open();
    assert!(snapshot.get(&second, b"a").is_none());
    assert_eq!(snapshot.get(&first, b"a").unwrap().counts, [1, 2, 3]);
    assert_eq!(snapshot.get(&second, b"b").unwrap().payload, b"second");
    snapshot.put(&second, b"c", [7, 8, 9], b"changed");
    snapshot.commit().unwrap();
    assert_eq!(open().get(&first, b"a").unwrap().payload, b"first");
    assert_eq!(open().get(&second, b"c").unwrap().counts, [7, 8, 9]);
    let path = fs::read_dir(cache.0.join(DOMAIN_PROOF))
        .unwrap()
        .next()
        .unwrap()
        .unwrap()
        .path();
    fs::write(path, b"short").unwrap();
    assert!(open().get(&first, b"a").is_none());
}

impl Cache {
    fn new() -> Self {
        let path = std::env::temp_dir().join(format!(
            "word-cache-v3-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&path).unwrap();
        Self(path)
    }
}

impl Drop for Cache {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

#[test]
fn validates_the_complete_envelope_even_with_a_fresh_checksum() {
    let cache = Cache::new();
    let key = digest(DOMAIN_PROOF, &[b"f"]);
    let path = cache.0.join(DOMAIN_PROOF).join(format!("{key}.v3"));
    let load = || read(&cache.0, DOMAIN_PROOF, &key, b"deps");
    let save = || write(&cache.0, DOMAIN_PROOF, &key, b"deps", [11, 7, 3], b"plan").unwrap();
    assert!(load().is_none());
    assert!(!path.parent().unwrap().exists());
    save();
    assert_eq!(
        load(),
        Some(Record {
            counts: [11, 7, 3],
            payload: b"plan".to_vec()
        })
    );
    assert!(read(&cache.0, DOMAIN_PROOF, &key, b"other").is_none());
    let valid = fs::read(&path).unwrap();
    for len in [0, 1, 31, 32, valid.len() - 1] {
        fs::write(&path, &valid[..len]).unwrap();
        assert!(load().is_none());
    }
    let prefix_len = header(DOMAIN_PROOF, &key, b"deps").len();
    let checksum_at = valid.len() - 32;
    for at in [
        0,
        SCHEMA.len(),
        SCHEMA.len() + 1,
        prefix_len - 161,
        prefix_len - 97,
        prefix_len - 33,
        prefix_len - 1,
        prefix_len + 7,
        prefix_len + 24,
    ] {
        let mut corrupted = valid.clone();
        corrupted[at] ^= 1;
        let recomputed = sha256_bytes(&corrupted[..checksum_at]);
        corrupted[checksum_at..].copy_from_slice(&recomputed);
        fs::write(&path, corrupted).unwrap();
        assert!(load().is_none(), "accepted modified field at {at}");
    }
    for at in [checksum_at - 1, checksum_at] {
        let mut corrupted = valid.clone();
        corrupted[at] ^= 1;
        fs::write(&path, corrupted).unwrap();
        assert!(load().is_none());
    }
    save();
    assert_eq!(fs::read(path).unwrap(), valid);
}

#[test]
fn domains_paths_and_fields_are_unambiguous() {
    let cache = Cache::new();
    let domain = "WORD_LOWER_3";
    let key = digest(domain, &[b"ab", b"c"]);
    assert_ne!(key, digest(domain, &[b"a", b"bc"]));
    assert_ne!(key, digest("WORD_OPT_3", &[b"ab", b"c"]));
    for (root, kind, id) in [
        (cache.0.join(".wordcache"), domain, key.as_str()),
        (cache.0.join(".."), domain, &key),
        (cache.0.clone(), "../invalid", &key),
        (cache.0.clone(), domain, "../f"),
    ] {
        assert!(write(&root, kind, id, &[], [0; 3], &[]).is_err());
        assert!(read(&root, kind, id, &[]).is_none());
    }
    assert_eq!(fs::read_dir(&cache.0).unwrap().count(), 0);
}

#[cfg(unix)]
#[test]
fn linked_or_shared_records_are_never_proofs() {
    use std::os::unix::fs::{symlink, PermissionsExt};
    let cache = Cache::new();
    let key = digest(DOMAIN_PROOF, &[b"x"]);
    let path = cache.0.join(DOMAIN_PROOF).join(format!("{key}.v3"));
    let load = || read(&cache.0, DOMAIN_PROOF, &key, &[]);
    write(&cache.0, DOMAIN_PROOF, &key, &[], [0; 3], &[]).unwrap();
    assert!(load().is_some());
    let other = cache.0.join("other");
    fs::hard_link(&path, &other).unwrap();
    assert!(load().is_none());
    fs::remove_file(&other).unwrap();
    fs::set_permissions(&path, fs::Permissions::from_mode(0o666)).unwrap();
    assert!(load().is_none());
    fs::set_permissions(&path, fs::Permissions::from_mode(0o600)).unwrap();
    fs::rename(&path, &other).unwrap();
    symlink(&other, &path).unwrap();
    assert!(load().is_none());
    let shard = cache.0.join(DOMAIN_PROOF);
    let destination = cache.0.join("external");
    fs::rename(&shard, &destination).unwrap();
    symlink(&destination, &shard).unwrap();
    assert!(write(&cache.0, DOMAIN_PROOF, &key, &[], [0; 3], &[]).is_err());
    assert!(load().is_none());
}
