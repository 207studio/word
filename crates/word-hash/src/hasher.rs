use crate::{SCHEMA_VERSION, Sha256};

/// Domain-separated, length-prefixed SHA-256 structured hasher.
pub(crate) struct DomainHasher {
    inner: Sha256,
}

impl DomainHasher {
    pub(crate) fn new(domain: &str) -> Self {
        let mut h = Self {
            inner: Sha256::new(),
        };
        h.write_tag("DOMAIN");
        h.write_str(domain);
        h.write_tag("SCHEMA");
        h.write_str(SCHEMA_VERSION);
        h
    }

    pub(crate) fn write_tag(&mut self, tag: &str) {
        self.inner.update(&[0x01]);
        self.write_str(tag);
    }

    pub(crate) fn write_bytes(&mut self, data: &[u8]) {
        self.inner.update(&(data.len() as u64).to_le_bytes());
        self.inner.update(data);
    }

    pub(crate) fn write_str(&mut self, s: &str) {
        self.write_bytes(s.as_bytes());
    }

    pub(crate) fn write_u64(&mut self, v: u64) {
        self.inner.update(&v.to_le_bytes());
    }

    pub(crate) fn write_i64(&mut self, v: i64) {
        self.inner.update(&v.to_le_bytes());
    }

    pub(crate) fn write_bool(&mut self, b: bool) {
        self.inner.update(&[if b { 1 } else { 0 }]);
    }

    pub(crate) fn finish_hex(self) -> String {
        self.inner.finalize_hex()
    }
}
