use crate::{Sha256, SCHEMA_VERSION};

/// Domain-separated, length-prefixed SHA-256 structured hasher.
pub struct DomainHasher {
    inner: Sha256,
    types: crate::ProofTypes,
}

impl DomainHasher {
    pub fn new(domain: &str) -> Self {
        let mut h = Self {
            inner: Sha256::new(),
            types: Default::default(),
        };
        h.write_tag("DOMAIN");
        h.write_str(domain);
        h.write_tag("SCHEMA");
        h.write_str(SCHEMA_VERSION);
        h
    }

    pub(crate) fn with_types(mut self, types: &crate::ProofTypes) -> Self {
        self.types = types.clone();
        self
    }
    pub(crate) fn write_type_name(&mut self, name: &str) {
        let s = self.types.ty(name);
        self.inner.update(&(s.len() as u64).to_le_bytes());
        self.inner.update(s.as_bytes());
    }

    pub fn write_tag(&mut self, tag: &str) {
        self.inner.update(&[0x01]);
        self.write_str(tag);
    }

    pub fn write_bytes(&mut self, data: &[u8]) {
        self.inner.update(&(data.len() as u64).to_le_bytes());
        self.inner.update(data);
    }

    pub fn write_str(&mut self, s: &str) {
        self.write_bytes(s.as_bytes());
    }

    pub fn write_u64(&mut self, v: u64) {
        self.inner.update(&v.to_le_bytes());
    }

    pub fn write_i64(&mut self, v: i64) {
        self.inner.update(&v.to_le_bytes());
    }

    pub fn write_bool(&mut self, b: bool) {
        self.inner.update(&[if b { 1 } else { 0 }]);
    }

    pub fn write_expression(
        &mut self,
        expr: &word_ast::Expr,
        locals: &std::collections::HashMap<String, String>,
    ) {
        crate::expr::hash_expr(self, expr, locals);
    }

    pub fn finish_hex(self) -> String {
        self.inner.finalize_hex()
    }
}
