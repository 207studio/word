use crate::Span;
use std::collections::BTreeMap;
use std::sync::Arc;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct ByteRange {
    pub file_id: u32,
    pub start: usize,
    pub end: usize,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum ExpansionRole {
    Written,
    ForLowerBound,
    ForUpperBound,
    ForGuard,
    ForBinding,
    ForLoop,
    ForIncrement,
    ForBreakFlag,
    ForExitGuard,
    ForExitBreak,
    ForSave,
    ForRestore,
    ForPeelFlag,
    ForPeelBinding,
    ForPeelLoop,
    ForPeelReset,
    ForPeelRestore,
    ForPeelFinish,
    ForBreakAssign,
    ForBreakGuard,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct NodeKey {
    pub source_item: (u32, u32),
    pub lexical_child_path: Vec<u32>,
    pub expansion_role: ExpansionRole,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Origin {
    Source(ByteRange),
    Generated(NodeKey, ExpansionRole),
}

#[derive(Debug, Clone, Default)]
pub struct OriginTable(BTreeMap<NodeKey, Origin>);

impl OriginTable {
    pub fn iter(&self) -> impl Iterator<Item = (&NodeKey, &Origin)> {
        self.0.iter()
    }

    pub fn get(&self, key: &NodeKey) -> Option<&Origin> {
        self.0.get(key)
    }

    pub fn range<'a>(&'a self, mut key: &'a NodeKey) -> Option<ByteRange> {
        loop {
            match self.get(key)? {
                Origin::Source(range) => return Some(*range),
                Origin::Generated(parent, _) => key = parent,
            }
        }
    }

    pub fn record(&mut self, key: NodeKey, origin: Origin) {
        match &origin {
            Origin::Source(range) => {
                assert_eq!(key.source_item.0, range.file_id);
                assert_eq!(key.expansion_role, ExpansionRole::Written);
            }
            Origin::Generated(parent, role) => {
                assert_eq!(key.source_item, parent.source_item);
                assert_eq!(&key.expansion_role, role);
                assert!(self.0.contains_key(parent));
            }
        }
        assert!(self.0.insert(key, origin).is_none());
    }
}

#[derive(Debug, Clone)]
pub struct SourceSnapshot {
    file_id: u32,
    text: Arc<str>,
    content_hash: u64,
    line_starts: Arc<[usize]>,
}

impl SourceSnapshot {
    pub fn new(file_id: u32, text: impl Into<Arc<str>>) -> Self {
        let text = text.into();
        let mut starts = vec![0];
        let mut hash = 0xcbf29ce484222325u64;
        for (offset, byte) in text.bytes().enumerate() {
            hash = (hash ^ u64::from(byte)).wrapping_mul(0x100000001b3);
            if byte == b'\n' {
                starts.push(offset + 1);
            }
        }
        Self {
            file_id,
            text,
            content_hash: hash,
            line_starts: starts.into(),
        }
    }

    pub fn with_file_id(&self, file_id: u32) -> Self {
        Self {
            file_id,
            ..self.clone()
        }
    }

    pub fn file_id(&self) -> u32 {
        self.file_id
    }
    pub fn text(&self) -> &Arc<str> {
        &self.text
    }
    pub fn content_hash(&self) -> u64 {
        self.content_hash
    }
    pub fn line_starts(&self) -> &[usize] {
        &self.line_starts
    }

    pub fn slice(&self, range: ByteRange) -> Option<&str> {
        if range.file_id != self.file_id {
            return None;
        }
        self.text.get(range.start..range.end)
    }

    pub fn span(&self, offset: usize) -> Option<Span> {
        let line = self.line_starts.partition_point(|&start| start <= offset);
        let col = self
            .text
            .get(self.line_starts[line - 1]..offset)?
            .chars()
            .count()
            + 1;
        Some(Span::with_file(self.file_id, line, col))
    }
}

#[derive(Debug, Clone, Default)]
pub struct SourceMap {
    files: Vec<(String, String)>,
    snapshots: BTreeMap<u32, SourceSnapshot>,
    origins: BTreeMap<u32, Arc<OriginTable>>,
}

impl SourceMap {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn add_file(&mut self, crate_name: impl Into<String>, path: impl Into<String>) -> u32 {
        let id = self.files.len() as u32;
        self.files.push((crate_name.into(), path.into()));
        id
    }

    pub fn add_source(
        &mut self,
        crate_name: impl Into<String>,
        path: impl Into<String>,
        text: impl Into<Arc<str>>,
    ) -> u32 {
        let id = self.add_file(crate_name, path);
        self.snapshots.insert(id, SourceSnapshot::new(id, text));
        id
    }

    pub fn snapshot(&self, file_id: u32) -> Option<&SourceSnapshot> {
        self.snapshots.get(&file_id)
    }

    pub fn add_snapshot(
        &mut self,
        crate_name: impl Into<String>,
        path: impl Into<String>,
        snapshot: SourceSnapshot,
    ) -> u32 {
        let id = self.add_file(crate_name, path);
        self.snapshots.insert(id, snapshot.with_file_id(id));
        id
    }

    pub fn set_origins(&mut self, file_id: u32, origins: OriginTable) {
        assert!(self.snapshots.contains_key(&file_id));
        assert!(origins.iter().all(|(key, _)| key.source_item.0 == file_id));
        self.origins.insert(file_id, Arc::new(origins));
    }

    pub fn origins(&self, file_id: u32) -> Option<&OriginTable> {
        self.origins.get(&file_id).map(Arc::as_ref)
    }

    pub fn get(&self, file_id: u32) -> Option<(&str, &str)> {
        self.files
            .get(file_id as usize)
            .map(|(c, p)| (c.as_str(), p.as_str()))
    }

    pub fn remap_path(&mut self, from: &str, to: &str) {
        for (_, path) in &mut self.files {
            if path == from {
                *path = to.to_string();
            }
        }
    }
}
