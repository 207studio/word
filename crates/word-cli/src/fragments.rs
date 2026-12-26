use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;
use std::sync::{Mutex, OnceLock};
use word_hash::record;
use word_ir::reloc::OPTIMIZATION_DOMAIN;
use word_ir_lower::FragmentCache;

#[derive(Debug)]
pub(crate) struct Fragments {
    target: String,
    root: Option<PathBuf>,
    proofs: BTreeMap<String, String>,
    stores: [OnceLock<Mutex<record::Store>>; 2],
}

impl Fragments {
    pub(crate) fn new(target: &str, proofs: &BTreeMap<String, String>, enabled: bool) -> Self {
        Self {
            target: target.into(),
            root: enabled.then(record::root).flatten(),
            proofs: if enabled {
                proofs.clone()
            } else {
                BTreeMap::new()
            },
            stores: Default::default(),
        }
    }
    fn records(&self, domain: &str) -> Option<std::sync::MutexGuard<'_, record::Store>> {
        let root = self.root.as_ref()?;
        let (domain, index) = match domain {
            "WORD_LOWER_3" => ("WORD_LOWER_3", 0),
            OPTIMIZATION_DOMAIN => (OPTIMIZATION_DOMAIN, 1),
            _ => return None,
        };
        self.stores[index]
            .get_or_init(|| {
                let mut owners = self
                    .proofs
                    .keys()
                    .filter_map(|name| name.split_once("::").map(|(owner, _)| owner.as_bytes()))
                    .collect::<BTreeSet<_>>();
                owners.insert(self.target.as_bytes());
                let scope =
                    record::digest("WORD_IR_SCOPE_3", &owners.into_iter().collect::<Vec<_>>());
                Mutex::new(record::Store::new(root, domain, &scope, self.proofs.len()))
            })
            .lock()
            .ok()
    }

    pub(crate) fn commit(&self) {
        for store in self.stores.iter().filter_map(OnceLock::get) {
            if let Ok(mut store) = store.lock() {
                store.commit();
            }
        }
    }
}

impl FragmentCache for Fragments {
    fn enabled(&self) -> bool {
        self.root.is_some()
    }

    fn digest(&self, domain: &str, fields: &[&[u8]]) -> String {
        let mut inputs = Vec::with_capacity(fields.len() + 2);
        inputs.push(record::build_id().as_bytes());
        inputs.push(self.target.as_bytes());
        inputs.extend_from_slice(fields);
        record::digest(domain, &inputs)
    }

    fn load(&self, domain: &str, key: &str) -> Option<Vec<u8>> {
        self.records(domain)?
            .get(key, self.target.as_bytes())
            .map(|entry| entry.payload)
    }

    fn store(&self, domain: &str, key: &str, bytes: &[u8]) {
        if let Some(mut store) = self.records(domain) {
            store.put(key, self.target.as_bytes(), [0; 3], bytes);
        }
    }

    fn proof(&self, name: &str) -> Option<&str> {
        self.proofs.get(name).map(String::as_str)
    }

    fn target(&self) -> &str {
        &self.target
    }
}

pub(crate) fn debug_key(
    module: &word_ir::IrModule,
    sources: &word_ast::SourceMap,
    target: &str,
) -> String {
    use word_hash::DomainHasher;
    use word_ir::debug::{DebugEvent, SourceLocation};
    fn position(hash: &mut DomainHasher, sources: &word_ast::SourceMap, loc: SourceLocation) {
        let file = sources.get(loc.file_id);
        hash.write_bool(file.is_some());
        if let Some((owner, path)) = file {
            hash.write_str(owner);
            hash.write_str(path);
        }
        hash.write_u64(loc.line.into());
    }

    let mut module_key = DomainHasher::new("WORD_DEBUG_3");
    module_key.write_str(record::build_id());
    module_key.write_str(target);
    for func in &module.functions {
        let mut key = DomainHasher::new("WORD_DEBUG_3");
        key.write_str(&func.name);
        for block in &func.blocks {
            for (index, inst) in block.insts.iter().enumerate() {
                match inst {
                    word_ir::Inst::SourceLine(loc) => {
                        key.write_tag("line");
                        position(&mut key, sources, *loc);
                    }
                    word_ir::Inst::Debug(event) => match &**event {
                        DebugEvent::Scope(stack) => {
                            key.write_tag("scope");
                            key.write_u64(stack.len() as u64);
                            for site in stack {
                                key.write_str(&site.name);
                                key.write_u64(site.instance.into());
                                position(&mut key, sources, site.call);
                            }
                        }
                        DebugEvent::Local(local) => {
                            key.write_tag("local");
                            key.write_str(&local.name);
                            key.write_u64(local.slot.0.into());
                            key.write_bool(local.indirect);
                            key.write_bool(local.parameter);
                        }
                    },
                    _ => continue,
                }
                key.write_u64(block.id.0.into());
                key.write_u64(index as u64);
            }
        }
        module_key.write_str(&key.finish_hex());
    }
    module_key.finish_hex()
}
