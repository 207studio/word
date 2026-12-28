use super::*;
use std::ops::{Deref, DerefMut};
use word_ir::live::{self, RuntimePlan, SpanKind};

#[derive(Default)]
pub(super) struct Needs<'a> {
    pub strings: BTreeSet<u32>,
    pub tables: BTreeSet<&'a [word_ir::FuncId]>,
    pub imports: BTreeSet<&'a str>,
    pub writer: bool,
    pub memory: bool,
    pub stack: bool,
    pub ret1: bool,
    pub helpers: BTreeMap<IntrinsicKind, usize>,
}

impl<'a> Needs<'a> {
    pub fn scan(module: &'a IrModule) -> Self {
        let mut needs = Self::default();
        for f in &module.functions {
            needs.memory |= f.is_extern_c && abi::export_has_pointer(f);
            if f.leaf_const_ret.is_some() {
                continue;
            }
            for block in &f.blocks {
                needs.ret1 |= matches!(f.ret_ty, IrRetTy::Slice)
                    && matches!(block.term, Terminator::Return { .. });
                for inst in &block.insts {
                    match inst {
                        Inst::StrPtr { str_id, .. } => {
                            needs.strings.insert(str_id.0);
                        }
                        Inst::SlotAddr { .. } => needs.stack = true,
                        Inst::Load { .. } | Inst::Store { .. } => needs.memory = true,
                        Inst::MemCopy { size, .. } | Inst::MemZero { size, .. } => {
                            needs.memory |= *size > 0
                        }
                        Inst::CallTable {
                            callees, dst_len, ..
                        } => {
                            needs.tables.insert(callees);
                            needs.ret1 |= dst_len.is_some();
                        }
                        Inst::Call {
                            dst_len: Some(_), ..
                        } => needs.ret1 = true,
                        Inst::ExternCall { name, .. } => {
                            needs.imports.insert(name);
                        }
                        Inst::Intrinsic {
                            kind: IntrinsicKind::IoWriteFloat,
                            ..
                        } => needs.writer = true,
                        Inst::Intrinsic { kind, .. } => {
                            if let Some(count) = runtime::param_count(*kind) {
                                needs.helpers.insert(*kind, count);
                                needs.memory |= *kind != IntrinsicKind::SyncWakeOne;
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
        needs.memory |=
            needs.stack || !needs.strings.is_empty() || !needs.imports.is_empty() || needs.writer;
        needs
    }
}

pub(super) enum Reference {
    Call(u32),
    Table(u32),
    Global(u32),
    String(u32),
    Memory,
}

#[derive(Default)]
pub(super) struct Body {
    bytes: Vec<u8>,
    refs: Vec<(usize, Reference)>,
}

impl Deref for Body {
    type Target = Vec<u8>;
    fn deref(&self) -> &Self::Target {
        &self.bytes
    }
}

impl DerefMut for Body {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.bytes
    }
}

impl Body {
    pub fn reference(&mut self, target: Reference) {
        if live::recording() {
            self.refs.push((self.bytes.len(), target));
        }
    }

    pub fn call(&mut self, index: u32) {
        self.reference(Reference::Call(index));
        self.push(0x10);
        write_uleb(self, index);
    }

    pub fn memory_copy(&mut self) {
        self.memory(&[0xfc, 0x0a, 0, 0]);
    }

    pub fn memory_fill(&mut self) {
        self.memory(&[0xfc, 0x0b, 0]);
    }

    pub fn memory(&mut self, bytes: &[u8]) {
        self.reference(Reference::Memory);
        self.extend_from_slice(bytes);
    }
}

#[derive(Default)]
pub(super) struct Recorder {
    plan: RuntimePlan,
    names: Vec<(String, SpanKind)>,
    globals: Vec<&'static str>,
    pending: usize,
}

impl Recorder {
    pub fn new(
        module: &IrModule,
        imports: &[IrExtern],
        helpers: &BTreeMap<IntrinsicKind, u32>,
    ) -> Self {
        let mut rec = Self::default();
        if live::recording() {
            for ext in imports {
                rec.plan.imports.insert(ext.name.clone());
                rec.names.push((ext.name.clone(), SpanKind::Import));
            }
            for f in &module.functions {
                rec.names.push((f.name.clone(), SpanKind::Function));
            }
            for kind in helpers.keys() {
                let name = format!("$rt_{kind:?}");
                rec.plan.planned.insert(name.clone());
                rec.names.push((name, SpanKind::Helper));
            }
        }
        rec
    }

    pub fn publish(self) {
        live::publish(self.plan);
    }

    pub fn import(&mut self, start: usize, end: usize, name: &str) {
        if live::recording() {
            self.plan.span("import", start, end, name, SpanKind::Import);
        }
    }

    pub fn memory(&mut self, start: usize, end: usize) {
        if live::recording() {
            self.plan
                .span("memory", start, end, "$memory", SpanKind::Data);
        }
    }

    pub fn strings(
        &mut self,
        base: usize,
        ids: &BTreeSet<u32>,
        addresses: &[i32],
        strings: &[word_ir::IrLiteral],
    ) {
        if live::recording() {
            for &id in ids {
                let start = base + (addresses[id as usize] - WASM_RODATA_BASE) as usize;
                let end = start + strings[id as usize].as_bytes().len() + 1;
                self.plan
                    .span("data", start, end, &format!("$str.{id}"), SpanKind::Data);
            }
        }
    }

    pub fn wrapper(&mut self, name: &str) {
        if live::recording() {
            self.names
                .push((format!("$wrapper.{name}"), SpanKind::Startup));
        }
    }

    pub fn export(&mut self, name: &str, kind: u8, index: u32) {
        if live::recording() {
            self.plan.exports.insert(name.into());
            if kind == 0 {
                self.plan.roots.insert(self.names[index as usize].0.clone());
            }
        }
    }

    pub fn global(&mut self, start: usize, end: usize, name: &'static str) {
        if live::recording() {
            self.globals.push(name);
            self.plan.span("global", start, end, name, SpanKind::Data);
        }
    }

    pub fn elements(&mut self, start: usize, end: usize, base: u32, entries: &[(usize, u32)]) {
        if live::recording() {
            self.plan.span(
                "element",
                start,
                end,
                &format!("$table.{base}"),
                SpanKind::Data,
            );
            for &(at, index) in entries {
                self.plan.edge(at, &self.names[index as usize].0);
            }
        }
    }

    pub fn body(&mut self, index: usize, start: usize, body: &Body) {
        if !live::recording() {
            return;
        }
        let (owner, kind) = &self.names[index];
        self.plan
            .span("code", start, start + body.len(), owner, *kind);
        for (offset, target) in &body.refs {
            let target = match *target {
                Reference::Table(base) => &format!("$table.{base}"),
                Reference::Call(index) => &self.names[index as usize].0,
                Reference::Global(index) => self.globals[index as usize],
                Reference::String(id) => &format!("$str.{id}"),
                Reference::Memory => "$memory",
            };
            self.plan.edge(start + offset, target);
        }
    }

    pub fn section(&mut self, out: &mut Vec<u8>, id: u8, data: &[u8]) {
        out.push(id);
        write_uleb(out, data.len() as u32);
        let base = out.len();
        for span in &mut self.plan.spans[self.pending..] {
            span.start += base;
            span.end += base;
            for edge in &mut span.relocations {
                edge.offset += base;
            }
        }
        self.pending = self.plan.spans.len();
        out.extend_from_slice(data);
    }
}
