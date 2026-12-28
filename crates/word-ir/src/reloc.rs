use crate::debug::{DebugEvent, SourceLocation};
use crate::{FuncId, Inst, IrExtern, IrFunc, IrLiteral, IrParam, StrId};

mod codec;
mod tables;
pub use tables::CallTables;

pub const OPTIMIZATION_DOMAIN: &str = "WORD_OPT_3";

pub trait FragmentCache {
    fn enabled(&self) -> bool {
        true
    }
    fn digest(&self, domain: &str, fields: &[&[u8]]) -> String;
    fn load(&self, domain: &str, key: &str) -> Option<Vec<u8>>;
    fn store(&self, domain: &str, key: &str, bytes: &[u8]);
    fn proof(&self, name: &str) -> Option<&str>;
    fn target(&self) -> &str;
}

pub struct Fragment {
    pub function: RelocFunc,
    pub optimization: Option<Optimization>,
}

pub struct Optimization {
    pub before_inline: Option<RelocFunc>,
    pub retry: Option<RelocFunc>,
    pub input_digest: Option<String>,
    pub stable_before: bool,
    pub stable_after: bool,
    pub candidate: bool,
    pub shared: bool,
    pub decisions: Vec<Decision>,
}

pub struct Decision {
    pub name: String,
    pub digest: String,
    pub visited: bool,
    pub accepted: bool,
}

pub struct RelocFunc {
    local_ir: IrFunc,
    callee_keys: Vec<String>,
    address_keys: Vec<String>,
    pub extern_sigs: Vec<IrExtern>,
    pub literals: Vec<IrLiteral>,
    pub helpers: Vec<String>,
    origin_keys: Vec<String>,
}

pub fn visit_origins(
    func: &mut IrFunc,
    mut visit: impl FnMut(&mut SourceLocation) -> Option<()>,
) -> Option<()> {
    for inst in func.blocks.iter_mut().flat_map(|b| &mut b.insts) {
        match inst {
            Inst::SourceLine(loc) => visit(loc)?,
            Inst::Debug(event) => {
                if let DebugEvent::Scope(scope) = event.as_mut() {
                    for site in scope {
                        visit(&mut site.call)?;
                    }
                }
            }
            _ => {}
        }
    }
    Some(())
}

fn intern<T: Clone + PartialEq>(table: &mut Vec<T>, item: &T) -> u32 {
    let index = table.iter().position(|s| s == item).unwrap_or_else(|| {
        table.push(item.clone());
        table.len() - 1
    });
    index as u32
}

fn extern_sigs(func: &IrFunc) -> Vec<IrExtern> {
    let mut sigs = std::collections::BTreeMap::new();
    for inst in func.blocks.iter().flat_map(|b| &b.insts) {
        if let Inst::ExternCall {
            name,
            arg_tys,
            ret_ty,
            ..
        } = inst
        {
            sigs.entry(name).or_insert_with(|| IrExtern {
                name: name.clone(),
                arg_tys: arg_tys.clone(),
                ret_ty: *ret_ty,
            });
        }
    }
    sigs.into_values().collect()
}

impl RelocFunc {
    pub fn capture(
        func: &IrFunc,
        names: &[String],
        strings: &[IrLiteral],
        origins: &[String],
        order: &[StrId],
        helpers: Vec<String>,
    ) -> Self {
        let mut local_ir = func.clone();
        local_ir.id = FuncId(0);
        let mut callee_keys = Vec::new();
        let mut address_keys = Vec::new();
        let mut literals = Vec::new();
        for id in order {
            intern(&mut literals, &strings[id.0 as usize]);
        }
        for inst in local_ir.blocks.iter_mut().flat_map(|b| &mut b.insts) {
            for callee in inst.callees_mut() {
                callee.0 = intern(&mut callee_keys, &names[callee.0 as usize]);
            }
            match inst {
                Inst::FuncAddr { func, .. } => {
                    func.0 = intern(&mut address_keys, &names[func.0 as usize])
                }
                Inst::StrPtr { str_id, .. } => {
                    str_id.0 = intern(&mut literals, &strings[str_id.0 as usize])
                }
                _ => {}
            }
        }
        let mut origin_keys = Vec::new();
        visit_origins(&mut local_ir, |loc| {
            loc.file_id = intern(&mut origin_keys, &origins[loc.file_id as usize]);
            Some(())
        });
        Self {
            extern_sigs: extern_sigs(&local_ir),
            local_ir,
            callee_keys,
            address_keys,
            literals,
            helpers,
            origin_keys,
        }
    }

    pub fn resolve(
        self,
        name: &str,
        id: FuncId,
        function: impl Fn(&str) -> Option<FuncId>,
        literal: impl Fn(&IrLiteral) -> Option<StrId>,
        origin: impl Fn(&str, u32) -> Option<u32>,
    ) -> Option<IrFunc> {
        let mut f = self.local_ir;
        if f.name != name {
            return None;
        }
        f.id = id;
        for inst in f.blocks.iter_mut().flat_map(|b| &mut b.insts) {
            for callee in inst.callees_mut() {
                *callee = function(self.callee_keys.get(callee.0 as usize)?)?;
            }
            match inst {
                Inst::FuncAddr { func, .. } => {
                    *func = function(self.address_keys.get(func.0 as usize)?)?
                }
                Inst::StrPtr { str_id, .. } => {
                    *str_id = literal(self.literals.get(str_id.0 as usize)?)?
                }
                _ => {}
            }
        }
        visit_origins(&mut f, |loc| {
            loc.file_id = origin(self.origin_keys.get(loc.file_id as usize)?, loc.line)?;
            Some(())
        })?;
        Some(f)
    }

    fn valid(&self) -> bool {
        let f = &self.local_ir;
        let value = |v: crate::ValueId| (v.0 as usize) < f.value_types.len();
        let slot = |s: crate::SlotId| (s.0 as usize) < f.slots.len();
        let origin = |l: SourceLocation| (l.file_id as usize) < self.origin_keys.len();
        f.id == FuncId(0)
            && self.extern_sigs == extern_sigs(f)
            && !f.blocks.is_empty()
            && f.slots.iter().enumerate().all(|(i, s)| {
                s.id.0 as usize == i
                    && s.size >= 0
                    && s.align > 0
                    && (s.align as u32).is_power_of_two()
            })
            && f.params.iter().all(|p| match p {
                IrParam::Scalar { val, .. } => value(*val),
                IrParam::Slice { ptr, len, .. } => value(*ptr) && value(*len),
                IrParam::AggPtr { ptr, size, .. } => value(*ptr) && *size >= 0,
            })
            && f.blocks.iter().enumerate().all(|(i, b)| {
                b.id.0 as usize == i
                    && b.params.iter().all(|&(v, _)| value(v))
                    && b.term.uses().into_iter().all(value)
                    && b.term
                        .successors()
                        .iter()
                        .all(|t| (t.0 as usize) < f.blocks.len())
                    && b.insts.iter().all(|inst| {
                        inst.defs().into_iter().chain(inst.uses()).all(value)
                            && match inst {
                                Inst::Call { .. } | Inst::CallTable { .. } => {
                                    !inst.callees().is_empty()
                                        && inst.callees().iter().all(|callee| {
                                            (callee.0 as usize) < self.callee_keys.len()
                                        })
                                }
                                Inst::FuncAddr { func, .. } => {
                                    (func.0 as usize) < self.address_keys.len()
                                }
                                Inst::StrPtr { str_id, .. } => {
                                    (str_id.0 as usize) < self.literals.len()
                                }
                                Inst::ExternCall {
                                    name,
                                    args,
                                    arg_tys,
                                    ret_ty,
                                    ..
                                } => {
                                    args.len() == arg_tys.len()
                                        && self
                                            .extern_sigs
                                            .binary_search_by(|ext| ext.name.cmp(name))
                                            .is_ok_and(|idx| {
                                                let ext = &self.extern_sigs[idx];
                                                ext.arg_tys == *arg_tys && ext.ret_ty == *ret_ty
                                            })
                                }
                                Inst::SlotAddr { slot: s, .. } => slot(*s),
                                Inst::MemCopy { size, .. } | Inst::MemZero { size, .. } => {
                                    *size >= 0
                                }
                                Inst::Debug(e) => match &**e {
                                    DebugEvent::Local(local) => slot(local.slot),
                                    DebugEvent::Scope(stack) => {
                                        stack.iter().all(|site| origin(site.call))
                                    }
                                },
                                Inst::SourceLine(l) => origin(*l),
                                _ => true,
                            }
                    })
            })
    }
}

#[derive(Default)]
pub struct OriginTable {
    pub names: Vec<String>,
    locations: Vec<Vec<word_ast::Span>>,
    index: std::collections::BTreeMap<String, u32>,
}

impl OriginTable {
    pub fn insert(&mut self, name: String, locations: Vec<word_ast::Span>) {
        self.index.insert(name.clone(), self.names.len() as u32);
        self.names.push(name);
        self.locations.push(locations);
    }

    pub fn lookup(&self, name: &str, ordinal: u32) -> Option<u32> {
        let id = *self.index.get(name)?;
        self.span(SourceLocation {
            file_id: id,
            line: ordinal,
        })
        .map(|_| id)
    }

    pub fn span(&self, marker: SourceLocation) -> Option<&word_ast::Span> {
        self.locations
            .get(marker.file_id as usize)?
            .get(marker.line.checked_sub(1)? as usize)
            .filter(|s| s.line != 0)
    }
}
