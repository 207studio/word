use std::collections::BTreeSet;

use word_ir::cfg::recursive_functions;
use word_ir::{
    BasicBlock, BlockId, Inst, IrFunc, IrModule, IrParam, IrRetTy, IrType, SlotId, Terminator,
    ValueId,
};

use super::{analyze_slots, visit_inst_uses, visit_term_uses};

const MAX_BODY: usize = 40;
const MAX_EXPANSION: usize = 160;
const MAX_VALUES: usize = 512;
const MAX_SLOTS: usize = 16;
const MAX_FRAME_GROWTH: usize = 1024;

#[derive(Default)]
struct Growth {
    code: usize,
    values: usize,
    slots: usize,
    bytes: usize,
}

impl Growth {
    fn reserve(&mut self, body: &Body) -> bool {
        let next = Self {
            code: self.code + body.cost + 1,
            values: self.values + body.func.value_types.len(),
            slots: self.slots + body.func.slots.len(),
            bytes: self.bytes + body.bytes,
        };
        if next.code > MAX_EXPANSION
            || next.values > MAX_VALUES
            || next.slots > MAX_SLOTS
            || next.bytes > MAX_FRAME_GROWTH
        {
            return false;
        }
        *self = next;
        true
    }
}

fn reusable_slots(func: &IrFunc) -> bool {
    let analysis = analyze_slots(func);
    if analysis.crosses_boundary || !analysis.escaped.is_empty() {
        return false;
    }
    let mut entry = BTreeSet::new();
    for block in &func.blocks {
        let mut written = entry.clone();
        for inst in &block.insts {
            let (addr, offset, width, store) = match *inst {
                Inst::Load {
                    addr,
                    offset,
                    width,
                    ..
                } => (addr, offset, width, false),
                Inst::Store {
                    addr,
                    offset,
                    width,
                    ..
                } => (addr, offset, width, true),
                _ => continue,
            };
            let Some(&slot) = analysis.val_to_slot.get(&addr) else {
                continue;
            };
            let end = i64::from(offset) + width.bytes() as i64;
            let location = (slot, offset, end);
            if store {
                written.insert(location);
            } else if !written.contains(&location) {
                return false;
            }
        }
        if block.id == BlockId(0) {
            entry = written;
        }
    }
    true
}

struct Body {
    func: IrFunc,
    params: Vec<(ValueId, IrType, bool)>,
    results: Vec<IrType>,
    cost: usize,
    bytes: usize,
}

impl Body {
    fn new(func: &IrFunc) -> Option<Self> {
        let cost = func.blocks.iter().map(|b| b.insts.len() + 1).sum();
        if func.is_extern_c
            || cost > MAX_BODY
            || !func.blocks.first()?.params.is_empty()
            || func.value_types.len() > MAX_VALUES
            || func.slots.len() > MAX_SLOTS
        {
            return None;
        }
        let results = match func.ret_ty {
            IrRetTy::Unit => vec![],
            IrRetTy::Scalar(ty) => vec![ty],
            IrRetTy::Slice => vec![IrType::Ptr, IrType::I64],
            IrRetTy::SRet(_) => return None,
        };
        for block in &func.blocks {
            if let Terminator::Return { .. } = block.term {
                let types = block
                    .term
                    .uses()
                    .into_iter()
                    .map(|v| func.value_types[v.0 as usize]);
                if !types.eq(results.iter().copied()) {
                    return None;
                }
            }
            if block
                .insts
                .iter()
                .any(|i| matches!(i, Inst::SRetAddr { .. } | Inst::Call { sret: Some(_), .. }))
            {
                return None;
            }
        }
        let bytes = func
            .slots
            .iter()
            .map(|s| s.size as usize + s.align as usize - 1)
            .sum();
        if bytes > MAX_FRAME_GROWTH || !reusable_slots(func) {
            return None;
        }
        let mut params = Vec::new();
        for p in &func.params {
            match *p {
                IrParam::Scalar { val, ty, .. } => params.push((val, ty, false)),
                IrParam::AggPtr { ptr, .. } => params.push((ptr, IrType::Ptr, true)),
                IrParam::Slice { ptr, len, .. } => {
                    params.push((ptr, IrType::Ptr, false));
                    params.push((len, IrType::I64, false));
                }
            }
        }
        if params
            .iter()
            .any(|&(v, ty, _)| func.value_types[v.0 as usize] != ty)
        {
            return None;
        }
        Some(Self {
            func: func.clone(),
            params,
            results,
            cost,
            bytes,
        })
    }

    fn accepts(&self, caller: &IrFunc, call: &Inst, locals: &BTreeSet<ValueId>) -> bool {
        let Inst::Call {
            args,
            dst,
            dst_len,
            sret: None,
            ..
        } = call
        else {
            return false;
        };
        args.len() == self.params.len()
            && args
                .iter()
                .zip(&self.params)
                .all(|(&a, &(_, ty, aggregate))| {
                    caller.value_types[a.0 as usize] == ty && (aggregate || !locals.contains(&a))
                })
            && dst
                .iter()
                .chain(dst_len)
                .map(|v| caller.value_types[v.0 as usize])
                .eq(self.results.iter().copied())
    }

    fn expand(&self, caller: &mut IrFunc, b: usize, pos: usize) {
        let base = caller.blocks.len() as u32;
        let continuation = BlockId(base + self.func.blocks.len() as u32);
        let block = &mut caller.blocks[b];
        let tail = block.insts.split_off(pos + 1);
        let Some(Inst::Call {
            args, dst, dst_len, ..
        }) = block.insts.pop()
        else {
            unreachable!()
        };
        let term = std::mem::replace(
            &mut block.term,
            Terminator::Jump {
                target: BlockId(base),
                args: Vec::new(),
            },
        );

        let slot_base = caller.slots.len() as u32;
        for mut slot in self.func.slots.iter().copied() {
            slot.id = SlotId(slot.id.0 + slot_base);
            caller.slots.push(slot);
        }
        let value_base = caller.value_types.len() as u32;
        caller.value_types.extend(&self.func.value_types);
        let mut values: Vec<_> = (0..self.func.value_types.len())
            .map(|v| ValueId(value_base + v as u32))
            .collect();
        for (&(param, _, _), arg) in self.params.iter().zip(args) {
            values[param.0 as usize] = arg;
        }
        let remap = |v: &mut ValueId| *v = values[v.0 as usize];
        for mut cloned in self.func.blocks.iter().cloned() {
            cloned.id.0 += base;
            for (param, _) in &mut cloned.params {
                remap(param);
            }
            for inst in &mut cloned.insts {
                visit_inst_uses(inst, remap);
                remap_defs(inst, remap);
                if let Inst::SlotAddr { slot, .. } = inst {
                    slot.0 += slot_base;
                }
            }
            visit_term_uses(&mut cloned.term, remap);
            match &mut cloned.term {
                Terminator::Jump { target, .. } => target.0 += base,
                Terminator::Branch {
                    then_bb, else_bb, ..
                } => {
                    then_bb.0 += base;
                    else_bb.0 += base;
                }
                Terminator::Return { .. } => {
                    cloned.term = Terminator::Jump {
                        target: continuation,
                        args: cloned.term.uses(),
                    };
                }
                Terminator::Unreachable => {}
            }
            caller.blocks.push(cloned);
        }
        caller.blocks.push(BasicBlock {
            id: continuation,
            params: dst
                .into_iter()
                .chain(dst_len)
                .zip(self.results.iter().copied())
                .collect(),
            insts: tail,
            term,
        });
    }
}

fn remap_defs(inst: &mut Inst, remap: impl Fn(&mut ValueId)) {
    match inst {
        Inst::ConstInt { dst, .. }
        | Inst::StrPtr { dst, .. }
        | Inst::BinOp { dst, .. }
        | Inst::UnOp { dst, .. }
        | Inst::MaskU8 { dst, .. }
        | Inst::ConstFloat { dst, .. }
        | Inst::Cast { dst, .. }
        | Inst::SlotAddr { dst, .. }
        | Inst::SRetAddr { dst }
        | Inst::Load { dst, .. }
        | Inst::FuncAddr { dst, .. } => remap(dst),
        Inst::ExternCall { dst, .. } => dst.iter_mut().for_each(remap),
        Inst::Call { dst, dst_len, .. } | Inst::Intrinsic { dst, dst_len, .. } => {
            dst.iter_mut().chain(dst_len).for_each(remap);
        }
        Inst::Store { .. } | Inst::MemCopy { .. } | Inst::MemZero { .. } => {}
    }
}

pub(super) fn run(module: &mut IrModule) {
    let recursive = recursive_functions(module);
    let bodies: Vec<_> = module
        .functions
        .iter()
        .zip(recursive)
        .map(|(f, recursive)| if recursive { None } else { Body::new(f) })
        .collect();
    for caller in &mut module.functions {
        if caller.is_extern_c {
            continue;
        }
        let slots = analyze_slots(caller);
        if slots.crosses_boundary {
            continue;
        }
        let locals = slots.val_to_slot.into_keys().collect();
        let mut growth = Growth::default();
        let mut b = 0;
        while b < caller.blocks.len() {
            for (pos, inst) in caller.blocks[b].insts.iter().enumerate() {
                let Inst::Call { callee, .. } = inst else {
                    continue;
                };
                let Some(body) = &bodies[callee.0 as usize] else {
                    continue;
                };
                if body.accepts(caller, inst, &locals) && growth.reserve(body) {
                    body.expand(caller, b, pos);
                    break;
                }
            }
            b += 1;
        }
    }
}
