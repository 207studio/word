use std::collections::{BTreeMap, BTreeSet};

use word_ir::cfg::ControlFlow;
use word_ir::{Inst, IrBinOp, IrFunc, SlotId, Terminator, ValueId};

use super::{analyze_slots, collect_consts, is_removable, SlotAnalysis};

pub(super) fn natural_loop(cfg: &ControlFlow, header: usize) -> Option<(usize, BTreeSet<usize>)> {
    let mut pending = Vec::new();
    let mut entry = None;
    for &pred in &cfg.preds[header] {
        if cfg.dominates(header, pred) {
            pending.push(pred);
        } else if entry.replace(pred).is_some() {
            return None;
        }
    }
    if pending.is_empty() {
        return None;
    }
    let mut members = BTreeSet::from([header]);
    while let Some(b) = pending.pop() {
        if members.insert(b) {
            pending.extend(&cfg.preds[b]);
        }
    }
    Some((entry?, members))
}

fn safe_pure(inst: &Inst, constants: &BTreeMap<ValueId, i64>) -> bool {
    is_removable(inst)
        || matches!(inst, Inst::BinOp {
        op: IrBinOp::Shl | IrBinOp::Shr, rhs, ..
    } if constants.get(rhs).is_some_and(|k| (0..64).contains(k)))
}

#[derive(Default)]
struct Writes {
    unknown: bool,
    fields: Vec<(SlotId, i64, i64)>,
}

impl Writes {
    fn record(&mut self, slots: &SlotAnalysis, inst: &Inst) {
        match *inst {
            Inst::Store {
                addr,
                offset,
                width,
                ..
            } => {
                if let Some(&slot) = slots.val_to_slot.get(&addr) {
                    self.fields.push((
                        slot,
                        i64::from(offset),
                        i64::from(offset) + width.bytes() as i64,
                    ));
                } else {
                    self.unknown = true;
                }
            }
            Inst::Load { .. } => (),
            _ if inst.is_pure() => (),
            _ => self.unknown = true,
        }
    }

    fn safe_load(
        &self,
        func: &IrFunc,
        slots: &SlotAnalysis,
        stable: bool,
        guaranteed: bool,
        inst: &Inst,
    ) -> bool {
        let Inst::Load {
            addr,
            offset,
            width,
            ..
        } = *inst
        else {
            return false;
        };
        if guaranteed
            && stable
            && !self.unknown
            && !slots.val_to_slot.contains_key(&addr)
            && self
                .fields
                .iter()
                .all(|(slot, _, _)| !slots.escaped.contains(slot))
        {
            return true;
        }
        let Some(&slot) = slots.val_to_slot.get(&addr) else {
            return false;
        };
        let start = i64::from(offset);
        let end = start + width.bytes() as i64;
        ((!self.unknown && stable) || !slots.escaped.contains(&slot))
            && offset >= 0
            && end <= i64::from(func.slots[slot.0 as usize].size)
            && self
                .fields
                .iter()
                .all(|&(other, lo, hi)| slot != other || lo >= end || hi <= start)
    }
}

pub(super) fn run(func: &mut IrFunc, cfg: &ControlFlow, stable: bool) -> bool {
    let mut changed = false;
    let mut analysis = None;
    for &header in cfg.rpo.iter().rev() {
        if header == 0 || cfg.preds[header].len() < 2 {
            continue;
        }
        let Some((preheader, members)) = natural_loop(cfg, header) else {
            continue;
        };
        if !matches!(func.blocks[preheader].term, Terminator::Jump { .. }) {
            continue;
        }

        let (slots, constants) =
            analysis.get_or_insert_with(|| (analyze_slots(func), collect_consts(func)));
        let mut variant = BTreeSet::new();
        let mut writes = Writes::default();
        for &b in &members {
            let block = &func.blocks[b];
            variant.extend(block.params.iter().map(|p| p.0));
            for inst in &block.insts {
                variant.extend(inst.defs());
                writes.record(slots, inst);
            }
        }
        let mut moved = Vec::new();
        for &b in cfg.rpo.iter().filter(|b| members.contains(b)) {
            let mut guaranteed = b == header;
            let old = std::mem::take(&mut func.blocks[b].insts);
            func.blocks[b].insts.reserve(old.len());
            for inst in old {
                let safe = safe_pure(&inst, constants);
                let invariant = inst.uses().iter().all(|v| !variant.contains(v));
                let address = guaranteed
                    && matches!(inst, Inst::BinOp{dst,op:IrBinOp::Add,..} if func.value_types[dst.0 as usize]==word_ir::IrType::Ptr);
                if invariant
                    && (safe || address || writes.safe_load(func, slots, stable, guaranteed, &inst))
                {
                    for dst in inst.defs() {
                        variant.remove(&dst);
                    }
                    moved.push(inst);
                } else {
                    guaranteed &= safe;
                    func.blocks[b].insts.push(inst);
                }
            }
        }
        if !moved.is_empty() {
            changed = true;
            func.blocks[preheader].insts.extend(moved);
        }
    }
    changed
}
