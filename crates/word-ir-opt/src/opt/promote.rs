use std::collections::{BTreeMap, BTreeSet};

use word_ir::cfg::ControlFlow;
use word_ir::{Inst, IrFunc, IrType, MemWidth, SlotId, ValueId};

use super::{for_edges, rewrite_func_aliases, width_matches, SlotAnalysis};

#[derive(Default)]
struct Local {
    ty: Option<IrType>,
    defs: BTreeSet<usize>,
    live_in: BTreeSet<usize>,
}

fn candidates(
    func: &IrFunc,
    analysis: SlotAnalysis,
) -> (BTreeMap<ValueId, SlotId>, BTreeMap<SlotId, Local>) {
    let addresses = analysis.val_to_slot;
    let mut locals: BTreeMap<_, _> = addresses
        .values()
        .filter(|s| !analysis.escaped.contains(s))
        .map(|&s| (s, Local::default()))
        .collect();
    for (b, block) in func.blocks.iter().enumerate() {
        for inst in &block.insts {
            let (addr, offset, value, width, store) = match *inst {
                Inst::Load {
                    addr,
                    offset,
                    dst,
                    width,
                } => (addr, offset, dst, width, false),
                Inst::Store {
                    addr,
                    offset,
                    val,
                    width,
                } => (addr, offset, val, width, true),
                _ => continue,
            };
            let Some(&slot) = addresses.get(&addr) else {
                continue;
            };
            let Some(local) = locals.get_mut(&slot) else {
                continue;
            };
            let ty = func.value_types[value.0 as usize];
            if offset != 0
                || func.value_types[addr.0 as usize] != IrType::Ptr
                || func.slots[slot.0 as usize].size != width.bytes() as i32
                || !width_matches(width, ty)
                || local.ty.is_some_and(|prev| prev != ty)
            {
                locals.remove(&slot);
                continue;
            }
            local.ty = Some(ty);
            if store {
                local.defs.insert(b);
            } else if !local.defs.contains(&b) {
                local.live_in.insert(b);
            }
        }
    }
    (addresses, locals)
}

fn frontiers(cfg: &ControlFlow) -> Vec<BTreeSet<usize>> {
    let mut result = vec![BTreeSet::new(); cfg.preds.len()];
    for &join in &cfg.rpo {
        if cfg.preds[join].len() < 2 || join == 0 {
            continue;
        }
        for &pred in &cfg.preds[join] {
            let mut runner = pred;
            while Some(runner) != cfg.idom[join] {
                result[runner].insert(join);
                runner = cfg.idom[runner].expect("join dominator");
            }
        }
    }
    result
}

impl Local {
    fn initialized(&mut self, cfg: &ControlFlow) -> bool {
        let mut pending: Vec<_> = self.live_in.iter().copied().collect();
        while let Some(b) = pending.pop() {
            if b == 0 {
                return false;
            }
            for &p in &cfg.preds[b] {
                if !self.defs.contains(&p) && self.live_in.insert(p) {
                    pending.push(p);
                }
            }
        }
        self.ty.is_some()
    }

    fn joins(&self, df: &[BTreeSet<usize>]) -> BTreeSet<usize> {
        let mut pending: Vec<_> = self.defs.iter().copied().collect();
        let mut joins = BTreeSet::new();
        while let Some(b) = pending.pop() {
            for &join in &df[b] {
                if self.live_in.contains(&join) && joins.insert(join) {
                    pending.push(join);
                }
            }
        }
        joins
    }
}

fn fresh(types: &mut Vec<IrType>, ty: IrType) -> ValueId {
    let value = ValueId(types.len() as u32);
    types.push(ty);
    value
}

pub(super) fn run(func: &mut IrFunc, cfg: &ControlFlow, slots: SlotAnalysis) -> bool {
    let (addresses, mut locals) = candidates(func, slots);
    locals.retain(|_, local| local.initialized(cfg));
    if locals.is_empty() {
        return false;
    }

    let df = frontiers(cfg);
    let mut joins = vec![Vec::new(); func.blocks.len()];
    for (&slot, local) in &locals {
        let ty = local.ty.expect("initialized local");
        for b in local.joins(&df) {
            let param = fresh(&mut func.value_types, ty);
            func.blocks[b].params.push((param, ty));
            joins[b].push((slot, param));
        }
    }

    let mut promoted = addresses;
    promoted.retain(|_, slot| locals.contains_key(slot));
    let mut current = vec![None; func.slots.len()];
    let mut undo = Vec::new();
    let mut alias = BTreeMap::new();
    let mut stack = vec![(0usize, None)];
    while let Some((b, checkpoint)) = stack.pop() {
        if let Some(mark) = checkpoint {
            while undo.len() > mark {
                let (slot, old) = undo.pop().expect("saved definition");
                current[slot] = old;
            }
            continue;
        }
        stack.push((b, Some(undo.len())));
        for &(slot, param) in &joins[b] {
            let s = slot.0 as usize;
            undo.push((s, current[s].replace(param)));
        }
        let block = &mut func.blocks[b];
        for inst in std::mem::take(&mut block.insts) {
            match inst {
                Inst::SlotAddr { slot, .. } if locals.contains_key(&slot) => {}
                Inst::Store {
                    addr,
                    mut val,
                    width,
                    ..
                } if promoted.contains_key(&addr) => {
                    let slot = promoted[&addr];
                    if width.bytes() < 8 && width != MemWidth::F32 {
                        let ty = func.value_types[val.0 as usize];
                        let dst = fresh(&mut func.value_types, ty);
                        block.insts.push(Inst::Cast {
                            dst,
                            val,
                            from: ty,
                            to: ty,
                        });
                        val = dst;
                    }
                    let s = slot.0 as usize;
                    undo.push((s, current[s].replace(val)));
                }
                Inst::Load { addr, dst, .. } if promoted.contains_key(&addr) => {
                    let s = promoted[&addr].0 as usize;
                    alias.insert(dst, current[s].expect("initialized load"));
                }
                _ => block.insts.push(inst),
            }
        }
        for_edges(&mut block.term, |target, args| {
            args.extend(
                joins[target.0 as usize]
                    .iter()
                    .map(|&(s, _)| current[s.0 as usize].expect("initialized edge")),
            );
        });
        stack.extend(cfg.children[b].iter().rev().map(|&child| (child, None)));
    }
    rewrite_func_aliases(func, &alias);
    true
}

pub(super) fn compact_slots(func: &mut IrFunc) {
    if func.slots.is_empty() {
        return;
    }
    let mut ids = vec![None; func.slots.len()];
    for inst in func.blocks.iter().flat_map(|b| &b.insts) {
        if let Inst::SlotAddr { slot, .. } = inst {
            ids[slot.0 as usize] = Some(*slot);
        }
    }
    if ids.iter().all(Option::is_some) {
        return;
    }
    for mut slot in std::mem::take(&mut func.slots) {
        if let Some(id) = &mut ids[slot.id.0 as usize] {
            slot.id = SlotId(func.slots.len() as u32);
            *id = slot.id;
            func.slots.push(slot);
        }
    }
    for inst in func.blocks.iter_mut().flat_map(|b| &mut b.insts) {
        if let Inst::SlotAddr { slot, .. } = inst {
            *slot = ids[slot.0 as usize].expect("live slot");
        }
    }
}
