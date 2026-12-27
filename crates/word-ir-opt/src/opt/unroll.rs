use std::collections::BTreeMap;

use word_ir::cfg::ControlFlow;
use word_ir::{BasicBlock, BlockId, Inst, IrBinOp, IrFunc, IrType, Terminator, ValueId};

use super::{collect_consts, value_type};

#[cfg(test)]
mod interleave {
    mod tests;
}
#[cfg(test)]
mod tests;

const MAX_BODY: usize = 18;
const MAX_PARAMS: usize = 6;
const MIN_TRIPS: i128 = 12;

type Constants = BTreeMap<ValueId, i64>;

fn split(
    body: &[Inst],
    constants: &Constants,
    result: ValueId,
    op: IrBinOp,
) -> Option<(ValueId, i64)> {
    body.iter().find_map(|inst| match *inst {
        Inst::BinOp {
            dst,
            op: kind,
            lhs,
            rhs,
        } if dst == result && kind == op => constants
            .get(&rhs)
            .map(|&c| (lhs, c))
            .or_else(|| constants.get(&lhs).map(|&c| (rhs, c))),
        _ => None,
    })
}

struct Batch {
    pre: usize,
    header: usize,
    body: BasicBlock,
    slot: usize,
    step: ValueId,
    limit: ValueId,
    lanes: usize,
    tail: bool,
}

fn analyze(
    func: &IrFunc,
    cfg: &ControlFlow,
    header: usize,
    constants: &Constants,
) -> Option<Batch> {
    use IrBinOp::*;

    let head = &func.blocks[header];
    let [Inst::BinOp {
        dst,
        op: Lt,
        lhs: index,
        rhs: limit,
    }] = head.insts.as_slice()
    else {
        return None;
    };
    let Terminator::Branch {
        cond,
        then_bb,
        else_bb,
        ref then_args,
        ..
    } = head.term
    else {
        return None;
    };
    let body = then_bb.0 as usize;
    if *dst != cond || then_bb == else_bb || body == 0 || cfg.preds[body] != [header] {
        return None;
    }
    let pre = *cfg.preds[header].iter().find(|&&p| p != body)?;
    let initial = match &func.blocks[pre].term {
        Terminator::Jump { target, args } if *target == head.id => args,
        Terminator::Branch {
            then_bb,
            else_bb,
            then_args,
            ..
        } if *then_bb == head.id && then_bb != else_bb => then_args,
        Terminator::Branch {
            then_bb,
            else_bb,
            else_args,
            ..
        } if *else_bb == head.id
            && then_bb != else_bb
            && !matches!(func.blocks[pre].insts.as_slice(), [Inst::BinOp { op: Lt, lhs, .. }] if else_args.contains(lhs)) =>
        {
            else_args
        }
        _ => return None,
    };
    let block = &func.blocks[body];
    if block.insts.len() > MAX_BODY || block.params.len() > MAX_PARAMS {
        return None;
    }
    let mut block = block.clone();
    if !block.params.is_empty() {
        let aliases = block
            .params
            .drain(..)
            .map(|p| p.0)
            .zip(then_args.iter().copied())
            .collect();
        rename_uses(&mut block, &aliases);
    }
    let Terminator::Jump { target, args } = &block.term else {
        return None;
    };
    if *target != head.id {
        return None;
    }
    let slot = head.params.iter().position(|p| p.0 == *index)?;
    let trips = constants
        .get(&initial[slot])
        .zip(constants.get(limit))
        .map(|(&start, &end)| i128::from(end) - i128::from(start));
    if trips.is_some_and(|n| n < MIN_TRIPS) {
        return None;
    }
    let step = args[slot];
    if head.params.iter().any(|p| p.0 == *limit)
        || value_type(func, *index)? != IrType::I64
        || value_type(func, *limit)? != IrType::I64
        || ![Add, WrappingAdd]
            .iter()
            .any(|&op| split(&block.insts, constants, step, op) == Some((*index, 1)))
    {
        return None;
    }

    let mut cost = 0;
    for inst in &block.insts {
        cost += match *inst {
            Inst::BinOp { op: Add | Sub, .. } => 1,
            Inst::BinOp {
                op: Shl | Shr, rhs, ..
            } if (0..64).contains(constants.get(&rhs)?) => 1,
            Inst::BinOp {
                op: WrappingMul | Mul | FMul,
                ..
            } => 2,
            Inst::BinOp { op: FDiv, .. } => 6,
            Inst::Load { addr, .. } | Inst::Store { addr, .. }
                if block.insts.iter().any(|i| i.defs().contains(&addr)) =>
            {
                3
            }
            _ if super::is_removable(inst) => 1,
            _ => return None,
        };
    }
    if (head.params.len() == 1 && cost == 1) || cost > 22 {
        return None;
    }
    let lanes = if cost <= 8 && head.params.len() <= 3 && trips.is_none_or(|n| n >= 32) {
        4
    } else {
        2
    };
    Some(Batch {
        pre,
        header,
        body: block,
        slot,
        step,
        limit: *limit,
        lanes,
        tail: trips.is_none_or(|n| n % lanes as i128 != 0),
    })
}

fn fresh(types: &mut Vec<IrType>, ty: IrType) -> ValueId {
    let id = ValueId(types.len() as u32);
    types.push(ty);
    id
}

fn batch_bound(func: &mut IrFunc, pre: usize, limit: ValueId, lanes: i64) -> ValueId {
    let types = &mut func.value_types;
    let floor = fresh(types, IrType::I64);
    let clamped = fresh(types, IrType::I64);
    let bound = fresh(types, IrType::I64);
    let offset = fresh(types, IrType::I64);
    func.blocks[pre].insts.extend([
        Inst::ConstInt {
            dst: floor,
            val: i64::MIN + (lanes - 1),
            ty: IrType::I64,
        },
        Inst::ConstInt {
            dst: offset,
            val: lanes - 1,
            ty: IrType::I64,
        },
        Inst::BinOp {
            dst: clamped,
            op: IrBinOp::Max,
            lhs: limit,
            rhs: floor,
        },
        Inst::BinOp {
            dst: bound,
            op: IrBinOp::WrappingSub,
            lhs: clamped,
            rhs: offset,
        },
    ]);
    bound
}

fn rename_uses(block: &mut BasicBlock, rename: &BTreeMap<ValueId, ValueId>) {
    for inst in &mut block.insts {
        super::rewrite_inst_uses(inst, rename);
    }
    super::rewrite_term_uses(&mut block.term, rename);
}

fn apply(func: &mut IrFunc, batch: Batch, constants: &Constants) {
    let Batch {
        pre,
        header,
        body,
        slot,
        step,
        lanes,
        limit,
        tail,
    } = batch;
    let mut head = func.blocks[header].clone();
    let Terminator::Branch {
        cond,
        then_bb,
        then_args,
        else_bb,
        else_args,
    } = &mut head.term
    else {
        unreachable!()
    };
    let mut rename = BTreeMap::new();
    let mut expanded = body.clone();
    expanded.insts.clear();
    if tail {
        let bound = batch_bound(func, pre, limit, lanes as i64);
        head.id = BlockId(func.blocks.len() as u32);
        expanded.id = BlockId(head.id.0 + 1);
        *then_bb = expanded.id;
        *else_bb = func.blocks[header].id;
        *else_args = head
            .params
            .iter_mut()
            .map(|(id, ty)| {
                *id = fresh(&mut func.value_types, *ty);
                *id
            })
            .collect();
        let guard = fresh(&mut func.value_types, IrType::Bool);
        rename.insert(*cond, guard);
        *cond = guard;
        head.insts = vec![Inst::BinOp {
            dst: guard,
            op: IrBinOp::Lt,
            lhs: head.params[slot].0,
            rhs: bound,
        }];
        super::for_edges(&mut func.blocks[pre].term, |target, _| {
            if target.0 as usize == header {
                *target = head.id;
            }
        });
    }
    then_args.clear();
    let mut state: Vec<_> = head.params.iter().map(|p| p.0).collect();
    let Terminator::Jump { args, .. } = &body.term else {
        unreachable!()
    };
    let mut increments = Vec::new();
    for lane in 1..=lanes {
        for (&(old, _), &current) in func.blocks[header].params.iter().zip(&state) {
            rename.insert(old, current);
        }
        let stride = fresh(&mut func.value_types, IrType::I64);
        func.blocks[pre].insts.push(Inst::ConstInt {
            dst: stride,
            val: lane as i64,
            ty: IrType::I64,
        });
        for src in &body.insts {
            let mut copy = src.clone();
            super::visit_inst_uses(&mut copy, |v| *v = *rename.get(v).unwrap_or(v));
            super::inline::remap_defs(&mut copy, |dst| {
                let old = *dst;
                let ty = func.value_types[old.0 as usize];
                *dst = fresh(&mut func.value_types, ty);
                rename.insert(old, *dst);
            });
            if matches!(src, Inst::BinOp {dst,..} if *dst == step) {
                copy = Inst::BinOp {
                    dst: rename[&step],
                    op: IrBinOp::WrappingAdd,
                    lhs: head.params[slot].0,
                    rhs: stride,
                };
            }
            if let Inst::BinOp {
                dst,
                op: IrBinOp::WrappingAdd,
                rhs,
                ..
            } = src
            {
                if lane < lanes && args.contains(dst) && constants.contains_key(rhs) {
                    increments.push((expanded.insts.len(), rename[dst]));
                }
            }
            expanded.insts.push(copy);
        }
        state = args.iter().map(|v| *rename.get(v).unwrap_or(v)).collect();
    }
    for (index, dst) in increments.into_iter().rev() {
        let rest = &mut expanded.insts[index..];
        if let Some(gap) = rest[1..].iter().position(|i| i.uses().contains(&dst)) {
            rest[..=gap].rotate_left(1);
        }
    }
    expanded.term = Terminator::Jump {
        target: head.id,
        args: state,
    };
    if tail {
        func.blocks.extend([head, expanded]);
    } else {
        func.blocks[header] = head;
        func.blocks[body.id.0 as usize] = expanded;
    }
}

pub(super) fn run(func: &mut IrFunc, cfg: &ControlFlow) -> bool {
    let mut constants = None;
    let mut vectors = None;
    let mut changed = false;
    for &header in &cfg.rpo {
        if header != 0
            && cfg.preds[header].len() == 2
            && (1..=MAX_PARAMS).contains(&func.blocks[header].params.len())
        {
            if vectors.get_or_insert_with(|| word_ir::simd::schedules(func))[header].is_some() {
                continue;
            }
            let values = constants.get_or_insert_with(|| collect_consts(func));
            if let Some(batch) = analyze(func, cfg, header, values) {
                apply(func, batch, values);
                changed = true;
            }
        }
    }
    changed
}
