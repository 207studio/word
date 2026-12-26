use std::collections::BTreeMap;

use word_ir::cfg::ControlFlow;
use word_ir::{BasicBlock, BlockId, Inst, IrBinOp, IrFunc, IrType, Terminator, ValueId};

use super::{collect_consts, value_type};

pub(super) mod interleave;

#[cfg(test)]
mod tests;

const MAX_BODY: usize = 12;
const MAX_PARAMS: usize = 4;
const MIN_TRIPS: i128 = 32;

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

struct Affine {
    state: ValueId,
    factor: i64,
    offset: i64,
}

fn compose(body: &[Inst], constants: &Constants, state: ValueId, next: ValueId) -> Option<Affine> {
    let (product, b) = split(body, constants, next, IrBinOp::WrappingAdd).unwrap_or((next, 0));
    let (input, a) = split(body, constants, product, IrBinOp::WrappingMul)?;
    (input == state).then(|| Affine {
        state,
        factor: a.wrapping_mul(a),
        offset: a.wrapping_add(1).wrapping_mul(b),
    })
}

struct Pair {
    pre: usize,
    header: usize,
    body: BasicBlock,
    index: ValueId,
    step: ValueId,
    tail: Option<ValueId>,
    second: BTreeMap<ValueId, ValueId>,
    composed: BTreeMap<ValueId, Affine>,
}

fn analyze(func: &IrFunc, cfg: &ControlFlow, header: usize, constants: &Constants) -> Option<Pair> {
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
        } if *else_bb == head.id && then_bb != else_bb => else_args,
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
    let tail = match (constants.get(&initial[slot]), constants.get(limit)) {
        (Some(&start), Some(&end)) => {
            let trips = i128::from(end) - i128::from(start);
            if trips < MIN_TRIPS {
                return None;
            }
            (trips % 2 != 0).then_some(*limit)
        }
        _ => Some(*limit),
    };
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

    for inst in &block.insts {
        let Inst::BinOp { dst, op, lhs, rhs } = *inst else {
            return None;
        };
        let ty = value_type(func, dst)?;
        if !matches!(ty, IrType::I64 | IrType::U64 | IrType::Usize)
            || value_type(func, lhs)? != ty
            || value_type(func, rhs)? != ty
        {
            return None;
        }
        match op {
            Add if dst == step => {}
            WrappingMul | WrappingAdd | WrappingSub | BitAnd | BitOr | BitXor | Min | Max => {}
            Shl | Shr if (0..64).contains(constants.get(&rhs)?) => {}
            _ => return None,
        }
    }

    let mut second = BTreeMap::new();
    let mut composed = BTreeMap::new();
    for (&(state, _), &next) in head.params.iter().zip(args) {
        second.insert(state, next);
        if let Some(pair) = compose(&block.insts, constants, state, next) {
            composed.insert(next, pair);
        }
    }
    Some(Pair {
        pre,
        header,
        body: block,
        index: *index,
        step,
        tail,
        second,
        composed,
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

fn add_tail(func: &mut IrFunc, pair: &mut Pair, limit: ValueId, mut cleanup: BasicBlock) {
    let check = BlockId(func.blocks.len() as u32);
    let once = BlockId(check.0 + 1);
    let exit = BlockId(check.0 + 2);
    let bound = batch_bound(func, pair.pre, limit, 2);
    let types = &mut func.value_types;
    let head = &mut func.blocks[pair.header];
    let Terminator::Branch {
        cond,
        else_bb,
        else_args,
        ..
    } = &mut head.term
    else {
        unreachable!()
    };
    let mut rename = BTreeMap::new();
    let params = head.params.clone();
    for (v, ty) in &mut head.params {
        let old = *v;
        *v = fresh(types, *ty);
        rename.insert(old, *v);
    }
    let index = rename[&pair.index];
    let guard = fresh(types, IrType::Bool);
    let more = fresh(types, IrType::Bool);
    let original = std::mem::replace(cond, guard);
    let finish = BasicBlock {
        id: exit,
        params,
        insts: std::mem::take(&mut head.insts),
        term: Terminator::Jump {
            target: std::mem::replace(else_bb, check),
            args: std::mem::take(else_args),
        },
    };
    head.insts.push(Inst::BinOp {
        dst: guard,
        op: IrBinOp::Lt,
        lhs: index,
        rhs: bound,
    });
    let test = BasicBlock {
        id: check,
        params: vec![],
        insts: vec![Inst::BinOp {
            dst: more,
            op: IrBinOp::Lt,
            lhs: index,
            rhs: limit,
        }],
        term: Terminator::Branch {
            cond: more,
            then_bb: once,
            then_args: vec![],
            else_bb: exit,
            else_args: head.params.iter().map(|p| p.0).collect(),
        },
    };
    rename.insert(original, guard);
    rename_uses(&mut pair.body, &rename);
    rename.insert(original, more);
    cleanup.id = once;
    for inst in &mut cleanup.insts {
        let Inst::BinOp { dst, .. } = inst else {
            unreachable!()
        };
        let old = *dst;
        let ty = types[old.0 as usize];
        *dst = fresh(types, ty);
        rename.insert(old, *dst);
    }
    super::for_edges(&mut cleanup.term, |target, _| *target = exit);
    rename_uses(&mut cleanup, &rename);
    func.blocks.extend([test, cleanup, finish]);
}

fn apply(func: &mut IrFunc, mut pair: Pair) {
    use IrBinOp::*;

    let types = &mut func.value_types;
    let mut hoisted = Vec::new();
    let mut constant = |types: &mut Vec<IrType>, ty, val| {
        let dst = fresh(types, ty);
        hoisted.push(Inst::ConstInt { dst, val, ty });
        dst
    };
    let two = constant(types, IrType::I64, 2);
    let block = &mut pair.body;
    let mut copy = Vec::with_capacity(block.insts.len() + pair.composed.len());
    for inst in &mut block.insts {
        let Inst::BinOp { dst, op, lhs, rhs } = inst else {
            unreachable!()
        };
        let ty = types[dst.0 as usize];
        let (kind, left, right) = if *dst == pair.step {
            *op = WrappingAdd;
            (WrappingAdd, pair.index, two)
        } else if let Some(affine) = pair.composed.get(dst) {
            let factor = constant(types, ty, affine.factor);
            if affine.offset == 0 {
                (WrappingMul, affine.state, factor)
            } else {
                let offset = constant(types, ty, affine.offset);
                let product = fresh(types, ty);
                copy.push(Inst::BinOp {
                    dst: product,
                    op: WrappingMul,
                    lhs: affine.state,
                    rhs: factor,
                });
                (WrappingAdd, product, offset)
            }
        } else {
            (
                *op,
                *pair.second.get(lhs).unwrap_or(lhs),
                *pair.second.get(rhs).unwrap_or(rhs),
            )
        };
        let result = fresh(types, ty);
        copy.push(Inst::BinOp {
            dst: result,
            op: kind,
            lhs: left,
            rhs: right,
        });
        pair.second.insert(*dst, result);
    }
    let tail = pair.tail.map(|limit| (limit, block.clone()));
    block.insts.extend(copy);
    super::visit_term_uses(&mut block.term, |v| *v = *pair.second.get(v).unwrap_or(v));
    func.blocks[pair.pre].insts.extend(hoisted);
    let Terminator::Branch { then_args, .. } = &mut func.blocks[pair.header].term else {
        unreachable!()
    };
    then_args.clear();
    if let Some((limit, cleanup)) = tail {
        add_tail(func, &mut pair, limit, cleanup);
    }
    let body = pair.body.id.0 as usize;
    func.blocks[body] = pair.body;
}

pub(super) fn run(func: &mut IrFunc, cfg: &ControlFlow) -> bool {
    let mut constants = None;
    let mut changed = false;
    for &header in &cfg.rpo {
        if header != 0
            && cfg.preds[header].len() == 2
            && (2..=MAX_PARAMS).contains(&func.blocks[header].params.len())
        {
            let values = constants.get_or_insert_with(|| collect_consts(func));
            if let Some(pair) = analyze(func, cfg, header, values) {
                apply(func, pair);
                changed = true;
            }
        }
    }
    changed
}
