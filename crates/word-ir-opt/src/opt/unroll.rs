use std::collections::BTreeMap;

use word_ir::cfg::ControlFlow;
use word_ir::{Inst, IrBinOp, IrFunc, IrType, Terminator, ValueId};

use super::{collect_consts, value_type};

#[cfg(test)]
mod tests;

const MAX_BODY: usize = 12;
const MAX_PARAMS: usize = 4;
const MIN_TRIPS: i64 = 32;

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
    body: usize,
    index: ValueId,
    step: ValueId,
    second: BTreeMap<ValueId, ValueId>,
    composed: BTreeMap<ValueId, Affine>,
}

fn analyze(
    func: &IrFunc,
    cfg: &ControlFlow,
    header: usize,
    constants: &Constants,
) -> Option<Pair> {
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
    let Terminator::Jump { args: initial, .. } = &func.blocks[pre].term else {
        return None;
    };
    let block = &func.blocks[body];
    let Terminator::Jump { target, args } = &block.term else {
        return None;
    };
    if *target != head.id || !block.params.is_empty() || block.insts.len() > MAX_BODY {
        return None;
    }
    let slot = head.params.iter().position(|p| p.0 == *index)?;
    let start = *constants.get(&initial[slot])?;
    let trips = constants.get(limit)?.checked_sub(start)?;
    let step = args[slot];
    if trips < MIN_TRIPS
        || trips % 2 != 0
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
            WrappingMul | WrappingAdd | WrappingSub | BitAnd | BitOr | BitXor => {}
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
    (!composed.is_empty()).then_some(Pair {
        pre,
        body,
        index: *index,
        step,
        second,
        composed,
    })
}

fn fresh(types: &mut Vec<IrType>, ty: IrType) -> ValueId {
    let id = ValueId(types.len() as u32);
    types.push(ty);
    id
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
    let block = &mut func.blocks[pair.body];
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
    block.insts.extend(copy);
    super::visit_term_uses(&mut block.term, |v| *v = *pair.second.get(v).unwrap_or(v));
    func.blocks[pair.pre].insts.extend(hoisted);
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
