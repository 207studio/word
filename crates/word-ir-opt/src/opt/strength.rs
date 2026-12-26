use word_ir::cfg::ControlFlow;
use word_ir::{Inst, IrBinOp, IrFunc, IrType, MemWidth, Terminator, ValueId};

use super::collect_consts;

const SIGNED_MAX: u64 = i64::MAX as u64;

fn ordered_edge(func: &IrFunc, cfg: &ControlFlow, block: usize) -> Option<(ValueId, ValueId)> {
    let &[pred] = cfg.preds[block].as_slice() else {
        return None;
    };
    let source = &func.blocks[pred];
    let Terminator::Branch {
        cond,
        then_bb,
        else_bb,
        ..
    } = source.term
    else {
        return None;
    };
    if then_bb == else_bb || block == 0 {
        return None;
    }
    let &Inst::BinOp { op, lhs, rhs, .. } = source
        .insts
        .iter()
        .rev()
        .find(|i| matches!(i, Inst::BinOp {dst, ..} if *dst == cond))?
    else {
        return None;
    };
    if func.value_types[lhs.0 as usize].is_unsigned64() {
        return None;
    }
    let greater = match op {
        IrBinOp::Lt | IrBinOp::Le => false,
        IrBinOp::Gt | IrBinOp::Ge => true,
        _ => return None,
    };
    Some(if (then_bb.0 as usize == block) == greater {
        (lhs, rhs)
    } else {
        (rhs, lhs)
    })
}

struct Guards<'a> {
    cfg: &'a ControlFlow,
    edges: Vec<Option<(ValueId, ValueId)>>,
}

impl<'a> Guards<'a> {
    fn new(func: &IrFunc, cfg: &'a ControlFlow) -> Self {
        Self {
            cfg,
            edges: (0..func.blocks.len())
                .map(|b| ordered_edge(func, cfg, b))
                .collect(),
        }
    }

    fn dominating(&self, block: usize) -> impl Iterator<Item = (ValueId, ValueId)> + '_ {
        std::iter::successors(Some(block), |&b| self.cfg.idom[b])
            .take(32)
            .filter_map(|b| self.edges[b])
    }
}

pub(super) fn maxima(func: &IrFunc, cfg: &ControlFlow) -> Vec<u64> {
    upper_bounds(func, &Guards::new(func, cfg))
}

fn upper_bounds(func: &IrFunc, guards: &Guards<'_>) -> Vec<u64> {
    use IrBinOp::*;
    let mut max = vec![u64::MAX; func.value_types.len()];
    for &b in &guards.cfg.rpo {
        for inst in &func.blocks[b].insts {
            let (dst, bound) = match *inst {
                Inst::ConstInt { dst, val, .. } => (dst, val as u64),
                Inst::MaskU8 { dst, .. }
                | Inst::Load {
                    dst,
                    width: MemWidth::U8,
                    ..
                } => (dst, 255),
                Inst::Load {
                    dst,
                    width: MemWidth::U16,
                    ..
                } => (dst, 65535),
                Inst::Load {
                    dst,
                    width: MemWidth::U32,
                    ..
                } => (dst, u32::MAX as u64),
                Inst::Cast { dst, val, from, to } if !from.is_float() => (
                    dst,
                    match to {
                        IrType::U8 | IrType::U16 | IrType::U32 | IrType::Bool => {
                            (1 << to.bits()) - 1
                        }
                        IrType::I64 | IrType::U64 | IrType::Usize => max[val.0 as usize],
                        _ => continue,
                    },
                ),
                Inst::BinOp { dst, op, lhs, rhs } => {
                    let (x, y) = (max[lhs.0 as usize], max[rhs.0 as usize]);
                    let unsigned = func.value_types[lhs.0 as usize].is_unsigned64();
                    let limit = match op {
                        BitAnd => x.min(y),
                        Eq | Ne | Lt | Le | Gt | Ge | FEq | FNe | FLt | FLe | FGt | FGe => 1,
                        SatSub if !unsigned => SIGNED_MAX,
                        Max if !unsigned && x.min(y) <= SIGNED_MAX => x.max(y).min(SIGNED_MAX),
                        Min if unsigned || x.max(y) <= SIGNED_MAX => x.min(y),
                        Sub if guards.dominating(b).any(|pair| pair == (lhs, rhs)) => SIGNED_MAX,
                        Add => x.saturating_add(y),
                        Mul => x.saturating_mul(y),
                        _ => continue,
                    };
                    (dst, limit)
                }
                _ => continue,
            };
            max[dst.0 as usize] = bound;
        }
    }
    max
}

pub(super) fn run(func: &mut IrFunc, cfg: &ControlFlow) -> bool {
    use IrBinOp::*;
    if !func.blocks.iter().flat_map(|b| &b.insts).any(|i| {
        matches!(
            i,
            Inst::BinOp {
                op: Mul | WrappingMul | Div | Mod,
                ..
            }
        )
    }) {
        return false;
    }
    let constants = collect_consts(func);
    let guards = Guards::new(func, cfg);
    let max = upper_bounds(func, &guards);
    let mut changed = false;
    for (b, block) in func.blocks.iter_mut().enumerate() {
        let old = std::mem::take(&mut block.insts);
        block.insts.reserve(old.len());
        for inst in old {
            let Inst::BinOp {
                dst,
                op: op @ (Mul | WrappingMul | Div | Mod),
                mut lhs,
                mut rhs,
            } = inst
            else {
                block.insts.push(inst);
                continue;
            };
            if matches!(op, Mul | WrappingMul) && constants.contains_key(&lhs) {
                std::mem::swap(&mut lhs, &mut rhs);
            }
            let factor = constants.get(&rhs).copied().unwrap_or_default() as u64;
            let ty = func.value_types[lhs.0 as usize];
            let unsigned = ty.is_unsigned64();
            let bound = max[lhs.0 as usize];
            let limit = if unsigned { u64::MAX } else { SIGNED_MAX };
            let nonnegative = bound <= limit
                || (matches!(op, Div | Mod)
                    && guards.dominating(b).any(|(greater, lesser)| {
                        greater == lhs && max[lesser.0 as usize] <= SIGNED_MAX
                    }));
            if !factor.is_power_of_two()
                || factor == 1
                || constants.contains_key(&lhs)
                || (op != WrappingMul && (factor > limit || !nonnegative))
                || (op == Mul && bound > limit / factor)
            {
                block.insts.push(inst);
                continue;
            }
            let (op, val) = match op {
                Mod => (BitAnd, (factor - 1) as i64),
                Div => (Shr, i64::from(factor.trailing_zeros())),
                _ => (Shl, i64::from(factor.trailing_zeros())),
            };
            let rhs = ValueId(func.value_types.len() as u32);
            let ty = if unsigned { ty } else { IrType::I64 };
            func.value_types.push(ty);
            block.insts.push(Inst::ConstInt { dst: rhs, val, ty });
            block.insts.push(Inst::BinOp { dst, op, lhs, rhs });
            changed = true;
        }
    }
    changed
}

struct ScaledIndex {
    pre: usize,
    body: usize,
    product: usize,
    start: ValueId,
    factor: ValueId,
    delta: i64,
}

fn scaled_index(
    func: &IrFunc,
    cfg: &ControlFlow,
    header: usize,
    constants: &std::collections::BTreeMap<ValueId, i64>,
) -> Option<ScaledIndex> {
    use IrBinOp::*;
    let head = &func.blocks[header];
    if !(1..=4).contains(&head.params.len()) || cfg.preds[header].len() != 2 {
        return None;
    }
    let Terminator::Branch {
        then_bb,
        else_bb,
        cond,
        ..
    } = head.term
    else {
        return None;
    };
    let body = then_bb.0 as usize;
    if then_bb == else_bb || cfg.preds[body] != [header] || !func.blocks[body].params.is_empty() {
        return None;
    }
    let block = &func.blocks[body];
    let Terminator::Jump { target, ref args } = block.term else {
        return None;
    };
    if target != head.id {
        return None;
    }
    let pre = *cfg.preds[header].iter().find(|&&p| p != body)?;
    let Terminator::Jump {
        args: ref initial, ..
    } = func.blocks[pre].term
    else {
        return None;
    };
    for (slot, &(iv, ty)) in head.params.iter().enumerate() {
        if ty != IrType::I64 {
            continue;
        }
        let Some(step) = block.insts.iter().find_map(|inst| match *inst {
            Inst::BinOp {
                dst,
                op: Add | WrappingAdd,
                lhs,
                rhs,
            } if dst == args[slot] && lhs == iv => constants.get(&rhs).copied(),
            Inst::BinOp {
                dst,
                op: Sub | WrappingSub,
                lhs,
                rhs,
            } if dst == args[slot] && lhs == iv => constants.get(&rhs).map(|n| n.wrapping_neg()),
            _ => None,
        }) else {
            continue;
        };
        let start = initial[slot];
        for (product, inst) in block.insts.iter().enumerate() {
            let Inst::BinOp {
                dst,
                op: op @ (WrappingMul | Mul),
                lhs,
                rhs,
            } = *inst
            else {
                continue;
            };
            let factor = if lhs == iv {
                rhs
            } else if rhs == iv {
                lhs
            } else {
                continue;
            };
            let Some(&scale) = constants.get(&factor) else {
                continue;
            };
            if func.value_types[dst.0 as usize] != IrType::I64
                || func.value_types[factor.0 as usize] != IrType::I64
                || scale.unsigned_abs().is_power_of_two()
                || scale == 0
                || step == 0
            {
                continue;
            }
            if op == Mul {
                let [Inst::BinOp {
                    op: Lt,
                    dst: test,
                    lhs: index,
                    rhs: limit,
                }] = head.insts.as_slice()
                else {
                    continue;
                };
                let Some((&lo, &end)) = constants.get(&start).zip(constants.get(limit)) else {
                    continue;
                };
                if *test != cond
                    || *index != iv
                    || step != 1
                    || end <= lo
                    || lo.checked_mul(scale).is_none()
                    || (end - 1).checked_mul(scale).is_none()
                {
                    continue;
                }
            }
            if block.insts.iter().any(|i| i.defs().contains(&factor))
                || head.insts.iter().any(|i| i.defs().contains(&factor))
            {
                continue;
            }
            return Some(ScaledIndex {
                pre,
                body,
                product,
                start,
                factor,
                delta: step.wrapping_mul(scale),
            });
        }
    }
    None
}

pub(super) fn induction(func: &mut IrFunc, cfg: &ControlFlow) -> bool {
    if !func.blocks.iter().any(|b| {
        b.insts.iter().any(|i| {
            matches!(
                i,
                Inst::BinOp {
                    op: IrBinOp::Mul | IrBinOp::WrappingMul,
                    ..
                }
            )
        })
    }) {
        return false;
    }
    let constants = collect_consts(func);
    let mut changed = false;
    for &header in cfg.rpo.iter().rev() {
        let Some(ScaledIndex {
            pre,
            body,
            product,
            start,
            factor,
            delta,
        }) = scaled_index(func, cfg, header, &constants)
        else {
            continue;
        };
        let Inst::BinOp { dst, .. } = func.blocks[body].insts.remove(product) else {
            unreachable!()
        };
        let [first, stride, next] = std::array::from_fn(|_| {
            let id = ValueId(func.value_types.len() as u32);
            func.value_types.push(IrType::I64);
            id
        });
        func.blocks[pre].insts.extend([
            Inst::BinOp {
                dst: first,
                op: IrBinOp::WrappingMul,
                lhs: start,
                rhs: factor,
            },
            Inst::ConstInt {
                dst: stride,
                val: delta,
                ty: IrType::I64,
            },
        ]);
        func.blocks[header].params.push((dst, IrType::I64));
        func.blocks[body].insts.push(Inst::BinOp {
            dst: next,
            op: IrBinOp::WrappingAdd,
            lhs: dst,
            rhs: stride,
        });
        for (block, value) in [(pre, first), (body, next)] {
            let Terminator::Jump { args, .. } = &mut func.blocks[block].term else {
                unreachable!()
            };
            args.push(value);
        }
        changed = true;
    }
    changed
}
