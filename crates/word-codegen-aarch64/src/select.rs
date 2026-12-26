use word_ir::regalloc::{Allocation, Location};
use word_ir::{BlockId, Inst, IrBinOp, IrFunc, Terminator, ValueId};

use crate::{enc_csel, enc_mov_reg, Fusion, X9, XZR};

#[derive(Clone)]
pub(super) enum Exit {
    Normal,
    Omit,
    Select { target: BlockId, words: Vec<u32> },
}

#[derive(Clone, Copy)]
struct Source {
    reg: u32,
    increment: bool,
}

fn arm(
    func: &IrFunc,
    allocation: &Allocation,
    preds: &[usize],
    block: BlockId,
    incoming: &[ValueId],
) -> Option<(BlockId, Vec<Source>)> {
    let mut increment = None;
    let (target, args) = if incoming.is_empty() {
        let index = block.0 as usize;
        let bb = &func.blocks[index];
        if index == 0 || preds[index] != 1 || !bb.params.is_empty() {
            return None;
        }
        let Terminator::Jump { target, args } = &bb.term else {
            return None;
        };
        for inst in &bb.insts {
            match *inst {
                Inst::ConstInt { dst, .. }
                    if matches!(allocation.location(dst), Some(Location::Immediate(_))) => {}
                Inst::BinOp {
                    dst,
                    op: IrBinOp::Add | IrBinOp::WrappingAdd,
                    lhs,
                    rhs,
                } if increment.is_none()
                    && args.contains(&dst)
                    && allocation.location(rhs) == Some(Location::Immediate(1)) =>
                {
                    increment = Some((dst, lhs));
                }
                _ => return None,
            }
        }
        (*target, args.as_slice())
    } else {
        (block, incoming)
    };
    if !(1..=2).contains(&args.len()) {
        return None;
    }
    let mut sources = Vec::with_capacity(args.len());
    for &v in args {
        let base = increment.filter(|&(dst, _)| v == dst).map(|(_, lhs)| lhs);
        let reg = match allocation.location(base.unwrap_or(v))? {
            Location::Reg(r) => u32::from(r),
            Location::Immediate(0) => XZR,
            _ => return None,
        };
        sources.push(Source {
            reg,
            increment: base.is_some(),
        });
    }
    Some((target, sources))
}

fn select_words(
    func: &IrFunc,
    allocation: &Allocation,
    target: BlockId,
    yes: &[Source],
    no: &[Source],
    condition: u32,
) -> Option<Vec<u32>> {
    let params = &func.blocks[target.0 as usize].params;
    if yes.len() != params.len() || no.len() != params.len() {
        return None;
    }
    let mut words = Vec::with_capacity(params.len() + 1);
    let mut deferred = None;
    for (i, &(value, _)) in params.iter().enumerate() {
        let Location::Reg(dst) = allocation.location(value)? else {
            return None;
        };
        let mut out = u32::from(dst);
        if yes[i + 1..]
            .iter()
            .chain(&no[i + 1..])
            .any(|src| src.reg == out)
        {
            deferred = Some(out);
            out = X9;
        }
        let (a, b, cc) = if yes[i].increment {
            (no[i], yes[i], condition ^ 1)
        } else {
            (yes[i], no[i], condition)
        };
        if a.increment {
            return None;
        }
        words.push(enc_csel(out, a.reg, b.reg, cc) | (u32::from(b.increment) << 10));
    }
    if let Some(dst) = deferred {
        words.push(enc_mov_reg(dst, X9));
    }
    Some(words)
}

pub(super) fn plan(func: &IrFunc, allocation: &Allocation, fused: &[Option<Fusion>]) -> Vec<Exit> {
    let mut exits = vec![Exit::Normal; func.blocks.len()];
    let mut preds = vec![0; func.blocks.len()];
    for bb in &func.blocks {
        for target in bb.term.successors() {
            preds[target.0 as usize] += 1;
        }
    }
    for (index, bb) in func.blocks.iter().enumerate() {
        let Terminator::Branch {
            cond,
            then_bb,
            then_args,
            else_bb,
            else_args,
        } = &bb.term
        else {
            continue;
        };
        let Some(Fusion::Branch(cc)) = fused[cond.0 as usize] else {
            continue;
        };
        let Some((target, yes)) = arm(func, allocation, &preds, *then_bb, then_args) else {
            continue;
        };
        let Some((other, no)) = arm(func, allocation, &preds, *else_bb, else_args) else {
            continue;
        };
        if target != other {
            continue;
        }
        let Some(words) = select_words(func, allocation, target, &yes, &no, cc) else {
            continue;
        };
        exits[index] = Exit::Select { target, words };
        if then_args.is_empty() {
            exits[then_bb.0 as usize] = Exit::Omit;
        }
        if else_args.is_empty() {
            exits[else_bb.0 as usize] = Exit::Omit;
        }
    }
    exits
}
