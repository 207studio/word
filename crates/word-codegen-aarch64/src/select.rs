use word_ir::regalloc::{Allocation, Location};
use word_ir::{BlockId, Inst, IrBinOp, IrFunc, IrType, Terminator, ValueId};

use crate::{enc_csel, CodegenAArch64, FnLayout, Fusion, X11, X12, X9, XZR};

#[derive(Clone)]
pub(super) enum Exit {
    Normal,
    Omit,
    Select {
        target: BlockId,
        choices: Vec<Choice>,
    },
}

#[derive(Clone, Copy)]
struct Source {
    value: ValueId,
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
                    && matches!(
                        func.value_types[dst.0 as usize],
                        IrType::I64 | IrType::U64 | IrType::Usize
                    )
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
        let value = base.unwrap_or(v);
        if func.value_types[value.0 as usize].is_float()
            || !matches!(
                allocation.location(value)?,
                Location::Reg(_) | Location::Stack(_) | Location::Immediate(0)
            )
        {
            return None;
        }
        sources.push(Source {
            value,
            increment: base.is_some(),
        });
    }
    Some((target, sources))
}

#[derive(Clone, Copy)]
pub(super) struct Choice {
    dst: ValueId,
    out: u32,
    yes: ValueId,
    no: ValueId,
    condition: u32,
    increment: bool,
}

fn choices(
    func: &IrFunc,
    allocation: &Allocation,
    target: BlockId,
    yes: &[Source],
    no: &[Source],
    condition: u32,
) -> Option<Vec<Choice>> {
    let params = &func.blocks[target.0 as usize].params;
    if yes.len() != params.len() || no.len() != params.len() {
        return None;
    }
    let mut choices = Vec::with_capacity(params.len());
    for (i, &(dst, ty)) in params.iter().enumerate() {
        let location = allocation.location(dst)?;
        if ty.is_float() || !matches!(location, Location::Reg(_) | Location::Stack(_)) {
            return None;
        }
        let out = match location {
            Location::Reg(r)
                if !yes[i + 1..]
                    .iter()
                    .chain(&no[i + 1..])
                    .any(|src| allocation.location(src.value) == Some(location)) =>
            {
                r.into()
            }
            _ => X9 + i as u32,
        };
        let (a, b, cc) = if yes[i].increment {
            (no[i], yes[i], condition ^ 1)
        } else {
            (yes[i], no[i], condition)
        };
        if a.increment {
            return None;
        }
        choices.push(Choice {
            dst,
            out,
            yes: a.value,
            no: b.value,
            condition: cc,
            increment: b.increment,
        });
    }
    Some(choices)
}

impl CodegenAArch64 {
    pub(super) fn emit_choices(
        &mut self,
        choices: &[Choice],
        layout: &FnLayout,
    ) -> Result<(), String> {
        for choice in choices {
            let mut operand = |id, scratch| match layout.loc(id)? {
                Location::Immediate(0) => Ok(XZR),
                _ => self.gpr(id, scratch, layout),
            };
            let a = operand(choice.yes, X11)?;
            let b = operand(choice.no, X12)?;
            self.emit_u32(
                enc_csel(choice.out, a, b, choice.condition) | (u32::from(choice.increment) << 10),
            );
        }
        for choice in choices {
            self.emit_store_val(choice.dst, choice.out, layout)?;
        }
        Ok(())
    }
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
        let Some(choices) = choices(func, allocation, target, &yes, &no, cc) else {
            continue;
        };
        exits[index] = Exit::Select { target, choices };
        if then_args.is_empty() {
            exits[then_bb.0 as usize] = Exit::Omit;
        }
        if else_args.is_empty() {
            exits[else_bb.0 as usize] = Exit::Omit;
        }
    }
    exits
}

pub(super) fn order(func: &IrFunc, exits: &[Exit]) -> Vec<usize> {
    let depth = word_ir::cfg::loop_depths(func);
    let mut seen: Vec<_> = exits
        .iter()
        .map(|exit| matches!(exit, Exit::Omit))
        .collect();
    let mut order = Vec::with_capacity(seen.len());
    let mut pending = Vec::new();
    for start in 0..seen.len() {
        pending.push(start);
        while let Some(index) = pending.pop() {
            if std::mem::replace(&mut seen[index], true) {
                continue;
            }
            order.push(index);
            if let Exit::Select { target, .. } = exits[index] {
                pending.push(target.0 as usize);
                continue;
            }
            let bb = &func.blocks[index];
            match bb.term {
                Terminator::Jump { target, .. } => pending.push(target.0 as usize),
                Terminator::Branch {
                    then_bb, else_bb, ..
                } => {
                    let (yes, no) = (then_bb.0 as usize, else_bb.0 as usize);
                    let priority = |b: usize| {
                        let target = &func.blocks[b];
                        let continuing = matches!(
                            target.term,
                            Terminator::Jump { .. } | Terminator::Branch { .. }
                        );
                        (
                            depth[b],
                            continuing,
                            matches!(target.term, Terminator::Branch { .. }),
                        )
                    };
                    if priority(no) > priority(yes) {
                        pending.extend([yes, no]);
                    } else {
                        pending.extend([no, yes]);
                    }
                }
                _ => {}
            }
        }
    }
    for i in 1..order.len().saturating_sub(2) {
        let [header, body, after] = [order[i], order[i + 1], order[i + 2]];
        let Terminator::Branch {
            then_bb, else_bb, ..
        } = func.blocks[header].term
        else {
            continue;
        };
        if !matches!(exits[header], Exit::Normal)
            || then_bb.0 as usize != body
            || else_bb.0 as usize != after
        {
            continue;
        }
        let target = match (&exits[body], &func.blocks[body].term) {
            (Exit::Select { target, .. }, _) | (Exit::Normal, Terminator::Jump { target, .. }) => {
                *target
            }
            _ => continue,
        };
        if target.0 as usize == header {
            order.swap(i, i + 1);
        }
    }
    order
}
