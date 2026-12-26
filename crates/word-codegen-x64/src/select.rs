use word_ir::{BlockId, Inst, IrBinOp, IrFunc, IrType, Terminator, ValueId};

use super::{
    encode::integer, CodegenX64, Encode, FrameLayout, Integer, Operand, Reg, R11, RAX, RCX, RDX,
};

#[derive(Clone, Copy)]
struct Source {
    base: Operand,
    disp: i32,
}

#[derive(Clone, Copy)]
struct Update {
    dst: Operand,
    initial: Source,
    alternative: Source,
    cc: u8,
}

#[derive(Clone)]
pub(super) struct Select {
    pub target: usize,
    lhs: Operand,
    rhs: Operand,
    updates: Vec<Update>,
}

#[derive(Clone)]
pub(super) enum Exit {
    Normal,
    Omit,
    Select(Select),
}

struct Planner<'a> {
    func: &'a IrFunc,
    frame: &'a FrameLayout,
    uses: &'a [usize],
    preds: Vec<usize>,
}

impl Planner<'_> {
    fn addition(&self, inst: &Inst) -> Option<(ValueId, Source)> {
        let Inst::BinOp {
            dst,
            op: IrBinOp::Add | IrBinOp::WrappingAdd,
            lhs,
            rhs,
        } = *inst
        else {
            return None;
        };
        let ty = self.func.value_types[dst.0 as usize];
        if self.uses[dst.0 as usize] != 1
            || !matches!(ty, IrType::I64 | IrType::U64 | IrType::Usize)
        {
            return None;
        }
        match (self.frame.value(lhs).ok()?, self.frame.value(rhs).ok()?) {
            (base, Operand::Imm(disp)) | (Operand::Imm(disp), base) => {
                Some((dst, Source { base, disp }))
            }
            _ => None,
        }
    }

    fn arm(&self, block: BlockId, incoming: &[ValueId]) -> Option<(usize, Vec<Source>)> {
        let mut update = None;
        let index = block.0 as usize;
        let (target, args) = if incoming.is_empty() {
            let bb = self.func.blocks.get(index)?;
            if index == 0 || self.preds[index] != 1 || !bb.params.is_empty() {
                return None;
            }
            let Terminator::Jump { target, args } = &bb.term else {
                return None;
            };
            for inst in &bb.insts {
                match *inst {
                    Inst::ConstInt { dst, .. }
                        if matches!(self.frame.value(dst), Ok(Operand::Imm(_))) => {}
                    _ if update.is_none() => {
                        let (dst, source) = self.addition(inst)?;
                        if !args.contains(&dst) {
                            return None;
                        }
                        update = Some((dst, source));
                    }
                    _ => return None,
                }
            }
            (target.0 as usize, args.as_slice())
        } else {
            (index, incoming)
        };
        if !(1..=2).contains(&args.len()) {
            return None;
        }
        let mut sources = Vec::with_capacity(args.len());
        for &arg in args {
            let source = match update {
                Some((dst, source)) if dst == arg => source,
                _ => Source {
                    base: self.frame.value(arg).ok()?,
                    disp: 0,
                },
            };
            sources.push(source);
        }
        Some((target, sources))
    }

    fn select(&self, index: usize) -> Option<Select> {
        let bb = &self.func.blocks[index];
        let Terminator::Branch {
            cond,
            then_bb,
            then_args,
            else_bb,
            else_args,
        } = &bb.term
        else {
            return None;
        };
        let &Inst::BinOp { dst, op, lhs, rhs } = bb.insts.last()? else {
            return None;
        };
        let ty = self.func.value_types[lhs.0 as usize];
        if dst != *cond || self.uses[dst.0 as usize] != 1 || ty.is_float() {
            return None;
        }
        let cc = integer::condition(op, ty.is_unsigned64())?;
        let (target, yes) = self.arm(*then_bb, then_args)?;
        let (other, no) = self.arm(*else_bb, else_args)?;
        let params = &self.func.blocks.get(target)?.params;
        if target != other || params.len() != yes.len() || params.len() != no.len() {
            return None;
        }
        let mut updates = Vec::with_capacity(params.len());
        for (&(param, ty), (a, b)) in params.iter().zip(yes.into_iter().zip(no)) {
            if ty.is_float() {
                return None;
            }
            let dst = self.frame.value(param).ok()?;
            let (initial, alternative, cc) = if a.base == dst && a.disp == 0 {
                (a, b, cc ^ 1)
            } else {
                (b, a, cc)
            };
            updates.push(Update {
                dst,
                initial,
                alternative,
                cc,
            });
        }
        Some(Select {
            target,
            lhs: self.frame.value(lhs).ok()?,
            rhs: self.frame.value(rhs).ok()?,
            updates,
        })
    }
}

pub(super) fn plan(func: &IrFunc, frame: &FrameLayout, uses: &[usize]) -> Vec<Exit> {
    let mut exits = vec![Exit::Normal; func.blocks.len()];
    let mut preds = vec![0; func.blocks.len()];
    for bb in &func.blocks {
        for target in bb.term.successors() {
            if let Some(count) = preds.get_mut(target.0 as usize) {
                *count += 1;
            }
        }
    }
    let planner = Planner {
        func,
        frame,
        uses,
        preds,
    };
    for (index, bb) in func.blocks.iter().enumerate() {
        if let Some(select) = planner.select(index) {
            for arm in bb.term.successors() {
                if arm.0 as usize != select.target {
                    exits[arm.0 as usize] = Exit::Omit;
                }
            }
            exits[index] = Exit::Select(select);
        }
    }
    exits
}

impl CodegenX64 {
    fn emit_source(&mut self, out: Reg, source: Source) {
        let base = self.input_reg(source.base, out);
        self.emit_lea_reg_disp(out, base, source.disp);
    }

    pub(super) fn emit_select(&mut self, select: &Select) {
        let mut outputs = [RAX, RCX];
        let mut inputs = [Operand::Reg(RDX), Operand::Reg(R11)];
        for (i, update) in select.updates.iter().enumerate() {
            let Update {
                dst,
                initial,
                alternative,
                ..
            } = *update;
            if let Operand::Reg(reg) = dst {
                if initial.base == dst
                    && initial.disp == 0
                    && !select.updates[i + 1..]
                        .iter()
                        .any(|next| next.alternative.base == dst)
                {
                    outputs[i] = reg;
                }
            }
            self.emit_source(outputs[i], initial);
            if alternative.disp == 0 && !matches!(alternative.base, Operand::Imm(_)) {
                inputs[i] = alternative.base;
            } else {
                self.emit_source(inputs[i].output(), alternative);
            }
        }
        self.emit_cmp(select.lhs, select.rhs);
        for (i, update) in select.updates.iter().enumerate() {
            self.emit_cmov(outputs[i], inputs[i], update.cc);
        }
        for (i, update) in select.updates.iter().enumerate() {
            self.emit_write(update.dst, outputs[i]);
        }
    }
}
