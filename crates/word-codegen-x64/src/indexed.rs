use word_ir::{Inst, IrBinOp, IrFunc, IrType, MemWidth, ValueId};

use super::{CodegenX64, FrameLayout, Operand, R10, R11};

pub(super) struct IndexedLoad {
    base: Operand,
    index: Operand,
    shift: u8,
    offset: i32,
    width: MemWidth,
    dst: Operand,
}

fn wide(ty: IrType) -> bool {
    matches!(ty, IrType::I64 | IrType::U64 | IrType::Usize | IrType::Ptr)
}

fn scaled(frame: &FrameLayout, inst: &Inst) -> Option<(ValueId, Operand, u8)> {
    let Inst::BinOp { dst, op, lhs, rhs } = *inst else {
        return None;
    };
    let lhs = frame.value(lhs).ok()?;
    let rhs = frame.value(rhs).ok()?;
    match (op, lhs, rhs) {
        (IrBinOp::Mul | IrBinOp::WrappingMul, index, Operand::Imm(scale @ (1 | 2 | 4 | 8)))
        | (IrBinOp::Mul | IrBinOp::WrappingMul, Operand::Imm(scale @ (1 | 2 | 4 | 8)), index) => {
            Some((dst, index, scale.trailing_zeros() as u8))
        }
        (IrBinOp::Shl, index, Operand::Imm(shift @ 0..=3)) => Some((dst, index, shift as u8)),
        _ => None,
    }
}

pub(super) fn match_load(
    insts: &[Inst],
    func: &IrFunc,
    frame: &FrameLayout,
    uses: &[usize],
) -> Option<(IndexedLoad, usize)> {
    let (scale, add, load, count) = match insts {
        [add, load @ Inst::Load { .. }, ..] => (None, add, load, 2),
        [mul, add, load @ Inst::Load { .. }, ..] => (Some(mul), add, load, 3),
        _ => return None,
    };
    let Inst::Load {
        dst,
        addr,
        offset,
        width,
    } = *load
    else {
        return None;
    };
    let Inst::BinOp {
        dst: sum,
        op: IrBinOp::Add | IrBinOp::WrappingAdd,
        lhs,
        rhs,
    } = *add
    else {
        return None;
    };
    let single_wide = |v: ValueId| uses[v.0 as usize] == 1 && wide(func.value_types[v.0 as usize]);
    if sum != addr || !single_wide(sum) || matches!(width, MemWidth::F32 | MemWidth::F64) {
        return None;
    }
    let (base, index, shift) = if let Some(mul) = scale {
        let (product, index, shift) = scaled(frame, mul)?;
        if !single_wide(product) {
            return None;
        }
        let base = if product == rhs {
            lhs
        } else if product == lhs {
            rhs
        } else {
            return None;
        };
        (frame.value(base).ok()?, index, shift)
    } else {
        (frame.value(lhs).ok()?, frame.value(rhs).ok()?, 0)
    };
    if matches!(base, Operand::Imm(_)) || matches!(index, Operand::Imm(_)) {
        return None;
    }
    Some((
        IndexedLoad {
            base,
            index,
            shift,
            offset,
            width,
            dst: frame.value(dst).ok()?,
        },
        count,
    ))
}

impl CodegenX64 {
    pub(super) fn emit_indexed_load(&mut self, load: IndexedLoad) {
        let base = self.input_reg(load.base, R10);
        let index = self.input_reg(load.index, R11);
        let out = load.dst.output();
        self.emit_load(
            out,
            base,
            Some((index, load.shift)),
            load.offset,
            load.width,
        );
        self.emit_write(load.dst, out);
    }
}
