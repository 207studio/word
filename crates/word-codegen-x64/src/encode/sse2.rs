use crate::encode::{Alu, Encode, Integer, Operand, Reg, R10, R11, RAX, RCX, RDX, XMM0};
use word_ir::simd::{Element, Kernel, Plan, Reduction};
use word_ir::{IrBinOp, IrBinOp::*, ValueId};

fn packed(cg: &mut impl Encode, opcode: u8, dst: u8, src: u8) {
    cg.emit(&[0x66, 0x0f, opcode, 0xc0 | (dst << 3) | src]);
}

fn shuffle(cg: &mut impl Encode, dst: u8, src: u8, order: u8) {
    packed(cg, 0x70, dst, src);
    cg.emit(&[order]);
}

fn compare(cg: &mut impl Encode, element: Element, op: IrBinOp) {
    let swap = matches!(op, Lt | Ge | FGt | FGe);
    let (x, y) = if swap { (1, 0) } else { (0, 1) };
    let equal = matches!(op, Eq | Ne);
    let mut invert = matches!(op, Ne | Le | Ge);
    packed(cg, 0x6f, 2, x);
    match element {
        Element::Double => {
            packed(cg, 0xc2, 2, y);
            cg.emit(&[match op {
                FEq => 0,
                FNe => 4,
                FLt | FGt => 1,
                FLe | FGe => 2,
                _ => unreachable!(),
            }]);
        }
        Element::Int => packed(cg, if equal { 0x76 } else { 0x66 }, 2, y),
        Element::Byte if equal => packed(cg, 0x74, 2, y),
        Element::Byte => {
            packed(cg, 0xda, 2, y);
            packed(cg, 0x74, 2, x);
            invert = !invert;
        }
        Element::Long if equal => {
            packed(cg, 0x76, 2, y);
            shuffle(cg, 3, 2, 0xb1);
            packed(cg, 0xdb, 2, 3);
        }
        Element::Long => {
            packed(cg, 0x66, 2, y);
            packed(cg, 0x6f, 3, x);
            packed(cg, 0x76, 3, y);
            packed(cg, 0x6f, 5, y);
            packed(cg, 0xfb, 5, x);
            packed(cg, 0xdb, 3, 5);
            packed(cg, 0xeb, 2, 3);
            shuffle(cg, 2, 2, 0xf5);
        }
    }
    if invert {
        packed(cg, 0x76, 3, 3);
        packed(cg, 0xef, 2, 3);
    }
}

fn transform(element: Element, op: IrBinOp) -> u8 {
    match op {
        WrappingAdd => [0xfc, 0xfd, 0xfe, 0xd4][element.shift() as usize],
        WrappingSub => [0xf8, 0xf9, 0xfa, 0xfb][element.shift() as usize],
        BitAnd => 0xdb,
        BitOr => 0xeb,
        BitXor => 0xef,
        FAdd => 0x58,
        FSub => 0x5c,
        FMul => 0x59,
        FDiv => 0x5e,
        _ => unreachable!(),
    }
}

fn step(cg: &mut impl Encode, plan: &Plan) {
    let index = Some((RAX, plan.element.shift() as u8));
    cg.emit(&[0xf3]);
    cg.emit_memory(false, &[0x0f, 0x6f], XMM0, R10, index, 0);
    let kind = match plan.kernel {
        Kernel::Map { transform: op, .. } => {
            if let Some((op, _)) = op {
                packed(cg, transform(plan.element, op), 0, 1);
            }
            cg.emit(&[0xf3]);
            cg.emit_memory(false, &[0x0f, 0x7f], XMM0, R11, index, 0);
            return;
        }
        Kernel::Reduce { kind, .. } => kind,
    };
    if let Reduction::Count(p) | Reduction::Filter(p) = kind {
        compare(cg, plan.element, p.op);
        if matches!(kind, Reduction::Filter(_)) {
            packed(cg, 0xdb, 0, 2);
        }
    }
    let count = matches!(kind, Reduction::Count(_));
    match plan.element {
        Element::Byte => {
            packed(cg, 0xef, 3, 3);
            if count {
                packed(cg, 0xef, 0, 0);
                packed(cg, 0xf8, 0, 2);
            }
            packed(cg, 0xf6, 0, 3);
            packed(cg, 0xd4, 4, 0);
        }
        Element::Int if count => {
            packed(cg, 0x6f, 3, 2);
            packed(cg, 0x62, 2, 2);
            packed(cg, 0x6a, 3, 3);
            packed(cg, 0xfb, 4, 2);
            packed(cg, 0xfb, 4, 3);
        }
        Element::Int => {
            packed(cg, 0xef, 3, 3);
            packed(cg, 0x66, 3, 0);
            packed(cg, 0x6f, 2, 0);
            packed(cg, 0x62, 0, 3);
            packed(cg, 0x6a, 2, 3);
            packed(cg, 0xd4, 4, 0);
            packed(cg, 0xd4, 4, 2);
        }
        Element::Long | Element::Double if count => packed(cg, 0xfb, 4, 2),
        Element::Long => packed(cg, 0xd4, 4, 0),
        Element::Double => {
            cg.emit(&[0xf2, 0x0f, 0x58, 0xe0]);
            packed(cg, 0x6d, 0, 0);
            cg.emit(&[0xf2, 0x0f, 0x58, 0xe0]);
        }
    }
}

pub(crate) fn emit(
    cg: &mut impl Integer,
    value: impl Fn(ValueId) -> Result<Operand, String>,
    plan: &Plan,
) -> Result<(), String> {
    use Operand::{Imm, Reg as Gpr};
    let lanes = plan.element.lanes() as i32;
    let mut exits = Vec::new();
    cg.emit_read(RAX, value(plan.index)?);
    cg.emit_read(RCX, value(plan.limit)?);
    cg.emit_alu(Alu::Cmp, RAX, Imm(0));
    exits.push(cg.emit_jcc_placeholder(0x88));
    cg.emit_mov_reg_imm64(RDX, plan.max_limit());
    cg.emit_alu(Alu::Cmp, RCX, Gpr(RDX));
    exits.push(cg.emit_jcc_placeholder(0x87));
    let mut pointer = |reg, v| -> Result<(), String> {
        cg.emit_read(reg, value(v)?);
        cg.emit_alu(Alu::Cmp, reg, Imm(0));
        exits.push(cg.emit_jcc_placeholder(0x88));
        cg.emit_mov_reg_reg(RDX, RCX);
        if plan.element.shift() != 0 {
            cg.emit(&[0x48, 0xc1, 0xe2, plan.element.shift() as u8]);
        }
        cg.emit_alu(Alu::Add, RDX, Gpr(reg));
        exits.push(cg.emit_jcc_placeholder(0x80));
        Ok(())
    };
    pointer(R10, plan.source)?;
    match plan.kernel {
        Kernel::Map { output, .. } => {
            if output == plan.source {
                cg.emit_mov_reg_reg(R11, R10);
            } else {
                pointer(R11, output)?;
                cg.emit_mov_reg_reg(RDX, R11);
                cg.emit_alu(Alu::Sub, RDX, Gpr(R10));
                cg.emit_alu(Alu::Sub, RDX, Imm(1));
                cg.emit_alu(Alu::Cmp, RDX, Imm(15));
                exits.push(cg.emit_jcc_placeholder(0x82));
            }
        }
        Kernel::Reduce { acc, .. } => {
            if plan.ordered() || plan.checked {
                cg.emit_read(RDX, value(acc)?);
            }
            if plan.checked {
                cg.emit_alu(Alu::Cmp, RDX, Imm(i32::MAX));
                exits.push(cg.emit_jcc_placeholder(0x87));
            }
            if plan.ordered() {
                cg.emit_gpr_to_xmm(Reg::new(4), RDX);
            } else {
                packed(cg, 0xef, 4, 4);
            }
        }
    }
    cg.emit_alu(Alu::Sub, RCX, Gpr(RAX));
    cg.emit_alu(Alu::Cmp, RCX, Imm(lanes));
    exits.push(cg.emit_jcc_placeholder(0x8c));
    if let Some(v) = plan.splat() {
        cg.emit_read(RDX, value(v)?);
        cg.emit_gpr_to_xmm(Reg::new(1), RDX);
        match plan.element {
            Element::Byte => {
                packed(cg, 0x60, 1, 1);
                packed(cg, 0x61, 1, 1);
                shuffle(cg, 1, 1, 0);
            }
            Element::Int => shuffle(cg, 1, 1, 0),
            Element::Long | Element::Double => packed(cg, 0x6c, 1, 1),
        }
    }
    let start = cg.buffer().len();
    step(cg, plan);
    cg.emit_alu(Alu::Add, RAX, Imm(lanes));
    cg.emit_alu(Alu::Sub, RCX, Imm(lanes));
    cg.emit_alu(Alu::Cmp, RCX, Imm(lanes));
    let back = cg.emit_jcc_placeholder(0x8d);
    cg.patch_rel32_unchecked(back, start);
    if let Kernel::Reduce { acc, .. } = plan.kernel {
        if !plan.ordered() {
            shuffle(cg, 3, 4, 0x4e);
            packed(cg, 0xd4, 4, 3);
        }
        cg.emit_xmm_to_gpr(RDX, Reg::new(4), true);
        if !plan.ordered() {
            cg.emit_read(RCX, value(acc)?);
            cg.emit_alu(Alu::Add, RDX, Gpr(RCX));
        }
        cg.emit_write(value(acc)?, RDX);
    }
    cg.emit_write(value(plan.index)?, RAX);
    let end = cg.buffer().len();
    for pos in exits {
        cg.patch_rel32_unchecked(pos, end);
    }
    Ok(())
}
