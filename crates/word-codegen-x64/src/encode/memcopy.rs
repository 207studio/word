use super::{Alu, Integer, MemWidth, Operand, Reg, RAX, RCX, RDX, XMM0};

pub(crate) fn emit<C: Integer>(cg: &mut C, dst: Reg, src: Reg, size: i32, simd: bool) {
    debug_assert!(size > 0);
    debug_assert!(![RAX, RCX, RDX].contains(&dst));
    debug_assert!(![RAX, RCX, RDX].contains(&src));
    if size < 16 || (!simd && size == 16) {
        let width = match size {
            1 => MemWidth::U8,
            2..=3 => MemWidth::U16,
            4..=7 => MemWidth::U32,
            _ => MemWidth::U64,
        };
        let last = size - width.bytes() as i32;
        cg.emit_load_reg_disp(RAX, src, 0, width);
        if last != 0 {
            cg.emit_load_reg_disp(RDX, src, last, width);
        }
        cg.emit_store_reg_disp(dst, 0, RAX, width);
        if last != 0 {
            cg.emit_store_reg_disp(dst, last, RDX, width);
        }
        return;
    }

    let transfer = |cg: &mut C, store, reg, index, disp| {
        let base = if store { dst } else { src };
        if simd {
            cg.emit(&[0xf3]);
            let opcode = if store { 0x7f } else { 0x6f };
            cg.emit_memory(false, &[0x0f, opcode], reg, base, index, disp);
        } else {
            let opcode = if store { 0x89 } else { 0x8b };
            cg.emit_memory(true, &[opcode], reg, base, index, disp);
        }
    };

    if simd && size <= 64 {
        for store in [false, true] {
            for (lane, offset) in (0..size).step_by(16).enumerate() {
                transfer(cg, store, Reg::new(lane as u8), None, offset.min(size - 16));
            }
        }
        return;
    }

    let (stride, block, boundary) = if simd {
        (16, XMM0, Reg::new(1))
    } else {
        (8, RCX, RDX)
    };
    let last = size - stride;
    let partial = size % stride != 0;
    let copy = |cg: &mut C, backward| {
        let edge = if backward { 0 } else { last };
        if partial {
            transfer(cg, false, boundary, None, edge);
        }
        cg.emit_mov_reg_imm64(RAX, if backward { i64::from(last) } else { 0 });
        let top = cg.buffer().len();
        transfer(cg, false, block, Some((RAX, 0)), 0);
        transfer(cg, true, block, Some((RAX, 0)), 0);
        let repeat = if backward {
            cg.emit_alu(Alu::Sub, RAX, Operand::Imm(stride));
            cg.emit_jcc_placeholder(0x83)
        } else {
            cg.emit_alu(Alu::Add, RAX, Operand::Imm(stride));
            cg.emit_alu(Alu::Cmp, RAX, Operand::Imm(size - size % stride));
            cg.emit_jcc_placeholder(0x82)
        };
        cg.patch_rel32_unchecked(repeat, top);
        if partial {
            transfer(cg, true, boundary, None, edge);
        }
    };

    cg.emit_cmp(Operand::Reg(dst), Operand::Reg(src));
    let equal = cg.emit_jz_placeholder();
    let forward = cg.emit_jcc_placeholder(0x82);
    copy(cg, true);
    let done = cg.emit_jmp_placeholder();
    let start = cg.buffer().len();
    cg.patch_rel32_unchecked(forward, start);
    copy(cg, false);
    let end = cg.buffer().len();
    cg.patch_rel32_unchecked(equal, end);
    cg.patch_rel32_unchecked(done, end);
}
