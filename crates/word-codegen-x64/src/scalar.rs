use word_ir::{IrBinOp, IrType, MemWidth};

use super::{CodegenX64, Operand, Reg, RAX, RCX, XMM0};

const F64_TWO_POW_63: u64 = 0x43e0_0000_0000_0000;
const F64_TWO_POW_64: u64 = 0x43f0_0000_0000_0000;

fn int_bounds_f64(ty: IrType) -> Option<(f64, f64)> {
    match ty {
        IrType::I8 => Some((i8::MIN as f64, i8::MAX as f64)),
        IrType::I16 => Some((i16::MIN as f64, i16::MAX as f64)),
        IrType::I32 => Some((i32::MIN as f64, i32::MAX as f64)),
        IrType::U8 => Some((0.0, u8::MAX as f64)),
        IrType::U16 => Some((0.0, u16::MAX as f64)),
        IrType::U32 => Some((0.0, u32::MAX as f64)),
        _ => None,
    }
}

impl CodegenX64 {
    pub(super) fn emit_rbp_operand(&mut self, reg: u8, disp: i32) {
        self.emit_address(reg, super::RBP, None, disp);
    }

    pub(super) fn emit_xmm_read(&mut self, dst: Reg, src: Operand) {
        self.emit(&[0xf3]);
        self.emit_rm(false, &[0x0f, 0x7e], dst, src);
    }

    pub(super) fn emit_xmm_store(&mut self, base: Reg, disp: i32, xmm: Reg, single: bool) {
        self.emit(&[if single { 0xf3 } else { 0xf2 }]);
        self.emit_mem_operand(false, &[0x0f, 0x11], xmm, base, disp);
    }

    pub(super) fn emit_gpr_to_xmm(&mut self, xmm: Reg, src: Reg) {
        self.emit(&[0x66]);
        self.emit_rm(true, &[0x0f, 0x6e], xmm, Operand::Reg(src));
    }

    pub(super) fn emit_xmm_to_gpr(&mut self, dst: Reg, xmm: Reg, wide: bool) {
        self.emit(&[0x66]);
        self.emit_rm(wide, &[0x0f, 0x7e], xmm, Operand::Reg(dst));
    }

    fn emit_xmm_const(&mut self, xmm: u8, bits: u64) {
        self.emit_mov_reg_imm64(RCX, bits as i64);
        self.emit_gpr_to_xmm(Reg::new(xmm), RCX);
    }

    pub(super) fn emit_float_result(&mut self, dst: Operand, src: Reg, ty: IrType) {
        if ty == IrType::F32 {
            self.emit_xmm_to_gpr(RAX, src, false);
            self.emit_write(dst, RAX);
        } else {
            self.emit_copy(dst, Operand::Xmm(src));
        }
    }

    pub(super) fn emit_float_binop(
        &mut self,
        op: IrBinOp,
        ty: IrType,
        dst: Operand,
        lhs: Operand,
        rhs: Operand,
    ) -> Result<(), String> {
        let prefix = match ty {
            IrType::F32 => 0xf3,
            IrType::F64 => 0xf2,
            _ => return Err(format!("codegen (x64): float op {:?} on {:?}", op, ty)),
        };
        let arith = match op {
            IrBinOp::FAdd => Some(0x58),
            IrBinOp::FSub => Some(0x5c),
            IrBinOp::FMul => Some(0x59),
            IrBinOp::FDiv => Some(0x5e),
            _ => None,
        };
        if let Some(opcode) = arith {
            let out = dst.xmm_output();
            self.emit_xmm_read(out, lhs);
            self.emit(&[prefix]);
            self.emit_rm(false, &[0x0f, opcode], out, rhs);
            self.emit_copy(dst, Operand::Xmm(out));
            return Ok(());
        }
        let (lhs, rhs) = if matches!(op, IrBinOp::FLt | IrBinOp::FLe) {
            (rhs, lhs)
        } else {
            (lhs, rhs)
        };
        let left = lhs.xmm_output();
        self.emit_copy(Operand::Xmm(left), lhs);
        if ty == IrType::F64 {
            self.emit(&[0x66]);
        }
        self.emit_rm(false, &[0x0f, 0x2e], left, rhs);
        match op {
            IrBinOp::FEq => self.emit(&[0x0f, 0x94, 0xc0, 0x0f, 0x9b, 0xc1, 0x20, 0xc8]),
            IrBinOp::FNe => self.emit(&[0x0f, 0x95, 0xc0, 0x0f, 0x9a, 0xc1, 0x08, 0xc8]),
            IrBinOp::FGt | IrBinOp::FLt => self.emit(&[0x0f, 0x97, 0xc0]),
            IrBinOp::FGe | IrBinOp::FLe => self.emit(&[0x0f, 0x93, 0xc0]),
            _ => return Err(format!("codegen (x64): {:?} is not a float op", op)),
        }
        self.emit_int_cast(dst, Operand::Reg(RAX), IrType::U8);
        Ok(())
    }

    pub(super) fn emit_float_cast(&mut self, from: IrType, to: IrType, dst: Operand, src: Operand) {
        match (from.is_float(), to.is_float()) {
            (false, false) => unreachable!("integer cast"),
            (false, true) => {
                self.emit_read(RAX, src);
                self.emit_int_to_float(from, to);
                self.emit_float_result(dst, XMM0, to);
            }
            (true, true) if from == to => self.emit_copy(dst, src),
            (true, true) => {
                self.emit(&[if from == IrType::F32 { 0xf3 } else { 0xf2 }]);
                self.emit_rm(false, &[0x0f, 0x5a], XMM0, src);
                self.emit_float_result(dst, XMM0, to);
            }
            (true, false) => {
                self.emit_xmm_read(XMM0, src);
                self.emit_float_to_int(from, to);
                self.emit_write(dst, RAX);
            }
        }
    }

    fn emit_int_to_float(&mut self, from: IrType, to: IrType) {
        let prefix = if to == IrType::F32 { 0xf3 } else { 0xf2 };
        if from.is_unsigned64() {
            self.emit(&[0x48, 0x85, 0xc0]);
            let big = self.emit_jcc_placeholder(0x88);
            self.emit(&[prefix, 0x48, 0x0f, 0x2a, 0xc0]);
            let done = self.emit_jmp_placeholder();
            let big_off = self.code.len();
            self.patch_rel32(big, big_off);
            self.emit(&[
                0x48, 0x89, 0xc1, 0x48, 0xd1, 0xe9, 0x83, 0xe0, 0x01, 0x48, 0x09, 0xc1,
            ]);
            self.emit(&[prefix, 0x48, 0x0f, 0x2a, 0xc1]);
            self.emit(&[prefix, 0x0f, 0x58, 0xc0]);
            let done_off = self.code.len();
            self.patch_rel32(done, done_off);
        } else {
            self.emit(&[prefix, 0x48, 0x0f, 0x2a, 0xc0]);
        }
    }

    fn emit_float_to_int(&mut self, from: IrType, to: IrType) {
        if from == IrType::F32 {
            self.emit(&[0xf3, 0x0f, 0x5a, 0xc0]);
        }
        let cvttsd = [0xf2, 0x48, 0x0f, 0x2c, 0xc0];
        if to == IrType::Bool {
            self.emit(&[0x66, 0x0f, 0x57, 0xc9, 0x66, 0x0f, 0x2e, 0xc1]);
            self.emit(&[
                0x0f, 0x95, 0xc0, 0x0f, 0x9a, 0xc1, 0x08, 0xc8, 0x0f, 0xb6, 0xc0,
            ]);
            return;
        }

        self.emit(&[0x31, 0xc0, 0x66, 0x0f, 0x2e, 0xc0]);
        let nan = self.emit_jcc_placeholder(0x8a);
        let mut exits = vec![nan];

        if let Some((lo, hi)) = int_bounds_f64(to) {
            self.emit_xmm_const(1, lo.to_bits());
            self.emit(&[0xf2, 0x0f, 0x5f, 0xc1]);
            self.emit_xmm_const(1, hi.to_bits());
            self.emit(&[0xf2, 0x0f, 0x5d, 0xc1]);
            self.emit(&cvttsd);
        } else if matches!(to, IrType::U64 | IrType::Usize | IrType::Ptr) {
            self.emit(&[0x66, 0x0f, 0x57, 0xc9, 0x66, 0x0f, 0x2e, 0xc1]);
            exits.push(self.emit_jcc_placeholder(0x86));
            self.emit_xmm_const(1, F64_TWO_POW_64);
            self.emit(&[0x66, 0x0f, 0x2e, 0xc1]);
            let below_max = self.emit_jcc_placeholder(0x82);
            self.emit(&[0x48, 0x83, 0xc8, 0xff]);
            exits.push(self.emit_jmp_placeholder());
            let below_max_off = self.code.len();
            self.patch_rel32(below_max, below_max_off);
            self.emit_xmm_const(1, F64_TWO_POW_63);
            self.emit(&[0x66, 0x0f, 0x2e, 0xc1]);
            let low_half = self.emit_jcc_placeholder(0x82);
            self.emit(&[0xf2, 0x0f, 0x5c, 0xc1]);
            self.emit(&cvttsd);
            self.emit(&[0x48, 0x0f, 0xba, 0xf8, 0x3f]);
            exits.push(self.emit_jmp_placeholder());
            let low_half_off = self.code.len();
            self.patch_rel32(low_half, low_half_off);
            self.emit(&cvttsd);
        } else {
            self.emit_xmm_const(1, F64_TWO_POW_63);
            self.emit(&[0x66, 0x0f, 0x2e, 0xc1]);
            let in_range = self.emit_jcc_placeholder(0x82);
            self.emit_mov_rax_imm64(i64::MAX);
            exits.push(self.emit_jmp_placeholder());
            let in_range_off = self.code.len();
            self.patch_rel32(in_range, in_range_off);
            self.emit(&cvttsd);
        }

        let end = self.code.len();
        for pos in exits {
            self.patch_rel32(pos, end);
        }
    }

    fn emit_address(&mut self, reg: u8, base: Reg, index: Option<(Reg, u8)>, disp: i32) {
        let mode = if disp == 0 && base.code != 5 {
            0
        } else if i8::try_from(disp).is_ok() {
            0x40
        } else {
            0x80
        };
        if let Some((index, shift)) = index {
            self.emit(&[
                mode | (reg << 3) | 4,
                (shift << 6) | (index.code << 3) | base.code,
            ]);
        } else {
            self.emit(&[mode | (reg << 3) | base.code]);
            if base.code == 4 {
                self.emit(&[0x24]);
            }
        }
        if mode == 0x40 {
            self.emit(&[disp as u8]);
        } else if mode == 0x80 {
            self.emit_i32(disp);
        }
    }

    pub(super) fn emit_mem_operand(
        &mut self,
        wide: bool,
        opcode: &[u8],
        reg: Reg,
        base: Reg,
        disp: i32,
    ) {
        self.emit_memory(wide, opcode, reg, base, None, disp);
    }

    fn emit_memory(
        &mut self,
        wide: bool,
        opcode: &[u8],
        reg: Reg,
        base: Reg,
        index: Option<(Reg, u8)>,
        disp: i32,
    ) {
        let rex_byte = super::rex(wide, reg.ext, index.is_some_and(|(r, _)| r.ext), base.ext);
        if rex_byte != 0x40 || (opcode == [0x88] && reg.code >= 4) {
            self.emit(&[rex_byte]);
        }
        self.emit(opcode);
        self.emit_address(reg.code, base, index, disp);
    }

    pub(super) fn emit_load_reg_disp(&mut self, dst: Reg, base: Reg, disp: i32, width: MemWidth) {
        self.emit_value_load(Operand::Reg(dst), base, None, disp, width);
    }

    pub(super) fn emit_value_load(
        &mut self,
        dst: Operand,
        base: Reg,
        index: Option<(Reg, u8)>,
        disp: i32,
        width: MemWidth,
    ) {
        if let Operand::Xmm(reg) = dst {
            self.emit(&[if width == MemWidth::F32 { 0xf3 } else { 0xf2 }]);
            self.emit_memory(false, &[0x0f, 0x10], reg, base, index, disp);
            return;
        }
        let (wide, opcode): (bool, &[u8]) = match width {
            MemWidth::I8 => (true, &[0x0f, 0xbe]),
            MemWidth::U8 => (true, &[0x0f, 0xb6]),
            MemWidth::I16 => (true, &[0x0f, 0xbf]),
            MemWidth::U16 => (true, &[0x0f, 0xb7]),
            MemWidth::I32 => (true, &[0x63]),
            MemWidth::U32 | MemWidth::F32 => (false, &[0x8b]),
            MemWidth::I64 | MemWidth::U64 | MemWidth::F64 => (true, &[0x8b]),
        };
        self.emit_memory(wide, opcode, dst.output(), base, index, disp);
        self.emit_write(dst, dst.output());
    }

    pub(super) fn emit_store_reg_disp(&mut self, base: Reg, disp: i32, src: Reg, width: MemWidth) {
        let bytes = width.bytes();
        if bytes == 2 {
            self.emit(&[0x66]);
        }
        let opcode = if bytes == 1 { 0x88 } else { 0x89 };
        self.emit_mem_operand(bytes == 8, &[opcode], src, base, disp);
    }
}
