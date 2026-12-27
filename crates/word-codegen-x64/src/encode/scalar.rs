use super::{Alu, Integer, Operand, Reg, R11, RAX, RCX, RDX, XMM0};
use word_ir::{IrBinOp, IrType, IrUnOp, MemWidth};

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

pub(crate) trait Scalar: Integer {
    fn emit_binop(
        &mut self,
        op: IrBinOp,
        ty: IrType,
        dst: Operand,
        lhs: Operand,
        rhs: Operand,
    ) -> Result<(), String> {
        if ty.is_float() != op.is_float() {
            return Err(format!(
                "codegen: BinOp {:?} is invalid on operands of type {:?}",
                op, ty
            ));
        }
        if ty.is_float() {
            self.emit_float_binop(op, ty, dst, lhs.float()?, rhs.float()?)
        } else {
            let unsigned = if op == IrBinOp::Shr {
                !ty.is_signed()
            } else {
                ty.is_unsigned64()
            };
            self.emit_int_binop(op, unsigned, dst, lhs, rhs)
        }
    }

    fn emit_unop(
        &mut self,
        op: IrUnOp,
        ty: IrType,
        dst: Operand,
        src: Operand,
    ) -> Result<(), String> {
        if !op.accepts(ty) {
            return Err(format!(
                "codegen: UnOp {:?} is invalid on operand of type {:?}",
                op, ty
            ));
        }
        let out = dst.output();
        match op {
            IrUnOp::Neg => {
                self.emit_read(out, src);
                self.emit_group(0xf7, 3, out);
            }
            IrUnOp::Not => {
                self.emit_test(src);
                self.emit_setcc(out, 0x94);
            }
            IrUnOp::SqrtF64 => {
                let result = dst.xmm_output();
                self.emit(&[0xf2]);
                self.emit_rm(false, &[0x0f, 0x51], result, src.float()?);
                self.emit_copy(dst, Operand::Xmm(result));
                return Ok(());
            }
            IrUnOp::Popcount => {
                self.emit_read(RAX, src);
                self.emit_popcount();
                self.emit_write(dst, RAX);
                return Ok(());
            }
            IrUnOp::Clz | IrUnOp::Ctz => {
                let input = self.input_reg(src, out);
                let leading = op == IrUnOp::Clz;
                self.emit_reg_op(true, &[0x0f, if leading { 0xbd } else { 0xbc }], out, input);
                let zero = if out == RAX { RCX } else { RAX };
                self.emit_mov_imm32(zero, if leading { 64 ^ 63 } else { 64 });
                self.emit_cmov(out, Operand::Reg(zero), 0x04);
                if leading {
                    self.emit_alu(Alu::Xor, out, Operand::Imm(63));
                }
            }
            IrUnOp::FNeg => {
                self.emit_read(RAX, src);
                self.emit_float_neg(ty == IrType::F32);
                self.emit_write(dst, RAX);
                return Ok(());
            }
        }
        self.emit_write(dst, out);
        Ok(())
    }

    fn emit_popcount(&mut self) {
        self.emit_popcount_swar();
    }

    fn emit_popcount_probe(&mut self, offset: i32) -> usize {
        const RBX: Reg = Reg::new(3);
        const POPCNT: i32 = 1 << 23;
        self.emit_push_pop(RBX, 0x50);
        self.emit_mov_imm32(RAX, 1);
        self.emit(&[0x0f, 0xa2]);
        self.emit_push_pop(RBX, 0x58);
        self.emit_alu(Alu::And, RCX, Operand::Imm(POPCNT));
        let pos = self.emit_lea_rip(R11);
        self.emit_store_reg_disp(R11, offset, RCX, MemWidth::U32);
        pos
    }

    fn emit_popcount_helper(&mut self, offset: i32) -> usize {
        let pos = self.emit_lea_rip(R11);
        self.emit_load_reg_disp(RCX, R11, offset, MemWidth::U32);
        self.emit_test(Operand::Reg(RCX));
        let fallback = self.emit_jz_placeholder();
        self.emit(&[0xf3]);
        self.emit_reg_op(true, &[0x0f, 0xb8], RAX, RAX);
        self.emit(&[0xc3]);
        let here = self.buffer().len();
        self.patch_rel32_unchecked(fallback, here);
        self.emit_popcount_swar();
        self.emit(&[0xc3]);
        pos
    }

    fn emit_popcount_swar(&mut self) {
        let shifted_copy = |cg: &mut Self, shift, mask| {
            cg.emit_mov_reg_reg(RCX, RAX);
            cg.emit_group(0xc1, 5, RCX);
            cg.emit(&[shift]);
            cg.emit_mov_reg_imm64(RDX, mask);
        };
        shifted_copy(self, 1, 0x5555_5555_5555_5555);
        self.emit_alu(Alu::And, RCX, Operand::Reg(RDX));
        self.emit_alu(Alu::Sub, RAX, Operand::Reg(RCX));

        shifted_copy(self, 2, 0x3333_3333_3333_3333);
        self.emit_alu(Alu::And, RAX, Operand::Reg(RDX));
        self.emit_alu(Alu::And, RCX, Operand::Reg(RDX));
        self.emit_alu(Alu::Add, RAX, Operand::Reg(RCX));

        shifted_copy(self, 4, 0x0f0f_0f0f_0f0f_0f0f);
        self.emit_alu(Alu::Add, RAX, Operand::Reg(RCX));
        self.emit_alu(Alu::And, RAX, Operand::Reg(RDX));

        self.emit_mov_reg_imm64(RCX, 0x0101_0101_0101_0101);
        self.emit_mul(RAX, Operand::Reg(RAX), Operand::Reg(RCX));
        self.emit_group(0xc1, 5, RAX);
        self.emit(&[56]);
    }

    fn emit_xmm_const(&mut self, xmm: u8, bits: u64) {
        self.emit_mov_reg_imm64(RCX, bits as i64);
        self.emit_gpr_to_xmm(Reg::new(xmm), RCX);
    }

    fn emit_float_result(&mut self, dst: Operand, src: Reg, ty: IrType) {
        if ty == IrType::F32 {
            self.emit_xmm_to_gpr(RAX, src, false);
            self.emit_write(dst, RAX);
        } else {
            self.emit_copy(dst, Operand::Xmm(src));
        }
    }

    fn emit_float_binop(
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
            _ => return Err(format!("codegen: float op {:?} on {:?}", op, ty)),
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
            _ => return Err(format!("codegen: {:?} is not a float op", op)),
        }
        self.emit_int_cast(dst, Operand::Reg(RAX), IrType::U8);
        Ok(())
    }

    fn emit_cast(&mut self, from: IrType, to: IrType, dst: Operand, src: Operand) {
        match (from.is_float(), to.is_float()) {
            (false, false) => self.emit_int_cast(dst, src, to),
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
            let big_off = self.buffer().len();
            self.patch_rel32_unchecked(big, big_off);
            self.emit(&[
                0x48, 0x89, 0xc1, 0x48, 0xd1, 0xe9, 0x83, 0xe0, 0x01, 0x48, 0x09, 0xc1,
            ]);
            self.emit(&[prefix, 0x48, 0x0f, 0x2a, 0xc1]);
            self.emit(&[prefix, 0x0f, 0x58, 0xc0]);
            let done_off = self.buffer().len();
            self.patch_rel32_unchecked(done, done_off);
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
            let below_max_off = self.buffer().len();
            self.patch_rel32_unchecked(below_max, below_max_off);
            self.emit_xmm_const(1, F64_TWO_POW_63);
            self.emit(&[0x66, 0x0f, 0x2e, 0xc1]);
            let low_half = self.emit_jcc_placeholder(0x82);
            self.emit(&[0xf2, 0x0f, 0x5c, 0xc1]);
            self.emit(&cvttsd);
            self.emit(&[0x48, 0x0f, 0xba, 0xf8, 0x3f]);
            exits.push(self.emit_jmp_placeholder());
            let low_half_off = self.buffer().len();
            self.patch_rel32_unchecked(low_half, low_half_off);
            self.emit(&cvttsd);
        } else {
            self.emit_xmm_const(1, F64_TWO_POW_63);
            self.emit(&[0x66, 0x0f, 0x2e, 0xc1]);
            let in_range = self.emit_jcc_placeholder(0x82);
            self.emit_mov_rax_imm64(i64::MAX);
            exits.push(self.emit_jmp_placeholder());
            let in_range_off = self.buffer().len();
            self.patch_rel32_unchecked(in_range, in_range_off);
            self.emit(&cvttsd);
        }

        let end = self.buffer().len();
        for pos in exits {
            self.patch_rel32_unchecked(pos, end);
        }
    }
}
