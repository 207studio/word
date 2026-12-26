use crate::{rex, CodegenPe64, FnLayout, Location, Reg, RAX, RCX, RDX, RSP};
use word_ir::{IrBinOp, IrType, IrUnOp, ValueId};

const TWO_POW_63: f64 = 9_223_372_036_854_775_808.0;
const TWO_POW_64: f64 = 18_446_744_073_709_551_616.0;

impl CodegenPe64 {
    pub(super) fn emit_alu_imm(&mut self, op: u8, dst: Reg, value: i32) {
        let short = i8::try_from(value).is_ok();
        self.emit(&[
            rex(true, false, false, dst.ext),
            if short { 0x83 } else { 0x81 },
            0xc0 | (op & 0x38) | dst.code,
        ]);
        if short {
            self.emit(&[value as u8]);
        } else {
            self.emit_i32(value);
        }
    }

    fn emit_alu(&mut self, op: u8, dst: Reg, rhs: Location, layout: &FnLayout) {
        match rhs {
            Location::Immediate(value) => self.emit_alu_imm(op, dst, value as i32),
            Location::Reg(id) => self.emit_reg_op(true, &[op], Reg::gpr(id), dst),
            Location::Stack(slot) => {
                self.emit(&[rex(true, dst.ext, false, false), op + 2]);
                self.emit_mem_operand(dst, RSP, layout.spill_disp(slot));
            }
            Location::FReg(_) => unreachable!("empty PE64 FPR pool"),
        }
    }

    fn emit_setcc(&mut self, cc: u8, dst: Reg) {
        self.emit(&[rex(false, false, false, dst.ext), 0x0f, cc, 0xc0 | dst.code]);
        self.emit_reg_op(false, &[0x0f, 0xb6], dst, dst);
    }

    pub(super) fn emit_binop(
        &mut self,
        op: IrBinOp,
        ty: IrType,
        dst: ValueId,
        lhs: ValueId,
        rhs: ValueId,
        layout: &FnLayout,
    ) -> Result<(), String> {
        if op.is_float() != ty.is_float() {
            return Err(format!(
                "codegen (pe64): BinOp {:?} is invalid on operands of type {:?}",
                op, ty
            ));
        }
        let mut left = layout.location(lhs)?;
        let mut right = layout.location(rhs)?;
        if op.is_float() {
            for (idx, loc) in [left, right].into_iter().enumerate() {
                let Location::Stack(slot) = loc else {
                    return Err("codegen (pe64): expected a float spill".to_string());
                };
                self.emit(&[0xf3, 0x0f, 0x7e]);
                self.emit_mem_operand(Reg::gpr(idx as u8), RSP, layout.spill_disp(slot));
            }
            self.emit_float_binop(op, ty)?;
            return self.emit_store_val(dst, RAX, layout);
        }
        if matches!(left, Location::Immediate(_))
            && matches!(
                op,
                IrBinOp::Add
                    | IrBinOp::WrappingAdd
                    | IrBinOp::Mul
                    | IrBinOp::WrappingMul
                    | IrBinOp::BitAnd
                    | IrBinOp::BitOr
                    | IrBinOp::BitXor
                    | IrBinOp::Eq
                    | IrBinOp::Ne
            )
        {
            std::mem::swap(&mut left, &mut right);
        }
        let out = layout.output(dst)?;
        let unsigned = ty.is_unsigned64();
        match op {
            IrBinOp::Add
            | IrBinOp::WrappingAdd
            | IrBinOp::Sub
            | IrBinOp::WrappingSub
            | IrBinOp::BitAnd
            | IrBinOp::BitOr
            | IrBinOp::BitXor => {
                let opcode = match op {
                    IrBinOp::Add | IrBinOp::WrappingAdd => 0x01,
                    IrBinOp::Sub | IrBinOp::WrappingSub => 0x29,
                    IrBinOp::BitAnd => 0x21,
                    IrBinOp::BitOr => 0x09,
                    _ => 0x31,
                };
                self.emit_load_location(out, left, layout);
                self.emit_alu(opcode, out, right, layout);
            }
            IrBinOp::Mul | IrBinOp::WrappingMul => {
                if let Location::Immediate(value) = right {
                    let src = self.emit_operand(left, out, layout);
                    if let Ok(short) = i8::try_from(value) {
                        self.emit_reg_op(true, &[0x6b], out, src);
                        self.emit(&[short as u8]);
                    } else {
                        self.emit_reg_op(true, &[0x69], out, src);
                        self.emit_i32(value as i32);
                    }
                } else {
                    self.emit_load_location(out, left, layout);
                    let src = self.emit_operand(right, RCX, layout);
                    self.emit_reg_op(true, &[0x0f, 0xaf], out, src);
                }
            }
            IrBinOp::Div | IrBinOp::Mod => {
                self.emit_load_location(RAX, left, layout);
                let src = self.emit_operand(right, RCX, layout);
                if unsigned {
                    self.emit(&[0x31, 0xd2]);
                } else {
                    self.emit(&[0x48, 0x99]);
                }
                let group = if unsigned { 0xf0 } else { 0xf8 };
                self.emit(&[rex(true, false, false, src.ext), 0xf7, group | src.code]);
                let result = if op == IrBinOp::Mod { RDX } else { RAX };
                return self.emit_store_val(dst, result, layout);
            }
            IrBinOp::Shl | IrBinOp::Shr => {
                self.emit_load_location(out, left, layout);
                let group = if op == IrBinOp::Shl { 0xe0 } else { 0xe8 };
                let prefix = rex(true, false, false, out.ext);
                if let Location::Immediate(value) = right {
                    self.emit(&[prefix, 0xc1, group | out.code, value as u8]);
                } else {
                    self.emit_load_location(RCX, right, layout);
                    self.emit(&[prefix, 0xd3, group | out.code]);
                }
            }
            IrBinOp::Eq | IrBinOp::Ne | IrBinOp::Lt | IrBinOp::Le | IrBinOp::Gt | IrBinOp::Ge => {
                let cc = match (op, unsigned) {
                    (IrBinOp::Eq, _) => 0x94,
                    (IrBinOp::Ne, _) => 0x95,
                    (IrBinOp::Lt, false) => 0x9c,
                    (IrBinOp::Le, false) => 0x9e,
                    (IrBinOp::Gt, false) => 0x9f,
                    (IrBinOp::Ge, false) => 0x9d,
                    (IrBinOp::Lt, true) => 0x92,
                    (IrBinOp::Le, true) => 0x96,
                    (IrBinOp::Gt, true) => 0x97,
                    _ => 0x93,
                };
                let src = self.emit_operand(left, out, layout);
                self.emit_alu(0x39, src, right, layout);
                self.emit_setcc(cc, out);
            }
            IrBinOp::Min | IrBinOp::Max => {
                let cc = match (op, unsigned) {
                    (IrBinOp::Min, true) => 0x47,
                    (IrBinOp::Min, false) => 0x4f,
                    (_, true) => 0x42,
                    (_, false) => 0x4c,
                };
                self.emit_load_location(out, left, layout);
                let src = self.emit_operand(right, RCX, layout);
                self.emit_reg_op(true, &[0x39], src, out);
                self.emit_reg_op(true, &[0x0f, cc], out, src);
            }
            IrBinOp::SatSub => {
                self.emit_load_location(RAX, left, layout);
                self.emit_load_location(RCX, right, layout);
                let cc = if unsigned { 0x42 } else { 0x4c };
                self.emit(&[
                    0x48, 0x29, 0xc8, 0xb9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x0f, cc, 0xc1,
                ]);
                if ty == IrType::I64 {
                    self.emit(&[0x71, 0x0c, 0x7c, 0x0a, 0x48, 0xb8]);
                    self.emit(&i64::MAX.to_le_bytes());
                }
                return self.emit_store_val(dst, RAX, layout);
            }
            IrBinOp::FAdd
            | IrBinOp::FSub
            | IrBinOp::FMul
            | IrBinOp::FDiv
            | IrBinOp::FEq
            | IrBinOp::FNe
            | IrBinOp::FLt
            | IrBinOp::FLe
            | IrBinOp::FGt
            | IrBinOp::FGe => return Err(format!("codegen (pe64): {:?} is not an integer op", op)),
        }
        self.emit_store_val(dst, out, layout)
    }

    fn emit_float_binop(&mut self, op: IrBinOp, ty: IrType) -> Result<(), String> {
        let single = ty == IrType::F32;
        let arith = match op {
            IrBinOp::FAdd => Some(0x58),
            IrBinOp::FSub => Some(0x5c),
            IrBinOp::FMul => Some(0x59),
            IrBinOp::FDiv => Some(0x5e),
            _ => None,
        };
        if let Some(opcode) = arith {
            let prefix = if single { 0xf3 } else { 0xf2 };
            self.emit(&[prefix, 0x0f, opcode, 0xc1]);
            self.emit_xmm0_to_rax(ty);
            return Ok(());
        }
        let swapped = matches!(op, IrBinOp::FLt | IrBinOp::FLe);
        let modrm = if swapped { 0xc8 } else { 0xc1 };
        if single {
            self.emit(&[0x0f, 0x2e, modrm]);
        } else {
            self.emit(&[0x66, 0x0f, 0x2e, modrm]);
        }
        match op {
            IrBinOp::FEq => self.emit(&[0x0f, 0x94, 0xc0, 0x0f, 0x9b, 0xc1, 0x20, 0xc8]),
            IrBinOp::FNe => self.emit(&[0x0f, 0x95, 0xc0, 0x0f, 0x9a, 0xc1, 0x08, 0xc8]),
            IrBinOp::FLt | IrBinOp::FGt => self.emit(&[0x0f, 0x97, 0xc0]),
            IrBinOp::FLe | IrBinOp::FGe => self.emit(&[0x0f, 0x93, 0xc0]),
            _ => return Err(format!("codegen (pe64): {:?} is not a float op", op)),
        }
        self.emit(&[0x0f, 0xb6, 0xc0]);
        Ok(())
    }

    pub(super) fn emit_unop(
        &mut self,
        op: IrUnOp,
        ty: IrType,
        dst: ValueId,
        val: ValueId,
        layout: &FnLayout,
    ) -> Result<(), String> {
        let out = layout.output(dst)?;
        match op {
            IrUnOp::Neg if !ty.is_float() => {
                self.emit_load_val(out, val, layout)?;
                self.emit(&[rex(true, false, false, out.ext), 0xf7, 0xd8 | out.code]);
            }
            IrUnOp::Not if !ty.is_float() => {
                let src = self.emit_input(val, out, layout)?;
                self.emit_reg_op(true, &[0x85], src, src);
                self.emit_setcc(0x94, out);
            }
            IrUnOp::FNeg if ty.is_float() => {
                self.emit_load_val(RAX, val, layout)?;
                if ty == IrType::F64 {
                    self.emit(&[0x48, 0x0f, 0xba, 0xf8, 0x3f]);
                } else {
                    self.emit(&[0x0f, 0xba, 0xf8, 0x1f]);
                }
            }
            _ => {
                return Err(format!(
                    "codegen (pe64): UnOp {:?} is invalid on operand of type {:?}",
                    op, ty
                ))
            }
        }
        self.emit_store_val(dst, out, layout)
    }

    pub(crate) fn emit_xmm0_to_rax(&mut self, ty: IrType) {
        if ty == IrType::F32 {
            self.emit(&[0x66, 0x0f, 0x7e, 0xc0]);
        } else {
            self.emit(&[0x66, 0x48, 0x0f, 0x7e, 0xc0]);
        }
    }

    pub(super) fn emit_int_cast(
        &mut self,
        dst: ValueId,
        val: ValueId,
        ty: IrType,
        layout: &FnLayout,
    ) -> Result<(), String> {
        let out = layout.output(dst)?;
        let src = self.emit_input(val, out, layout)?;
        self.emit_canonical(out, src, ty);
        self.emit_store_val(dst, out, layout)
    }

    pub(super) fn emit_canonical(&mut self, dst: Reg, src: Reg, ty: IrType) {
        match ty {
            IrType::Bool => {
                self.emit_mov_reg_reg(dst, src);
                self.emit_alu_imm(0x21, dst, 1);
            }
            IrType::I8 => self.emit_reg_op(true, &[0x0f, 0xbe], dst, src),
            IrType::U8 => self.emit_reg_op(false, &[0x0f, 0xb6], dst, src),
            IrType::I16 => self.emit_reg_op(true, &[0x0f, 0xbf], dst, src),
            IrType::U16 => self.emit_reg_op(false, &[0x0f, 0xb7], dst, src),
            IrType::I32 => self.emit_reg_op(true, &[0x63], dst, src),
            IrType::U32 | IrType::F32 => self.emit_reg_op(false, &[0x8b], dst, src),
            _ => self.emit_mov_reg_reg(dst, src),
        }
    }

    pub(super) fn emit_float_cast(&mut self, from: IrType, to: IrType) -> Result<(), String> {
        match (from.is_float(), to.is_float()) {
            (false, false) => unreachable!("integer cast"),
            (false, true) => self.emit_int_to_float(from, to),
            (true, true) => {
                if from == to {
                    self.emit_canonical(RAX, RAX, to);
                } else {
                    self.emit(&[0x66, 0x48, 0x0f, 0x6e, 0xc0]);
                    let prefix = if from == IrType::F64 { 0xf2 } else { 0xf3 };
                    self.emit(&[prefix, 0x0f, 0x5a, 0xc0]);
                    self.emit_xmm0_to_rax(to);
                }
            }
            (true, false) => return self.emit_float_to_int(from, to),
        }
        Ok(())
    }

    fn emit_int_to_float(&mut self, from: IrType, to: IrType) {
        let prefix = if to == IrType::F32 { 0xf3 } else { 0xf2 };
        let convert_rax = [prefix, 0x48, 0x0f, 0x2a, 0xc0];
        if from.is_unsigned64() {
            self.emit(&[0x48, 0x85, 0xc0]);
            let big = self.emit_jcc_placeholder(0x88);
            self.emit(&convert_rax);
            let done = self.emit_jmp_placeholder();
            let big_off = self.code.len();
            self.patch_rel32_unchecked(big, big_off);
            self.emit_mov_reg_reg(RCX, RAX);
            self.emit(&[0x48, 0xd1, 0xe9]);
            self.emit(&[0x83, 0xe0, 0x01]);
            self.emit(&[0x48, 0x09, 0xc1]);
            self.emit(&[prefix, 0x48, 0x0f, 0x2a, 0xc1]);
            self.emit(&[prefix, 0x0f, 0x58, 0xc0]);
            let done_off = self.code.len();
            self.patch_rel32_unchecked(done, done_off);
        } else {
            self.emit(&convert_rax);
        }
        self.emit_xmm0_to_rax(to);
    }

    fn emit_load_xmm1_const(&mut self, v: f64) {
        self.emit(&[0x48, 0xb8]);
        self.emit(&v.to_bits().to_le_bytes());
        self.emit(&[0x66, 0x48, 0x0f, 0x6e, 0xc8]);
    }

    fn emit_float_to_int(&mut self, from: IrType, to: IrType) -> Result<(), String> {
        const CVTTSD2SI_RAX: [u8; 5] = [0xf2, 0x48, 0x0f, 0x2c, 0xc0];
        const UCOMISD_XMM0_XMM1: [u8; 4] = [0x66, 0x0f, 0x2e, 0xc1];

        self.emit(&[0x66, 0x48, 0x0f, 0x6e, 0xc0]);
        if from == IrType::F32 {
            self.emit(&[0xf3, 0x0f, 0x5a, 0xc0]);
        }
        if to == IrType::Bool {
            self.emit(&[0x66, 0x0f, 0x57, 0xc9]);
            self.emit(&UCOMISD_XMM0_XMM1);
            self.emit(&[
                0x0f, 0x95, 0xc0, 0x0f, 0x9a, 0xc1, 0x08, 0xc8, 0x0f, 0xb6, 0xc0,
            ]);
            return Ok(());
        }

        let mut to_end = Vec::new();
        self.emit(&[0x31, 0xc0]);
        self.emit(&[0x66, 0x0f, 0x2e, 0xc0]);
        to_end.push(self.emit_jcc_placeholder(0x8a));

        match to {
            IrType::I64 | IrType::Unit => {
                self.emit_load_xmm1_const(TWO_POW_63);
                self.emit(&UCOMISD_XMM0_XMM1);
                let in_range = self.emit_jcc_placeholder(0x82);
                self.emit_mov_rax_imm64(i64::MAX);
                to_end.push(self.emit_jmp_placeholder());
                let off = self.code.len();
                self.patch_rel32(in_range, off)?;
                self.emit(&CVTTSD2SI_RAX);
            }
            IrType::U64 | IrType::Usize | IrType::Ptr => {
                self.emit(&[0x66, 0x0f, 0x57, 0xc9]);
                self.emit(&UCOMISD_XMM0_XMM1);
                to_end.push(self.emit_jcc_placeholder(0x86));
                self.emit_load_xmm1_const(TWO_POW_64);
                self.emit(&UCOMISD_XMM0_XMM1);
                let below_max = self.emit_jcc_placeholder(0x82);
                self.emit_mov_rax_imm64(-1);
                to_end.push(self.emit_jmp_placeholder());
                let off = self.code.len();
                self.patch_rel32(below_max, off)?;
                self.emit_load_xmm1_const(TWO_POW_63);
                self.emit(&UCOMISD_XMM0_XMM1);
                let small = self.emit_jcc_placeholder(0x82);
                self.emit(&[0xf2, 0x0f, 0x5c, 0xc1]);
                self.emit(&CVTTSD2SI_RAX);
                self.emit(&[0x48, 0x0f, 0xba, 0xf8, 0x3f]);
                to_end.push(self.emit_jmp_placeholder());
                let off = self.code.len();
                self.patch_rel32(small, off)?;
                self.emit(&CVTTSD2SI_RAX);
            }
            IrType::I8 | IrType::I16 | IrType::I32 | IrType::U8 | IrType::U16 | IrType::U32 => {
                let bits = to.bits() as i32;
                let (lo, hi) = if to.is_signed() {
                    (-(2f64.powi(bits - 1)), 2f64.powi(bits - 1) - 1.0)
                } else {
                    (0.0, 2f64.powi(bits) - 1.0)
                };
                self.emit_load_xmm1_const(lo);
                self.emit(&[0xf2, 0x0f, 0x5f, 0xc1]);
                self.emit_load_xmm1_const(hi);
                self.emit(&[0xf2, 0x0f, 0x5d, 0xc1]);
                self.emit(&CVTTSD2SI_RAX);
            }
            IrType::Bool | IrType::F32 | IrType::F64 => {
                return Err(format!(
                    "codegen (pe64): unsupported cast {:?} -> {:?}",
                    from, to
                ))
            }
        }

        let end = self.code.len();
        for patch in to_end {
            self.patch_rel32(patch, end)?;
        }
        Ok(())
    }
}
