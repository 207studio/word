use crate::{CodegenPe64, RAX, RCX};
use word_ir::{IrBinOp, IrType, IrUnOp};

const TWO_POW_63: f64 = 9_223_372_036_854_775_808.0;
const TWO_POW_64: f64 = 18_446_744_073_709_551_616.0;

impl CodegenPe64 {
    pub(crate) fn emit_binop(&mut self, op: IrBinOp, ty: IrType) -> Result<(), String> {
        if op.is_float() != ty.is_float() {
            return Err(format!(
                "codegen (pe64): BinOp {:?} is invalid on operands of type {:?}",
                op, ty
            ));
        }
        if op.is_float() {
            return self.emit_float_binop(op, ty);
        }
        let unsigned = ty.is_unsigned64();
        match op {
            IrBinOp::Add | IrBinOp::WrappingAdd => self.emit(&[0x48, 0x01, 0xc8]),
            IrBinOp::Sub | IrBinOp::WrappingSub => self.emit(&[0x48, 0x29, 0xc8]),
            IrBinOp::Mul | IrBinOp::WrappingMul => self.emit(&[0x48, 0x0f, 0xaf, 0xc1]),
            IrBinOp::Div | IrBinOp::Mod => {
                if unsigned {
                    self.emit(&[0x31, 0xd2, 0x48, 0xf7, 0xf1]);
                } else {
                    self.emit(&[0x48, 0x99, 0x48, 0xf7, 0xf9]);
                }
                if op == IrBinOp::Mod {
                    self.emit(&[0x48, 0x89, 0xd0]);
                }
            }
            IrBinOp::BitAnd => self.emit(&[0x48, 0x21, 0xc8]),
            IrBinOp::BitOr => self.emit(&[0x48, 0x09, 0xc8]),
            IrBinOp::BitXor => self.emit(&[0x48, 0x31, 0xc8]),
            IrBinOp::Shl => self.emit(&[0x48, 0xd3, 0xe0]),
            IrBinOp::Shr => self.emit(&[0x48, 0xd3, 0xe8]),
            IrBinOp::Eq
            | IrBinOp::Ne
            | IrBinOp::Lt
            | IrBinOp::Le
            | IrBinOp::Gt
            | IrBinOp::Ge => {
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
                self.emit(&[0x48, 0x39, 0xc8, 0x0f, cc, 0xc0, 0x0f, 0xb6, 0xc0]);
            }
            IrBinOp::Min => {
                let cc = if unsigned { 0x47 } else { 0x4f };
                self.emit(&[0x48, 0x39, 0xc8, 0x48, 0x0f, cc, 0xc1]);
            }
            IrBinOp::Max => {
                let cc = if unsigned { 0x42 } else { 0x4c };
                self.emit(&[0x48, 0x39, 0xc8, 0x48, 0x0f, cc, 0xc1]);
            }
            IrBinOp::SatSub => {
                let cc = if unsigned { 0x42 } else { 0x4c };
                self.emit(&[
                    0x48, 0x29, 0xc8, 0xb9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x0f, cc, 0xc1,
                ]);
                if ty == IrType::I64 {
                    self.emit(&[0x71, 0x0c, 0x7c, 0x0a, 0x48, 0xb8]);
                    self.emit(&i64::MAX.to_le_bytes());
                }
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
        Ok(())
    }

    fn emit_float_binop(&mut self, op: IrBinOp, ty: IrType) -> Result<(), String> {
        let single = ty == IrType::F32;
        self.emit(&[0x66, 0x48, 0x0f, 0x6e, 0xc0]);
        self.emit(&[0x66, 0x48, 0x0f, 0x6e, 0xc9]);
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

    pub(crate) fn emit_unop(&mut self, op: IrUnOp, ty: IrType) -> Result<(), String> {
        match op {
            IrUnOp::Neg if !ty.is_float() => self.emit(&[0x48, 0xf7, 0xd8]),
            IrUnOp::Not if !ty.is_float() => {
                self.emit(&[0x48, 0x85, 0xc0, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0]);
            }
            IrUnOp::FNeg if ty == IrType::F64 => self.emit(&[0x48, 0x0f, 0xba, 0xf8, 0x3f]),
            IrUnOp::FNeg if ty == IrType::F32 => self.emit(&[0x0f, 0xba, 0xf8, 0x1f]),
            _ => {
                return Err(format!(
                    "codegen (pe64): UnOp {:?} is invalid on operand of type {:?}",
                    op, ty
                ))
            }
        }
        Ok(())
    }

    pub(crate) fn emit_xmm0_to_rax(&mut self, ty: IrType) {
        if ty == IrType::F32 {
            self.emit(&[0x66, 0x0f, 0x7e, 0xc0]);
        } else {
            self.emit(&[0x66, 0x48, 0x0f, 0x7e, 0xc0]);
        }
    }

    pub(crate) fn emit_canonical(&mut self, ty: IrType) {
        match ty {
            IrType::Bool => self.emit(&[0x83, 0xe0, 0x01]),
            IrType::I8 => self.emit(&[0x48, 0x0f, 0xbe, 0xc0]),
            IrType::U8 => self.emit(&[0x0f, 0xb6, 0xc0]),
            IrType::I16 => self.emit(&[0x48, 0x0f, 0xbf, 0xc0]),
            IrType::U16 => self.emit(&[0x0f, 0xb7, 0xc0]),
            IrType::I32 => self.emit(&[0x48, 0x63, 0xc0]),
            IrType::U32 | IrType::F32 => self.emit(&[0x89, 0xc0]),
            IrType::I64
            | IrType::U64
            | IrType::Usize
            | IrType::F64
            | IrType::Ptr
            | IrType::Unit => {}
        }
    }

    pub(crate) fn emit_cast(&mut self, from: IrType, to: IrType) -> Result<(), String> {
        match (from.is_float(), to.is_float()) {
            (false, false) => self.emit_canonical(to),
            (false, true) => self.emit_int_to_float(from, to),
            (true, true) => {
                if from == to {
                    self.emit_canonical(to);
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
            self.emit(&[0x0f, 0x95, 0xc0, 0x0f, 0x9a, 0xc1, 0x08, 0xc8, 0x0f, 0xb6, 0xc0]);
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
            IrType::I8
            | IrType::I16
            | IrType::I32
            | IrType::U8
            | IrType::U16
            | IrType::U32 => {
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
