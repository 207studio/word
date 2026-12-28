use word_ir::{canonical_int, IrBinOp, IrType, MemWidth};

use super::{load_encoding, rex, Encode, Operand, Reg, R10, R11, RAX, RCX, RDX};

#[derive(Clone, Copy)]
pub(crate) enum Alu {
    Add = 0,
    Or = 1,
    And = 4,
    Sub = 5,
    Xor = 6,
    Cmp = 7,
}

pub(crate) fn condition(op: IrBinOp, unsigned: bool) -> Option<u8> {
    use IrBinOp::*;
    Some(match (op, unsigned) {
        (Eq, _) => 0x04,
        (Ne, _) => 0x05,
        (Lt, false) => 0x0c,
        (Le, false) => 0x0e,
        (Gt, false) => 0x0f,
        (Ge, false) => 0x0d,
        (Lt, true) => 0x02,
        (Le, true) => 0x06,
        (Gt, true) => 0x07,
        (Ge, true) => 0x03,
        _ => return None,
    })
}

pub(crate) trait Integer: Encode {
    const REG_DST_IN_RM: bool = false;
    const BRANCHLESS_SAT_SUB: bool = true;

    fn emit_call_table(&mut self, index: Operand, count: usize) -> Result<usize, String> {
        let count = i32::try_from(count).map_err(|_| "call table too large")?;
        self.emit_read(R10, index);
        self.emit_alu(Alu::Cmp, R10, Operand::Imm(count));
        self.emit(&[0x72, 2, 0x0f, 0x0b]);
        let site = self.emit_lea_rip(R11);
        self.emit_value_load(Operand::Reg(R10), R11, Some((R10, 2)), 0, MemWidth::I32);
        self.emit_alu(Alu::Add, R11, Operand::Reg(R10));
        self.emit_group(0xff, 2, R11);
        Ok(site)
    }

    fn emit_cmp(&mut self, lhs: Operand, rhs: Operand) {
        let left = self.input_reg(lhs, R10);
        self.emit_alu(Alu::Cmp, left, rhs);
    }

    fn emit_cmov(&mut self, dst: Reg, src: Operand, cc: u8) {
        self.emit_rm(true, &[0x0f, 0x40 | cc], dst, src);
    }

    fn emit_alu(&mut self, op: Alu, dst: Reg, rhs: Operand) {
        let digit = op as u8;
        match rhs {
            Operand::Imm(v) if i8::try_from(v).is_ok() => {
                self.emit_group(0x83, digit, dst);
                self.emit(&[v as u8]);
            }
            Operand::Imm(v) => {
                self.emit_group(0x81, digit, dst);
                self.emit_i32(v);
            }
            Operand::Reg(reg) if Self::REG_DST_IN_RM => {
                self.emit_reg_op(true, &[0x01 | (digit << 3)], reg, dst)
            }
            _ => self.emit_rm(true, &[0x03 | (digit << 3)], dst, rhs),
        }
    }

    fn emit_int_cast(&mut self, dst: Operand, src: Operand, ty: IrType) {
        if ty.bits() == 64 {
            self.emit_copy(dst, src);
            return;
        }
        let out = dst.output();
        if let Operand::Imm(v) = src {
            self.emit_mov_reg_imm64(out, canonical_int(i64::from(v), ty));
        } else if ty == IrType::Bool {
            self.emit_read(out, src);
            self.emit_alu(Alu::And, out, Operand::Imm(1));
        } else {
            let width = match ty {
                IrType::I8 => MemWidth::I8,
                IrType::I16 => MemWidth::I16,
                IrType::I32 => MemWidth::I32,
                IrType::U8 => MemWidth::U8,
                IrType::U16 => MemWidth::U16,
                IrType::U32 => MemWidth::U32,
                _ => unreachable!("expected narrow integer type"),
            };
            self.emit_rm(ty.is_signed(), load_encoding(width).1, out, src);
        }
        self.emit_write(dst, out);
    }

    fn emit_test(&mut self, src: Operand) {
        let reg = self.input_reg(src, R10);
        self.emit_rm(true, &[0x85], reg, Operand::Reg(reg));
    }

    fn emit_setcc(&mut self, dst: Reg, cc: u8) {
        if dst.ext || dst.code >= 4 {
            self.emit(&[rex(false, false, false, dst.ext)]);
        }
        self.emit(&[0x0f, cc, 0xc0 | dst.code]);
        self.emit_rm(false, &[0x0f, 0xb6], dst, Operand::Reg(dst));
    }

    fn emit_mul(&mut self, out: Reg, lhs: Operand, rhs: Operand) {
        if let Operand::Imm(v) = rhs {
            let src = if matches!(lhs, Operand::Imm(_)) {
                self.emit_read(out, lhs);
                Operand::Reg(out)
            } else {
                lhs
            };
            if i8::try_from(v).is_ok() {
                self.emit_rm(true, &[0x6b], out, src);
                self.emit(&[v as u8]);
            } else {
                self.emit_rm(true, &[0x69], out, src);
                self.emit_i32(v);
            }
        } else {
            self.emit_read(out, lhs);
            self.emit_rm(true, &[0x0f, 0xaf], out, rhs);
        }
    }

    fn emit_sat_sub(&mut self, dst: Operand, lhs: Operand, rhs: Operand, unsigned: bool) {
        let out = if Self::BRANCHLESS_SAT_SUB {
            dst.output()
        } else {
            RAX
        };
        self.emit_read(out, lhs);
        let below = condition(IrBinOp::Lt, unsigned).unwrap();
        if Self::BRANCHLESS_SAT_SUB {
            self.emit_mov_reg_imm64(R10, 0);
            self.emit_alu(Alu::Sub, out, rhs);
            if !unsigned {
                self.emit_mov_reg_imm64(R11, i64::MAX);
                self.emit_cmov(out, Operand::Reg(R11), 0);
            }
            self.emit_cmov(out, Operand::Reg(R10), below);
        } else {
            self.emit_read(RCX, rhs);
            self.emit_alu(Alu::Sub, out, Operand::Reg(RCX));
            self.emit_mov_imm32(RCX, 0);
            self.emit_cmov(out, Operand::Reg(RCX), below);
            if !unsigned {
                self.emit(&[0x71, 0x0c, 0x7c, 0x0a]);
                self.emit_mov_rax_imm64(i64::MAX);
            }
        }
        self.emit_write(dst, out);
    }

    fn emit_int_binop(
        &mut self,
        op: IrBinOp,
        unsigned: bool,
        dst: Operand,
        mut lhs: Operand,
        mut rhs: Operand,
    ) -> Result<(), String> {
        use IrBinOp::*;
        let out = dst.output();
        if matches!(lhs, Operand::Imm(_))
            && matches!(
                op,
                Add | WrappingAdd | Mul | WrappingMul | BitAnd | BitOr | BitXor | Eq | Ne
            )
        {
            std::mem::swap(&mut lhs, &mut rhs);
        }
        match op {
            Eq | Ne | Lt | Le | Gt | Ge => {
                let cc = condition(op, unsigned).unwrap();
                self.emit_cmp(lhs, rhs);
                self.emit_setcc(out, 0x90 | cc);
            }
            Div | Mod => {
                self.emit_read(RAX, lhs);
                let divisor = self.input_reg(rhs, RCX);
                if unsigned {
                    self.emit(&[0x31, 0xd2]);
                    self.emit_group(0xf7, 6, divisor);
                } else {
                    self.emit(&[0x48, 0x99]);
                    self.emit_group(0xf7, 7, divisor);
                }
                self.emit_write(dst, if op == Div { RAX } else { RDX });
                return Ok(());
            }
            Mul | WrappingMul => self.emit_mul(out, lhs, rhs),
            Shl | Shr => {
                self.emit_read(out, lhs);
                let digit = if op == Shl {
                    4
                } else if unsigned {
                    5
                } else {
                    7
                };
                if let Operand::Imm(v) = rhs {
                    self.emit_group(0xc1, digit, out);
                    self.emit(&[v as u8]);
                } else {
                    self.emit_read(RCX, rhs);
                    self.emit_group(0xd3, digit, out);
                }
            }
            Min | Max => {
                self.emit_read(out, lhs);
                let right = self.input_reg(rhs, R10);
                self.emit_alu(Alu::Cmp, out, Operand::Reg(right));
                let cmov = condition(if op == Min { Gt } else { Lt }, unsigned).unwrap();
                self.emit_cmov(out, Operand::Reg(right), cmov);
            }
            SatSub => {
                self.emit_sat_sub(dst, lhs, rhs, unsigned);
                return Ok(());
            }
            Add | WrappingAdd | Sub | WrappingSub | BitAnd | BitOr | BitXor => {
                let alu = match op {
                    Add | WrappingAdd => Alu::Add,
                    Sub | WrappingSub => Alu::Sub,
                    BitAnd => Alu::And,
                    BitOr => Alu::Or,
                    BitXor => Alu::Xor,
                    _ => unreachable!(),
                };
                if let (Alu::Add, Operand::Reg(base), Operand::Imm(disp)) = (alu, lhs, rhs) {
                    self.emit_lea_reg_disp(out, base, disp);
                } else {
                    self.emit_read(out, lhs);
                    self.emit_alu(alu, out, rhs);
                }
            }
            _ => return Err(format!("codegen: {:?} is not an integer op", op)),
        }
        self.emit_write(dst, out);
        Ok(())
    }
}
