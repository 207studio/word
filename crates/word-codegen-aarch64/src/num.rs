use word_ir::{IrBinOp, IrType, IrUnOp, MemWidth};

use crate::*;

pub(crate) const FT0: u32 = 16;
pub(crate) const FT1: u32 = 17;

fn mem_opcodes(width: MemWidth) -> (u32, u32) {
    match width {
        MemWidth::I8 => (0x3980_0000, 0x3900_0000),
        MemWidth::U8 => (0x3940_0000, 0x3900_0000),
        MemWidth::I16 => (0x7980_0000, 0x7900_0000),
        MemWidth::U16 => (0x7940_0000, 0x7900_0000),
        MemWidth::I32 => (0xB980_0000, 0xB900_0000),
        MemWidth::U32 | MemWidth::F32 => (0xB940_0000, 0xB900_0000),
        MemWidth::I64 | MemWidth::U64 | MemWidth::F64 => (0xF940_0000, 0xF900_0000),
    }
}

pub(crate) fn enc_mem(load: bool, width: MemWidth, rt: u32, rn: u32, disp: i32) -> Option<u32> {
    let (ldr, str_) = mem_opcodes(width);
    let base = if load { ldr } else { str_ };
    let size = width.bytes() as i32;
    let regs = ((rn & 31) << 5) | (rt & 31);
    if disp >= 0 && disp % size == 0 && disp / size <= 4095 {
        Some(base | (((disp / size) as u32) << 10) | regs)
    } else if (-256..=255).contains(&disp) {
        Some((base & !0x0100_0000) | (((disp as u32) & 0x1FF) << 12) | regs)
    } else {
        None
    }
}

fn ftype(ty: IrType) -> u32 {
    if ty == IrType::F64 {
        1 << 22
    } else {
        0
    }
}

pub(crate) fn enc_fmov_from_gpr(fd: u32, rn: u32, ty: IrType) -> u32 {
    let base = if ty == IrType::F64 { 0x9E67_0000 } else { 0x1E27_0000 };
    base | ((rn & 31) << 5) | (fd & 31)
}

pub(crate) fn enc_fmov_to_gpr(rd: u32, fn_: u32, ty: IrType) -> u32 {
    let base = if ty == IrType::F64 { 0x9E66_0000 } else { 0x1E26_0000 };
    base | ((fn_ & 31) << 5) | (rd & 31)
}

fn enc_fbin(base: u32, ty: IrType, fd: u32, fn_: u32, fm: u32) -> u32 {
    base | ftype(ty) | ((fm & 31) << 16) | ((fn_ & 31) << 5) | (fd & 31)
}

fn enc_fcmp(ty: IrType, fn_: u32, fm: u32) -> u32 {
    0x1E20_2000 | ftype(ty) | ((fm & 31) << 16) | ((fn_ & 31) << 5)
}

fn enc_int_to_float(unsigned: bool, to: IrType, fd: u32, rn: u32) -> u32 {
    let base = if unsigned { 0x9E23_0000 } else { 0x9E22_0000 };
    base | ftype(to) | ((rn & 31) << 5) | (fd & 31)
}

fn enc_float_to_int(unsigned: bool, wide: bool, from: IrType, rd: u32, fn_: u32) -> u32 {
    let base: u32 = if unsigned { 0x1E39_0000 } else { 0x1E38_0000 };
    let sf = if wide { 1 << 31 } else { 0 };
    base | sf | ftype(from) | ((fn_ & 31) << 5) | (rd & 31)
}

fn enc_fcvt(to: IrType, fd: u32, fn_: u32) -> u32 {
    let base = if to == IrType::F64 { 0x1E22_C000 } else { 0x1E62_4000 };
    base | ((fn_ & 31) << 5) | (fd & 31)
}

fn enc_sxt(bits: u32, rd: u32, rn: u32) -> u32 {
    0x9340_0000 | ((bits - 1) << 10) | ((rn & 31) << 5) | (rd & 31)
}

fn enc_uxth(rd: u32, rn: u32) -> u32 {
    0x5300_3C00 | ((rn & 31) << 5) | (rd & 31)
}

fn enc_mov_w(rd: u32, rm: u32) -> u32 {
    0x2A00_03E0 | ((rm & 31) << 16) | (rd & 31)
}

impl CodegenAArch64 {
    pub(crate) fn emit_canonical(&mut self, reg: u32, ty: IrType) {
        match ty {
            IrType::Bool => {
                self.emit_u32(enc_and_u8(reg, reg));
                self.emit_u32(enc_cmp_imm(reg, 0));
                self.emit_u32(enc_cset(reg, COND_NE));
            }
            IrType::I8 => self.emit_u32(enc_sxt(8, reg, reg)),
            IrType::I16 => self.emit_u32(enc_sxt(16, reg, reg)),
            IrType::I32 => self.emit_u32(enc_sxt(32, reg, reg)),
            IrType::U8 => self.emit_u32(enc_and_u8(reg, reg)),
            IrType::U16 => self.emit_u32(enc_uxth(reg, reg)),
            IrType::U32 | IrType::F32 => self.emit_u32(enc_mov_w(reg, reg)),
            IrType::I64
            | IrType::U64
            | IrType::Usize
            | IrType::F64
            | IrType::Ptr
            | IrType::Unit => {}
        }
    }

    fn emit_clamp(&mut self, reg: u32, bound: i64, cond: u32) {
        self.emit_mov_imm64(X10, bound as u64);
        self.emit_u32(enc_cmp_reg(reg, X10));
        self.emit_u32(enc_csel(reg, X10, reg, cond));
    }

    pub(crate) fn emit_cast(&mut self, reg: u32, from: IrType, to: IrType) -> Result<(), String> {
        let unit = from == IrType::Unit || to == IrType::Unit;
        if unit || (to == IrType::Bool && from != IrType::Bool) {
            return Err(format!(
                "codegen (aarch64): invalid cast {:?} -> {:?}",
                from, to
            ));
        }
        if !from.is_float() {
            if to.is_float() {
                self.emit_u32(enc_int_to_float(from.is_unsigned64(), to, FT0, reg));
                self.emit_u32(enc_fmov_to_gpr(reg, FT0, to));
            } else {
                self.emit_canonical(reg, to);
            }
            return Ok(());
        }
        if to == from {
            self.emit_canonical(reg, to);
            return Ok(());
        }
        self.emit_u32(enc_fmov_from_gpr(FT0, reg, from));
        match to {
            IrType::F32 | IrType::F64 => {
                self.emit_u32(enc_fcvt(to, FT0, FT0));
                self.emit_u32(enc_fmov_to_gpr(reg, FT0, to));
            }
            IrType::I64 | IrType::Unit | IrType::Bool => {
                self.emit_u32(enc_float_to_int(false, true, from, reg, FT0))
            }
            IrType::U64 | IrType::Usize | IrType::Ptr => {
                self.emit_u32(enc_float_to_int(true, true, from, reg, FT0))
            }
            IrType::I32 => {
                self.emit_u32(enc_float_to_int(false, false, from, reg, FT0));
                self.emit_canonical(reg, IrType::I32);
            }
            IrType::U32 => self.emit_u32(enc_float_to_int(true, false, from, reg, FT0)),
            IrType::I8 | IrType::I16 => {
                self.emit_u32(enc_float_to_int(false, false, from, reg, FT0));
                self.emit_canonical(reg, IrType::I32);
                let max = (1i64 << (to.bits() - 1)) - 1;
                self.emit_clamp(reg, max, COND_GT);
                self.emit_clamp(reg, -max - 1, COND_LT);
            }
            IrType::U8 | IrType::U16 => {
                self.emit_u32(enc_float_to_int(true, false, from, reg, FT0));
                self.emit_clamp(reg, (1i64 << to.bits()) - 1, COND_HI);
            }
        }
        Ok(())
    }

    pub(crate) fn emit_unop(&mut self, op: IrUnOp, ty: IrType, reg: u32) -> Result<(), String> {
        match op {
            IrUnOp::Neg if !ty.is_float() => self.emit_u32(enc_sub_reg(reg, XZR, reg)),
            IrUnOp::Not if !ty.is_float() => {
                self.emit_u32(enc_cmp_imm(reg, 0));
                self.emit_u32(enc_cset(reg, COND_EQ));
            }
            IrUnOp::FNeg if ty == IrType::F64 => {
                self.emit_u32(0xD241_0000 | ((reg & 31) << 5) | (reg & 31))
            }
            IrUnOp::FNeg if ty == IrType::F32 => {
                self.emit_u32(0x5201_0000 | ((reg & 31) << 5) | (reg & 31))
            }
            _ => {
                return Err(format!(
                    "codegen (aarch64): unary {:?} is not defined on {:?}",
                    op, ty
                ))
            }
        }
        Ok(())
    }

    fn emit_float_binop(&mut self, op: IrBinOp, ty: IrType, dst: u32, lhs: u32, rhs: u32) {
        self.emit_u32(enc_fmov_from_gpr(FT0, lhs, ty));
        self.emit_u32(enc_fmov_from_gpr(FT1, rhs, ty));
        let (arith, cond) = match op {
            IrBinOp::FAdd => (Some(0x1E20_2800), 0),
            IrBinOp::FSub => (Some(0x1E20_3800), 0),
            IrBinOp::FMul => (Some(0x1E20_0800), 0),
            IrBinOp::FDiv => (Some(0x1E20_1800), 0),
            IrBinOp::FEq => (None, COND_EQ),
            IrBinOp::FNe => (None, COND_NE),
            IrBinOp::FLt => (None, COND_MI),
            IrBinOp::FLe => (None, COND_LS),
            IrBinOp::FGt => (None, COND_GT),
            _ => (None, COND_GE),
        };
        match arith {
            Some(base) => {
                self.emit_u32(enc_fbin(base, ty, FT0, FT0, FT1));
                self.emit_u32(enc_fmov_to_gpr(dst, FT0, ty));
            }
            None => {
                self.emit_u32(enc_fcmp(ty, FT0, FT1));
                self.emit_u32(enc_cset(dst, cond));
            }
        }
    }

    pub(crate) fn emit_ir_binop(
        &mut self,
        op: IrBinOp,
        ty: IrType,
        dst: u32,
        lhs: u32,
        rhs: u32,
    ) -> Result<(), String> {
        if op.is_float() != ty.is_float() {
            return Err(format!(
                "codegen (aarch64): binary {:?} is not defined on {:?}",
                op, ty
            ));
        }
        if op.is_float() {
            self.emit_float_binop(op, ty, dst, lhs, rhs);
            return Ok(());
        }
        let u = ty.is_unsigned64();
        let pick = |signed: u32, unsigned: u32| if u { unsigned } else { signed };
        match op {
            IrBinOp::Add | IrBinOp::WrappingAdd => self.emit_u32(enc_add_reg(dst, lhs, rhs)),
            IrBinOp::Sub | IrBinOp::WrappingSub => self.emit_u32(enc_sub_reg(dst, lhs, rhs)),
            IrBinOp::Mul | IrBinOp::WrappingMul => self.emit_u32(enc_mul(dst, lhs, rhs)),
            IrBinOp::Div if u => self.emit_u32(enc_udiv(dst, lhs, rhs)),
            IrBinOp::Div => self.emit_u32(enc_sdiv(dst, lhs, rhs)),
            IrBinOp::Mod => {
                if u {
                    self.emit_u32(enc_udiv(X11, lhs, rhs));
                } else {
                    self.emit_u32(enc_sdiv(X11, lhs, rhs));
                }
                self.emit_u32(enc_msub(dst, X11, rhs, lhs));
            }
            IrBinOp::BitAnd => self.emit_u32(enc_and(dst, lhs, rhs)),
            IrBinOp::BitOr => self.emit_u32(enc_orr(dst, lhs, rhs)),
            IrBinOp::BitXor => self.emit_u32(enc_eor(dst, lhs, rhs)),
            IrBinOp::Shl => self.emit_u32(enc_lslv(dst, lhs, rhs)),
            IrBinOp::Shr => self.emit_u32(enc_lsrv(dst, lhs, rhs)),
            IrBinOp::Eq | IrBinOp::Ne | IrBinOp::Lt | IrBinOp::Le | IrBinOp::Gt | IrBinOp::Ge => {
                let cond = match op {
                    IrBinOp::Eq => COND_EQ,
                    IrBinOp::Ne => COND_NE,
                    IrBinOp::Lt => pick(COND_LT, COND_CC),
                    IrBinOp::Le => pick(COND_LE, COND_LS),
                    IrBinOp::Gt => pick(COND_GT, COND_HI),
                    _ => pick(COND_GE, COND_CS),
                };
                self.emit_u32(enc_cmp_reg(lhs, rhs));
                self.emit_u32(enc_cset(dst, cond));
            }
            IrBinOp::Min => {
                self.emit_u32(enc_cmp_reg(lhs, rhs));
                self.emit_u32(enc_csel(dst, lhs, rhs, pick(COND_LE, COND_LS)));
            }
            IrBinOp::Max => {
                self.emit_u32(enc_cmp_reg(lhs, rhs));
                self.emit_u32(enc_csel(dst, lhs, rhs, pick(COND_GE, COND_CS)));
            }
            IrBinOp::SatSub if u => {
                self.emit_u32(enc_subs_reg(X11, lhs, rhs));
                self.emit_u32(enc_csel(dst, X11, XZR, COND_HI));
            }
            IrBinOp::SatSub => {
                self.emit_u32(enc_subs_reg(X11, lhs, rhs));
                self.emit_mov_imm64(X12, i64::MAX as u64);
                self.emit_u32(enc_csel(X11, X12, X11, COND_VS));
                self.emit_u32(enc_csel(dst, X11, XZR, COND_GT));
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
            | IrBinOp::FGe => {
                return Err(format!("codegen (aarch64): unhandled float op {:?}", op))
            }
        }
        Ok(())
    }
}
