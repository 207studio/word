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
        MemWidth::U32 => (0xB940_0000, 0xB900_0000),
        MemWidth::F32 => (0xBD40_0000, 0xBD00_0000),
        MemWidth::F64 => (0xFD40_0000, 0xFD00_0000),
        MemWidth::I64 | MemWidth::U64 => (0xF940_0000, 0xF900_0000),
    }
}

pub(crate) fn enc_indexed_load(width: MemWidth, rt: u32, rn: u32, rm: u32, scaled: bool) -> u32 {
    let op = mem_opcodes(width).0 & !0x0100_0000;
    op | 0x0020_6800 | (u32::from(scaled) << 12) | (rm << 16) | (rn << 5) | rt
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
    let base = if ty == IrType::F64 {
        0x9E67_0000
    } else {
        0x1E27_0000
    };
    base | ((rn & 31) << 5) | (fd & 31)
}

pub(crate) fn enc_fmov_to_gpr(rd: u32, fn_: u32, ty: IrType) -> u32 {
    let base = if ty == IrType::F64 {
        0x9E66_0000
    } else {
        0x1E26_0000
    };
    base | ((fn_ & 31) << 5) | (rd & 31)
}

pub(crate) fn enc_fmov(fd: u32, src: u32, ty: IrType) -> u32 {
    0x1E20_4000 | ftype(ty) | ((src & 31) << 5) | (fd & 31)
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
    let base = if to == IrType::F64 {
        0x1E22_C000
    } else {
        0x1E62_4000
    };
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
        self.emit_canonical_from(reg, reg, ty);
    }

    pub(super) fn emit_canonical_from(&mut self, reg: u32, src: u32, ty: IrType) {
        match ty {
            IrType::Bool => {
                self.emit_u32(enc_and_u8(reg, src));
                self.emit_u32(enc_cmp_imm(reg, 0));
                self.emit_u32(enc_cset(reg, COND_NE));
            }
            IrType::I8 | IrType::I16 | IrType::I32 => self.emit_u32(enc_sxt(ty.bits(), reg, src)),
            IrType::U8 => self.emit_u32(enc_and_u8(reg, src)),
            IrType::U16 => self.emit_u32(enc_uxth(reg, src)),
            IrType::U32 | IrType::F32 => self.emit_u32(enc_mov_w(reg, src)),
            _ if reg != src => self.emit_u32(enc_mov_reg(reg, src)),
            _ => {}
        }
    }

    fn emit_clamp(&mut self, reg: u32, bound: i64, cond: u32) {
        self.emit_mov_imm64(X10, bound as u64);
        self.emit_u32(enc_cmp_reg(reg, X10));
        self.emit_u32(enc_csel(reg, X10, reg, cond));
    }

    pub(crate) fn emit_cast(
        &mut self,
        reg: u32,
        src: u32,
        from: IrType,
        to: IrType,
    ) -> Result<(), String> {
        let unit = from == IrType::Unit || to == IrType::Unit;
        if unit || (to == IrType::Bool && from != IrType::Bool) {
            return Err(format!(
                "codegen (aarch64): invalid cast {:?} -> {:?}",
                from, to
            ));
        }
        if !from.is_float() {
            if to.is_float() {
                self.emit_u32(enc_int_to_float(from.is_unsigned64(), to, reg, src));
            } else {
                self.emit_canonical_from(reg, src, to);
            }
            return Ok(());
        }
        match to {
            IrType::F32 | IrType::F64 if to == from => self.emit_u32(enc_fmov(reg, src, to)),
            IrType::F32 | IrType::F64 => self.emit_u32(enc_fcvt(to, reg, src)),
            IrType::I64 | IrType::Unit | IrType::Bool => {
                self.emit_u32(enc_float_to_int(false, true, from, reg, src))
            }
            IrType::U64 | IrType::Usize | IrType::Ptr => {
                self.emit_u32(enc_float_to_int(true, true, from, reg, src))
            }
            IrType::I32 => {
                self.emit_u32(enc_float_to_int(false, false, from, reg, src));
                self.emit_canonical(reg, IrType::I32);
            }
            IrType::U32 => self.emit_u32(enc_float_to_int(true, false, from, reg, src)),
            IrType::I8 | IrType::I16 => {
                self.emit_u32(enc_float_to_int(false, false, from, reg, src));
                self.emit_canonical(reg, IrType::I32);
                let max = (1i64 << (to.bits() - 1)) - 1;
                self.emit_clamp(reg, max, COND_GT);
                self.emit_clamp(reg, -max - 1, COND_LT);
            }
            IrType::U8 | IrType::U16 => {
                self.emit_u32(enc_float_to_int(true, false, from, reg, src));
                self.emit_clamp(reg, (1i64 << to.bits()) - 1, COND_HI);
            }
        }
        Ok(())
    }

    pub(crate) fn emit_unop(
        &mut self,
        op: IrUnOp,
        ty: IrType,
        reg: u32,
        src: u32,
    ) -> Result<(), String> {
        if !op.accepts(ty) {
            return Err(format!(
                "codegen (aarch64): unary {:?} is not defined on {:?}",
                op, ty
            ));
        }
        match op {
            IrUnOp::Neg => self.emit_u32(enc_sub_reg(reg, XZR, src)),
            IrUnOp::Not => {
                self.emit_u32(enc_cmp_imm(src, 0));
                self.emit_u32(enc_cset(reg, COND_EQ));
            }
            IrUnOp::SqrtF64 => {
                self.emit_u32(0x1E61_C000 | (src << 5) | reg);
            }
            IrUnOp::Popcount => {
                self.emit_u32(enc_fmov_from_gpr(FT0, src, IrType::F64));
                self.emit_u32(0x0E20_5800 | (FT0 << 5) | FT0);
                self.emit_u32(0x0E31_B800 | (FT0 << 5) | FT0);
                self.emit_u32(enc_fmov_to_gpr(reg, FT0, IrType::F64));
            }
            IrUnOp::Clz | IrUnOp::Ctz => {
                let input = if op == IrUnOp::Ctz {
                    self.emit_u32(0xDAC0_0000 | (src << 5) | reg);
                    reg
                } else {
                    src
                };
                self.emit_u32(0xDAC0_1000 | (input << 5) | reg);
            }
            IrUnOp::FNeg => self.emit_u32(0x1E21_4000 | ftype(ty) | ((src & 31) << 5) | (reg & 31)),
        }
        Ok(())
    }

    pub(crate) fn emit_compare(&mut self, ty: IrType, lhs: u32, rhs: u32) {
        if ty.is_float() {
            self.emit_u32(enc_fcmp(ty, lhs, rhs));
        } else {
            self.emit_u32(enc_cmp_reg(lhs, rhs));
        }
    }

    pub(crate) fn try_immediate(
        &mut self,
        op: IrBinOp,
        ty: IrType,
        dst: u32,
        lhs: u32,
        rhs: Location,
    ) -> bool {
        let Location::Immediate(n) = rhs else {
            return false;
        };
        let n = n as u32;
        let inst = match op {
            IrBinOp::Add | IrBinOp::WrappingAdd => enc_add_imm(dst, lhs, n, false),
            IrBinOp::Sub | IrBinOp::WrappingSub => enc_sub_imm(dst, lhs, n, false),
            IrBinOp::Shl | IrBinOp::Shr if n == 0 => enc_mov_reg(dst, lhs),
            IrBinOp::Shl if n < 64 => enc_lsl_imm(dst, lhs, n),
            IrBinOp::Shr if n < 64 && ty.is_signed() => enc_asr_imm(dst, lhs, n),
            IrBinOp::Shr if n < 64 => enc_lsr_imm(dst, lhs, n),
            IrBinOp::Mul | IrBinOp::WrappingMul if n > 1 && n.is_power_of_two() => {
                enc_lsl_imm(dst, lhs, n.trailing_zeros())
            }
            IrBinOp::BitAnd if n != 0 && n.wrapping_add(1).is_power_of_two() => {
                0xD340_0000 | ((n.count_ones() - 1) << 10) | (lhs << 5) | dst
            }
            IrBinOp::BitAnd | IrBinOp::BitOr | IrBinOp::BitXor
                if n.leading_zeros() + n.count_ones() + n.trailing_zeros() == 32 =>
            {
                let opcode = match op {
                    IrBinOp::BitAnd => 0x9240_0000,
                    IrBinOp::BitOr => 0xB240_0000,
                    IrBinOp::BitXor => 0xD240_0000,
                    _ => unreachable!(),
                };
                let rotation = (64 - n.trailing_zeros()) % 64;
                opcode | (rotation << 16) | ((n.count_ones() - 1) << 10) | (lhs << 5) | dst
            }
            _ => {
                let Some(cond) = comparison(op, ty).filter(|_| !op.is_float()) else {
                    return false;
                };
                self.emit_u32(enc_cmp_imm(lhs, n));
                enc_cset(dst, cond)
            }
        };
        self.emit_u32(inst);
        true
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
        if let Some(cond) = comparison(op, ty) {
            self.emit_compare(ty, lhs, rhs);
            self.emit_u32(enc_cset(dst, cond));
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
            IrBinOp::Shr if ty.is_signed() => self.emit_u32(enc_asrv(dst, lhs, rhs)),
            IrBinOp::Shr => self.emit_u32(enc_lsrv(dst, lhs, rhs)),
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
            IrBinOp::FAdd => self.emit_u32(enc_fbin(0x1E20_2800, ty, dst, lhs, rhs)),
            IrBinOp::FSub => self.emit_u32(enc_fbin(0x1E20_3800, ty, dst, lhs, rhs)),
            IrBinOp::FMul => self.emit_u32(enc_fbin(0x1E20_0800, ty, dst, lhs, rhs)),
            IrBinOp::FDiv => self.emit_u32(enc_fbin(0x1E20_1800, ty, dst, lhs, rhs)),
            _ => unreachable!("comparison already emitted"),
        }
        Ok(())
    }
}

pub(crate) fn comparison(op: IrBinOp, ty: IrType) -> Option<u32> {
    use IrBinOp::*;
    let unsigned = ty.is_unsigned64();
    Some(match op {
        Eq | FEq => COND_EQ,
        Ne | FNe => COND_NE,
        Lt if unsigned => COND_CC,
        Le if unsigned => COND_LS,
        Gt if unsigned => COND_HI,
        Ge if unsigned => COND_CS,
        Lt => COND_LT,
        Le => COND_LE,
        Gt | FGt => COND_GT,
        Ge | FGe => COND_GE,
        FLt => COND_MI,
        FLe => COND_LS,
        _ => return None,
    })
}
