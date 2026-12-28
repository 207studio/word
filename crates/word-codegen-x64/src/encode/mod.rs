pub(crate) mod integer;
pub(crate) mod memcopy;
mod scalar;
pub(crate) mod sse2;
#[cfg(test)]
mod tests;

pub(crate) use integer::{Alu, Integer};
pub(crate) use scalar::Scalar;
use word_ir::MemWidth;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Reg {
    code: u8,
    ext: bool,
}

impl Reg {
    pub(crate) const fn new(id: u8) -> Self {
        Self {
            code: id & 7,
            ext: id >= 8,
        }
    }
}

pub(crate) const RAX: Reg = Reg::new(0);
pub(crate) const RCX: Reg = Reg::new(1);
pub(crate) const RDX: Reg = Reg::new(2);
pub(crate) const RSP: Reg = Reg::new(4);
pub(crate) const RSI: Reg = Reg::new(6);
pub(crate) const RDI: Reg = Reg::new(7);
pub(crate) const R8: Reg = Reg::new(8);
pub(crate) const R9: Reg = Reg::new(9);
pub(crate) const R10: Reg = Reg::new(10);
pub(crate) const R11: Reg = Reg::new(11);
pub(crate) const XMM0: Reg = Reg::new(0);

fn rex(w: bool, r: bool, x: bool, b: bool) -> u8 {
    0x40 | ((w as u8) << 3) | ((r as u8) << 2) | ((x as u8) << 1) | (b as u8)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Operand {
    Reg(Reg),
    Xmm(Reg),
    Stack(i32),
    Imm(i32),
}

impl Operand {
    pub(crate) fn output(self) -> Reg {
        match self {
            Self::Reg(reg) => reg,
            Self::Stack(_) | Self::Xmm(_) => RAX,
            Self::Imm(_) => unreachable!("immediate destination"),
        }
    }

    pub(crate) fn float(self) -> Result<Self, String> {
        match self {
            Self::Xmm(_) | Self::Stack(_) => Ok(self),
            _ => Err("codegen: expected a floating-point operand".to_string()),
        }
    }

    pub(crate) fn xmm_output(self) -> Reg {
        match self {
            Self::Xmm(reg) => reg,
            Self::Stack(_) => XMM0,
            _ => unreachable!("expected floating-point destination"),
        }
    }
}

pub(crate) fn patch_table_address(
    code: &mut [u8],
    pos: usize,
    target: usize,
) -> Result<(), String> {
    let delta =
        i32::try_from(target as i64 - (pos as i64 + 4)).map_err(|_| "call table out of range")?;
    code[pos..pos + 4].copy_from_slice(&delta.to_le_bytes());
    Ok(())
}

pub(crate) fn write_rel32(code: &mut [u8], pos: usize, target: usize) {
    let rel = target.wrapping_sub(pos + 4) as i32;
    code[pos..pos + 4].copy_from_slice(&rel.to_le_bytes());
}

fn load_encoding(width: MemWidth) -> (bool, &'static [u8]) {
    match width {
        MemWidth::I8 => (true, &[0x0f, 0xbe]),
        MemWidth::U8 => (true, &[0x0f, 0xb6]),
        MemWidth::I16 => (true, &[0x0f, 0xbf]),
        MemWidth::U16 => (true, &[0x0f, 0xb7]),
        MemWidth::I32 => (true, &[0x63]),
        MemWidth::U32 | MemWidth::F32 => (false, &[0x8b]),
        MemWidth::I64 | MemWidth::U64 | MemWidth::F64 => (true, &[0x8b]),
    }
}

pub(crate) trait Encode {
    const STACK_BASE: Reg;
    const EXPLICIT_STORE_REX: bool = false;

    fn buffer(&mut self) -> &mut Vec<u8>;

    fn emit(&mut self, bytes: &[u8]) {
        self.buffer().extend_from_slice(bytes);
    }

    fn emit_u32(&mut self, v: u32) {
        self.buffer().extend_from_slice(&v.to_le_bytes());
    }

    fn emit_i32(&mut self, v: i32) {
        self.buffer().extend_from_slice(&v.to_le_bytes());
    }

    fn emit_push_pop(&mut self, reg: Reg, opcode: u8) {
        if reg.ext {
            self.emit(&[0x41]);
        }
        self.emit(&[opcode | reg.code]);
    }

    fn emit_mov_rax_imm64(&mut self, v: i64) {
        self.emit_mov_reg_imm64(RAX, v);
    }

    fn emit_mov_imm32(&mut self, dst: Reg, v: u32) {
        if dst.ext {
            self.emit(&[0x41]);
        }
        self.emit(&[0xb8 | dst.code]);
        self.emit_u32(v);
    }

    fn emit_mov_reg_imm64(&mut self, dst: Reg, v: i64) {
        if v == 0 {
            self.emit_reg_op(false, &[0x31], dst, dst);
        } else if u32::try_from(v).is_ok() {
            self.emit_mov_imm32(dst, v as u32);
        } else if i32::try_from(v).is_ok() {
            self.emit(&[rex(true, false, false, dst.ext), 0xc7, 0xc0 | dst.code]);
            self.emit_i32(v as i32);
        } else {
            self.emit(&[rex(true, false, false, dst.ext), 0xb8 | dst.code]);
            self.buffer().extend_from_slice(&v.to_le_bytes());
        }
    }

    fn emit_mov_reg_reg(&mut self, dst: Reg, src: Reg) {
        if dst != src {
            self.emit_reg_op(true, &[0x89], src, dst);
        }
    }

    fn emit_lea_reg_disp(&mut self, dst: Reg, base: Reg, disp: i32) {
        if disp == 0 {
            self.emit_mov_reg_reg(dst, base);
        } else {
            self.emit_mem_operand(true, &[0x8d], dst, base, disp);
        }
    }

    fn emit_rm(&mut self, wide: bool, opcode: &[u8], dst: Reg, src: Operand) {
        match src {
            Operand::Reg(reg) | Operand::Xmm(reg) => self.emit_reg_op(wide, opcode, dst, reg),
            Operand::Stack(disp) => {
                self.emit_mem_operand(wide, opcode, dst, Self::STACK_BASE, disp)
            }
            Operand::Imm(_) => unreachable!("expected register or memory operand"),
        }
    }

    fn emit_group(&mut self, opcode: u8, digit: u8, reg: Reg) {
        self.emit(&[
            rex(true, false, false, reg.ext),
            opcode,
            0xc0 | (digit << 3) | reg.code,
        ]);
    }

    fn emit_reg_op(&mut self, wide: bool, opcode: &[u8], reg: Reg, rm: Reg) {
        let prefix = rex(wide, reg.ext, false, rm.ext);
        if prefix != 0x40 || (opcode == [0x0f, 0xb6] && rm.code >= 4) {
            self.emit(&[prefix]);
        }
        self.emit(opcode);
        self.emit(&[0xc0 | (reg.code << 3) | rm.code]);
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

    fn emit_mem_operand(&mut self, wide: bool, opcode: &[u8], reg: Reg, base: Reg, disp: i32) {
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
        let rex_byte = rex(wide, reg.ext, index.is_some_and(|(r, _)| r.ext), base.ext);
        if rex_byte != 0x40
            || (opcode == [0x88] && reg.code >= 4)
            || (Self::EXPLICIT_STORE_REX && opcode == [0x89])
        {
            self.emit(&[rex_byte]);
        }
        self.emit(opcode);
        self.emit_address(reg.code, base, index, disp);
    }

    fn emit_load_reg_disp(&mut self, dst: Reg, base: Reg, disp: i32, width: MemWidth) {
        self.emit_value_load(Operand::Reg(dst), base, None, disp, width);
    }

    fn emit_value_load(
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
        let (wide, opcode) = load_encoding(width);
        self.emit_memory(wide, opcode, dst.output(), base, index, disp);
        self.emit_write(dst, dst.output());
    }

    fn emit_store_reg_disp(&mut self, base: Reg, disp: i32, src: Reg, width: MemWidth) {
        let bytes = width.bytes();
        if bytes == 2 {
            self.emit(&[0x66]);
        }
        let opcode = if bytes == 1 { 0x88 } else { 0x89 };
        self.emit_mem_operand(bytes == 8, &[opcode], src, base, disp);
    }

    fn emit_xmm_read(&mut self, dst: Reg, src: Operand) {
        self.emit(&[0xf3]);
        self.emit_rm(false, &[0x0f, 0x7e], dst, src);
    }

    fn emit_xmm_store(&mut self, base: Reg, disp: i32, xmm: Reg, single: bool) {
        self.emit(&[if single { 0xf3 } else { 0xf2 }]);
        self.emit_mem_operand(false, &[0x0f, 0x11], xmm, base, disp);
    }

    fn emit_gpr_to_xmm(&mut self, xmm: Reg, src: Reg) {
        self.emit_mov_to_xmm(xmm, src, true);
    }

    fn emit_mov_to_xmm(&mut self, xmm: Reg, src: Reg, wide: bool) {
        self.emit(&[0x66]);
        self.emit_rm(wide, &[0x0f, 0x6e], xmm, Operand::Reg(src));
    }

    fn emit_xmm_to_gpr(&mut self, dst: Reg, xmm: Reg, wide: bool) {
        self.emit(&[0x66]);
        self.emit_rm(wide, &[0x0f, 0x7e], xmm, Operand::Reg(dst));
    }

    fn emit_read(&mut self, dst: Reg, src: Operand) {
        match src {
            Operand::Reg(reg) => self.emit_mov_reg_reg(dst, reg),
            Operand::Xmm(reg) => self.emit_xmm_to_gpr(dst, reg, true),
            Operand::Stack(disp) => {
                self.emit_load_reg_disp(dst, Self::STACK_BASE, disp, MemWidth::I64)
            }
            Operand::Imm(v) => self.emit_mov_reg_imm64(dst, i64::from(v)),
        }
    }

    fn emit_write(&mut self, dst: Operand, src: Reg) {
        match dst {
            Operand::Reg(reg) => self.emit_mov_reg_reg(reg, src),
            Operand::Xmm(reg) => self.emit_gpr_to_xmm(reg, src),
            Operand::Stack(disp) => {
                self.emit_store_reg_disp(Self::STACK_BASE, disp, src, MemWidth::I64)
            }
            Operand::Imm(_) => unreachable!("immediate destination"),
        }
    }

    fn input_reg(&mut self, src: Operand, scratch: Reg) -> Reg {
        if let Operand::Reg(reg) = src {
            reg
        } else {
            self.emit_read(scratch, src);
            scratch
        }
    }

    fn emit_copy(&mut self, dst: Operand, src: Operand) {
        if dst == src {
            return;
        }
        match (dst, src) {
            (Operand::Reg(reg), _) => self.emit_read(reg, src),
            (_, Operand::Reg(reg)) => self.emit_write(dst, reg),
            (Operand::Xmm(reg), _) => self.emit_xmm_read(reg, src),
            (Operand::Stack(disp), Operand::Xmm(reg)) => {
                self.emit_xmm_store(Self::STACK_BASE, disp, reg, false)
            }
            _ => {
                self.emit_read(R11, src);
                self.emit_write(dst, R11);
            }
        }
    }

    fn emit_memmove(&mut self) {
        self.emit_reg_op(true, &[0x39], RSI, RDI);
        let je_done = self.emit_jz_placeholder();
        let jb_forward = self.emit_jcc_placeholder(0x82);
        for reg in [RSI, RDI] {
            self.emit_memory(true, &[0x8d], reg, reg, Some((RCX, 0)), -1);
        }
        self.emit(&[0xfd, 0xf3, 0xa4, 0xfc]);
        let jmp_done = self.emit_jmp_placeholder();
        let forward = self.buffer().len();
        self.patch_rel32_unchecked(jb_forward, forward);
        self.emit(&[0xfc, 0xf3, 0xa4]);
        let done = self.buffer().len();
        self.patch_rel32_unchecked(je_done, done);
        self.patch_rel32_unchecked(jmp_done, done);
    }

    fn emit_atomic_store(&mut self, base: Reg) {
        self.emit_mem_operand(true, &[0x87], RAX, base, 0);
    }

    fn emit_atomic_cas(&mut self, base: Reg, new: Reg) {
        self.emit(&[0xf0]);
        self.emit_mem_operand(true, &[0x0f, 0xb1], new, base, 0);
    }

    fn emit_atomic_fetch_add(&mut self, base: Reg) {
        self.emit(&[0xf0]);
        self.emit_mem_operand(true, &[0x0f, 0xc1], RAX, base, 0);
    }

    fn emit_float_neg(&mut self, single: bool) {
        if single {
            self.emit(&[0x0f, 0xba, 0xf8, 0x1f]);
        } else {
            self.emit(&[0x48, 0x0f, 0xba, 0xf8, 0x3f]);
        }
    }

    fn emit_rel32(&mut self, opcode: &[u8]) -> usize {
        self.emit(opcode);
        let pos = self.buffer().len();
        self.emit_i32(0);
        pos
    }

    fn emit_lea_rip(&mut self, dst: Reg) -> usize {
        self.emit_rel32(&[
            rex(true, dst.ext, false, false),
            0x8d,
            0x05 | (dst.code << 3),
        ])
    }

    fn emit_call_rel32(&mut self) -> usize {
        self.emit_rel32(&[0xe8])
    }

    fn emit_jmp_placeholder(&mut self) -> usize {
        self.emit_rel32(&[0xe9])
    }

    fn emit_jcc_placeholder(&mut self, cc: u8) -> usize {
        self.emit_rel32(&[0x0f, cc])
    }

    fn emit_jz_placeholder(&mut self) -> usize {
        self.emit_jcc_placeholder(0x84)
    }

    fn emit_jnz_placeholder(&mut self) -> usize {
        self.emit_jcc_placeholder(0x85)
    }

    fn patch_rel32_unchecked(&mut self, pos: usize, target: usize) {
        write_rel32(self.buffer(), pos, target);
    }
}
