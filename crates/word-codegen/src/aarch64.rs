//! Direct zero-dependency AArch64 (ARM64) machine code compiler and
//! ELF64-ARM64 (`EM_AARCH64 = 183`, Static PIE W^X) emitter for WORD v2.0.
//!
//! Also exports [`Arm64Artifact`] and [`compile_to_object_artifact`] as the
//! shared AAPCS64 code generation core consumed by `crate::macho64`
//! (`macos-arm64` and `ios-arm64`).

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::os::unix::fs::PermissionsExt;
use word_ast::ast::*;

use crate::{
    align_up_i32, build_enum_map, build_scalar_enum_map, eval_checked_const_i64,
    eval_program_consts, flatten_field_access, infer_effective_let_match_type,
    infer_effective_let_type, infer_expr_type_with_env, resolve_match_arm_binding_type,
    validate_program_ast, ConstEnv, TypeLayouts,
};

// ELF64 constants (Linux ARM64 & Android ARM64)
const EHDR_SIZE: u64 = 64;
const PHDR_SIZE: u64 = 56;
const EM_AARCH64: u16 = 183;
const ET_DYN: u16 = 3;
const PT_LOAD: u32 = 1;
const PT_GNU_STACK: u32 = 0x6474_e551;

// Linux / Android AArch64 syscall numbers (asm-generic/unistd.h)
const SYS_OPENAT: u64 = 56;
const SYS_CLOSE: u64 = 57;
const SYS_READ: u64 = 63;
const SYS_WRITE: u64 = 64;
const SYS_EXIT_GROUP: u64 = 94;
const SYS_CLOCK_GETTIME: u64 = 113;
const SYS_SOCKET: u64 = 198;
const SYS_BIND: u64 = 200;
const SYS_LISTEN: u64 = 201;
const SYS_ACCEPT: u64 = 202;
const SYS_CONNECT: u64 = 203;
const SYS_SENDTO: u64 = 206;
const SYS_RECVFROM: u64 = 207;
const SYS_SETSOCKOPT: u64 = 208;
const SYS_MUNMAP: u64 = 215;
const SYS_CLONE: u64 = 220;
const SYS_EXECVE: u64 = 221;
const SYS_MMAP: u64 = 222;
const SYS_WAIT4: u64 = 260;

// AArch64 register indices
const X0: u32 = 0;
const X1: u32 = 1;
const X2: u32 = 2;
const X3: u32 = 3;
const X4: u32 = 4;
const X5: u32 = 5;
const X8: u32 = 8;
const X9: u32 = 9;
const X10: u32 = 10;
const X11: u32 = 11;
const X12: u32 = 12;
const X13: u32 = 13;
const X14: u32 = 14;
const X15: u32 = 15;
const FP: u32 = 29;
const LR: u32 = 30;
const SP: u32 = 31;
const XZR: u32 = 31;

// AArch64 condition codes
const COND_EQ: u32 = 0x0;
const COND_NE: u32 = 0x1;
const COND_CC: u32 = 0x3; // unsigned < (carry clear)
const COND_GE: u32 = 0xA;
const COND_LT: u32 = 0xB;
const COND_GT: u32 = 0xC;
const COND_LE: u32 = 0xD;

/// A PC-relative `ADRP + ADD` rodata relocation site emitted in AArch64 machine code.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Arm64Reloc {
    /// Byte offset of the `ADRP` instruction in `code` (`ADD` immediately follows at `code_offset + 4`).
    pub code_offset: usize,
    /// Byte offset of the referenced constant data within `rodata`.
    pub rodata_offset: usize,
    /// Destination general-purpose register (`0..=30`).
    pub reg: u8,
}

/// Reusable compiled AArch64 image consumed by both the ELF64-ARM64 executable
/// emitter and the Apple Mach-O 64-bit ARM64 object emitter.
#[derive(Debug, Clone)]
pub struct Arm64Artifact {
    pub code: Vec<u8>,
    pub rodata: Vec<u8>,
    pub entry_offset: usize,
    pub exports: BTreeMap<String, usize>,
    pub rodata_relocs: Vec<Arm64Reloc>,
}

// ============================================================================
// Real 32-bit little-endian AArch64 ISA Instruction Encoders
// ============================================================================

#[inline]
fn enc_movz(rd: u32, imm16: u16, hw: u32) -> u32 {
    0xD280_0000 | ((hw & 3) << 21) | ((imm16 as u32) << 5) | (rd & 31)
}

#[inline]
fn enc_movk(rd: u32, imm16: u16, hw: u32) -> u32 {
    0xF280_0000 | ((hw & 3) << 21) | ((imm16 as u32) << 5) | (rd & 31)
}

#[inline]
fn enc_movn(rd: u32, imm16: u16, hw: u32) -> u32 {
    0x9280_0000 | ((hw & 3) << 21) | ((imm16 as u32) << 5) | (rd & 31)
}

#[inline]
fn enc_mov_reg(rd: u32, rm: u32) -> u32 {
    // ORR Xd, XZR, Xm (non-SP registers only)
    debug_assert!(rd != SP || rm != SP);
    enc_orr(rd, XZR, rm)
}

#[inline]
fn enc_mov_sp(rd: u32, rn: u32) -> u32 {
    // ADD Xd, Xn, #0 (valid when rd == SP or rn == SP)
    enc_add_imm(rd, rn, 0, false)
}

#[inline]
fn enc_add_imm(rd: u32, rn: u32, imm12: u32, shift12: bool) -> u32 {
    0x9100_0000
        | ((shift12 as u32) << 22)
        | ((imm12 & 0xFFF) << 10)
        | ((rn & 31) << 5)
        | (rd & 31)
}

#[inline]
fn enc_sub_imm(rd: u32, rn: u32, imm12: u32, shift12: bool) -> u32 {
    0xD100_0000
        | ((shift12 as u32) << 22)
        | ((imm12 & 0xFFF) << 10)
        | ((rn & 31) << 5)
        | (rd & 31)
}

#[inline]
fn enc_adds_imm(rd: u32, rn: u32, imm12: u32, shift12: bool) -> u32 {
    0xB100_0000
        | ((shift12 as u32) << 22)
        | ((imm12 & 0xFFF) << 10)
        | ((rn & 31) << 5)
        | (rd & 31)
}

#[inline]
fn enc_subs_imm(rd: u32, rn: u32, imm12: u32, shift12: bool) -> u32 {
    0xF100_0000
        | ((shift12 as u32) << 22)
        | ((imm12 & 0xFFF) << 10)
        | ((rn & 31) << 5)
        | (rd & 31)
}

#[inline]
fn enc_add_reg(rd: u32, rn: u32, rm: u32) -> u32 {
    0x8B00_0000 | ((rm & 31) << 16) | ((rn & 31) << 5) | (rd & 31)
}

#[inline]
fn enc_add_reg_lsl(rd: u32, rn: u32, rm: u32, shift: u32) -> u32 {
    0x8B00_0000 | ((rm & 31) << 16) | ((shift & 63) << 10) | ((rn & 31) << 5) | (rd & 31)
}

#[inline]
fn enc_sub_reg(rd: u32, rn: u32, rm: u32) -> u32 {
    0xCB00_0000 | ((rm & 31) << 16) | ((rn & 31) << 5) | (rd & 31)
}

#[inline]
fn enc_add_ext_uxtx(rd: u32, rn: u32, rm: u32) -> u32 {
    // ADD Xd, Xn(SP), Xm, UXTX #0
    0x8B20_6000 | ((rm & 31) << 16) | ((rn & 31) << 5) | (rd & 31)
}

#[inline]
fn enc_sub_ext_uxtx(rd: u32, rn: u32, rm: u32) -> u32 {
    // SUB Xd, Xn(SP), Xm, UXTX #0
    0xCB20_6000 | ((rm & 31) << 16) | ((rn & 31) << 5) | (rd & 31)
}

#[inline]
fn enc_cmp_reg(rn: u32, rm: u32) -> u32 {
    // SUBS XZR, Xn, Xm
    0xEB00_0000 | ((rm & 31) << 16) | ((rn & 31) << 5) | XZR
}

#[inline]
fn enc_cmp_imm(rn: u32, imm12: u32) -> u32 {
    enc_subs_imm(XZR, rn, imm12, false)
}

#[inline]
fn enc_mul(rd: u32, rn: u32, rm: u32) -> u32 {
    // MADD Xd, Xn, Xm, XZR
    0x9B00_7C00 | ((rm & 31) << 16) | ((rn & 31) << 5) | (rd & 31)
}

#[inline]
fn enc_msub(rd: u32, rn: u32, rm: u32, ra: u32) -> u32 {
    // MSUB Xd, Xn, Xm, Xa  =>  Xd = Xa - Xn * Xm
    0x9B00_8000 | ((rm & 31) << 16) | ((ra & 31) << 10) | ((rn & 31) << 5) | (rd & 31)
}

#[inline]
fn enc_sdiv(rd: u32, rn: u32, rm: u32) -> u32 {
    0x9AC0_0C00 | ((rm & 31) << 16) | ((rn & 31) << 5) | (rd & 31)
}

#[inline]
fn enc_udiv(rd: u32, rn: u32, rm: u32) -> u32 {
    0x9AC0_0800 | ((rm & 31) << 16) | ((rn & 31) << 5) | (rd & 31)
}

#[inline]
fn enc_and(rd: u32, rn: u32, rm: u32) -> u32 {
    0x8A00_0000 | ((rm & 31) << 16) | ((rn & 31) << 5) | (rd & 31)
}

#[inline]
fn enc_and_u8(rd: u32, rn: u32) -> u32 {
    // AND Xd, Xn, #0xFF (N=1, immr=0, imms=7)
    0x9240_1C00 | ((rn & 31) << 5) | (rd & 31)
}

#[inline]
fn enc_and_0x7f(rd: u32, rn: u32) -> u32 {
    // AND Xd, Xn, #0x7F (N=1, immr=0, imms=6)
    0x9240_1800 | ((rn & 31) << 5) | (rd & 31)
}

#[inline]
fn enc_orr(rd: u32, rn: u32, rm: u32) -> u32 {
    0xAA00_0000 | ((rm & 31) << 16) | ((rn & 31) << 5) | (rd & 31)
}

#[inline]
fn enc_eor(rd: u32, rn: u32, rm: u32) -> u32 {
    0xCA00_0000 | ((rm & 31) << 16) | ((rn & 31) << 5) | (rd & 31)
}

#[inline]
fn enc_lslv(rd: u32, rn: u32, rm: u32) -> u32 {
    0x9AC0_2000 | ((rm & 31) << 16) | ((rn & 31) << 5) | (rd & 31)
}

#[inline]
fn enc_lsrv(rd: u32, rn: u32, rm: u32) -> u32 {
    0x9AC0_2400 | ((rm & 31) << 16) | ((rn & 31) << 5) | (rd & 31)
}

#[inline]
#[allow(dead_code)]
fn enc_asrv(rd: u32, rn: u32, rm: u32) -> u32 {
    0x9AC0_2800 | ((rm & 31) << 16) | ((rn & 31) << 5) | (rd & 31)
}

#[inline]
fn enc_lsl_imm(rd: u32, rn: u32, shift: u32) -> u32 {
    // UBFM Xd, Xn, #(64 - shift), #(63 - shift)
    debug_assert!((1..64).contains(&shift));
    let immr = (64 - shift) & 63;
    let imms = (63 - shift) & 63;
    0xD340_0000 | (immr << 16) | (imms << 10) | ((rn & 31) << 5) | (rd & 31)
}

#[inline]
fn enc_lsr_imm(rd: u32, rn: u32, shift: u32) -> u32 {
    // UBFM Xd, Xn, #shift, #63
    debug_assert!((1..64).contains(&shift));
    0xD340_FC00 | ((shift & 63) << 16) | ((rn & 31) << 5) | (rd & 31)
}

#[inline]
fn enc_rev16_32(rd: u32, rn: u32) -> u32 {
    0x5AC0_0400 | ((rn & 31) << 5) | (rd & 31)
}

#[inline]
fn enc_rev_32(rd: u32, rn: u32) -> u32 {
    0x5AC0_0800 | ((rn & 31) << 5) | (rd & 31)
}

#[inline]
fn enc_strh_uimm(rt: u32, rn: u32, uimm_halfwords: u32) -> u32 {
    0x7900_0000 | ((uimm_halfwords & 0xFFF) << 10) | ((rn & 31) << 5) | (rt & 31)
}

#[inline]
fn enc_str_w_uimm(rt: u32, rn: u32, uimm_words: u32) -> u32 {
    0xB900_0000 | ((uimm_words & 0xFFF) << 10) | ((rn & 31) << 5) | (rt & 31)
}

#[inline]
fn enc_ldr_w_uimm(rt: u32, rn: u32, uimm_words: u32) -> u32 {
    0xB940_0000 | ((uimm_words & 0xFFF) << 10) | ((rn & 31) << 5) | (rt & 31)
}

#[inline]
fn enc_cset(rd: u32, cond: u32) -> u32 {
    // CSINC Xd, XZR, XZR, invert(cond)
    0x9A9F_07E0 | (((cond ^ 1) & 15) << 12) | (rd & 31)
}

#[inline]
fn enc_csel(rd: u32, rn: u32, rm: u32, cond: u32) -> u32 {
    0x9A80_0000 | ((rm & 31) << 16) | ((cond & 15) << 12) | ((rn & 31) << 5) | (rd & 31)
}

#[inline]
fn enc_b(imm26: i32) -> u32 {
    0x1400_0000 | ((imm26 as u32) & 0x03FF_FFFF)
}

#[inline]
fn enc_bl(imm26: i32) -> u32 {
    0x9400_0000 | ((imm26 as u32) & 0x03FF_FFFF)
}

#[inline]
fn enc_b_cond(cond: u32, imm19: i32) -> u32 {
    0x5400_0000 | (((imm19 as u32) & 0x7FFFF) << 5) | (cond & 15)
}

#[inline]
fn enc_cbz(rt: u32, imm19: i32) -> u32 {
    0xB400_0000 | (((imm19 as u32) & 0x7FFFF) << 5) | (rt & 31)
}

#[inline]
fn enc_cbnz(rt: u32, imm19: i32) -> u32 {
    0xB500_0000 | (((imm19 as u32) & 0x7FFFF) << 5) | (rt & 31)
}

#[inline]
fn enc_ret() -> u32 {
    0xD65F_03C0
}

#[inline]
fn enc_stp_pre(rt1: u32, rt2: u32, rn: u32, imm7_words: i32) -> u32 {
    0xA980_0000
        | (((imm7_words as u32) & 0x7F) << 15)
        | ((rt2 & 31) << 10)
        | ((rn & 31) << 5)
        | (rt1 & 31)
}

#[inline]
fn enc_ldp_post(rt1: u32, rt2: u32, rn: u32, imm7_words: i32) -> u32 {
    0xA8C0_0000
        | (((imm7_words as u32) & 0x7F) << 15)
        | ((rt2 & 31) << 10)
        | ((rn & 31) << 5)
        | (rt1 & 31)
}

#[inline]
fn enc_ldr_uimm(rt: u32, rn: u32, scaled_imm12: u32) -> u32 {
    0xF940_0000 | ((scaled_imm12 & 0xFFF) << 10) | ((rn & 31) << 5) | (rt & 31)
}

#[inline]
fn enc_str_uimm(rt: u32, rn: u32, scaled_imm12: u32) -> u32 {
    0xF900_0000 | ((scaled_imm12 & 0xFFF) << 10) | ((rn & 31) << 5) | (rt & 31)
}

#[inline]
fn enc_ldur(rt: u32, rn: u32, simm9: i32) -> u32 {
    0xF840_0000 | (((simm9 as u32) & 0x1FF) << 12) | ((rn & 31) << 5) | (rt & 31)
}

#[inline]
fn enc_stur(rt: u32, rn: u32, simm9: i32) -> u32 {
    0xF800_0000 | (((simm9 as u32) & 0x1FF) << 12) | ((rn & 31) << 5) | (rt & 31)
}

#[inline]
fn enc_ldrb_uimm(rt: u32, rn: u32, imm12: u32) -> u32 {
    0x3940_0000 | ((imm12 & 0xFFF) << 10) | ((rn & 31) << 5) | (rt & 31)
}

#[inline]
fn enc_strb_uimm(rt: u32, rn: u32, imm12: u32) -> u32 {
    0x3900_0000 | ((imm12 & 0xFFF) << 10) | ((rn & 31) << 5) | (rt & 31)
}

#[inline]
fn enc_ldurb(rt: u32, rn: u32, simm9: i32) -> u32 {
    0x3840_0000 | (((simm9 as u32) & 0x1FF) << 12) | ((rn & 31) << 5) | (rt & 31)
}

#[inline]
fn enc_sturb(rt: u32, rn: u32, simm9: i32) -> u32 {
    0x3800_0000 | (((simm9 as u32) & 0x1FF) << 12) | ((rn & 31) << 5) | (rt & 31)
}

#[inline]
fn enc_ldr_reg(rt: u32, rn: u32, rm: u32, scale_lsl3: bool) -> u32 {
    let s_bit = if scale_lsl3 { 0x1000 } else { 0 };
    0xF860_6800 | s_bit | ((rm & 31) << 16) | ((rn & 31) << 5) | (rt & 31)
}

#[inline]
fn enc_str_reg(rt: u32, rn: u32, rm: u32, scale_lsl3: bool) -> u32 {
    let s_bit = if scale_lsl3 { 0x1000 } else { 0 };
    0xF820_6800 | s_bit | ((rm & 31) << 16) | ((rn & 31) << 5) | (rt & 31)
}

#[inline]
fn enc_ldrb_reg(rt: u32, rn: u32, rm: u32) -> u32 {
    0x3860_6800 | ((rm & 31) << 16) | ((rn & 31) << 5) | (rt & 31)
}

#[inline]
fn enc_strb_reg(rt: u32, rn: u32, rm: u32) -> u32 {
    0x3820_6800 | ((rm & 31) << 16) | ((rn & 31) << 5) | (rt & 31)
}

#[inline]
fn enc_push_16(rt: u32) -> u32 {
    // STR Xt, [SP, #-16]!
    0xF81F_0FE0 | (rt & 31)
}

#[inline]
fn enc_pop_16(rt: u32) -> u32 {
    // LDR Xt, [SP], #16
    0xF841_07E0 | (rt & 31)
}

#[inline]
#[allow(dead_code)]
fn enc_adr(rd: u32, simm21: i32) -> u32 {
    let u = simm21 as u32;
    let immlo = u & 3;
    let immhi = (u >> 2) & 0x7FFFF;
    0x1000_0000 | (immlo << 29) | (immhi << 5) | (rd & 31)
}

#[inline]
fn enc_adrp(rd: u32, simm21_pages: i32) -> u32 {
    let u = simm21_pages as u32;
    let immlo = u & 3;
    let immhi = (u >> 2) & 0x7FFFF;
    0x9000_0000 | (immlo << 29) | (immhi << 5) | (rd & 31)
}

#[inline]
fn enc_svc0() -> u32 {
    0xD400_0001
}

#[inline]
fn enc_mrs_cntvct_el0(rd: u32) -> u32 {
    // MRS Xd, CNTVCT_EL0 (op0=3, op1=3, CRn=14, CRm=0, op2=2)
    0xD53B_E040 | (rd & 31)
}

fn cmp_cond(op: BinOp) -> u32 {
    match op {
        BinOp::Eq => COND_EQ,
        BinOp::Ne => COND_NE,
        BinOp::Lt => COND_LT,
        BinOp::Le => COND_LE,
        BinOp::Gt => COND_GT,
        BinOp::Ge => COND_GE,
        _ => unreachable!(),
    }
}

/// Builtins statically forbidden when compiling relocatable Apple Mach-O objects
/// (Apple prohibits raw Linux syscalls and direct hardware MMIO/counter instructions).
fn is_apple_forbidden_builtin(callee: &str) -> bool {
    callee.starts_with("os.")
        || callee.starts_with("io.")
        || callee.starts_with("clock.")
        || callee.starts_with("fs.")
        || callee.starts_with("net.")
        || callee.starts_with("hw.")
        || callee == "mem.alloc"
        || callee == "mem.free"
}

#[derive(Debug, Clone, Copy)]
enum DestAddr {
    Fp(i32),
    IndirectFp(i32, i32),
}

impl DestAddr {
    fn offset(self, delta: i32) -> Self {
        match self {
            DestAddr::Fp(d) => DestAddr::Fp(d + delta),
            DestAddr::IndirectFp(p, d) => DestAddr::IndirectFp(p, d + delta),
        }
    }
}

#[derive(Debug, Clone)]
enum VarLoc {
    Reg(u32),         // Used only in tiny leaf no-frame functions
    Scalar(i32),      // [x29 + disp] (disp < 0 local, disp >= 16 caller stack arg)
    LocalArray(i32),  // Inline array base at [x29 + disp]
    LocalStruct(i32), // Inline struct/payload-enum base at [x29 + disp]
    LocalSlice(i32),  // Inline 16-byte fat pointer {ptr: +0, len: +8} at [x29 + disp]
}

struct FnCtx {
    vars: BTreeMap<String, VarLoc>,
    var_types: BTreeMap<String, Type>,
    let_slots: BTreeMap<usize, VarLoc>,
    arm_slots: BTreeMap<usize, VarLoc>,
    temp_slots: BTreeMap<usize, i32>,
    ret_ty: Type,
    next_offset: i32,
    is_leaf_noframe: bool,
    break_patches: Vec<Vec<usize>>,
}

impl FnCtx {
    fn new(is_leaf_noframe: bool, ret_ty: Type) -> Self {
        Self {
            vars: BTreeMap::new(),
            var_types: BTreeMap::new(),
            let_slots: BTreeMap::new(),
            arm_slots: BTreeMap::new(),
            temp_slots: BTreeMap::new(),
            ret_ty,
            next_offset: 0,
            is_leaf_noframe,
            break_patches: Vec::new(),
        }
    }

    fn alloc_raw_scalar(&mut self) -> i32 {
        self.next_offset -= 8;
        self.next_offset
    }

    fn alloc_raw_bytes(&mut self, byte_size: i32) -> Result<i32, String> {
        let bytes = align_up_i32(byte_size.max(1), 8)?;
        self.next_offset -= bytes;
        Ok(self.next_offset)
    }

    fn alloc_raw_slice(&mut self) -> i32 {
        self.next_offset -= 16;
        self.next_offset
    }

    fn alloc_scalar(&mut self, name: &str) -> i32 {
        self.next_offset -= 8;
        self.vars
            .insert(name.to_string(), VarLoc::Scalar(self.next_offset));
        self.next_offset
    }

    fn alloc_local_array(&mut self, name: &str, byte_size: i32) -> Result<i32, String> {
        let bytes = align_up_i32(byte_size.max(1), 8)?;
        self.next_offset -= bytes;
        self.vars
            .insert(name.to_string(), VarLoc::LocalArray(self.next_offset));
        Ok(self.next_offset)
    }

    fn alloc_local_struct(&mut self, name: &str, byte_size: i32) -> Result<i32, String> {
        let bytes = align_up_i32(byte_size.max(1), 8)?;
        self.next_offset -= bytes;
        self.vars
            .insert(name.to_string(), VarLoc::LocalStruct(self.next_offset));
        Ok(self.next_offset)
    }

    fn alloc_local_slice(&mut self, name: &str) -> i32 {
        self.next_offset -= 16;
        self.vars
            .insert(name.to_string(), VarLoc::LocalSlice(self.next_offset));
        self.next_offset
    }

    fn frame_size(&self) -> u32 {
        if self.is_leaf_noframe {
            return 0;
        }
        let raw = (-self.next_offset) as u32;
        (raw + 15) & !15
    }
}

struct CodegenAArch64 {
    code: Vec<u8>,
    rodata: Vec<u8>,
    string_offsets: BTreeMap<String, usize>,
    rodata_relocs: Vec<Arm64Reloc>,
    bss_relocs: Vec<(usize, u32)>, // (ADRP offset in code, reg)
    fn_offsets: BTreeMap<String, usize>,
    call_fixups: Vec<(usize, String)>,
    fn_map: BTreeMap<String, FnDecl>,
    layouts: TypeLayouts,
    enums: BTreeMap<String, BTreeMap<String, i64>>,
    scalar_enums: BTreeMap<String, BTreeMap<String, i64>>,
    consts: ConstEnv,
    is_object: bool,
}

/// Compiles a WORD v2.0 `Program` into a reusable relocatable AArch64 `Arm64Artifact`
/// suitable for Mach-O 64 (`macos-arm64` / `ios-arm64`) object emission.
///
/// - Performs DCE from all `pub fn` + `main` roots.
/// - Fail-closed rejects raw Linux syscalls and bare-metal hardware intrinsics
///   (`os.*`, `io.*`, `clock.*`, `mem.alloc`, `mem.free`, `hw.*`).
pub fn compile_to_object_artifact(prog: &Program) -> Result<Arm64Artifact, String> {
    let mut cg = CodegenAArch64::create(prog, true)?;
    let active_fns = collect_reachable_arm64_fns(prog, true)?;

    // Fail-closed validation: reject raw Linux syscalls / hardware intrinsics.
    for f in &active_fns {
        let mut callees = BTreeSet::new();
        collect_stmt_callees(&f.body, &mut callees, &cg.layouts);
        for callee in &callees {
            if is_apple_forbidden_builtin(callee) {
                return Err(format!(
                    "codegen (macho-arm64): syscall/hardware intrinsic '{}' is forbidden in Apple Mach-O objects",
                    callee
                ));
            }
        }
    }

    for f in &active_fns {
        cg.compile_fn(f)?;
    }
    cg.patch_calls()?;

    let mut exports = BTreeMap::new();
    for f in &active_fns {
        if f.is_pub || f.name == "main" {
            if let Some(&off) = cg.fn_offsets.get(&f.name) {
                exports.insert(f.name.clone(), off);
            }
        }
    }
    let entry_offset = exports.get("main").copied().unwrap_or(0);

    Ok(Arm64Artifact {
        code: cg.code,
        rodata: cg.rodata,
        entry_offset,
        exports,
        rodata_relocs: cg.rodata_relocs,
    })
}

/// Compiles a WORD v2.0 `Program` to a strict W^X Static PIE (`ET_DYN`, `EM_AARCH64 = 183`)
/// Linux ARM64 / Android ARM64 ELF64 binary in memory.
pub fn compile_to_elf_arm64_bytes(prog: &Program) -> Result<Vec<u8>, String> {
    let mut cg = CodegenAArch64::create(prog, false)?;
    let active_fns = collect_reachable_arm64_fns(prog, false)?;

    let uses_print = active_fns.iter().any(|f| {
        stmts_call_any(
            &f.body,
            &["io.println", "io.print", "io.print_i64"],
            &cg.layouts,
        )
    });
    let uses_os_rsp = active_fns
        .iter()
        .any(|f| stmts_call_any(&f.body, &["os.argc", "os.argv", "os.envp"], &cg.layouts));
    let uses_fs_open = active_fns
        .iter()
        .any(|f| stmts_call_any(&f.body, &["fs.open"], &cg.layouts));
    let uses_net_listen = active_fns
        .iter()
        .any(|f| stmts_call_any(&f.body, &["net.tcp_listen"], &cg.layouts));
    let uses_net_connect = active_fns
        .iter()
        .any(|f| stmts_call_any(&f.body, &["net.tcp_connect"], &cg.layouts));
    let uses_os_exec_sh = active_fns
        .iter()
        .any(|f| stmts_call_any(&f.body, &["os.exec_sh"], &cg.layouts));

    // _start at offset 0 (RX segment)
    if uses_os_rsp {
        cg.emit_load_bss_addr(X9);
        cg.emit_u32(enc_mov_sp(X10, SP));
        cg.emit_u32(enc_str_uimm(X10, X9, 0));
    }
    cg.emit_bl_placeholder("main");
    cg.emit_u32(enc_movz(X8, SYS_EXIT_GROUP as u16, 0));
    cg.emit_u32(enc_svc0());

    if uses_print {
        cg.emit_runtime_print_i64();
    }
    if uses_fs_open {
        cg.emit_runtime_fs_open();
    }
    if uses_net_listen {
        cg.emit_runtime_net_tcp_listen();
    }
    if uses_net_connect {
        cg.emit_runtime_net_tcp_connect();
    }
    if uses_os_exec_sh {
        cg.emit_runtime_os_exec_sh();
    }

    for f in &active_fns {
        cg.compile_fn(f)?;
    }

    cg.patch_calls()?;

    let phdr_count: u64 = if uses_os_rsp { 3 } else { 2 };
    let header_size = EHDR_SIZE + PHDR_SIZE * phdr_count;
    let code_len = cg.code.len();
    let payload_len = code_len + cg.rodata.len();

    // 64KB-aligned .bss right after RX payload (compatible with 4KB/16KB/64KB ARM64 kernels!)
    let bss_vaddr = (header_size + payload_len as u64 + 0xFFFF) & !0xFFFF;

    cg.patch_rodata_adrp_elf(header_size, code_len)?;
    cg.patch_bss_adrp_elf(header_size, bss_vaddr)?;

    let mut payload = Vec::with_capacity(payload_len);
    payload.extend_from_slice(&cg.code);
    payload.extend_from_slice(&cg.rodata);

    Ok(wrap_elf64_arm64_pie_wx(&payload, uses_os_rsp, bss_vaddr))
}

/// Compiles a WORD v2.0 `Program` to a strict W^X Static PIE Linux/Android ARM64 ELF64 executable at `path`.
pub fn compile_to_elf_arm64(prog: &Program, path: &str) -> Result<(), String> {
    let elf = compile_to_elf_arm64_bytes(prog)?;
    fs::write(path, &elf).map_err(|e| format!("failed to write {}: {}", path, e))?;
    let mut perms = fs::metadata(path)
        .map_err(|e| e.to_string())?
        .permissions();
    perms.set_mode(0o755);
    fs::set_permissions(path, perms).map_err(|e| e.to_string())?;
    Ok(())
}

impl CodegenAArch64 {
    fn create(program: &Program, is_object: bool) -> Result<Self, String> {
        validate_program_ast(program)?;
        let enums = build_enum_map(program);
        let scalar_enums = build_scalar_enum_map(program);
        let consts = eval_program_consts(program, &scalar_enums)?;
        let layouts = TypeLayouts::build(program)?;
        let mut fn_map = BTreeMap::new();
        for f in &program.functions {
            fn_map.insert(f.name.clone(), f.clone());
        }
        Ok(Self {
            code: Vec::with_capacity(4096),
            rodata: Vec::with_capacity(512),
            string_offsets: BTreeMap::new(),
            rodata_relocs: Vec::new(),
            bss_relocs: Vec::new(),
            fn_offsets: BTreeMap::new(),
            call_fixups: Vec::new(),
            fn_map,
            layouts,
            enums,
            scalar_enums,
            consts,
            is_object,
        })
    }

    #[inline]
    fn emit_u32(&mut self, inst: u32) {
        self.code.extend_from_slice(&inst.to_le_bytes());
    }

    fn emit_mov_imm64(&mut self, rd: u32, val: u64) {
        if val == 0 {
            self.emit_u32(enc_movz(rd, 0, 0));
            return;
        }
        if (!val) <= 0xFFFF {
            self.emit_u32(enc_movn(rd, (!val) as u16, 0));
            return;
        }
        let chunks = [
            (val & 0xFFFF) as u16,
            ((val >> 16) & 0xFFFF) as u16,
            ((val >> 32) & 0xFFFF) as u16,
            ((val >> 48) & 0xFFFF) as u16,
        ];
        let zero_cnt = chunks.iter().filter(|&&c| c == 0).count();
        let ones_cnt = chunks.iter().filter(|&&c| c == 0xFFFF).count();

        if ones_cnt > zero_cnt {
            // Start with MOVN on first non-0xFFFF chunk, then MOVK on remaining non-0xFFFF chunks.
            let mut started = false;
            for (hw, &c) in chunks.iter().enumerate() {
                if c != 0xFFFF {
                    if !started {
                        self.emit_u32(enc_movn(rd, !c, hw as u32));
                        started = true;
                    } else {
                        self.emit_u32(enc_movk(rd, c, hw as u32));
                    }
                }
            }
        } else {
            // Start with MOVZ on first non-zero chunk, then MOVK on remaining non-zero chunks.
            let mut started = false;
            for (hw, &c) in chunks.iter().enumerate() {
                if c != 0 {
                    if !started {
                        self.emit_u32(enc_movz(rd, c, hw as u32));
                        started = true;
                    } else {
                        self.emit_u32(enc_movk(rd, c, hw as u32));
                    }
                }
            }
        }
    }

    fn emit_sp_sub(&mut self, bytes: u32) {
        if bytes == 0 {
            return;
        }
        if bytes <= 4095 {
            self.emit_u32(enc_sub_imm(SP, SP, bytes, false));
        } else if (bytes & 0xFFF) == 0 && (bytes >> 12) <= 4095 {
            self.emit_u32(enc_sub_imm(SP, SP, bytes >> 12, true));
        } else {
            self.emit_mov_imm64(X15, bytes as u64);
            self.emit_u32(enc_sub_ext_uxtx(SP, SP, X15));
        }
    }

    fn emit_sp_add(&mut self, bytes: u32) {
        if bytes == 0 {
            return;
        }
        if bytes <= 4095 {
            self.emit_u32(enc_add_imm(SP, SP, bytes, false));
        } else if (bytes & 0xFFF) == 0 && (bytes >> 12) <= 4095 {
            self.emit_u32(enc_add_imm(SP, SP, bytes >> 12, true));
        } else {
            self.emit_mov_imm64(X15, bytes as u64);
            self.emit_u32(enc_add_ext_uxtx(SP, SP, X15));
        }
    }

    /// Computes `dst = base + disp` (where `base` is a GP reg like `FP` or `X9`, NOT `SP`).
    fn emit_add_disp(&mut self, dst: u32, base: u32, disp: i32) {
        if disp == 0 {
            if dst != base {
                self.emit_u32(enc_mov_reg(dst, base));
            }
            return;
        }
        if disp > 0 && disp <= 4095 {
            self.emit_u32(enc_add_imm(dst, base, disp as u32, false));
        } else if disp < 0 && (-disp) <= 4095 {
            self.emit_u32(enc_sub_imm(dst, base, (-disp) as u32, false));
        } else {
            let tmp = if dst != base { dst } else { X15 };
            if disp > 0 {
                self.emit_mov_imm64(tmp, disp as u64);
                self.emit_u32(enc_add_reg(dst, base, tmp));
            } else {
                self.emit_mov_imm64(tmp, (-(disp as i64)) as u64);
                self.emit_u32(enc_sub_reg(dst, base, tmp));
            }
        }
    }

    fn emit_load_reg_disp(&mut self, rt: u32, base: u32, disp: i32, size: u8) {
        if size == 1 {
            if (0..=4095).contains(&disp) {
                self.emit_u32(enc_ldrb_uimm(rt, base, disp as u32));
            } else if (-256..=255).contains(&disp) {
                self.emit_u32(enc_ldurb(rt, base, disp));
            } else {
                self.emit_add_disp(X15, base, disp);
                self.emit_u32(enc_ldrb_uimm(rt, X15, 0));
            }
        } else if disp >= 0 && (disp % 8 == 0) && (disp / 8) <= 4095 {
            self.emit_u32(enc_ldr_uimm(rt, base, (disp / 8) as u32));
        } else if (-256..=255).contains(&disp) {
            self.emit_u32(enc_ldur(rt, base, disp));
        } else {
            self.emit_add_disp(X15, base, disp);
            self.emit_u32(enc_ldr_uimm(rt, X15, 0));
        }
    }

    fn emit_store_reg_disp(&mut self, base: u32, disp: i32, rt: u32, size: u8) {
        if size == 1 {
            if (0..=4095).contains(&disp) {
                self.emit_u32(enc_strb_uimm(rt, base, disp as u32));
            } else if (-256..=255).contains(&disp) {
                self.emit_u32(enc_sturb(rt, base, disp));
            } else {
                self.emit_add_disp(X15, base, disp);
                self.emit_u32(enc_strb_uimm(rt, X15, 0));
            }
        } else if disp >= 0 && (disp % 8 == 0) && (disp / 8) <= 4095 {
            self.emit_u32(enc_str_uimm(rt, base, (disp / 8) as u32));
        } else if (-256..=255).contains(&disp) {
            self.emit_u32(enc_stur(rt, base, disp));
        } else {
            self.emit_add_disp(X15, base, disp);
            self.emit_u32(enc_str_uimm(rt, X15, 0));
        }
    }

    fn emit_load_fp(&mut self, rt: u32, disp: i32, size: u8) {
        self.emit_load_reg_disp(rt, FP, disp, size);
    }

    fn emit_store_fp(&mut self, disp: i32, rt: u32, size: u8) {
        self.emit_store_reg_disp(FP, disp, rt, size);
    }

    fn emit_addr_of_dest(&mut self, dst: u32, dest: DestAddr) {
        match dest {
            DestAddr::Fp(d) => self.emit_add_disp(dst, FP, d),
            DestAddr::IndirectFp(ptr_disp, delta) => {
                self.emit_load_fp(dst, ptr_disp, 8);
                if delta != 0 {
                    self.emit_add_disp(dst, dst, delta);
                }
            }
        }
    }

    fn emit_store_reg_to_dest(&mut self, dest: DestAddr, rt: u32, size: u8) {
        match dest {
            DestAddr::Fp(d) => self.emit_store_fp(d, rt, size),
            DestAddr::IndirectFp(ptr_disp, delta) => {
                self.emit_load_fp(X14, ptr_disp, 8);
                self.emit_store_reg_disp(X14, delta, rt, size);
            }
        }
    }

    fn emit_store_slice_to_dest(&mut self, dest: DestAddr) {
        self.emit_store_reg_to_dest(dest, X0, 8);
        self.emit_store_reg_to_dest(dest.offset(8), X1, 8);
    }

    fn emit_load_slice_from_dest(&mut self, dest: DestAddr) {
        match dest {
            DestAddr::Fp(d) => {
                self.emit_load_fp(X0, d, 8);
                self.emit_load_fp(X1, d + 8, 8);
            }
            DestAddr::IndirectFp(ptr_disp, delta) => {
                self.emit_load_fp(X14, ptr_disp, 8);
                self.emit_load_reg_disp(X0, X14, delta, 8);
                self.emit_load_reg_disp(X1, X14, delta + 8, 8);
            }
        }
    }

    fn emit_scale_reg(&mut self, reg: u32, elem_size: i32) {
        if elem_size <= 1 {
            return;
        }
        let u = elem_size as u32;
        if u.is_power_of_two() {
            self.emit_u32(enc_lsl_imm(reg, reg, u.trailing_zeros()));
        } else {
            self.emit_mov_imm64(X14, elem_size as u64);
            self.emit_u32(enc_mul(reg, reg, X14));
        }
    }

    fn emit_zero_dest(&mut self, dest: DestAddr, size: i32) {
        if size <= 0 {
            return;
        }
        self.emit_addr_of_dest(X12, dest);
        if size <= 64 && size % 8 == 0 {
            for off in (0..size).step_by(8) {
                self.emit_u32(enc_str_uimm(XZR, X12, (off / 8) as u32));
            }
        } else if size == 1 {
            self.emit_u32(enc_strb_uimm(XZR, X12, 0));
        } else {
            self.emit_mov_imm64(X13, size as u64);
            let loop_pos = self.code.len();
            self.emit_u32(enc_sub_imm(X13, X13, 1, false));
            self.emit_u32(enc_strb_reg(XZR, X12, X13));
            let back_words = ((loop_pos as isize - self.code.len() as isize) / 4) as i32;
            self.emit_u32(enc_cbnz(X13, back_words));
        }
    }

    fn emit_memcpy_from_x0(&mut self, dest: DestAddr, size: i32) {
        if size <= 0 {
            return;
        }
        self.emit_u32(enc_mov_reg(X11, X0));
        self.emit_addr_of_dest(X12, dest);
        self.emit_mov_imm64(X13, size as u64);
        let loop_pos = self.code.len();
        self.emit_u32(enc_sub_imm(X13, X13, 1, false));
        self.emit_u32(enc_ldrb_reg(X14, X11, X13));
        self.emit_u32(enc_strb_reg(X14, X12, X13));
        let back_words = ((loop_pos as isize - self.code.len() as isize) / 4) as i32;
        self.emit_u32(enc_cbnz(X13, back_words));
    }

    fn intern_string(&mut self, s: &str) -> usize {
        if let Some(&off) = self.string_offsets.get(s) {
            return off;
        }
        let off = self.rodata.len();
        self.rodata.extend_from_slice(s.as_bytes());
        self.rodata.push(0); // NUL-terminated for C-ABI interop
        self.string_offsets.insert(s.to_string(), off);
        off
    }

    fn emit_load_rodata_addr(&mut self, rd: u32, rodata_offset: usize) {
        let pos = self.code.len();
        self.emit_u32(enc_adrp(rd, 0));
        self.emit_u32(enc_add_imm(rd, rd, 0, false));
        self.rodata_relocs.push(Arm64Reloc {
            code_offset: pos,
            rodata_offset,
            reg: rd as u8,
        });
    }

    fn emit_load_bss_addr(&mut self, rd: u32) {
        let pos = self.code.len();
        self.emit_u32(enc_adrp(rd, 0));
        self.emit_u32(enc_add_imm(rd, rd, 0, false));
        self.bss_relocs.push((pos, rd));
    }

    fn emit_bl_placeholder(&mut self, target: &str) {
        let pos = self.code.len();
        self.emit_u32(enc_bl(0));
        self.call_fixups.push((pos, target.to_string()));
    }

    fn emit_b_placeholder(&mut self) -> usize {
        let pos = self.code.len();
        self.emit_u32(enc_b(0));
        pos
    }

    fn emit_b_cond_placeholder(&mut self, cond: u32) -> usize {
        let pos = self.code.len();
        self.emit_u32(enc_b_cond(cond, 0));
        pos
    }

    fn emit_cbz_placeholder(&mut self, rt: u32) -> usize {
        let pos = self.code.len();
        self.emit_u32(enc_cbz(rt, 0));
        pos
    }

    fn emit_cbnz_placeholder(&mut self, rt: u32) -> usize {
        let pos = self.code.len();
        self.emit_u32(enc_cbnz(rt, 0));
        pos
    }

    fn patch_b(&mut self, pos: usize, target: usize) -> Result<(), String> {
        let delta_bytes = target as isize - pos as isize;
        let words = delta_bytes / 4;
        if !(-(1 << 25)..(1 << 25)).contains(&words) {
            return Err("codegen (aarch64): branch target out of ±128MB B range".to_string());
        }
        let inst = enc_b(words as i32);
        self.code[pos..pos + 4].copy_from_slice(&inst.to_le_bytes());
        Ok(())
    }

    fn patch_b_cond(&mut self, pos: usize, cond: u32, target: usize) -> Result<(), String> {
        let delta_bytes = target as isize - pos as isize;
        let words = delta_bytes / 4;
        if !(-(1 << 18)..(1 << 18)).contains(&words) {
            return Err("codegen (aarch64): conditional branch target out of ±1MB range".to_string());
        }
        let inst = enc_b_cond(cond, words as i32);
        self.code[pos..pos + 4].copy_from_slice(&inst.to_le_bytes());
        Ok(())
    }

    fn patch_cbz(&mut self, pos: usize, rt: u32, target: usize) -> Result<(), String> {
        let delta_bytes = target as isize - pos as isize;
        let words = delta_bytes / 4;
        if !(-(1 << 18)..(1 << 18)).contains(&words) {
            return Err("codegen (aarch64): CBZ target out of ±1MB range".to_string());
        }
        let inst = enc_cbz(rt, words as i32);
        self.code[pos..pos + 4].copy_from_slice(&inst.to_le_bytes());
        Ok(())
    }

    fn patch_cbnz(&mut self, pos: usize, rt: u32, target: usize) -> Result<(), String> {
        let delta_bytes = target as isize - pos as isize;
        let words = delta_bytes / 4;
        if !(-(1 << 18)..(1 << 18)).contains(&words) {
            return Err("codegen (aarch64): CBNZ target out of ±1MB range".to_string());
        }
        let inst = enc_cbnz(rt, words as i32);
        self.code[pos..pos + 4].copy_from_slice(&inst.to_le_bytes());
        Ok(())
    }

    fn patch_calls(&mut self) -> Result<(), String> {
        for (pos, target) in &self.call_fixups {
            let target_off = *self
                .fn_offsets
                .get(target)
                .ok_or_else(|| format!("codegen (aarch64): unresolved function '{}'", target))?;
            let words = (target_off as isize - *pos as isize) / 4;
            if !(-(1 << 25)..(1 << 25)).contains(&words) {
                return Err(format!(
                    "codegen (aarch64): call to '{}' out of ±128MB BL range",
                    target
                ));
            }
            let inst = enc_bl(words as i32);
            self.code[*pos..*pos + 4].copy_from_slice(&inst.to_le_bytes());
        }
        Ok(())
    }

    fn patch_adrp_pair(
        &mut self,
        code_offset: usize,
        reg: u32,
        pc_vaddr: u64,
        target_vaddr: u64,
    ) -> Result<(), String> {
        let pc_page = pc_vaddr & !0xFFF;
        let target_page = target_vaddr & !0xFFF;
        let delta_pages = (target_page as i64 - pc_page as i64) >> 12;
        if !(-(1 << 20)..(1 << 20)).contains(&delta_pages) {
            return Err("codegen (aarch64): ADRP target exceeds ±4GB range".to_string());
        }
        let page_off = (target_vaddr & 0xFFF) as u32;
        let adrp = enc_adrp(reg, delta_pages as i32);
        let add = enc_add_imm(reg, reg, page_off, false);
        self.code[code_offset..code_offset + 4].copy_from_slice(&adrp.to_le_bytes());
        self.code[code_offset + 4..code_offset + 8].copy_from_slice(&add.to_le_bytes());
        Ok(())
    }

    fn patch_rodata_adrp_elf(&mut self, code_vaddr: u64, code_len: usize) -> Result<(), String> {
        let relocs = self.rodata_relocs.clone();
        for r in relocs {
            let pc_vaddr = code_vaddr + r.code_offset as u64;
            let target_vaddr = code_vaddr + code_len as u64 + r.rodata_offset as u64;
            self.patch_adrp_pair(r.code_offset, r.reg as u32, pc_vaddr, target_vaddr)?;
        }
        Ok(())
    }

    fn patch_bss_adrp_elf(&mut self, code_vaddr: u64, bss_vaddr: u64) -> Result<(), String> {
        let relocs = self.bss_relocs.clone();
        for (pos, reg) in relocs {
            let pc_vaddr = code_vaddr + pos as u64;
            self.patch_adrp_pair(pos, reg, pc_vaddr, bss_vaddr)?;
        }
        Ok(())
    }

    /// Compact AArch64 runtime helper `__word_print_i64(x0: i64, x1: add_nl)` (emitted ONLY if used).
    fn emit_runtime_print_i64(&mut self) {
        self.fn_offsets
            .insert("__word_print_i64".to_string(), self.code.len());
        // Leaf helper using 32-byte stack scratch buffer (no nested calls, uses only x0..x15).
        self.emit_u32(enc_sub_imm(SP, SP, 32, false));
        // x9 = end pointer = sp + 32, x10 = cursor = x9
        self.emit_u32(enc_add_imm(X9, SP, 32, false));
        self.emit_u32(enc_mov_reg(X10, X9));

        // If x1 != 0, append '\n'
        let skip_nl = self.emit_cbz_placeholder(X1);
        self.emit_u32(enc_sub_imm(X10, X10, 1, false));
        self.emit_u32(enc_movz(X11, b'\n' as u16, 0));
        self.emit_u32(enc_strb_uimm(X11, X10, 0));
        let after_nl = self.code.len();
        let _ = self.patch_cbz(skip_nl, X1, after_nl);

        // Track sign in x12 (1 if negative, 0 otherwise); compute unsigned magnitude in x0.
        self.emit_u32(enc_movz(X12, 0, 0));
        self.emit_u32(enc_cmp_imm(X0, 0));
        let not_neg = self.emit_b_cond_placeholder(COND_GE);
        self.emit_u32(enc_movz(X12, 1, 0));
        self.emit_u32(enc_sub_reg(X0, XZR, X0)); // works for i64::MIN too as unsigned u64!
        let after_neg = self.code.len();
        let _ = self.patch_b_cond(not_neg, COND_GE, after_neg);

        // Digit conversion loop: x13 = 10
        self.emit_u32(enc_movz(X13, 10, 0));
        let digit_loop = self.code.len();
        self.emit_u32(enc_udiv(X14, X0, X13)); // q = x0 / 10
        self.emit_u32(enc_msub(X15, X14, X13, X0)); // r = x0 - q * 10
        self.emit_u32(enc_add_imm(X15, X15, b'0' as u32, false));
        self.emit_u32(enc_sub_imm(X10, X10, 1, false));
        self.emit_u32(enc_strb_uimm(X15, X10, 0));
        self.emit_u32(enc_mov_reg(X0, X14));
        let back_words = ((digit_loop as isize - self.code.len() as isize) / 4) as i32;
        self.emit_u32(enc_cbnz(X0, back_words));

        // If negative, prepend '-'
        let skip_minus = self.emit_cbz_placeholder(X12);
        self.emit_u32(enc_sub_imm(X10, X10, 1, false));
        self.emit_u32(enc_movz(X11, b'-' as u16, 0));
        self.emit_u32(enc_strb_uimm(X11, X10, 0));
        let after_minus = self.code.len();
        let _ = self.patch_cbz(skip_minus, X12, after_minus);

        // write(1, x10, x9 - x10)
        self.emit_u32(enc_movz(X0, 1, 0));
        self.emit_u32(enc_mov_reg(X1, X10));
        self.emit_u32(enc_sub_reg(X2, X9, X10));
        self.emit_u32(enc_movz(X8, SYS_WRITE as u16, 0));
        self.emit_u32(enc_svc0());

        self.emit_u32(enc_add_imm(SP, SP, 32, false));
        self.emit_u32(enc_ret());
    }

    /// `__word_fs_open(x0=path_ptr, x1=path_len, x2=flags, x3=mode) -> fd_or_neg_errno`
    fn emit_runtime_fs_open(&mut self) {
        self.fn_offsets
            .insert("__word_fs_open".to_string(), self.code.len());
        // Fail-closed length validation: len < 0 -> -EINVAL (-22), len > 4095 -> -ENAMETOOLONG (-36)
        self.emit_u32(enc_cmp_imm(X1, 0));
        let bge_nonneg = self.emit_b_cond_placeholder(COND_GE);
        self.emit_mov_imm64(X0, (-22i64) as u64);
        self.emit_u32(enc_ret());
        let nonneg_off = self.code.len();
        let _ = self.patch_b_cond(bge_nonneg, COND_GE, nonneg_off);
        self.emit_u32(enc_cmp_imm(X1, 4095));
        let ble_ok = self.emit_b_cond_placeholder(COND_LE);
        self.emit_mov_imm64(X0, (-36i64) as u64);
        self.emit_u32(enc_ret());
        let ok_off = self.code.len();
        let _ = self.patch_b_cond(ble_ok, COND_LE, ok_off);

        self.emit_sp_sub(4096);

        // Copy X1 bytes from X0 to SP
        self.emit_u32(enc_mov_sp(X10, SP));
        let skip_copy = self.emit_cbz_placeholder(X1);
        self.emit_u32(enc_mov_reg(X9, X1));
        let loop_pos = self.code.len();
        self.emit_u32(enc_sub_imm(X9, X9, 1, false));
        self.emit_u32(enc_ldrb_reg(X11, X0, X9));
        self.emit_u32(enc_strb_reg(X11, X10, X9));
        let back = ((loop_pos as isize - self.code.len() as isize) / 4) as i32;
        self.emit_u32(enc_cbnz(X9, back));
        let after_copy = self.code.len();
        let _ = self.patch_cbz(skip_copy, X1, after_copy);
        // NUL terminator at [SP + X1]
        self.emit_u32(enc_strb_reg(XZR, X10, X1));

        // openat(AT_FDCWD=-100, SP, flags=X2, mode=X3) -> 56
        self.emit_mov_imm64(X0, (-100i64) as u64);
        self.emit_u32(enc_mov_reg(X1, X10));
        self.emit_u32(enc_movz(X8, SYS_OPENAT as u16, 0));
        self.emit_u32(enc_svc0());
        self.emit_sp_add(4096);
        self.emit_u32(enc_ret());
    }

    /// `__word_net_tcp_listen(x0=port) -> listen_fd_or_neg_errno`
    fn emit_runtime_net_tcp_listen(&mut self) {
        self.fn_offsets
            .insert("__word_net_tcp_listen".to_string(), self.code.len());
        // [sp+0..16]=sockaddr_in, [sp+16..20]=optval, [sp+24]=port, [sp+32]=fd
        self.emit_sp_sub(48);
        self.emit_u32(enc_str_uimm(X0, SP, 3)); // [sp + 24] = port

        // socket(AF_INET=2, SOCK_STREAM=1, 0) -> 198
        self.emit_u32(enc_movz(X0, 2, 0));
        self.emit_u32(enc_movz(X1, 1, 0));
        self.emit_u32(enc_movz(X2, 0, 0));
        self.emit_u32(enc_movz(X8, SYS_SOCKET as u16, 0));
        self.emit_u32(enc_svc0());
        self.emit_u32(enc_cmp_imm(X0, 0));
        let blt_sock_err = self.emit_b_cond_placeholder(COND_LT);
        self.emit_u32(enc_str_uimm(X0, SP, 4)); // [sp + 32] = fd

        // setsockopt(fd, SOL_SOCKET=1, SO_REUSEADDR=2, sp+16, 4) -> 208
        self.emit_u32(enc_movz(X9, 1, 0));
        self.emit_u32(enc_str_w_uimm(X9, SP, 4)); // [sp + 16] = 1u32
        self.emit_u32(enc_movz(X1, 1, 0));
        self.emit_u32(enc_movz(X2, 2, 0));
        self.emit_u32(enc_add_imm(X3, SP, 16, false));
        self.emit_u32(enc_movz(X4, 4, 0));
        self.emit_u32(enc_movz(X8, SYS_SETSOCKOPT as u16, 0));
        self.emit_u32(enc_svc0());
        self.emit_u32(enc_cmp_imm(X0, 0));
        let blt_opt_err = self.emit_b_cond_placeholder(COND_LT);

        // sockaddr_in at [sp + 0..16]
        self.emit_u32(enc_str_uimm(XZR, SP, 1)); // [sp + 8] = 0
        self.emit_u32(enc_movz(X9, 2, 0));
        self.emit_u32(enc_strh_uimm(X9, SP, 0)); // sin_family = AF_INET
        self.emit_u32(enc_ldr_uimm(X9, SP, 3)); // port
        self.emit_u32(enc_rev16_32(X9, X9)); // htons(port)
        self.emit_u32(enc_strh_uimm(X9, SP, 1)); // [sp + 2]
        self.emit_mov_imm64(X9, 0x0100_007F); // 127.0.0.1 in network byte order
        self.emit_u32(enc_str_w_uimm(X9, SP, 1)); // [sp + 4]

        // bind(fd, sp, 16) -> 200
        self.emit_u32(enc_ldr_uimm(X0, SP, 4));
        self.emit_u32(enc_mov_sp(X1, SP));
        self.emit_u32(enc_movz(X2, 16, 0));
        self.emit_u32(enc_movz(X8, SYS_BIND as u16, 0));
        self.emit_u32(enc_svc0());
        self.emit_u32(enc_cmp_imm(X0, 0));
        let blt_bind_err = self.emit_b_cond_placeholder(COND_LT);

        // listen(fd, 16) -> 201
        self.emit_u32(enc_ldr_uimm(X0, SP, 4));
        self.emit_u32(enc_movz(X1, 16, 0));
        self.emit_u32(enc_movz(X8, SYS_LISTEN as u16, 0));
        self.emit_u32(enc_svc0());
        self.emit_u32(enc_cmp_imm(X0, 0));
        let blt_listen_err = self.emit_b_cond_placeholder(COND_LT);

        // Success: return fd
        self.emit_u32(enc_ldr_uimm(X0, SP, 4));
        let b_ret = self.emit_b_placeholder();

        // Fail close
        let fail_close = self.code.len();
        let _ = self.patch_b_cond(blt_opt_err, COND_LT, fail_close);
        let _ = self.patch_b_cond(blt_bind_err, COND_LT, fail_close);
        let _ = self.patch_b_cond(blt_listen_err, COND_LT, fail_close);
        self.emit_u32(enc_mov_reg(X11, X0));
        self.emit_u32(enc_ldr_uimm(X0, SP, 4));
        self.emit_u32(enc_movz(X8, SYS_CLOSE as u16, 0));
        self.emit_u32(enc_svc0());
        self.emit_u32(enc_mov_reg(X0, X11));

        let ret_off = self.code.len();
        let _ = self.patch_b_cond(blt_sock_err, COND_LT, ret_off);
        let _ = self.patch_b(b_ret, ret_off);
        self.emit_sp_add(48);
        self.emit_u32(enc_ret());
    }

    /// `__word_net_tcp_connect(x0=ip_packed, x1=port) -> fd_or_neg_errno`
    fn emit_runtime_net_tcp_connect(&mut self) {
        self.fn_offsets
            .insert("__word_net_tcp_connect".to_string(), self.code.len());
        // [sp+0..16]=sockaddr_in, [sp+24]=ip_packed, [sp+32]=port, [sp+40]=fd
        self.emit_sp_sub(48);
        self.emit_u32(enc_str_uimm(X0, SP, 3)); // ip_packed
        self.emit_u32(enc_str_uimm(X1, SP, 4)); // port

        self.emit_u32(enc_movz(X0, 2, 0));
        self.emit_u32(enc_movz(X1, 1, 0));
        self.emit_u32(enc_movz(X2, 0, 0));
        self.emit_u32(enc_movz(X8, SYS_SOCKET as u16, 0));
        self.emit_u32(enc_svc0());
        self.emit_u32(enc_cmp_imm(X0, 0));
        let blt_sock_err = self.emit_b_cond_placeholder(COND_LT);
        self.emit_u32(enc_str_uimm(X0, SP, 5)); // [sp + 40] = fd

        // sockaddr_in at [sp + 0..16]
        self.emit_u32(enc_str_uimm(XZR, SP, 1));
        self.emit_u32(enc_movz(X9, 2, 0));
        self.emit_u32(enc_strh_uimm(X9, SP, 0));
        self.emit_u32(enc_ldr_uimm(X9, SP, 4)); // port
        self.emit_u32(enc_rev16_32(X9, X9)); // htons
        self.emit_u32(enc_strh_uimm(X9, SP, 1));
        self.emit_u32(enc_ldr_uimm(X9, SP, 3)); // ip_packed
        self.emit_u32(enc_rev_32(X9, X9)); // htonl
        self.emit_u32(enc_str_w_uimm(X9, SP, 1));

        // connect(fd, sp, 16) -> 203
        self.emit_u32(enc_ldr_uimm(X0, SP, 5));
        self.emit_u32(enc_mov_sp(X1, SP));
        self.emit_u32(enc_movz(X2, 16, 0));
        self.emit_u32(enc_movz(X8, SYS_CONNECT as u16, 0));
        self.emit_u32(enc_svc0());
        self.emit_u32(enc_cmp_imm(X0, 0));
        let blt_conn_err = self.emit_b_cond_placeholder(COND_LT);

        self.emit_u32(enc_ldr_uimm(X0, SP, 5));
        let b_ret = self.emit_b_placeholder();

        let fail_close = self.code.len();
        let _ = self.patch_b_cond(blt_conn_err, COND_LT, fail_close);
        self.emit_u32(enc_mov_reg(X11, X0));
        self.emit_u32(enc_ldr_uimm(X0, SP, 5));
        self.emit_u32(enc_movz(X8, SYS_CLOSE as u16, 0));
        self.emit_u32(enc_svc0());
        self.emit_u32(enc_mov_reg(X0, X11));

        let ret_off = self.code.len();
        let _ = self.patch_b_cond(blt_sock_err, COND_LT, ret_off);
        let _ = self.patch_b(b_ret, ret_off);
        self.emit_sp_add(48);
        self.emit_u32(enc_ret());
    }

    /// `__word_os_exec_sh(x0=cmd_ptr, x1=cmd_len) -> exit_code_or_neg_errno`
    fn emit_runtime_os_exec_sh(&mut self) {
        self.fn_offsets
            .insert("__word_os_exec_sh".to_string(), self.code.len());
        // Fail-closed length validation: len < 0 -> -EINVAL (-22), len > 4095 -> -E2BIG (-7)
        self.emit_u32(enc_cmp_imm(X1, 0));
        let bge_nonneg = self.emit_b_cond_placeholder(COND_GE);
        self.emit_mov_imm64(X0, (-22i64) as u64);
        self.emit_u32(enc_ret());
        let nonneg_off = self.code.len();
        let _ = self.patch_b_cond(bge_nonneg, COND_GE, nonneg_off);
        self.emit_u32(enc_cmp_imm(X1, 4095));
        let ble_ok = self.emit_b_cond_placeholder(COND_LE);
        self.emit_mov_imm64(X0, (-7i64) as u64);
        self.emit_u32(enc_ret());
        let ok_off = self.code.len();
        let _ = self.patch_b_cond(ble_ok, COND_LE, ok_off);

        self.emit_sp_sub(4176);

        // Copy cmd bytes to [SP + 0..] + NUL
        self.emit_u32(enc_mov_sp(X10, SP));
        let skip_copy = self.emit_cbz_placeholder(X1);
        self.emit_u32(enc_mov_reg(X9, X1));
        let loop_pos = self.code.len();
        self.emit_u32(enc_sub_imm(X9, X9, 1, false));
        self.emit_u32(enc_ldrb_reg(X11, X0, X9));
        self.emit_u32(enc_strb_reg(X11, X10, X9));
        let back = ((loop_pos as isize - self.code.len() as isize) / 4) as i32;
        self.emit_u32(enc_cbnz(X9, back));
        let after_copy = self.code.len();
        let _ = self.patch_cbz(skip_copy, X1, after_copy);
        self.emit_u32(enc_strb_reg(XZR, X10, X1));

        // X12 = SP + 4096 (single ADD with shift12 = true!)
        self.emit_u32(enc_add_imm(X12, SP, 1, true));
        self.emit_mov_imm64(X9, u64::from_le_bytes(*b"/bin/sh\0"));
        self.emit_u32(enc_str_uimm(X9, X12, 0)); // [X12 + 0] = "/bin/sh\0"
        self.emit_mov_imm64(X9, u64::from_le_bytes(*b"-c\0\0\0\0\0\0"));
        self.emit_u32(enc_str_uimm(X9, X12, 1)); // [X12 + 8] = "-c\0"
        // argv at [X12 + 16..48]
        self.emit_u32(enc_str_uimm(X12, X12, 2)); // argv[0] = &"/bin/sh"
        self.emit_u32(enc_add_imm(X9, X12, 8, false));
        self.emit_u32(enc_str_uimm(X9, X12, 3)); // argv[1] = &"-c"
        self.emit_u32(enc_str_uimm(X10, X12, 4)); // argv[2] = cmd_buf
        self.emit_u32(enc_str_uimm(XZR, X12, 5)); // argv[3] = NULL
        self.emit_u32(enc_str_uimm(XZR, X12, 6)); // envp[0] = NULL
        self.emit_u32(enc_str_uimm(XZR, X12, 7)); // status = 0

        // clone(SIGCHLD=17, 0, 0, 0, 0) -> 220
        self.emit_u32(enc_movz(X0, 17, 0));
        self.emit_u32(enc_movz(X1, 0, 0));
        self.emit_u32(enc_movz(X2, 0, 0));
        self.emit_u32(enc_movz(X3, 0, 0));
        self.emit_u32(enc_movz(X4, 0, 0));
        self.emit_u32(enc_movz(X8, SYS_CLONE as u16, 0));
        self.emit_u32(enc_svc0());
        self.emit_u32(enc_cmp_imm(X0, 0));
        let blt_clone_err = self.emit_b_cond_placeholder(COND_LT);
        let cbnz_parent = self.emit_cbnz_placeholder(X0);

        // Child: execve("/bin/sh", argv, envp) -> 221; _exit(127) -> 94
        self.emit_u32(enc_add_imm(X12, SP, 1, true));
        self.emit_u32(enc_mov_reg(X0, X12));
        self.emit_u32(enc_add_imm(X1, X12, 16, false));
        self.emit_u32(enc_add_imm(X2, X12, 48, false));
        self.emit_u32(enc_movz(X8, SYS_EXECVE as u16, 0));
        self.emit_u32(enc_svc0());
        self.emit_u32(enc_movz(X0, 127, 0));
        self.emit_u32(enc_movz(X8, SYS_EXIT_GROUP as u16, 0));
        self.emit_u32(enc_svc0());

        // Parent: wait4(pid, &status, 0, 0) -> 260
        let parent_off = self.code.len();
        let _ = self.patch_cbnz(cbnz_parent, X0, parent_off);
        self.emit_u32(enc_add_imm(X12, SP, 1, true));
        self.emit_u32(enc_add_imm(X1, X12, 56, false));
        self.emit_u32(enc_movz(X2, 0, 0));
        self.emit_u32(enc_movz(X3, 0, 0));
        self.emit_u32(enc_movz(X8, SYS_WAIT4 as u16, 0));
        self.emit_u32(enc_svc0());
        self.emit_u32(enc_cmp_imm(X0, 0));
        let blt_wait_err = self.emit_b_cond_placeholder(COND_LT);
        self.emit_u32(enc_add_imm(X12, SP, 1, true));
        self.emit_u32(enc_ldr_w_uimm(X0, X12, 14)); // dword at [X12 + 56]
        // Decode wait4 status: if (status & 0x7f) != 0 => 128 + (status & 0x7f); else (status >> 8) & 0xff
        self.emit_u32(enc_and_0x7f(X9, X0));
        let cbz_exited = self.emit_cbz_placeholder(X9);
        self.emit_u32(enc_add_imm(X0, X9, 128, false));
        let b_ret = self.emit_b_placeholder();
        let exited_off = self.code.len();
        let _ = self.patch_cbz(cbz_exited, X9, exited_off);
        self.emit_u32(enc_lsr_imm(X0, X0, 8));
        self.emit_u32(enc_and_u8(X0, X0));

        let ret_off = self.code.len();
        let _ = self.patch_b_cond(blt_clone_err, COND_LT, ret_off);
        let _ = self.patch_b_cond(blt_wait_err, COND_LT, ret_off);
        let _ = self.patch_b(b_ret, ret_off);
        self.emit_sp_add(4176);
        self.emit_u32(enc_ret());
    }

    fn try_eval_const(&self, expr: &Expr, ctx: &FnCtx) -> Option<i64> {
        eval_checked_const_i64(expr, &self.scalar_enums, &self.consts, &|name| {
            if ctx.vars.contains_key(name) {
                Some(None)
            } else {
                None
            }
        })
    }

    fn resolve_str_literal<'a>(&'a self, expr: &'a Expr, ctx: &FnCtx) -> Option<&'a str> {
        match &expr.kind {
            ExprKind::Str(s) => Some(s.as_str()),
            ExprKind::Var(name) if !ctx.vars.contains_key(name) => self.consts.get_str(name),
            _ => None,
        }
    }

    fn infer_expr_type(&self, expr: &Expr, ctx: &FnCtx) -> Option<Type> {
        infer_expr_type_with_env(expr, &self.fn_map, &ctx.var_types, &self.layouts, &self.consts)
    }

    fn is_trivial_leaf_expr(&self, expr: &Expr, ctx: &FnCtx) -> bool {
        if self.try_eval_const(expr, ctx).is_some() {
            return true;
        }
        match &expr.kind {
            ExprKind::Var(n) => matches!(ctx.vars.get(n), Some(VarLoc::Reg(_))),
            ExprKind::UnOp(_, inner) => self.is_leaf_atom(inner, ctx),
            ExprKind::BinOp(op, l, r) => {
                !matches!(op, BinOp::And | BinOp::Or)
                    && self.is_leaf_atom(l, ctx)
                    && self.is_leaf_atom(r, ctx)
            }
            _ => false,
        }
    }

    fn is_leaf_atom(&self, expr: &Expr, ctx: &FnCtx) -> bool {
        if self.try_eval_const(expr, ctx).is_some() {
            return true;
        }
        matches!(&expr.kind, ExprKind::Var(n) if matches!(ctx.vars.get(n), Some(VarLoc::Reg(_))))
    }

    fn emit_leaf_atom_into(&mut self, expr: &Expr, dst: u32, ctx: &FnCtx) {
        if let Some(cv) = self.try_eval_const(expr, ctx) {
            self.emit_mov_imm64(dst, cv as u64);
            return;
        }
        if let ExprKind::Var(n) = &expr.kind {
            if let Some(VarLoc::Reg(r)) = ctx.vars.get(n) {
                if *r != dst {
                    self.emit_u32(enc_mov_reg(dst, *r));
                }
                if ctx.var_types.get(n) == Some(&Type::U8) {
                    self.emit_u32(enc_and_u8(dst, dst));
                } else if ctx.var_types.get(n) == Some(&Type::Bool) {
                    self.emit_u32(enc_and_u8(dst, dst));
                    self.emit_u32(enc_cmp_imm(dst, 0));
                    self.emit_u32(enc_cset(dst, COND_NE));
                }
            }
        }
    }

    fn compile_fn(&mut self, f: &FnDecl) -> Result<(), String> {
        self.fn_offsets.insert(f.name.clone(), self.code.len());

        let has_sret = self.layouts.is_aggregate_type(&f.ret_ty);
        // Ultra-compact leaf fast path for trivial 1-return functions (e.g. `ret 42;` or `ret a + b;` -> 8 bytes!).
        let can_try_leaf = f.params.len() <= 8
            && !has_sret
            && !matches!(f.ret_ty, Type::Slice(_))
            && f.params.iter().all(|p| {
                !self.layouts.is_aggregate_type(&p.ty) && !matches!(p.ty, Type::Slice(_))
            })
            && f.body.len() == 1
            && matches!(f.body[0].kind, StmtKind::Return(_));

        if can_try_leaf {
            let mut leaf_ctx = FnCtx::new(true, f.ret_ty.clone());
            for (i, p) in f.params.iter().enumerate() {
                leaf_ctx.vars.insert(p.name.clone(), VarLoc::Reg(i as u32));
                leaf_ctx.var_types.insert(p.name.clone(), p.ty.clone());
            }
            if let StmtKind::Return(ref ret_expr) = f.body[0].kind {
                if self.is_trivial_leaf_expr(ret_expr, &leaf_ctx) {
                    self.compile_trivial_leaf_expr(ret_expr, &leaf_ctx);
                    if f.ret_ty == Type::U8 {
                        self.emit_u32(enc_and_u8(X0, X0));
                    }
                    self.emit_u32(enc_ret());
                    return Ok(());
                }
            }
        }

        // General AAPCS64 frame path: `stp x29, x30, [sp, #-16]!; mov x29, sp; sub sp, sp, #frame`
        let mut ctx = FnCtx::new(false, f.ret_ty.clone());

        // Compute AAPCS64 incoming parameter locations (optional sret in x0, then params in x0..x7 + stack).
        enum IncomingParam {
            ScalarReg(u32),
            ScalarStack(i32),
            SliceRegs(u32, u32),
            SliceStack(i32),
        }
        let mut incoming: Vec<(String, Type, IncomingParam)> =
            Vec::with_capacity(f.params.len() + 1);
        let mut reg_idx: usize = 0;
        let mut stack_off: i32 = 0;

        if has_sret {
            ctx.alloc_scalar("__word_sret");
            incoming.push((
                "__word_sret".to_string(),
                Type::I64,
                IncomingParam::ScalarReg(0),
            ));
            reg_idx = 1;
        }

        for p in &f.params {
            ctx.var_types.insert(p.name.clone(), p.ty.clone());
            if matches!(p.ty, Type::Slice(_)) {
                ctx.alloc_local_slice(&p.name);
                if reg_idx + 2 <= 8 {
                    incoming.push((
                        p.name.clone(),
                        p.ty.clone(),
                        IncomingParam::SliceRegs(reg_idx as u32, (reg_idx + 1) as u32),
                    ));
                    reg_idx += 2;
                } else {
                    reg_idx = 8;
                    incoming.push((
                        p.name.clone(),
                        p.ty.clone(),
                        IncomingParam::SliceStack(16 + stack_off),
                    ));
                    stack_off += 16;
                }
            } else if reg_idx < 8 {
                ctx.alloc_scalar(&p.name);
                incoming.push((
                    p.name.clone(),
                    p.ty.clone(),
                    IncomingParam::ScalarReg(reg_idx as u32),
                ));
                reg_idx += 1;
            } else {
                let caller_disp = 16 + stack_off;
                if matches!(p.ty, Type::U8 | Type::Bool) {
                    // Allocate a dedicated local frame slot instead of overwriting caller's stack area.
                    ctx.alloc_scalar(&p.name);
                } else {
                    ctx.vars
                        .insert(p.name.clone(), VarLoc::Scalar(caller_disp));
                }
                incoming.push((
                    p.name.clone(),
                    p.ty.clone(),
                    IncomingParam::ScalarStack(caller_disp),
                ));
                stack_off += 8;
            }
        }

        // Pre-allocate all local `let` variables, match arm bindings, and rvalue temps in deterministic AST order.
        self.prealloc_locals(&f.body, &mut ctx)?;

        let frame_size = ctx.frame_size();

        // Standard AAPCS64 prologue
        self.emit_u32(enc_stp_pre(FP, LR, SP, -2)); // stp x29, x30, [sp, #-16]!
        self.emit_u32(enc_mov_sp(FP, SP)); // mov x29, sp
        self.emit_sp_sub(frame_size);

        // Spill incoming register params (and copy stack-passed slices & u8/bools) into local frame slots.
        for (pname, pty, inc) in &incoming {
            match inc {
                IncomingParam::ScalarReg(r) => {
                    if *pty == Type::U8 {
                        self.emit_u32(enc_and_u8(*r, *r));
                    } else if *pty == Type::Bool {
                        self.emit_u32(enc_and_u8(*r, *r));
                        self.emit_u32(enc_cmp_imm(*r, 0));
                        self.emit_u32(enc_cset(*r, COND_NE));
                    }
                    if let Some(VarLoc::Scalar(disp)) = ctx.vars.get(pname) {
                        self.emit_store_fp(*disp, *r, 8);
                    }
                }
                IncomingParam::ScalarStack(caller_disp) => {
                    if *pty == Type::U8 {
                        if let Some(VarLoc::Scalar(local_disp)) = ctx.vars.get(pname) {
                            self.emit_load_fp(X9, *caller_disp, 1);
                            self.emit_store_fp(*local_disp, X9, 8);
                        }
                    } else if *pty == Type::Bool {
                        if let Some(VarLoc::Scalar(local_disp)) = ctx.vars.get(pname) {
                            self.emit_load_fp(X9, *caller_disp, 1);
                            self.emit_u32(enc_and_u8(X9, X9));
                            self.emit_u32(enc_cmp_imm(X9, 0));
                            self.emit_u32(enc_cset(X9, COND_NE));
                            self.emit_store_fp(*local_disp, X9, 8);
                        }
                    }
                }
                IncomingParam::SliceRegs(r_ptr, r_len) => {
                    if let Some(VarLoc::LocalSlice(disp)) = ctx.vars.get(pname) {
                        self.emit_store_fp(*disp, *r_ptr, 8);
                        self.emit_store_fp(*disp + 8, *r_len, 8);
                    }
                }
                IncomingParam::SliceStack(caller_disp) => {
                    if let Some(VarLoc::LocalSlice(disp)) = ctx.vars.get(pname) {
                        self.emit_load_fp(X9, *caller_disp, 8);
                        self.emit_store_fp(*disp, X9, 8);
                        self.emit_load_fp(X9, *caller_disp + 8, 8);
                        self.emit_store_fp(*disp + 8, X9, 8);
                    }
                }
            }
        }

        for stmt in &f.body {
            self.compile_stmt(stmt, &mut ctx)?;
        }

        if !matches!(f.body.last().map(|s| &s.kind), Some(StmtKind::Return(_))) {
            if has_sret {
                self.emit_load_var_into("__word_sret", X0, &ctx)?;
            } else {
                self.emit_u32(enc_movz(X0, 0, 0));
            }
            self.emit_epilogue(&ctx);
        }

        Ok(())
    }

    fn compile_trivial_leaf_expr(&mut self, expr: &Expr, ctx: &FnCtx) {
        if let Some(cv) = self.try_eval_const(expr, ctx) {
            self.emit_mov_imm64(X0, cv as u64);
            return;
        }
        match &expr.kind {
            ExprKind::Var(_) => self.emit_leaf_atom_into(expr, X0, ctx),
            ExprKind::UnOp(UnOp::Neg, inner) => {
                self.emit_leaf_atom_into(inner, X0, ctx);
                self.emit_u32(enc_sub_reg(X0, XZR, X0));
            }
            ExprKind::UnOp(UnOp::Not, inner) => {
                self.emit_leaf_atom_into(inner, X0, ctx);
                self.emit_u32(enc_cmp_imm(X0, 0));
                self.emit_u32(enc_cset(X0, COND_EQ));
            }
            ExprKind::BinOp(op, l, r) => {
                // Pick register operands directly without clobbering!
                let lhs_reg = if let ExprKind::Var(n) = &l.kind {
                    if !matches!(ctx.var_types.get(n), Some(Type::U8 | Type::Bool)) {
                        if let Some(VarLoc::Reg(reg)) = ctx.vars.get(n) {
                            Some(*reg)
                        } else {
                            None
                        }
                    } else {
                        None
                    }
                } else {
                    None
                };
                let rhs_reg = if let ExprKind::Var(n) = &r.kind {
                    if !matches!(ctx.var_types.get(n), Some(Type::U8 | Type::Bool)) {
                        if let Some(VarLoc::Reg(reg)) = ctx.vars.get(n) {
                            Some(*reg)
                        } else {
                            None
                        }
                    } else {
                        None
                    }
                } else {
                    None
                };
                let lr = match lhs_reg {
                    Some(reg) => reg,
                    None => {
                        self.emit_leaf_atom_into(l, X9, ctx);
                        X9
                    }
                };
                let rr = match rhs_reg {
                    Some(reg) => reg,
                    None => {
                        self.emit_leaf_atom_into(r, X10, ctx);
                        X10
                    }
                };
                self.emit_binop_regs(*op, X0, lr, rr);
            }
            _ => unreachable!(),
        }
    }

    fn prealloc_expr(&self, e: &Expr, ctx: &mut FnCtx) -> Result<(), String> {
        match &e.kind {
            ExprKind::BinOp(_, l, r) => {
                self.prealloc_expr(l, ctx)?;
                self.prealloc_expr(r, ctx)?;
            }
            ExprKind::UnOp(_, x)
            | ExprKind::FieldAccess(x, _)
            | ExprKind::ArrayRepeat(x, _)
            | ExprKind::ArrayRepeatConst(x, _) => self.prealloc_expr(x, ctx)?,
            ExprKind::Index(a, i) => {
                self.prealloc_expr(a, ctx)?;
                self.prealloc_expr(i, ctx)?;
            }
            ExprKind::ArrayLit(xs) => {
                for x in xs {
                    self.prealloc_expr(x, ctx)?;
                }
            }
            ExprKind::StructLit { name, fields } => {
                let key = e as *const Expr as usize;
                if !ctx.temp_slots.contains_key(&key) {
                    let sz = self.layouts.type_size(&Type::Struct(name.clone()))?;
                    let disp = ctx.alloc_raw_bytes(sz)?;
                    ctx.temp_slots.insert(key, disp);
                }
                for (_, v) in fields {
                    self.prealloc_expr(v, ctx)?;
                }
                if let Some(decl) = self.layouts.struct_decls.get(name) {
                    for d in decl.defaults.iter().flatten() {
                        self.prealloc_expr(d, ctx)?;
                    }
                }
            }
            ExprKind::EnumVariant {
                enum_name, payload, ..
            } => {
                if self.layouts.is_payload_enum(enum_name) {
                    let key = e as *const Expr as usize;
                    if !ctx.temp_slots.contains_key(&key) {
                        let sz = self.layouts.type_size(&Type::Enum(enum_name.clone()))?;
                        let disp = ctx.alloc_raw_bytes(sz)?;
                        ctx.temp_slots.insert(key, disp);
                    }
                }
                if let Some(p) = payload {
                    self.prealloc_expr(p, ctx)?;
                }
            }
            ExprKind::Call { callee, args } => {
                if let Some(target_fn) = self.fn_map.get(callee) {
                    if self.layouts.is_aggregate_type(&target_fn.ret_ty) {
                        let key = e as *const Expr as usize;
                        if !ctx.temp_slots.contains_key(&key) {
                            let sz = self.layouts.type_size(&target_fn.ret_ty)?;
                            let disp = ctx.alloc_raw_bytes(sz)?;
                            ctx.temp_slots.insert(key, disp);
                        }
                    }
                }
                for a in args {
                    self.prealloc_expr(a, ctx)?;
                }
            }
            _ => {}
        }
        Ok(())
    }

    fn prealloc_let_slot(
        &self,
        stmt_key: usize,
        name: &str,
        eff_ty: &Type,
        ctx: &mut FnCtx,
    ) -> Result<(), String> {
        let is_shadowing = ctx.var_types.contains_key(name);
        let is_scalar =
            !self.layouts.is_aggregate_type(eff_ty) && !matches!(eff_ty, Type::Slice(_));
        let loc = if !is_shadowing {
            match ctx.vars.get(name).cloned() {
                None => match eff_ty {
                    Type::Array(_, _) => {
                        let sz = self.layouts.type_size(eff_ty)?;
                        VarLoc::LocalArray(ctx.alloc_local_array(name, sz)?)
                    }
                    t if self.layouts.is_aggregate_type(t) => {
                        let sz = self.layouts.type_size(t)?;
                        VarLoc::LocalStruct(ctx.alloc_local_struct(name, sz)?)
                    }
                    Type::Slice(_) => VarLoc::LocalSlice(ctx.alloc_local_slice(name)),
                    _ => VarLoc::Scalar(ctx.alloc_scalar(name)),
                },
                Some(existing) if is_scalar && matches!(existing, VarLoc::Scalar(d) if d < 0) => {
                    existing
                }
                Some(_) => match eff_ty {
                    Type::Array(_, _) => {
                        let sz = self.layouts.type_size(eff_ty)?;
                        VarLoc::LocalArray(ctx.alloc_raw_bytes(sz)?)
                    }
                    t if self.layouts.is_aggregate_type(t) => {
                        let sz = self.layouts.type_size(t)?;
                        VarLoc::LocalStruct(ctx.alloc_raw_bytes(sz)?)
                    }
                    Type::Slice(_) => VarLoc::LocalSlice(ctx.alloc_raw_slice()),
                    _ => VarLoc::Scalar(ctx.alloc_raw_scalar()),
                },
            }
        } else {
            match eff_ty {
                Type::Array(_, _) => {
                    let sz = self.layouts.type_size(eff_ty)?;
                    VarLoc::LocalArray(ctx.alloc_raw_bytes(sz)?)
                }
                t if self.layouts.is_aggregate_type(t) => {
                    let sz = self.layouts.type_size(t)?;
                    VarLoc::LocalStruct(ctx.alloc_raw_bytes(sz)?)
                }
                Type::Slice(_) => VarLoc::LocalSlice(ctx.alloc_raw_slice()),
                _ => VarLoc::Scalar(ctx.alloc_raw_scalar()),
            }
        };
        ctx.let_slots.insert(stmt_key, loc);
        Ok(())
    }

    fn prealloc_match_arms(&self, arms: &[MatchArm], ctx: &mut FnCtx) -> Result<(), String> {
        let saved_var_types = ctx.var_types.clone();
        for a in arms {
            ctx.var_types = saved_var_types.clone();
            if let Some(ref p) = a.pattern {
                if !matches!(p.kind, ExprKind::EnumVariant { .. }) {
                    self.prealloc_expr(p, ctx)?;
                }
            }
            if let Some((bname, bty)) = resolve_match_arm_binding_type(a, &self.layouts) {
                let arm_key = a as *const MatchArm as usize;
                let slot = match &bty {
                    Type::Array(_, _) => {
                        let sz = self.layouts.type_size(&bty)?;
                        VarLoc::LocalArray(ctx.alloc_raw_bytes(sz)?)
                    }
                    ty if self.layouts.is_aggregate_type(ty) => {
                        let sz = self.layouts.type_size(ty)?;
                        VarLoc::LocalStruct(ctx.alloc_raw_bytes(sz)?)
                    }
                    Type::Slice(_) => VarLoc::LocalSlice(ctx.alloc_raw_slice()),
                    _ => VarLoc::Scalar(ctx.alloc_raw_scalar()),
                };
                ctx.arm_slots.insert(arm_key, slot);
                ctx.var_types.insert(bname, bty);
            }
            self.prealloc_locals(&a.body, ctx)?;
        }
        ctx.var_types = saved_var_types;
        Ok(())
    }

    fn prealloc_locals(&self, stmts: &[Stmt], ctx: &mut FnCtx) -> Result<(), String> {
        for s in stmts {
            match &s.kind {
                StmtKind::Let {
                    name, ty, value, ..
                } => {
                    let eff_ty = infer_effective_let_type(
                        ty,
                        value,
                        &self.fn_map,
                        &ctx.var_types,
                        &self.layouts,
                        &self.consts,
                    );
                    self.prealloc_expr(value, ctx)?;
                    let stmt_key = s as *const Stmt as usize;
                    self.prealloc_let_slot(stmt_key, name, &eff_ty, ctx)?;
                    ctx.var_types.insert(name.clone(), eff_ty);
                }
                StmtKind::LetMatch {
                    name,
                    ty,
                    scrutinee,
                    arms,
                    ..
                } => {
                    let eff_ty = infer_effective_let_match_type(
                        ty,
                        arms,
                        &self.fn_map,
                        &ctx.var_types,
                        &self.layouts,
                        &self.consts,
                    );
                    self.prealloc_expr(scrutinee, ctx)?;
                    self.prealloc_match_arms(arms, ctx)?;
                    let stmt_key = s as *const Stmt as usize;
                    self.prealloc_let_slot(stmt_key, name, &eff_ty, ctx)?;
                    ctx.var_types.insert(name.clone(), eff_ty);
                }
                StmtKind::Assign { name, value } => {
                    if let Some(ty) = ctx.var_types.get(name).cloned() {
                        if self.layouts.is_aggregate_type(&ty) {
                            let key = s as *const Stmt as usize;
                            if !ctx.temp_slots.contains_key(&key) {
                                let sz = self.layouts.type_size(&ty)?;
                                let disp = ctx.alloc_raw_bytes(sz)?;
                                ctx.temp_slots.insert(key, disp);
                            }
                        }
                    }
                    self.prealloc_expr(value, ctx)?;
                }
                StmtKind::FieldAssign {
                    target,
                    fields,
                    value,
                } => {
                    if let Some(base_ty) = ctx.var_types.get(target).cloned() {
                        if let Ok((_, final_ty)) = self.layouts.resolve_field_chain(&base_ty, fields)
                        {
                            if self.layouts.is_aggregate_type(&final_ty) {
                                let key = s as *const Stmt as usize;
                                if !ctx.temp_slots.contains_key(&key) {
                                    let sz = self.layouts.type_size(&final_ty)?;
                                    let disp = ctx.alloc_raw_bytes(sz)?;
                                    ctx.temp_slots.insert(key, disp);
                                }
                            }
                        }
                    }
                    self.prealloc_expr(value, ctx)?;
                }
                StmtKind::IndexAssign { index, value, .. } => {
                    self.prealloc_expr(index, ctx)?;
                    self.prealloc_expr(value, ctx)?;
                }
                StmtKind::If {
                    cond,
                    then_body,
                    else_body,
                } => {
                    self.prealloc_expr(cond, ctx)?;
                    let saved_var_types = ctx.var_types.clone();
                    self.prealloc_locals(then_body, ctx)?;
                    ctx.var_types = saved_var_types.clone();
                    self.prealloc_locals(else_body, ctx)?;
                    ctx.var_types = saved_var_types;
                }
                StmtKind::Match { scrutinee, arms } => {
                    self.prealloc_expr(scrutinee, ctx)?;
                    self.prealloc_match_arms(arms, ctx)?;
                }
                StmtKind::While { cond, body, .. } => {
                    self.prealloc_expr(cond, ctx)?;
                    let saved_var_types = ctx.var_types.clone();
                    self.prealloc_locals(body, ctx)?;
                    ctx.var_types = saved_var_types;
                }
                StmtKind::Return(e) | StmtKind::Expr(e) => {
                    self.prealloc_expr(e, ctx)?;
                }
                _ => {}
            }
        }
        Ok(())
    }

    fn emit_epilogue(&mut self, ctx: &FnCtx) {
        if !ctx.is_leaf_noframe {
            self.emit_u32(enc_mov_sp(SP, FP));
            self.emit_u32(enc_ldp_post(FP, LR, SP, 2)); // ldp x29, x30, [sp], #16
        }
        self.emit_u32(enc_ret());
    }

    fn var_dest_addr(&self, name: &str, ctx: &FnCtx) -> Result<DestAddr, String> {
        match ctx.vars.get(name) {
            Some(VarLoc::LocalArray(d))
            | Some(VarLoc::LocalStruct(d))
            | Some(VarLoc::LocalSlice(d)) => Ok(DestAddr::Fp(*d)),
            Some(VarLoc::Scalar(d)) => {
                if name == "__word_sret"
                    || ctx
                        .var_types
                        .get(name)
                        .is_some_and(|t| self.layouts.is_aggregate_type(t))
                {
                    Ok(DestAddr::IndirectFp(*d, 0))
                } else {
                    Ok(DestAddr::Fp(*d))
                }
            }
            _ => Err(format!("codegen (aarch64): unknown variable '{}'", name)),
        }
    }

    fn emit_load_var_into(&mut self, name: &str, dst: u32, ctx: &FnCtx) -> Result<(), String> {
        match ctx.vars.get(name) {
            Some(VarLoc::Reg(r)) => {
                if *r != dst {
                    self.emit_u32(enc_mov_reg(dst, *r));
                }
                Ok(())
            }
            Some(VarLoc::Scalar(disp)) => {
                self.emit_load_fp(dst, *disp, 8);
                Ok(())
            }
            Some(VarLoc::LocalArray(disp)) | Some(VarLoc::LocalStruct(disp)) => {
                self.emit_add_disp(dst, FP, *disp);
                Ok(())
            }
            Some(VarLoc::LocalSlice(disp)) => {
                self.emit_load_fp(dst, *disp, 8); // ptr
                Ok(())
            }
            None => {
                if let Some(cv) = self.consts.get_i64(name) {
                    self.emit_mov_imm64(dst, cv as u64);
                    Ok(())
                } else if let Some(s) = self.consts.get_str(name).map(|s| s.to_string()) {
                    let off = self.intern_string(&s);
                    self.emit_load_rodata_addr(dst, off);
                    Ok(())
                } else {
                    Err(format!("codegen (aarch64): unknown variable '{}'", name))
                }
            }
        }
    }

    fn emit_store_var(&mut self, name: &str, ctx: &FnCtx) -> Result<(), String> {
        match ctx.vars.get(name) {
            Some(VarLoc::Scalar(disp)) => {
                self.emit_store_fp(*disp, X0, 8);
                Ok(())
            }
            _ => Err(format!(
                "codegen (aarch64): cannot assign scalar to '{}'",
                name
            )),
        }
    }

    fn emit_base_ptr_of_indexable(
        &mut self,
        expr: &Expr,
        arr_ty: &Type,
        ctx: &mut FnCtx,
    ) -> Result<(), String> {
        if let ExprKind::Var(name) = &expr.kind {
            return self.emit_load_var_into(name, X0, ctx);
        }
        if matches!(arr_ty, Type::Slice(_)) {
            self.compile_slice_expr(expr, ctx)?; // ptr in X0
            return Ok(());
        }
        self.compile_expr(expr, ctx)
    }

    fn emit_init_at_dest(
        &mut self,
        dest: DestAddr,
        ty: &Type,
        value: &Expr,
        ctx: &mut FnCtx,
    ) -> Result<(), String> {
        match ty {
            Type::U8 => {
                self.compile_expr(value, ctx)?;
                self.emit_u32(enc_and_u8(X0, X0));
                self.emit_store_reg_to_dest(dest, X0, 1);
                Ok(())
            }
            Type::Slice(_) => {
                self.compile_slice_expr(value, ctx)?;
                self.emit_store_slice_to_dest(dest);
                Ok(())
            }
            Type::Array(elem, len) => {
                let esize = self.layouts.type_size(elem)?;
                match &value.kind {
                    ExprKind::ArrayLit(elems) => {
                        for (i, el) in elems.iter().enumerate() {
                            let off = (i as i32)
                                .checked_mul(esize)
                                .ok_or_else(|| "codegen (aarch64): array offset overflow".to_string())?;
                            self.emit_init_at_dest(dest.offset(off), elem, el, ctx)?;
                        }
                        if elems.len() < *len {
                            let start = (elems.len() as i32) * esize;
                            let rem = ((*len - elems.len()) as i32) * esize;
                            self.emit_zero_dest(dest.offset(start), rem);
                        }
                        Ok(())
                    }
                    ExprKind::ArrayRepeat(val_expr, count) => {
                        if *count == 0 {
                            return Ok(());
                        }
                        if **elem == Type::U8 {
                            self.compile_expr(val_expr, ctx)?;
                            self.emit_u32(enc_and_u8(X0, X0));
                            self.emit_addr_of_dest(X12, dest);
                            self.emit_mov_imm64(X13, *count as u64);
                            let loop_pos = self.code.len();
                            self.emit_u32(enc_sub_imm(X13, X13, 1, false));
                            self.emit_u32(enc_strb_reg(X0, X12, X13));
                            let back = ((loop_pos as isize - self.code.len() as isize) / 4) as i32;
                            self.emit_u32(enc_cbnz(X13, back));
                        } else if self.layouts.is_scalar8_type(elem) {
                            self.compile_expr(val_expr, ctx)?;
                            self.emit_addr_of_dest(X12, dest);
                            self.emit_mov_imm64(X13, *count as u64);
                            let loop_pos = self.code.len();
                            self.emit_u32(enc_sub_imm(X13, X13, 1, false));
                            self.emit_u32(enc_str_reg(X0, X12, X13, true));
                            let back = ((loop_pos as isize - self.code.len() as isize) / 4) as i32;
                            self.emit_u32(enc_cbnz(X13, back));
                        } else if matches!(**elem, Type::Slice(_)) {
                            self.compile_slice_expr(val_expr, ctx)?;
                            self.emit_addr_of_dest(X12, dest);
                            self.emit_mov_imm64(X13, *count as u64);
                            let loop_pos = self.code.len();
                            self.emit_u32(enc_str_uimm(X0, X12, 0));
                            self.emit_u32(enc_str_uimm(X1, X12, 1));
                            self.emit_u32(enc_add_imm(X12, X12, 16, false));
                            self.emit_u32(enc_sub_imm(X13, X13, 1, false));
                            let back = ((loop_pos as isize - self.code.len() as isize) / 4) as i32;
                            self.emit_u32(enc_cbnz(X13, back));
                        } else {
                            // Init element 0, then replicate across elements 1..count.
                            self.emit_init_at_dest(dest, elem, val_expr, ctx)?;
                            if *count > 1 && esize > 0 {
                                self.emit_addr_of_dest(X11, dest);
                                self.emit_add_disp(X12, X11, esize);
                                self.emit_mov_imm64(X10, (*count - 1) as u64);
                                let outer_pos = self.code.len();
                                self.emit_mov_imm64(X13, esize as u64);
                                let inner_pos = self.code.len();
                                self.emit_u32(enc_sub_imm(X13, X13, 1, false));
                                self.emit_u32(enc_ldrb_reg(X14, X11, X13));
                                self.emit_u32(enc_strb_reg(X14, X12, X13));
                                let back_inner =
                                    ((inner_pos as isize - self.code.len() as isize) / 4) as i32;
                                self.emit_u32(enc_cbnz(X13, back_inner));
                                self.emit_add_disp(X12, X12, esize);
                                self.emit_u32(enc_sub_imm(X10, X10, 1, false));
                                let back_outer =
                                    ((outer_pos as isize - self.code.len() as isize) / 4) as i32;
                                self.emit_u32(enc_cbnz(X10, back_outer));
                            }
                        }
                        Ok(())
                    }
                    ExprKind::Call { callee, args }
                        if self
                            .fn_map
                            .get(callee)
                            .is_some_and(|f| self.layouts.is_aggregate_type(&f.ret_ty)) =>
                    {
                        self.compile_user_call_with_sret(callee, args, Some(dest), ctx)
                    }
                    _ => {
                        let total = esize
                            .checked_mul(*len as i32)
                            .ok_or_else(|| "codegen (aarch64): array byte size overflow".to_string())?;
                        self.compile_expr(value, ctx)?;
                        self.emit_memcpy_from_x0(dest, total);
                        Ok(())
                    }
                }
            }
            Type::Struct(sname) => {
                let layout = self
                    .layouts
                    .structs
                    .get(sname)
                    .cloned()
                    .ok_or_else(|| format!("codegen (aarch64): unknown struct '{}'", sname))?;
                let decl = self
                    .layouts
                    .struct_decls
                    .get(sname)
                    .cloned()
                    .ok_or_else(|| format!("codegen (aarch64): unknown struct '{}'", sname))?;
                match &value.kind {
                    ExprKind::StructLit { fields, .. } => {
                        let mut provided: BTreeMap<&str, &Expr> = BTreeMap::new();
                        for (fname, fval) in fields {
                            provided.insert(fname.as_str(), fval);
                        }
                        for (idx, (fname, foff, fty)) in layout.fields.iter().enumerate() {
                            let val_opt = provided
                                .get(fname.as_str())
                                .copied()
                                .or_else(|| decl.defaults.get(idx).and_then(|d| d.as_ref()));
                            if let Some(fval) = val_opt {
                                self.emit_init_at_dest(dest.offset(*foff), fty, fval, ctx)?;
                            } else {
                                let fsize = self.layouts.type_size(fty)?;
                                self.emit_zero_dest(dest.offset(*foff), fsize);
                            }
                        }
                        Ok(())
                    }
                    ExprKind::Call { callee, args }
                        if self
                            .fn_map
                            .get(callee)
                            .is_some_and(|f| self.layouts.is_aggregate_type(&f.ret_ty)) =>
                    {
                        self.compile_user_call_with_sret(callee, args, Some(dest), ctx)
                    }
                    _ => {
                        self.compile_expr(value, ctx)?;
                        self.emit_memcpy_from_x0(dest, layout.size);
                        Ok(())
                    }
                }
            }
            Type::Enum(ename) if self.layouts.is_payload_enum(ename) => {
                let elayout = self
                    .layouts
                    .enums
                    .get(ename)
                    .cloned()
                    .ok_or_else(|| format!("codegen (aarch64): unknown payload enum '{}'", ename))?;
                match &value.kind {
                    ExprKind::EnumVariant {
                        enum_name,
                        variant,
                        payload,
                    } => {
                        let (disc, payload_ty_opt) = elayout
                            .variants
                            .get(variant)
                            .cloned()
                            .ok_or_else(|| {
                                format!(
                                    "codegen (aarch64): unknown variant {}::{}",
                                    enum_name, variant
                                )
                            })?;
                        if elayout.total_size > 8 {
                            self.emit_zero_dest(
                                dest.offset(elayout.payload_offset),
                                elayout.total_size - elayout.payload_offset,
                            );
                        }
                        self.emit_mov_imm64(X0, disc as u64);
                        self.emit_store_reg_to_dest(dest, X0, 8);
                        if let (Some(p_expr), Some(p_ty)) = (payload, payload_ty_opt) {
                            self.emit_init_at_dest(
                                dest.offset(elayout.payload_offset),
                                &p_ty,
                                p_expr,
                                ctx,
                            )?;
                        }
                        Ok(())
                    }
                    ExprKind::Call { callee, args }
                        if self
                            .fn_map
                            .get(callee)
                            .is_some_and(|f| self.layouts.is_aggregate_type(&f.ret_ty)) =>
                    {
                        self.compile_user_call_with_sret(callee, args, Some(dest), ctx)
                    }
                    _ => {
                        self.compile_expr(value, ctx)?;
                        self.emit_memcpy_from_x0(dest, elayout.total_size);
                        Ok(())
                    }
                }
            }
            _ => {
                self.compile_expr(value, ctx)?;
                self.emit_store_reg_to_dest(dest, X0, 8);
                Ok(())
            }
        }
    }

    /// Evaluates a slice expression, leaving `(ptr in X0, len in X1)` (AAPCS64 fat pointer).
    fn compile_slice_expr(&mut self, expr: &Expr, ctx: &mut FnCtx) -> Result<(), String> {
        if let Some(s) = self.resolve_str_literal(expr, ctx).map(|s| s.to_string()) {
            let off = self.intern_string(&s);
            self.emit_load_rodata_addr(X0, off);
            self.emit_mov_imm64(X1, s.len() as u64);
            return Ok(());
        }

        match &expr.kind {
            ExprKind::Var(name) => match ctx.vars.get(name) {
                Some(VarLoc::LocalSlice(disp)) => {
                    self.emit_load_fp(X0, *disp, 8);
                    self.emit_load_fp(X1, *disp + 8, 8);
                    Ok(())
                }
                _ => Err(format!(
                    "codegen (aarch64): variable '{}' is not a Slice",
                    name
                )),
            },
            ExprKind::FieldAccess(_, _) => {
                let (root, fields) = flatten_field_access(expr);
                let root_ty = self.infer_expr_type(root, ctx).ok_or_else(|| {
                    "codegen (aarch64): cannot infer type of field access base".to_string()
                })?;
                let (total_off, final_ty) = self.layouts.resolve_field_chain(&root_ty, &fields)?;
                if !matches!(final_ty, Type::Slice(_)) {
                    return Err(format!(
                        "codegen (aarch64): expected Slice field, found '{}'",
                        final_ty.display()
                    ));
                }
                if let ExprKind::Var(vname) = &root.kind {
                    let base = self.var_dest_addr(vname, ctx)?;
                    self.emit_load_slice_from_dest(base.offset(total_off));
                    return Ok(());
                }
                self.compile_expr(root, ctx)?;
                self.emit_u32(enc_mov_reg(X9, X0));
                self.emit_load_reg_disp(X0, X9, total_off, 8);
                self.emit_load_reg_disp(X1, X9, total_off + 8, 8);
                Ok(())
            }
            ExprKind::Index(arr, idx) => {
                let arr_ty = self.infer_expr_type(arr, ctx).ok_or_else(|| {
                    "codegen (aarch64): cannot infer array type for slice index".to_string()
                })?;
                match arr_ty {
                    Type::Array(ref elem, _) | Type::Slice(ref elem)
                        if matches!(**elem, Type::Slice(_)) =>
                    {
                        self.compile_expr(idx, ctx)?;
                        self.emit_u32(enc_lsl_imm(X0, X0, 4)); // * 16
                        self.emit_u32(enc_push_16(X0));
                        self.emit_base_ptr_of_indexable(arr, &arr_ty, ctx)?;
                        self.emit_u32(enc_pop_16(X9));
                        self.emit_u32(enc_add_reg(X9, X0, X9));
                        self.emit_u32(enc_ldr_uimm(X0, X9, 0));
                        self.emit_u32(enc_ldr_uimm(X1, X9, 1));
                        Ok(())
                    }
                    _ => Err("codegen (aarch64): indexed element is not a Slice".to_string()),
                }
            }
            ExprKind::Call { callee, args } => {
                if callee == "slice.from_str" && args.len() == 1 {
                    let s = self
                        .resolve_str_literal(&args[0], ctx)
                        .map(|s| s.to_string())
                        .ok_or_else(|| {
                            "codegen (aarch64): slice.from_str expects a string literal or const string"
                                .to_string()
                        })?;
                    let off = self.intern_string(&s);
                    self.emit_load_rodata_addr(X0, off);
                    self.emit_mov_imm64(X1, s.len() as u64);
                    return Ok(());
                }
                if callee == "slice.from_buf" && args.len() == 3 {
                    self.compile_expr(&args[0], ctx)?;
                    self.emit_u32(enc_push_16(X0)); // buf_ptr
                    self.compile_expr(&args[1], ctx)?;
                    self.emit_u32(enc_pop_16(X9));
                    self.emit_u32(enc_add_reg(X0, X9, X0)); // buf_ptr + offset
                    self.emit_u32(enc_push_16(X0));
                    self.compile_expr(&args[2], ctx)?; // len
                    self.emit_u32(enc_mov_reg(X1, X0));
                    self.emit_u32(enc_pop_16(X0));
                    return Ok(());
                }
                if callee == "slice.from_array" && args.len() == 3 {
                    let arr_ty = self.infer_expr_type(&args[0], ctx).ok_or_else(|| {
                        "codegen (aarch64): slice.from_array requires array/slice".to_string()
                    })?;
                    let elem_size = match &arr_ty {
                        Type::Array(elem, _) | Type::Slice(elem) => self.layouts.type_size(elem)?,
                        _ => {
                            return Err(format!(
                                "codegen (aarch64): slice.from_array expects array, got '{}'",
                                arr_ty.display()
                            ))
                        }
                    };
                    self.emit_base_ptr_of_indexable(&args[0], &arr_ty, ctx)?;
                    self.emit_u32(enc_push_16(X0)); // arr_addr
                    self.compile_expr(&args[1], ctx)?;
                    self.emit_scale_reg(X0, elem_size);
                    self.emit_u32(enc_pop_16(X9));
                    self.emit_u32(enc_add_reg(X0, X9, X0));
                    self.emit_u32(enc_push_16(X0));
                    self.compile_expr(&args[2], ctx)?; // len
                    self.emit_u32(enc_mov_reg(X1, X0));
                    self.emit_u32(enc_pop_16(X0));
                    return Ok(());
                }
                if callee == "slice.sub" && args.len() == 3 {
                    let elem_size = match self.infer_expr_type(&args[0], ctx) {
                        Some(Type::Slice(elem)) => self.layouts.type_size(&elem)?,
                        _ => 1,
                    };
                    self.compile_slice_expr(&args[0], ctx)?;
                    self.emit_u32(enc_push_16(X0)); // s.ptr
                    self.compile_expr(&args[1], ctx)?;
                    self.emit_u32(enc_push_16(X0)); // lo
                    self.compile_expr(&args[2], ctx)?; // hi in X0
                    self.emit_u32(enc_pop_16(X9)); // lo in X9
                    self.emit_u32(enc_sub_reg(X1, X0, X9)); // len = hi - lo in X1
                    self.emit_scale_reg(X9, elem_size);
                    self.emit_u32(enc_pop_16(X0)); // s.ptr in X0
                    self.emit_u32(enc_add_reg(X0, X0, X9)); // s.ptr + lo * elem_size
                    return Ok(());
                }
                // User function returning Slice<T> returns (ptr in X0, len in X1).
                self.compile_user_call(callee, args, ctx)
            }
            _ => Err(format!(
                "codegen (aarch64): unsupported slice expression '{}'",
                expr.to_source()
            )),
        }
    }

    fn compile_let_init(
        &mut self,
        name: &str,
        ty: &Type,
        value: &Expr,
        target_loc: Option<VarLoc>,
        ctx: &mut FnCtx,
    ) -> Result<(), String> {
        let dest_loc = target_loc.or_else(|| ctx.vars.get(name).cloned());
        match dest_loc.clone() {
            Some(VarLoc::LocalArray(disp)) | Some(VarLoc::LocalStruct(disp)) => {
                self.emit_init_at_dest(DestAddr::Fp(disp), ty, value, ctx)?;
            }
            Some(VarLoc::LocalSlice(disp)) => {
                self.compile_slice_expr(value, ctx)?;
                self.emit_store_slice_to_dest(DestAddr::Fp(disp));
            }
            Some(VarLoc::Scalar(disp)) => {
                self.compile_expr(value, ctx)?;
                if *ty == Type::U8 {
                    self.emit_u32(enc_and_u8(X0, X0));
                }
                self.emit_store_fp(disp, X0, 8);
            }
            _ => {}
        }
        if let Some(loc) = dest_loc {
            ctx.vars.insert(name.to_string(), loc);
        }
        ctx.var_types.insert(name.to_string(), ty.clone());
        Ok(())
    }

    fn compile_let_match_arm_body(
        &mut self,
        name: &str,
        ty: &Type,
        target_loc: Option<VarLoc>,
        body: &[Stmt],
        ctx: &mut FnCtx,
    ) -> Result<(), String> {
        if let Some((last, prefix)) = body.split_last() {
            for s in prefix {
                self.compile_stmt(s, ctx)?;
            }
            if let StmtKind::Expr(val) = &last.kind {
                self.compile_let_init(name, ty, val, target_loc, ctx)?;
            } else {
                self.compile_stmt(last, ctx)?;
            }
        }
        Ok(())
    }

    fn emit_bind_match_arm_payload(
        &mut self,
        arm: &MatchArm,
        ctx: &mut FnCtx,
    ) -> Result<Option<(String, Option<VarLoc>, Option<Type>)>, String> {
        let Some((bname, bty)) = resolve_match_arm_binding_type(arm, &self.layouts) else {
            return Ok(None);
        };
        let arm_key = arm as *const MatchArm as usize;
        let slot = ctx.arm_slots.get(&arm_key).cloned().ok_or_else(|| {
            format!(
                "codegen (aarch64): missing match arm binding slot for '{}'",
                bname
            )
        })?;
        // X0 holds scrutinee_addr on entry!
        match &bty {
            Type::U8 => {
                self.emit_load_reg_disp(X9, X0, 8, 1);
                if let VarLoc::Scalar(disp) = slot {
                    self.emit_store_fp(disp, X9, 8);
                }
            }
            Type::Slice(_) => {
                self.emit_load_reg_disp(X9, X0, 8, 8);
                self.emit_load_reg_disp(X10, X0, 16, 8);
                if let VarLoc::LocalSlice(disp) = slot {
                    self.emit_store_fp(disp, X9, 8);
                    self.emit_store_fp(disp + 8, X10, 8);
                }
            }
            ty if self.layouts.is_aggregate_type(ty) => {
                let sz = self.layouts.type_size(ty)?;
                self.emit_u32(enc_add_imm(X0, X0, 8, false));
                match slot {
                    VarLoc::LocalStruct(disp) | VarLoc::LocalArray(disp) => {
                        self.emit_memcpy_from_x0(DestAddr::Fp(disp), sz);
                    }
                    _ => {}
                }
            }
            _ => {
                self.emit_load_reg_disp(X9, X0, 8, 8);
                if let VarLoc::Scalar(disp) = slot {
                    self.emit_store_fp(disp, X9, 8);
                }
            }
        }
        let prev_loc = ctx.vars.insert(bname.clone(), slot);
        let prev_ty = ctx.var_types.insert(bname.clone(), bty);
        Ok(Some((bname, prev_loc, prev_ty)))
    }

    fn restore_match_arm_binding(
        ctx: &mut FnCtx,
        saved: Option<(String, Option<VarLoc>, Option<Type>)>,
    ) {
        if let Some((bname, prev_loc, prev_ty)) = saved {
            match prev_loc {
                Some(l) => {
                    ctx.vars.insert(bname.clone(), l);
                }
                None => {
                    ctx.vars.remove(&bname);
                }
            }
            match prev_ty {
                Some(t) => {
                    ctx.var_types.insert(bname, t);
                }
                None => {
                    ctx.var_types.remove(&bname);
                }
            }
        }
    }

    fn emit_match_pattern_tag(&mut self, pat: &Expr, ctx: &mut FnCtx) -> Result<(), String> {
        if let ExprKind::EnumVariant {
            enum_name, variant, ..
        } = &pat.kind
        {
            let tag = self
                .enums
                .get(enum_name)
                .and_then(|m| m.get(variant))
                .copied()
                .ok_or_else(|| {
                    format!(
                        "codegen (aarch64): unknown enum variant {}::{}",
                        enum_name, variant
                    )
                })?;
            self.emit_mov_imm64(X0, tag as u64);
            return Ok(());
        }
        self.compile_expr(pat, ctx)
    }

    fn compile_stmt(&mut self, stmt: &Stmt, ctx: &mut FnCtx) -> Result<(), String> {
        match &stmt.kind {
            StmtKind::Let {
                name, ty, value, ..
            } => {
                let stmt_key = stmt as *const Stmt as usize;
                let target_loc = ctx.let_slots.get(&stmt_key).cloned();
                let eff_ty = infer_effective_let_type(
                    ty,
                    value,
                    &self.fn_map,
                    &ctx.var_types,
                    &self.layouts,
                    &self.consts,
                );
                self.compile_let_init(name, &eff_ty, value, target_loc, ctx)?;
            }
            StmtKind::LetMatch {
                name,
                ty,
                scrutinee,
                arms,
                ..
            } => {
                let stmt_key = stmt as *const Stmt as usize;
                let target_loc = ctx.let_slots.get(&stmt_key).cloned();
                let eff_ty = infer_effective_let_match_type(
                    ty,
                    arms,
                    &self.fn_map,
                    &ctx.var_types,
                    &self.layouts,
                    &self.consts,
                );
                let is_payload_scrutinee = matches!(
                    self.infer_expr_type(scrutinee, ctx),
                    Some(Type::Enum(ref ename)) if self.layouts.is_payload_enum(ename)
                );
                self.compile_expr(scrutinee, ctx)?;
                self.emit_u32(enc_push_16(X0)); // [sp] = scrutinee (16B aligned)
                let saved_vars = ctx.vars.clone();
                let saved_var_types = ctx.var_types.clone();
                let mut end_jumps = Vec::new();
                for arm in arms {
                    ctx.vars = saved_vars.clone();
                    ctx.var_types = saved_var_types.clone();
                    if let Some(ref pat) = arm.pattern {
                        self.emit_match_pattern_tag(pat, ctx)?;
                        self.emit_u32(enc_ldr_uimm(X9, SP, 0));
                        if is_payload_scrutinee {
                            self.emit_u32(enc_ldr_uimm(X9, X9, 0)); // load tag from [scrutinee_addr + 0]
                        }
                        self.emit_u32(enc_cmp_reg(X0, X9));
                        let bne_next = self.emit_b_cond_placeholder(COND_NE);
                        if is_payload_scrutinee {
                            self.emit_u32(enc_pop_16(X0)); // X0 = scrutinee_addr
                        } else {
                            self.emit_u32(enc_add_imm(SP, SP, 16, false));
                        }
                        let saved_bind = if is_payload_scrutinee {
                            self.emit_bind_match_arm_payload(arm, ctx)?
                        } else {
                            None
                        };
                        self.compile_let_match_arm_body(
                            name,
                            &eff_ty,
                            target_loc.clone(),
                            &arm.body,
                            ctx,
                        )?;
                        Self::restore_match_arm_binding(ctx, saved_bind);
                        end_jumps.push(self.emit_b_placeholder());
                        let next_off = self.code.len();
                        self.patch_b_cond(bne_next, COND_NE, next_off)?;
                    } else {
                        self.emit_u32(enc_add_imm(SP, SP, 16, false));
                        self.compile_let_match_arm_body(
                            name,
                            &eff_ty,
                            target_loc.clone(),
                            &arm.body,
                            ctx,
                        )?;
                        end_jumps.push(self.emit_b_placeholder());
                    }
                }
                ctx.vars = saved_vars;
                ctx.var_types = saved_var_types;
                if let Some(loc) = target_loc {
                    ctx.vars.insert(name.clone(), loc);
                }
                ctx.var_types.insert(name.clone(), eff_ty.clone());
                // Fallthrough if no wildcard matched
                self.emit_u32(enc_add_imm(SP, SP, 16, false));
                let end_off = self.code.len();
                for j in end_jumps {
                    self.patch_b(j, end_off)?;
                }
            }
            StmtKind::Assign { name, value } => {
                let var_ty = ctx.var_types.get(name).cloned();
                if matches!(var_ty, Some(Type::Slice(_))) {
                    if let Some(VarLoc::LocalSlice(disp)) = ctx.vars.get(name).cloned() {
                        self.compile_slice_expr(value, ctx)?;
                        self.emit_store_slice_to_dest(DestAddr::Fp(disp));
                        return Ok(());
                    }
                }
                if let Some(ref ty) = var_ty {
                    if self.layouts.is_aggregate_type(ty) {
                        let dest = self.var_dest_addr(name, ctx)?;
                        let key = stmt as *const Stmt as usize;
                        let tmp_disp = *ctx.temp_slots.get(&key).ok_or_else(|| {
                            format!(
                                "codegen (aarch64): missing temp slot for aggregate assign '{}'",
                                name
                            )
                        })?;
                        self.emit_init_at_dest(DestAddr::Fp(tmp_disp), ty, value, ctx)?;
                        self.emit_add_disp(X0, FP, tmp_disp);
                        let sz = self.layouts.type_size(ty)?;
                        self.emit_memcpy_from_x0(dest, sz);
                        return Ok(());
                    }
                }
                self.compile_expr(value, ctx)?;
                if var_ty == Some(Type::U8) {
                    self.emit_u32(enc_and_u8(X0, X0));
                }
                self.emit_store_var(name, ctx)?;
            }
            StmtKind::FieldAssign {
                target,
                fields,
                value,
            } => {
                let base_ty = ctx
                    .var_types
                    .get(target)
                    .cloned()
                    .ok_or_else(|| format!("codegen (aarch64): '{}' is not a struct", target))?;
                let (total_off, final_ty) = self.layouts.resolve_field_chain(&base_ty, fields)?;
                let base_addr = self.var_dest_addr(target, ctx)?;
                if self.layouts.is_aggregate_type(&final_ty) {
                    let key = stmt as *const Stmt as usize;
                    let tmp_disp = *ctx.temp_slots.get(&key).ok_or_else(|| {
                        format!(
                            "codegen (aarch64): missing temp slot for aggregate field assign '{}'",
                            target
                        )
                    })?;
                    self.emit_init_at_dest(DestAddr::Fp(tmp_disp), &final_ty, value, ctx)?;
                    self.emit_add_disp(X0, FP, tmp_disp);
                    let sz = self.layouts.type_size(&final_ty)?;
                    self.emit_memcpy_from_x0(base_addr.offset(total_off), sz);
                } else {
                    self.emit_init_at_dest(base_addr.offset(total_off), &final_ty, value, ctx)?;
                }
            }
            StmtKind::IndexAssign {
                array,
                index,
                value,
            } => {
                let arr_ty = ctx.var_types.get(array).cloned();
                let elem_ty = match &arr_ty {
                    Some(Type::Array(e, _)) | Some(Type::Slice(e)) => (**e).clone(),
                    _ => Type::I64,
                };
                if elem_ty == Type::U8 {
                    self.compile_expr(index, ctx)?;
                    self.emit_u32(enc_push_16(X0));
                    self.compile_expr(value, ctx)?;
                    self.emit_u32(enc_pop_16(X9)); // idx
                    self.emit_load_var_into(array, X10, ctx)?; // base
                    self.emit_u32(enc_strb_reg(X0, X10, X9));
                } else if self.layouts.is_scalar8_type(&elem_ty) {
                    self.compile_expr(index, ctx)?;
                    self.emit_u32(enc_push_16(X0));
                    self.compile_expr(value, ctx)?;
                    self.emit_u32(enc_pop_16(X9)); // idx
                    self.emit_load_var_into(array, X10, ctx)?; // base
                    self.emit_u32(enc_str_reg(X0, X10, X9, true));
                } else if matches!(elem_ty, Type::Slice(_)) {
                    self.compile_expr(index, ctx)?;
                    self.emit_u32(enc_lsl_imm(X0, X0, 4));
                    self.emit_u32(enc_push_16(X0));
                    self.compile_slice_expr(value, ctx)?;
                    self.emit_u32(enc_pop_16(X9)); // byte offset
                    self.emit_load_var_into(array, X10, ctx)?; // base
                    self.emit_u32(enc_add_reg(X10, X10, X9));
                    self.emit_u32(enc_str_uimm(X0, X10, 0));
                    self.emit_u32(enc_str_uimm(X1, X10, 1));
                } else {
                    let esize = self.layouts.type_size(&elem_ty)?;
                    self.compile_expr(index, ctx)?;
                    self.emit_scale_reg(X0, esize);
                    self.emit_u32(enc_push_16(X0)); // byte offset
                    self.compile_expr(value, ctx)?; // src ptr in X0
                    self.emit_u32(enc_mov_reg(X11, X0));
                    self.emit_u32(enc_pop_16(X9));
                    self.emit_load_var_into(array, X12, ctx)?;
                    self.emit_u32(enc_add_reg(X12, X12, X9));
                    if esize > 0 {
                        self.emit_mov_imm64(X13, esize as u64);
                        let loop_pos = self.code.len();
                        self.emit_u32(enc_sub_imm(X13, X13, 1, false));
                        self.emit_u32(enc_ldrb_reg(X14, X11, X13));
                        self.emit_u32(enc_strb_reg(X14, X12, X13));
                        let back = ((loop_pos as isize - self.code.len() as isize) / 4) as i32;
                        self.emit_u32(enc_cbnz(X13, back));
                    }
                }
            }
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                let saved_vars = ctx.vars.clone();
                let saved_var_types = ctx.var_types.clone();
                if let Some(cv) = self.try_eval_const(cond, ctx) {
                    if cv != 0 {
                        for s in then_body {
                            self.compile_stmt(s, ctx)?;
                        }
                    } else {
                        for s in else_body {
                            self.compile_stmt(s, ctx)?;
                        }
                    }
                    ctx.vars = saved_vars;
                    ctx.var_types = saved_var_types;
                    return Ok(());
                }
                self.compile_expr(cond, ctx)?;
                let cbz_false = self.emit_cbz_placeholder(X0);
                for s in then_body {
                    self.compile_stmt(s, ctx)?;
                }
                ctx.vars = saved_vars.clone();
                ctx.var_types = saved_var_types.clone();
                if else_body.is_empty() {
                    let end_off = self.code.len();
                    self.patch_cbz(cbz_false, X0, end_off)?;
                } else {
                    let b_end = self.emit_b_placeholder();
                    let else_off = self.code.len();
                    self.patch_cbz(cbz_false, X0, else_off)?;
                    for s in else_body {
                        self.compile_stmt(s, ctx)?;
                    }
                    ctx.vars = saved_vars;
                    ctx.var_types = saved_var_types;
                    let end_off = self.code.len();
                    self.patch_b(b_end, end_off)?;
                }
            }
            StmtKind::Match { scrutinee, arms } => {
                let is_payload_scrutinee = matches!(
                    self.infer_expr_type(scrutinee, ctx),
                    Some(Type::Enum(ref ename)) if self.layouts.is_payload_enum(ename)
                );
                self.compile_expr(scrutinee, ctx)?;
                self.emit_u32(enc_push_16(X0)); // [sp] = scrutinee (16B aligned)
                let saved_vars = ctx.vars.clone();
                let saved_var_types = ctx.var_types.clone();
                let mut end_jumps = Vec::new();
                for arm in arms {
                    ctx.vars = saved_vars.clone();
                    ctx.var_types = saved_var_types.clone();
                    if let Some(ref pat) = arm.pattern {
                        self.emit_match_pattern_tag(pat, ctx)?;
                        self.emit_u32(enc_ldr_uimm(X9, SP, 0));
                        if is_payload_scrutinee {
                            self.emit_u32(enc_ldr_uimm(X9, X9, 0));
                        }
                        self.emit_u32(enc_cmp_reg(X0, X9));
                        let bne_next = self.emit_b_cond_placeholder(COND_NE);
                        if is_payload_scrutinee {
                            self.emit_u32(enc_pop_16(X0));
                        } else {
                            self.emit_u32(enc_add_imm(SP, SP, 16, false));
                        }
                        let saved_bind = if is_payload_scrutinee {
                            self.emit_bind_match_arm_payload(arm, ctx)?
                        } else {
                            None
                        };
                        for s in &arm.body {
                            self.compile_stmt(s, ctx)?;
                        }
                        Self::restore_match_arm_binding(ctx, saved_bind);
                        end_jumps.push(self.emit_b_placeholder());
                        let next_off = self.code.len();
                        self.patch_b_cond(bne_next, COND_NE, next_off)?;
                    } else {
                        self.emit_u32(enc_add_imm(SP, SP, 16, false));
                        for s in &arm.body {
                            self.compile_stmt(s, ctx)?;
                        }
                        end_jumps.push(self.emit_b_placeholder());
                    }
                }
                ctx.vars = saved_vars;
                ctx.var_types = saved_var_types;
                // Fallthrough if no wildcard matched
                self.emit_u32(enc_add_imm(SP, SP, 16, false));
                let end_off = self.code.len();
                for j in end_jumps {
                    self.patch_b(j, end_off)?;
                }
            }
            StmtKind::While { cond, body, .. } => {
                let loop_start = self.code.len();
                self.compile_expr(cond, ctx)?;
                let cbz_exit = self.emit_cbz_placeholder(X0);
                ctx.break_patches.push(Vec::new());
                let saved_vars = ctx.vars.clone();
                let saved_var_types = ctx.var_types.clone();
                for s in body {
                    self.compile_stmt(s, ctx)?;
                }
                ctx.vars = saved_vars;
                ctx.var_types = saved_var_types;
                let b_back = self.emit_b_placeholder();
                self.patch_b(b_back, loop_start)?;
                let exit_off = self.code.len();
                self.patch_cbz(cbz_exit, X0, exit_off)?;
                if let Some(breaks) = ctx.break_patches.pop() {
                    for b in breaks {
                        self.patch_b(b, exit_off)?;
                    }
                }
            }
            StmtKind::Break => {
                let b_pos = self.emit_b_placeholder();
                if let Some(top) = ctx.break_patches.last_mut() {
                    top.push(b_pos);
                }
            }
            StmtKind::Return(e) => {
                if self.layouts.is_aggregate_type(&ctx.ret_ty) {
                    let ret_ty = ctx.ret_ty.clone();
                    let sret_dest = self.var_dest_addr("__word_sret", ctx)?;
                    self.emit_init_at_dest(sret_dest, &ret_ty, e, ctx)?;
                    self.emit_load_var_into("__word_sret", X0, ctx)?;
                } else if matches!(ctx.ret_ty, Type::Slice(_)) {
                    self.compile_slice_expr(e, ctx)?;
                } else {
                    self.compile_expr(e, ctx)?;
                    if ctx.ret_ty == Type::U8 {
                        self.emit_u32(enc_and_u8(X0, X0));
                    }
                }
                self.emit_epilogue(ctx);
            }
            StmtKind::Expr(e) => {
                self.compile_expr(e, ctx)?;
            }
            StmtKind::Transition { .. } | StmtKind::Consume { .. } => {}
        }
        Ok(())
    }

    fn emit_binop_regs(&mut self, op: BinOp, dst: u32, lhs: u32, rhs: u32) {
        match op {
            BinOp::Add => self.emit_u32(enc_add_reg(dst, lhs, rhs)),
            BinOp::Sub => self.emit_u32(enc_sub_reg(dst, lhs, rhs)),
            BinOp::Mul => self.emit_u32(enc_mul(dst, lhs, rhs)),
            BinOp::Div => self.emit_u32(enc_sdiv(dst, lhs, rhs)),
            BinOp::Mod => {
                // q = lhs / rhs; rem = lhs - q * rhs
                self.emit_u32(enc_sdiv(X11, lhs, rhs));
                self.emit_u32(enc_msub(dst, X11, rhs, lhs));
            }
            BinOp::BitAnd => self.emit_u32(enc_and(dst, lhs, rhs)),
            BinOp::BitOr => self.emit_u32(enc_orr(dst, lhs, rhs)),
            BinOp::BitXor => self.emit_u32(enc_eor(dst, lhs, rhs)),
            BinOp::Shl => self.emit_u32(enc_lslv(dst, lhs, rhs)),
            BinOp::Shr => self.emit_u32(enc_lsrv(dst, lhs, rhs)),
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                self.emit_u32(enc_cmp_reg(lhs, rhs));
                self.emit_u32(enc_cset(dst, cmp_cond(op)));
            }
            BinOp::And | BinOp::Or => unreachable!("handled via short-circuit"),
        }
    }

    fn compile_expr(&mut self, expr: &Expr, ctx: &mut FnCtx) -> Result<(), String> {
        if let Some(cv) = self.try_eval_const(expr, ctx) {
            self.emit_mov_imm64(X0, cv as u64);
            return Ok(());
        }

        match &expr.kind {
            ExprKind::Int(n) => self.emit_mov_imm64(X0, *n as u64),
            ExprKind::Bool(b) => self.emit_mov_imm64(X0, if *b { 1 } else { 0 }),
            ExprKind::Unit | ExprKind::NewResource { .. } => self.emit_u32(enc_movz(X0, 0, 0)),
            ExprKind::Str(s) => {
                let off = self.intern_string(s);
                self.emit_load_rodata_addr(X0, off);
            }
            ExprKind::EnumVariant {
                enum_name,
                variant,
                ..
            } => {
                if self.layouts.is_payload_enum(enum_name) {
                    let key = expr as *const Expr as usize;
                    let disp = *ctx.temp_slots.get(&key).ok_or_else(|| {
                        format!(
                            "codegen (aarch64): missing temp slot for payload enum {}::{}",
                            enum_name, variant
                        )
                    })?;
                    self.emit_init_at_dest(
                        DestAddr::Fp(disp),
                        &Type::Enum(enum_name.clone()),
                        expr,
                        ctx,
                    )?;
                    self.emit_add_disp(X0, FP, disp);
                } else {
                    let disc = self
                        .enums
                        .get(enum_name)
                        .and_then(|m| m.get(variant))
                        .copied()
                        .ok_or_else(|| {
                            format!(
                                "codegen (aarch64): unknown enum variant {}::{}",
                                enum_name, variant
                            )
                        })?;
                    self.emit_mov_imm64(X0, disc as u64);
                }
            }
            ExprKind::Var(name) => {
                self.emit_load_var_into(name, X0, ctx)?;
            }
            ExprKind::UnOp(UnOp::Neg, inner) => {
                self.compile_expr(inner, ctx)?;
                self.emit_u32(enc_sub_reg(X0, XZR, X0));
            }
            ExprKind::UnOp(UnOp::Not, inner) => {
                self.compile_expr(inner, ctx)?;
                self.emit_u32(enc_cmp_imm(X0, 0));
                self.emit_u32(enc_cset(X0, COND_EQ));
            }
            ExprKind::BinOp(BinOp::And, l, r) => {
                self.compile_expr(l, ctx)?;
                let cbz_false = self.emit_cbz_placeholder(X0);
                self.compile_expr(r, ctx)?;
                self.emit_u32(enc_cmp_imm(X0, 0));
                self.emit_u32(enc_cset(X0, COND_NE));
                let end_off = self.code.len();
                self.patch_cbz(cbz_false, X0, end_off)?;
            }
            ExprKind::BinOp(BinOp::Or, l, r) => {
                self.compile_expr(l, ctx)?;
                let cbnz_true = self.emit_cbnz_placeholder(X0);
                self.compile_expr(r, ctx)?;
                self.emit_u32(enc_cmp_imm(X0, 0));
                self.emit_u32(enc_cset(X0, COND_NE));
                let b_end = self.emit_b_placeholder();
                let true_off = self.code.len();
                self.patch_cbnz(cbnz_true, X0, true_off)?;
                self.emit_u32(enc_movz(X0, 1, 0));
                let end_off = self.code.len();
                self.patch_b(b_end, end_off)?;
            }
            ExprKind::BinOp(op, l, r) => {
                self.compile_expr(l, ctx)?;
                self.emit_u32(enc_push_16(X0));
                self.compile_expr(r, ctx)?;
                self.emit_u32(enc_pop_16(X9)); // lhs in X9, rhs in X0
                self.emit_binop_regs(*op, X0, X9, X0);
            }
            ExprKind::FieldAccess(_, _) => {
                let (root, fields) = flatten_field_access(expr);
                let root_ty = self.infer_expr_type(root, ctx).ok_or_else(|| {
                    "codegen (aarch64): cannot infer base type of field access".to_string()
                })?;
                let (total_off, final_ty) = self.layouts.resolve_field_chain(&root_ty, &fields)?;

                if let ExprKind::Var(vname) = &root.kind {
                    let base_dest = self.var_dest_addr(vname, ctx)?;
                    let field_dest = base_dest.offset(total_off);
                    if final_ty == Type::U8 {
                        match field_dest {
                            DestAddr::Fp(d) => self.emit_load_fp(X0, d, 1),
                            DestAddr::IndirectFp(pd, delta) => {
                                self.emit_load_fp(X9, pd, 8);
                                self.emit_load_reg_disp(X0, X9, delta, 1);
                            }
                        }
                    } else if self.layouts.is_scalar8_type(&final_ty) {
                        match field_dest {
                            DestAddr::Fp(d) => self.emit_load_fp(X0, d, 8),
                            DestAddr::IndirectFp(pd, delta) => {
                                self.emit_load_fp(X9, pd, 8);
                                self.emit_load_reg_disp(X0, X9, delta, 8);
                            }
                        }
                    } else if matches!(final_ty, Type::Slice(_)) {
                        self.emit_load_slice_from_dest(field_dest);
                    } else {
                        self.emit_addr_of_dest(X0, field_dest);
                    }
                    return Ok(());
                }

                // General root expression (e.g. `arr[i].field.sub`)
                if matches!(root_ty, Type::Slice(_)) {
                    self.compile_slice_expr(root, ctx)?;
                    if total_off == 8 {
                        self.emit_u32(enc_mov_reg(X0, X1));
                    }
                    return Ok(());
                }
                self.compile_expr(root, ctx)?;
                self.emit_u32(enc_mov_reg(X9, X0));
                if final_ty == Type::U8 {
                    self.emit_load_reg_disp(X0, X9, total_off, 1);
                } else if self.layouts.is_scalar8_type(&final_ty) {
                    self.emit_load_reg_disp(X0, X9, total_off, 8);
                } else if matches!(final_ty, Type::Slice(_)) {
                    self.emit_load_reg_disp(X0, X9, total_off, 8);
                    self.emit_load_reg_disp(X1, X9, total_off + 8, 8);
                } else {
                    self.emit_add_disp(X0, X9, total_off);
                }
            }
            ExprKind::Index(arr, idx) => {
                let arr_ty = self
                    .infer_expr_type(arr, ctx)
                    .unwrap_or_else(|| Type::Array(Box::new(Type::I64), 0));
                let elem_ty = match &arr_ty {
                    Type::Array(e, _) | Type::Slice(e) => (**e).clone(),
                    _ => Type::I64,
                };
                let esize = self.layouts.type_size(&elem_ty)?;
                self.compile_expr(idx, ctx)?;
                self.emit_scale_reg(X0, esize);
                self.emit_u32(enc_push_16(X0)); // scaled byte offset
                self.emit_base_ptr_of_indexable(arr, &arr_ty, ctx)?;
                self.emit_u32(enc_pop_16(X9));
                self.emit_u32(enc_add_reg(X10, X0, X9));
                if elem_ty == Type::U8 {
                    self.emit_u32(enc_ldrb_uimm(X0, X10, 0));
                } else if self.layouts.is_scalar8_type(&elem_ty) {
                    self.emit_u32(enc_ldr_uimm(X0, X10, 0));
                } else if matches!(elem_ty, Type::Slice(_)) {
                    self.emit_u32(enc_ldr_uimm(X0, X10, 0));
                    self.emit_u32(enc_ldr_uimm(X1, X10, 1));
                } else {
                    self.emit_u32(enc_mov_reg(X0, X10));
                }
            }
            ExprKind::Call { callee, args } => {
                self.compile_call_expr(expr, callee, args, ctx)?;
            }
            ExprKind::ArrayRepeatConst(_, name) => {
                return Err(format!(
                    "codegen (aarch64): unresolved ArrayRepeatConst length constant '{}'",
                    name
                ));
            }
            ExprKind::StructLit { name, .. } => {
                let key = expr as *const Expr as usize;
                let disp = *ctx.temp_slots.get(&key).ok_or_else(|| {
                    format!(
                        "codegen (aarch64): missing temp slot for struct literal '{}'",
                        name
                    )
                })?;
                self.emit_init_at_dest(DestAddr::Fp(disp), &Type::Struct(name.clone()), expr, ctx)?;
                self.emit_add_disp(X0, FP, disp);
            }
            ExprKind::ArrayLit(_) | ExprKind::ArrayRepeat(_, _) => {}
        }
        Ok(())
    }

    fn compile_call_expr(
        &mut self,
        full_expr: &Expr,
        callee: &str,
        args: &[Expr],
        ctx: &mut FnCtx,
    ) -> Result<(), String> {
        if self.is_object && is_apple_forbidden_builtin(callee) {
            return Err(format!(
                "codegen (macho-arm64): syscall/hardware intrinsic '{}' is forbidden in Apple Mach-O objects",
                callee
            ));
        }

        // Slice scalar/unit builtins
        if callee == "slice.len" && args.len() == 1 {
            if let Some(s) = self.resolve_str_literal(&args[0], ctx) {
                self.emit_mov_imm64(X0, s.len() as u64);
                return Ok(());
            }
            if let ExprKind::Var(vname) = &args[0].kind {
                if let Some(VarLoc::LocalSlice(disp)) = ctx.vars.get(vname) {
                    self.emit_load_fp(X0, *disp + 8, 8);
                    return Ok(());
                }
            }
            self.compile_slice_expr(&args[0], ctx)?;
            self.emit_u32(enc_mov_reg(X0, X1));
            return Ok(());
        }
        if callee == "slice.ptr" && args.len() == 1 {
            self.compile_slice_expr(&args[0], ctx)?;
            return Ok(());
        }
        if callee == "slice.load_u8" && args.len() == 2 {
            self.compile_slice_expr(&args[0], ctx)?;
            self.emit_u32(enc_push_16(X0)); // s.ptr
            self.compile_expr(&args[1], ctx)?; // idx
            self.emit_u32(enc_pop_16(X9));
            self.emit_u32(enc_ldrb_reg(X0, X9, X0));
            return Ok(());
        }
        if callee == "slice.store_u8" && args.len() == 3 {
            self.compile_slice_expr(&args[0], ctx)?;
            self.emit_u32(enc_push_16(X0)); // s.ptr
            self.compile_expr(&args[1], ctx)?;
            self.emit_u32(enc_push_16(X0)); // idx
            self.compile_expr(&args[2], ctx)?; // val
            self.emit_u32(enc_pop_16(X9)); // idx
            self.emit_u32(enc_pop_16(X10)); // s.ptr
            self.emit_u32(enc_strb_reg(X0, X10, X9));
            return Ok(());
        }
        if callee == "slice.load_i64" && args.len() == 2 {
            self.compile_slice_expr(&args[0], ctx)?;
            self.emit_u32(enc_push_16(X0)); // s.ptr
            self.compile_expr(&args[1], ctx)?; // idx
            self.emit_u32(enc_pop_16(X9));
            self.emit_u32(enc_ldr_reg(X0, X9, X0, true)); // [x9 + x0*8]
            return Ok(());
        }
        if callee == "slice.store_i64" && args.len() == 3 {
            self.compile_slice_expr(&args[0], ctx)?;
            self.emit_u32(enc_push_16(X0)); // s.ptr
            self.compile_expr(&args[1], ctx)?;
            self.emit_u32(enc_push_16(X0)); // idx
            self.compile_expr(&args[2], ctx)?; // val
            self.emit_u32(enc_pop_16(X9)); // idx
            self.emit_u32(enc_pop_16(X10)); // s.ptr
            self.emit_u32(enc_str_reg(X0, X10, X9, true)); // [x10 + x9*8] = x0
            return Ok(());
        }
        if matches!(
            callee,
            "slice.from_buf" | "slice.from_array" | "slice.from_str" | "slice.sub"
        ) {
            self.compile_slice_expr(full_expr, ctx)?;
            return Ok(());
        }

        // Checked/wrapping/saturating arithmetic builtins
        if matches!(callee, "wrapping_add" | "wrapping_sub" | "wrapping_mul") && args.len() == 2 {
            self.compile_expr(&args[0], ctx)?;
            self.emit_u32(enc_push_16(X0));
            self.compile_expr(&args[1], ctx)?;
            self.emit_u32(enc_pop_16(X9));
            match callee {
                "wrapping_add" => self.emit_u32(enc_add_reg(X0, X9, X0)),
                "wrapping_sub" => self.emit_u32(enc_sub_reg(X0, X9, X0)),
                _ => self.emit_u32(enc_mul(X0, X9, X0)),
            }
            return Ok(());
        }
        if matches!(callee, "min" | "max" | "sat_sub") && args.len() == 2 {
            self.compile_expr(&args[0], ctx)?;
            self.emit_u32(enc_push_16(X0));
            self.compile_expr(&args[1], ctx)?;
            self.emit_u32(enc_pop_16(X9)); // a in X9, b in X0
            match callee {
                "min" => {
                    self.emit_u32(enc_cmp_reg(X9, X0));
                    self.emit_u32(enc_csel(X0, X9, X0, COND_LE));
                }
                "max" => {
                    self.emit_u32(enc_cmp_reg(X9, X0));
                    self.emit_u32(enc_csel(X0, X9, X0, COND_GE));
                }
                _ => {
                    // sat_sub(a, b) = (a - b).max(0)
                    self.emit_u32(enc_sub_reg(X9, X9, X0));
                    self.emit_u32(enc_cmp_imm(X9, 0));
                    self.emit_u32(enc_csel(X0, X9, XZR, COND_GE));
                }
            }
            return Ok(());
        }

        // String builtins
        if callee == "str.ptr" && args.len() == 1 {
            if let Some(s) = self.resolve_str_literal(&args[0], ctx).map(|s| s.to_string()) {
                let off = self.intern_string(&s);
                self.emit_load_rodata_addr(X0, off);
                return Ok(());
            }
            return self.compile_expr(&args[0], ctx);
        }
        if callee == "str.len" && args.len() == 1 {
            if let Some(s) = self.resolve_str_literal(&args[0], ctx) {
                self.emit_mov_imm64(X0, s.len() as u64);
                return Ok(());
            }
            return Err(
                "codegen (aarch64): str.len expects a string literal or const string".to_string(),
            );
        }

        // Raw memory loads/stores (byte-offset addressed)
        if callee == "mem.load_u8" && args.len() == 2 {
            self.compile_expr(&args[0], ctx)?;
            self.emit_u32(enc_push_16(X0));
            self.compile_expr(&args[1], ctx)?;
            self.emit_u32(enc_pop_16(X9));
            self.emit_u32(enc_ldrb_reg(X0, X9, X0));
            return Ok(());
        }
        if callee == "mem.store_u8" && args.len() == 3 {
            self.compile_expr(&args[0], ctx)?;
            self.emit_u32(enc_push_16(X0));
            self.compile_expr(&args[1], ctx)?;
            self.emit_u32(enc_push_16(X0));
            self.compile_expr(&args[2], ctx)?;
            self.emit_u32(enc_pop_16(X9));
            self.emit_u32(enc_pop_16(X10));
            self.emit_u32(enc_strb_reg(X0, X10, X9));
            return Ok(());
        }
        if (callee == "mem.load_u64" || callee == "mem.load_i64") && args.len() == 2 {
            self.compile_expr(&args[0], ctx)?;
            self.emit_u32(enc_push_16(X0));
            self.compile_expr(&args[1], ctx)?;
            self.emit_u32(enc_pop_16(X9));
            self.emit_u32(enc_ldr_reg(X0, X9, X0, false));
            return Ok(());
        }
        if (callee == "mem.store_u64" || callee == "mem.store_i64") && args.len() == 3 {
            self.compile_expr(&args[0], ctx)?;
            self.emit_u32(enc_push_16(X0));
            self.compile_expr(&args[1], ctx)?;
            self.emit_u32(enc_push_16(X0));
            self.compile_expr(&args[2], ctx)?;
            self.emit_u32(enc_pop_16(X9));
            self.emit_u32(enc_pop_16(X10));
            self.emit_u32(enc_str_reg(X0, X10, X9, false));
            return Ok(());
        }

        // Hardware intrinsics (non-Apple only)
        if callee == "hw.rdtsc" {
            self.emit_u32(enc_mrs_cntvct_el0(X0));
            return Ok(());
        }
        if callee == "hw.mmio_read64" && args.len() == 1 {
            self.compile_expr(&args[0], ctx)?;
            self.emit_u32(enc_ldr_uimm(X0, X0, 0));
            return Ok(());
        }
        if callee == "hw.mmio_write64" && args.len() == 2 {
            self.compile_expr(&args[0], ctx)?;
            self.emit_u32(enc_push_16(X0));
            self.compile_expr(&args[1], ctx)?;
            self.emit_u32(enc_pop_16(X9));
            self.emit_u32(enc_str_uimm(X0, X9, 0));
            return Ok(());
        }

        // Linux / Android ARM64 OS & IO syscalls
        if callee == "io.println" || callee == "io.print" || callee == "io.print_i64" {
            if let Some(arg) = args.first() {
                self.compile_expr(arg, ctx)?;
                let nl = if callee == "io.println" { 1u16 } else { 0u16 };
                self.emit_u32(enc_movz(X1, nl, 0));
                self.emit_bl_placeholder("__word_print_i64");
            }
            return Ok(());
        }
        if callee == "io.write_str" && args.len() == 1 {
            let s = self
                .resolve_str_literal(&args[0], ctx)
                .map(|s| s.to_string())
                .ok_or_else(|| {
                    "codegen (aarch64): 1-arg io.write_str expects a string literal or const string"
                        .to_string()
                })?;
            let off = self.intern_string(&s);
            self.emit_u32(enc_movz(X0, 1, 0)); // stdout
            self.emit_load_rodata_addr(X1, off);
            self.emit_mov_imm64(X2, s.len() as u64);
            self.emit_u32(enc_movz(X8, SYS_WRITE as u16, 0));
            self.emit_u32(enc_svc0());
            return Ok(());
        }
        if callee == "io.write_str" && args.len() == 2 {
            self.compile_expr(&args[0], ctx)?;
            self.emit_u32(enc_push_16(X0));
            self.compile_expr(&args[1], ctx)?;
            self.emit_u32(enc_mov_reg(X2, X0)); // len
            self.emit_u32(enc_pop_16(X1)); // ptr
            self.emit_u32(enc_movz(X0, 1, 0)); // stdout
            self.emit_u32(enc_movz(X8, SYS_WRITE as u16, 0));
            self.emit_u32(enc_svc0());
            return Ok(());
        }
        if callee == "io.write_slice" && args.len() == 2 {
            self.compile_expr(&args[0], ctx)?;
            self.emit_u32(enc_push_16(X0)); // fd
            self.compile_slice_expr(&args[1], ctx)?; // ptr in X0, len in X1
            self.emit_u32(enc_mov_reg(X2, X1)); // len
            self.emit_u32(enc_mov_reg(X1, X0)); // ptr
            self.emit_u32(enc_pop_16(X0)); // fd
            self.emit_u32(enc_movz(X8, SYS_WRITE as u16, 0));
            self.emit_u32(enc_svc0());
            return Ok(());
        }
        if callee == "io.write" && args.len() == 3 {
            self.compile_expr(&args[0], ctx)?;
            self.emit_u32(enc_push_16(X0)); // fd
            self.compile_expr(&args[1], ctx)?;
            self.emit_u32(enc_push_16(X0)); // ptr
            self.compile_expr(&args[2], ctx)?;
            self.emit_u32(enc_mov_reg(X2, X0)); // len
            self.emit_u32(enc_pop_16(X1)); // ptr
            self.emit_u32(enc_pop_16(X0)); // fd
            self.emit_u32(enc_movz(X8, SYS_WRITE as u16, 0));
            self.emit_u32(enc_svc0());
            return Ok(());
        }
        if callee == "clock.now_ns" {
            self.emit_u32(enc_sub_imm(SP, SP, 16, false));
            self.emit_u32(enc_movz(X0, 1, 0)); // CLOCK_MONOTONIC = 1
            self.emit_u32(enc_mov_sp(X1, SP)); // &timespec
            self.emit_u32(enc_movz(X8, SYS_CLOCK_GETTIME as u16, 0));
            self.emit_u32(enc_svc0());
            self.emit_u32(enc_ldr_uimm(X0, SP, 0)); // tv_sec
            self.emit_u32(enc_ldr_uimm(X9, SP, 1)); // tv_nsec
            self.emit_mov_imm64(X10, 1_000_000_000);
            self.emit_u32(enc_mul(X0, X0, X10));
            self.emit_u32(enc_add_reg(X0, X0, X9));
            self.emit_u32(enc_add_imm(SP, SP, 16, false));
            return Ok(());
        }
        if callee == "mem.alloc" && args.len() == 1 {
            self.compile_expr(&args[0], ctx)?;
            self.emit_u32(enc_mov_reg(X1, X0)); // len
            self.emit_u32(enc_movz(X0, 0, 0)); // addr = NULL
            self.emit_u32(enc_movz(X2, 3, 0)); // PROT_READ | PROT_WRITE
            self.emit_u32(enc_movz(X3, 0x22, 0)); // MAP_PRIVATE | MAP_ANONYMOUS
            self.emit_u32(enc_movn(X4, 0, 0)); // fd = -1
            self.emit_u32(enc_movz(X5, 0, 0)); // offset = 0
            self.emit_u32(enc_movz(X8, SYS_MMAP as u16, 0));
            self.emit_u32(enc_svc0());
            // Fail-closed Linux errno guard: if x0 in [-4095, -1] (i.e. x0 + 4095 carries), exit(137)!
            self.emit_u32(enc_adds_imm(XZR, X0, 4095, false));
            self.emit_u32(enc_b_cond(COND_CC, 4)); // skip 3 error-exit instructions
            self.emit_u32(enc_movz(X0, 137, 0));
            self.emit_u32(enc_movz(X8, SYS_EXIT_GROUP as u16, 0));
            self.emit_u32(enc_svc0());
            return Ok(());
        }
        if callee == "mem.free" && args.len() == 2 {
            self.compile_expr(&args[0], ctx)?;
            self.emit_u32(enc_push_16(X0)); // ptr
            self.compile_expr(&args[1], ctx)?;
            self.emit_u32(enc_mov_reg(X1, X0)); // len
            self.emit_u32(enc_pop_16(X0)); // ptr
            self.emit_u32(enc_movz(X8, SYS_MUNMAP as u16, 0));
            self.emit_u32(enc_svc0());
            return Ok(());
        }
        if callee == "os.argc" {
            self.emit_load_bss_addr(X9);
            self.emit_u32(enc_ldr_uimm(X9, X9, 0)); // saved initial sp
            self.emit_u32(enc_ldr_uimm(X0, X9, 0)); // argc
            return Ok(());
        }
        if callee == "os.argv" && args.len() == 1 {
            self.compile_expr(&args[0], ctx)?; // idx in X0
            self.emit_load_bss_addr(X9);
            self.emit_u32(enc_ldr_uimm(X9, X9, 0)); // saved sp
            self.emit_u32(enc_add_imm(X9, X9, 8, false)); // &argv[0]
            self.emit_u32(enc_ldr_reg(X0, X9, X0, true)); // argv[idx]
            return Ok(());
        }
        if callee == "os.envp" {
            self.emit_load_bss_addr(X9);
            self.emit_u32(enc_ldr_uimm(X9, X9, 0)); // saved sp
            self.emit_u32(enc_ldr_uimm(X10, X9, 0)); // argc
            self.emit_u32(enc_add_imm(X9, X9, 16, false)); // sp + 16
            self.emit_u32(enc_add_reg_lsl(X0, X9, X10, 3)); // sp + 16 + argc*8
            return Ok(());
        }
        if callee == "os.syscall6" && args.len() == 7 {
            for a in args {
                self.compile_expr(a, ctx)?;
                self.emit_u32(enc_push_16(X0));
            }
            // Pop in reverse order: a5(x5), a4(x4), a3(x3), a2(x2), a1(x1), a0(x0), nr(x8)
            self.emit_u32(enc_pop_16(X5));
            self.emit_u32(enc_pop_16(X4));
            self.emit_u32(enc_pop_16(X3));
            self.emit_u32(enc_pop_16(X2));
            self.emit_u32(enc_pop_16(X1));
            self.emit_u32(enc_pop_16(X0));
            self.emit_u32(enc_pop_16(X8));
            self.emit_u32(enc_svc0());
            return Ok(());
        }
        // POSIX fs.* / net.* / os.exec_sh Linux ARM64 syscalls
        if callee == "fs.open" && args.len() == 3 {
            self.compile_slice_expr(&args[0], ctx)?;
            self.emit_u32(enc_push_16(X0)); // path_ptr
            self.emit_u32(enc_push_16(X1)); // path_len
            self.compile_expr(&args[1], ctx)?;
            self.emit_u32(enc_push_16(X0)); // flags
            self.compile_expr(&args[2], ctx)?;
            self.emit_u32(enc_mov_reg(X3, X0)); // mode
            self.emit_u32(enc_pop_16(X2)); // flags
            self.emit_u32(enc_pop_16(X1)); // path_len
            self.emit_u32(enc_pop_16(X0)); // path_ptr
            self.emit_bl_placeholder("__word_fs_open");
            return Ok(());
        }
        if callee == "fs.read" && args.len() == 2 {
            self.compile_expr(&args[0], ctx)?;
            self.emit_u32(enc_push_16(X0)); // fd
            self.compile_slice_expr(&args[1], ctx)?;
            self.emit_u32(enc_mov_reg(X2, X1)); // len
            self.emit_u32(enc_mov_reg(X1, X0)); // ptr
            self.emit_u32(enc_pop_16(X0)); // fd
            self.emit_u32(enc_movz(X8, SYS_READ as u16, 0));
            self.emit_u32(enc_svc0());
            return Ok(());
        }
        if callee == "fs.write" && args.len() == 2 {
            self.compile_expr(&args[0], ctx)?;
            self.emit_u32(enc_push_16(X0)); // fd
            self.compile_slice_expr(&args[1], ctx)?;
            self.emit_u32(enc_mov_reg(X2, X1)); // len
            self.emit_u32(enc_mov_reg(X1, X0)); // ptr
            self.emit_u32(enc_pop_16(X0)); // fd
            self.emit_u32(enc_movz(X8, SYS_WRITE as u16, 0));
            self.emit_u32(enc_svc0());
            return Ok(());
        }
        if (callee == "fs.close" || callee == "net.close") && args.len() == 1 {
            self.compile_expr(&args[0], ctx)?;
            self.emit_u32(enc_movz(X8, SYS_CLOSE as u16, 0));
            self.emit_u32(enc_svc0());
            return Ok(());
        }
        if callee == "net.tcp_listen" && args.len() == 1 {
            self.compile_expr(&args[0], ctx)?;
            self.emit_bl_placeholder("__word_net_tcp_listen");
            return Ok(());
        }
        if callee == "net.tcp_accept" && args.len() == 1 {
            self.compile_expr(&args[0], ctx)?;
            self.emit_u32(enc_movz(X1, 0, 0));
            self.emit_u32(enc_movz(X2, 0, 0));
            self.emit_u32(enc_movz(X8, SYS_ACCEPT as u16, 0));
            self.emit_u32(enc_svc0());
            return Ok(());
        }
        if callee == "net.tcp_connect" && args.len() == 2 {
            self.compile_expr(&args[0], ctx)?;
            self.emit_u32(enc_push_16(X0)); // ip_packed
            self.compile_expr(&args[1], ctx)?;
            self.emit_u32(enc_mov_reg(X1, X0)); // port
            self.emit_u32(enc_pop_16(X0)); // ip_packed
            self.emit_bl_placeholder("__word_net_tcp_connect");
            return Ok(());
        }
        if callee == "net.send" && args.len() == 2 {
            self.compile_expr(&args[0], ctx)?;
            self.emit_u32(enc_push_16(X0)); // fd
            self.compile_slice_expr(&args[1], ctx)?;
            self.emit_u32(enc_mov_reg(X2, X1)); // len
            self.emit_u32(enc_mov_reg(X1, X0)); // ptr
            self.emit_u32(enc_pop_16(X0)); // fd
            self.emit_u32(enc_movz(X3, 0, 0));
            self.emit_u32(enc_movz(X4, 0, 0));
            self.emit_u32(enc_movz(X5, 0, 0));
            self.emit_u32(enc_movz(X8, SYS_SENDTO as u16, 0));
            self.emit_u32(enc_svc0());
            return Ok(());
        }
        if callee == "net.recv" && args.len() == 2 {
            self.compile_expr(&args[0], ctx)?;
            self.emit_u32(enc_push_16(X0)); // fd
            self.compile_slice_expr(&args[1], ctx)?;
            self.emit_u32(enc_mov_reg(X2, X1)); // len
            self.emit_u32(enc_mov_reg(X1, X0)); // ptr
            self.emit_u32(enc_pop_16(X0)); // fd
            self.emit_u32(enc_movz(X3, 0, 0));
            self.emit_u32(enc_movz(X4, 0, 0));
            self.emit_u32(enc_movz(X5, 0, 0));
            self.emit_u32(enc_movz(X8, SYS_RECVFROM as u16, 0));
            self.emit_u32(enc_svc0());
            return Ok(());
        }
        if callee == "os.exec_sh" && args.len() == 1 {
            self.compile_slice_expr(&args[0], ctx)?;
            self.emit_bl_placeholder("__word_os_exec_sh");
            return Ok(());
        }

        // User-defined function call (with optional sret temp slot for aggregate returns)
        let callee_has_sret = self
            .fn_map
            .get(callee)
            .is_some_and(|f| self.layouts.is_aggregate_type(&f.ret_ty));
        if callee_has_sret {
            let key = full_expr as *const Expr as usize;
            let disp = *ctx.temp_slots.get(&key).ok_or_else(|| {
                format!(
                    "codegen (aarch64): missing sret temp slot for call '{}'",
                    callee
                )
            })?;
            self.compile_user_call_with_sret(callee, args, Some(DestAddr::Fp(disp)), ctx)
        } else {
            self.compile_user_call(callee, args, ctx)
        }
    }

    fn compile_user_call(
        &mut self,
        callee: &str,
        args: &[Expr],
        ctx: &mut FnCtx,
    ) -> Result<(), String> {
        self.compile_user_call_with_sret(callee, args, None, ctx)
    }

    fn compile_user_call_with_sret(
        &mut self,
        callee: &str,
        args: &[Expr],
        sret_dest: Option<DestAddr>,
        ctx: &mut FnCtx,
    ) -> Result<(), String> {
        let param_types: Vec<Type> = self
            .fn_map
            .get(callee)
            .map(|f| f.params.iter().map(|p| p.ty.clone()).collect())
            .unwrap_or_default();

        // Compute exact AAPCS64 register/stack slot placement for every argument (optional sret in X0).
        enum ArgSlot {
            ScalarReg(u32),
            ScalarStack(u32), // byte offset in outgoing stack area
            SliceRegs(u32, u32),
            SliceStack(u32),
        }
        let mut placements: Vec<ArgSlot> = Vec::with_capacity(args.len());
        let mut reg_idx: usize = if sret_dest.is_some() { 1 } else { 0 };
        let mut stack_bytes: u32 = 0;

        for i in 0..args.len() {
            let is_slice = matches!(param_types.get(i), Some(Type::Slice(_)));
            if is_slice {
                if reg_idx + 2 <= 8 {
                    placements.push(ArgSlot::SliceRegs(reg_idx as u32, (reg_idx + 1) as u32));
                    reg_idx += 2;
                } else {
                    reg_idx = 8;
                    placements.push(ArgSlot::SliceStack(stack_bytes));
                    stack_bytes += 16;
                }
            } else if reg_idx < 8 {
                placements.push(ArgSlot::ScalarReg(reg_idx as u32));
                reg_idx += 1;
            } else {
                placements.push(ArgSlot::ScalarStack(stack_bytes));
                stack_bytes += 8;
            }
        }

        // Fast path when all arguments fit in x0..x7 (0 stack args):
        if stack_bytes == 0 {
            let mut total_pushed: usize = 0;
            let mut reg_targets: Vec<u32> = Vec::new();
            if let Some(dest) = sret_dest {
                self.emit_addr_of_dest(X0, dest);
                self.emit_u32(enc_push_16(X0));
                reg_targets.push(X0);
                total_pushed += 1;
            }
            for (arg, slot) in args.iter().zip(placements.iter()) {
                match *slot {
                    ArgSlot::ScalarReg(r) => {
                        self.compile_expr(arg, ctx)?;
                        self.emit_u32(enc_push_16(X0));
                        reg_targets.push(r);
                        total_pushed += 1;
                    }
                    ArgSlot::SliceRegs(r0, r1) => {
                        self.compile_slice_expr(arg, ctx)?;
                        self.emit_u32(enc_push_16(X0));
                        self.emit_u32(enc_push_16(X1));
                        reg_targets.push(r0);
                        reg_targets.push(r1);
                        total_pushed += 2;
                    }
                    _ => unreachable!(),
                }
            }
            debug_assert_eq!(total_pushed, reg_targets.len());
            for &r in reg_targets.iter().rev() {
                self.emit_u32(enc_pop_16(r));
            }
            self.emit_bl_placeholder(callee);
            return Ok(());
        }

        // General path with stack-spilled arguments (>8 slots):
        let aligned_out = (stack_bytes + 15) & !15;
        let mut pushed_items: Vec<Option<u32>> = Vec::new(); // Some(reg) or None (stack word)
        let mut stack_word_offs: Vec<u32> = Vec::new();

        if let Some(dest) = sret_dest {
            self.emit_addr_of_dest(X0, dest);
            self.emit_u32(enc_push_16(X0));
            pushed_items.push(Some(X0));
        }

        for (arg, slot) in args.iter().zip(placements.iter()) {
            match *slot {
                ArgSlot::ScalarReg(r) => {
                    self.compile_expr(arg, ctx)?;
                    self.emit_u32(enc_push_16(X0));
                    pushed_items.push(Some(r));
                }
                ArgSlot::SliceRegs(r0, r1) => {
                    self.compile_slice_expr(arg, ctx)?;
                    self.emit_u32(enc_push_16(X0));
                    self.emit_u32(enc_push_16(X1));
                    pushed_items.push(Some(r0));
                    pushed_items.push(Some(r1));
                }
                ArgSlot::ScalarStack(off) => {
                    self.compile_expr(arg, ctx)?;
                    self.emit_u32(enc_push_16(X0));
                    pushed_items.push(None);
                    stack_word_offs.push(off);
                }
                ArgSlot::SliceStack(off) => {
                    self.compile_slice_expr(arg, ctx)?;
                    self.emit_u32(enc_push_16(X0));
                    self.emit_u32(enc_push_16(X1));
                    pushed_items.push(None);
                    pushed_items.push(None);
                    stack_word_offs.push(off);
                    stack_word_offs.push(off + 8);
                }
            }
        }

        // Now all evaluated arg words sit cleanly at [sp + 0], [sp + 16], ..., [sp + (N-1)*16]
        // (with the last pushed item at [sp + 0]).
        let n_words = pushed_items.len() as u32;
        let temp_bytes = n_words * 16;
        // Allocate outgoing stack frame BELOW the temp pushes:
        self.emit_sp_sub(aligned_out);
        // Now outgoing args live at [sp + 0 .. sp + aligned_out),
        // and pushed word k (0-based from first pushed) is at [sp + aligned_out + (n_words - 1 - k) * 16]!
        let mut stack_cursor = 0usize;
        for (k, item) in pushed_items.iter().enumerate() {
            let src_off = aligned_out + ((n_words - 1 - k as u32) * 16);
            // Load from [sp + src_off] into X10
            if (src_off % 8 == 0) && (src_off / 8) <= 4095 {
                self.emit_u32(enc_ldr_uimm(X10, SP, src_off / 8));
            } else {
                self.emit_mov_imm64(X15, src_off as u64);
                self.emit_u32(enc_add_ext_uxtx(X15, SP, X15));
                self.emit_u32(enc_ldr_uimm(X10, X15, 0));
            }
            match *item {
                Some(reg) => {
                    self.emit_u32(enc_mov_reg(reg, X10));
                }
                None => {
                    let dst_off = stack_word_offs[stack_cursor];
                    stack_cursor += 1;
                    if (dst_off % 8 == 0) && (dst_off / 8) <= 4095 {
                        self.emit_u32(enc_str_uimm(X10, SP, dst_off / 8));
                    } else {
                        self.emit_mov_imm64(X15, dst_off as u64);
                        self.emit_u32(enc_add_ext_uxtx(X15, SP, X15));
                        self.emit_u32(enc_str_uimm(X10, X15, 0));
                    }
                }
            }
        }

        self.emit_bl_placeholder(callee);
        self.emit_sp_add(aligned_out + temp_bytes);
        Ok(())
    }
}

// ============================================================================
// Reachability / Dead-Function Elimination (Deterministic BTreeMap/BTreeSet)
// ============================================================================

fn collect_reachable_arm64_fns<'a>(
    program: &'a Program,
    is_object: bool,
) -> Result<Vec<&'a FnDecl>, String> {
    let layouts = TypeLayouts::build(program).ok();
    let fn_map: BTreeMap<&str, &FnDecl> = program
        .functions
        .iter()
        .map(|f| (f.name.as_str(), f))
        .collect();

    let mut worklist: Vec<String> = Vec::new();
    if is_object {
        for f in &program.functions {
            if f.is_pub || f.name == "main" {
                worklist.push(f.name.clone());
            }
        }
        if worklist.is_empty() {
            return Err(
                "codegen (macho-arm64): no exported `pub fn` or `main` function found".to_string(),
            );
        }
    } else {
        if !fn_map.contains_key("main") {
            return Err("codegen (elf-arm64): missing entry function 'main'".to_string());
        }
        worklist.push("main".to_string());
    }

    let empty_layouts = TypeLayouts::default();
    let active_layouts = layouts.as_ref().unwrap_or(&empty_layouts);

    let mut visited: BTreeSet<String> = BTreeSet::new();
    while let Some(name) = worklist.pop() {
        if !visited.insert(name.clone()) {
            continue;
        }
        if let Some(f) = fn_map.get(name.as_str()) {
            let mut callees = BTreeSet::new();
            collect_stmt_callees(&f.body, &mut callees, active_layouts);
            for c in callees {
                if fn_map.contains_key(c.as_str()) && !visited.contains(&c) {
                    worklist.push(c);
                }
            }
        }
    }

    Ok(program
        .functions
        .iter()
        .filter(|f| visited.contains(&f.name))
        .collect())
}

fn stmts_call_any(stmts: &[Stmt], targets: &[&str], layouts: &TypeLayouts) -> bool {
    let mut callees = BTreeSet::new();
    collect_stmt_callees(stmts, &mut callees, layouts);
    targets.iter().any(|t| callees.contains(*t))
}

fn collect_stmt_callees(stmts: &[Stmt], out: &mut BTreeSet<String>, layouts: &TypeLayouts) {
    for s in stmts {
        match &s.kind {
            StmtKind::Let { value, .. }
            | StmtKind::Assign { value, .. }
            | StmtKind::FieldAssign { value, .. } => {
                collect_expr_callees(value, out, layouts);
            }
            StmtKind::IndexAssign { index, value, .. } => {
                collect_expr_callees(index, out, layouts);
                collect_expr_callees(value, out, layouts);
            }
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                collect_expr_callees(cond, out, layouts);
                collect_stmt_callees(then_body, out, layouts);
                collect_stmt_callees(else_body, out, layouts);
            }
            StmtKind::Match { scrutinee, arms } | StmtKind::LetMatch { scrutinee, arms, .. } => {
                collect_expr_callees(scrutinee, out, layouts);
                for a in arms {
                    if let Some(ref p) = a.pattern {
                        collect_expr_callees(p, out, layouts);
                    }
                    collect_stmt_callees(&a.body, out, layouts);
                }
            }
            StmtKind::While { cond, body, .. } => {
                collect_expr_callees(cond, out, layouts);
                collect_stmt_callees(body, out, layouts);
            }
            StmtKind::Return(e) | StmtKind::Expr(e) => collect_expr_callees(e, out, layouts),
            _ => {}
        }
    }
}

fn collect_expr_callees(e: &Expr, out: &mut BTreeSet<String>, layouts: &TypeLayouts) {
    match &e.kind {
        ExprKind::BinOp(_, l, r) => {
            collect_expr_callees(l, out, layouts);
            collect_expr_callees(r, out, layouts);
        }
        ExprKind::UnOp(_, x)
        | ExprKind::FieldAccess(x, _)
        | ExprKind::ArrayRepeat(x, _)
        | ExprKind::ArrayRepeatConst(x, _) => collect_expr_callees(x, out, layouts),
        ExprKind::Index(a, i) => {
            collect_expr_callees(a, out, layouts);
            collect_expr_callees(i, out, layouts);
        }
        ExprKind::ArrayLit(es) => {
            for el in es {
                collect_expr_callees(el, out, layouts);
            }
        }
        ExprKind::StructLit { name, fields } => {
            for (_, fe) in fields {
                collect_expr_callees(fe, out, layouts);
            }
            if let Some(decl) = layouts.struct_decls.get(name) {
                for d in decl.defaults.iter().flatten() {
                    collect_expr_callees(d, out, layouts);
                }
            }
        }
        ExprKind::EnumVariant { payload: Some(p), .. } => {
            collect_expr_callees(p, out, layouts);
        }
        ExprKind::Call { callee, args } => {
            out.insert(callee.clone());
            for a in args {
                collect_expr_callees(a, out, layouts);
            }
        }
        _ => {}
    }
}

// ============================================================================
// Strict W^X Static PIE ELF64-ARM64 (`EM_AARCH64 = 183`) Emitter
// ============================================================================

fn wrap_elf64_arm64_pie_wx(payload: &[u8], with_bss: bool, bss_vaddr: u64) -> Vec<u8> {
    let phdr_count: u64 = if with_bss { 3 } else { 2 };
    let header_size = EHDR_SIZE + PHDR_SIZE * phdr_count;
    let total_size = header_size + payload.len() as u64;
    let mut out = Vec::with_capacity(total_size as usize);

    // ELF64 Header (64 bytes) — ET_DYN (3) Static PIE, EM_AARCH64 (183)
    out.extend_from_slice(&[
        0x7f, b'E', b'L', b'F', 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    ]);
    out.extend_from_slice(&ET_DYN.to_le_bytes()); // e_type = ET_DYN
    out.extend_from_slice(&EM_AARCH64.to_le_bytes()); // e_machine = 183 (AArch64)
    out.extend_from_slice(&1u32.to_le_bytes()); // e_version
    out.extend_from_slice(&header_size.to_le_bytes()); // e_entry (offset from PIE base)
    out.extend_from_slice(&EHDR_SIZE.to_le_bytes()); // e_phoff
    out.extend_from_slice(&0u64.to_le_bytes()); // e_shoff
    out.extend_from_slice(&0u32.to_le_bytes()); // e_flags
    out.extend_from_slice(&(EHDR_SIZE as u16).to_le_bytes()); // e_ehsize
    out.extend_from_slice(&(PHDR_SIZE as u16).to_le_bytes()); // e_phentsize
    out.extend_from_slice(&(phdr_count as u16).to_le_bytes()); // e_phnum
    out.extend_from_slice(&0u16.to_le_bytes()); // e_shentsize
    out.extend_from_slice(&0u16.to_le_bytes()); // e_shnum
    out.extend_from_slice(&0u16.to_le_bytes()); // e_shstrndx

    // PHDR 0: PT_LOAD R-X (strict W^X) at PIE vaddr 0
    out.extend_from_slice(&PT_LOAD.to_le_bytes());
    out.extend_from_slice(&5u32.to_le_bytes()); // PF_R | PF_X
    out.extend_from_slice(&0u64.to_le_bytes()); // p_offset
    out.extend_from_slice(&0u64.to_le_bytes()); // p_vaddr
    out.extend_from_slice(&0u64.to_le_bytes()); // p_paddr
    out.extend_from_slice(&total_size.to_le_bytes()); // p_filesz
    out.extend_from_slice(&total_size.to_le_bytes()); // p_memsz
    out.extend_from_slice(&0x10000u64.to_le_bytes()); // p_align = 64KB (4K/16K/64K ARM64 page safe)

    // Optional PHDR 1: PT_LOAD RW- .bss (0 disk bytes!)
    if with_bss {
        out.extend_from_slice(&PT_LOAD.to_le_bytes());
        out.extend_from_slice(&6u32.to_le_bytes()); // PF_R | PF_W
        out.extend_from_slice(&0u64.to_le_bytes()); // p_offset
        out.extend_from_slice(&bss_vaddr.to_le_bytes()); // p_vaddr
        out.extend_from_slice(&bss_vaddr.to_le_bytes()); // p_paddr
        out.extend_from_slice(&0u64.to_le_bytes()); // p_filesz = 0
        out.extend_from_slice(&0x1000u64.to_le_bytes()); // p_memsz = 4KB
        out.extend_from_slice(&0x10000u64.to_le_bytes()); // p_align = 64KB
    }

    // Last PHDR: PT_GNU_STACK RW- (non-executable NX stack!)
    out.extend_from_slice(&PT_GNU_STACK.to_le_bytes());
    out.extend_from_slice(&6u32.to_le_bytes()); // PF_R | PF_W
    out.extend_from_slice(&0u64.to_le_bytes());
    out.extend_from_slice(&0u64.to_le_bytes());
    out.extend_from_slice(&0u64.to_le_bytes());
    out.extend_from_slice(&0u64.to_le_bytes());
    out.extend_from_slice(&0u64.to_le_bytes());
    out.extend_from_slice(&16u64.to_le_bytes());

    out.extend_from_slice(payload);
    out
}

// ============================================================================
// Comprehensive Unit & Binary Tool Verification Tests (aarch64, macho64, c_header)
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::c_header::generate_c_header;
    use crate::macho64::{compile_to_macho_arm64, compile_to_macho_arm64_bytes, ApplePlatform};
    use std::process::Command;
    use std::sync::atomic::{AtomicU64, Ordering};

    static TMP_ID: AtomicU64 = AtomicU64::new(0);

    fn temp_path(suffix: &str) -> String {
        let id = TMP_ID.fetch_add(1, Ordering::Relaxed);
        format!("/tmp/word_arm64_test_{}_{}{}", std::process::id(), id, suffix)
    }

    fn sp() -> Span {
        Span::new(1, 1)
    }

    fn ex(kind: ExprKind) -> Expr {
        Expr { kind, span: sp() }
    }

    fn st(kind: StmtKind) -> Stmt {
        Stmt { kind, span: sp() }
    }

    fn int(v: i64) -> Expr {
        ex(ExprKind::Int(v))
    }

    fn var(name: &str) -> Expr {
        ex(ExprKind::Var(name.to_string()))
    }

    fn str_lit(s: &str) -> Expr {
        ex(ExprKind::Str(s.to_string()))
    }

    fn bin(op: BinOp, l: Expr, r: Expr) -> Expr {
        ex(ExprKind::BinOp(op, Box::new(l), Box::new(r)))
    }

    fn call(callee: &str, args: Vec<Expr>) -> Expr {
        ex(ExprKind::Call {
            callee: callee.to_string(),
            args,
        })
    }

    fn field(base: Expr, name: &str) -> Expr {
        ex(ExprKind::FieldAccess(Box::new(base), name.to_string()))
    }

    fn index(arr: Expr, idx: Expr) -> Expr {
        ex(ExprKind::Index(Box::new(arr), Box::new(idx)))
    }

    fn param(name: &str, ty: Type) -> Param {
        Param {
            name: name.to_string(),
            ownership: Ownership::Copy,
            ty,
            refinement: None,
            span: sp(),
        }
    }

    fn func(is_pub: bool, name: &str, params: Vec<Param>, ret_ty: Type, body: Vec<Stmt>) -> FnDecl {
        FnDecl {
            is_pub,
            crate_name: "main".to_string(),
            name: name.to_string(),
            params,
            ret_ty,
            ret_refinement: None,
            effects: Vec::new(),
            requires: Vec::new(),
            ensures: Vec::new(),
            body,
            span: sp(),
        }
    }

    fn empty_prog(functions: Vec<FnDecl>) -> Program {
        Program {
            imports: Vec::new(),
            uses: Vec::new(),
            consts: Vec::new(),
            resources: Vec::new(),
            structs: Vec::new(),
            enums: Vec::new(),
            type_aliases: Vec::new(),
            functions,
        }
    }

    /// Zero-dependency SHA-256 for verifying 2-run bit-identical determinism.
    fn sha256(data: &[u8]) -> [u8; 32] {
        const K: [u32; 64] = [
            0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
            0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
            0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
            0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
            0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
            0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
            0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
            0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
            0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
            0xc67178f2,
        ];
        let mut h: [u32; 8] = [
            0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
            0x5be0cd19,
        ];
        let mut msg = data.to_vec();
        let bit_len = (data.len() as u64) * 8;
        msg.push(0x80);
        while msg.len() % 64 != 56 {
            msg.push(0);
        }
        msg.extend_from_slice(&bit_len.to_be_bytes());
        for chunk in msg.chunks_exact(64) {
            let mut w = [0u32; 64];
            for i in 0..16 {
                w[i] = u32::from_be_bytes([
                    chunk[4 * i],
                    chunk[4 * i + 1],
                    chunk[4 * i + 2],
                    chunk[4 * i + 3],
                ]);
            }
            for i in 16..64 {
                let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
                let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
                w[i] = w[i - 16]
                    .wrapping_add(s0)
                    .wrapping_add(w[i - 7])
                    .wrapping_add(s1);
            }
            let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
            for i in 0..64 {
                let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
                let ch = (e & f) ^ ((!e) & g);
                let t1 = hh
                    .wrapping_add(s1)
                    .wrapping_add(ch)
                    .wrapping_add(K[i])
                    .wrapping_add(w[i]);
                let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
                let maj = (a & b) ^ (a & c) ^ (b & c);
                let t2 = s0.wrapping_add(maj);
                hh = g;
                g = f;
                f = e;
                e = d.wrapping_add(t1);
                d = c;
                c = b;
                b = a;
                a = t1.wrapping_add(t2);
            }
            for (slot, val) in h.iter_mut().zip([a, b, c, d, e, f, g, hh]) {
                *slot = slot.wrapping_add(val);
            }
        }
        let mut out = [0u8; 32];
        for (i, word) in h.iter().enumerate() {
            out[4 * i..4 * i + 4].copy_from_slice(&word.to_be_bytes());
        }
        out
    }

    #[test]
    fn test_aarch64_instruction_encodings() {
        // Verify canonical ARMv8-A encodings bit-for-bit against LLVM 18 MC:
        assert_eq!(enc_movz(X0, 42, 0), 0xD280_0540);
        assert_eq!(enc_movn(X4, 0, 0), 0x9280_0004);
        assert_eq!(enc_movk(X0, 0x1234, 1), 0xF2A2_4680);
        assert_eq!(enc_stp_pre(FP, LR, SP, -2), 0xA9BF_7BFD);
        assert_eq!(enc_ldp_post(FP, LR, SP, 2), 0xA8C1_7BFD);
        assert_eq!(enc_mov_sp(FP, SP), 0x9100_03FD);
        assert_eq!(enc_mov_sp(SP, FP), 0x9100_03BF);
        assert_eq!(enc_add_reg(X0, X0, X1), 0x8B01_0000);
        assert_eq!(enc_sub_reg(X0, X9, X0), 0xCB00_0120);
        assert_eq!(enc_mul(X0, X9, X0), 0x9B00_7D20);
        assert_eq!(enc_sdiv(X0, X9, X0), 0x9AC0_0D20);
        assert_eq!(enc_udiv(X14, X0, X13), 0x9ACD_080E);
        assert_eq!(enc_msub(X0, X11, X0, X9), 0x9B00_A560);
        assert_eq!(enc_and(X0, X9, X0), 0x8A00_0120);
        assert_eq!(enc_orr(X0, X9, X0), 0xAA00_0120);
        assert_eq!(enc_eor(X0, X9, X0), 0xCA00_0120);
        assert_eq!(enc_asrv(X0, X9, X0), 0x9AC0_2920);
        assert_eq!(enc_lsrv(X0, X9, X0), 0x9AC0_2520);
        assert_eq!(enc_lslv(X0, X9, X0), 0x9AC0_2120);
        assert_eq!(enc_lsl_imm(X0, X0, 3), 0xD37D_F000);
        assert_eq!(enc_and_u8(X0, X0), 0x9240_1C00);
        assert_eq!(enc_cmp_reg(X9, X0), 0xEB00_013F);
        assert_eq!(enc_cset(X0, COND_EQ), 0x9A9F_17E0);
        assert_eq!(enc_cset(X0, COND_LT), 0x9A9F_A7E0);
        assert_eq!(enc_csel(X0, X9, X0, COND_LE), 0x9A80_D120);
        assert_eq!(enc_push_16(X0), 0xF81F_0FE0);
        assert_eq!(enc_pop_16(X9), 0xF841_07E9);
        assert_eq!(enc_ldr_reg(X0, X9, X0, true), 0xF860_7920);
        assert_eq!(enc_str_reg(X0, X10, X9, true), 0xF829_7940);
        assert_eq!(enc_ldrb_reg(X0, X9, X0), 0x3860_6920);
        assert_eq!(enc_strb_reg(X0, X10, X9), 0x3829_6940);
        assert_eq!(enc_adds_imm(XZR, X0, 4095, false), 0xB13F_FC1F);
        assert_eq!(enc_add_ext_uxtx(SP, SP, X15), 0x8B2F_63FF);
        assert_eq!(enc_sub_ext_uxtx(SP, SP, X15), 0xCB2F_63FF);
        assert_eq!(enc_mrs_cntvct_el0(X0), 0xD53B_E040);
        assert_eq!(enc_ret(), 0xD65F_03C0);
        assert_eq!(enc_svc0(), 0xD400_0001);
        assert_eq!(enc_adr(X0, 16), 0x1000_0080);
        assert_eq!(enc_adrp(X0, 0), 0x9000_0000);
    }

    #[test]
    fn test_minimal_elf_arm64_size_and_file_readelf() {
        let prog = empty_prog(vec![func(
            true,
            "main",
            vec![],
            Type::I64,
            vec![st(StmtKind::Return(int(42)))],
        )]);

        let bytes = compile_to_elf_arm64_bytes(&prog).expect("compile minimal elf arm64");
        assert!(
            bytes.len() <= 256,
            "Minimal ELF64-ARM64 binary must be <= 256 bytes, got {} bytes",
            bytes.len()
        );
        assert_eq!(&bytes[0..4], b"\x7fELF");
        assert_eq!(u16::from_le_bytes([bytes[16], bytes[17]]), ET_DYN);
        assert_eq!(u16::from_le_bytes([bytes[18], bytes[19]]), EM_AARCH64);

        let path = temp_path("_min_arm64");
        compile_to_elf_arm64(&prog, &path).expect("write elf arm64");

        let file_out = Command::new("/usr/bin/file")
            .arg(&path)
            .output()
            .expect("run /usr/bin/file");
        let file_stdout = String::from_utf8_lossy(&file_out.stdout);
        assert!(
            file_stdout.contains("ELF 64-bit LSB")
                && (file_stdout.contains("ARM aarch64") || file_stdout.contains("aarch64")),
            "Unexpected /usr/bin/file output: {}",
            file_stdout
        );

        let readelf_out = Command::new("/usr/bin/readelf")
            .args(["-h", &path])
            .output()
            .expect("run /usr/bin/readelf -h");
        let readelf_stdout = String::from_utf8_lossy(&readelf_out.stdout);
        assert!(
            readelf_stdout.contains("AArch64"),
            "readelf -h missing AArch64: {}",
            readelf_stdout
        );
        assert!(
            readelf_stdout.contains("DYN"),
            "readelf -h missing DYN (PIE): {}",
            readelf_stdout
        );

        let _ = fs::remove_file(&path);
    }

    #[test]
    fn test_minimal_macho64_macos_and_ios_size_format_and_symbols() {
        let prog = empty_prog(vec![func(
            true,
            "add",
            vec![param("a", Type::I64), param("b", Type::I64)],
            Type::I64,
            vec![st(StmtKind::Return(bin(BinOp::Add, var("a"), var("b"))))],
        )]);

        for (platform, expected_plat_id, expected_minos) in [
            (ApplePlatform::MacOS, 1u32, 14u32 << 16),
            (ApplePlatform::IOS, 2u32, 17u32 << 16),
        ] {
            let bytes = compile_to_macho_arm64_bytes(&prog, platform)
                .expect("compile minimal macho64 arm64");
            assert!(
                bytes.len() <= 264,
                "Minimal Mach-O 64 .o must be <= 264 bytes, got {} bytes",
                bytes.len()
            );

            // Verify mach_header_64
            assert_eq!(
                u32::from_le_bytes(bytes[0..4].try_into().unwrap()),
                0xFEED_FACF
            );
            assert_eq!(
                u32::from_le_bytes(bytes[4..8].try_into().unwrap()),
                0x0100_000C
            );
            assert_eq!(u32::from_le_bytes(bytes[12..16].try_into().unwrap()), 1); // MH_OBJECT
            assert_eq!(
                u32::from_le_bytes(bytes[24..28].try_into().unwrap()),
                0,
                "Mach-O 64 header flags must be 0 (no MH_SUBSECTIONS_VIA_SYMBOLS)"
            );

            // Walk load commands to verify LC_BUILD_VERSION and LC_SYMTAB
            let ncmds = u32::from_le_bytes(bytes[16..20].try_into().unwrap());
            assert_eq!(ncmds, 3);
            let mut off = 32usize;
            let mut found_build_ver = false;
            let mut found_add_sym = false;

            for _ in 0..ncmds {
                let cmd = u32::from_le_bytes(bytes[off..off + 4].try_into().unwrap());
                let cmdsize = u32::from_le_bytes(bytes[off + 4..off + 8].try_into().unwrap()) as usize;
                if cmd == 0x32 {
                    // LC_BUILD_VERSION
                    let plat = u32::from_le_bytes(bytes[off + 8..off + 12].try_into().unwrap());
                    let minos = u32::from_le_bytes(bytes[off + 12..off + 16].try_into().unwrap());
                    assert_eq!(plat, expected_plat_id);
                    assert_eq!(minos, expected_minos);
                    found_build_ver = true;
                } else if cmd == 0x02 {
                    // LC_SYMTAB
                    let symoff =
                        u32::from_le_bytes(bytes[off + 8..off + 12].try_into().unwrap()) as usize;
                    let nsyms =
                        u32::from_le_bytes(bytes[off + 12..off + 16].try_into().unwrap()) as usize;
                    let stroff =
                        u32::from_le_bytes(bytes[off + 16..off + 20].try_into().unwrap()) as usize;
                    for i in 0..nsyms {
                        let s = symoff + i * 16;
                        let strx =
                            u32::from_le_bytes(bytes[s..s + 4].try_into().unwrap()) as usize;
                        let n_type = bytes[s + 4];
                        let n_sect = bytes[s + 5];
                        let name_end = bytes[stroff + strx..]
                            .iter()
                            .position(|&b| b == 0)
                            .unwrap();
                        let sym_name =
                            std::str::from_utf8(&bytes[stroff + strx..stroff + strx + name_end])
                                .unwrap();
                        if sym_name == "_add" {
                            assert_eq!(n_type, 0x0F); // N_EXT | N_SECT
                            assert_eq!(n_sect, 1); // __TEXT,__text
                            found_add_sym = true;
                        }
                    }
                }
                off += cmdsize;
            }
            assert!(found_build_ver, "LC_BUILD_VERSION missing");
            assert!(found_add_sym, "LC_SYMTAB missing exported _add symbol");

            // Verify with /usr/bin/file
            let path = temp_path(match platform {
                ApplePlatform::MacOS => "_macos.o",
                ApplePlatform::IOS => "_ios.o",
            });
            compile_to_macho_arm64(&prog, platform, &path).expect("write macho64");
            let file_out = Command::new("/usr/bin/file")
                .arg(&path)
                .output()
                .expect("run /usr/bin/file");
            let file_stdout = String::from_utf8_lossy(&file_out.stdout);
            assert!(
                file_stdout.contains("Mach-O 64-bit arm64 object"),
                "Unexpected /usr/bin/file output for Mach-O: {}",
                file_stdout
            );
            let _ = fs::remove_file(&path);
        }
    }

    #[test]
    fn test_complex_program_determinism_elf_macho_and_c_header() {
        let prog = Program {
            imports: vec![],
            uses: vec![],
            consts: vec![
                ConstDecl {
                    is_pub: true,
                    crate_name: "main".to_string(),
                    name: "MAGIC".to_string(),
                    ty: Type::I64,
                    value: bin(BinOp::Add, int(40), int(2)),
                    span: sp(),
                },
                ConstDecl {
                    is_pub: true,
                    crate_name: "main".to_string(),
                    name: "TAG_BYTE".to_string(),
                    ty: Type::U8,
                    value: int(0x7F),
                    span: sp(),
                },
            ],
            resources: vec![],
            structs: vec![
                StructDecl {
                    is_pub: true,
                    crate_name: "main".to_string(),
                    name: "Inner".to_string(),
                    fields: vec![
                        ("flag".to_string(), Type::U8),
                        ("val".to_string(), Type::I64),
                    ],
                    defaults: vec![Some(int(7)), Some(var("MAGIC"))],
                    span: sp(),
                },
                StructDecl {
                    is_pub: true,
                    crate_name: "main".to_string(),
                    name: "Outer".to_string(),
                    fields: vec![
                        ("inner".to_string(), Type::Struct("Inner".to_string())),
                        ("buf".to_string(), Type::Array(Box::new(Type::U8), 8)),
                        ("view".to_string(), Type::Slice(Box::new(Type::U8))),
                    ],
                    defaults: vec![None, None, None],
                    span: sp(),
                },
            ],
            enums: vec![EnumDecl {
                is_pub: true,
                crate_name: "main".to_string(),
                name: "Status".to_string(),
                variants: vec![
                    EnumVariantDecl {
                        name: "Ok".to_string(),
                        discriminant: 100,
                        payload: None,
                    },
                    EnumVariantDecl {
                        name: "Err".to_string(),
                        discriminant: 404,
                        payload: None,
                    },
                ],
                span: sp(),
            }],
            type_aliases: vec![],
            functions: vec![
                // Recursive function
                func(
                    true,
                    "fact",
                    vec![param("n", Type::I64)],
                    Type::I64,
                    vec![
                        st(StmtKind::If {
                            cond: bin(BinOp::Le, var("n"), int(1)),
                            then_body: vec![st(StmtKind::Return(int(1)))],
                            else_body: vec![],
                        }),
                        st(StmtKind::Return(bin(
                            BinOp::Mul,
                            var("n"),
                            call("fact", vec![bin(BinOp::Sub, var("n"), int(1))]),
                        ))),
                    ],
                ),
                // Function exercising >8 args (stack spill), Slice<u8>, u8, nested struct, enum, match, while/break
                func(
                    true,
                    "process",
                    vec![
                        param("s", Type::Slice(Box::new(Type::U8))),
                        param("code", Type::Enum("Status".to_string())),
                    ],
                    Type::I64,
                    vec![
                        st(StmtKind::Let {
                            name: "o".to_string(),
                            ownership: Ownership::Own,
                            ty: Type::Struct("Outer".to_string()),
                            refinement: None,
                            value: ex(ExprKind::StructLit {
                                name: "Outer".to_string(),
                                fields: vec![
                                    (
                                        "inner".to_string(),
                                        ex(ExprKind::StructLit {
                                            name: "Inner".to_string(),
                                            fields: vec![],
                                        }),
                                    ),
                                    ("buf".to_string(), ex(ExprKind::ArrayRepeat(Box::new(int(3)), 8))),
                                    ("view".to_string(), call("slice.from_str", vec![str_lit("WORD")])),
                                ],
                            }),
                        }),
                        st(StmtKind::FieldAssign {
                            target: "o".to_string(),
                            fields: vec!["inner".to_string(), "flag".to_string()],
                            value: var("TAG_BYTE"),
                        }),
                        st(StmtKind::Let {
                            name: "acc".to_string(),
                            ownership: Ownership::Own,
                            ty: Type::I64,
                            refinement: None,
                            value: int(0),
                        }),
                        st(StmtKind::Let {
                            name: "i".to_string(),
                            ownership: Ownership::Own,
                            ty: Type::I64,
                            refinement: None,
                            value: int(0),
                        }),
                        st(StmtKind::While {
                            cond: bin(BinOp::Lt, var("i"), call("slice.len", vec![var("s")])),
                            invariants: vec![],
                            decreases: None,
                            body: vec![
                                st(StmtKind::If {
                                    cond: bin(BinOp::Ge, var("i"), int(4)),
                                    then_body: vec![st(StmtKind::Break)],
                                    else_body: vec![],
                                }),
                                st(StmtKind::Assign {
                                    name: "acc".to_string(),
                                    value: bin(
                                        BinOp::Add,
                                        var("acc"),
                                        call("slice.load_u8", vec![var("s"), var("i")]),
                                    ),
                                }),
                                st(StmtKind::Assign {
                                    name: "i".to_string(),
                                    value: bin(BinOp::Add, var("i"), int(1)),
                                }),
                            ],
                        }),
                        st(StmtKind::Match {
                            scrutinee: var("code"),
                            arms: vec![
                                MatchArm {
                                    pattern: Some(ex(ExprKind::EnumVariant {
                                        enum_name: "Status".to_string(),
                                        variant: "Ok".to_string(),
                                        payload: None,
                                    })),
                                    binding: None,
                                    body: vec![st(StmtKind::Assign {
                                        name: "acc".to_string(),
                                        value: bin(
                                            BinOp::Add,
                                            var("acc"),
                                            field(field(var("o"), "inner"), "val"),
                                        ),
                                    })],
                                },
                                MatchArm {
                                    pattern: None,
                                    binding: None,
                                    body: vec![st(StmtKind::Return(int(-1)))],
                                },
                            ],
                        }),
                        st(StmtKind::Return(bin(
                            BinOp::Add,
                            var("acc"),
                            index(field(var("o"), "buf"), int(0)),
                        ))),
                    ],
                ),
                // Dead private helper to verify DCE removes unreachable functions
                func(
                    false,
                    "dead_unused_helper",
                    vec![],
                    Type::I64,
                    vec![st(StmtKind::Return(int(999)))],
                ),
                func(
                    true,
                    "main",
                    vec![],
                    Type::I64,
                    vec![
                        st(StmtKind::Let {
                            name: "sl".to_string(),
                            ownership: Ownership::Own,
                            ty: Type::Slice(Box::new(Type::U8)),
                            refinement: None,
                            value: call("slice.from_str", vec![str_lit("HELLO")]),
                        }),
                        st(StmtKind::Return(bin(
                            BinOp::Add,
                            call("fact", vec![int(5)]),
                            call(
                                "process",
                                vec![
                                    var("sl"),
                                    ex(ExprKind::EnumVariant {
                                        enum_name: "Status".to_string(),
                                        variant: "Ok".to_string(),
                                        payload: None,
                                    }),
                                ],
                            ),
                        ))),
                    ],
                ),
            ],
        };

        // 1. 2-run SHA-256 bit-determinism for Linux ARM64 ELF64 PIE
        let elf1 = compile_to_elf_arm64_bytes(&prog).expect("elf arm64 run 1");
        let elf2 = compile_to_elf_arm64_bytes(&prog).expect("elf arm64 run 2");
        assert_eq!(sha256(&elf1), sha256(&elf2), "ELF64-ARM64 not bit-deterministic");

        // 2. 2-run SHA-256 bit-determinism for macOS & iOS Mach-O 64 .o (including __TEXT,__const relocs!)
        let mac1 = compile_to_macho_arm64_bytes(&prog, ApplePlatform::MacOS).expect("macos run 1");
        let mac2 = compile_to_macho_arm64_bytes(&prog, ApplePlatform::MacOS).expect("macos run 2");
        assert_eq!(sha256(&mac1), sha256(&mac2), "macOS Mach-O not bit-deterministic");

        let ios1 = compile_to_macho_arm64_bytes(&prog, ApplePlatform::IOS).expect("ios run 1");
        let ios2 = compile_to_macho_arm64_bytes(&prog, ApplePlatform::IOS).expect("ios run 2");
        assert_eq!(sha256(&ios1), sha256(&ios2), "iOS Mach-O not bit-deterministic");
        assert_ne!(mac1, ios1, "macOS and iOS LC_BUILD_VERSION must differ");

        // Verify artifact has rodata relocs and dead_unused_helper was DCE'd
        let art = compile_to_object_artifact(&prog).expect("artifact");
        assert!(!art.rodata.is_empty());
        assert!(!art.rodata_relocs.is_empty());
        assert!(art.exports.contains_key("fact"));
        assert!(art.exports.contains_key("process"));
        assert!(art.exports.contains_key("main"));
        assert!(!art.exports.contains_key("dead_unused_helper"));

        // Verify /usr/bin/file recognizes complex Mach-O with __TEXT,__const & relocs
        let path = temp_path("_complex_macos.o");
        compile_to_macho_arm64(&prog, ApplePlatform::MacOS, &path).expect("write complex macho");
        let file_out = Command::new("/usr/bin/file")
            .arg(&path)
            .output()
            .expect("run /usr/bin/file");
        let file_stdout = String::from_utf8_lossy(&file_out.stdout);
        assert!(
            file_stdout.contains("Mach-O 64-bit arm64 object"),
            "Unexpected /usr/bin/file output: {}",
            file_stdout
        );
        let _ = fs::remove_file(&path);

        // 3. Verify C11 ABI header generation
        let hdr = generate_c_header(&prog, "my_word_lib_h");
        assert!(hdr.contains("#ifndef MY_WORD_LIB_H"));
        assert!(hdr.contains("#include <stdint.h>"));
        assert!(hdr.contains("#include <stdbool.h>"));
        assert!(hdr.contains("typedef struct {\n    const void* ptr;\n    int64_t len;\n} word_slice_t;"));
        assert!(hdr.contains("static const int64_t MAGIC = INT64_C(42);"));
        assert!(hdr.contains("static const uint8_t TAG_BYTE = 127U;"));
        assert!(hdr.contains("typedef int64_t Status;"));
        assert!(hdr.contains("static const Status Status_Ok = INT64_C(100);"));
        assert!(hdr.contains("typedef struct Inner {"));
        assert!(hdr.contains("typedef struct Outer {"));
        assert!(hdr.contains("int64_t fact(int64_t n);"));
        assert!(hdr.contains("int64_t process(word_slice_t s, Status code);"));
        assert!(hdr.contains("int64_t main(void);"));
        assert!(!hdr.contains("dead_unused_helper"));

        // Verify generated C11 header compiles cleanly under strict C11 (-Wall -Wextra -Werror)
        if std::path::Path::new("/usr/bin/cc").exists() {
            let hdr_path = temp_path("_abi.h");
            let c_src_path = temp_path("_abi_check.c");
            fs::write(&hdr_path, &hdr).expect("write generated C header");
            fs::write(
                &c_src_path,
                format!("#include \"{}\"\nint _word_abi_check_ok = 1;\n", hdr_path),
            )
            .expect("write C syntax probe");
            let cc_out = Command::new("/usr/bin/cc")
                .args(["-std=c11", "-Wall", "-Wextra", "-Werror", "-fsyntax-only", &c_src_path])
                .output()
                .expect("run /usr/bin/cc");
            let _ = fs::remove_file(&hdr_path);
            let _ = fs::remove_file(&c_src_path);
            assert!(
                cc_out.status.success(),
                "Generated C11 header failed strict cc -std=c11 check:\n{}\n{}",
                String::from_utf8_lossy(&cc_out.stdout),
                String::from_utf8_lossy(&cc_out.stderr)
            );
        }
    }

    #[test]
    fn test_apple_macho_rejects_linux_syscalls_and_hw_fail_closed() {
        for forbidden_call in [
            call("io.println", vec![int(1)]),
            call("io.write_str", vec![str_lit("hi")]),
            call("clock.now_ns", vec![]),
            call("mem.alloc", vec![int(64)]),
            call("mem.free", vec![int(0), int(64)]),
            call("os.argc", vec![]),
            call("hw.rdtsc", vec![]),
        ] {
            let prog = empty_prog(vec![func(
                true,
                "bad",
                vec![],
                Type::I64,
                vec![st(StmtKind::Return(forbidden_call))],
            )]);
            let mac_err = compile_to_macho_arm64_bytes(&prog, ApplePlatform::MacOS);
            assert!(
                mac_err.is_err(),
                "macOS Mach-O must reject raw syscall/hw intrinsic fail-closed"
            );
            let ios_err = compile_to_macho_arm64_bytes(&prog, ApplePlatform::IOS);
            assert!(
                ios_err.is_err(),
                "iOS Mach-O must reject raw syscall/hw intrinsic fail-closed"
            );
        }
    }

    #[test]
    fn test_elf_arm64_syscalls_and_stack_spill_args() {
        // Test >8 arguments (stack spill) + Linux ARM64 syscalls (io.println, mem.alloc, mem.free, clock.now_ns)
        let mut many_params = Vec::new();
        let mut sum_expr = int(0);
        for i in 0..10 {
            let name = format!("p{}", i);
            many_params.push(param(&name, Type::I64));
            sum_expr = bin(BinOp::Add, sum_expr, var(&name));
        }
        let prog = empty_prog(vec![
            func(
                false,
                "sum10",
                many_params,
                Type::I64,
                vec![st(StmtKind::Return(sum_expr))],
            ),
            func(
                true,
                "main",
                vec![],
                Type::I64,
                vec![
                    st(StmtKind::Let {
                        name: "buf".to_string(),
                        ownership: Ownership::Own,
                        ty: Type::I64,
                        refinement: None,
                        value: call("mem.alloc", vec![int(4096)]),
                    }),
                    st(StmtKind::Let {
                        name: "t".to_string(),
                        ownership: Ownership::Own,
                        ty: Type::I64,
                        refinement: None,
                        value: call("clock.now_ns", vec![]),
                    }),
                    st(StmtKind::Expr(call("io.println", vec![var("t")]))),
                    st(StmtKind::Expr(call("mem.free", vec![var("buf"), int(4096)]))),
                    st(StmtKind::Return(call(
                        "sum10",
                        (1..=10).map(int).collect(),
                    ))),
                ],
            ),
        ]);

        let bytes = compile_to_elf_arm64_bytes(&prog).expect("compile syscalls + 10-arg elf");
        assert!(bytes.len() > 256);
        assert_eq!(&bytes[0..4], b"\x7fELF");
    }

    #[test]
    fn test_aarch64_bool_param_abi_normalization() {
        let decode_words = |code: &[u8]| -> Vec<u32> {
            assert_eq!(code.len() % 4, 0);
            code.chunks_exact(4)
                .map(|c| u32::from_le_bytes(c.try_into().unwrap()))
                .collect()
        };

        // 1. Leaf fast-path single bool param: `pub fn leaf_bool(flag: bool) -> bool { ret flag }`
        let leaf_prog = empty_prog(vec![func(
            true,
            "leaf_bool",
            vec![param("flag", Type::Bool)],
            Type::Bool,
            vec![st(StmtKind::Return(var("flag")))],
        )]);
        let leaf_art = compile_to_object_artifact(&leaf_prog).expect("leaf_bool compile");
        let leaf_words = decode_words(&leaf_art.code);
        let expected_x0_norm = [
            enc_and_u8(X0, X0),
            enc_cmp_imm(X0, 0),
            enc_cset(X0, COND_NE),
        ];
        assert!(
            leaf_words.windows(3).any(|w| w == expected_x0_norm),
            "leaf bool param must emit `and x0, x0, #0xff; cmp x0, #0; cset x0, ne`, got {:08x?}",
            leaf_words
        );

        // 2. Leaf fast-path binop on two bool params: `pub fn bool_eq(a: bool, b: bool) -> bool { ret a == b }`
        let leaf_eq_prog = empty_prog(vec![func(
            true,
            "bool_eq",
            vec![param("a", Type::Bool), param("b", Type::Bool)],
            Type::Bool,
            vec![st(StmtKind::Return(bin(BinOp::Eq, var("a"), var("b"))))],
        )]);
        let leaf_eq_art = compile_to_object_artifact(&leaf_eq_prog).expect("bool_eq compile");
        let leaf_eq_words = decode_words(&leaf_eq_art.code);
        let expected_x9_norm = [
            enc_and_u8(X9, X9),
            enc_cmp_imm(X9, 0),
            enc_cset(X9, COND_NE),
        ];
        let expected_x10_norm = [
            enc_and_u8(X10, X10),
            enc_cmp_imm(X10, 0),
            enc_cset(X10, COND_NE),
        ];
        assert!(
            leaf_eq_words.windows(3).any(|w| w == expected_x9_norm),
            "leaf binop lhs bool param must normalize via 0xff mask + cset"
        );
        assert!(
            leaf_eq_words.windows(3).any(|w| w == expected_x10_norm),
            "leaf binop rhs bool param must normalize via 0xff mask + cset"
        );

        // 3. General frame path with BOTH register bool (x0) AND 9th stack-spilled bool param!
        let mut params = vec![param("b0", Type::Bool)];
        for i in 1..8 {
            params.push(param(&format!("p{}", i), Type::I64));
        }
        params.push(param("b8_stack", Type::Bool));
        params.push(param("u9_stack", Type::U8));
        let frame_prog = empty_prog(vec![func(
            true,
            "many_bools",
            params,
            Type::I64,
            vec![
                st(StmtKind::Let {
                    name: "r".to_string(),
                    ownership: Ownership::Copy,
                    ty: Type::I64,
                    refinement: None,
                    value: bin(
                        BinOp::Add,
                        bin(BinOp::Add, var("b0"), var("b8_stack")),
                        var("u9_stack"),
                    ),
                }),
                st(StmtKind::Return(var("r"))),
            ],
        )]);
        let frame_art = compile_to_object_artifact(&frame_prog).expect("many_bools compile");
        let frame_words = decode_words(&frame_art.code);
        assert!(
            frame_words.windows(3).any(|w| w == expected_x0_norm),
            "register bool param (x0) must emit `and x0, x0, #0xff; cmp x0, #0; cset x0, ne`"
        );
        assert!(
            frame_words.windows(3).any(|w| w == expected_x9_norm),
            "stack-spilled bool param (loaded into x9) must emit `and x9, x9, #0xff; cmp x9, #0; cset x9, ne`"
        );
        assert!(
            !frame_words.contains(&enc_str_uimm(X9, FP, 2)),
            "stack-spilled bool param must NOT overwrite caller stack slot [FP + 16]"
        );
        assert!(
            !frame_words.contains(&enc_str_uimm(X9, FP, 3)),
            "stack-spilled u8 param must NOT overwrite caller stack slot [FP + 24]"
        );
    }
}

