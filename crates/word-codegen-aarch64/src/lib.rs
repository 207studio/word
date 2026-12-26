mod abi;
mod darwin;
mod linux_rt;
pub mod macho64;
#[cfg(all(test, target_os = "macos", target_arch = "aarch64"))]
mod native_tests;
mod num;
mod regs;
mod rt;
#[cfg(test)]
mod runtime_tests;
mod select;

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
#[cfg(unix)]
use std::os::unix::fs::PermissionsExt;

use abi::{AbiArg, AbiAssigner, ArgLoc};
use num::{enc_fmov_from_gpr, enc_fmov_to_gpr, enc_mem};
use regs::{FnLayout, Fusion};
use word_ast::ast::Program;
use word_ir::regalloc::Location;
use word_ir::{
    BasicBlock, BlockId, Inst, IntrinsicKind, IrBinOp, IrFunc, IrModule, IrParam, IrRetTy, IrType,
    IrUnOp, MemWidth, Terminator, ValueId,
};
use word_ir_lower::{compile_to_ir, LowerOptions};

const EHDR_SIZE: u64 = 64;
const PHDR_SIZE: u64 = 56;
const EM_AARCH64: u16 = 183;
const ET_DYN: u16 = 3;
const PT_LOAD: u32 = 1;
const PT_GNU_STACK: u32 = 0x6474_e551;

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
const SYS_MREMAP: u64 = 216;
const SYS_CLONE: u64 = 220;
const SYS_EXECVE: u64 = 221;
const SYS_MMAP: u64 = 222;
const SYS_WAIT4: u64 = 260;
const MSG_NOSIGNAL: u16 = 0x4000;
const FUTEX_WAIT_PRIVATE: u16 = 128;
const FUTEX_WAKE_PRIVATE: u16 = 129;
const APPLE_LIMIT: &str = "E_TARGET_UNSUPPORTED";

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

const COND_EQ: u32 = 0x0;
const COND_NE: u32 = 0x1;
const COND_CS: u32 = 0x2;
const COND_CC: u32 = 0x3;
const COND_MI: u32 = 0x4;
const COND_VS: u32 = 0x6;
const COND_HI: u32 = 0x8;
const COND_LS: u32 = 0x9;
const COND_GE: u32 = 0xA;
const COND_LT: u32 = 0xB;
const COND_GT: u32 = 0xC;
const COND_LE: u32 = 0xD;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Arm64Reloc {
    pub code_offset: usize,
    pub rodata_offset: usize,
    pub reg: u8,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Arm64ExternReloc {
    pub code_offset: usize,
    pub symbol: String,
}

#[derive(Debug, Clone)]
pub struct Arm64Artifact {
    pub code: Vec<u8>,
    pub rodata: Vec<u8>,
    pub entry_offset: usize,
    pub exports: BTreeMap<String, usize>,
    pub rodata_relocs: Vec<Arm64Reloc>,
    pub extern_relocs: Vec<Arm64ExternReloc>,
}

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
    debug_assert!(rd != SP || rm != SP);
    enc_orr(rd, XZR, rm)
}

#[inline]
fn enc_mov_sp(rd: u32, rn: u32) -> u32 {
    enc_add_imm(rd, rn, 0, false)
}

#[inline]
fn enc_add_imm(rd: u32, rn: u32, imm12: u32, shift12: bool) -> u32 {
    0x9100_0000 | ((shift12 as u32) << 22) | ((imm12 & 0xFFF) << 10) | ((rn & 31) << 5) | (rd & 31)
}

#[inline]
fn enc_sub_imm(rd: u32, rn: u32, imm12: u32, shift12: bool) -> u32 {
    0xD100_0000 | ((shift12 as u32) << 22) | ((imm12 & 0xFFF) << 10) | ((rn & 31) << 5) | (rd & 31)
}

#[inline]
fn enc_adds_imm(rd: u32, rn: u32, imm12: u32, shift12: bool) -> u32 {
    0xB100_0000 | ((shift12 as u32) << 22) | ((imm12 & 0xFFF) << 10) | ((rn & 31) << 5) | (rd & 31)
}

#[inline]
fn enc_subs_imm(rd: u32, rn: u32, imm12: u32, shift12: bool) -> u32 {
    0xF100_0000 | ((shift12 as u32) << 22) | ((imm12 & 0xFFF) << 10) | ((rn & 31) << 5) | (rd & 31)
}

#[inline]
fn enc_add_reg(rd: u32, rn: u32, rm: u32) -> u32 {
    0x8B00_0000 | ((rm & 31) << 16) | ((rn & 31) << 5) | (rd & 31)
}

#[inline]
fn enc_sub_reg(rd: u32, rn: u32, rm: u32) -> u32 {
    0xCB00_0000 | ((rm & 31) << 16) | ((rn & 31) << 5) | (rd & 31)
}

#[inline]
fn enc_subs_reg(rd: u32, rn: u32, rm: u32) -> u32 {
    0xEB00_0000 | ((rm & 31) << 16) | ((rn & 31) << 5) | (rd & 31)
}

#[inline]
fn enc_add_ext_uxtx(rd: u32, rn: u32, rm: u32) -> u32 {
    0x8B20_6000 | ((rm & 31) << 16) | ((rn & 31) << 5) | (rd & 31)
}

#[inline]
fn enc_sub_ext_uxtx(rd: u32, rn: u32, rm: u32) -> u32 {
    0xCB20_6000 | ((rm & 31) << 16) | ((rn & 31) << 5) | (rd & 31)
}

#[inline]
fn enc_cmp_reg(rn: u32, rm: u32) -> u32 {
    enc_subs_reg(XZR, rn, rm)
}

#[inline]
fn enc_cmp_imm(rn: u32, imm12: u32) -> u32 {
    enc_subs_imm(XZR, rn, imm12, false)
}

#[inline]
fn enc_mul(rd: u32, rn: u32, rm: u32) -> u32 {
    enc_madd(rd, rn, rm, XZR)
}

#[inline]
fn enc_madd(rd: u32, rn: u32, rm: u32, ra: u32) -> u32 {
    0x9B00_0000 | ((rm & 31) << 16) | ((ra & 31) << 10) | ((rn & 31) << 5) | (rd & 31)
}

#[inline]
fn enc_msub(rd: u32, rn: u32, rm: u32, ra: u32) -> u32 {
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
    0x9240_1C00 | ((rn & 31) << 5) | (rd & 31)
}

#[inline]
fn enc_and_0x7f(rd: u32, rn: u32) -> u32 {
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
    debug_assert!((1..64).contains(&shift));
    let immr = (64 - shift) & 63;
    let imms = (63 - shift) & 63;
    0xD340_0000 | (immr << 16) | (imms << 10) | ((rn & 31) << 5) | (rd & 31)
}

#[inline]
fn enc_lsr_imm(rd: u32, rn: u32, shift: u32) -> u32 {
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
fn enc_brk(imm16: u16) -> u32 {
    0xD420_0000 | ((imm16 as u32) << 5)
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
fn enc_strb_uimm(rt: u32, rn: u32, imm12: u32) -> u32 {
    0x3900_0000 | ((imm12 & 0xFFF) << 10) | ((rn & 31) << 5) | (rt & 31)
}

#[inline]
fn enc_ldr_reg(rt: u32, rn: u32, rm: u32, scale_lsl3: bool) -> u32 {
    let s_bit = if scale_lsl3 { 0x1000 } else { 0 };
    0xF860_6800 | s_bit | ((rm & 31) << 16) | ((rn & 31) << 5) | (rt & 31)
}

#[inline]
#[allow(dead_code)]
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
#[allow(dead_code)]
fn enc_push_16(rt: u32) -> u32 {
    0xF81F_0FE0 | (rt & 31)
}

#[inline]
#[allow(dead_code)]
fn enc_pop_16(rt: u32) -> u32 {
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
#[allow(dead_code)]
fn enc_mrs_cntvct_el0(rd: u32) -> u32 {
    0xD53B_E040 | (rd & 31)
}

#[derive(Default)]
struct RuntimeNeeds {
    os_rsp: bool,
    print_i64: bool,
    println_str: bool,
    os_argv: bool,
    fs_open: bool,
    net_listen: bool,
    net_connect: bool,
    os_exec_sh: bool,
    env: bool,
    thread_spawn: bool,
    thread_join: bool,
}

impl RuntimeNeeds {
    fn scan(module: &IrModule) -> Self {
        let mut needs = Self::default();
        for func in &module.functions {
            for bb in &func.blocks {
                for inst in &bb.insts {
                    if let Inst::Intrinsic { kind, args, .. } = inst {
                        match kind {
                            IntrinsicKind::OsArgc => needs.os_rsp = true,
                            IntrinsicKind::OsArgv => {
                                needs.os_rsp = true;
                                needs.os_argv = true;
                            }
                            IntrinsicKind::IoPrintI64 => needs.print_i64 = true,
                            IntrinsicKind::IoWrite if args.len() == 1 => needs.print_i64 = true,
                            IntrinsicKind::IoPrintln => {
                                if args.len() == 1 {
                                    needs.print_i64 = true;
                                } else {
                                    needs.println_str = true;
                                }
                            }
                            IntrinsicKind::FsOpen => needs.fs_open = true,
                            IntrinsicKind::NetTcpListen => needs.net_listen = true,
                            IntrinsicKind::NetTcpConnect => needs.net_connect = true,
                            IntrinsicKind::OsExecSh => needs.os_exec_sh = true,
                            IntrinsicKind::OsEnv | IntrinsicKind::OsEnvLen => {
                                needs.os_rsp = true;
                                needs.env = true;
                            }
                            IntrinsicKind::ThreadSpawn => needs.thread_spawn = true,
                            IntrinsicKind::ThreadJoin => needs.thread_join = true,
                            _ => {}
                        }
                    }
                }
            }
        }
        needs
    }
}

#[derive(Clone, Copy)]
enum Branch {
    Always,
    Zero(u32),
    Nonzero(u32),
    Flags(u32),
}

struct BranchFixup(usize, Branch, BlockId);

struct CallOperands<'a> {
    dst: Option<ValueId>,
    dst_len: Option<ValueId>,
    callee: word_ir::FuncId,
    args: &'a [ValueId],
    sret: Option<ValueId>,
}

struct CodegenAArch64 {
    code: Vec<u8>,
    rodata: Vec<u8>,
    string_offsets: BTreeMap<u32, usize>,
    rodata_relocs: Vec<Arm64Reloc>,
    bss_relocs: Vec<(usize, u32)>,
    fn_offsets: BTreeMap<String, usize>,
    lines: word_ir::debug::LineTable,
    call_fixups: Vec<(usize, String)>,
    extern_relocs: Vec<Arm64ExternReloc>,
    apple_abi: bool,
    addr_fixups: Vec<(usize, u32, String)>,
    runtime_needed: BTreeSet<&'static str>,
    libsystem: BTreeSet<&'static str>,
    frame_limit: Option<u32>,
}

pub fn compile_to_object_artifact(prog: &Program) -> Result<Arm64Artifact, String> {
    let module = compile_to_ir(
        prog,
        LowerOptions {
            keep_pub_exports: true,
        },
    )?;

    object_artifact_from_module(&module)
}

fn object_artifact_from_module(module: &IrModule) -> Result<Arm64Artifact, String> {
    apple_artifact(module, macho64::ApplePlatform::MacOS)
}

fn apple_artifact(
    module: &IrModule,
    platform: macho64::ApplePlatform,
) -> Result<Arm64Artifact, String> {
    finish_apple_artifact(module, apple_codegen(module, platform)?)
}

fn apple_codegen(
    module: &IrModule,
    platform: macho64::ApplePlatform,
) -> Result<CodegenAArch64, String> {
    let has_export = module
        .functions
        .iter()
        .any(|f| f.is_pub || f.is_extern_c || f.name == "main");
    if !has_export {
        return Err(
            "codegen (macho-arm64): no exported `pub fn` or `main` function found".to_string(),
        );
    }

    for kind in intrinsics_of(module) {
        let forbidden = matches!(
            kind,
            IntrinsicKind::HwOut | IntrinsicKind::HwIn | IntrinsicKind::OsSyscall6
        ) || (platform == macho64::ApplePlatform::IOS
            && kind == IntrinsicKind::OsExecSh);
        if forbidden {
            return Err(format!(
                "{}: codegen (macho-arm64): intrinsic '{:?}' is not available on {:?}",
                APPLE_LIMIT, kind, platform
            ));
        }
    }

    check_main_return(module, "macho-arm64")?;

    let mut cg = CodegenAArch64::new();
    cg.apple_abi = true;
    cg.limit_thread_frames(module);
    for func in &module.functions {
        cg.compile_fn(func, module, true)?;
    }
    cg.emit_darwin_runtime()?;
    cg.patch_calls()?;
    cg.patch_func_addrs()?;
    Ok(cg)
}

fn finish_apple_artifact(module: &IrModule, cg: CodegenAArch64) -> Result<Arm64Artifact, String> {
    let mut exports = BTreeMap::new();
    for func in &module.functions {
        if func.is_pub || func.is_extern_c || func.name == "main" {
            let symbol = func.export_name.as_ref().unwrap_or(&func.name);
            if module.externs.iter().any(|e| &e.name == symbol) {
                return Err(format!(
                    "codegen (macho-arm64): symbol '{}' is both imported and exported",
                    symbol
                ));
            }
            if let Some(&off) = cg.fn_offsets.get(&func.name) {
                if exports.insert(symbol.clone(), off).is_some() {
                    return Err(format!(
                        "codegen (macho-arm64): duplicate exported symbol '{}'",
                        symbol
                    ));
                }
            }
        }
    }
    if let Some(symbol) = cg.libsystem.iter().find(|s| exports.contains_key(**s)) {
        return Err(format!(
            "codegen (macho-arm64): exported symbol '{}' collides with a libSystem symbol the object imports",
            symbol
        ));
    }
    let entry_offset = exports.get("main").copied().unwrap_or(0);

    Ok(Arm64Artifact {
        code: cg.code,
        rodata: cg.rodata,
        entry_offset,
        exports,
        rodata_relocs: cg.rodata_relocs,
        extern_relocs: cg.extern_relocs,
    })
}

pub fn compile_to_elf_arm64_bytes(prog: &Program) -> Result<Vec<u8>, String> {
    let module = compile_to_ir(
        prog,
        LowerOptions {
            keep_pub_exports: false,
        },
    )?;

    elf_from_module(&module)
}

pub fn compile_ir_to_elf_arm64_bytes(module: &IrModule) -> Result<Vec<u8>, String> {
    elf_from_module(module)
}

fn intrinsics_of(module: &IrModule) -> BTreeSet<IntrinsicKind> {
    module
        .functions
        .iter()
        .flat_map(|f| &f.blocks)
        .flat_map(|b| &b.insts)
        .filter_map(|i| match i {
            Inst::Intrinsic { kind, .. } => Some(*kind),
            _ => None,
        })
        .collect()
}

fn elf_from_module(module: &IrModule) -> Result<Vec<u8>, String> {
    if !module.externs.is_empty() {
        let names: Vec<&str> = module.externs.iter().map(|e| e.name.as_str()).collect();
        return Err(format!(
            "codegen (elf-arm64): static executables are not linked; unresolved extern symbol(s): {}",
            names.join(", ")
        ));
    }
    check_main_return(module, "elf-arm64")?;

    let entry_id = module
        .entry
        .ok_or_else(|| "codegen (elf-arm64): missing entry function 'main'".to_string())?;
    let entry_name = module.functions[entry_id.0 as usize].name.clone();

    for kind in intrinsics_of(module) {
        if matches!(kind, IntrinsicKind::HwOut | IntrinsicKind::HwIn) {
            return Err(format!(
                "codegen (elf-arm64): bare-metal hardware intrinsic '{:?}' is forbidden in Linux ELF executables",
                kind
            ));
        }
    }

    let needs = RuntimeNeeds::scan(module);
    let mut cg = CodegenAArch64::new();
    cg.limit_thread_frames(module);

    if needs.os_rsp {
        cg.emit_load_bss_addr(X9);
        cg.emit_u32(enc_mov_sp(X10, SP));
        cg.emit_u32(enc_str_uimm(X10, X9, 0));
    }
    cg.emit_bl_placeholder(&entry_name);
    cg.emit_u32(enc_movz(X8, SYS_EXIT_GROUP as u16, 0));
    cg.emit_u32(enc_svc0());

    if needs.print_i64 {
        cg.emit_runtime_print_i64();
    }
    if needs.println_str {
        cg.emit_runtime_println_str();
    }
    if needs.os_argv {
        cg.emit_runtime_os_argv();
    }
    if needs.fs_open {
        cg.emit_runtime_fs_open();
    }
    if needs.net_listen {
        cg.emit_runtime_net_tcp_listen();
    }
    if needs.net_connect {
        cg.emit_runtime_net_tcp_connect();
    }
    if needs.os_exec_sh {
        cg.emit_runtime_os_exec_sh();
    }
    if needs.env {
        cg.emit_linux_runtime_env();
    }
    if needs.thread_spawn {
        cg.emit_linux_runtime_thread_spawn();
    }
    if needs.thread_join {
        cg.emit_linux_runtime_thread_join();
    }

    for func in &module.functions {
        cg.compile_fn(func, module, false)?;
    }

    cg.patch_calls()?;
    cg.patch_func_addrs()?;

    let phdr_count: u64 = if needs.os_rsp { 3 } else { 2 };
    let header_size = EHDR_SIZE + PHDR_SIZE * phdr_count;
    let code_len = cg.code.len();
    let payload_len = code_len + cg.rodata.len();
    let bss_vaddr = (header_size + payload_len as u64 + 0xFFFF) & !0xFFFF;

    cg.patch_rodata_adrp_elf(header_size, code_len)?;
    cg.patch_bss_adrp_elf(header_size, bss_vaddr)?;

    let mut payload = Vec::with_capacity(payload_len);
    payload.extend_from_slice(&cg.code);
    payload.extend_from_slice(&cg.rodata);

    Ok(wrap_elf64_arm64_pie_wx(&payload, needs.os_rsp, bss_vaddr))
}

pub fn compile_to_elf_arm64(prog: &Program, path: &str) -> Result<(), String> {
    let elf = compile_to_elf_arm64_bytes(prog)?;
    fs::write(path, &elf).map_err(|e| format!("failed to write {}: {}", path, e))?;
    #[cfg(unix)]
    fs::set_permissions(path, fs::Permissions::from_mode(0o755)).map_err(|e| e.to_string())?;
    Ok(())
}

fn check_main_return(module: &IrModule, target: &str) -> Result<(), String> {
    let main = module
        .entry
        .and_then(|id| module.functions.get(id.0 as usize));
    match main.map(|f| f.ret_ty) {
        Some(IrRetTy::Scalar(ty)) if ty.is_float() => Err(format!(
            "codegen ({}): 'main' cannot return a float",
            target
        )),
        Some(IrRetTy::SRet(_)) => Err(format!(
            "codegen ({}): 'main' cannot return an aggregate",
            target
        )),
        _ => Ok(()),
    }
}

fn value_ty(func: &IrFunc, v: ValueId) -> Result<IrType, String> {
    func.value_types
        .get(v.0 as usize)
        .copied()
        .ok_or_else(|| format!("codegen (aarch64): untyped value v{}", v.0))
}

impl CodegenAArch64 {
    fn new() -> Self {
        Self {
            code: Vec::with_capacity(4096),
            rodata: Vec::with_capacity(512),
            string_offsets: BTreeMap::new(),
            rodata_relocs: Vec::new(),
            bss_relocs: Vec::new(),
            fn_offsets: BTreeMap::new(),
            lines: word_ir::debug::LineTable::default(),
            call_fixups: Vec::new(),
            extern_relocs: Vec::new(),
            apple_abi: false,
            addr_fixups: Vec::new(),
            runtime_needed: BTreeSet::new(),
            libsystem: BTreeSet::new(),
            frame_limit: None,
        }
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

    fn emit_add_disp(&mut self, dst: u32, base: u32, disp: i32) {
        if disp == 0 {
            if dst != base {
                self.emit_u32(enc_mov_reg(dst, base));
            }
            return;
        }
        if disp > 0 && disp <= 4095 {
            self.emit_u32(enc_add_imm(dst, base, disp as u32, false));
        } else if disp < 0 && -(disp as i64) <= 4095 {
            self.emit_u32(enc_sub_imm(dst, base, (-(disp as i64)) as u32, false));
        } else {
            let tmp = if dst != base { dst } else { X15 };
            if disp > 0 {
                self.emit_mov_imm64(tmp, disp as u64);
                if base == SP {
                    self.emit_u32(enc_add_ext_uxtx(dst, base, tmp));
                } else {
                    self.emit_u32(enc_add_reg(dst, base, tmp));
                }
            } else {
                self.emit_mov_imm64(tmp, (-(disp as i64)) as u64);
                self.emit_u32(enc_sub_reg(dst, base, tmp));
            }
        }
    }

    fn emit_load_reg_disp(&mut self, rt: u32, base: u32, disp: i32, width: MemWidth) {
        self.emit_mem(true, rt, base, disp, width);
    }

    fn emit_store_reg_disp(&mut self, base: u32, disp: i32, rt: u32, width: MemWidth) {
        self.emit_mem(false, rt, base, disp, width);
    }

    fn emit_mem(&mut self, load: bool, rt: u32, base: u32, disp: i32, width: MemWidth) {
        if let Some(inst) = enc_mem(load, width, rt, base, disp) {
            self.emit_u32(inst);
            return;
        }
        self.emit_add_disp(X15, base, disp);
        if let Some(inst) = enc_mem(load, width, rt, X15, 0) {
            self.emit_u32(inst);
        }
    }

    fn emit_load_fp(&mut self, rt: u32, disp: i32, width: MemWidth) {
        self.emit_load_reg_disp(rt, FP, disp, width);
    }

    fn emit_store_fp(&mut self, disp: i32, rt: u32, width: MemWidth) {
        self.emit_store_reg_disp(FP, disp, rt, width);
    }

    fn intern_str_id(&mut self, str_id: u32, module: &IrModule) -> Result<usize, String> {
        if let Some(&off) = self.string_offsets.get(&str_id) {
            return Ok(off);
        }
        let s = module
            .strings
            .get(str_id as usize)
            .ok_or_else(|| format!("codegen (aarch64): invalid StrId({})", str_id))?;
        let off = self.rodata.len();
        self.rodata.extend_from_slice(s.as_bytes());
        self.rodata.push(0);
        self.string_offsets.insert(str_id, off);
        Ok(off)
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
        let words = (target as isize - pos as isize) / 4;
        if !(-(1 << 25)..(1 << 25)).contains(&words) {
            return Err("codegen (aarch64): branch target out of ±128MB B range".to_string());
        }
        let inst = enc_b(words as i32);
        self.code[pos..pos + 4].copy_from_slice(&inst.to_le_bytes());
        Ok(())
    }

    fn patch_b_cond(&mut self, pos: usize, cond: u32, target: usize) -> Result<(), String> {
        let words = (target as isize - pos as isize) / 4;
        if !(-(1 << 18)..(1 << 18)).contains(&words) {
            return Err(
                "codegen (aarch64): conditional branch target out of ±1MB range".to_string(),
            );
        }
        let inst = enc_b_cond(cond, words as i32);
        self.code[pos..pos + 4].copy_from_slice(&inst.to_le_bytes());
        Ok(())
    }

    fn patch_cbz(&mut self, pos: usize, rt: u32, target: usize) -> Result<(), String> {
        let words = (target as isize - pos as isize) / 4;
        if !(-(1 << 18)..(1 << 18)).contains(&words) {
            return Err("codegen (aarch64): CBZ target out of ±1MB range".to_string());
        }
        let inst = enc_cbz(rt, words as i32);
        self.code[pos..pos + 4].copy_from_slice(&inst.to_le_bytes());
        Ok(())
    }

    fn patch_cbnz(&mut self, pos: usize, rt: u32, target: usize) -> Result<(), String> {
        let words = (target as isize - pos as isize) / 4;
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

    fn try_compile_leaf(&mut self, func: &IrFunc) -> bool {
        if let Some(val) = func.leaf_const_ret {
            let imm = if matches!(func.ret_ty, IrRetTy::Scalar(IrType::U8)) {
                (val & 0xFF) as u64
            } else {
                val as u64
            };
            self.emit_mov_imm64(X0, imm);
            self.emit_u32(enc_ret());
            return true;
        }

        if func.blocks.len() != 1
            || !func.blocks[0].params.is_empty()
            || func.params.len() > 8
            || matches!(func.ret_ty, IrRetTy::SRet(_) | IrRetTy::Slice)
            || matches!(func.ret_ty, IrRetTy::Scalar(ty) if ty.is_float())
            || func
                .params
                .iter()
                .any(|p| matches!(p, IrParam::Scalar { ty, .. } if ty.is_float()))
        {
            return false;
        }

        let mut param_regs: BTreeMap<ValueId, (u32, IrType)> = BTreeMap::new();
        for (i, p) in func.params.iter().enumerate() {
            match *p {
                IrParam::Scalar { val, ty, .. } => {
                    param_regs.insert(val, (i as u32, ty));
                }
                IrParam::AggPtr { ptr, .. } => {
                    param_regs.insert(ptr, (i as u32, IrType::Ptr));
                }
                IrParam::Slice { .. } => return false,
            }
        }

        let bb0 = &func.blocks[0];
        let Terminator::Return {
            val: ret_opt,
            len: None,
        } = bb0.term
        else {
            return false;
        };

        let mut consts: BTreeMap<ValueId, i64> = BTreeMap::new();
        let mut compute_inst: Option<&Inst> = None;
        for inst in &bb0.insts {
            match inst {
                Inst::ConstInt { dst, val, .. } => {
                    consts.insert(*dst, *val);
                }
                Inst::BinOp { .. } | Inst::UnOp { .. } | Inst::MaskU8 { .. } => {
                    if compute_inst.is_some() {
                        return false;
                    }
                    compute_inst = Some(inst);
                }
                _ => return false,
            }
        }

        let is_atom = |v: ValueId| param_regs.contains_key(&v) || consts.contains_key(&v);

        let Some(ret_val) = ret_opt else {
            if compute_inst.is_some() {
                return false;
            }
            self.emit_u32(enc_movz(X0, 0, 0));
            self.emit_u32(enc_ret());
            return true;
        };

        match compute_inst {
            None => {
                if !is_atom(ret_val) {
                    return false;
                }
                self.emit_leaf_atom(ret_val, X0, &param_regs, &consts);
            }
            Some(Inst::UnOp { dst, op, val })
                if *dst == ret_val && is_atom(*val) && *op != IrUnOp::FNeg =>
            {
                let Ok(ty) = value_ty(func, *val) else {
                    return false;
                };
                if ty.is_float() {
                    return false;
                }
                self.emit_leaf_atom(*val, X0, &param_regs, &consts);
                if self.emit_unop(*op, ty, X0, X0).is_err() {
                    return false;
                }
            }
            Some(Inst::MaskU8 { dst, val }) if *dst == ret_val && is_atom(*val) => {
                self.emit_leaf_atom(*val, X0, &param_regs, &consts);
                self.emit_u32(enc_and_u8(X0, X0));
            }
            Some(Inst::BinOp { dst, op, lhs, rhs })
                if *dst == ret_val && is_atom(*lhs) && is_atom(*rhs) && !op.is_float() =>
            {
                let Ok(ty) = value_ty(func, *lhs) else {
                    return false;
                };
                if ty.is_float() {
                    return false;
                }
                let lr = match param_regs.get(lhs) {
                    Some(&(r, IrType::I64 | IrType::U64 | IrType::Usize | IrType::Ptr)) => r,
                    _ => {
                        self.emit_leaf_atom(*lhs, X9, &param_regs, &consts);
                        X9
                    }
                };
                let immediate = consts.get(rhs).copied().is_some_and(|n| {
                    regs::is_immediate(n)
                        && self.try_immediate(*op, ty, X0, lr, Location::Immediate(n))
                });
                if !immediate {
                    let rr = match param_regs.get(rhs) {
                        Some(&(r, IrType::I64 | IrType::U64 | IrType::Usize | IrType::Ptr)) => r,
                        _ => {
                            self.emit_leaf_atom(*rhs, X10, &param_regs, &consts);
                            X10
                        }
                    };
                    if self.emit_ir_binop(*op, ty, X0, lr, rr).is_err() {
                        return false;
                    }
                }
            }
            _ => return false,
        }

        if matches!(func.ret_ty, IrRetTy::Scalar(IrType::U8)) {
            self.emit_u32(enc_and_u8(X0, X0));
        }
        self.emit_u32(enc_ret());
        true
    }

    fn emit_leaf_atom(
        &mut self,
        v: ValueId,
        dst: u32,
        param_regs: &BTreeMap<ValueId, (u32, IrType)>,
        consts: &BTreeMap<ValueId, i64>,
    ) {
        if let Some(&c) = consts.get(&v) {
            self.emit_mov_imm64(dst, c as u64);
            return;
        }
        if let Some(&(r, ty)) = param_regs.get(&v) {
            if r != dst {
                self.emit_u32(enc_mov_reg(dst, r));
            }
            self.emit_canonical(dst, ty);
        }
    }

    fn compile_fn(
        &mut self,
        func: &IrFunc,
        module: &IrModule,
        is_object: bool,
    ) -> Result<(), String> {
        self.fn_offsets.insert(func.name.clone(), self.code.len());

        let start = self.code.len();
        if self.try_compile_leaf(func) {
            return Ok(());
        }
        self.code.truncate(start);

        let layout = FnLayout::build(func, self.apple_abi)?;
        if self.frame_limit.is_some_and(|max| layout.frame_size > max) {
            return Err(format!(
                "codegen (aarch64): frame of '{}' ({} bytes) can skip the thread stack guard",
                func.name, layout.frame_size
            ));
        }

        if !layout.frameless {
            self.emit_u32(enc_stp_pre(FP, LR, SP, -2));
            self.emit_u32(enc_mov_sp(FP, SP));
            self.emit_sp_sub(layout.frame_size);
            self.emit_saved_regs(&layout, false);
        }

        if let Some(sret_disp) = layout.sret_disp {
            self.emit_store_fp(sret_disp, X0, MemWidth::I64);
        }

        for inc in &layout.incoming {
            match inc.loc {
                ArgLoc::Gpr(reg) => {
                    self.emit_canonical(reg, inc.ty);
                    self.emit_store_val(inc.val, reg, &layout)?;
                }
                ArgLoc::Fpr(reg) => {
                    self.emit_fp_result(inc.val, reg, inc.ty, &layout)?;
                }
                ArgLoc::Stack { off, width } => {
                    let disp = i32::try_from(off)
                        .ok()
                        .and_then(|o| o.checked_add(16))
                        .ok_or_else(|| "codegen (aarch64): argument area overflow".to_string())?;
                    if inc.ty.is_float() {
                        let reg = layout.output(inc.val, num::FT0)?;
                        self.emit_load_fp(reg, disp, width);
                        self.emit_result(inc.val, reg, inc.ty, &layout)?;
                    } else if inc.ty == IrType::Bool {
                        self.emit_load_fp(X9, disp, width);
                        self.emit_canonical(X9, inc.ty);
                        self.emit_store_val(inc.val, X9, &layout)?;
                    } else {
                        let reg = layout.output(inc.val, X9)?;
                        self.emit_load_fp(reg, disp, width);
                        self.emit_store_val(inc.val, reg, &layout)?;
                    }
                }
            }
        }

        let mut bb_offsets = vec![0usize; func.blocks.len()];
        let mut fixups: Vec<BranchFixup> = Vec::new();

        let order = select::order(func, &layout.exits);
        for (position, &bb_idx) in order.iter().enumerate() {
            let bb = &func.blocks[bb_idx];
            let next = order
                .get(position + 1)
                .copied()
                .unwrap_or(func.blocks.len());
            bb_offsets[bb_idx] = self.code.len();
            let mut insts = bb.insts.iter();
            while let Some(inst) = insts.next() {
                if let Inst::BinOp { dst, lhs, rhs, .. } = *inst {
                    match layout.fused[dst.0 as usize] {
                        Some(Fusion::ZeroBranch { .. }) => continue,
                        Some(Fusion::Branch(_)) => {
                            let ty = value_ty(func, lhs)?;
                            let left = self.left_operand(lhs, ty, &layout)?;
                            if let Location::Immediate(n) = layout.loc(rhs)? {
                                self.emit_u32(enc_cmp_imm(left, n as u32));
                            } else {
                                let right = self.right_operand(rhs, ty, &layout)?;
                                self.emit_compare(ty, left, right);
                            }
                            continue;
                        }
                        Some(Fusion::Madd { dst, addend }) => {
                            let a = self.gpr(lhs, X9, &layout)?;
                            let b = self.gpr(rhs, X10, &layout)?;
                            let c = self.gpr(addend, X11, &layout)?;
                            let reg = layout.output(dst, X9)?;
                            self.emit_u32(enc_madd(reg, a, b, c));
                            self.emit_store_val(dst, reg, &layout)?;
                            insts.next();
                            continue;
                        }
                        Some(Fusion::IndexedLoad { dst, width }) => {
                            let base = self.gpr(lhs, X9, &layout)?;
                            let reg = layout.output(dst, X10)?;
                            if let Location::Immediate(n) = layout.loc(rhs)? {
                                self.emit_load_reg_disp(reg, base, n as i32, width);
                            } else {
                                let index = self.gpr(rhs, X10, &layout)?;
                                self.emit_u32(num::enc_indexed_load(
                                    width, reg, base, index, false,
                                ));
                            }
                            insts.next();
                            self.emit_store_val(dst, reg, &layout)?;
                            continue;
                        }
                        Some(Fusion::Shifted {
                            dst,
                            base,
                            op,
                            right,
                            shift,
                            load,
                        }) => {
                            let offset = self.gpr(lhs, X9, &layout)?;
                            let address = self.gpr(base, X10, &layout)?;
                            let result = load.map_or(dst, |(value, _)| value);
                            let reg = layout.output(result, X9)?;
                            insts.next();
                            if let Some((_, width)) = load {
                                insts.next();
                                self.emit_u32(num::enc_indexed_load(
                                    width, reg, address, offset, true,
                                ));
                            } else {
                                let encode = match op {
                                    IrBinOp::BitAnd => enc_and,
                                    IrBinOp::BitOr => enc_orr,
                                    IrBinOp::BitXor => enc_eor,
                                    IrBinOp::Add | IrBinOp::WrappingAdd => enc_add_reg,
                                    _ => unreachable!(),
                                };
                                self.emit_u32(
                                    encode(reg, address, offset)
                                        | (u32::from(right) << 22)
                                        | (shift << 10),
                                );
                            }
                            self.emit_store_val(result, reg, &layout)?;
                            continue;
                        }
                        None => {}
                    }
                }
                self.compile_inst(inst, func, &layout, module, is_object)?;
            }
            if let select::Exit::Select { target, choices } = &layout.exits[bb_idx] {
                self.emit_choices(choices, &layout)?;
                if target.0 as usize != next {
                    let pos = self.emit_b_placeholder();
                    fixups.push(BranchFixup(pos, Branch::Always, *target));
                }
            } else {
                self.compile_terminator(bb, next, func, &layout, &mut fixups)?;
            }
        }

        for BranchFixup(pos, kind, target) in fixups {
            self.patch_branch(pos, kind, bb_offsets[target.0 as usize])?;
        }
        Ok(())
    }

    fn patch_branch(&mut self, pos: usize, kind: Branch, target: usize) -> Result<(), String> {
        match kind {
            Branch::Always => self.patch_b(pos, target),
            Branch::Zero(r) => self.patch_cbz(pos, r, target),
            Branch::Nonzero(r) => self.patch_cbnz(pos, r, target),
            Branch::Flags(cond) => self.patch_b_cond(pos, cond, target),
        }
    }

    fn emit_epilogue(&mut self) {
        self.emit_u32(enc_mov_sp(SP, FP));
        self.emit_u32(enc_ldp_post(FP, LR, SP, 2));
        self.emit_u32(enc_ret());
    }

    fn compile_terminator(
        &mut self,
        bb: &BasicBlock,
        next: usize,
        func: &IrFunc,
        layout: &FnLayout,
        fixups: &mut Vec<BranchFixup>,
    ) -> Result<(), String> {
        let copies = |target: BlockId, args: &[ValueId]| {
            layout
                .allocation
                .edge_copies(&func.blocks[target.0 as usize], args)
        };
        match &bb.term {
            Terminator::Jump { target, args } => {
                self.emit_edge_copies(copies(*target, args)?, layout);
                if target.0 as usize != next {
                    let pos = self.emit_b_placeholder();
                    fixups.push(BranchFixup(pos, Branch::Always, *target));
                }
            }
            Terminator::Branch {
                cond,
                then_bb,
                then_args,
                else_bb,
                else_args,
            } => {
                let (yes, no) = match layout.fused[cond.0 as usize] {
                    Some(Fusion::Branch(cc)) => (Branch::Flags(cc), Branch::Flags(cc ^ 1)),
                    Some(Fusion::ZeroBranch { reg, equal: true }) => {
                        (Branch::Zero(reg), Branch::Nonzero(reg))
                    }
                    Some(Fusion::ZeroBranch { reg, equal: false }) => {
                        (Branch::Nonzero(reg), Branch::Zero(reg))
                    }
                    _ => {
                        let r = self.gpr(*cond, X9, layout)?;
                        (Branch::Nonzero(r), Branch::Zero(r))
                    }
                };
                let then_moves = copies(*then_bb, then_args)?;
                let else_moves = copies(*else_bb, else_args)?;
                let pos = self.emit_b_placeholder();
                let (fallthrough, moves) = if else_moves.is_empty()
                    && (!then_moves.is_empty() || then_bb.0 as usize == next)
                {
                    fixups.push(BranchFixup(pos, no, *else_bb));
                    (*then_bb, then_moves)
                } else {
                    if then_moves.is_empty() {
                        fixups.push(BranchFixup(pos, yes, *then_bb));
                    } else {
                        self.emit_edge_copies(then_moves, layout);
                        let jump = self.emit_b_placeholder();
                        fixups.push(BranchFixup(jump, Branch::Always, *then_bb));
                        self.patch_branch(pos, no, self.code.len())?;
                    }
                    (*else_bb, else_moves)
                };
                self.emit_edge_copies(moves, layout);
                if fallthrough.0 as usize != next {
                    let jump = self.emit_b_placeholder();
                    fixups.push(BranchFixup(jump, Branch::Always, fallthrough));
                }
            }
            Terminator::Return { val, len } => {
                match func.ret_ty {
                    IrRetTy::Unit => {
                        self.emit_u32(enc_movz(X0, 0, 0));
                    }
                    IrRetTy::Scalar(ty) if ty.is_float() => {
                        if let Some(v) = val {
                            self.emit_fp_arg(0, *v, ty, layout)?;
                        } else {
                            self.emit_u32(enc_fmov_from_gpr(0, XZR, ty));
                        }
                    }
                    IrRetTy::Scalar(ir_ty) => {
                        if let Some(v) = val {
                            self.emit_load_val(X0, *v, layout)?;
                            if ir_ty == IrType::U8 {
                                self.emit_u32(enc_and_u8(X0, X0));
                            }
                        } else {
                            self.emit_u32(enc_movz(X0, 0, 0));
                        }
                    }
                    IrRetTy::Slice => {
                        let p = val.ok_or_else(|| {
                            "codegen (aarch64): slice return missing ptr".to_string()
                        })?;
                        let l = len.ok_or_else(|| {
                            "codegen (aarch64): slice return missing len".to_string()
                        })?;
                        self.emit_load_val(X0, p, layout)?;
                        self.emit_load_val(X1, l, layout)?;
                    }
                    IrRetTy::SRet(_) => {
                        let sret_disp = layout.sret_disp.ok_or_else(|| {
                            "codegen (aarch64): missing sret slot on return".to_string()
                        })?;
                        self.emit_load_fp(X0, sret_disp, MemWidth::I64);
                    }
                }
                if layout.frameless {
                    self.emit_u32(enc_ret());
                } else {
                    self.emit_saved_regs(layout, true);
                    self.emit_epilogue();
                }
            }
            Terminator::Unreachable => {
                self.emit_u32(enc_brk(0));
            }
        }
        Ok(())
    }

    fn compile_inst(
        &mut self,
        inst: &Inst,
        func: &IrFunc,
        layout: &FnLayout,
        module: &IrModule,
        is_object: bool,
    ) -> Result<(), String> {
        match inst {
            Inst::Debug(event) => {
                self.lines
                    .event(self.code.len(), event, 29, &layout.slot_disps)?
            }
            Inst::SourceLine(source) => self.lines.record(self.code.len(), *source),
            Inst::ConstInt { dst, val, .. } => {
                if !matches!(layout.loc(*dst)?, Location::Immediate(_)) {
                    let reg = layout.output(*dst, X9)?;
                    self.emit_mov_imm64(reg, *val as u64);
                    self.emit_store_val(*dst, reg, layout)?;
                }
            }
            Inst::StrPtr { dst, str_id } => {
                let roff = self.intern_str_id(str_id.0, module)?;
                let reg = layout.output(*dst, X9)?;
                self.emit_load_rodata_addr(reg, roff);
                self.emit_store_val(*dst, reg, layout)?;
            }
            Inst::BinOp { dst, op, lhs, rhs } => {
                let ty = value_ty(func, *lhs)?;
                let result_ty = value_ty(func, *dst)?;
                let reg = layout.output(*dst, if result_ty.is_float() { num::FT0 } else { X9 })?;
                let left = self.left_operand(*lhs, ty, layout)?;
                if !ty.is_float() && self.try_immediate(*op, ty, reg, left, layout.loc(*rhs)?) {
                    return self.emit_store_val(*dst, reg, layout);
                }
                let right = self.right_operand(*rhs, ty, layout)?;
                self.emit_ir_binop(*op, ty, reg, left, right)?;
                self.emit_result(*dst, reg, result_ty, layout)?;
            }
            Inst::UnOp { dst, op, val } => {
                let ty = value_ty(func, *val)?;
                let src = self.left_operand(*val, ty, layout)?;
                let reg = layout.output(*dst, if ty.is_float() { num::FT0 } else { X9 })?;
                self.emit_unop(*op, ty, reg, src)?;
                self.emit_result(*dst, reg, ty, layout)?;
            }
            Inst::ConstFloat { dst, bits, ty } => {
                let bits = match ty {
                    IrType::F32 => *bits & 0xFFFF_FFFF,
                    IrType::F64 => *bits,
                    other => {
                        return Err(format!(
                            "codegen (aarch64): float constant of type {:?}",
                            other
                        ))
                    }
                };
                self.emit_mov_imm64(X9, bits);
                self.emit_store_val(*dst, X9, layout)?;
            }
            Inst::Cast { dst, val, from, to } => {
                let src = self.left_operand(*val, *from, layout)?;
                let reg = layout.output(*dst, if to.is_float() { num::FT0 } else { X9 })?;
                self.emit_cast(reg, src, *from, *to)?;
                self.emit_result(*dst, reg, *to, layout)?;
            }
            Inst::ExternCall {
                dst,
                name,
                args,
                arg_tys,
                ret_ty,
            } => {
                if !is_object {
                    return Err(format!(
                        "codegen (elf-arm64): unresolved extern symbol(s): {}",
                        name
                    ));
                }
                if args.len() != arg_tys.len() {
                    return Err(format!(
                        "codegen (aarch64): extern '{}' argument/type count mismatch",
                        name
                    ));
                }
                let mut abi = AbiAssigner::new(self.apple_abi, false);
                let moves: Vec<AbiArg> = args
                    .iter()
                    .zip(arg_tys)
                    .map(|(&val, &ty)| AbiArg {
                        val,
                        ty,
                        loc: abi.scalar(ty),
                    })
                    .collect();
                let stack = abi.stack_bytes();
                self.emit_args(&moves, stack, layout)?;
                self.extern_relocs.push(Arm64ExternReloc {
                    code_offset: self.code.len(),
                    symbol: name.clone(),
                });
                self.emit_u32(enc_bl(0));
                self.emit_sp_add(stack);
                if let Some(d) = dst {
                    if ret_ty.is_float() {
                        self.emit_fp_result(*d, 0, *ret_ty, layout)?;
                    } else {
                        self.emit_canonical(X0, *ret_ty);
                        self.emit_store_val(*d, X0, layout)?;
                    }
                }
            }
            Inst::FuncAddr { dst, func: target } => {
                let name = &module
                    .functions
                    .get(target.0 as usize)
                    .ok_or_else(|| format!("codegen (aarch64): invalid FuncId({})", target.0))?
                    .name;
                let reg = layout.output(*dst, X9)?;
                self.emit_func_addr(reg, name);
                self.emit_store_val(*dst, reg, layout)?;
            }
            Inst::MaskU8 { dst, val } => {
                let src = self.gpr(*val, X9, layout)?;
                let reg = layout.output(*dst, X9)?;
                self.emit_u32(enc_and_u8(reg, src));
                self.emit_store_val(*dst, reg, layout)?;
            }
            Inst::SlotAddr { dst, slot } => {
                let disp = *layout
                    .slot_disps
                    .get(slot.0 as usize)
                    .ok_or_else(|| format!("codegen (aarch64): invalid SlotId({})", slot.0))?;
                let reg = layout.output(*dst, X9)?;
                self.emit_add_disp(reg, FP, disp);
                self.emit_store_val(*dst, reg, layout)?;
            }
            Inst::SRetAddr { dst } => {
                let disp = layout.sret_disp.ok_or_else(|| {
                    format!(
                        "codegen (aarch64): SRetAddr in non-SRet function '{}'",
                        func.name
                    )
                })?;
                let reg = layout.output(*dst, X9)?;
                self.emit_load_fp(reg, disp, MemWidth::I64);
                self.emit_store_val(*dst, reg, layout)?;
            }
            Inst::Load {
                dst,
                addr,
                offset,
                width,
            } => {
                let (base, disp) = self.memory_operand(*addr, *offset, layout)?;
                let ty = value_ty(func, *dst)?;
                let reg = layout.output(*dst, if ty.is_float() { num::FT0 } else { X10 })?;
                self.emit_load_reg_disp(reg, base, disp, *width);
                self.emit_result(*dst, reg, ty, layout)?;
            }
            Inst::Store {
                addr,
                offset,
                val,
                width,
            } => {
                let (base, disp) = self.memory_operand(*addr, *offset, layout)?;
                let src = if matches!(width, MemWidth::F32 | MemWidth::F64) {
                    self.fpr(*val, num::FT0, layout)?
                } else {
                    self.gpr(*val, X10, layout)?
                };
                self.emit_store_reg_disp(base, disp, src, *width);
            }
            Inst::MemCopy { dst, src, size } => {
                if *size > 0 {
                    let dest = self.gpr(*dst, X12, layout)?;
                    let source = self.gpr(*src, X11, layout)?;
                    self.emit_u32(enc_cmp_reg(dest, source));
                    let bhi_bwd = self.emit_b_cond_placeholder(COND_HI);

                    self.emit_u32(enc_movz(X13, 0, 0));
                    self.emit_mov_imm64(X10, *size as u64);
                    let fwd_loop = self.code.len();
                    self.emit_u32(enc_ldrb_reg(X14, source, X13));
                    self.emit_u32(enc_strb_reg(X14, dest, X13));
                    self.emit_u32(enc_add_imm(X13, X13, 1, false));
                    self.emit_u32(enc_cmp_reg(X13, X10));
                    let fwd_back = ((fwd_loop as isize - self.code.len() as isize) / 4) as i32;
                    self.emit_u32(enc_b_cond(COND_CC, fwd_back));
                    let b_done = self.emit_b_placeholder();

                    let bwd_off = self.code.len();
                    self.patch_b_cond(bhi_bwd, COND_HI, bwd_off)?;
                    self.emit_mov_imm64(X13, *size as u64);
                    let bwd_loop = self.code.len();
                    self.emit_u32(enc_sub_imm(X13, X13, 1, false));
                    self.emit_u32(enc_ldrb_reg(X14, source, X13));
                    self.emit_u32(enc_strb_reg(X14, dest, X13));
                    let bwd_back = ((bwd_loop as isize - self.code.len() as isize) / 4) as i32;
                    self.emit_u32(enc_cbnz(X13, bwd_back));

                    let done_off = self.code.len();
                    self.patch_b(b_done, done_off)?;
                }
            }
            Inst::MemZero { dst, size } => {
                if *size > 0 {
                    let dest = self.gpr(*dst, X12, layout)?;
                    if *size <= 64 && *size % 8 == 0 {
                        for off in (0..*size).step_by(8) {
                            self.emit_u32(enc_str_uimm(XZR, dest, (off / 8) as u32));
                        }
                    } else if *size == 1 {
                        self.emit_u32(enc_strb_uimm(XZR, dest, 0));
                    } else {
                        self.emit_mov_imm64(X13, *size as u64);
                        let loop_pos = self.code.len();
                        self.emit_u32(enc_sub_imm(X13, X13, 1, false));
                        self.emit_u32(enc_strb_reg(XZR, dest, X13));
                        let back = ((loop_pos as isize - self.code.len() as isize) / 4) as i32;
                        self.emit_u32(enc_cbnz(X13, back));
                    }
                }
            }
            Inst::Call {
                dst,
                dst_len,
                callee,
                args,
                sret,
            } => {
                let call = CallOperands {
                    dst: *dst,
                    dst_len: *dst_len,
                    callee: *callee,
                    args,
                    sret: *sret,
                };
                self.compile_call(call, layout, module)?;
            }
            Inst::Intrinsic {
                dst,
                dst_len,
                kind,
                args,
            } => {
                let (min, max) = rt::intrinsic_arity(*kind);
                if args.len() < min || args.len() > max {
                    return Err(format!(
                        "codegen (aarch64): intrinsic '{:?}' expects {}..={} args, got {}",
                        kind,
                        min,
                        max,
                        args.len()
                    ));
                }
                if self.compile_shared_intrinsic(*dst, *kind, args, layout)? {
                } else if is_object {
                    self.compile_darwin_intrinsic(*dst, *dst_len, *kind, args, layout)?;
                } else {
                    self.compile_intrinsic(*dst, *dst_len, *kind, args, layout)?;
                }
            }
        }
        Ok(())
    }

    fn compile_call(
        &mut self,
        call: CallOperands<'_>,
        layout: &FnLayout,
        module: &IrModule,
    ) -> Result<(), String> {
        let CallOperands {
            dst,
            dst_len,
            callee,
            args,
            sret,
        } = call;
        let callee_fn = module
            .functions
            .get(callee.0 as usize)
            .ok_or_else(|| format!("codegen (aarch64): invalid FuncId({})", callee.0))?;

        let mut abi = AbiAssigner::new(self.apple_abi, sret.is_some());
        let mut moves = abi.params(&callee_fn.params, callee_fn.is_extern_c);
        if moves.len() != args.len() {
            return Err(format!(
                "codegen (aarch64): call to '{}' has a mismatched argument count",
                callee_fn.name
            ));
        }
        for (slot, &arg) in moves.iter_mut().zip(args) {
            slot.val = arg;
        }
        if let Some(sv) = sret {
            moves.push(AbiArg {
                val: sv,
                ty: IrType::Ptr,
                loc: ArgLoc::Gpr(X0),
            });
        }

        let stack = abi.stack_bytes();
        self.emit_args(&moves, stack, layout)?;
        self.emit_bl_placeholder(&callee_fn.name);
        self.emit_sp_add(stack);

        if let Some(d) = dst {
            match callee_fn.ret_ty {
                IrRetTy::Scalar(ty) if ty.is_float() => self.emit_fp_result(d, 0, ty, layout)?,
                _ => self.emit_store_val(d, X0, layout)?,
            }
        }
        if let Some(dl) = dst_len {
            self.emit_store_val(dl, X1, layout)?;
        }

        Ok(())
    }

    fn emit_args(&mut self, moves: &[AbiArg], stack: u32, layout: &FnLayout) -> Result<(), String> {
        if self
            .frame_limit
            .is_some_and(|max| stack > max.saturating_sub(layout.frame_size))
        {
            return Err("codegen (aarch64): argument area can skip the thread stack guard".into());
        }
        self.emit_sp_sub(stack);
        for m in moves {
            match m.loc {
                ArgLoc::Gpr(reg) => self.emit_load_val(reg, m.val, layout)?,
                ArgLoc::Fpr(reg) => self.emit_fp_arg(reg, m.val, m.ty, layout)?,
                ArgLoc::Stack { off, width } => {
                    let off = i32::try_from(off)
                        .map_err(|_| "codegen (aarch64): argument area overflow".to_string())?;
                    let (reg, width) = if m.ty.is_float() {
                        (self.fpr(m.val, num::FT0, layout)?, width)
                    } else {
                        let width = if self.apple_abi { width } else { MemWidth::I64 };
                        (self.gpr(m.val, X9, layout)?, width)
                    };
                    self.emit_store_reg_disp(SP, off, reg, width);
                }
            }
        }
        Ok(())
    }

    fn compile_intrinsic(
        &mut self,
        dst: Option<ValueId>,
        dst_len: Option<ValueId>,
        kind: IntrinsicKind,
        args: &[ValueId],
        layout: &FnLayout,
    ) -> Result<(), String> {
        match kind {
            IntrinsicKind::IoWriteStr | IntrinsicKind::IoWriteFloat => {
                self.emit_u32(enc_movz(X0, 1, 0));
                self.emit_load_val(X1, args[0], layout)?;
                self.emit_load_val(X2, args[1], layout)?;
                self.emit_u32(enc_movz(X8, SYS_WRITE as u16, 0));
                self.emit_u32(enc_svc0());
            }
            IntrinsicKind::IoWrite => match args.len() {
                1 => {
                    self.emit_load_val(X0, args[0], layout)?;
                    self.emit_u32(enc_movz(X1, 0, 0));
                    self.emit_bl_placeholder("__word_print_i64");
                }
                2 => {
                    self.emit_u32(enc_movz(X0, 1, 0));
                    self.emit_load_val(X1, args[0], layout)?;
                    self.emit_load_val(X2, args[1], layout)?;
                    self.emit_u32(enc_movz(X8, SYS_WRITE as u16, 0));
                    self.emit_u32(enc_svc0());
                }
                3 => {
                    self.emit_load_val(X0, args[0], layout)?;
                    self.emit_load_val(X1, args[1], layout)?;
                    self.emit_load_val(X2, args[2], layout)?;
                    self.emit_u32(enc_movz(X8, SYS_WRITE as u16, 0));
                    self.emit_u32(enc_svc0());
                }
                n => {
                    return Err(format!(
                        "codegen (aarch64): IoWrite expects 1..=3 args, got {}",
                        n
                    ));
                }
            },
            IntrinsicKind::IoPrintI64 => {
                self.emit_load_val(X0, args[0], layout)?;
                if args.len() >= 2 {
                    self.emit_load_val(X1, args[1], layout)?;
                } else {
                    self.emit_u32(enc_movz(X1, 0, 0));
                }
                self.emit_bl_placeholder("__word_print_i64");
            }
            IntrinsicKind::IoPrintln => {
                if args.len() == 1 {
                    self.emit_load_val(X0, args[0], layout)?;
                    self.emit_u32(enc_movz(X1, 1, 0));
                    self.emit_bl_placeholder("__word_print_i64");
                } else {
                    self.emit_load_val(X0, args[0], layout)?;
                    self.emit_load_val(X1, args[1], layout)?;
                    self.emit_bl_placeholder("__word_println_str");
                }
            }
            IntrinsicKind::ClockNowNs => {
                self.emit_u32(enc_sub_imm(SP, SP, 16, false));
                self.emit_u32(enc_movz(X0, 1, 0));
                self.emit_u32(enc_mov_sp(X1, SP));
                self.emit_u32(enc_movz(X8, SYS_CLOCK_GETTIME as u16, 0));
                self.emit_u32(enc_svc0());
                self.emit_u32(enc_ldr_uimm(X0, SP, 0));
                self.emit_u32(enc_ldr_uimm(X9, SP, 1));
                self.emit_mov_imm64(X10, 1_000_000_000);
                self.emit_u32(enc_mul(X0, X0, X10));
                self.emit_u32(enc_add_reg(X0, X0, X9));
                self.emit_u32(enc_add_imm(SP, SP, 16, false));
            }
            IntrinsicKind::MemAlloc => {
                self.emit_load_val(X1, args[0], layout)?;
                self.emit_u32(enc_movz(X0, 0, 0));
                self.emit_u32(enc_movz(X2, 3, 0));
                self.emit_u32(enc_movz(X3, 0x22, 0));
                self.emit_u32(enc_movn(X4, 0, 0));
                self.emit_u32(enc_movz(X5, 0, 0));
                self.emit_u32(enc_movz(X8, SYS_MMAP as u16, 0));
                self.emit_u32(enc_svc0());
                self.emit_u32(enc_adds_imm(XZR, X0, 4095, false));
                self.emit_u32(enc_b_cond(COND_CC, 2));
                self.emit_u32(enc_brk(1));
            }
            IntrinsicKind::MemRealloc => {
                for (reg, &arg) in [X0, X1, X2].into_iter().zip(args) {
                    self.emit_load_val(reg, arg, layout)?;
                    self.require_positive(reg);
                }
                self.emit_u32(enc_movz(X3, 1, 0));
                self.emit_u32(enc_movz(X8, SYS_MREMAP as u16, 0));
                self.emit_u32(enc_svc0());
                self.require_positive(X0);
                self.emit_u32(enc_subs_reg(X9, X2, X1));
                let no_growth = self.emit_b_cond_placeholder(COND_LE);
                self.emit_u32(enc_add_reg(X10, X0, X1));
                self.emit_u32(enc_movz(X11, 1, 1));
                self.emit_u32(enc_cmp_reg(X9, X11));
                self.emit_u32(enc_csel(X9, X9, X11, COND_LS));
                let start = self.code.len();
                self.emit_u32(enc_sub_imm(X9, X9, 1, false));
                self.emit_u32(enc_strb_reg(XZR, X10, X9));
                let back = self.here_branch_back(start);
                self.emit_u32(enc_cbnz(X9, back));
                self.patch_b_cond(no_growth, COND_LE, self.code.len())?;
            }
            IntrinsicKind::MemFree => {
                self.emit_load_val(X0, args[0], layout)?;
                self.emit_load_val(X1, args[1], layout)?;
                self.emit_u32(enc_movz(X8, SYS_MUNMAP as u16, 0));
                self.emit_u32(enc_svc0());
            }
            IntrinsicKind::OsArgc => {
                self.emit_load_bss_addr(X9);
                self.emit_u32(enc_ldr_uimm(X9, X9, 0));
                self.emit_u32(enc_ldr_uimm(X0, X9, 0));
            }
            IntrinsicKind::OsArgv => {
                self.emit_load_val(X0, args[0], layout)?;
                self.emit_bl_placeholder("__word_os_argv");
            }
            IntrinsicKind::OsExecSh => {
                self.emit_load_val(X0, args[0], layout)?;
                self.emit_load_val(X1, args[1], layout)?;
                self.emit_bl_placeholder("__word_os_exec_sh");
            }
            IntrinsicKind::FsOpen => {
                self.emit_load_val(X0, args[0], layout)?;
                self.emit_load_val(X1, args[1], layout)?;
                self.emit_load_val(X2, args[2], layout)?;
                self.emit_load_val(X3, args[3], layout)?;
                self.emit_bl_placeholder("__word_fs_open");
            }
            IntrinsicKind::FsRead => {
                self.emit_load_val(X0, args[0], layout)?;
                self.emit_load_val(X1, args[1], layout)?;
                self.emit_load_val(X2, args[2], layout)?;
                self.emit_u32(enc_movz(X8, SYS_READ as u16, 0));
                self.emit_u32(enc_svc0());
            }
            IntrinsicKind::FsWrite => {
                self.emit_load_val(X0, args[0], layout)?;
                self.emit_load_val(X1, args[1], layout)?;
                self.emit_load_val(X2, args[2], layout)?;
                self.emit_u32(enc_movz(X8, SYS_WRITE as u16, 0));
                self.emit_u32(enc_svc0());
            }
            IntrinsicKind::FsClose | IntrinsicKind::NetClose => {
                self.emit_load_val(X0, args[0], layout)?;
                self.emit_u32(enc_movz(X8, SYS_CLOSE as u16, 0));
                self.emit_u32(enc_svc0());
            }
            IntrinsicKind::NetTcpListen => {
                self.emit_load_val(X0, args[0], layout)?;
                self.emit_bl_placeholder("__word_net_tcp_listen");
            }
            IntrinsicKind::NetTcpAccept => {
                self.emit_load_val(X0, args[0], layout)?;
                self.emit_u32(enc_movz(X1, 0, 0));
                self.emit_u32(enc_movz(X2, 0, 0));
                self.emit_u32(enc_movz(X8, SYS_ACCEPT as u16, 0));
                self.emit_u32(enc_svc0());
            }
            IntrinsicKind::NetTcpConnect => {
                self.emit_load_val(X0, args[0], layout)?;
                self.emit_load_val(X1, args[1], layout)?;
                self.emit_bl_placeholder("__word_net_tcp_connect");
            }
            IntrinsicKind::NetSend => {
                self.emit_load_val(X0, args[0], layout)?;
                self.emit_load_val(X1, args[1], layout)?;
                self.emit_load_val(X2, args[2], layout)?;
                self.emit_u32(enc_movz(X3, MSG_NOSIGNAL, 0));
                self.emit_u32(enc_movz(X4, 0, 0));
                self.emit_u32(enc_movz(X5, 0, 0));
                self.emit_u32(enc_movz(X8, SYS_SENDTO as u16, 0));
                self.emit_u32(enc_svc0());
            }
            IntrinsicKind::NetRecv => {
                self.emit_load_val(X0, args[0], layout)?;
                self.emit_load_val(X1, args[1], layout)?;
                self.emit_load_val(X2, args[2], layout)?;
                self.emit_u32(enc_movz(X3, 0, 0));
                self.emit_u32(enc_movz(X4, 0, 0));
                self.emit_u32(enc_movz(X5, 0, 0));
                self.emit_u32(enc_movz(X8, SYS_RECVFROM as u16, 0));
                self.emit_u32(enc_svc0());
            }
            IntrinsicKind::MemMove => {
                self.emit_load_val(X9, args[0], layout)?;
                self.emit_load_val(X10, args[1], layout)?;
                self.emit_load_val(X11, args[2], layout)?;
                self.emit_memmove_loop();
            }
            IntrinsicKind::OsExit => {
                self.emit_load_val(X0, args[0], layout)?;
                self.emit_u32(enc_movz(X8, SYS_EXIT_GROUP as u16, 0));
                self.emit_u32(enc_svc0());
            }
            IntrinsicKind::OsEnvLen | IntrinsicKind::OsEnv => {
                self.emit_load_val(X0, args[0], layout)?;
                self.emit_load_val(X1, args[1], layout)?;
                self.emit_bl_placeholder("$rt_env");
                if kind == IntrinsicKind::OsEnvLen {
                    self.emit_u32(enc_mov_reg(X0, X1));
                } else {
                    self.emit_u32(enc_cmp_imm(X1, 0));
                    self.emit_u32(enc_csel(X1, XZR, X1, COND_LT));
                }
            }
            IntrinsicKind::SyncWait => {
                self.emit_load_val(X0, args[0], layout)?;
                self.emit_load_val(X2, args[1], layout)?;
                self.emit_canonical(X2, IrType::U32);
                self.emit_linux_futex(FUTEX_WAIT_PRIVATE);
            }
            IntrinsicKind::SyncWakeOne => {
                self.emit_load_val(X0, args[0], layout)?;
                self.emit_u32(enc_movz(X2, 1, 0));
                self.emit_linux_futex(FUTEX_WAKE_PRIVATE);
            }
            IntrinsicKind::OsSyscall6 => {
                for (reg, &arg) in [X8, X0, X1, X2, X3, X4, X5].iter().zip(args) {
                    self.emit_load_val(*reg, arg, layout)?;
                }
                self.emit_u32(enc_svc0());
            }
            IntrinsicKind::Trap
            | IntrinsicKind::AtomicLoad
            | IntrinsicKind::AtomicStore
            | IntrinsicKind::AtomicCas
            | IntrinsicKind::AtomicFetchAdd
            | IntrinsicKind::ThreadSpawn
            | IntrinsicKind::ThreadJoin => {
                return Err(format!(
                    "codegen (elf-arm64): intrinsic '{:?}' reached the syscall path",
                    kind
                ));
            }
            IntrinsicKind::HwOut | IntrinsicKind::HwIn => {
                return Err(format!(
                    "codegen (elf-arm64): bare-metal hardware intrinsic '{:?}' is forbidden in Linux ELF executables",
                    kind
                ));
            }
        }

        if let Some(d) = dst {
            self.emit_store_val(d, X0, layout)?;
        }
        if let Some(dl) = dst_len {
            self.emit_store_val(dl, X1, layout)?;
        }
        Ok(())
    }

    fn limit_thread_frames(&mut self, module: &IrModule) {
        if intrinsics_of(module).contains(&IntrinsicKind::ThreadSpawn) {
            self.frame_limit = Some(rt::MAX_THREAD_FRAME);
        }
    }

    fn emit_memmove_loop(&mut self) {
        self.emit_u32(enc_cmp_imm(X11, 0));
        let empty = self.emit_b_cond_placeholder(COND_LE);
        self.emit_u32(enc_cmp_reg(X9, X10));
        let backward = self.emit_b_cond_placeholder(COND_HI);
        self.emit_u32(enc_movz(X13, 0, 0));
        let fwd = self.code.len();
        self.emit_u32(enc_ldrb_reg(X14, X10, X13));
        self.emit_u32(enc_strb_reg(X14, X9, X13));
        self.emit_u32(enc_add_imm(X13, X13, 1, false));
        self.emit_u32(enc_cmp_reg(X13, X11));
        let back = self.here_branch_back(fwd);
        self.emit_u32(enc_b_cond(COND_CC, back));
        let done_fwd = self.emit_b_placeholder();

        let bwd_off = self.code.len();
        let _ = self.patch_b_cond(backward, COND_HI, bwd_off);
        let bwd = self.code.len();
        self.emit_u32(enc_sub_imm(X11, X11, 1, false));
        self.emit_u32(enc_ldrb_reg(X14, X10, X11));
        self.emit_u32(enc_strb_reg(X14, X9, X11));
        let back = self.here_branch_back(bwd);
        self.emit_u32(enc_cbnz(X11, back));

        let done = self.code.len();
        let _ = self.patch_b_cond(empty, COND_LE, done);
        let _ = self.patch_b(done_fwd, done);
    }

    fn emit_runtime_print_i64(&mut self) {
        self.fn_offsets
            .insert("__word_print_i64".to_string(), self.code.len());
        self.emit_u32(enc_sub_imm(SP, SP, 32, false));
        self.emit_print_i64_digits();
        self.emit_u32(enc_movz(X0, 1, 0));
        self.emit_u32(enc_mov_reg(X1, X10));
        self.emit_u32(enc_sub_reg(X2, X9, X10));
        self.emit_u32(enc_movz(X8, SYS_WRITE as u16, 0));
        self.emit_u32(enc_svc0());

        self.emit_u32(enc_add_imm(SP, SP, 32, false));
        self.emit_u32(enc_ret());
    }

    fn emit_print_i64_digits(&mut self) {
        self.emit_u32(enc_add_imm(X9, SP, 32, false));
        self.emit_u32(enc_mov_reg(X10, X9));

        let skip_nl = self.emit_cbz_placeholder(X1);
        self.emit_u32(enc_sub_imm(X10, X10, 1, false));
        self.emit_u32(enc_movz(X11, b'\n' as u16, 0));
        self.emit_u32(enc_strb_uimm(X11, X10, 0));
        let after_nl = self.code.len();
        let _ = self.patch_cbz(skip_nl, X1, after_nl);

        self.emit_u32(enc_movz(X12, 0, 0));
        self.emit_u32(enc_cmp_imm(X0, 0));
        let not_neg = self.emit_b_cond_placeholder(COND_GE);
        self.emit_u32(enc_movz(X12, 1, 0));
        self.emit_u32(enc_sub_reg(X0, XZR, X0));
        let after_neg = self.code.len();
        let _ = self.patch_b_cond(not_neg, COND_GE, after_neg);

        self.emit_u32(enc_movz(X13, 10, 0));
        let digit_loop = self.code.len();
        self.emit_u32(enc_udiv(X14, X0, X13));
        self.emit_u32(enc_msub(X15, X14, X13, X0));
        self.emit_u32(enc_add_imm(X15, X15, b'0' as u32, false));
        self.emit_u32(enc_sub_imm(X10, X10, 1, false));
        self.emit_u32(enc_strb_uimm(X15, X10, 0));
        self.emit_u32(enc_mov_reg(X0, X14));
        let back_words = ((digit_loop as isize - self.code.len() as isize) / 4) as i32;
        self.emit_u32(enc_cbnz(X0, back_words));

        let skip_minus = self.emit_cbz_placeholder(X12);
        self.emit_u32(enc_sub_imm(X10, X10, 1, false));
        self.emit_u32(enc_movz(X11, b'-' as u16, 0));
        self.emit_u32(enc_strb_uimm(X11, X10, 0));
        let after_minus = self.code.len();
        let _ = self.patch_cbz(skip_minus, X12, after_minus);
    }

    fn emit_runtime_println_str(&mut self) {
        self.fn_offsets
            .insert("__word_println_str".to_string(), self.code.len());
        self.emit_u32(enc_sub_imm(SP, SP, 16, false));
        self.emit_u32(enc_movz(X9, b'\n' as u16, 0));
        self.emit_u32(enc_strb_uimm(X9, SP, 0));
        self.emit_u32(enc_movz(X10, 0, 0));

        self.emit_u32(enc_cmp_imm(X1, 0));
        let skip_str = self.emit_b_cond_placeholder(COND_LE);
        self.emit_u32(enc_mov_reg(X2, X1));
        self.emit_u32(enc_mov_reg(X1, X0));
        self.emit_u32(enc_movz(X0, 1, 0));
        self.emit_u32(enc_movz(X8, SYS_WRITE as u16, 0));
        self.emit_u32(enc_svc0());
        self.emit_u32(enc_mov_reg(X10, X0));
        self.emit_u32(enc_cmp_imm(X0, 0));
        let err_ret = self.emit_b_cond_placeholder(COND_LT);

        let write_nl = self.code.len();
        let _ = self.patch_b_cond(skip_str, COND_LE, write_nl);
        self.emit_u32(enc_movz(X0, 1, 0));
        self.emit_u32(enc_mov_sp(X1, SP));
        self.emit_u32(enc_movz(X2, 1, 0));
        self.emit_u32(enc_movz(X8, SYS_WRITE as u16, 0));
        self.emit_u32(enc_svc0());
        self.emit_u32(enc_cmp_imm(X0, 0));
        let nl_err = self.emit_b_cond_placeholder(COND_LT);
        self.emit_u32(enc_add_reg(X0, X10, X0));

        let done = self.code.len();
        let _ = self.patch_b_cond(err_ret, COND_LT, done);
        let _ = self.patch_b_cond(nl_err, COND_LT, done);
        self.emit_u32(enc_add_imm(SP, SP, 16, false));
        self.emit_u32(enc_ret());
    }

    fn emit_runtime_os_argv(&mut self) {
        self.fn_offsets
            .insert("__word_os_argv".to_string(), self.code.len());
        self.emit_load_bss_addr(X9);
        self.emit_u32(enc_ldr_uimm(X9, X9, 0));
        self.emit_u32(enc_ldr_uimm(X10, X9, 0));
        self.emit_u32(enc_cmp_imm(X0, 0));
        let blt_empty = self.emit_b_cond_placeholder(COND_LT);
        self.emit_u32(enc_cmp_reg(X0, X10));
        let bge_empty = self.emit_b_cond_placeholder(COND_GE);

        self.emit_u32(enc_add_imm(X9, X9, 8, false));
        self.emit_u32(enc_ldr_reg(X0, X9, X0, true));
        let cbz_empty = self.emit_cbz_placeholder(X0);

        self.emit_u32(enc_movz(X1, 0, 0));
        let strlen_loop = self.code.len();
        self.emit_u32(enc_ldrb_reg(X11, X0, X1));
        let cbz_done = self.emit_cbz_placeholder(X11);
        self.emit_u32(enc_add_imm(X1, X1, 1, false));
        let back = ((strlen_loop as isize - self.code.len() as isize) / 4) as i32;
        self.emit_u32(enc_b(back));

        let empty_off = self.code.len();
        let _ = self.patch_b_cond(blt_empty, COND_LT, empty_off);
        let _ = self.patch_b_cond(bge_empty, COND_GE, empty_off);
        let _ = self.patch_cbz(cbz_empty, X0, empty_off);
        self.emit_u32(enc_movz(X0, 0, 0));
        self.emit_u32(enc_movz(X1, 0, 0));

        let done_off = self.code.len();
        let _ = self.patch_cbz(cbz_done, X11, done_off);
        self.emit_u32(enc_ret());
    }

    fn emit_runtime_fs_open(&mut self) {
        self.fn_offsets
            .insert("__word_fs_open".to_string(), self.code.len());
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

        self.emit_mov_imm64(X0, (-100i64) as u64);
        self.emit_u32(enc_mov_reg(X1, X10));
        self.emit_u32(enc_movz(X8, SYS_OPENAT as u16, 0));
        self.emit_u32(enc_svc0());
        self.emit_sp_add(4096);
        self.emit_u32(enc_ret());
    }

    fn emit_runtime_net_tcp_listen(&mut self) {
        self.fn_offsets
            .insert("__word_net_tcp_listen".to_string(), self.code.len());
        self.emit_sp_sub(48);
        self.emit_u32(enc_str_uimm(X0, SP, 3));

        self.emit_u32(enc_movz(X0, 2, 0));
        self.emit_u32(enc_movz(X1, 1, 0));
        self.emit_u32(enc_movz(X2, 0, 0));
        self.emit_u32(enc_movz(X8, SYS_SOCKET as u16, 0));
        self.emit_u32(enc_svc0());
        self.emit_u32(enc_cmp_imm(X0, 0));
        let blt_sock_err = self.emit_b_cond_placeholder(COND_LT);
        self.emit_u32(enc_str_uimm(X0, SP, 4));

        self.emit_u32(enc_movz(X9, 1, 0));
        self.emit_u32(enc_str_w_uimm(X9, SP, 4));
        self.emit_u32(enc_movz(X1, 1, 0));
        self.emit_u32(enc_movz(X2, 2, 0));
        self.emit_u32(enc_add_imm(X3, SP, 16, false));
        self.emit_u32(enc_movz(X4, 4, 0));
        self.emit_u32(enc_movz(X8, SYS_SETSOCKOPT as u16, 0));
        self.emit_u32(enc_svc0());
        self.emit_u32(enc_cmp_imm(X0, 0));
        let blt_opt_err = self.emit_b_cond_placeholder(COND_LT);

        self.emit_u32(enc_str_uimm(XZR, SP, 1));
        self.emit_u32(enc_movz(X9, 2, 0));
        self.emit_u32(enc_strh_uimm(X9, SP, 0));
        self.emit_u32(enc_ldr_uimm(X9, SP, 3));
        self.emit_u32(enc_rev16_32(X9, X9));
        self.emit_u32(enc_strh_uimm(X9, SP, 1));
        self.emit_mov_imm64(X9, 0x0100_007F);
        self.emit_u32(enc_str_w_uimm(X9, SP, 1));

        self.emit_u32(enc_ldr_uimm(X0, SP, 4));
        self.emit_u32(enc_mov_sp(X1, SP));
        self.emit_u32(enc_movz(X2, 16, 0));
        self.emit_u32(enc_movz(X8, SYS_BIND as u16, 0));
        self.emit_u32(enc_svc0());
        self.emit_u32(enc_cmp_imm(X0, 0));
        let blt_bind_err = self.emit_b_cond_placeholder(COND_LT);

        self.emit_u32(enc_ldr_uimm(X0, SP, 4));
        self.emit_u32(enc_movz(X1, 16, 0));
        self.emit_u32(enc_movz(X8, SYS_LISTEN as u16, 0));
        self.emit_u32(enc_svc0());
        self.emit_u32(enc_cmp_imm(X0, 0));
        let blt_listen_err = self.emit_b_cond_placeholder(COND_LT);

        self.emit_u32(enc_ldr_uimm(X0, SP, 4));
        let b_ret = self.emit_b_placeholder();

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

    fn emit_runtime_net_tcp_connect(&mut self) {
        self.fn_offsets
            .insert("__word_net_tcp_connect".to_string(), self.code.len());
        self.emit_sp_sub(48);
        self.emit_u32(enc_str_uimm(X0, SP, 3));
        self.emit_u32(enc_str_uimm(X1, SP, 4));

        self.emit_u32(enc_movz(X0, 2, 0));
        self.emit_u32(enc_movz(X1, 1, 0));
        self.emit_u32(enc_movz(X2, 0, 0));
        self.emit_u32(enc_movz(X8, SYS_SOCKET as u16, 0));
        self.emit_u32(enc_svc0());
        self.emit_u32(enc_cmp_imm(X0, 0));
        let blt_sock_err = self.emit_b_cond_placeholder(COND_LT);
        self.emit_u32(enc_str_uimm(X0, SP, 5));

        self.emit_u32(enc_str_uimm(XZR, SP, 1));
        self.emit_u32(enc_movz(X9, 2, 0));
        self.emit_u32(enc_strh_uimm(X9, SP, 0));
        self.emit_u32(enc_ldr_uimm(X9, SP, 4));
        self.emit_u32(enc_rev16_32(X9, X9));
        self.emit_u32(enc_strh_uimm(X9, SP, 1));
        self.emit_u32(enc_ldr_uimm(X9, SP, 3));
        self.emit_u32(enc_rev_32(X9, X9));
        self.emit_u32(enc_str_w_uimm(X9, SP, 1));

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

    fn emit_runtime_os_exec_sh(&mut self) {
        self.fn_offsets
            .insert("__word_os_exec_sh".to_string(), self.code.len());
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

        self.emit_u32(enc_add_imm(X12, SP, 1, true));
        self.emit_mov_imm64(X9, u64::from_le_bytes(*b"/bin/sh\0"));
        self.emit_u32(enc_str_uimm(X9, X12, 0));
        self.emit_mov_imm64(X9, u64::from_le_bytes(*b"-c\0\0\0\0\0\0"));
        self.emit_u32(enc_str_uimm(X9, X12, 1));
        self.emit_u32(enc_str_uimm(X12, X12, 2));
        self.emit_u32(enc_add_imm(X9, X12, 8, false));
        self.emit_u32(enc_str_uimm(X9, X12, 3));
        self.emit_u32(enc_str_uimm(X10, X12, 4));
        self.emit_u32(enc_str_uimm(XZR, X12, 5));
        self.emit_u32(enc_str_uimm(XZR, X12, 6));
        self.emit_u32(enc_str_uimm(XZR, X12, 7));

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

        self.emit_u32(enc_add_imm(X12, SP, 1, true));
        self.emit_u32(enc_mov_reg(X0, X12));
        self.emit_u32(enc_add_imm(X1, X12, 16, false));
        self.emit_u32(enc_add_imm(X2, X12, 48, false));
        self.emit_u32(enc_movz(X8, SYS_EXECVE as u16, 0));
        self.emit_u32(enc_svc0());
        self.emit_u32(enc_movz(X0, 127, 0));
        self.emit_u32(enc_movz(X8, SYS_EXIT_GROUP as u16, 0));
        self.emit_u32(enc_svc0());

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
        self.emit_u32(enc_ldr_w_uimm(X0, X12, 14));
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
}

fn wrap_elf64_arm64_pie_wx(payload: &[u8], with_bss: bool, bss_vaddr: u64) -> Vec<u8> {
    let phdr_count: u64 = if with_bss { 3 } else { 2 };
    let header_size = EHDR_SIZE + PHDR_SIZE * phdr_count;
    let total_size = header_size + payload.len() as u64;
    let mut out = Vec::with_capacity(total_size as usize);

    out.extend_from_slice(&[0x7f, b'E', b'L', b'F', 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
    out.extend_from_slice(&ET_DYN.to_le_bytes());
    out.extend_from_slice(&EM_AARCH64.to_le_bytes());
    out.extend_from_slice(&1u32.to_le_bytes());
    out.extend_from_slice(&header_size.to_le_bytes());
    out.extend_from_slice(&EHDR_SIZE.to_le_bytes());
    out.extend_from_slice(&0u64.to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes());
    out.extend_from_slice(&(EHDR_SIZE as u16).to_le_bytes());
    out.extend_from_slice(&(PHDR_SIZE as u16).to_le_bytes());
    out.extend_from_slice(&(phdr_count as u16).to_le_bytes());
    out.extend_from_slice(&0u16.to_le_bytes());
    out.extend_from_slice(&0u16.to_le_bytes());
    out.extend_from_slice(&0u16.to_le_bytes());

    out.extend_from_slice(&PT_LOAD.to_le_bytes());
    out.extend_from_slice(&5u32.to_le_bytes());
    out.extend_from_slice(&0u64.to_le_bytes());
    out.extend_from_slice(&0u64.to_le_bytes());
    out.extend_from_slice(&0u64.to_le_bytes());
    out.extend_from_slice(&total_size.to_le_bytes());
    out.extend_from_slice(&total_size.to_le_bytes());
    out.extend_from_slice(&0x10000u64.to_le_bytes());

    if with_bss {
        out.extend_from_slice(&PT_LOAD.to_le_bytes());
        out.extend_from_slice(&6u32.to_le_bytes());
        out.extend_from_slice(&0u64.to_le_bytes());
        out.extend_from_slice(&bss_vaddr.to_le_bytes());
        out.extend_from_slice(&bss_vaddr.to_le_bytes());
        out.extend_from_slice(&0u64.to_le_bytes());
        out.extend_from_slice(&0x1000u64.to_le_bytes());
        out.extend_from_slice(&0x10000u64.to_le_bytes());
    }

    out.extend_from_slice(&PT_GNU_STACK.to_le_bytes());
    out.extend_from_slice(&6u32.to_le_bytes());
    out.extend_from_slice(&0u64.to_le_bytes());
    out.extend_from_slice(&0u64.to_le_bytes());
    out.extend_from_slice(&0u64.to_le_bytes());
    out.extend_from_slice(&0u64.to_le_bytes());
    out.extend_from_slice(&0u64.to_le_bytes());
    out.extend_from_slice(&16u64.to_le_bytes());

    out.extend_from_slice(payload);
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::macho64::{compile_to_macho_arm64, compile_to_macho_arm64_bytes, ApplePlatform};
    use std::process::Command;
    use std::sync::atomic::{AtomicU64, Ordering};
    use word_ast::ast::*;
    use word_c_abi::c_header::generate_c_header;

    static TMP_ID: AtomicU64 = AtomicU64::new(0);

    fn temp_path(suffix: &str) -> String {
        let id = TMP_ID.fetch_add(1, Ordering::Relaxed);
        format!(
            "/tmp/word_arm64_test_{}_{}{}",
            std::process::id(),
            id,
            suffix
        )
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
            type_args: Vec::new(),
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
            ret_ownership: Ownership::Copy,
            type_params: Vec::new(),
            type_bounds: Vec::new(),
            mono_origin: None,
            method_of: None,
            method_name: None,
            is_lemma: false,
            is_extern_c: false,
            is_pub,
            crate_name: "main".to_string(),
            name: name.to_string(),
            params,
            ret_ty,
            ret_refinement: None,
            effects: Vec::new(),
            requires: Vec::new(),
            ensures: Vec::new(),
            decreases: None,
            body,
            span: sp(),
        }
    }

    fn empty_prog(functions: Vec<FnDecl>) -> Program {
        Program {
            drops: Vec::new(),
            extern_fns: Vec::new(),
            imports: Vec::new(),
            uses: Vec::new(),
            consts: Vec::new(),
            resources: Vec::new(),
            structs: Vec::new(),
            enums: Vec::new(),
            type_aliases: Vec::new(),
            ifaces: Vec::new(),
            iface_impls: Vec::new(),
            functions,
        }
    }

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
        for chunk in msg.as_chunks::<64>().0 {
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
        assert_eq!(enc_brk(0), 0xD420_0000);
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
            bytes.len() <= 196,
            "Minimal ELF64-ARM64 binary must be <= 196 bytes, got {} bytes",
            bytes.len()
        );
        assert_eq!(&bytes[0..4], b"\x7fELF");
        assert_eq!(u16::from_le_bytes([bytes[16], bytes[17]]), ET_DYN);
        assert_eq!(u16::from_le_bytes([bytes[18], bytes[19]]), EM_AARCH64);

        let path = temp_path("_min_arm64");
        compile_to_elf_arm64(&prog, &path).expect("write elf arm64");

        if std::path::Path::new("/usr/bin/file").exists() {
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
        }

        if std::path::Path::new("/usr/bin/readelf").exists() {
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
        }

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

            assert_eq!(
                u32::from_le_bytes(bytes[0..4].try_into().unwrap()),
                0xFEED_FACF
            );
            assert_eq!(
                u32::from_le_bytes(bytes[4..8].try_into().unwrap()),
                0x0100_000C
            );
            assert_eq!(u32::from_le_bytes(bytes[12..16].try_into().unwrap()), 1);
            assert_eq!(
                u32::from_le_bytes(bytes[24..28].try_into().unwrap()),
                0,
                "Mach-O 64 header flags must be 0 (no MH_SUBSECTIONS_VIA_SYMBOLS)"
            );

            let ncmds = u32::from_le_bytes(bytes[16..20].try_into().unwrap());
            assert_eq!(ncmds, 3);
            let mut off = 32usize;
            let mut found_build_ver = false;
            let mut found_add_sym = false;

            for _ in 0..ncmds {
                let cmd = u32::from_le_bytes(bytes[off..off + 4].try_into().unwrap());
                let cmdsize =
                    u32::from_le_bytes(bytes[off + 4..off + 8].try_into().unwrap()) as usize;
                if cmd == 0x32 {
                    let plat = u32::from_le_bytes(bytes[off + 8..off + 12].try_into().unwrap());
                    let minos = u32::from_le_bytes(bytes[off + 12..off + 16].try_into().unwrap());
                    assert_eq!(plat, expected_plat_id);
                    assert_eq!(minos, expected_minos);
                    found_build_ver = true;
                } else if cmd == 0x02 {
                    let symoff =
                        u32::from_le_bytes(bytes[off + 8..off + 12].try_into().unwrap()) as usize;
                    let nsyms =
                        u32::from_le_bytes(bytes[off + 12..off + 16].try_into().unwrap()) as usize;
                    let stroff =
                        u32::from_le_bytes(bytes[off + 16..off + 20].try_into().unwrap()) as usize;
                    for i in 0..nsyms {
                        let s = symoff + i * 16;
                        let strx = u32::from_le_bytes(bytes[s..s + 4].try_into().unwrap()) as usize;
                        let n_type = bytes[s + 4];
                        let n_sect = bytes[s + 5];
                        let name_end = bytes[stroff + strx..].iter().position(|&b| b == 0).unwrap();
                        let sym_name =
                            std::str::from_utf8(&bytes[stroff + strx..stroff + strx + name_end])
                                .unwrap();
                        if sym_name == "_add" {
                            assert_eq!(n_type, 0x0F);
                            assert_eq!(n_sect, 1);
                            found_add_sym = true;
                        }
                    }
                }
                off += cmdsize;
            }
            assert!(found_build_ver, "LC_BUILD_VERSION missing");
            assert!(found_add_sym, "LC_SYMTAB missing exported _add symbol");

            let path = temp_path(match platform {
                ApplePlatform::MacOS => "_macos.o",
                ApplePlatform::IOS => "_ios.o",
            });
            compile_to_macho_arm64(&prog, platform, &path).expect("write macho64");
            if std::path::Path::new("/usr/bin/file").exists() {
                let file_out = Command::new("/usr/bin/file")
                    .arg(&path)
                    .output()
                    .expect("run /usr/bin/file");
                let file_stdout = String::from_utf8_lossy(&file_out.stdout);
                assert!(
                    file_stdout.contains("Mach-O 64-bit")
                        && file_stdout.contains("arm64")
                        && file_stdout.contains("object"),
                    "Unexpected /usr/bin/file output for Mach-O: {}",
                    file_stdout
                );
            }
            let _ = fs::remove_file(&path);
        }
    }

    #[test]
    fn test_complex_program_determinism_elf_macho_and_c_header() {
        let prog = Program {
            drops: Vec::new(),
            extern_fns: Vec::new(),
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
                    field_ranges: Vec::new(),
                    is_opaque: false,
                    models: Vec::new(),
                    invariants: Vec::new(),
                    type_params: Vec::new(),
                    mono_origin: None,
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
                    field_ranges: Vec::new(),
                    is_opaque: false,
                    models: Vec::new(),
                    invariants: Vec::new(),
                    type_params: Vec::new(),
                    mono_origin: None,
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
                type_params: Vec::new(),
                mono_origin: None,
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
            ifaces: vec![],
            iface_impls: vec![],
            functions: vec![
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
                                type_args: Vec::new(),
                                name: "Outer".to_string(),
                                fields: vec![
                                    (
                                        "inner".to_string(),
                                        ex(ExprKind::StructLit {
                                            type_args: Vec::new(),
                                            name: "Inner".to_string(),
                                            fields: vec![],
                                        }),
                                    ),
                                    (
                                        "buf".to_string(),
                                        ex(ExprKind::ArrayRepeat(Box::new(int(3)), 8)),
                                    ),
                                    (
                                        "view".to_string(),
                                        call("slice.from_str", vec![str_lit("WORD")]),
                                    ),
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
                            test_prefix: Vec::new(),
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
                                        type_args: Vec::new(),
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
                                        type_args: Vec::new(),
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

        let elf1 = compile_to_elf_arm64_bytes(&prog).expect("elf arm64 run 1");
        let elf2 = compile_to_elf_arm64_bytes(&prog).expect("elf arm64 run 2");
        assert_eq!(
            sha256(&elf1),
            sha256(&elf2),
            "ELF64-ARM64 not bit-deterministic"
        );

        let mac1 = compile_to_macho_arm64_bytes(&prog, ApplePlatform::MacOS).expect("macos run 1");
        let mac2 = compile_to_macho_arm64_bytes(&prog, ApplePlatform::MacOS).expect("macos run 2");
        assert_eq!(
            sha256(&mac1),
            sha256(&mac2),
            "macOS Mach-O not bit-deterministic"
        );

        let ios1 = compile_to_macho_arm64_bytes(&prog, ApplePlatform::IOS).expect("ios run 1");
        let ios2 = compile_to_macho_arm64_bytes(&prog, ApplePlatform::IOS).expect("ios run 2");
        assert_eq!(
            sha256(&ios1),
            sha256(&ios2),
            "iOS Mach-O not bit-deterministic"
        );
        assert_ne!(mac1, ios1, "macOS and iOS LC_BUILD_VERSION must differ");

        let art = compile_to_object_artifact(&prog).expect("artifact");
        assert!(!art.rodata.is_empty());
        assert!(!art.rodata_relocs.is_empty());
        assert!(art.exports.contains_key("fact"));
        assert!(art.exports.contains_key("process"));
        assert!(art.exports.contains_key("main"));
        assert!(!art.exports.contains_key("dead_unused_helper"));

        let path = temp_path("_complex_macos.o");
        compile_to_macho_arm64(&prog, ApplePlatform::MacOS, &path).expect("write complex macho");
        if std::path::Path::new("/usr/bin/file").exists() {
            let file_out = Command::new("/usr/bin/file")
                .arg(&path)
                .output()
                .expect("run /usr/bin/file");
            let file_stdout = String::from_utf8_lossy(&file_out.stdout);
            assert!(
                file_stdout.contains("Mach-O 64-bit")
                    && file_stdout.contains("arm64")
                    && file_stdout.contains("object"),
                "Unexpected /usr/bin/file output: {}",
                file_stdout
            );
        }
        let _ = fs::remove_file(&path);

        let hdr = generate_c_header(&prog, "my_word_lib_h");
        assert!(hdr.contains("#ifndef MY_WORD_LIB_H"));
        assert!(hdr.contains("#include <stdint.h>"));
        assert!(hdr.contains("#include <stdbool.h>"));
        assert!(hdr
            .contains("typedef struct {\n    const void* ptr;\n    int64_t len;\n} word_slice_t;"));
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
                .args([
                    "-std=c11",
                    "-Wall",
                    "-Wextra",
                    "-Werror",
                    "-fsyntax-only",
                    &c_src_path,
                ])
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
    fn test_apple_macho_lowers_os_calls_and_rejects_hw_fail_closed() {
        let returning = |e| {
            empty_prog(vec![func(
                true,
                "probe",
                vec![],
                Type::I64,
                vec![st(StmtKind::Return(e))],
            )])
        };
        for platform in [ApplePlatform::MacOS, ApplePlatform::IOS] {
            for (lowered, symbol) in [
                (call("io.println", vec![int(1)]), "_write\0"),
                (call("io.write_str", vec![str_lit("hi")]), "_write\0"),
                (call("clock.now_ns", vec![]), "_clock_gettime_nsec_np\0"),
                (call("mem.alloc", vec![int(64)]), "_calloc\0"),
                (
                    call("mem.realloc", vec![int(8), int(8), int(32)]),
                    "_realloc\0",
                ),
                (call("os.argc", vec![]), "__NSGetArgc\0"),
            ] {
                let obj = compile_to_macho_arm64_bytes(&returning(lowered), platform)
                    .expect("libSystem lowering");
                assert!(
                    obj.windows(symbol.len()).any(|w| w == symbol.as_bytes()),
                    "missing undefined symbol {symbol}"
                );
            }
            for forbidden_call in [
                call("hw.out", vec![int(0x3f8), int(1)]),
                call("hw.in", vec![int(0x3f8)]),
            ] {
                let err = compile_to_macho_arm64_bytes(&returning(forbidden_call), platform)
                    .expect_err("hardware intrinsic must fail closed");
                assert!(err.contains("E_TARGET_UNSUPPORTED"), "{err}");
            }
        }
    }

    #[test]
    fn test_elf_arm64_syscalls_and_stack_spill_args() {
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
                    st(StmtKind::Expr(call(
                        "mem.free",
                        vec![var("buf"), int(4096)],
                    ))),
                    st(StmtKind::Return(call("sum10", (1..=10).map(int).collect()))),
                ],
            ),
        ]);

        let bytes = compile_to_elf_arm64_bytes(&prog).expect("compile syscalls + 10-arg elf");
        assert!(bytes.len() > 256);
        assert_eq!(&bytes[0..4], b"\x7fELF");

        let hw_prog = empty_prog(vec![func(
            true,
            "main",
            vec![],
            Type::I64,
            vec![st(StmtKind::Return(call("hw.in", vec![int(0x3f8)])))],
        )]);
        assert!(
            compile_to_elf_arm64_bytes(&hw_prog).is_err(),
            "ELF ARM64 must reject hw.in cleanly"
        );
    }

    #[test]
    fn test_aarch64_bool_param_abi_normalization() {
        let decode_words = |code: &[u8]| -> Vec<u32> {
            assert_eq!(code.len() % 4, 0);
            code.as_chunks::<4>()
                .0
                .iter()
                .map(|c| u32::from_le_bytes(*c))
                .collect()
        };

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

    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    #[test]
    fn test_native_macos_arm64_link_and_exec_end_to_end() {
        let src = r#"
            struct Pair { a: i64 = 10, b: i64 = 32 }
            enum Msg {
                Data(Slice<u8>) = 1,
                Num(i64) = 2
            }

            pub fn make_pair(x: i64, y: i64) -> Pair {
                ret Pair { a: x, b: y };
            }

            pub fn make_msg(k: i64) -> Msg {
                if k == 1 { ret Msg::Data("WORD"); }
                ret Msg::Num(99);
            }

            pub fn sum10(p0: i64, p1: i64, p2: i64, p3: i64, p4: i64, p5: i64, p6: i64, p7: i64, p8: i64, p9: i64) -> i64 {
                ret p0 + p1 + p2 + p3 + p4 + p5 + p6 + p7 + p8 + p9;
            }

            pub fn all_ops(a: i64, b: i64, flag: bool) -> i64 {
                let arith: i64 = (a / b) + (a % b);
                let bits: i64 = ((a & b) | (1 << 3)) ^ (32 >> 2);
                let mm: i64 = min(a, b) + max(a, b);
                let wrap: i64 = wrapping_add(wrapping_sub(10, 3), wrapping_mul(2, 4));
                let sc: bool = (!flag) && (a == 23 || (1 / 0) == 0);
                if sc { ret arith + bits + mm + wrap; }
                ret -1;
            }

            pub fn straddle_slice(p0: i64, p1: i64, p2: i64, p3: i64, p4: i64, p5: i64, p6: i64, s: Slice<u8>, p7: i64) -> Slice<u8> {
                ret slice.sub(s, p0, p7);
            }

            pub fn large_frame_and_ops(x: i64, y: i64) -> i64 {
                let big: [u8; 5000] = [3; 5000];
                big[4999] = 7;
                let p: Pair = make_pair(x, y);
                let m: Msg = make_msg(1);
                let mlen: i64 = match m {
                    Msg::Data(d) => d.len,
                    _ => 0
                };
                let s10: i64 = sum10(1, 2, 3, 4, 5, 6, 7, 8, 9, 10);
                let sat: i64 = sat_sub(-9223372036854775807 - 1, 1) + sat_sub(10, 3);
                ret p.a + p.b + big[0] + big[4999] + mlen + s10 + sat;
            }
        "#;
        let tokens = word_parse::lexer::tokenize(src).expect("tokenize");
        let mut parser = word_parse::parser::Parser::new(tokens);
        let prog = parser.parse_program().expect("parse");

        let obj_path = temp_path("_e2e.o");
        let hdr_path = temp_path("_e2e.h");
        let drv_path = temp_path("_e2e_drv.c");
        let bin_path = temp_path("_e2e_bin");

        compile_to_macho_arm64(&prog, ApplePlatform::MacOS, &obj_path).expect("compile macho");
        let hdr = generate_c_header(&prog, "e2e_h");
        fs::write(&hdr_path, &hdr).expect("write hdr");
        fs::write(
            &drv_path,
            format!(
                "#include <stdio.h>\n#include <string.h>\n#include \"{}\"\nint main(void) {{\n  Pair out = {{0, 0}};\n  Pair* p = make_pair(&out, 11, 22);\n  if (p != &out || out.a != 11 || out.b != 22) return 1;\n  int64_t r = large_frame_and_ops(10, 20);\n  if (r != 106) {{ fprintf(stderr, \"got %lld\\n\", (long long)r); return 2; }}\n  int64_t ops = all_ops(23, 5, false);\n  if (ops != 55) {{ fprintf(stderr, \"ops got %lld\\n\", (long long)ops); return 3; }}\n  const char* msg = \"ABCDEF\";\n  word_slice_t in_s = {{ msg, 6 }};\n  word_slice_t sub = straddle_slice(1, 0, 0, 0, 0, 0, 0, in_s, 5);\n  if (sub.len != 4 || memcmp(sub.ptr, \"BCDE\", 4) != 0) return 4;\n  return 0;\n}}\n",
                hdr_path
            ),
        )
        .expect("write driver");

        let cc_out = Command::new("/usr/bin/cc")
            .args(["-std=c11", &drv_path, &obj_path, "-o", &bin_path])
            .output()
            .expect("link with cc");
        assert!(
            cc_out.status.success(),
            "cc link failed:\n{}",
            String::from_utf8_lossy(&cc_out.stderr)
        );

        let run_out = Command::new(&bin_path).output().expect("exec native arm64");
        let _ = fs::remove_file(&obj_path);
        let _ = fs::remove_file(&hdr_path);
        let _ = fs::remove_file(&drv_path);
        let _ = fs::remove_file(&bin_path);
        assert!(
            run_out.status.success(),
            "native ARM64 execution failed (exit {:?}): {}",
            run_out.status.code(),
            String::from_utf8_lossy(&run_out.stderr)
        );
    }

    #[test]
    fn test_elf_arm64_compiles_os_examples() {
        for path in [
            "../../examples/http_loopback_demo.word",
            "../../examples/v2_1_showcase.word",
        ] {
            let src = fs::read_to_string(path).expect(path);
            let tokens = word_parse::lexer::tokenize(&src).expect("tokenize");
            let mut parser = word_parse::parser::Parser::new(tokens);
            let prog = parser.parse_program().expect("parse");
            let elf1 = compile_to_elf_arm64_bytes(&prog)
                .unwrap_or_else(|e| panic!("failed elf arm64 compile {}: {}", path, e));
            let elf2 = compile_to_elf_arm64_bytes(&prog).expect("run 2");
            assert_eq!(&elf1[0..4], b"\x7fELF");
            assert_eq!(u16::from_le_bytes([elf1[18], elf1[19]]), EM_AARCH64);
            assert_eq!(
                sha256(&elf1),
                sha256(&elf2),
                "determinism failed for {}",
                path
            );
        }
    }
}
