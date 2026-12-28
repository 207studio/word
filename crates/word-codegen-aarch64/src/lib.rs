mod abi;
mod darwin;
mod emit;
mod encoding;
mod function;
mod instruction;
mod linux_rt;
pub mod macho64;
#[cfg(all(test, target_os = "macos", target_arch = "aarch64"))]
mod native_tests;
mod num;
mod plan;
mod posix;
mod regs;
mod rt;
#[cfg(test)]
mod runtime_tests;
mod select;
mod simd;
mod syscalls;

use encoding::*;
use std::collections::{BTreeMap, BTreeSet};
#[cfg(test)]
use std::fs;
#[cfg(all(test, unix))]
use std::os::unix::fs::PermissionsExt;

use abi::{AbiArg, AbiAssigner, ArgLoc};
use num::{enc_fmov_from_gpr, enc_fmov_to_gpr, enc_mem};
use regs::{FnLayout, Fusion};
#[cfg(test)]
use word_ast::ast::Program;
use word_ir::regalloc::Location;
use word_ir::{
    BasicBlock, BlockId, Inst, IntrinsicKind, IrBinOp, IrFunc, IrModule, IrParam, IrRetTy, IrType,
    IrUnOp, MemWidth, Terminator, ValueId,
};
#[cfg(test)]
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
    pub stdio_relocs: Vec<(usize, u32)>,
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
        for func in module
            .functions
            .iter()
            .filter(|f| f.leaf_const_ret.is_none())
        {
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
    callees: &'a [word_ir::FuncId],
    index: Option<ValueId>,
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
    call_tables: word_ir::reloc::CallTables,
    call_fixups: Vec<(usize, String)>,
    extern_relocs: Vec<Arm64ExternReloc>,
    apple_abi: bool,
    libsystem_stdout: Option<word_ir::FuncId>,
    addr_fixups: Vec<(usize, u32, String)>,
    runtime_needed: BTreeSet<&'static str>,
    libsystem: BTreeSet<&'static str>,
    frame_limit: Option<u32>,
}

#[cfg(test)]
pub fn compile_to_object_artifact(prog: &Program) -> Result<Arm64Artifact, String> {
    let module = compile_to_ir(
        prog,
        LowerOptions {
            keep_pub_exports: true,
        },
    )?;

    compile_ir_to_object_artifact(&module)
}

pub fn compile_ir_to_object_artifact(module: &IrModule) -> Result<Arm64Artifact, String> {
    apple_artifact(module, macho64::ApplePlatform::MacOS)
}

fn apple_artifact(
    module: &IrModule,
    platform: macho64::ApplePlatform,
) -> Result<Arm64Artifact, String> {
    let module = &word_ir::stdio::lower(module, word_ir::stdio::Backend::LibSystem)?;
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
    cg.libsystem_stdout = module.entry.filter(|_| {
        module
            .functions
            .iter()
            .flat_map(|f| &f.blocks)
            .flat_map(|b| &b.insts)
            .any(|i| match i {
                Inst::Intrinsic {
                    kind: IntrinsicKind::IoPrintI64,
                    ..
                } => true,
                Inst::Intrinsic {
                    kind: IntrinsicKind::IoWrite | IntrinsicKind::IoPrintln,
                    args,
                    ..
                } => args.len() == 1,
                _ => false,
            })
    });
    cg.limit_thread_frames(module);
    for func in &module.functions {
        cg.compile_fn(func, module, true)?;
    }
    cg.emit_posix_runtime();
    cg.emit_darwin_runtime()?;
    cg.patch_calls()?;
    cg.patch_func_addrs(module)?;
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
        stdio_relocs: cg.bss_relocs,
    })
}

#[cfg(test)]
pub fn compile_to_elf_arm64_bytes(prog: &Program) -> Result<Vec<u8>, String> {
    let module = compile_to_ir(
        prog,
        LowerOptions {
            keep_pub_exports: false,
        },
    )?;

    compile_ir_to_elf_arm64_bytes(&module)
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

    let module = &word_ir::stdio::lower(module, word_ir::stdio::Backend::Posix)?;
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

    cg.emit_posix_runtime();
    cg.patch_calls()?;
    cg.patch_func_addrs(module)?;

    let stdio = module.uses_intrinsic(IntrinsicKind::IoState);
    let phdr_count: u64 = if needs.os_rsp || stdio { 3 } else { 2 };
    let header_size = EHDR_SIZE + PHDR_SIZE * phdr_count;
    let code_len = cg.code.len();
    let payload_len = code_len + cg.rodata.len();
    let bss_vaddr = (header_size + payload_len as u64 + 0xFFFF) & !0xFFFF;

    cg.patch_rodata_adrp_elf(header_size, code_len)?;
    cg.patch_bss_adrp_elf(header_size, bss_vaddr)?;

    let mut payload = Vec::with_capacity(payload_len);
    payload.extend_from_slice(&cg.code);
    payload.extend_from_slice(&cg.rodata);

    let bss_size = if stdio {
        u64::from(word_ir::stdio::STATE_BYTES) + 16
    } else if needs.os_rsp {
        4096
    } else {
        0
    };
    let bytes = wrap_elf64_arm64_pie_wx(&payload, bss_size, bss_vaddr);
    if let Some(plan) = cg.runtime_plan(module, header_size as usize) {
        word_ir::live::publish(plan);
    }
    Ok(bytes)
}

#[cfg(test)]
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
            call_tables: Default::default(),
            call_fixups: Vec::new(),
            extern_relocs: Vec::new(),
            apple_abi: false,
            libsystem_stdout: None,
            addr_fixups: Vec::new(),
            runtime_needed: BTreeSet::new(),
            libsystem: BTreeSet::new(),
            frame_limit: None,
        }
    }

    fn limit_thread_frames(&mut self, module: &IrModule) {
        if intrinsics_of(module).contains(&IntrinsicKind::ThreadSpawn) {
            self.frame_limit = Some(rt::MAX_THREAD_FRAME);
        }
    }
}

fn wrap_elf64_arm64_pie_wx(payload: &[u8], bss_size: u64, bss_vaddr: u64) -> Vec<u8> {
    let with_bss = bss_size > 0;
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
        out.extend_from_slice(&bss_size.to_le_bytes());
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
mod tests;
