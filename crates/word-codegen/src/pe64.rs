//! Direct zero-dependency Windows x86-64 PE32+ (`.exe`) native code generator for WORD v2.0.
//!
//! Produces authentic, 100% deterministic (`BTreeMap`/`BTreeSet`, zero timestamps),
//! strict W^X + ASLR (`HIGH_ENTROPY_VA | DYNAMIC_BASE | NX_COMPAT | TERMINAL_SERVER_AWARE`)
//! PE32+ console executables targeting Windows x86-64 with conditional `KERNEL32.dll` imports
//! and dead-code elimination (DCE) from `main`.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use word_ast::ast::*;

use crate::{
    align_up_i32, build_enum_map, build_scalar_enum_map, eval_checked_const_i64,
    eval_program_consts, flatten_field_access, infer_effective_let_match_type,
    infer_effective_let_type, infer_expr_type_with_env, resolve_match_arm_binding_type,
    validate_program_ast, ConstEnv, TypeLayouts,
};

// PE32+ Container Constants
const DOS_HEADER_SIZE: u32 = 0x40;
const PE_OPT_HEADER_SIZE: u16 = 0x00F0; // 240 bytes (112 fixed + 16 * 8 data directories)
const FILE_ALIGNMENT: u32 = 0x0200; // 512 bytes
const SECTION_ALIGNMENT: u32 = 0x1000; // 4096 bytes
const SIZE_OF_HEADERS: u32 = 0x0200; // 512 bytes (64 + 4 + 20 + 240 + 3*40 = 448 <= 512)
const TEXT_RVA: u32 = 0x1000;
const IMAGE_BASE: u64 = 0x0000_0001_4000_0000;

const IMAGE_FILE_MACHINE_AMD64: u16 = 0x8664;
const IMAGE_FILE_CHARACTERISTICS: u16 = 0x0022; // EXECUTABLE_IMAGE | LARGE_ADDRESS_AWARE
const IMAGE_NT_OPTIONAL_HDR64_MAGIC: u16 = 0x020B;
const IMAGE_SUBSYSTEM_WINDOWS_CUI: u16 = 3;
const IMAGE_DLLCHARACTERISTICS_WX_ASLR: u16 = 0x8160; // HIGH_ENTROPY_VA | DYNAMIC_BASE | NX_COMPAT | TERMINAL_SERVER_AWARE

const SCN_TEXT: u32 = 0x6000_0020; // CNT_CODE | MEM_EXECUTE | MEM_READ (strict W^X)
const SCN_RDATA: u32 = 0x4000_0040; // CNT_INITIALIZED_DATA | MEM_READ (read-only)
const SCN_BSS: u32 = 0xC000_0080; // CNT_UNINITIALIZED_DATA | MEM_READ | MEM_WRITE (NX)

const IO_PRINT_BUILTINS: &[&str] = &["io.print", "io.println", "io.print_i64"];
const IO_WRITE_BUILTINS: &[&str] = &[
    "io.write",
    "io.write_str",
    "io.write_slice",
    "io.print",
    "io.println",
    "io.print_i64",
];
const CLOCK_WIN_BUILTINS: &[&str] = &["clock.now_ns"];

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Reg {
    code: u8,
    ext: bool,
}

const RAX: Reg = Reg {
    code: 0,
    ext: false,
};
const RCX: Reg = Reg {
    code: 1,
    ext: false,
};
const RDX: Reg = Reg {
    code: 2,
    ext: false,
};
const RBX: Reg = Reg {
    code: 3,
    ext: false,
};
const RSI: Reg = Reg {
    code: 6,
    ext: false,
};
const RDI: Reg = Reg {
    code: 7,
    ext: false,
};
const R8: Reg = Reg { code: 0, ext: true };
const R9: Reg = Reg { code: 1, ext: true };
const R12: Reg = Reg { code: 4, ext: true };
const R13: Reg = Reg { code: 5, ext: true };
const R14: Reg = Reg { code: 6, ext: true };
const R15: Reg = Reg { code: 7, ext: true };

// Win64 non-volatile (callee-saved) registers used for register-allocated variables.
// Completely disjoint from Win64 argument registers [RCX, RDX, R8, R9] and scratch RAX!
const CALLEE_SAVED_REGS: [Reg; 5] = [RBX, R12, R13, R14, R15];
// Win64 register argument slots (internal convention matches Win64 argument register order).
const ABI_ARG_REGS: [Reg; 4] = [RCX, RDX, R8, R9];

fn rex(w: bool, r: bool, x: bool, b: bool) -> u8 {
    0x40 | ((w as u8) << 3) | ((r as u8) << 2) | ((x as u8) << 1) | (b as u8)
}

fn align_up_u32(val: u32, align: u32) -> Result<u32, String> {
    if align <= 1 {
        return Ok(val);
    }
    let mask = align - 1;
    val.checked_add(mask)
        .map(|v| v & !mask)
        .ok_or_else(|| "codegen (pe64): section/file alignment overflow".to_string())
}

fn is_forbidden_pe64_builtin(callee: &str) -> Option<&'static str> {
    if callee.starts_with("os.") || callee.starts_with("fs.") || callee.starts_with("net.") {
        Some("Linux/POSIX-only intrinsic")
    } else if callee.starts_with("hw.") {
        Some("bare-metal hardware intrinsic")
    } else {
        None
    }
}

#[derive(Debug, Clone, Copy)]
enum DestAddr {
    Rbp(i32),
    RegDisp(Reg, i32),
    IndirectRbp(i32, i32),
}

impl DestAddr {
    fn offset(self, delta: i32) -> Self {
        match self {
            DestAddr::Rbp(d) => DestAddr::Rbp(d + delta),
            DestAddr::RegDisp(r, d) => DestAddr::RegDisp(r, d + delta),
            DestAddr::IndirectRbp(p, d) => DestAddr::IndirectRbp(p, d + delta),
        }
    }
}

#[derive(Debug, Clone)]
enum VarLoc {
    Reg(Reg),         // scalar value OR pointer (for array/struct/payload-enum params)
    Scalar(i32),      // [rbp + disp] (disp < 0 local, disp >= 16 stack arg)
    LocalArray(i32),  // inline array base at [rbp + disp]
    LocalStruct(i32), // inline struct/payload-enum base at [rbp + disp]
    LocalSlice(i32),  // inline 16-byte fat pointer {ptr: +0, len: +8} at [rbp + disp]
}

struct FnCtx {
    vars: BTreeMap<String, VarLoc>,
    var_types: BTreeMap<String, Type>,
    let_slots: BTreeMap<usize, VarLoc>,
    arm_slots: BTreeMap<usize, VarLoc>,
    temp_slots: BTreeMap<usize, i32>,
    ret_ty: Type,
    used_callee_regs: Vec<Reg>,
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
            used_callee_regs: Vec::new(),
            next_offset: 0,
            is_leaf_noframe,
            break_patches: Vec::new(),
        }
    }

    fn alloc_raw_stack_scalar(&mut self) -> VarLoc {
        self.next_offset -= 8;
        VarLoc::Scalar(self.next_offset)
    }

    fn alloc_raw_local_bytes(&mut self, byte_size: i32) -> Result<i32, String> {
        let bytes = align_up_i32(byte_size.max(1), 8)?;
        self.next_offset -= bytes;
        Ok(self.next_offset)
    }

    fn alloc_raw_local_slice(&mut self) -> i32 {
        self.next_offset -= 16;
        self.next_offset
    }

    fn alloc_callee_reg_or_stack(&mut self, name: &str) -> VarLoc {
        if self.used_callee_regs.len() < CALLEE_SAVED_REGS.len() {
            let r = CALLEE_SAVED_REGS[self.used_callee_regs.len()];
            self.used_callee_regs.push(r);
            self.vars.insert(name.to_string(), VarLoc::Reg(r));
            VarLoc::Reg(r)
        } else {
            self.alloc_stack_scalar(name)
        }
    }

    fn alloc_stack_scalar(&mut self, name: &str) -> VarLoc {
        self.next_offset -= 8;
        let loc = VarLoc::Scalar(self.next_offset);
        self.vars.insert(name.to_string(), loc.clone());
        loc
    }

    fn alloc_local_array_bytes(&mut self, name: &str, byte_size: i32) -> Result<i32, String> {
        let bytes = align_up_i32(byte_size.max(1), 8)?;
        self.next_offset -= bytes;
        self.vars
            .insert(name.to_string(), VarLoc::LocalArray(self.next_offset));
        Ok(self.next_offset)
    }

    fn alloc_local_struct_bytes(&mut self, name: &str, byte_size: i32) -> Result<i32, String> {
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
        let pushed_bytes = (self.used_callee_regs.len() as u32) * 8;
        let total = raw + pushed_bytes;
        let aligned = (total + 15) & !15;
        aligned.saturating_sub(pushed_bytes)
    }
}

/// Compiles a WORD v2.0 `Program` directly to a Windows x86-64 PE32+ (`.exe`) binary in memory.
pub fn compile_to_pe64_bytes(prog: &Program) -> Result<Vec<u8>, String> {
    CodegenPe64::compile_bytes(prog)
}

/// Compiles a WORD v2.0 `Program` directly to a Windows x86-64 PE32+ (`.exe`) file on disk.
pub fn compile_to_pe64(prog: &Program, path: &str) -> Result<(), String> {
    let bytes = compile_to_pe64_bytes(prog)?;
    fs::write(path, &bytes).map_err(|e| format!("failed to write {}: {}", path, e))?;
    Ok(())
}

struct CodegenPe64 {
    code: Vec<u8>,
    rodata: Vec<u8>,
    string_offsets: BTreeMap<String, usize>,
    str_fixups: Vec<(usize, usize)>,   // (disp32 offset in code, offset in rodata)
    iat_fixups: Vec<(usize, String)>,  // (disp32 offset in code, KERNEL32 import name)
    bss_fixups: Vec<(usize, u32)>,     // (disp32 offset in code, offset in .bss)
    bss_size: u32,                     // 0 unless .bss storage is needed
    fn_offsets: BTreeMap<String, usize>,
    call_fixups: Vec<(usize, String)>, // (rel32 offset in code, target function name)
    fn_map: BTreeMap<String, FnDecl>,
    layouts: TypeLayouts,
    enums: BTreeMap<String, BTreeMap<String, i64>>,
    scalar_enums: BTreeMap<String, BTreeMap<String, i64>>,
    consts: ConstEnv,
}

impl CodegenPe64 {
    fn create(program: &Program) -> Result<Self, String> {
        validate_program_ast(program)?;
        if !program.functions.iter().any(|f| f.name == "main") {
            return Err("codegen (pe64): program must define a 'main' function".to_string());
        }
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
            str_fixups: Vec::new(),
            iat_fixups: Vec::new(),
            bss_fixups: Vec::new(),
            bss_size: 0,
            fn_offsets: BTreeMap::new(),
            call_fixups: Vec::new(),
            fn_map,
            layouts,
            enums,
            scalar_enums,
            consts,
        })
    }

    fn compile_bytes(program: &Program) -> Result<Vec<u8>, String> {
        let mut cg = Self::create(program)?;
        let active_fns = collect_reachable_fns(program, &cg.layouts);

        // Fail-closed upfront validation across all reachable functions:
        // reject Linux-only `os.*` and bare-metal `hw.*` intrinsics before emitting any code.
        let mut reachable_callees = BTreeSet::new();
        for f in &active_fns {
            collect_stmt_callees(&f.body, &mut reachable_callees, &cg.layouts);
        }
        for callee in &reachable_callees {
            if let Some(kind) = is_forbidden_pe64_builtin(callee) {
                return Err(format!(
                    "codegen (pe64): {} '{}' is not supported on Windows PE32+ target",
                    kind, callee
                ));
            }
        }

        let uses_io = IO_WRITE_BUILTINS
            .iter()
            .any(|b| reachable_callees.contains(*b));
        let uses_print = IO_PRINT_BUILTINS
            .iter()
            .any(|b| reachable_callees.contains(*b));
        let uses_mem_alloc = reachable_callees.contains("mem.alloc");
        let uses_mem_free = reachable_callees.contains("mem.free");
        let uses_clock = CLOCK_WIN_BUILTINS
            .iter()
            .any(|b| reachable_callees.contains(*b));

        // Deterministic KERNEL32.dll import list (DCE: zero unused imports!)
        let mut imports: Vec<&'static str> = vec!["ExitProcess"];
        if uses_io {
            imports.push("GetStdHandle");
            imports.push("WriteFile");
        }
        if uses_mem_alloc {
            imports.push("VirtualAlloc");
        }
        if uses_mem_free {
            imports.push("VirtualFree");
        }
        if uses_clock {
            imports.push("QueryPerformanceCounter");
        }

        // Entry stub at AddressOfEntryPoint = TEXT_RVA (0x1000):
        // Align stack to 16 bytes + reserve 32B Win64 shadow space, call main, ExitProcess(eax).
        cg.emit(&[0x48, 0x83, 0xe4, 0xf0]); // and rsp, -16
        cg.emit(&[0x48, 0x83, 0xec, 0x20]); // sub rsp, 32 (Win64 shadow space)
        cg.emit_call_placeholder("main");
        cg.emit(&[0x89, 0xc1]); // mov ecx, eax (uExitCode)
        cg.emit_iat_call("ExitProcess"); // call qword ptr [rip + IAT_ExitProcess]
        cg.emit(&[0xcc]); // int3 (unreachable guard)

        // Emit conditional Win64 runtime helpers ONLY when referenced by reachable code!
        if uses_io {
            cg.emit_runtime_win_write();
        }
        if uses_print {
            cg.emit_runtime_print_i64();
        }
        if uses_mem_alloc {
            cg.emit_runtime_win_alloc();
        }
        if uses_mem_free {
            cg.emit_runtime_win_free();
        }
        if uses_clock {
            cg.emit_runtime_win_qpc();
        }

        // Compile all reachable user functions in deterministic AST order
        for f in &active_fns {
            cg.compile_fn(f)?;
        }

        cg.patch_calls()?;
        cg.assemble_pe32_plus(&imports)
    }

    fn assemble_pe32_plus(&mut self, imports: &[&'static str]) -> Result<Vec<u8>, String> {
        let text_vsize = u32::try_from(self.code.len())
            .map_err(|_| "codegen (pe64): .text section exceeds u32::MAX".to_string())?;
        let text_raw_size = align_up_u32(text_vsize.max(1), FILE_ALIGNMENT)?;
        let text_raw_ptr = SIZE_OF_HEADERS;

        let text_vsize_aligned = align_up_u32(text_vsize.max(1), SECTION_ALIGNMENT)?;
        let rdata_rva = TEXT_RVA
            .checked_add(text_vsize_aligned)
            .ok_or_else(|| "codegen (pe64): .rdata RVA overflow".to_string())?;

        // Build .rdata:
        //   [0 .. iat_size]                         : IAT (Data Directory #12)
        //   [iat_size .. 2*iat_size]                : ILT (OriginalFirstThunk)
        //   [2*iat_size .. 2*iat_size + 40]         : Import Directory (Data Directory #1)
        //   [hint/name entries, 2-byte aligned]     : IMAGE_IMPORT_BY_NAME[]
        //   ["KERNEL32.dll\0"]                      : DLL name
        //   [program rodata / interned strings]     : String literals
        let iat_entries = imports.len() + 1; // +1 null terminator
        let iat_size = u32::try_from(
            iat_entries
                .checked_mul(8)
                .ok_or_else(|| "codegen (pe64): IAT size overflow".to_string())?,
        )
        .map_err(|_| "codegen (pe64): IAT size exceeds u32::MAX".to_string())?;
        let iat_off: u32 = 0;
        let ilt_off: u32 = iat_size;
        let import_dir_off: u32 = ilt_off
            .checked_add(iat_size)
            .ok_or_else(|| "codegen (pe64): Import Directory offset overflow".to_string())?;
        let import_dir_size: u32 = 40; // 1 descriptor (20B) + 1 null descriptor (20B)
        let fixed_rdata_len = import_dir_off
            .checked_add(import_dir_size)
            .ok_or_else(|| "codegen (pe64): .rdata header overflow".to_string())?;

        let mut rdata_buf = vec![0u8; fixed_rdata_len as usize];
        let mut iat_slot_rvas: BTreeMap<String, u32> = BTreeMap::new();

        for (i, &sym) in imports.iter().enumerate() {
            if rdata_buf.len() % 2 != 0 {
                rdata_buf.push(0);
            }
            let hn_off = u32::try_from(rdata_buf.len())
                .map_err(|_| "codegen (pe64): .rdata exceeds u32::MAX".to_string())?;
            let hn_rva = rdata_rva
                .checked_add(hn_off)
                .ok_or_else(|| "codegen (pe64): Hint/Name RVA overflow".to_string())?;

            // IMAGE_IMPORT_BY_NAME: u16 Hint (0) + ASCII name + NUL (+ optional pad byte)
            rdata_buf.extend_from_slice(&0u16.to_le_bytes());
            rdata_buf.extend_from_slice(sym.as_bytes());
            rdata_buf.push(0);
            if rdata_buf.len() % 2 != 0 {
                rdata_buf.push(0);
            }

            let thunk_val = (hn_rva as u64).to_le_bytes();
            let slot_byte_off = i * 8;
            rdata_buf[iat_off as usize + slot_byte_off..iat_off as usize + slot_byte_off + 8]
                .copy_from_slice(&thunk_val);
            rdata_buf[ilt_off as usize + slot_byte_off..ilt_off as usize + slot_byte_off + 8]
                .copy_from_slice(&thunk_val);

            let slot_rva = rdata_rva
                .checked_add(iat_off)
                .and_then(|v| v.checked_add(slot_byte_off as u32))
                .ok_or_else(|| "codegen (pe64): IAT slot RVA overflow".to_string())?;
            iat_slot_rvas.insert(sym.to_string(), slot_rva);
        }

        let dll_name_off = u32::try_from(rdata_buf.len())
            .map_err(|_| "codegen (pe64): .rdata exceeds u32::MAX".to_string())?;
        let dll_name_rva = rdata_rva
            .checked_add(dll_name_off)
            .ok_or_else(|| "codegen (pe64): DLL name RVA overflow".to_string())?;
        rdata_buf.extend_from_slice(b"KERNEL32.dll\0");

        // Populate IMAGE_IMPORT_DESCRIPTOR[0] for KERNEL32.dll
        let ilt_rva = rdata_rva
            .checked_add(ilt_off)
            .ok_or_else(|| "codegen (pe64): ILT RVA overflow".to_string())?;
        let iat_rva = rdata_rva
            .checked_add(iat_off)
            .ok_or_else(|| "codegen (pe64): IAT RVA overflow".to_string())?;
        let id = import_dir_off as usize;
        rdata_buf[id..id + 4].copy_from_slice(&ilt_rva.to_le_bytes()); // OriginalFirstThunk
        rdata_buf[id + 4..id + 8].copy_from_slice(&0u32.to_le_bytes()); // TimeDateStamp
        rdata_buf[id + 8..id + 12].copy_from_slice(&0u32.to_le_bytes()); // ForwarderChain
        rdata_buf[id + 12..id + 16].copy_from_slice(&dll_name_rva.to_le_bytes()); // Name
        rdata_buf[id + 16..id + 20].copy_from_slice(&iat_rva.to_le_bytes()); // FirstThunk
        // Descriptor[1] at id+20..id+40 is all zeros (terminator).

        // Append interned string literals / program rodata
        let rodata_base_off = u32::try_from(rdata_buf.len())
            .map_err(|_| "codegen (pe64): .rdata exceeds u32::MAX".to_string())?;
        rdata_buf.extend_from_slice(&self.rodata);

        let rdata_vsize = u32::try_from(rdata_buf.len())
            .map_err(|_| "codegen (pe64): .rdata exceeds u32::MAX".to_string())?;
        let rdata_raw_size = align_up_u32(rdata_vsize.max(1), FILE_ALIGNMENT)?;
        let rdata_raw_ptr = text_raw_ptr
            .checked_add(text_raw_size)
            .ok_or_else(|| "codegen (pe64): .rdata raw offset overflow".to_string())?;

        let rdata_vsize_aligned = align_up_u32(rdata_vsize.max(1), SECTION_ALIGNMENT)?;
        let bss_rva = rdata_rva
            .checked_add(rdata_vsize_aligned)
            .ok_or_else(|| "codegen (pe64): .bss RVA overflow".to_string())?;

        let has_bss = self.bss_size > 0;
        let num_sections: u16 = if has_bss { 3 } else { 2 };
        let size_of_image = if has_bss {
            let bss_aligned = align_up_u32(self.bss_size, SECTION_ALIGNMENT)?;
            bss_rva
                .checked_add(bss_aligned)
                .ok_or_else(|| "codegen (pe64): SizeOfImage overflow".to_string())?
        } else {
            bss_rva
        };

        // Patch RIP-relative IAT calls
        for (patch_pos, sym) in &self.iat_fixups {
            let target_rva = *iat_slot_rvas
                .get(sym)
                .ok_or_else(|| format!("codegen (pe64): unresolved IAT symbol '{}'", sym))?;
            let next_rip = (TEXT_RVA as i64) + (*patch_pos as i64) + 4;
            let disp = i32::try_from((target_rva as i64) - next_rip)
                .map_err(|_| "codegen (pe64): IAT RIP-relative displacement overflow".to_string())?;
            self.code[*patch_pos..*patch_pos + 4].copy_from_slice(&disp.to_le_bytes());
        }

        // Patch RIP-relative string/rodata references
        for (patch_pos, str_off) in &self.str_fixups {
            let target_rva = (rdata_rva as i64) + (rodata_base_off as i64) + (*str_off as i64);
            let next_rip = (TEXT_RVA as i64) + (*patch_pos as i64) + 4;
            let disp = i32::try_from(target_rva - next_rip).map_err(|_| {
                "codegen (pe64): rodata RIP-relative displacement overflow".to_string()
            })?;
            self.code[*patch_pos..*patch_pos + 4].copy_from_slice(&disp.to_le_bytes());
        }

        // Patch RIP-relative .bss references (if any)
        for (patch_pos, bss_off) in &self.bss_fixups {
            let target_rva = (bss_rva as i64) + (*bss_off as i64);
            let next_rip = (TEXT_RVA as i64) + (*patch_pos as i64) + 4;
            let disp = i32::try_from(target_rva - next_rip)
                .map_err(|_| "codegen (pe64): .bss RIP-relative displacement overflow".to_string())?;
            self.code[*patch_pos..*patch_pos + 4].copy_from_slice(&disp.to_le_bytes());
        }

        let total_file_size = rdata_raw_ptr
            .checked_add(rdata_raw_size)
            .ok_or_else(|| "codegen (pe64): total file size overflow".to_string())?;
        let mut out = Vec::with_capacity(total_file_size as usize);

        // 1. Compact DOS Header (64 bytes, e_lfanew = 0x40)
        let mut dos = [0u8; DOS_HEADER_SIZE as usize];
        dos[0] = b'M';
        dos[1] = b'Z';
        dos[0x3C..0x40].copy_from_slice(&DOS_HEADER_SIZE.to_le_bytes());
        out.extend_from_slice(&dos);

        // 2. PE Signature ("PE\0\0")
        out.extend_from_slice(b"PE\0\0");

        // 3. COFF File Header (20 bytes)
        out.extend_from_slice(&IMAGE_FILE_MACHINE_AMD64.to_le_bytes()); // Machine
        out.extend_from_slice(&num_sections.to_le_bytes()); // NumberOfSections
        out.extend_from_slice(&0u32.to_le_bytes()); // TimeDateStamp (0 = deterministic!)
        out.extend_from_slice(&0u32.to_le_bytes()); // PointerToSymbolTable
        out.extend_from_slice(&0u32.to_le_bytes()); // NumberOfSymbols
        out.extend_from_slice(&PE_OPT_HEADER_SIZE.to_le_bytes()); // SizeOfOptionalHeader
        out.extend_from_slice(&IMAGE_FILE_CHARACTERISTICS.to_le_bytes()); // Characteristics

        // 4. PE32+ Optional Header (240 bytes)
        // Standard fields (24 bytes)
        out.extend_from_slice(&IMAGE_NT_OPTIONAL_HDR64_MAGIC.to_le_bytes()); // Magic = 0x020B
        out.push(2); // MajorLinkerVersion
        out.push(0); // MinorLinkerVersion
        out.extend_from_slice(&text_raw_size.to_le_bytes()); // SizeOfCode
        out.extend_from_slice(&rdata_raw_size.to_le_bytes()); // SizeOfInitializedData
        out.extend_from_slice(&self.bss_size.to_le_bytes()); // SizeOfUninitializedData
        out.extend_from_slice(&TEXT_RVA.to_le_bytes()); // AddressOfEntryPoint
        out.extend_from_slice(&TEXT_RVA.to_le_bytes()); // BaseOfCode

        // Windows-specific fields (88 bytes)
        out.extend_from_slice(&IMAGE_BASE.to_le_bytes()); // ImageBase
        out.extend_from_slice(&SECTION_ALIGNMENT.to_le_bytes()); // SectionAlignment
        out.extend_from_slice(&FILE_ALIGNMENT.to_le_bytes()); // FileAlignment
        out.extend_from_slice(&6u16.to_le_bytes()); // MajorOperatingSystemVersion
        out.extend_from_slice(&0u16.to_le_bytes()); // MinorOperatingSystemVersion
        out.extend_from_slice(&2u16.to_le_bytes()); // MajorImageVersion
        out.extend_from_slice(&0u16.to_le_bytes()); // MinorImageVersion
        out.extend_from_slice(&6u16.to_le_bytes()); // MajorSubsystemVersion
        out.extend_from_slice(&0u16.to_le_bytes()); // MinorSubsystemVersion
        out.extend_from_slice(&0u32.to_le_bytes()); // Win32VersionValue
        out.extend_from_slice(&size_of_image.to_le_bytes()); // SizeOfImage
        out.extend_from_slice(&SIZE_OF_HEADERS.to_le_bytes()); // SizeOfHeaders
        out.extend_from_slice(&0u32.to_le_bytes()); // CheckSum
        out.extend_from_slice(&IMAGE_SUBSYSTEM_WINDOWS_CUI.to_le_bytes()); // Subsystem = 3
        out.extend_from_slice(&IMAGE_DLLCHARACTERISTICS_WX_ASLR.to_le_bytes()); // DllCharacteristics = 0x8160
        out.extend_from_slice(&0x0010_0000u64.to_le_bytes()); // SizeOfStackReserve (1 MiB)
        out.extend_from_slice(&0x0000_1000u64.to_le_bytes()); // SizeOfStackCommit (4 KiB)
        out.extend_from_slice(&0x0010_0000u64.to_le_bytes()); // SizeOfHeapReserve (1 MiB)
        out.extend_from_slice(&0x0000_1000u64.to_le_bytes()); // SizeOfHeapCommit (4 KiB)
        out.extend_from_slice(&0u32.to_le_bytes()); // LoaderFlags
        out.extend_from_slice(&16u32.to_le_bytes()); // NumberOfRvaAndSizes = 16

        // Data Directories (16 * 8 = 128 bytes)
        let import_dir_rva = rdata_rva
            .checked_add(import_dir_off)
            .ok_or_else(|| "codegen (pe64): Import Directory RVA overflow".to_string())?;
        for idx in 0..16u32 {
            match idx {
                1 => {
                    // #1: Import Table
                    out.extend_from_slice(&import_dir_rva.to_le_bytes());
                    out.extend_from_slice(&import_dir_size.to_le_bytes());
                }
                12 => {
                    // #12: IAT
                    out.extend_from_slice(&iat_rva.to_le_bytes());
                    out.extend_from_slice(&iat_size.to_le_bytes());
                }
                _ => {
                    out.extend_from_slice(&0u32.to_le_bytes());
                    out.extend_from_slice(&0u32.to_le_bytes());
                }
            }
        }

        // 5. Section Headers (40 bytes each)
        emit_section_header(
            &mut out,
            *b".text\0\0\0",
            text_vsize,
            TEXT_RVA,
            text_raw_size,
            text_raw_ptr,
            SCN_TEXT,
        );
        emit_section_header(
            &mut out,
            *b".rdata\0\0",
            rdata_vsize,
            rdata_rva,
            rdata_raw_size,
            rdata_raw_ptr,
            SCN_RDATA,
        );
        if has_bss {
            emit_section_header(
                &mut out,
                *b".bss\0\0\0\0",
                self.bss_size,
                bss_rva,
                0,
                0,
                SCN_BSS,
            );
        }

        // Pad headers to SIZE_OF_HEADERS (0x200)
        debug_assert!(out.len() <= SIZE_OF_HEADERS as usize);
        out.resize(SIZE_OF_HEADERS as usize, 0);

        // 6. .text raw data (padded to FileAlignment)
        out.extend_from_slice(&self.code);
        out.resize((text_raw_ptr + text_raw_size) as usize, 0);

        // 7. .rdata raw data (padded to FileAlignment)
        out.extend_from_slice(&rdata_buf);
        out.resize((rdata_raw_ptr + rdata_raw_size) as usize, 0);

        Ok(out)
    }

    fn patch_calls(&mut self) -> Result<(), String> {
        for (patch_pos, target) in &self.call_fixups {
            let target_off = *self
                .fn_offsets
                .get(target)
                .ok_or_else(|| format!("codegen (pe64): unresolved function '{}'", target))?;
            let next_ip = *patch_pos + 4;
            let rel = i32::try_from(target_off as isize - next_ip as isize)
                .map_err(|_| "codegen (pe64): relative call target out of range".to_string())?;
            self.code[*patch_pos..*patch_pos + 4].copy_from_slice(&rel.to_le_bytes());
        }
        Ok(())
    }

    fn resolve_str_literal<'a>(&'a self, expr: &'a Expr, ctx: &FnCtx) -> Option<&'a str> {
        match &expr.kind {
            ExprKind::Str(s) => Some(s.as_str()),
            ExprKind::Var(name) if !ctx.vars.contains_key(name) => self.consts.get_str(name),
            _ => None,
        }
    }

    fn intern_string(&mut self, s: &str) -> usize {
        if let Some(&off) = self.string_offsets.get(s) {
            return off;
        }
        let off = self.rodata.len();
        self.rodata.extend_from_slice(s.as_bytes());
        self.rodata.push(0);
        self.string_offsets.insert(s.to_string(), off);
        off
    }

    fn emit(&mut self, bytes: &[u8]) {
        self.code.extend_from_slice(bytes);
    }

    fn emit_u32(&mut self, v: u32) {
        self.code.extend_from_slice(&v.to_le_bytes());
    }

    fn emit_i32(&mut self, v: i32) {
        self.code.extend_from_slice(&v.to_le_bytes());
    }

    fn emit_iat_call(&mut self, sym: &str) {
        // call qword ptr [rip + disp32]
        self.emit(&[0xff, 0x15]);
        let pos = self.code.len();
        self.emit_i32(0);
        self.iat_fixups.push((pos, sym.to_string()));
    }

    fn emit_lea_str(&mut self, dst: Reg, rodata_off: usize) {
        // lea dst, [rip + disp32]
        self.emit(&[
            rex(true, dst.ext, false, false),
            0x8d,
            0x05 | (dst.code << 3),
        ]);
        let pos = self.code.len();
        self.emit_i32(0);
        self.str_fixups.push((pos, rodata_off));
    }

    fn emit_mov_rax_imm64(&mut self, v: i64) {
        if v == 0 {
            self.emit(&[0x31, 0xc0]);
        } else if v >= 0 && v <= i32::MAX as i64 {
            self.emit(&[0xb8]);
            self.emit_u32(v as u32);
        } else if v >= i32::MIN as i64 && v <= i32::MAX as i64 {
            self.emit(&[0x48, 0xc7, 0xc0]);
            self.emit_i32(v as i32);
        } else {
            self.emit(&[0x48, 0xb8]);
            self.code.extend_from_slice(&v.to_le_bytes());
        }
    }

    fn emit_mov_reg_imm64(&mut self, dst: Reg, v: i64) {
        if v == 0 {
            if dst.ext {
                self.emit(&[
                    rex(false, dst.ext, false, dst.ext),
                    0x31,
                    0xc0 | (dst.code << 3) | dst.code,
                ]);
            } else {
                self.emit(&[0x31, 0xc0 | (dst.code << 3) | dst.code]);
            }
        } else if v >= 0 && v <= i32::MAX as i64 {
            if dst.ext {
                self.emit(&[0x41, 0xb8 | dst.code]);
            } else {
                self.emit(&[0xb8 | dst.code]);
            }
            self.emit_u32(v as u32);
        } else if v >= i32::MIN as i64 && v <= i32::MAX as i64 {
            self.emit(&[rex(true, false, false, dst.ext), 0xc7, 0xc0 | dst.code]);
            self.emit_i32(v as i32);
        } else {
            self.emit(&[rex(true, false, false, dst.ext), 0xb8 | dst.code]);
            self.code.extend_from_slice(&v.to_le_bytes());
        }
    }

    fn emit_push_reg(&mut self, r: Reg) {
        if r.ext {
            self.emit(&[0x41, 0x50 | r.code]);
        } else {
            self.emit(&[0x50 | r.code]);
        }
    }

    fn emit_pop_reg(&mut self, r: Reg) {
        if r.ext {
            self.emit(&[0x41, 0x58 | r.code]);
        } else {
            self.emit(&[0x58 | r.code]);
        }
    }

    fn emit_mov_reg_rax(&mut self, dst: Reg) {
        self.emit(&[rex(true, false, false, dst.ext), 0x89, 0xc0 | dst.code]);
    }

    fn emit_mov_reg_reg(&mut self, dst: Reg, src: Reg) {
        if dst == src {
            return;
        }
        self.emit(&[
            rex(true, src.ext, false, dst.ext),
            0x89,
            0xc0 | (src.code << 3) | dst.code,
        ]);
    }

    fn emit_mask_u8_rax(&mut self) {
        // movzx eax, al (zero-extends low byte to 64-bit rax)
        self.emit(&[0x0f, 0xb6, 0xc0]);
    }

    fn emit_load_rbp(&mut self, dst: Reg, disp: i32, size: u8) {
        if size == 1 {
            self.emit(&[
                rex(true, dst.ext, false, false),
                0x0f,
                0xb6,
                0x85 | (dst.code << 3),
            ]);
            self.emit_i32(disp);
        } else {
            self.emit(&[rex(true, dst.ext, false, false), 0x8b, 0x85 | (dst.code << 3)]);
            self.emit_i32(disp);
        }
    }

    fn emit_store_rbp(&mut self, disp: i32, src: Reg, size: u8) {
        if size == 1 {
            self.emit(&[
                rex(false, src.ext, false, false),
                0x88,
                0x85 | (src.code << 3),
            ]);
            self.emit_i32(disp);
        } else {
            self.emit(&[rex(true, src.ext, false, false), 0x89, 0x85 | (src.code << 3)]);
            self.emit_i32(disp);
        }
    }

    fn emit_lea_rbp(&mut self, dst: Reg, disp: i32) {
        self.emit(&[rex(true, dst.ext, false, false), 0x8d, 0x85 | (dst.code << 3)]);
        self.emit_i32(disp);
    }

    fn emit_load_reg_disp(&mut self, dst: Reg, base: Reg, disp: i32, size: u8) {
        if size == 1 {
            if base.code == 4 {
                self.emit(&[
                    rex(true, dst.ext, false, base.ext),
                    0x0f,
                    0xb6,
                    0x84 | (dst.code << 3),
                    0x24,
                ]);
            } else {
                self.emit(&[
                    rex(true, dst.ext, false, base.ext),
                    0x0f,
                    0xb6,
                    0x80 | (dst.code << 3) | base.code,
                ]);
            }
            self.emit_i32(disp);
        } else {
            if base.code == 4 {
                self.emit(&[
                    rex(true, dst.ext, false, base.ext),
                    0x8b,
                    0x84 | (dst.code << 3),
                    0x24,
                ]);
            } else {
                self.emit(&[
                    rex(true, dst.ext, false, base.ext),
                    0x8b,
                    0x80 | (dst.code << 3) | base.code,
                ]);
            }
            self.emit_i32(disp);
        }
    }

    fn emit_store_reg_disp(&mut self, base: Reg, disp: i32, src: Reg, size: u8) {
        if size == 1 {
            if base.code == 4 {
                self.emit(&[
                    rex(false, src.ext, false, base.ext),
                    0x88,
                    0x84 | (src.code << 3),
                    0x24,
                ]);
            } else {
                self.emit(&[
                    rex(false, src.ext, false, base.ext),
                    0x88,
                    0x80 | (src.code << 3) | base.code,
                ]);
            }
            self.emit_i32(disp);
        } else {
            if base.code == 4 {
                self.emit(&[
                    rex(true, src.ext, false, base.ext),
                    0x89,
                    0x84 | (src.code << 3),
                    0x24,
                ]);
            } else {
                self.emit(&[
                    rex(true, src.ext, false, base.ext),
                    0x89,
                    0x80 | (src.code << 3) | base.code,
                ]);
            }
            self.emit_i32(disp);
        }
    }

    fn emit_lea_reg_disp(&mut self, dst: Reg, base: Reg, disp: i32) {
        if disp == 0 {
            self.emit_mov_reg_reg(dst, base);
            return;
        }
        if base.code == 4 {
            self.emit(&[
                rex(true, dst.ext, false, base.ext),
                0x8d,
                0x84 | (dst.code << 3),
                0x24,
            ]);
        } else {
            self.emit(&[
                rex(true, dst.ext, false, base.ext),
                0x8d,
                0x80 | (dst.code << 3) | base.code,
            ]);
        }
        self.emit_i32(disp);
    }

    fn emit_lea_dest(&mut self, dst: Reg, addr: DestAddr) {
        match addr {
            DestAddr::Rbp(d) => self.emit_lea_rbp(dst, d),
            DestAddr::RegDisp(r, d) => self.emit_lea_reg_disp(dst, r, d),
            DestAddr::IndirectRbp(ptr_disp, d) => {
                self.emit_load_rbp(dst, ptr_disp, 8);
                if d != 0 {
                    self.emit_lea_reg_disp(dst, dst, d);
                }
            }
        }
    }

    fn emit_store_reg_to_dest(&mut self, addr: DestAddr, src: Reg, size: u8) {
        match addr {
            DestAddr::Rbp(d) => self.emit_store_rbp(d, src, size),
            DestAddr::RegDisp(r, d) => self.emit_store_reg_disp(r, d, src, size),
            DestAddr::IndirectRbp(ptr_disp, d) => {
                self.emit_load_rbp(RCX, ptr_disp, 8);
                self.emit_store_reg_disp(RCX, d, src, size);
            }
        }
    }

    fn emit_store_slice_to_dest(&mut self, addr: DestAddr) {
        // Stores RAX (ptr) at +0 and RDX (len) at +8
        match addr {
            DestAddr::Rbp(d) => {
                self.emit_store_rbp(d, RAX, 8);
                self.emit_store_rbp(d + 8, RDX, 8);
            }
            DestAddr::RegDisp(r, d) => {
                self.emit_store_reg_disp(r, d, RAX, 8);
                self.emit_store_reg_disp(r, d + 8, RDX, 8);
            }
            DestAddr::IndirectRbp(ptr_disp, d) => {
                self.emit_load_rbp(RCX, ptr_disp, 8);
                self.emit_store_reg_disp(RCX, d, RAX, 8);
                self.emit_store_reg_disp(RCX, d + 8, RDX, 8);
            }
        }
    }

    fn emit_load_from_dest(&mut self, dst: Reg, addr: DestAddr, size: u8) {
        match addr {
            DestAddr::Rbp(d) => self.emit_load_rbp(dst, d, size),
            DestAddr::RegDisp(r, d) => self.emit_load_reg_disp(dst, r, d, size),
            DestAddr::IndirectRbp(ptr_disp, d) => {
                self.emit_load_rbp(RCX, ptr_disp, 8);
                self.emit_load_reg_disp(dst, RCX, d, size);
            }
        }
    }

    fn emit_load_slice_from_dest(&mut self, addr: DestAddr) {
        match addr {
            DestAddr::Rbp(d) => {
                self.emit_load_rbp(RAX, d, 8);
                self.emit_load_rbp(RDX, d + 8, 8);
            }
            DestAddr::RegDisp(r, d) => {
                self.emit_load_reg_disp(RAX, r, d, 8);
                self.emit_load_reg_disp(RDX, r, d + 8, 8);
            }
            DestAddr::IndirectRbp(ptr_disp, d) => {
                self.emit_load_rbp(RCX, ptr_disp, 8);
                self.emit_load_reg_disp(RAX, RCX, d, 8);
                self.emit_load_reg_disp(RDX, RCX, d + 8, 8);
            }
        }
    }

    fn emit_memcpy_from_rax(&mut self, dest: DestAddr, bytes: i32) {
        if bytes <= 0 {
            return;
        }
        // Preserve Win64 non-volatile RSI & RDI around rep movsb
        self.emit_push_reg(RSI);
        self.emit_push_reg(RDI);
        self.emit_mov_reg_reg(RSI, RAX);
        self.emit_lea_dest(RDI, dest);
        self.emit_mov_reg_imm64(RCX, bytes as i64);
        self.emit(&[0xfc, 0xf3, 0xa4]); // cld; rep movsb
        self.emit_pop_reg(RDI);
        self.emit_pop_reg(RSI);
    }

    fn emit_zero_dest(&mut self, dest: DestAddr, bytes: i32) {
        if bytes <= 0 {
            return;
        }
        self.emit(&[0x31, 0xc0]); // xor eax, eax
        if bytes == 8 {
            self.emit_store_reg_to_dest(dest, RAX, 8);
            return;
        }
        if bytes == 1 {
            self.emit_store_reg_to_dest(dest, RAX, 1);
            return;
        }
        if bytes == 16 {
            self.emit_store_reg_to_dest(dest, RAX, 8);
            self.emit_store_reg_to_dest(dest.offset(8), RAX, 8);
            return;
        }
        self.emit_push_reg(RDI);
        self.emit_lea_dest(RDI, dest);
        self.emit_mov_reg_imm64(RCX, bytes as i64);
        self.emit(&[0xfc, 0xf3, 0xaa]); // cld; rep stosb
        self.emit_pop_reg(RDI);
    }

    fn emit_call_placeholder(&mut self, target: &str) {
        self.emit(&[0xe8]);
        let pos = self.code.len();
        self.emit_i32(0);
        self.call_fixups.push((pos, target.to_string()));
    }

    fn emit_jmp_placeholder(&mut self) -> usize {
        self.emit(&[0xe9]);
        let pos = self.code.len();
        self.emit_i32(0);
        pos
    }

    fn emit_jcc_placeholder(&mut self, cc: u8) -> usize {
        self.emit(&[0x0f, cc]);
        let pos = self.code.len();
        self.emit_i32(0);
        pos
    }

    fn emit_jz_placeholder(&mut self) -> usize {
        self.emit_jcc_placeholder(0x84)
    }

    fn emit_jnz_placeholder(&mut self) -> usize {
        self.emit_jcc_placeholder(0x85)
    }

    fn patch_rel32(&mut self, patch_pos: usize, target_off: usize) {
        let rel = (target_off as isize - (patch_pos + 4) as isize) as i32;
        self.code[patch_pos..patch_pos + 4].copy_from_slice(&rel.to_le_bytes());
    }

    /// Win64 runtime helper: `__word_win_write(rcx = fd_or_handle, rdx = ptr, r8 = len) -> rax`.
    /// Maps fd 1 -> STD_OUTPUT_HANDLE (-11), fd 2 -> STD_ERROR_HANDLE (-12), else raw HANDLE.
    /// Dynamically aligns `rsp` to 16B and reserves 32B shadow space + 5th arg + local `written`.
    fn emit_runtime_win_write(&mut self) {
        self.fn_offsets
            .insert("__word_win_write".to_string(), self.code.len());

        self.emit(&[0x55, 0x48, 0x89, 0xe5]); // push rbp; mov rbp, rsp
        self.emit_push_reg(RBX); // [rbp - 8]
        self.emit_push_reg(R12); // [rbp - 16]
        self.emit(&[0x48, 0x83, 0xe4, 0xf0]); // and rsp, -16 (strict Win64 alignment)
        self.emit(&[0x48, 0x83, 0xec, 0x30]); // sub rsp, 48 (32B shadow + 8B arg5 + 8B written)

        self.emit_mov_reg_reg(RBX, RDX); // save ptr
        self.emit_mov_reg_reg(R12, R8); // save len

        // if rcx == 1 -> GetStdHandle(-11)
        self.emit(&[0x48, 0x83, 0xf9, 0x01]); // cmp rcx, 1
        let jne_stderr = self.emit_jnz_placeholder();
        self.emit(&[0xb9]); // mov ecx, -11 (0xFFFFFFF5)
        self.emit_u32((-11i32) as u32);
        self.emit_iat_call("GetStdHandle");
        let jmp_write_1 = self.emit_jmp_placeholder();

        // else if rcx == 2 -> GetStdHandle(-12)
        let check_stderr = self.code.len();
        self.patch_rel32(jne_stderr, check_stderr);
        self.emit(&[0x48, 0x83, 0xf9, 0x02]); // cmp rcx, 2
        let jne_raw = self.emit_jnz_placeholder();
        self.emit(&[0xb9]); // mov ecx, -12 (0xFFFFFFF4)
        self.emit_u32((-12i32) as u32);
        self.emit_iat_call("GetStdHandle");
        let jmp_write_2 = self.emit_jmp_placeholder();

        // else raw HANDLE in rcx
        let raw_handle = self.code.len();
        self.patch_rel32(jne_raw, raw_handle);
        self.emit_mov_reg_reg(RAX, RCX);

        let do_write = self.code.len();
        self.patch_rel32(jmp_write_1, do_write);
        self.patch_rel32(jmp_write_2, do_write);

        // [rsp + 40] = 0 (written), [rsp + 32] = 0 (lpOverlapped = NULL)
        self.emit(&[0x48, 0xc7, 0x44, 0x24, 0x28, 0x00, 0x00, 0x00, 0x00]);
        self.emit(&[0x48, 0xc7, 0x44, 0x24, 0x20, 0x00, 0x00, 0x00, 0x00]);
        self.emit_mov_reg_reg(RCX, RAX); // hFile
        self.emit_mov_reg_reg(RDX, RBX); // lpBuffer
        self.emit_mov_reg_reg(R8, R12); // nNumberOfBytesToWrite
        self.emit(&[0x4c, 0x8d, 0x4c, 0x24, 0x28]); // lea r9, [rsp + 40] (&written)
        self.emit_iat_call("WriteFile");

        self.emit(&[0x85, 0xc0]); // test eax, eax
        let jz_err = self.emit_jz_placeholder();
        self.emit(&[0x8b, 0x44, 0x24, 0x28]); // mov eax, dword ptr [rsp + 40]
        let jmp_done = self.emit_jmp_placeholder();

        let err_off = self.code.len();
        self.patch_rel32(jz_err, err_off);
        self.emit_mov_rax_imm64(-1);

        let done_off = self.code.len();
        self.patch_rel32(jmp_done, done_off);
        self.emit(&[0x48, 0x8d, 0x65, 0xf0]); // lea rsp, [rbp - 16]
        self.emit_pop_reg(R12);
        self.emit_pop_reg(RBX);
        self.emit(&[0x5d, 0xc3]); // pop rbp; ret
    }

    /// Win64 runtime helper: `__word_print_i64(rcx = val, rdx = nl_flag) -> rax (0)`.
    /// Formats signed 64-bit integer (including `i64::MIN`) into a stack buffer and writes to stdout.
    fn emit_runtime_print_i64(&mut self) {
        self.fn_offsets
            .insert("__word_print_i64".to_string(), self.code.len());

        self.emit(&[0x55, 0x48, 0x89, 0xe5, 0x48, 0x83, 0xec, 0x40]); // push rbp; mov rbp, rsp; sub rsp, 64
        self.emit(&[0x49, 0x89, 0xe8, 0x49, 0x89, 0xe9]); // mov r8, rbp; mov r9, rbp

        self.emit(&[0x48, 0x85, 0xd2]); // test rdx, rdx
        let skip_nl = self.emit_jz_placeholder();
        self.emit(&[0x49, 0xff, 0xc9, 0x41, 0xc6, 0x01, 0x0a]); // dec r9; mov byte [r9], '\n'
        let after_nl = self.code.len();
        self.patch_rel32(skip_nl, after_nl);

        self.emit(&[0x4d, 0x31, 0xd2]); // xor r10, r10 (neg_flag = 0)
        self.emit_mov_reg_reg(RAX, RCX); // mov rax, rcx
        self.emit(&[0x48, 0x85, 0xc0]); // test rax, rax
        let jns_patch = self.emit_jcc_placeholder(0x89); // jns non_neg
        self.emit(&[0x41, 0xba, 0x01, 0x00, 0x00, 0x00, 0x48, 0xf7, 0xd8]); // mov r10d, 1; neg rax
        let non_neg = self.code.len();
        self.patch_rel32(jns_patch, non_neg);

        self.emit(&[0x48, 0xc7, 0xc1, 0x0a, 0x00, 0x00, 0x00]); // mov rcx, 10
        let loop_start = self.code.len();
        self.emit(&[0x48, 0x31, 0xd2, 0x48, 0xf7, 0xf1, 0x80, 0xc2, 0x30]); // xor rdx, rdx; div rcx; add dl, '0'
        self.emit(&[0x49, 0xff, 0xc9, 0x41, 0x88, 0x11, 0x48, 0x85, 0xc0]); // dec r9; mov [r9], dl; test rax, rax
        let jnz_back = self.emit_jnz_placeholder();
        self.patch_rel32(jnz_back, loop_start);

        self.emit(&[0x4d, 0x85, 0xd2]); // test r10, r10
        let skip_minus = self.emit_jz_placeholder();
        self.emit(&[0x49, 0xff, 0xc9, 0x41, 0xc6, 0x01, 0x2d]); // dec r9; mov byte [r9], '-'
        let after_minus = self.code.len();
        self.patch_rel32(skip_minus, after_minus);

        // Call __word_win_write(rcx = 1, rdx = r9, r8 = r8 - r9)
        self.emit(&[0x4d, 0x29, 0xc8]); // sub r8, r9
        self.emit_mov_reg_reg(RDX, R9); // mov rdx, r9
        self.emit_mov_reg_imm64(RCX, 1); // stdout
        self.emit_call_placeholder("__word_win_write");

        self.emit(&[0x31, 0xc0, 0x48, 0x89, 0xec, 0x5d, 0xc3]); // xor eax, eax; mov rsp, rbp; pop rbp; ret
    }

    /// Win64 runtime helper: `__word_win_alloc(rcx = size) -> rax (non-null ptr)`.
    /// Fail-closed: if `VirtualAlloc` returns NULL, immediately terminates via `ExitProcess(137)`.
    fn emit_runtime_win_alloc(&mut self) {
        self.fn_offsets
            .insert("__word_win_alloc".to_string(), self.code.len());

        self.emit(&[0x55, 0x48, 0x89, 0xe5]); // push rbp; mov rbp, rsp
        self.emit(&[0x48, 0x83, 0xe4, 0xf0]); // and rsp, -16
        self.emit(&[0x48, 0x83, 0xec, 0x20]); // sub rsp, 32 (Win64 shadow space)
        self.emit_mov_reg_reg(RDX, RCX); // dwSize = size
        self.emit(&[0x31, 0xc9]); // xor ecx, ecx (lpAddress = NULL)
        self.emit(&[0x41, 0xb8, 0x00, 0x30, 0x00, 0x00]); // mov r8d, 0x3000 (MEM_COMMIT | MEM_RESERVE)
        self.emit(&[0x41, 0xb9, 0x04, 0x00, 0x00, 0x00]); // mov r9d, 0x04 (PAGE_READWRITE)
        self.emit_iat_call("VirtualAlloc");

        self.emit(&[0x48, 0x85, 0xc0]); // test rax, rax
        let jnz_ok = self.emit_jnz_placeholder();
        self.emit(&[0xb9, 0x89, 0x00, 0x00, 0x00]); // mov ecx, 137 (OOM exit code)
        self.emit_iat_call("ExitProcess");
        self.emit(&[0xcc]); // int3

        let ok_off = self.code.len();
        self.patch_rel32(jnz_ok, ok_off);
        self.emit(&[0x48, 0x89, 0xec, 0x5d, 0xc3]); // mov rsp, rbp; pop rbp; ret
    }

    /// Win64 runtime helper: `__word_win_free(rcx = ptr) -> rax (0 on success, -1 on failure)`.
    fn emit_runtime_win_free(&mut self) {
        self.fn_offsets
            .insert("__word_win_free".to_string(), self.code.len());

        self.emit(&[0x55, 0x48, 0x89, 0xe5]); // push rbp; mov rbp, rsp
        self.emit(&[0x48, 0x83, 0xe4, 0xf0]); // and rsp, -16
        self.emit(&[0x48, 0x83, 0xec, 0x20]); // sub rsp, 32 (Win64 shadow space)
        self.emit(&[0x31, 0xd2]); // xor edx, edx (dwSize = 0 required for MEM_RELEASE)
        self.emit(&[0x41, 0xb8, 0x00, 0x80, 0x00, 0x00]); // mov r8d, 0x8000 (MEM_RELEASE)
        self.emit_iat_call("VirtualFree");

        self.emit(&[0x85, 0xc0]); // test eax, eax
        let jz_err = self.emit_jz_placeholder();
        self.emit(&[0x31, 0xc0]); // xor eax, eax
        let jmp_done = self.emit_jmp_placeholder();

        let err_off = self.code.len();
        self.patch_rel32(jz_err, err_off);
        self.emit_mov_rax_imm64(-1);

        let done_off = self.code.len();
        self.patch_rel32(jmp_done, done_off);
        self.emit(&[0x48, 0x89, 0xec, 0x5d, 0xc3]); // mov rsp, rbp; pop rbp; ret
    }

    /// Win64 runtime helper: `__word_win_qpc() -> rax (monotonic nanoseconds)`.
    fn emit_runtime_win_qpc(&mut self) {
        self.fn_offsets
            .insert("__word_win_qpc".to_string(), self.code.len());

        self.emit(&[0x55, 0x48, 0x89, 0xe5]); // push rbp; mov rbp, rsp
        self.emit(&[0x48, 0x83, 0xe4, 0xf0]); // and rsp, -16
        self.emit(&[0x48, 0x83, 0xec, 0x30]); // sub rsp, 48 (32B shadow + 16B local)
        self.emit(&[0x48, 0xc7, 0x44, 0x24, 0x20, 0x00, 0x00, 0x00, 0x00]); // mov qword [rsp+32], 0
        self.emit(&[0x48, 0x8d, 0x4c, 0x24, 0x20]); // lea rcx, [rsp+32]
        self.emit_iat_call("QueryPerformanceCounter");
        self.emit(&[0x48, 0x8b, 0x44, 0x24, 0x20]); // mov rax, [rsp+32]
        self.emit(&[0x48, 0x6b, 0xc0, 0x64]); // imul rax, rax, 100 (10 MHz QPC -> ns)
        self.emit(&[0x48, 0x89, 0xec, 0x5d, 0xc3]); // mov rsp, rbp; pop rbp; ret
    }

    fn emit_epilogue(&mut self, ctx: &FnCtx) {
        if ctx.is_leaf_noframe {
            self.emit(&[0xc3]);
            return;
        }
        let frame_size = ctx.frame_size();
        if frame_size > 0 {
            self.emit(&[0x48, 0x81, 0xc4]);
            self.emit_u32(frame_size);
        }
        for &r in ctx.used_callee_regs.iter().rev() {
            self.emit_pop_reg(r);
        }
        self.emit(&[0x5d, 0xc3]);
    }

    fn compile_fn(&mut self, f: &FnDecl) -> Result<(), String> {
        self.fn_offsets.insert(f.name.clone(), self.code.len());

        let has_sret = self.layouts.is_aggregate_type(&f.ret_ty);
        let local_names = collect_local_names(&f.body);
        // Ultra-compact frameless leaf for 0-param, 0-local pure functions (including minimal `main`).
        let is_leaf_noframe = f.params.is_empty()
            && local_names.is_empty()
            && f.effects.is_empty()
            && !has_sret
            && !matches!(f.ret_ty, Type::Slice(_))
            && !stmts_have_calls_or_arrays_or_div(&f.body, &self.layouts, &self.consts);

        let mut ctx = FnCtx::new(is_leaf_noframe, f.ret_ty.clone());

        if is_leaf_noframe {
            for stmt in &f.body {
                self.compile_stmt(stmt, &mut ctx)?;
            }
            if !matches!(f.body.last().map(|s| &s.kind), Some(StmtKind::Return(_))) {
                self.emit(&[0x31, 0xc0]);
                self.emit_epilogue(&ctx);
            }
            return Ok(());
        }

        let mut hot_vars: Vec<String> = Vec::new();
        collect_loop_vars(&f.body, &mut hot_vars);

        // Flatten parameter slots (optional sret takes slot 0, Slice<T> takes 2 slots, others take 1).
        let mut param_slots: Vec<(String, Type, usize)> = Vec::with_capacity(f.params.len() + 1);
        let mut next_slot: usize = 0;
        if has_sret {
            ctx.alloc_callee_reg_or_stack("__word_sret");
            param_slots.push(("__word_sret".to_string(), Type::I64, 0));
            next_slot = 1;
        }
        for p in &f.params {
            ctx.var_types.insert(p.name.clone(), p.ty.clone());
            param_slots.push((p.name.clone(), p.ty.clone(), next_slot));
            if matches!(p.ty, Type::Slice(_)) {
                ctx.alloc_local_slice(&p.name);
                next_slot += 2;
            } else {
                if next_slot < ABI_ARG_REGS.len() {
                    ctx.alloc_callee_reg_or_stack(&p.name);
                } else {
                    let stack_arg_disp = 16 + ((next_slot - ABI_ARG_REGS.len()) as i32) * 8;
                    ctx.vars
                        .insert(p.name.clone(), VarLoc::Scalar(stack_arg_disp));
                }
                next_slot += 1;
            }
        }

        let mut inferred_types = ctx.var_types.clone();
        infer_fn_var_types(
            &f.body,
            &self.fn_map,
            &mut inferred_types,
            &self.layouts,
            &self.consts,
        );

        for hv in &hot_vars {
            if !ctx.vars.contains_key(hv) {
                let is_scalar = inferred_types
                    .get(hv)
                    .map(|t| !self.layouts.is_aggregate_type(t) && !matches!(t, Type::Slice(_)))
                    .unwrap_or(false);
                if is_scalar {
                    ctx.alloc_callee_reg_or_stack(hv);
                }
            }
        }
        prealloc_stmts(&f.body, &mut ctx, &self.fn_map, &self.layouts, &self.consts)?;

        let frame_size = ctx.frame_size();

        self.emit(&[0x55, 0x48, 0x89, 0xe5]); // push rbp; mov rbp, rsp
        for &r in &ctx.used_callee_regs {
            self.emit_push_reg(r);
        }
        let saved_bytes = (ctx.used_callee_regs.len() as i32) * 8;
        if saved_bytes > 0 {
            for loc in ctx.vars.values_mut() {
                match loc {
                    VarLoc::Scalar(d) if *d < 0 => *d -= saved_bytes,
                    VarLoc::LocalArray(d) | VarLoc::LocalStruct(d) | VarLoc::LocalSlice(d) => {
                        *d -= saved_bytes
                    }
                    _ => {} // Positive stack args [rbp + 16 + ...] stay above rbp!
                }
            }
            for loc in ctx.let_slots.values_mut() {
                match loc {
                    VarLoc::Scalar(d) if *d < 0 => *d -= saved_bytes,
                    VarLoc::LocalArray(d) | VarLoc::LocalStruct(d) | VarLoc::LocalSlice(d) => {
                        *d -= saved_bytes
                    }
                    _ => {}
                }
            }
            for loc in ctx.arm_slots.values_mut() {
                match loc {
                    VarLoc::Scalar(d) if *d < 0 => *d -= saved_bytes,
                    VarLoc::LocalArray(d) | VarLoc::LocalStruct(d) | VarLoc::LocalSlice(d) => {
                        *d -= saved_bytes
                    }
                    _ => {}
                }
            }
            for d in ctx.temp_slots.values_mut() {
                *d -= saved_bytes;
            }
        }
        if frame_size > 0 {
            self.emit(&[0x48, 0x81, 0xec]);
            self.emit_u32(frame_size);
        }

        // Move incoming ABI register/stack args into allocated callee-saved regs or stack slots.
        for (pname, pty, slot) in &param_slots {
            if matches!(pty, Type::Slice(_)) {
                let disp = match ctx.vars.get(pname) {
                    Some(VarLoc::LocalSlice(d)) => *d,
                    _ => unreachable!(),
                };
                if *slot < ABI_ARG_REGS.len() {
                    self.emit_store_rbp(disp, ABI_ARG_REGS[*slot], 8);
                } else {
                    let caller_disp = 16 + ((*slot - ABI_ARG_REGS.len()) as i32) * 8;
                    self.emit_load_rbp(RAX, caller_disp, 8);
                    self.emit_store_rbp(disp, RAX, 8);
                }
                let len_slot = *slot + 1;
                if len_slot < ABI_ARG_REGS.len() {
                    self.emit_store_rbp(disp + 8, ABI_ARG_REGS[len_slot], 8);
                } else {
                    let caller_disp = 16 + ((len_slot - ABI_ARG_REGS.len()) as i32) * 8;
                    self.emit_load_rbp(RAX, caller_disp, 8);
                    self.emit_store_rbp(disp + 8, RAX, 8);
                }
            } else if *slot < ABI_ARG_REGS.len() {
                let src_reg = ABI_ARG_REGS[*slot];
                match ctx.vars.get(pname).unwrap().clone() {
                    VarLoc::Reg(dst) => self.emit_mov_reg_reg(dst, src_reg),
                    VarLoc::Scalar(disp) => self.emit_store_rbp(disp, src_reg, 8),
                    _ => unreachable!(),
                }
            }
        }

        for stmt in &f.body {
            self.compile_stmt(stmt, &mut ctx)?;
        }

        if !matches!(f.body.last().map(|s| &s.kind), Some(StmtKind::Return(_))) {
            if has_sret {
                self.emit_load_var_into("__word_sret", RAX, &ctx)?;
            } else {
                self.emit(&[0x31, 0xc0]);
                if matches!(f.ret_ty, Type::Slice(_)) {
                    self.emit(&[0x31, 0xd2]); // xor edx, edx
                }
            }
            self.emit_epilogue(&ctx);
        }
        Ok(())
    }

    fn emit_store_var(&mut self, name: &str, ctx: &FnCtx) {
        match ctx.vars.get(name) {
            Some(VarLoc::Reg(r)) => self.emit_mov_reg_rax(*r),
            Some(VarLoc::Scalar(disp)) => self.emit_store_rbp(*disp, RAX, 8),
            _ => {}
        }
    }

    fn emit_load_var_into(&mut self, name: &str, dst: Reg, ctx: &FnCtx) -> Result<(), String> {
        match ctx.vars.get(name) {
            Some(VarLoc::Reg(r)) => self.emit_mov_reg_reg(dst, *r),
            Some(VarLoc::Scalar(disp)) => self.emit_load_rbp(dst, *disp, 8),
            Some(VarLoc::LocalArray(disp)) | Some(VarLoc::LocalStruct(disp)) => {
                self.emit_lea_rbp(dst, *disp);
            }
            Some(VarLoc::LocalSlice(disp)) => {
                self.emit_load_rbp(dst, *disp, 8);
            }
            None => {
                if let Some(cv) = self.consts.get_i64(name) {
                    self.emit_mov_reg_imm64(dst, cv);
                } else if let Some(s) = self.consts.get_str(name).map(|s| s.to_string()) {
                    let off = self.intern_string(&s);
                    self.emit_lea_str(dst, off);
                } else {
                    return Err(format!("codegen (pe64): unknown variable '{}'", name));
                }
            }
        }
        Ok(())
    }

    fn try_eval_const(&self, e: &Expr, ctx: &FnCtx) -> Option<i64> {
        eval_checked_const_i64(e, &self.scalar_enums, &self.consts, &|name| {
            if ctx.vars.contains_key(name) {
                Some(None) // shadowed by runtime local/param
            } else {
                None
            }
        })
    }

    fn infer_expr_type(&self, expr: &Expr, ctx: &FnCtx) -> Option<Type> {
        infer_expr_type_with_env(expr, &self.fn_map, &ctx.var_types, &self.layouts, &self.consts)
    }

    fn expr_guaranteed_u8(&self, expr: &Expr, ctx: &FnCtx) -> bool {
        if let Some(cv) = self.try_eval_const(expr, ctx) {
            return (0..=255).contains(&cv);
        }
        matches!(self.infer_expr_type(expr, ctx), Some(Type::U8))
    }

    fn var_dest_addr(&self, name: &str, ctx: &FnCtx) -> Result<DestAddr, String> {
        match ctx.vars.get(name) {
            Some(VarLoc::LocalStruct(d))
            | Some(VarLoc::LocalArray(d))
            | Some(VarLoc::LocalSlice(d)) => Ok(DestAddr::Rbp(*d)),
            Some(VarLoc::Reg(r)) => Ok(DestAddr::RegDisp(*r, 0)),
            Some(VarLoc::Scalar(disp)) => Ok(DestAddr::IndirectRbp(*disp, 0)),
            _ => Err(format!("codegen (pe64): invalid aggregate target '{}'", name)),
        }
    }

    fn emit_init_at_dest(
        &mut self,
        dest: DestAddr,
        ty: &Type,
        value: &Expr,
        ctx: &mut FnCtx,
    ) -> Result<(), String> {
        match ty {
            Type::NamedArray(_, name) => Err(format!(
                "codegen (pe64): unresolved NamedArray length constant '{}'",
                name
            )),
            Type::U8 => {
                self.compile_expr(value, ctx)?;
                self.emit_store_reg_to_dest(dest, RAX, 1);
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
                    ExprKind::ArrayRepeatConst(_, name) => Err(format!(
                        "codegen (pe64): unresolved ArrayRepeatConst length constant '{}'",
                        name
                    )),
                    ExprKind::ArrayLit(elems) => {
                        for (i, el) in elems.iter().enumerate() {
                            let off = (i as i32)
                                .checked_mul(esize)
                                .ok_or_else(|| {
                                    "codegen (pe64): array element offset overflow".to_string()
                                })?;
                            self.emit_init_at_dest(dest.offset(off), elem, el, ctx)?;
                        }
                        Ok(())
                    }
                    ExprKind::ArrayRepeat(val_expr, count) => {
                        if *count == 0 {
                            return Ok(());
                        }
                        if **elem == Type::U8 || self.layouts.is_scalar8_type(elem) {
                            let store_sz: u8 = if **elem == Type::U8 { 1 } else { 8 };
                            self.compile_expr(val_expr, ctx)?;
                            if *count <= 8 {
                                for i in 0..*count {
                                    self.emit_store_reg_to_dest(
                                        dest.offset((i as i32) * esize),
                                        RAX,
                                        store_sz,
                                    );
                                }
                            } else {
                                self.emit_push_reg(RDI);
                                self.emit_lea_dest(RDI, dest);
                                self.emit_mov_reg_imm64(RCX, *count as i64);
                                self.emit(&[0xfc]); // cld
                                if store_sz == 1 {
                                    self.emit(&[0xf3, 0xaa]); // rep stosb
                                } else {
                                    self.emit(&[0xf3, 0x48, 0xab]); // rep stosq
                                }
                                self.emit_pop_reg(RDI);
                            }
                        } else if matches!(**elem, Type::Slice(_)) {
                            self.compile_slice_expr(val_expr, ctx)?;
                            if *count <= 8 {
                                for i in 0..*count {
                                    self.emit_store_slice_to_dest(dest.offset((i as i32) * 16));
                                }
                            } else {
                                self.emit_push_reg(RDI);
                                self.emit_lea_dest(RDI, dest);
                                self.emit_mov_reg_imm64(RCX, *count as i64);
                                let loop_top = self.code.len();
                                self.emit_store_reg_disp(RDI, 0, RAX, 8);
                                self.emit_store_reg_disp(RDI, 8, RDX, 8);
                                self.emit(&[0x48, 0x83, 0xc7, 0x10]); // add rdi, 16
                                self.emit(&[0x48, 0xff, 0xc9]); // dec rcx
                                let jnz = self.emit_jnz_placeholder();
                                self.patch_rel32(jnz, loop_top);
                                self.emit_pop_reg(RDI);
                            }
                        } else if *count <= 8 {
                            for i in 0..*count {
                                self.emit_init_at_dest(
                                    dest.offset((i as i32) * esize),
                                    elem,
                                    val_expr,
                                    ctx,
                                )?;
                            }
                        } else {
                            self.emit_init_at_dest(dest, elem, val_expr, ctx)?;
                            if esize > 0 {
                                self.emit_push_reg(RSI);
                                self.emit_push_reg(RDI);
                                self.emit_push_reg(RDX);
                                self.emit_lea_dest(RDI, dest.offset(esize));
                                self.emit_mov_reg_imm64(RDX, (*count - 1) as i64);
                                let loop_top = self.code.len();
                                self.emit_lea_dest(RSI, dest);
                                self.emit_mov_reg_imm64(RCX, esize as i64);
                                self.emit(&[0xfc, 0xf3, 0xa4]); // cld; rep movsb
                                self.emit(&[0x48, 0xff, 0xca]); // dec rdx
                                let jnz = self.emit_jnz_placeholder();
                                self.patch_rel32(jnz, loop_top);
                                self.emit_pop_reg(RDX);
                                self.emit_pop_reg(RDI);
                                self.emit_pop_reg(RSI);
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
                            .ok_or_else(|| "codegen (pe64): array byte size overflow".to_string())?;
                        self.compile_expr(value, ctx)?;
                        self.emit_memcpy_from_rax(dest, total);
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
                    .ok_or_else(|| format!("codegen (pe64): unknown struct '{}'", sname))?;
                let decl = self
                    .layouts
                    .struct_decls
                    .get(sname)
                    .cloned()
                    .ok_or_else(|| format!("codegen (pe64): unknown struct '{}'", sname))?;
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
                        self.emit_memcpy_from_rax(dest, layout.size);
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
                    .ok_or_else(|| format!("codegen (pe64): unknown payload enum '{}'", ename))?;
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
                                format!("codegen (pe64): unknown variant {}::{}", enum_name, variant)
                            })?;
                        if elayout.total_size > 8 {
                            self.emit_zero_dest(
                                dest.offset(elayout.payload_offset),
                                elayout.total_size - elayout.payload_offset,
                            );
                        }
                        self.emit_mov_rax_imm64(disc);
                        self.emit_store_reg_to_dest(dest, RAX, 8);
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
                        self.emit_memcpy_from_rax(dest, elayout.total_size);
                        Ok(())
                    }
                }
            }
            _ => {
                self.compile_expr(value, ctx)?;
                self.emit_store_reg_to_dest(dest, RAX, 8);
                Ok(())
            }
        }
    }

    /// Evaluates a slice expression, leaving `ptr` in `RAX` and `len` in `RDX`.
    fn compile_slice_expr(&mut self, expr: &Expr, ctx: &mut FnCtx) -> Result<(), String> {
        if let Some(s) = self.resolve_str_literal(expr, ctx).map(|s| s.to_string()) {
            let off = self.intern_string(&s);
            self.emit_lea_str(RAX, off);
            self.emit_mov_reg_imm64(RDX, s.len() as i64);
            return Ok(());
        }

        match &expr.kind {
            ExprKind::Var(name) => match ctx.vars.get(name).cloned() {
                Some(VarLoc::LocalSlice(disp)) => {
                    self.emit_load_rbp(RAX, disp, 8);
                    self.emit_load_rbp(RDX, disp + 8, 8);
                    Ok(())
                }
                _ => Err(format!("codegen (pe64): variable '{}' is not a Slice", name)),
            },
            ExprKind::FieldAccess(_, _) => {
                let (root, fields) = flatten_field_access(expr);
                let root_ty = self.infer_expr_type(root, ctx).ok_or_else(|| {
                    "codegen (pe64): cannot infer type of field access base".to_string()
                })?;
                let (total_off, final_ty) = self.layouts.resolve_field_chain(&root_ty, &fields)?;
                if !matches!(final_ty, Type::Slice(_)) {
                    return Err(format!(
                        "codegen (pe64): expected Slice field, found '{}'",
                        final_ty.display()
                    ));
                }
                if let ExprKind::Var(vname) = &root.kind {
                    let base = self.var_dest_addr(vname, ctx)?;
                    self.emit_load_slice_from_dest(base.offset(total_off));
                    return Ok(());
                }
                self.compile_expr(root, ctx)?;
                self.emit_mov_reg_reg(RCX, RAX);
                self.emit_load_reg_disp(RAX, RCX, total_off, 8);
                self.emit_load_reg_disp(RDX, RCX, total_off + 8, 8);
                Ok(())
            }
            ExprKind::Index(arr, idx) => {
                let arr_ty = self.infer_expr_type(arr, ctx).ok_or_else(|| {
                    "codegen (pe64): cannot infer array type for slice index".to_string()
                })?;
                match arr_ty {
                    Type::Array(ref elem, _) | Type::Slice(ref elem)
                        if matches!(**elem, Type::Slice(_)) =>
                    {
                        self.compile_expr(idx, ctx)?;
                        self.emit(&[0x48, 0xc1, 0xe0, 0x04]); // shl rax, 4 (*16)
                        self.emit(&[0x50]); // push byte offset
                        self.emit_base_ptr_of_indexable(arr, &arr_ty, ctx)?;
                        self.emit(&[0x59, 0x48, 0x01, 0xc1]); // pop rcx; add rcx, rax
                        self.emit_load_reg_disp(RAX, RCX, 0, 8);
                        self.emit_load_reg_disp(RDX, RCX, 8, 8);
                        Ok(())
                    }
                    _ => Err("codegen (pe64): indexed element is not a Slice".to_string()),
                }
            }
            ExprKind::Call { callee, args } => {
                if callee == "slice.from_str" && args.len() == 1 {
                    let s = self
                        .resolve_str_literal(&args[0], ctx)
                        .map(|s| s.to_string())
                        .ok_or_else(|| {
                            "codegen (pe64): slice.from_str expects a string literal or const string"
                                .to_string()
                        })?;
                    let off = self.intern_string(&s);
                    self.emit_lea_str(RAX, off);
                    self.emit_mov_reg_imm64(RDX, s.len() as i64);
                    return Ok(());
                }
                if callee == "slice.from_buf" && args.len() == 3 {
                    self.compile_expr(&args[0], ctx)?;
                    self.emit(&[0x50]); // push buf_ptr
                    self.compile_expr(&args[1], ctx)?;
                    self.emit(&[0x59, 0x48, 0x01, 0xc8, 0x50]); // pop rcx; add rax, rcx; push ptr
                    self.compile_expr(&args[2], ctx)?;
                    self.emit(&[0x48, 0x89, 0xc2, 0x58]); // mov rdx, rax; pop rax
                    return Ok(());
                }
                if callee == "slice.from_array" && args.len() == 3 {
                    let arr_ty = self.infer_expr_type(&args[0], ctx).ok_or_else(|| {
                        "codegen (pe64): slice.from_array requires array/slice".to_string()
                    })?;
                    let elem_size = match &arr_ty {
                        Type::Array(elem, _) | Type::Slice(elem) => self.layouts.type_size(elem)?,
                        _ => {
                            return Err(format!(
                                "codegen (pe64): slice.from_array expects array, got '{}'",
                                arr_ty.display()
                            ))
                        }
                    };
                    self.emit_base_ptr_of_indexable(&args[0], &arr_ty, ctx)?;
                    self.emit(&[0x50]); // push arr_addr
                    self.compile_expr(&args[1], ctx)?;
                    self.emit_scale_rax(elem_size);
                    self.emit(&[0x59, 0x48, 0x01, 0xc8, 0x50]); // pop rcx; add rax, rcx; push ptr
                    self.compile_expr(&args[2], ctx)?;
                    self.emit(&[0x48, 0x89, 0xc2, 0x58]); // mov rdx, rax; pop rax
                    return Ok(());
                }
                if callee == "slice.sub" && args.len() == 3 {
                    let elem_size = match self.infer_expr_type(&args[0], ctx) {
                        Some(Type::Slice(elem)) => self.layouts.type_size(&elem)?,
                        _ => 1,
                    };
                    self.compile_slice_expr(&args[0], ctx)?;
                    self.emit(&[0x50]); // push s.ptr
                    self.compile_expr(&args[1], ctx)?;
                    self.emit(&[0x50]); // push lo
                    self.compile_expr(&args[2], ctx)?;
                    self.emit(&[0x59]); // pop rcx (lo)
                    self.emit(&[0x48, 0x89, 0xc2, 0x48, 0x29, 0xca]); // mov rdx, rax; sub rdx, rcx
                    if elem_size == 8 {
                        self.emit(&[0x48, 0xc1, 0xe1, 0x03]); // shl rcx, 3
                    } else if elem_size != 1 {
                        self.emit(&[0x48, 0x69, 0xc9]); // imul rcx, rcx, elem_size
                        self.emit_i32(elem_size);
                    }
                    self.emit(&[0x58, 0x48, 0x01, 0xc8]); // pop rax (s.ptr); add rax, rcx
                    return Ok(());
                }
                self.compile_user_call(callee, args, ctx)?;
                Ok(())
            }
            _ => Err(format!(
                "codegen (pe64): expression '{}' does not produce a Slice",
                expr.to_source()
            )),
        }
    }

    fn emit_scale_rax(&mut self, elem_size: i32) {
        match elem_size {
            1 => {}
            2 => self.emit(&[0x48, 0x01, 0xc0]),
            4 => self.emit(&[0x48, 0xc1, 0xe0, 0x02]),
            8 => self.emit(&[0x48, 0xc1, 0xe0, 0x03]),
            16 => self.emit(&[0x48, 0xc1, 0xe0, 0x04]),
            n => {
                self.emit(&[0x48, 0x69, 0xc0]);
                self.emit_i32(n);
            }
        }
    }

    fn emit_base_ptr_of_indexable(
        &mut self,
        arr: &Expr,
        arr_ty: &Type,
        ctx: &mut FnCtx,
    ) -> Result<(), String> {
        if matches!(arr_ty, Type::Slice(_)) {
            self.compile_slice_expr(arr, ctx)?;
            Ok(())
        } else {
            self.compile_expr(arr, ctx)
        }
    }

    fn emit_jumps_if_false(
        &mut self,
        cond: &Expr,
        ctx: &mut FnCtx,
        out_patches: &mut Vec<usize>,
    ) -> Result<(), String> {
        if let ExprKind::BinOp(BinOp::And, l, r) = &cond.kind {
            self.emit_jumps_if_false(l, ctx, out_patches)?;
            self.emit_jumps_if_false(r, ctx, out_patches)?;
            return Ok(());
        }
        if let ExprKind::BinOp(op, l, r) = &cond.kind {
            if matches!(
                op,
                BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
            ) {
                let inv_jcc = match op {
                    BinOp::Eq => 0x85,
                    BinOp::Ne => 0x84,
                    BinOp::Lt => 0x8d,
                    BinOp::Le => 0x8f,
                    BinOp::Gt => 0x8e,
                    BinOp::Ge => 0x8c,
                    _ => unreachable!(),
                };
                if let ExprKind::Var(lv) = &l.kind {
                    if let Some(VarLoc::Reg(rl)) = ctx.vars.get(lv).cloned() {
                        if let ExprKind::Var(rv) = &r.kind {
                            if let Some(VarLoc::Reg(rr)) = ctx.vars.get(rv).cloned() {
                                self.emit(&[
                                    rex(true, rl.ext, false, rr.ext),
                                    0x3b,
                                    0xc0 | (rl.code << 3) | rr.code,
                                ]);
                                out_patches.push(self.emit_jcc_placeholder(inv_jcc));
                                return Ok(());
                            }
                        }
                        if let Some(imm) = self.try_eval_const(r, ctx) {
                            if imm >= i32::MIN as i64 && imm <= i32::MAX as i64 {
                                self.emit(&[
                                    rex(true, false, false, rl.ext),
                                    0x81,
                                    0xf8 | rl.code,
                                ]);
                                self.emit_i32(imm as i32);
                                out_patches.push(self.emit_jcc_placeholder(inv_jcc));
                                return Ok(());
                            }
                        }
                    }
                }
                self.compile_expr(l, ctx)?;
                if let ExprKind::Var(rv) = &r.kind {
                    if let Some(VarLoc::Reg(rr)) = ctx.vars.get(rv).cloned() {
                        self.emit(&[rex(true, false, false, rr.ext), 0x3b, 0xc0 | rr.code]);
                        out_patches.push(self.emit_jcc_placeholder(inv_jcc));
                        return Ok(());
                    }
                    if let Some(VarLoc::Scalar(disp)) = ctx.vars.get(rv).cloned() {
                        self.emit(&[0x48, 0x3b, 0x85]);
                        self.emit_i32(disp);
                        out_patches.push(self.emit_jcc_placeholder(inv_jcc));
                        return Ok(());
                    }
                }
                if let Some(imm) = self.try_eval_const(r, ctx) {
                    if imm >= i32::MIN as i64 && imm <= i32::MAX as i64 {
                        self.emit(&[0x48, 0x3d]);
                        self.emit_i32(imm as i32);
                        out_patches.push(self.emit_jcc_placeholder(inv_jcc));
                        return Ok(());
                    }
                }
                self.emit(&[0x50]);
                self.compile_expr(r, ctx)?;
                self.emit(&[0x59, 0x48, 0x39, 0xc1]);
                out_patches.push(self.emit_jcc_placeholder(inv_jcc));
                return Ok(());
            }
        }
        self.compile_expr(cond, ctx)?;
        self.emit(&[0x48, 0x85, 0xc0]);
        out_patches.push(self.emit_jz_placeholder());
        Ok(())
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
            Some(VarLoc::LocalArray(base_disp)) | Some(VarLoc::LocalStruct(base_disp)) => {
                self.emit_init_at_dest(DestAddr::Rbp(base_disp), ty, value, ctx)?;
            }
            Some(VarLoc::LocalSlice(base_disp)) => {
                self.compile_slice_expr(value, ctx)?;
                self.emit_store_slice_to_dest(DestAddr::Rbp(base_disp));
            }
            Some(VarLoc::Reg(r)) => {
                let skip_mask = *ty != Type::U8 || self.expr_guaranteed_u8(value, ctx);
                self.compile_expr(value, ctx)?;
                if !skip_mask {
                    self.emit_mask_u8_rax();
                }
                self.emit_mov_reg_rax(r);
            }
            Some(VarLoc::Scalar(disp)) => {
                let skip_mask = *ty != Type::U8 || self.expr_guaranteed_u8(value, ctx);
                self.compile_expr(value, ctx)?;
                if !skip_mask {
                    self.emit_mask_u8_rax();
                }
                self.emit_store_rbp(disp, RAX, 8);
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
        let slot = ctx
            .arm_slots
            .get(&arm_key)
            .cloned()
            .ok_or_else(|| format!("codegen (pe64): missing match arm binding slot for '{}'", bname))?;
        match &bty {
            Type::U8 => {
                self.emit_load_reg_disp(RCX, RAX, 8, 1);
                if let VarLoc::Scalar(disp) = slot {
                    self.emit_store_rbp(disp, RCX, 8);
                }
            }
            Type::Slice(_) => {
                self.emit_load_reg_disp(RCX, RAX, 8, 8);
                self.emit_load_reg_disp(RDX, RAX, 16, 8);
                if let VarLoc::LocalSlice(disp) = slot {
                    self.emit_store_rbp(disp, RCX, 8);
                    self.emit_store_rbp(disp + 8, RDX, 8);
                }
            }
            ty if self.layouts.is_aggregate_type(ty) => {
                let sz = self.layouts.type_size(ty)?;
                self.emit(&[0x48, 0x83, 0xc0, 0x08]); // add rax, 8
                match slot {
                    VarLoc::LocalStruct(disp) | VarLoc::LocalArray(disp) => {
                        self.emit_memcpy_from_rax(DestAddr::Rbp(disp), sz);
                    }
                    _ => {}
                }
            }
            _ => {
                self.emit_load_reg_disp(RCX, RAX, 8, 8);
                if let VarLoc::Scalar(disp) = slot {
                    self.emit_store_rbp(disp, RCX, 8);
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
                    format!("codegen (pe64): unknown variant {}::{}", enum_name, variant)
                })?;
            self.emit_mov_rax_imm64(tag);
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
                self.emit(&[0x50]); // save scrutinee on stack [rsp]
                let saved_vars = ctx.vars.clone();
                let saved_var_types = ctx.var_types.clone();
                let mut end_jumps = Vec::new();
                for arm in arms {
                    ctx.vars = saved_vars.clone();
                    ctx.var_types = saved_var_types.clone();
                    if let Some(ref pat) = arm.pattern {
                        self.emit_match_pattern_tag(pat, ctx)?;
                        if is_payload_scrutinee {
                            self.emit(&[0x48, 0x8b, 0x0c, 0x24]); // mov rcx, [rsp]
                            self.emit(&[0x48, 0x3b, 0x01]); // cmp rax, [rcx]
                        } else {
                            self.emit(&[0x48, 0x3b, 0x04, 0x24]); // cmp rax, [rsp]
                        }
                        let jne_next = self.emit_jnz_placeholder();
                        if is_payload_scrutinee {
                            self.emit(&[0x58]); // pop rax (scrutinee_addr)
                        } else {
                            self.emit(&[0x48, 0x83, 0xc4, 0x08]); // pop saved scrutinee before arm body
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
                        end_jumps.push(self.emit_jmp_placeholder());
                        let next_off = self.code.len();
                        self.patch_rel32(jne_next, next_off);
                    } else {
                        self.emit(&[0x48, 0x83, 0xc4, 0x08]); // pop saved scrutinee
                        self.compile_let_match_arm_body(
                            name,
                            &eff_ty,
                            target_loc.clone(),
                            &arm.body,
                            ctx,
                        )?;
                        end_jumps.push(self.emit_jmp_placeholder());
                    }
                }
                ctx.vars = saved_vars;
                ctx.var_types = saved_var_types;
                if let Some(loc) = target_loc {
                    ctx.vars.insert(name.clone(), loc);
                }
                ctx.var_types.insert(name.clone(), eff_ty.clone());
                // Fallthrough if no wildcard matched: pop saved scrutinee
                self.emit(&[0x48, 0x83, 0xc4, 0x08]);
                let end_off = self.code.len();
                for j in end_jumps {
                    self.patch_rel32(j, end_off);
                }
            }
            StmtKind::Assign { name, value } => {
                let var_ty = ctx.var_types.get(name).cloned();
                if matches!(var_ty, Some(Type::Slice(_))) {
                    if let Some(VarLoc::LocalSlice(disp)) = ctx.vars.get(name).cloned() {
                        self.compile_slice_expr(value, ctx)?;
                        self.emit_store_slice_to_dest(DestAddr::Rbp(disp));
                        return Ok(());
                    }
                }
                if let Some(ref ty) = var_ty {
                    if self.layouts.is_aggregate_type(ty) {
                        let dest = self.var_dest_addr(name, ctx)?;
                        let key = stmt as *const Stmt as usize;
                        let tmp_disp = *ctx.temp_slots.get(&key).ok_or_else(|| {
                            format!(
                                "codegen (pe64): missing temp slot for aggregate assign '{}'",
                                name
                            )
                        })?;
                        self.emit_init_at_dest(DestAddr::Rbp(tmp_disp), ty, value, ctx)?;
                        self.emit_lea_rbp(RAX, tmp_disp);
                        let sz = self.layouts.type_size(ty)?;
                        self.emit_memcpy_from_rax(dest, sz);
                        return Ok(());
                    }
                }
                let is_u8 = var_ty == Some(Type::U8);
                if !is_u8 {
                    if let Some(VarLoc::Reg(r)) = ctx.vars.get(name).cloned() {
                        if let ExprKind::BinOp(BinOp::Add, l, rhs) = &value.kind {
                            if let (ExprKind::Var(lv), ExprKind::Int(imm)) = (&l.kind, &rhs.kind) {
                                if lv == name && *imm >= i32::MIN as i64 && *imm <= i32::MAX as i64
                                {
                                    if *imm == 1 {
                                        self.emit(&[
                                            rex(true, false, false, r.ext),
                                            0xff,
                                            0xc0 | r.code,
                                        ]);
                                    } else {
                                        self.emit(&[
                                            rex(true, false, false, r.ext),
                                            0x81,
                                            0xc0 | r.code,
                                        ]);
                                        self.emit_i32(*imm as i32);
                                    }
                                    return Ok(());
                                }
                            }
                            if let (ExprKind::Var(lv), ExprKind::Var(rv)) = (&l.kind, &rhs.kind) {
                                if lv == name {
                                    if let Some(VarLoc::Reg(rr)) = ctx.vars.get(rv).cloned() {
                                        self.emit(&[
                                            rex(true, r.ext, false, rr.ext),
                                            0x03,
                                            0xc0 | (r.code << 3) | rr.code,
                                        ]);
                                        return Ok(());
                                    }
                                }
                            }
                        }
                    }
                }
                let skip_mask = !is_u8 || self.expr_guaranteed_u8(value, ctx);
                self.compile_expr(value, ctx)?;
                if !skip_mask {
                    self.emit_mask_u8_rax();
                }
                self.emit_store_var(name, ctx);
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
                    .ok_or_else(|| format!("codegen (pe64): '{}' is not a struct", target))?;
                let (total_off, final_ty) = self.layouts.resolve_field_chain(&base_ty, fields)?;
                let base_addr = self.var_dest_addr(target, ctx)?;
                if self.layouts.is_aggregate_type(&final_ty) {
                    let key = stmt as *const Stmt as usize;
                    let tmp_disp = *ctx.temp_slots.get(&key).ok_or_else(|| {
                        format!(
                            "codegen (pe64): missing temp slot for aggregate field assign '{}'",
                            target
                        )
                    })?;
                    self.emit_init_at_dest(DestAddr::Rbp(tmp_disp), &final_ty, value, ctx)?;
                    self.emit_lea_rbp(RAX, tmp_disp);
                    let sz = self.layouts.type_size(&final_ty)?;
                    self.emit_memcpy_from_rax(base_addr.offset(total_off), sz);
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
                    self.emit(&[0x50]);
                    self.compile_expr(value, ctx)?;
                    self.emit(&[0x59]); // rcx = idx
                    self.emit_load_var_into(array, RDX, ctx)?;
                    self.emit(&[0x88, 0x04, 0x0a]); // mov byte [rdx + rcx], al
                } else if self.layouts.is_scalar8_type(&elem_ty) {
                    self.compile_expr(index, ctx)?;
                    self.emit(&[0x50]);
                    self.compile_expr(value, ctx)?;
                    self.emit(&[0x59]); // rcx = idx
                    self.emit_load_var_into(array, RDX, ctx)?;
                    self.emit(&[0x48, 0x89, 0x04, 0xca]); // mov [rdx + rcx*8], rax
                } else if matches!(elem_ty, Type::Slice(_)) {
                    self.compile_expr(index, ctx)?;
                    self.emit(&[0x48, 0xc1, 0xe0, 0x04]); // shl rax, 4
                    self.emit(&[0x50]);
                    self.compile_slice_expr(value, ctx)?;
                    self.emit(&[0x59]); // pop rcx (byte offset)
                    self.emit_push_reg(RDX);
                    self.emit_load_var_into(array, RDX, ctx)?;
                    self.emit(&[0x48, 0x01, 0xd1]); // add rcx, rdx
                    self.emit_pop_reg(RDX);
                    self.emit_store_reg_disp(RCX, 0, RAX, 8);
                    self.emit_store_reg_disp(RCX, 8, RDX, 8);
                } else {
                    let esize = self.layouts.type_size(&elem_ty)?;
                    self.compile_expr(index, ctx)?;
                    self.emit_scale_rax(esize);
                    self.emit(&[0x50]);
                    self.compile_expr(value, ctx)?;
                    self.emit(&[0x59]); // pop rcx (byte offset)
                    self.emit_push_reg(RSI);
                    self.emit_push_reg(RDI);
                    self.emit_mov_reg_reg(RSI, RAX);
                    self.emit_load_var_into(array, RDI, ctx)?;
                    self.emit(&[0x48, 0x01, 0xcf]); // add rdi, rcx
                    self.emit_mov_reg_imm64(RCX, esize as i64);
                    self.emit(&[0xfc, 0xf3, 0xa4]); // cld; rep movsb
                    self.emit_pop_reg(RDI);
                    self.emit_pop_reg(RSI);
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
                let mut false_patches = Vec::new();
                self.emit_jumps_if_false(cond, ctx, &mut false_patches)?;
                for s in then_body {
                    self.compile_stmt(s, ctx)?;
                }
                ctx.vars = saved_vars.clone();
                ctx.var_types = saved_var_types.clone();
                if else_body.is_empty() {
                    let end_off = self.code.len();
                    for p in false_patches {
                        self.patch_rel32(p, end_off);
                    }
                } else {
                    let jmp_end = self.emit_jmp_placeholder();
                    let else_off = self.code.len();
                    for p in false_patches {
                        self.patch_rel32(p, else_off);
                    }
                    for s in else_body {
                        self.compile_stmt(s, ctx)?;
                    }
                    ctx.vars = saved_vars;
                    ctx.var_types = saved_var_types;
                    let end_off = self.code.len();
                    self.patch_rel32(jmp_end, end_off);
                }
            }
            StmtKind::Match { scrutinee, arms } => {
                let is_payload_scrutinee = matches!(
                    self.infer_expr_type(scrutinee, ctx),
                    Some(Type::Enum(ref ename)) if self.layouts.is_payload_enum(ename)
                );
                self.compile_expr(scrutinee, ctx)?;
                self.emit(&[0x50]); // save scrutinee on stack [rsp]
                let saved_vars = ctx.vars.clone();
                let saved_var_types = ctx.var_types.clone();
                let mut end_jumps = Vec::new();
                for arm in arms {
                    ctx.vars = saved_vars.clone();
                    ctx.var_types = saved_var_types.clone();
                    if let Some(ref pat) = arm.pattern {
                        self.emit_match_pattern_tag(pat, ctx)?;
                        if is_payload_scrutinee {
                            self.emit(&[0x48, 0x8b, 0x0c, 0x24]); // mov rcx, [rsp]
                            self.emit(&[0x48, 0x3b, 0x01]); // cmp rax, [rcx]
                        } else {
                            self.emit(&[0x48, 0x3b, 0x04, 0x24]); // cmp rax, [rsp]
                        }
                        let jne_next = self.emit_jnz_placeholder();
                        if is_payload_scrutinee {
                            self.emit(&[0x58]); // pop rax (scrutinee_addr)
                        } else {
                            self.emit(&[0x48, 0x83, 0xc4, 0x08]); // pop saved scrutinee before arm body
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
                        end_jumps.push(self.emit_jmp_placeholder());
                        let next_off = self.code.len();
                        self.patch_rel32(jne_next, next_off);
                    } else {
                        self.emit(&[0x48, 0x83, 0xc4, 0x08]); // pop saved scrutinee
                        for s in &arm.body {
                            self.compile_stmt(s, ctx)?;
                        }
                        end_jumps.push(self.emit_jmp_placeholder());
                    }
                }
                ctx.vars = saved_vars;
                ctx.var_types = saved_var_types;
                // Fallthrough if no wildcard matched: pop saved scrutinee
                self.emit(&[0x48, 0x83, 0xc4, 0x08]);
                let end_off = self.code.len();
                for j in end_jumps {
                    self.patch_rel32(j, end_off);
                }
            }
            StmtKind::While { cond, body, .. } => {
                let loop_start = self.code.len();
                let mut exit_patches = Vec::new();
                self.emit_jumps_if_false(cond, ctx, &mut exit_patches)?;
                ctx.break_patches.push(Vec::new());
                let saved_vars = ctx.vars.clone();
                let saved_var_types = ctx.var_types.clone();
                for s in body {
                    self.compile_stmt(s, ctx)?;
                }
                ctx.vars = saved_vars;
                ctx.var_types = saved_var_types;
                let jmp_back = self.emit_jmp_placeholder();
                self.patch_rel32(jmp_back, loop_start);
                let exit_off = self.code.len();
                for p in exit_patches {
                    self.patch_rel32(p, exit_off);
                }
                if let Some(breaks) = ctx.break_patches.pop() {
                    for b in breaks {
                        self.patch_rel32(b, exit_off);
                    }
                }
            }
            StmtKind::Break => {
                let jmp = self.emit_jmp_placeholder();
                if let Some(top) = ctx.break_patches.last_mut() {
                    top.push(jmp);
                }
            }
            StmtKind::Return(e) => {
                if self.layouts.is_aggregate_type(&ctx.ret_ty) {
                    let ret_ty = ctx.ret_ty.clone();
                    let sret_dest = self.var_dest_addr("__word_sret", ctx)?;
                    self.emit_init_at_dest(sret_dest, &ret_ty, e, ctx)?;
                    self.emit_load_var_into("__word_sret", RAX, ctx)?;
                } else if matches!(ctx.ret_ty, Type::Slice(_)) {
                    self.compile_slice_expr(e, ctx)?;
                } else {
                    let skip_mask = ctx.ret_ty != Type::U8 || self.expr_guaranteed_u8(e, ctx);
                    self.compile_expr(e, ctx)?;
                    if !skip_mask {
                        self.emit_mask_u8_rax();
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

    fn try_eval_simple_into(&mut self, e: &Expr, dst: Reg, ctx: &FnCtx) -> bool {
        if let Some(cv) = self.try_eval_const(e, ctx) {
            self.emit_mov_reg_imm64(dst, cv);
            return true;
        }
        match &e.kind {
            ExprKind::Var(name) => self.emit_load_var_into(name, dst, ctx).is_ok(),
            _ => false,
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
            .ok_or_else(|| format!("codegen (pe64): unresolved function '{}'", callee))?;

        let has_slice_arg = param_types.iter().any(|t| matches!(t, Type::Slice(_)));
        let sret_slot = if sret_dest.is_some() { 1 } else { 0 };
        let total_slots: usize = sret_slot
            + if param_types.len() == args.len() {
                param_types
                    .iter()
                    .map(|t| if matches!(t, Type::Slice(_)) { 2 } else { 1 })
                    .sum::<usize>()
            } else {
                args.len()
            };

        let n_abi = ABI_ARG_REGS.len(); // 4: RCX, RDX, R8, R9

        if !has_slice_arg && sret_dest.is_none() {
            let extra_args = args.len().saturating_sub(n_abi);
            let pad_align = extra_args % 2 == 1;
            if pad_align {
                self.emit(&[0x48, 0x83, 0xec, 0x08]);
            }
            for idx in (n_abi..args.len()).rev() {
                self.compile_expr(&args[idx], ctx)?;
                self.emit(&[0x50]);
            }
            let reg_count = args.len().min(n_abi);
            let reg_simple = args[..reg_count].iter().all(|a| match &a.kind {
                ExprKind::Var(_) | ExprKind::Int(_) | ExprKind::Bool(_) => true,
                ExprKind::EnumVariant {
                    enum_name, payload, ..
                } => payload.is_none() && !self.layouts.is_payload_enum(enum_name),
                _ => false,
            });
            if reg_simple {
                for (idx, a) in args[..reg_count].iter().enumerate() {
                    self.try_eval_simple_into(a, ABI_ARG_REGS[idx], ctx);
                }
            } else {
                for a in &args[..reg_count] {
                    self.compile_expr(a, ctx)?;
                    self.emit(&[0x50]);
                }
                for idx in (0..reg_count).rev() {
                    self.emit_pop_reg(ABI_ARG_REGS[idx]);
                }
            }
            self.emit_call_placeholder(callee);
            let cleanup_bytes = ((extra_args + if pad_align { 1 } else { 0 }) * 8) as u32;
            if cleanup_bytes > 0 {
                self.emit(&[0x48, 0x81, 0xc4]);
                self.emit_u32(cleanup_bytes);
            }
            return Ok(());
        }

        // General path supporting optional sret (slot 0) + Slice<T> (2-word fat pointer) args
        if total_slots <= n_abi {
            if let Some(dest) = sret_dest {
                self.emit_lea_dest(RAX, dest);
                self.emit(&[0x50]);
            }
            for (i, a) in args.iter().enumerate() {
                if matches!(param_types.get(i), Some(Type::Slice(_))) {
                    self.compile_slice_expr(a, ctx)?;
                    self.emit(&[0x50, 0x52]); // push rax (ptr); push rdx (len)
                } else {
                    self.compile_expr(a, ctx)?;
                    self.emit(&[0x50]);
                }
            }
            for idx in (0..total_slots).rev() {
                self.emit_pop_reg(ABI_ARG_REGS[idx]);
            }
            self.emit_call_placeholder(callee);
        } else {
            let alloc_slots = (total_slots + 1) & !1;
            let alloc_bytes = (alloc_slots * 8) as u32;
            self.emit(&[0x48, 0x81, 0xec]); // sub rsp, alloc_bytes
            self.emit_u32(alloc_bytes);

            let mut slot: i32 = 0;
            if let Some(dest) = sret_dest {
                self.emit_lea_dest(RAX, dest);
                self.emit(&[0x48, 0x89, 0x84, 0x24]);
                self.emit_i32(0);
                slot = 1;
            }
            for (i, a) in args.iter().enumerate() {
                if matches!(param_types.get(i), Some(Type::Slice(_))) {
                    self.compile_slice_expr(a, ctx)?;
                    self.emit(&[0x48, 0x89, 0x84, 0x24]); // mov [rsp + slot*8], rax
                    self.emit_i32(slot * 8);
                    self.emit(&[0x48, 0x89, 0x94, 0x24]); // mov [rsp + (slot+1)*8], rdx
                    self.emit_i32((slot + 1) * 8);
                    slot += 2;
                } else {
                    self.compile_expr(a, ctx)?;
                    self.emit(&[0x48, 0x89, 0x84, 0x24]); // mov [rsp + slot*8], rax
                    self.emit_i32(slot * 8);
                    slot += 1;
                }
            }
            for &reg in &ABI_ARG_REGS {
                self.emit_pop_reg(reg);
            }
            self.emit_call_placeholder(callee);
            let remaining = alloc_bytes - (n_abi as u32 * 8);
            if remaining > 0 {
                self.emit(&[0x48, 0x81, 0xc4]);
                self.emit_u32(remaining);
            }
        }
        Ok(())
    }

    fn compile_expr(&mut self, expr: &Expr, ctx: &mut FnCtx) -> Result<(), String> {
        if let Some(cv) = self.try_eval_const(expr, ctx) {
            self.emit_mov_rax_imm64(cv);
            return Ok(());
        }
        match &expr.kind {
            ExprKind::Int(n) => self.emit_mov_rax_imm64(*n),
            ExprKind::Bool(b) => self.emit_mov_rax_imm64(if *b { 1 } else { 0 }),
            ExprKind::Str(s) => {
                let off = self.intern_string(s);
                self.emit_lea_str(RAX, off);
            }
            ExprKind::Unit | ExprKind::NewResource { .. } => self.emit(&[0x31, 0xc0]),
            ExprKind::EnumVariant {
                enum_name,
                variant,
                ..
            } => {
                if self.layouts.is_payload_enum(enum_name) {
                    let key = expr as *const Expr as usize;
                    let disp = *ctx.temp_slots.get(&key).ok_or_else(|| {
                        format!(
                            "codegen (pe64): missing temp slot for payload enum {}::{}",
                            enum_name, variant
                        )
                    })?;
                    self.emit_init_at_dest(
                        DestAddr::Rbp(disp),
                        &Type::Enum(enum_name.clone()),
                        expr,
                        ctx,
                    )?;
                    self.emit_lea_rbp(RAX, disp);
                } else {
                    let tag = self
                        .enums
                        .get(enum_name)
                        .and_then(|m| m.get(variant))
                        .copied()
                        .ok_or_else(|| {
                            format!("codegen (pe64): unknown variant {}::{}", enum_name, variant)
                        })?;
                    self.emit_mov_rax_imm64(tag);
                }
            }
            ExprKind::Var(name) => self.emit_load_var_into(name, RAX, ctx)?,
            ExprKind::FieldAccess(_, _) => {
                let (root, fields) = flatten_field_access(expr);
                let root_ty = self.infer_expr_type(root, ctx).ok_or_else(|| {
                    "codegen (pe64): cannot infer type of field access base".to_string()
                })?;

                // Fast path: `s.len` or `s.ptr` on any Slice expression
                if matches!(root_ty, Type::Slice(_)) && fields.len() == 1 {
                    match fields[0].as_str() {
                        "len" => {
                            if let ExprKind::Var(vname) = &root.kind {
                                if let Some(VarLoc::LocalSlice(disp)) = ctx.vars.get(vname) {
                                    self.emit_load_rbp(RAX, *disp + 8, 8);
                                    return Ok(());
                                }
                            }
                            self.compile_slice_expr(root, ctx)?;
                            self.emit_mov_reg_reg(RAX, RDX);
                            return Ok(());
                        }
                        "ptr" => {
                            if let ExprKind::Var(vname) = &root.kind {
                                if let Some(VarLoc::LocalSlice(disp)) = ctx.vars.get(vname) {
                                    self.emit_load_rbp(RAX, *disp, 8);
                                    return Ok(());
                                }
                            }
                            self.compile_slice_expr(root, ctx)?;
                            return Ok(());
                        }
                        other => {
                            return Err(format!("codegen (pe64): Slice has no field '{}'", other));
                        }
                    }
                }

                let (total_off, final_ty) = self.layouts.resolve_field_chain(&root_ty, &fields)?;
                if let ExprKind::Var(vname) = &root.kind {
                    let base = self.var_dest_addr(vname, ctx)?;
                    let target = base.offset(total_off);
                    if final_ty == Type::U8 {
                        self.emit_load_from_dest(RAX, target, 1);
                    } else if self.layouts.is_aggregate_type(&final_ty) {
                        self.emit_lea_dest(RAX, target);
                    } else if matches!(final_ty, Type::Slice(_)) {
                        self.emit_load_slice_from_dest(target);
                    } else {
                        self.emit_load_from_dest(RAX, target, 8);
                    }
                    return Ok(());
                }

                if let ExprKind::Index(arr, idx) = &root.kind {
                    let arr_ty = self.infer_expr_type(arr, ctx).ok_or_else(|| {
                        "codegen (pe64): cannot infer array type for indexed field access"
                            .to_string()
                    })?;
                    let elem_size = self.layouts.type_size(&root_ty)?;
                    self.compile_expr(idx, ctx)?;
                    self.emit_scale_rax(elem_size);
                    self.emit(&[0x50]);
                    self.emit_base_ptr_of_indexable(arr, &arr_ty, ctx)?;
                    self.emit(&[0x59, 0x48, 0x01, 0xc1]); // pop rcx; add rcx, rax
                    if final_ty == Type::U8 {
                        self.emit_load_reg_disp(RAX, RCX, total_off, 1);
                    } else if self.layouts.is_aggregate_type(&final_ty) {
                        self.emit_lea_reg_disp(RAX, RCX, total_off);
                    } else if matches!(final_ty, Type::Slice(_)) {
                        self.emit_load_reg_disp(RAX, RCX, total_off, 8);
                        self.emit_load_reg_disp(RDX, RCX, total_off + 8, 8);
                    } else {
                        self.emit_load_reg_disp(RAX, RCX, total_off, 8);
                    }
                    return Ok(());
                }

                self.compile_expr(root, ctx)?;
                self.emit_mov_reg_reg(RCX, RAX);
                if final_ty == Type::U8 {
                    self.emit_load_reg_disp(RAX, RCX, total_off, 1);
                } else if self.layouts.is_aggregate_type(&final_ty) {
                    self.emit_lea_reg_disp(RAX, RCX, total_off);
                } else if matches!(final_ty, Type::Slice(_)) {
                    self.emit_load_reg_disp(RAX, RCX, total_off, 8);
                    self.emit_load_reg_disp(RDX, RCX, total_off + 8, 8);
                } else {
                    self.emit_load_reg_disp(RAX, RCX, total_off, 8);
                }
            }
            ExprKind::UnOp(UnOp::Neg, inner) => {
                self.compile_expr(inner, ctx)?;
                self.emit(&[0x48, 0xf7, 0xd8]); // neg rax
            }
            ExprKind::UnOp(UnOp::Not, inner) => {
                self.compile_expr(inner, ctx)?;
                self.emit(&[0x48, 0x85, 0xc0, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0]);
            }
            ExprKind::BinOp(BinOp::And, l, r) => {
                self.compile_expr(l, ctx)?;
                self.emit(&[0x48, 0x85, 0xc0]);
                let jz = self.emit_jz_placeholder();
                self.compile_expr(r, ctx)?;
                self.emit(&[0x48, 0x85, 0xc0, 0x0f, 0x95, 0xc0, 0x48, 0x0f, 0xb6, 0xc0]);
                let end = self.code.len();
                self.patch_rel32(jz, end);
            }
            ExprKind::BinOp(BinOp::Or, l, r) => {
                self.compile_expr(l, ctx)?;
                self.emit(&[0x48, 0x85, 0xc0]);
                let jnz = self.emit_jnz_placeholder();
                self.compile_expr(r, ctx)?;
                self.emit(&[0x48, 0x85, 0xc0, 0x0f, 0x95, 0xc0, 0x48, 0x0f, 0xb6, 0xc0]);
                let jmp_end = self.emit_jmp_placeholder();
                let true_off = self.code.len();
                self.patch_rel32(jnz, true_off);
                self.emit_mov_rax_imm64(1);
                let end = self.code.len();
                self.patch_rel32(jmp_end, end);
            }
            ExprKind::BinOp(op, l, r) => {
                if let Some(imm) = self.try_eval_const(r, ctx) {
                    if self.try_compile_binop_imm(*op, l, imm, ctx)? {
                        return Ok(());
                    }
                }
                if let ExprKind::Var(rv) = &r.kind {
                    if let Some(VarLoc::Reg(rr)) = ctx.vars.get(rv).cloned() {
                        if self.try_compile_binop_reg(*op, l, rr, ctx)? {
                            return Ok(());
                        }
                    }
                    if let Some(VarLoc::Scalar(disp)) = ctx.vars.get(rv).cloned() {
                        if self.try_compile_binop_mem(*op, l, disp, ctx)? {
                            return Ok(());
                        }
                    }
                }

                self.compile_expr(l, ctx)?;
                self.emit(&[0x50]);
                self.compile_expr(r, ctx)?;
                self.emit(&[0x59]); // pop rcx (left)
                match op {
                    BinOp::Add => self.emit(&[0x48, 0x01, 0xc8]),
                    BinOp::Sub => self.emit(&[0x48, 0x29, 0xc1, 0x48, 0x89, 0xc8]),
                    BinOp::Mul => self.emit(&[0x48, 0x0f, 0xaf, 0xc1]),
                    BinOp::BitAnd => self.emit(&[0x48, 0x21, 0xc8]),
                    BinOp::BitOr => self.emit(&[0x48, 0x09, 0xc8]),
                    BinOp::BitXor => self.emit(&[0x48, 0x31, 0xc8]),
                    BinOp::Shl => self.emit(&[0x48, 0x91, 0x48, 0xd3, 0xe0]),
                    BinOp::Shr => self.emit(&[0x48, 0x91, 0x48, 0xd3, 0xe8]),
                    BinOp::Div => self.emit(&[0x48, 0x91, 0x48, 0x99, 0x48, 0xf7, 0xf9]),
                    BinOp::Mod => {
                        self.emit(&[0x48, 0x91, 0x48, 0x99, 0x48, 0xf7, 0xf9, 0x48, 0x89, 0xd0])
                    }
                    BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                        self.emit(&[
                            0x48,
                            0x39,
                            0xc1,
                            0x0f,
                            cmp_setcc(*op),
                            0xc0,
                            0x48,
                            0x0f,
                            0xb6,
                            0xc0,
                        ]);
                    }
                    BinOp::And | BinOp::Or => unreachable!(),
                }
            }
            ExprKind::Index(arr, idx) => {
                let arr_ty = self.infer_expr_type(arr, ctx);
                let elem_ty = match &arr_ty {
                    Some(Type::Array(e, _)) | Some(Type::Slice(e)) => (**e).clone(),
                    _ => Type::I64,
                };
                if elem_ty == Type::U8 {
                    self.compile_expr(idx, ctx)?;
                    if let ExprKind::Var(aname) = &arr.kind {
                        match ctx.vars.get(aname).cloned() {
                            Some(VarLoc::Reg(r)) if r.code != 5 => {
                                self.emit(&[
                                    rex(true, false, false, r.ext),
                                    0x0f,
                                    0xb6,
                                    0x04,
                                    r.code,
                                ]);
                            }
                            _ => {
                                self.emit_load_var_into(aname, RCX, ctx)?;
                                self.emit(&[0x48, 0x0f, 0xb6, 0x04, 0x01]);
                            }
                        }
                    } else {
                        self.emit(&[0x50]);
                        let ty = arr_ty.unwrap_or(Type::Slice(Box::new(Type::U8)));
                        self.emit_base_ptr_of_indexable(arr, &ty, ctx)?;
                        self.emit(&[0x59, 0x48, 0x0f, 0xb6, 0x04, 0x08]);
                    }
                } else if self.layouts.is_scalar8_type(&elem_ty) {
                    self.compile_expr(idx, ctx)?;
                    if let ExprKind::Var(aname) = &arr.kind {
                        match ctx.vars.get(aname).cloned() {
                            Some(VarLoc::Reg(r)) if r.code != 5 => {
                                self.emit(&[
                                    rex(true, false, false, r.ext),
                                    0x8b,
                                    0x04,
                                    0xc0 | r.code,
                                ]);
                            }
                            _ => {
                                self.emit_load_var_into(aname, RCX, ctx)?;
                                self.emit(&[0x48, 0x8b, 0x04, 0xc1]);
                            }
                        }
                    } else {
                        self.emit(&[0x50]);
                        let ty = arr_ty.unwrap_or(Type::Slice(Box::new(Type::I64)));
                        self.emit_base_ptr_of_indexable(arr, &ty, ctx)?;
                        self.emit(&[0x59, 0x48, 0x8b, 0x04, 0xc8]);
                    }
                } else {
                    let esize = self.layouts.type_size(&elem_ty)?;
                    self.compile_expr(idx, ctx)?;
                    self.emit_scale_rax(esize);
                    self.emit(&[0x50]);
                    let ty = arr_ty.unwrap_or(Type::Array(Box::new(elem_ty), 0));
                    self.emit_base_ptr_of_indexable(arr, &ty, ctx)?;
                    self.emit(&[0x59, 0x48, 0x01, 0xc8]);
                }
            }
            ExprKind::Call { callee, args } => {
                if let Some(kind) = is_forbidden_pe64_builtin(callee) {
                    return Err(format!(
                        "codegen (pe64): {} '{}' is not supported on Windows PE32+ target",
                        kind, callee
                    ));
                }

                // Slice builtins
                if callee == "slice.len" && args.len() == 1 {
                    if let Some(s) = self.resolve_str_literal(&args[0], ctx) {
                        self.emit_mov_rax_imm64(s.len() as i64);
                        return Ok(());
                    }
                    if let ExprKind::Var(vname) = &args[0].kind {
                        if let Some(VarLoc::LocalSlice(disp)) = ctx.vars.get(vname) {
                            self.emit_load_rbp(RAX, *disp + 8, 8);
                            return Ok(());
                        }
                    }
                    self.compile_slice_expr(&args[0], ctx)?;
                    self.emit_mov_reg_reg(RAX, RDX);
                    return Ok(());
                }
                if callee == "slice.ptr" && args.len() == 1 {
                    self.compile_slice_expr(&args[0], ctx)?;
                    return Ok(());
                }
                if callee == "slice.load_u8" && args.len() == 2 {
                    self.compile_slice_expr(&args[0], ctx)?;
                    if self.try_eval_simple_into(&args[1], RCX, ctx) {
                        self.emit(&[0x48, 0x0f, 0xb6, 0x04, 0x08]);
                        return Ok(());
                    }
                    self.emit(&[0x50]);
                    self.compile_expr(&args[1], ctx)?;
                    self.emit(&[0x59, 0x48, 0x0f, 0xb6, 0x04, 0x01]);
                    return Ok(());
                }
                if callee == "slice.store_u8" && args.len() == 3 {
                    self.compile_slice_expr(&args[0], ctx)?;
                    self.emit(&[0x50]);
                    self.compile_expr(&args[1], ctx)?;
                    self.emit(&[0x50]);
                    self.compile_expr(&args[2], ctx)?;
                    self.emit(&[0x59, 0x5a, 0x88, 0x04, 0x0a]);
                    return Ok(());
                }
                if callee == "slice.load_i64" && args.len() == 2 {
                    self.compile_slice_expr(&args[0], ctx)?;
                    if self.try_eval_simple_into(&args[1], RCX, ctx) {
                        self.emit(&[0x48, 0x8b, 0x04, 0xc8]);
                        return Ok(());
                    }
                    self.emit(&[0x50]);
                    self.compile_expr(&args[1], ctx)?;
                    self.emit(&[0x59, 0x48, 0x8b, 0x04, 0xc1]);
                    return Ok(());
                }
                if callee == "slice.store_i64" && args.len() == 3 {
                    self.compile_slice_expr(&args[0], ctx)?;
                    self.emit(&[0x50]);
                    self.compile_expr(&args[1], ctx)?;
                    self.emit(&[0x50]);
                    self.compile_expr(&args[2], ctx)?;
                    self.emit(&[0x59, 0x5a, 0x48, 0x89, 0x04, 0xca]);
                    return Ok(());
                }
                if matches!(
                    callee.as_str(),
                    "slice.from_buf" | "slice.from_array" | "slice.from_str" | "slice.sub"
                ) {
                    self.compile_slice_expr(expr, ctx)?;
                    return Ok(());
                }

                // Pure math intrinsics
                if matches!(
                    callee.as_str(),
                    "wrapping_add" | "wrapping_sub" | "wrapping_mul"
                ) && args.len() == 2
                {
                    self.compile_expr(&args[0], ctx)?;
                    if self.try_eval_simple_into(&args[1], RCX, ctx) {
                        match callee.as_str() {
                            "wrapping_add" => self.emit(&[0x48, 0x01, 0xc8]),
                            "wrapping_sub" => self.emit(&[0x48, 0x29, 0xc8]),
                            _ => self.emit(&[0x48, 0x0f, 0xaf, 0xc1]),
                        }
                        return Ok(());
                    }
                    self.emit(&[0x50]);
                    self.compile_expr(&args[1], ctx)?;
                    self.emit(&[0x48, 0x89, 0xc1, 0x58]);
                    match callee.as_str() {
                        "wrapping_add" => self.emit(&[0x48, 0x01, 0xc8]),
                        "wrapping_sub" => self.emit(&[0x48, 0x29, 0xc8]),
                        _ => self.emit(&[0x48, 0x0f, 0xaf, 0xc1]),
                    }
                    return Ok(());
                }
                if (callee == "min" || callee == "max" || callee == "sat_sub") && args.len() == 2 {
                    self.compile_expr(&args[0], ctx)?;
                    if self.try_eval_simple_into(&args[1], RCX, ctx) {
                        if callee == "min" {
                            self.emit(&[0x48, 0x39, 0xc8, 0x48, 0x0f, 0x4f, 0xc1]);
                        } else if callee == "max" {
                            self.emit(&[0x48, 0x39, 0xc8, 0x48, 0x0f, 0x4c, 0xc1]);
                        } else {
                            // sub rax, rcx; mov ecx, 0 (preserves RFLAGS!); cmovl rax, rcx
                            self.emit(&[
                                0x48, 0x29, 0xc8, 0xb9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x0f, 0x4c,
                                0xc1,
                            ]);
                        }
                        return Ok(());
                    }
                    self.emit(&[0x50]);
                    self.compile_expr(&args[1], ctx)?;
                    self.emit(&[0x59]);
                    if callee == "min" {
                        self.emit(&[0x48, 0x39, 0xc1, 0x48, 0x0f, 0x4c, 0xc1]);
                    } else if callee == "max" {
                        self.emit(&[0x48, 0x39, 0xc1, 0x48, 0x0f, 0x4f, 0xc1]);
                    } else {
                        // sub rcx, rax; mov eax, 0 (preserves RFLAGS!); cmovge rax, rcx
                        self.emit(&[
                            0x48, 0x29, 0xc1, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x0f, 0x4d, 0xc1,
                        ]);
                    }
                    return Ok(());
                }

                // String builtins
                if callee == "str.ptr" && args.len() == 1 {
                    if let Some(s) = self.resolve_str_literal(&args[0], ctx).map(|s| s.to_string())
                    {
                        let off = self.intern_string(&s);
                        self.emit_lea_str(RAX, off);
                        return Ok(());
                    }
                    self.compile_expr(&args[0], ctx)?;
                    return Ok(());
                }
                if callee == "str.len" && args.len() == 1 {
                    if let Some(s) = self.resolve_str_literal(&args[0], ctx) {
                        self.emit_mov_rax_imm64(s.len() as i64);
                        return Ok(());
                    }
                    return Err(
                        "codegen (pe64): str.len expects a string literal or const string"
                            .to_string(),
                    );
                }

                // Win64 I/O builtins (GetStdHandle + WriteFile via __word_win_write)
                if (callee == "io.println" || callee == "io.print" || callee == "io.print_i64")
                    && args.len() == 1
                {
                    self.compile_expr(&args[0], ctx)?;
                    self.emit_mov_reg_reg(RCX, RAX);
                    let nl = if callee == "io.println" { 1 } else { 0 };
                    self.emit_mov_reg_imm64(RDX, nl);
                    self.emit_call_placeholder("__word_print_i64");
                    return Ok(());
                }
                if callee == "io.write_str" && args.len() == 1 {
                    if let Some(s) = self.resolve_str_literal(&args[0], ctx).map(|s| s.to_string())
                    {
                        let off = self.intern_string(&s);
                        self.emit_mov_reg_imm64(RCX, 1); // stdout
                        self.emit_lea_str(RDX, off);
                        self.emit_mov_reg_imm64(R8, s.len() as i64);
                        self.emit_call_placeholder("__word_win_write");
                        return Ok(());
                    }
                    return Err(
                        "codegen (pe64): 1-arg io.write_str expects a string literal or const string (or use 2-arg io.write_str(ptr, len))"
                            .to_string(),
                    );
                }
                if callee == "io.write_str" && args.len() == 2 {
                    self.compile_expr(&args[0], ctx)?;
                    self.emit(&[0x50]); // push ptr
                    self.compile_expr(&args[1], ctx)?;
                    self.emit_mov_reg_reg(R8, RAX); // len
                    self.emit_pop_reg(RDX); // ptr
                    self.emit_mov_reg_imm64(RCX, 1); // stdout
                    self.emit_call_placeholder("__word_win_write");
                    return Ok(());
                }
                if callee == "io.write_slice" && args.len() == 2 {
                    self.compile_expr(&args[0], ctx)?;
                    self.emit(&[0x50]); // push fd
                    self.compile_slice_expr(&args[1], ctx)?;
                    // rax = ptr, rdx = len
                    self.emit_mov_reg_reg(R8, RDX); // len
                    self.emit_mov_reg_reg(RDX, RAX); // ptr
                    self.emit_pop_reg(RCX); // fd
                    self.emit_call_placeholder("__word_win_write");
                    return Ok(());
                }
                if callee == "io.write" && args.len() == 3 {
                    self.compile_expr(&args[0], ctx)?;
                    self.emit(&[0x50]); // push fd
                    self.compile_expr(&args[1], ctx)?;
                    self.emit(&[0x50]); // push ptr
                    self.compile_expr(&args[2], ctx)?;
                    self.emit_mov_reg_reg(R8, RAX); // len
                    self.emit_pop_reg(RDX); // ptr
                    self.emit_pop_reg(RCX); // fd
                    self.emit_call_placeholder("__word_win_write");
                    return Ok(());
                }

                // Win64 clock builtin (QueryPerformanceCounter)
                if callee == "clock.now_ns" && args.is_empty() {
                    self.emit_call_placeholder("__word_win_qpc");
                    return Ok(());
                }

                // Win64 memory allocation & direct memory ops
                if callee == "mem.alloc" && args.len() == 1 {
                    self.compile_expr(&args[0], ctx)?;
                    self.emit_mov_reg_reg(RCX, RAX);
                    self.emit_call_placeholder("__word_win_alloc");
                    return Ok(());
                }
                if callee == "mem.free" && args.len() == 2 {
                    self.compile_expr(&args[0], ctx)?;
                    self.emit(&[0x50]); // push ptr
                    self.compile_expr(&args[1], ctx)?; // evaluate len for side effects
                    self.emit_pop_reg(RCX); // ptr
                    self.emit_call_placeholder("__word_win_free");
                    return Ok(());
                }
                if callee == "mem.load_u8" && args.len() == 2 {
                    self.compile_expr(&args[0], ctx)?;
                    if self.try_eval_simple_into(&args[1], RCX, ctx) {
                        self.emit(&[0x48, 0x0f, 0xb6, 0x04, 0x08]);
                        return Ok(());
                    }
                    self.emit(&[0x50]);
                    self.compile_expr(&args[1], ctx)?;
                    self.emit(&[0x59, 0x48, 0x0f, 0xb6, 0x04, 0x01]);
                    return Ok(());
                }
                if callee == "mem.store_u8" && args.len() == 3 {
                    self.compile_expr(&args[0], ctx)?;
                    self.emit(&[0x50]);
                    self.compile_expr(&args[1], ctx)?;
                    self.emit(&[0x50]);
                    self.compile_expr(&args[2], ctx)?;
                    self.emit(&[0x59, 0x5a, 0x88, 0x04, 0x0a]);
                    return Ok(());
                }
                if (callee == "mem.load_u64" || callee == "mem.load_i64") && args.len() == 2 {
                    self.compile_expr(&args[0], ctx)?;
                    if self.try_eval_simple_into(&args[1], RCX, ctx) {
                        self.emit(&[0x48, 0x8b, 0x04, 0x08]);
                        return Ok(());
                    }
                    self.emit(&[0x50]);
                    self.compile_expr(&args[1], ctx)?;
                    self.emit(&[0x59, 0x48, 0x8b, 0x04, 0x01]);
                    return Ok(());
                }
                if (callee == "mem.store_u64" || callee == "mem.store_i64") && args.len() == 3 {
                    self.compile_expr(&args[0], ctx)?;
                    self.emit(&[0x50]);
                    self.compile_expr(&args[1], ctx)?;
                    self.emit(&[0x50]);
                    self.compile_expr(&args[2], ctx)?;
                    self.emit(&[0x59, 0x5a, 0x48, 0x89, 0x04, 0x0a]);
                    return Ok(());
                }

                // Reject unsupported builtin namespaces cleanly
                if (callee.starts_with("io.")
                    || callee.starts_with("mem.")
                    || callee.starts_with("clock.")
                    || callee.starts_with("slice.")
                    || callee.starts_with("str."))
                    && !self.fn_map.contains_key(callee)
                {
                    return Err(format!(
                        "codegen (pe64): unsupported builtin '{}' with {} argument(s)",
                        callee,
                        args.len()
                    ));
                }

                let callee_has_sret = self
                    .fn_map
                    .get(callee)
                    .is_some_and(|f| self.layouts.is_aggregate_type(&f.ret_ty));
                if callee_has_sret {
                    let key = expr as *const Expr as usize;
                    let disp = *ctx.temp_slots.get(&key).ok_or_else(|| {
                        format!("codegen (pe64): missing sret temp slot for call '{}'", callee)
                    })?;
                    self.compile_user_call_with_sret(callee, args, Some(DestAddr::Rbp(disp)), ctx)?;
                } else {
                    self.compile_user_call(callee, args, ctx)?;
                }
            }
            ExprKind::ArrayRepeatConst(_, name) => {
                return Err(format!(
                    "codegen (pe64): unresolved ArrayRepeatConst length constant '{}'",
                    name
                ));
            }
            ExprKind::StructLit { name, .. } => {
                let key = expr as *const Expr as usize;
                let disp = *ctx.temp_slots.get(&key).ok_or_else(|| {
                    format!("codegen (pe64): missing temp slot for struct literal '{}'", name)
                })?;
                self.emit_init_at_dest(DestAddr::Rbp(disp), &Type::Struct(name.clone()), expr, ctx)?;
                self.emit_lea_rbp(RAX, disp);
            }
            ExprKind::ArrayLit(_) | ExprKind::ArrayRepeat(_, _) => {}
        }
        Ok(())
    }

    fn try_compile_binop_imm(
        &mut self,
        op: BinOp,
        l: &Expr,
        imm: i64,
        ctx: &mut FnCtx,
    ) -> Result<bool, String> {
        let fits32 = imm >= i32::MIN as i64 && imm <= i32::MAX as i64;
        match op {
            BinOp::Add if fits32 => {
                self.compile_expr(l, ctx)?;
                if imm != 0 {
                    self.emit(&[0x48, 0x05]);
                    self.emit_i32(imm as i32);
                }
                Ok(true)
            }
            BinOp::Sub if fits32 => {
                self.compile_expr(l, ctx)?;
                if imm != 0 {
                    self.emit(&[0x48, 0x2d]);
                    self.emit_i32(imm as i32);
                }
                Ok(true)
            }
            BinOp::Mul => {
                self.compile_expr(l, ctx)?;
                match imm {
                    0 => self.emit(&[0x31, 0xc0]),
                    1 => {}
                    2 => self.emit(&[0x48, 0x01, 0xc0]),
                    3 => self.emit(&[0x48, 0x8d, 0x04, 0x40]),
                    4 => self.emit(&[0x48, 0xc1, 0xe0, 2]),
                    8 => self.emit(&[0x48, 0xc1, 0xe0, 3]),
                    _ if fits32 => {
                        self.emit(&[0x48, 0x69, 0xc0]);
                        self.emit_i32(imm as i32);
                    }
                    _ => return Ok(false),
                }
                Ok(true)
            }
            BinOp::Div if imm == 2 || imm == 4 => {
                self.compile_expr(l, ctx)?;
                if imm == 2 {
                    self.emit(&[
                        0x48, 0x89, 0xc1, 0x48, 0xc1, 0xe9, 63, 0x48, 0x01, 0xc8, 0x48, 0xd1, 0xf8,
                    ]);
                } else {
                    self.emit(&[
                        0x48, 0x8d, 0x48, 0x03, 0x48, 0x85, 0xc0, 0x48, 0x0f, 0x48, 0xc1, 0x48,
                        0xc1, 0xf8, 2,
                    ]);
                }
                Ok(true)
            }
            BinOp::BitAnd if fits32 => {
                self.compile_expr(l, ctx)?;
                self.emit(&[0x48, 0x25]);
                self.emit_i32(imm as i32);
                Ok(true)
            }
            BinOp::BitOr if fits32 => {
                self.compile_expr(l, ctx)?;
                self.emit(&[0x48, 0x0d]);
                self.emit_i32(imm as i32);
                Ok(true)
            }
            BinOp::BitXor if fits32 => {
                self.compile_expr(l, ctx)?;
                self.emit(&[0x48, 0x35]);
                self.emit_i32(imm as i32);
                Ok(true)
            }
            BinOp::Shl if (0..64).contains(&imm) => {
                self.compile_expr(l, ctx)?;
                self.emit(&[0x48, 0xc1, 0xe0, imm as u8]);
                Ok(true)
            }
            BinOp::Shr if (0..64).contains(&imm) => {
                self.compile_expr(l, ctx)?;
                self.emit(&[0x48, 0xc1, 0xe8, imm as u8]);
                Ok(true)
            }
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge if fits32 => {
                self.compile_expr(l, ctx)?;
                self.emit(&[0x48, 0x3d]);
                self.emit_i32(imm as i32);
                self.emit(&[0x0f, cmp_setcc(op), 0xc0, 0x48, 0x0f, 0xb6, 0xc0]);
                Ok(true)
            }
            _ => Ok(false),
        }
    }

    fn try_compile_binop_reg(
        &mut self,
        op: BinOp,
        l: &Expr,
        rr: Reg,
        ctx: &mut FnCtx,
    ) -> Result<bool, String> {
        match op {
            BinOp::Add => {
                self.compile_expr(l, ctx)?;
                self.emit(&[rex(true, false, false, rr.ext), 0x03, 0xc0 | rr.code]);
                Ok(true)
            }
            BinOp::Sub => {
                self.compile_expr(l, ctx)?;
                self.emit(&[rex(true, false, false, rr.ext), 0x2b, 0xc0 | rr.code]);
                Ok(true)
            }
            BinOp::Mul => {
                self.compile_expr(l, ctx)?;
                self.emit(&[rex(true, false, false, rr.ext), 0x0f, 0xaf, 0xc0 | rr.code]);
                Ok(true)
            }
            BinOp::BitAnd => {
                self.compile_expr(l, ctx)?;
                self.emit(&[rex(true, false, false, rr.ext), 0x23, 0xc0 | rr.code]);
                Ok(true)
            }
            BinOp::BitOr => {
                self.compile_expr(l, ctx)?;
                self.emit(&[rex(true, false, false, rr.ext), 0x0b, 0xc0 | rr.code]);
                Ok(true)
            }
            BinOp::BitXor => {
                self.compile_expr(l, ctx)?;
                self.emit(&[rex(true, false, false, rr.ext), 0x33, 0xc0 | rr.code]);
                Ok(true)
            }
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                self.compile_expr(l, ctx)?;
                self.emit(&[rex(true, false, false, rr.ext), 0x3b, 0xc0 | rr.code]);
                self.emit(&[0x0f, cmp_setcc(op), 0xc0, 0x48, 0x0f, 0xb6, 0xc0]);
                Ok(true)
            }
            _ => Ok(false),
        }
    }

    fn try_compile_binop_mem(
        &mut self,
        op: BinOp,
        l: &Expr,
        disp: i32,
        ctx: &mut FnCtx,
    ) -> Result<bool, String> {
        match op {
            BinOp::Add => {
                self.compile_expr(l, ctx)?;
                self.emit(&[0x48, 0x03, 0x85]);
                self.emit_i32(disp);
                Ok(true)
            }
            BinOp::Sub => {
                self.compile_expr(l, ctx)?;
                self.emit(&[0x48, 0x2b, 0x85]);
                self.emit_i32(disp);
                Ok(true)
            }
            BinOp::Mul => {
                self.compile_expr(l, ctx)?;
                self.emit(&[0x48, 0x0f, 0xaf, 0x85]);
                self.emit_i32(disp);
                Ok(true)
            }
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                self.compile_expr(l, ctx)?;
                self.emit(&[0x48, 0x3b, 0x85]);
                self.emit_i32(disp);
                self.emit(&[0x0f, cmp_setcc(op), 0xc0, 0x48, 0x0f, 0xb6, 0xc0]);
                Ok(true)
            }
            _ => Ok(false),
        }
    }
}

fn emit_section_header(
    out: &mut Vec<u8>,
    name: [u8; 8],
    virtual_size: u32,
    virtual_address: u32,
    size_of_raw_data: u32,
    pointer_to_raw_data: u32,
    characteristics: u32,
) {
    out.extend_from_slice(&name);
    out.extend_from_slice(&virtual_size.to_le_bytes());
    out.extend_from_slice(&virtual_address.to_le_bytes());
    out.extend_from_slice(&size_of_raw_data.to_le_bytes());
    out.extend_from_slice(&pointer_to_raw_data.to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes()); // PointerToRelocations
    out.extend_from_slice(&0u32.to_le_bytes()); // PointerToLinenumbers
    out.extend_from_slice(&0u16.to_le_bytes()); // NumberOfRelocations
    out.extend_from_slice(&0u16.to_le_bytes()); // NumberOfLinenumbers
    out.extend_from_slice(&characteristics.to_le_bytes());
}

fn cmp_setcc(op: BinOp) -> u8 {
    match op {
        BinOp::Eq => 0x94,
        BinOp::Ne => 0x95,
        BinOp::Lt => 0x9c,
        BinOp::Le => 0x9e,
        BinOp::Gt => 0x9f,
        BinOp::Ge => 0x9d,
        _ => unreachable!(),
    }
}

fn collect_local_names(stmts: &[Stmt]) -> Vec<String> {
    let mut out = Vec::new();
    for s in stmts {
        match &s.kind {
            StmtKind::Let { name, .. } => {
                if !out.contains(name) {
                    out.push(name.clone());
                }
            }
            StmtKind::LetMatch { name, arms, .. } => {
                if !out.contains(name) {
                    out.push(name.clone());
                }
                for a in arms {
                    for n in collect_local_names(&a.body) {
                        if !out.contains(&n) {
                            out.push(n);
                        }
                    }
                }
            }
            StmtKind::If {
                then_body,
                else_body,
                ..
            } => {
                for n in collect_local_names(then_body) {
                    if !out.contains(&n) {
                        out.push(n);
                    }
                }
                for n in collect_local_names(else_body) {
                    if !out.contains(&n) {
                        out.push(n);
                    }
                }
            }
            StmtKind::Match { arms, .. } => {
                for a in arms {
                    for n in collect_local_names(&a.body) {
                        if !out.contains(&n) {
                            out.push(n);
                        }
                    }
                }
            }
            StmtKind::While { body, .. } => {
                for n in collect_local_names(body) {
                    if !out.contains(&n) {
                        out.push(n);
                    }
                }
            }
            _ => {}
        }
    }
    out
}

fn collect_loop_vars(stmts: &[Stmt], out: &mut Vec<String>) {
    for s in stmts {
        match &s.kind {
            StmtKind::While { cond, body, .. } => {
                collect_expr_vars(cond, out);
                collect_assigned_names(body, out);
            }
            StmtKind::If {
                then_body,
                else_body,
                ..
            } => {
                collect_loop_vars(then_body, out);
                collect_loop_vars(else_body, out);
            }
            StmtKind::Match { arms, .. } | StmtKind::LetMatch { arms, .. } => {
                for a in arms {
                    collect_loop_vars(&a.body, out);
                }
            }
            _ => {}
        }
    }
}

fn collect_expr_vars(e: &Expr, out: &mut Vec<String>) {
    match &e.kind {
        ExprKind::Var(n) => {
            if !out.contains(n) {
                out.push(n.clone());
            }
        }
        ExprKind::BinOp(_, l, r) => {
            collect_expr_vars(l, out);
            collect_expr_vars(r, out);
        }
        ExprKind::UnOp(_, x) | ExprKind::FieldAccess(x, _) => collect_expr_vars(x, out),
        _ => {}
    }
}

fn collect_assigned_names(stmts: &[Stmt], out: &mut Vec<String>) {
    for s in stmts {
        match &s.kind {
            StmtKind::Assign { name, .. } => {
                if !out.contains(name) {
                    out.push(name.clone());
                }
            }
            StmtKind::If {
                then_body,
                else_body,
                ..
            } => {
                collect_assigned_names(then_body, out);
                collect_assigned_names(else_body, out);
            }
            StmtKind::Match { arms, .. } | StmtKind::LetMatch { arms, .. } => {
                for a in arms {
                    collect_assigned_names(&a.body, out);
                }
            }
            StmtKind::While { body, .. } => collect_assigned_names(body, out),
            _ => {}
        }
    }
}

fn infer_fn_var_types(
    stmts: &[Stmt],
    fn_map: &BTreeMap<String, FnDecl>,
    out: &mut BTreeMap<String, Type>,
    layouts: &TypeLayouts,
    consts: &ConstEnv,
) {
    for s in stmts {
        match &s.kind {
            StmtKind::Let {
                name, ty, value, ..
            } => {
                let eff = infer_effective_let_type(ty, value, fn_map, out, layouts, consts);
                out.insert(name.clone(), eff);
            }
            StmtKind::LetMatch {
                name, ty, arms, ..
            } => {
                let eff = infer_effective_let_match_type(ty, arms, fn_map, out, layouts, consts);
                out.insert(name.clone(), eff);
                for a in arms {
                    let prev = resolve_match_arm_binding_type(a, layouts)
                        .map(|(bn, bt)| (bn.clone(), out.insert(bn, bt)));
                    infer_fn_var_types(&a.body, fn_map, out, layouts, consts);
                    if let Some((bn, old)) = prev {
                        match old {
                            Some(t) => {
                                out.insert(bn, t);
                            }
                            None => {
                                out.remove(&bn);
                            }
                        }
                    }
                }
            }
            StmtKind::If {
                then_body,
                else_body,
                ..
            } => {
                infer_fn_var_types(then_body, fn_map, out, layouts, consts);
                infer_fn_var_types(else_body, fn_map, out, layouts, consts);
            }
            StmtKind::Match { arms, .. } => {
                for a in arms {
                    let prev = resolve_match_arm_binding_type(a, layouts)
                        .map(|(bn, bt)| (bn.clone(), out.insert(bn, bt)));
                    infer_fn_var_types(&a.body, fn_map, out, layouts, consts);
                    if let Some((bn, old)) = prev {
                        match old {
                            Some(t) => {
                                out.insert(bn, t);
                            }
                            None => {
                                out.remove(&bn);
                            }
                        }
                    }
                }
            }
            StmtKind::While { body, .. } => infer_fn_var_types(body, fn_map, out, layouts, consts),
            _ => {}
        }
    }
}

fn stmts_have_calls_or_arrays_or_div(
    stmts: &[Stmt],
    layouts: &TypeLayouts,
    consts: &ConstEnv,
) -> bool {
    for s in stmts {
        match &s.kind {
            StmtKind::Let { ty, value, .. } => {
                if layouts.is_aggregate_type(ty)
                    || matches!(ty, Type::Slice(_))
                    || expr_has_calls_or_div(value, layouts, consts)
                {
                    return true;
                }
            }
            StmtKind::Assign { value, .. } => {
                if expr_has_calls_or_div(value, layouts, consts) {
                    return true;
                }
            }
            StmtKind::IndexAssign { .. }
            | StmtKind::FieldAssign { .. }
            | StmtKind::Match { .. }
            | StmtKind::LetMatch { .. } => return true,
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                if expr_has_calls_or_div(cond, layouts, consts)
                    || stmts_have_calls_or_arrays_or_div(then_body, layouts, consts)
                    || stmts_have_calls_or_arrays_or_div(else_body, layouts, consts)
                {
                    return true;
                }
            }
            StmtKind::While { cond, body, .. } => {
                if expr_has_calls_or_div(cond, layouts, consts)
                    || stmts_have_calls_or_arrays_or_div(body, layouts, consts)
                {
                    return true;
                }
            }
            StmtKind::Return(e) | StmtKind::Expr(e) => {
                if expr_has_calls_or_div(e, layouts, consts) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

fn expr_has_calls_or_div(e: &Expr, layouts: &TypeLayouts, consts: &ConstEnv) -> bool {
    match &e.kind {
        ExprKind::Call { callee, args } => {
            if !matches!(
                callee.as_str(),
                "min" | "max" | "sat_sub" | "wrapping_add" | "wrapping_sub" | "wrapping_mul"
            ) {
                return true;
            }
            args.iter().any(|a| expr_has_calls_or_div(a, layouts, consts))
        }
        ExprKind::BinOp(op, l, r) => {
            matches!(op, BinOp::Div | BinOp::Mod)
                || expr_has_calls_or_div(l, layouts, consts)
                || expr_has_calls_or_div(r, layouts, consts)
        }
        ExprKind::UnOp(_, x) | ExprKind::FieldAccess(x, _) => {
            expr_has_calls_or_div(x, layouts, consts)
        }
        ExprKind::Str(_)
        | ExprKind::Index(_, _)
        | ExprKind::ArrayLit(_)
        | ExprKind::ArrayRepeat(_, _)
        | ExprKind::ArrayRepeatConst(_, _)
        | ExprKind::StructLit { .. } => true,
        ExprKind::Var(name) => consts.get_str(name).is_some(),
        ExprKind::EnumVariant {
            enum_name, payload, ..
        } => {
            layouts.is_payload_enum(enum_name)
                || payload
                    .as_ref()
                    .is_some_and(|p| expr_has_calls_or_div(p, layouts, consts))
        }
        _ => false,
    }
}

fn prealloc_expr(
    e: &Expr,
    ctx: &mut FnCtx,
    fn_map: &BTreeMap<String, FnDecl>,
    layouts: &TypeLayouts,
) -> Result<(), String> {
    match &e.kind {
        ExprKind::BinOp(_, l, r) => {
            prealloc_expr(l, ctx, fn_map, layouts)?;
            prealloc_expr(r, ctx, fn_map, layouts)?;
        }
        ExprKind::UnOp(_, x)
        | ExprKind::FieldAccess(x, _)
        | ExprKind::ArrayRepeat(x, _)
        | ExprKind::ArrayRepeatConst(x, _) => prealloc_expr(x, ctx, fn_map, layouts)?,
        ExprKind::Index(a, i) => {
            prealloc_expr(a, ctx, fn_map, layouts)?;
            prealloc_expr(i, ctx, fn_map, layouts)?;
        }
        ExprKind::ArrayLit(xs) => {
            for x in xs {
                prealloc_expr(x, ctx, fn_map, layouts)?;
            }
        }
        ExprKind::StructLit { name, fields } => {
            let key = e as *const Expr as usize;
            if !ctx.temp_slots.contains_key(&key) {
                let sz = layouts.type_size(&Type::Struct(name.clone()))?;
                let disp = ctx.alloc_raw_local_bytes(sz)?;
                ctx.temp_slots.insert(key, disp);
            }
            for (_, v) in fields {
                prealloc_expr(v, ctx, fn_map, layouts)?;
            }
            if let Some(decl) = layouts.struct_decls.get(name) {
                for d in decl.defaults.iter().flatten() {
                    prealloc_expr(d, ctx, fn_map, layouts)?;
                }
            }
        }
        ExprKind::EnumVariant {
            enum_name, payload, ..
        } => {
            if layouts.is_payload_enum(enum_name) {
                let key = e as *const Expr as usize;
                if !ctx.temp_slots.contains_key(&key) {
                    let sz = layouts.type_size(&Type::Enum(enum_name.clone()))?;
                    let disp = ctx.alloc_raw_local_bytes(sz)?;
                    ctx.temp_slots.insert(key, disp);
                }
            }
            if let Some(p) = payload {
                prealloc_expr(p, ctx, fn_map, layouts)?;
            }
        }
        ExprKind::Call { callee, args } => {
            if let Some(target_fn) = fn_map.get(callee) {
                if layouts.is_aggregate_type(&target_fn.ret_ty) {
                    let key = e as *const Expr as usize;
                    if !ctx.temp_slots.contains_key(&key) {
                        let sz = layouts.type_size(&target_fn.ret_ty)?;
                        let disp = ctx.alloc_raw_local_bytes(sz)?;
                        ctx.temp_slots.insert(key, disp);
                    }
                }
            }
            for a in args {
                prealloc_expr(a, ctx, fn_map, layouts)?;
            }
        }
        _ => {}
    }
    Ok(())
}

fn prealloc_let_slot(
    stmt_key: usize,
    name: &str,
    eff_ty: &Type,
    ctx: &mut FnCtx,
    layouts: &TypeLayouts,
) -> Result<(), String> {
    let is_shadowing = ctx.var_types.contains_key(name);
    let is_scalar = !layouts.is_aggregate_type(eff_ty) && !matches!(eff_ty, Type::Slice(_));
    let loc = if !is_shadowing {
        match ctx.vars.get(name).cloned() {
            None => match eff_ty {
                Type::Array(_, _) => {
                    let sz = layouts.type_size(eff_ty)?;
                    VarLoc::LocalArray(ctx.alloc_local_array_bytes(name, sz)?)
                }
                t if layouts.is_aggregate_type(t) => {
                    let sz = layouts.type_size(t)?;
                    VarLoc::LocalStruct(ctx.alloc_local_struct_bytes(name, sz)?)
                }
                Type::Slice(_) => VarLoc::LocalSlice(ctx.alloc_local_slice(name)),
                _ => ctx.alloc_callee_reg_or_stack(name),
            },
            Some(existing)
                if is_scalar
                    && (matches!(existing, VarLoc::Reg(_))
                        || matches!(existing, VarLoc::Scalar(d) if d < 0)) =>
            {
                existing
            }
            Some(_) => match eff_ty {
                Type::Array(_, _) => {
                    let sz = layouts.type_size(eff_ty)?;
                    VarLoc::LocalArray(ctx.alloc_raw_local_bytes(sz)?)
                }
                t if layouts.is_aggregate_type(t) => {
                    let sz = layouts.type_size(t)?;
                    VarLoc::LocalStruct(ctx.alloc_raw_local_bytes(sz)?)
                }
                Type::Slice(_) => VarLoc::LocalSlice(ctx.alloc_raw_local_slice()),
                _ => ctx.alloc_raw_stack_scalar(),
            },
        }
    } else {
        match eff_ty {
            Type::Array(_, _) => {
                let sz = layouts.type_size(eff_ty)?;
                VarLoc::LocalArray(ctx.alloc_raw_local_bytes(sz)?)
            }
            t if layouts.is_aggregate_type(t) => {
                let sz = layouts.type_size(t)?;
                VarLoc::LocalStruct(ctx.alloc_raw_local_bytes(sz)?)
            }
            Type::Slice(_) => VarLoc::LocalSlice(ctx.alloc_raw_local_slice()),
            _ => ctx.alloc_raw_stack_scalar(),
        }
    };
    ctx.let_slots.insert(stmt_key, loc);
    Ok(())
}

fn prealloc_match_arms(
    arms: &[MatchArm],
    ctx: &mut FnCtx,
    fn_map: &BTreeMap<String, FnDecl>,
    layouts: &TypeLayouts,
    consts: &ConstEnv,
) -> Result<(), String> {
    let saved_var_types = ctx.var_types.clone();
    for a in arms {
        ctx.var_types = saved_var_types.clone();
        if let Some(ref p) = a.pattern {
            if !matches!(p.kind, ExprKind::EnumVariant { .. }) {
                prealloc_expr(p, ctx, fn_map, layouts)?;
            }
        }
        if let Some((bname, bty)) = resolve_match_arm_binding_type(a, layouts) {
            let arm_key = a as *const MatchArm as usize;
            let slot = match &bty {
                Type::Array(_, _) => {
                    let sz = layouts.type_size(&bty)?;
                    VarLoc::LocalArray(ctx.alloc_raw_local_bytes(sz)?)
                }
                ty if layouts.is_aggregate_type(ty) => {
                    let sz = layouts.type_size(ty)?;
                    VarLoc::LocalStruct(ctx.alloc_raw_local_bytes(sz)?)
                }
                Type::Slice(_) => VarLoc::LocalSlice(ctx.alloc_raw_local_slice()),
                _ => ctx.alloc_raw_stack_scalar(),
            };
            ctx.arm_slots.insert(arm_key, slot);
            ctx.var_types.insert(bname, bty);
        }
        prealloc_stmts(&a.body, ctx, fn_map, layouts, consts)?;
    }
    ctx.var_types = saved_var_types;
    Ok(())
}

fn prealloc_stmts(
    stmts: &[Stmt],
    ctx: &mut FnCtx,
    fn_map: &BTreeMap<String, FnDecl>,
    layouts: &TypeLayouts,
    consts: &ConstEnv,
) -> Result<(), String> {
    for s in stmts {
        match &s.kind {
            StmtKind::Let {
                name, ty, value, ..
            } => {
                let eff_ty = infer_effective_let_type(
                    ty,
                    value,
                    fn_map,
                    &ctx.var_types,
                    layouts,
                    consts,
                );
                prealloc_expr(value, ctx, fn_map, layouts)?;
                let stmt_key = s as *const Stmt as usize;
                prealloc_let_slot(stmt_key, name, &eff_ty, ctx, layouts)?;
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
                    fn_map,
                    &ctx.var_types,
                    layouts,
                    consts,
                );
                prealloc_expr(scrutinee, ctx, fn_map, layouts)?;
                prealloc_match_arms(arms, ctx, fn_map, layouts, consts)?;
                let stmt_key = s as *const Stmt as usize;
                prealloc_let_slot(stmt_key, name, &eff_ty, ctx, layouts)?;
                ctx.var_types.insert(name.clone(), eff_ty);
            }
            StmtKind::Assign { name, value } => {
                if let Some(ty) = ctx.var_types.get(name).cloned() {
                    if layouts.is_aggregate_type(&ty) {
                        let key = s as *const Stmt as usize;
                        if !ctx.temp_slots.contains_key(&key) {
                            let sz = layouts.type_size(&ty)?;
                            let disp = ctx.alloc_raw_local_bytes(sz)?;
                            ctx.temp_slots.insert(key, disp);
                        }
                    }
                }
                prealloc_expr(value, ctx, fn_map, layouts)?;
            }
            StmtKind::FieldAssign {
                target,
                fields,
                value,
            } => {
                if let Some(base_ty) = ctx.var_types.get(target).cloned() {
                    if let Ok((_, final_ty)) = layouts.resolve_field_chain(&base_ty, fields) {
                        if layouts.is_aggregate_type(&final_ty) {
                            let key = s as *const Stmt as usize;
                            if !ctx.temp_slots.contains_key(&key) {
                                let sz = layouts.type_size(&final_ty)?;
                                let disp = ctx.alloc_raw_local_bytes(sz)?;
                                ctx.temp_slots.insert(key, disp);
                            }
                        }
                    }
                }
                prealloc_expr(value, ctx, fn_map, layouts)?;
            }
            StmtKind::IndexAssign { index, value, .. } => {
                prealloc_expr(index, ctx, fn_map, layouts)?;
                prealloc_expr(value, ctx, fn_map, layouts)?;
            }
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                prealloc_expr(cond, ctx, fn_map, layouts)?;
                let saved_var_types = ctx.var_types.clone();
                prealloc_stmts(then_body, ctx, fn_map, layouts, consts)?;
                ctx.var_types = saved_var_types.clone();
                prealloc_stmts(else_body, ctx, fn_map, layouts, consts)?;
                ctx.var_types = saved_var_types;
            }
            StmtKind::Match { scrutinee, arms } => {
                prealloc_expr(scrutinee, ctx, fn_map, layouts)?;
                prealloc_match_arms(arms, ctx, fn_map, layouts, consts)?;
            }
            StmtKind::While { cond, body, .. } => {
                prealloc_expr(cond, ctx, fn_map, layouts)?;
                let saved_var_types = ctx.var_types.clone();
                prealloc_stmts(body, ctx, fn_map, layouts, consts)?;
                ctx.var_types = saved_var_types;
            }
            StmtKind::Return(e) | StmtKind::Expr(e) => {
                prealloc_expr(e, ctx, fn_map, layouts)?;
            }
            _ => {}
        }
    }
    Ok(())
}

fn collect_reachable_fns<'a>(program: &'a Program, layouts: &TypeLayouts) -> Vec<&'a FnDecl> {
    let fn_map: BTreeMap<&str, &FnDecl> = program
        .functions
        .iter()
        .map(|f| (f.name.as_str(), f))
        .collect();
    let mut visited: BTreeSet<String> = BTreeSet::new();
    let mut worklist = vec!["main".to_string()];
    while let Some(name) = worklist.pop() {
        if !visited.insert(name.clone()) {
            continue;
        }
        if let Some(f) = fn_map.get(name.as_str()) {
            let mut callees = BTreeSet::new();
            collect_stmt_callees(&f.body, &mut callees, layouts);
            for c in callees {
                if fn_map.contains_key(c.as_str()) && !visited.contains(&c) {
                    worklist.push(c);
                }
            }
        }
    }
    program
        .functions
        .iter()
        .filter(|f| visited.contains(&f.name))
        .collect()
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

#[cfg(test)]
mod tests {
    use super::*;
    use std::process::Command;
    use std::sync::atomic::{AtomicU64, Ordering};
    use word_ast::lexer::tokenize;
    use word_ast::parser::Parser;

    static PE_TEST_COUNTER: AtomicU64 = AtomicU64::new(0);

    fn parse(src: &str) -> Program {
        let tokens = tokenize(src).expect("lex failed");
        let mut parser = Parser::new(tokens);
        parser.parse_program().expect("parse failed")
    }

    fn read_u16(buf: &[u8], off: usize) -> u16 {
        u16::from_le_bytes([buf[off], buf[off + 1]])
    }

    fn read_u32(buf: &[u8], off: usize) -> u32 {
        u32::from_le_bytes([buf[off], buf[off + 1], buf[off + 2], buf[off + 3]])
    }

    fn read_u64(buf: &[u8], off: usize) -> u64 {
        u64::from_le_bytes([
            buf[off],
            buf[off + 1],
            buf[off + 2],
            buf[off + 3],
            buf[off + 4],
            buf[off + 5],
            buf[off + 6],
            buf[off + 7],
        ])
    }

    fn read_cstr(buf: &[u8], off: usize) -> String {
        let end = buf[off..]
            .iter()
            .position(|&b| b == 0)
            .map(|p| off + p)
            .unwrap_or(buf.len());
        String::from_utf8_lossy(&buf[off..end]).into_owned()
    }

    /// Translates an RVA to a file offset using the PE32+ section table.
    fn rva_to_file_offset(pe: &[u8], rva: u32) -> Option<usize> {
        let pe_off = read_u32(pe, 0x3C) as usize;
        let num_sections = read_u16(pe, pe_off + 6) as usize;
        let opt_size = read_u16(pe, pe_off + 20) as usize;
        let sec_table = pe_off + 24 + opt_size;
        for i in 0..num_sections {
            let sh = sec_table + i * 40;
            let vsize = read_u32(pe, sh + 8);
            let vaddr = read_u32(pe, sh + 12);
            let raw_size = read_u32(pe, sh + 16);
            let raw_ptr = read_u32(pe, sh + 20);
            let span = vsize.max(raw_size);
            if rva >= vaddr && rva < vaddr + span {
                return Some((raw_ptr + (rva - vaddr)) as usize);
            }
        }
        None
    }

    /// Parses the PE32+ Import Table and returns `(dll_name, imported_function_names)`.
    fn parse_pe_imports(pe: &[u8]) -> Vec<(String, Vec<String>)> {
        let pe_off = read_u32(pe, 0x3C) as usize;
        let opt_off = pe_off + 24;
        // Data Directory #1 (Import Table) is at opt_off + 112 + 8 = opt_off + 120
        let imp_rva = read_u32(pe, opt_off + 120);
        let imp_size = read_u32(pe, opt_off + 124);
        if imp_rva == 0 || imp_size == 0 {
            return Vec::new();
        }
        let mut desc_off = rva_to_file_offset(pe, imp_rva).expect("valid import dir RVA");
        let mut result = Vec::new();
        loop {
            let orig_first_thunk = read_u32(pe, desc_off);
            let name_rva = read_u32(pe, desc_off + 12);
            let first_thunk = read_u32(pe, desc_off + 16);
            if orig_first_thunk == 0 && name_rva == 0 && first_thunk == 0 {
                break;
            }
            let dll_name = read_cstr(
                pe,
                rva_to_file_offset(pe, name_rva).expect("valid DLL name RVA"),
            );
            let mut thunk_off =
                rva_to_file_offset(pe, orig_first_thunk).expect("valid ILT RVA");
            let mut iat_off = rva_to_file_offset(pe, first_thunk).expect("valid IAT RVA");
            let mut funcs = Vec::new();
            loop {
                let ilt_entry = read_u64(pe, thunk_off);
                let iat_entry = read_u64(pe, iat_off);
                assert_eq!(ilt_entry, iat_entry, "ILT and initial IAT must match");
                if ilt_entry == 0 {
                    break;
                }
                let hn_off = rva_to_file_offset(pe, ilt_entry as u32).expect("valid Hint/Name RVA");
                let fn_name = read_cstr(pe, hn_off + 2);
                funcs.push(fn_name);
                thunk_off += 8;
                iat_off += 8;
            }
            result.push((dll_name, funcs));
            desc_off += 20;
        }
        result
    }

    /// Zero-dependency SHA-256 for verifying bit-identical deterministic rebuilds.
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
            h[0] = h[0].wrapping_add(a);
            h[1] = h[1].wrapping_add(b);
            h[2] = h[2].wrapping_add(c);
            h[3] = h[3].wrapping_add(d);
            h[4] = h[4].wrapping_add(e);
            h[5] = h[5].wrapping_add(f);
            h[6] = h[6].wrapping_add(g);
            h[7] = h[7].wrapping_add(hh);
        }
        let mut out = [0u8; 32];
        for (i, word) in h.iter().enumerate() {
            out[4 * i..4 * i + 4].copy_from_slice(&word.to_be_bytes());
        }
        out
    }

    #[test]
    fn test_minimal_ret42_pe32_plus_size_headers_wx_aslr_file_and_determinism() {
        let prog = parse("fn main() -> i64 { ret 42; }");
        let pe1 = compile_to_pe64_bytes(&prog).expect("compile_to_pe64_bytes failed");
        let pe2 = compile_to_pe64_bytes(&prog).expect("second compile failed");

        // 1. Exact size <= 1,536 bytes!
        assert!(
            pe1.len() <= 1536,
            "minimal ret 42 .exe must be <= 1,536 bytes, got {}",
            pe1.len()
        );
        assert_eq!(pe1.len(), 1536);

        // 2. 2-run SHA-256 bit-identical determinism
        assert_eq!(sha256(&pe1), sha256(&pe2));

        // 3. DOS Header & PE Signature
        assert_eq!(&pe1[0..2], b"MZ");
        let e_lfanew = read_u32(&pe1, 0x3C);
        assert_eq!(e_lfanew, 0x40);
        assert_eq!(&pe1[0x40..0x44], b"PE\0\0");

        // 4. COFF File Header
        assert_eq!(read_u16(&pe1, 0x44), 0x8664); // AMD64
        assert_eq!(read_u16(&pe1, 0x46), 2); // 2 sections (.text, .rdata; NO .bss)
        assert_eq!(read_u32(&pe1, 0x48), 0); // deterministic TimeDateStamp = 0
        assert_eq!(read_u16(&pe1, 0x54), 0x00F0); // SizeOfOptionalHeader = 240
        assert_eq!(read_u16(&pe1, 0x56), 0x0022); // EXECUTABLE_IMAGE | LARGE_ADDRESS_AWARE

        // 5. PE32+ Optional Header
        let opt = 0x58;
        assert_eq!(read_u16(&pe1, opt), 0x020B); // PE32+ magic
        assert_eq!(read_u32(&pe1, opt + 16), 0x1000); // AddressOfEntryPoint
        assert_eq!(read_u32(&pe1, opt + 20), 0x1000); // BaseOfCode
        assert_eq!(read_u32(&pe1, opt + 32), 0x1000); // SectionAlignment
        assert_eq!(read_u32(&pe1, opt + 36), 0x0200); // FileAlignment
        assert_eq!(read_u16(&pe1, opt + 40), 6); // MajorOperatingSystemVersion
        assert_eq!(read_u16(&pe1, opt + 48), 6); // MajorSubsystemVersion
        assert_eq!(read_u16(&pe1, opt + 68), 3); // Subsystem = WINDOWS_CUI
        assert_eq!(read_u16(&pe1, opt + 70), 0x8160); // W^X + ASLR DllCharacteristics
        assert_eq!(read_u32(&pe1, opt + 108), 16); // NumberOfRvaAndSizes

        // Data Directory #1 (Import Table) and #12 (IAT) populated
        let imp_rva = read_u32(&pe1, opt + 112 + 8);
        let imp_sz = read_u32(&pe1, opt + 112 + 12);
        assert_ne!(imp_rva, 0);
        assert_eq!(imp_sz, 40);
        let iat_rva = read_u32(&pe1, opt + 112 + 12 * 8);
        let iat_sz = read_u32(&pe1, opt + 112 + 12 * 8 + 4);
        assert_eq!(iat_rva, 0x2000);
        assert_eq!(iat_sz, 16); // ExitProcess + null terminator

        // 6. Section headers: strict W^X (.text non-writable, .rdata read-only)
        let sec0 = opt + 240;
        assert_eq!(&pe1[sec0..sec0 + 8], b".text\0\0\0");
        let text_chars = read_u32(&pe1, sec0 + 36);
        assert_eq!(text_chars, 0x6000_0020);
        assert_eq!(text_chars & 0x8000_0000, 0, ".text MUST NOT be writable (W^X)");

        let sec1 = sec0 + 40;
        assert_eq!(&pe1[sec1..sec1 + 8], b".rdata\0\0");
        let rdata_chars = read_u32(&pe1, sec1 + 36);
        assert_eq!(rdata_chars, 0x4000_0040);
        assert_eq!(rdata_chars & 0x2000_0000, 0, ".rdata MUST NOT be executable");

        // 7. Import Table contains ONLY KERNEL32.dll -> [ExitProcess]
        let imports = parse_pe_imports(&pe1);
        assert_eq!(
            imports,
            vec![("KERNEL32.dll".to_string(), vec!["ExitProcess".to_string()])]
        );

        // 8. Verify `/usr/bin/file` recognizes it as PE32+ console x86-64 for MS Windows
        let id = PE_TEST_COUNTER.fetch_add(1, Ordering::Relaxed);
        let tmp_path = format!(
            "/tmp/word_pe64_min_{}_{}.exe",
            std::process::id(),
            id
        );
        compile_to_pe64(&prog, &tmp_path).expect("compile_to_pe64 failed");
        let out = Command::new("/usr/bin/file")
            .arg(&tmp_path)
            .output()
            .expect("failed to run /usr/bin/file");
        let _ = fs::remove_file(&tmp_path);
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(
            stdout.contains("PE32+ executable (console) x86-64, for MS Windows"),
            "unexpected /usr/bin/file output: {}",
            stdout
        );
    }

    #[test]
    fn test_dce_omits_unused_imports_from_dead_functions() {
        let src = r#"
            fn dead_io_and_mem() -> i64 {
                io.write_str("never emitted");
                let p: i64 = mem.alloc(4096);
                let t: i64 = clock.now_ns();
                mem.free(p, 4096);
                ret t;
            }
            fn main() -> i64 {
                ret 7;
            }
        "#;
        let prog = parse(src);
        let pe = compile_to_pe64_bytes(&prog).expect("compile failed");
        let imports = parse_pe_imports(&pe);
        assert_eq!(
            imports,
            vec![("KERNEL32.dll".to_string(), vec!["ExitProcess".to_string()])],
            "dead functions must not drag in WriteFile/VirtualAlloc/QPC imports"
        );
        assert_eq!(pe.len(), 1536);
    }

    #[test]
    fn test_complex_program_and_conditional_imports() {
        let src = r#"
            const BASE: i64 = 10;
            const LIMIT: i64 = BASE * 2 + 5;
            const GREETING: Slice<u8> = "WORD PE32+ OK\n";

            enum Status {
                Ok = 200,
                Created = 201,
                Error = 500
            }

            struct Inner {
                val: i64 = 7,
                tag: u8 = 3
            }

            struct Outer {
                inner: Inner,
                code: Status = Status::Ok
            }

            fn sum_slice(s: Slice<u8>, extra: i64) -> i64 {
                let acc: i64 = extra;
                let i: i64 = 0;
                while i < s.len {
                    let b: u8 = slice.load_u8(s, i);
                    acc = acc + b;
                    i = i + 1;
                    if i == 100 {
                        break;
                    }
                }
                ret acc;
            }

            fn many_args(a: i64, b: i64, c: i64, s: Slice<u8>, d: i64) -> i64 {
                ret a + b + c + s.len + d;
            }

            fn fact(n: i64) -> i64 {
                if n <= 1 {
                    ret 1;
                }
                ret n * fact(n - 1);
            }

            fn main() -> i64 {
                let o: Outer = Outer { inner: Inner { val: LIMIT } };
                o.inner.val = o.inner.val + 1;
                let arr: [u8; 4] = [1, 2, 3, 4];
                let rep: [u8; 16] = [5; 16];
                let s1: Slice<u8> = slice.from_array(arr, 0, 4);
                let s2: Slice<u8> = slice.sub(s1, 1, 3);
                let s_str: Slice<u8> = slice.from_str(GREETING);

                io.write_str(GREETING);
                io.write_slice(1, s_str);
                io.write(1, str.ptr(GREETING), str.len(GREETING));
                io.print_i64(fact(5));

                let buf: i64 = mem.alloc(4096);
                mem.store_u8(buf, 0, rep[0]);
                let heap_slice: Slice<u8> = slice.from_buf(buf, 0, 1);
                let total: i64 = sum_slice(s2, o.inner.val)
                    + slice.load_u8(heap_slice, 0)
                    + many_args(1, 2, 3, s2, 4);
                mem.free(buf, 4096);

                let status_val: i64 = match o.code {
                    Status::Ok => 1,
                    Status::Created => 2,
                    _ => 0
                };
                let bits: i64 = ((total << 1) >> 1) ^ 0x0F;
                let ok: bool = (bits > 0) && (status_val == 1 || false);
                if ok {
                    ret total & 255;
                }
                ret 0;
            }
        "#;
        let prog = parse(src);
        let pe = compile_to_pe64_bytes(&prog).expect("complex program compile failed");
        let imports = parse_pe_imports(&pe);
        assert_eq!(
            imports,
            vec![(
                "KERNEL32.dll".to_string(),
                vec![
                    "ExitProcess".to_string(),
                    "GetStdHandle".to_string(),
                    "WriteFile".to_string(),
                    "VirtualAlloc".to_string(),
                    "VirtualFree".to_string(),
                ]
            )]
        );
        // QueryPerformanceCounter was NOT referenced, so it MUST NOT be imported!
        assert!(
            !imports[0].1.iter().any(|s| s == "QueryPerformanceCounter"),
            "QueryPerformanceCounter must only be imported when clock.now_ns is called"
        );

        // Verify bit-identical deterministic rebuild on complex program too
        let pe2 = compile_to_pe64_bytes(&prog).expect("second complex compile failed");
        assert_eq!(sha256(&pe), sha256(&pe2));

        // Verify /usr/bin/file and objdump parse the complex PE32+ cleanly
        let id = PE_TEST_COUNTER.fetch_add(1, Ordering::Relaxed);
        let tmp_path = format!(
            "/tmp/word_pe64_complex_{}_{}.exe",
            std::process::id(),
            id
        );
        compile_to_pe64(&prog, &tmp_path).expect("compile_to_pe64 failed");
        let out = Command::new("/usr/bin/file")
            .arg(&tmp_path)
            .output()
            .expect("failed to run /usr/bin/file");
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(
            stdout.contains("PE32+ executable (console) x86-64, for MS Windows"),
            "unexpected /usr/bin/file output: {}",
            stdout
        );
        let obj = Command::new("/usr/bin/objdump")
            .args(["-p", &tmp_path])
            .output()
            .expect("failed to run objdump");
        let _ = fs::remove_file(&tmp_path);
        let obj_stdout = String::from_utf8_lossy(&obj.stdout);
        assert!(
            obj.status.success(),
            "objdump -p failed: {}",
            String::from_utf8_lossy(&obj.stderr)
        );
        assert!(obj_stdout.contains("KERNEL32.dll"), "objdump missing KERNEL32.dll");
        assert!(obj_stdout.contains("ExitProcess"), "objdump missing ExitProcess");
        assert!(obj_stdout.contains("WriteFile"), "objdump missing WriteFile");
        assert!(obj_stdout.contains("VirtualAlloc"), "objdump missing VirtualAlloc");
        assert!(obj_stdout.contains("VirtualFree"), "objdump missing VirtualFree");
    }

    #[test]
    fn test_clock_import_conditional_and_linux_hw_fail_closed() {
        let clock_prog = parse("fn main() -> i64 { let t: i64 = clock.now_ns(); ret t & 255; }");
        let pe = compile_to_pe64_bytes(&clock_prog).expect("clock compile failed");
        let imports = parse_pe_imports(&pe);
        assert_eq!(
            imports,
            vec![(
                "KERNEL32.dll".to_string(),
                vec![
                    "ExitProcess".to_string(),
                    "QueryPerformanceCounter".to_string(),
                ]
            )]
        );

        // Linux-only os.* rejected fail-closed
        let os_prog = parse("fn main() -> i64 { ret os.argc(); }");
        let err = compile_to_pe64_bytes(&os_prog).unwrap_err();
        assert!(err.contains("os.argc"), "unexpected error: {}", err);

        // Bare-metal hw.* rejected fail-closed
        let hw_prog = parse("fn main() -> i64 { ret hw.rdtsc(); }");
        let err2 = compile_to_pe64_bytes(&hw_prog).unwrap_err();
        assert!(err2.contains("hw.rdtsc"), "unexpected error: {}", err2);

        // Missing main rejected fail-closed
        let no_main = parse("fn helper() -> i64 { ret 1; }");
        let err3 = compile_to_pe64_bytes(&no_main).unwrap_err();
        assert!(err3.contains("main"), "unexpected error: {}", err3);
    }

    #[test]
    fn test_sat_sub_preserves_rflags_and_alloc_only_omits_virtual_free() {
        // 1. Verify sat_sub emits mov ecx, 0 / mov eax, 0 (NOT xor ecx, ecx / xor eax, eax!)
        let sat_src = r#"
            fn f(x: i64, y: i64) -> i64 {
                let a: i64 = sat_sub(x, y);
                let b: i64 = sat_sub(x, y + 1);
                ret a + b;
            }
            fn main() -> i64 {
                ret f(3, 5);
            }
        "#;
        let sat_prog = parse(sat_src);
        let sat_pe = compile_to_pe64_bytes(&sat_prog).expect("sat_sub pe64 compile failed");
        // .text section starts at file offset 0x200 (512 bytes)
        let text = &sat_pe[0x200..0x400];

        let expected_simple = [
            0x48u8, 0x29, 0xc8, 0xb9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x0f, 0x4c, 0xc1,
        ];
        let expected_complex = [
            0x48u8, 0x29, 0xc1, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x0f, 0x4d, 0xc1,
        ];
        let forbidden_simple = [0x48u8, 0x29, 0xc8, 0x31, 0xc9];
        let forbidden_complex = [0x48u8, 0x29, 0xc1, 0x31, 0xc0];

        assert!(
            text.windows(expected_simple.len())
                .any(|w| w == expected_simple),
            "pe64 sat_sub (simple rhs) must emit `sub rax, rcx; mov ecx, 0; cmovl rax, rcx`"
        );
        assert!(
            text.windows(expected_complex.len())
                .any(|w| w == expected_complex),
            "pe64 sat_sub (complex rhs) must emit `sub rcx, rax; mov eax, 0; cmovge rax, rcx`"
        );
        assert!(
            !text
                .windows(forbidden_simple.len())
                .any(|w| w == forbidden_simple),
            "pe64 sat_sub must NOT emit `xor ecx, ecx` (clobbers RFLAGS!)"
        );
        assert!(
            !text
                .windows(forbidden_complex.len())
                .any(|w| w == forbidden_complex),
            "pe64 sat_sub must NOT emit `xor eax, eax` (clobbers RFLAGS!)"
        );

        // 2. Verify mem.alloc-only program imports VirtualAlloc WITHOUT VirtualFree
        let alloc_only_prog = parse("fn main() -> i64 { let p: i64 = mem.alloc(4096); ret p & 1; }");
        let alloc_pe = compile_to_pe64_bytes(&alloc_only_prog).expect("alloc-only compile failed");
        let imports = parse_pe_imports(&alloc_pe);
        assert_eq!(
            imports,
            vec![(
                "KERNEL32.dll".to_string(),
                vec!["ExitProcess".to_string(), "VirtualAlloc".to_string()]
            )],
            "mem.alloc without mem.free must NOT import VirtualFree"
        );
    }
}

