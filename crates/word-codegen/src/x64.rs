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

const EHDR_SIZE: u64 = 64;
const PHDR_SIZE: u64 = 56;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Reg {
    code: u8,
    ext: bool,
}

const RAX: Reg = Reg { code: 0, ext: false };
const RCX: Reg = Reg { code: 1, ext: false };
const RDX: Reg = Reg { code: 2, ext: false };
const RBX: Reg = Reg { code: 3, ext: false };
const RSI: Reg = Reg { code: 6, ext: false };
const RDI: Reg = Reg { code: 7, ext: false };
const R8: Reg = Reg { code: 0, ext: true };
const R9: Reg = Reg { code: 1, ext: true };
const R10: Reg = Reg { code: 2, ext: true };
const R11: Reg = Reg { code: 3, ext: true };
const R12: Reg = Reg { code: 4, ext: true };
const R13: Reg = Reg { code: 5, ext: true };
const R14: Reg = Reg { code: 6, ext: true };
const R15: Reg = Reg { code: 7, ext: true };

const CALLEE_SAVED_REGS: [Reg; 5] = [RBX, R12, R13, R14, R15];
const CALLER_SCRATCH_REGS: [Reg; 2] = [R10, R11];
const ABI_ARG_REGS: [Reg; 6] = [RDI, RSI, RDX, RCX, R8, R9];

fn rex(w: bool, r: bool, x: bool, b: bool) -> u8 {
    0x40 | ((w as u8) << 3) | ((r as u8) << 2) | ((x as u8) << 1) | (b as u8)
}

fn is_linux_only_builtin(callee: &str) -> bool {
    callee.starts_with("os.")
        || callee.starts_with("io.")
        || callee.starts_with("clock.")
        || callee.starts_with("fs.")
        || callee.starts_with("net.")
        || callee == "mem.alloc"
        || callee == "mem.free"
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

/// Direct zero-dependency optimizing x86-64 native code generator (WORD v2.0).
/// Targets:
/// - `--target=linux-x64`: Strict W^X Static PIE (`ET_DYN`, ASLR-ready, dynamic `.bss`, NX stack, DCE)
/// - `--target=baremetal-x64`: Position-independent freestanding flat x86-64 binary (0 OS assumptions)
pub struct CodegenX64 {
    code: Vec<u8>,
    rodata: Vec<u8>,
    string_offsets: BTreeMap<String, usize>,
    str_fixups: Vec<(usize, usize)>, // (disp32 offset in code, offset in rodata)
    bss_fixups: Vec<usize>,          // disp32 offsets in code referencing dynamic .bss
    fn_offsets: BTreeMap<String, usize>,
    call_fixups: Vec<(usize, String)>,
    fn_map: BTreeMap<String, FnDecl>,
    layouts: TypeLayouts,
    enums: BTreeMap<String, BTreeMap<String, i64>>,
    scalar_enums: BTreeMap<String, BTreeMap<String, i64>>,
    consts: ConstEnv,
    is_baremetal: bool,
}

#[derive(Debug, Clone)]
enum VarLoc {
    Const(i64),
    Reg(Reg),         // scalar value OR pointer (for ParamArray / ParamStruct!)
    Scalar(i32),      // [rbp + disp] (disp < 0 local, disp > 0 stack arg!)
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
    inline_ret_patches: Option<Vec<usize>>,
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
            inline_ret_patches: None,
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

impl CodegenX64 {
    fn create(program: &Program, is_baremetal: bool) -> Result<Self, String> {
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
            code: Vec::with_capacity(8192),
            rodata: Vec::with_capacity(1024),
            string_offsets: BTreeMap::new(),
            str_fixups: Vec::new(),
            bss_fixups: Vec::new(),
            fn_offsets: BTreeMap::new(),
            call_fixups: Vec::new(),
            fn_map,
            layouts,
            enums,
            scalar_enums,
            consts,
            is_baremetal,
        })
    }

    /// Compiles to a strict W^X Static PIE (`ET_DYN`, ASLR-enabled) Linux x86-64 ELF64 binary in memory.
    pub fn compile_to_elf_bytes(program: &Program) -> Result<Vec<u8>, String> {
        let mut cg = Self::create(program, false)?;
        let active_fns = collect_reachable_x64_fns(program);
        let uses_print = active_fns.iter().any(|f| {
            stmts_call_any(
                &f.body,
                &["io.println", "io.print", "io.print_i64"],
                &cg.layouts,
            )
        });
        let uses_os_rsp = active_fns.iter().any(|f| {
            stmts_call_any(&f.body, &["os.argc", "os.argv", "os.envp"], &cg.layouts)
        });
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

        // _start at CODE_VADDR (RX segment): save initial kernel rsp into dynamic RW .bss ONLY if os.argc/argv/envp used!
        if uses_os_rsp {
            cg.emit(&[0x4c, 0x8d, 0x1d]); // lea r11, [rip + disp32]
            let bss_pos = cg.code.len();
            cg.emit_i32(0);
            cg.bss_fixups.push(bss_pos);
            cg.emit(&[0x49, 0x89, 0x23]); // mov [r11], rsp
        }
        cg.emit(&[0x48, 0x83, 0xe4, 0xf0]); // and rsp, -16
        cg.emit_call_placeholder("main");
        cg.emit(&[0x48, 0x89, 0xc7]); // mov rdi, rax
        cg.emit(&[0xb8, 60, 0, 0, 0]); // mov eax, 60 (sys_exit, 5 bytes!)
        cg.emit(&[0x0f, 0x05]); // syscall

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
        let code_len = cg.code.len();
        cg.patch_strings_rip(code_len);

        let phdr_count: u64 = if uses_os_rsp { 3 } else { 2 };
        let header_size = EHDR_SIZE + PHDR_SIZE * phdr_count;
        let payload_len = cg.code.len() + cg.rodata.len();
        // Dynamic page-aligned .bss right after RX payload — zero 2MB collision ever!
        let bss_vaddr = (header_size + payload_len as u64 + 0xfff) & !0xfff;
        cg.patch_bss_rip(header_size, bss_vaddr);

        let mut payload = Vec::with_capacity(payload_len);
        payload.extend_from_slice(&cg.code);
        payload.extend_from_slice(&cg.rodata);

        Ok(wrap_elf64_pie_wx(&payload, uses_os_rsp, bss_vaddr))
    }

    /// Compiles to a strict W^X Static PIE (`ET_DYN`, ASLR-enabled) Linux x86-64 ELF64 binary.
    /// Applies dead-function elimination & omits unused runtime helpers/BSS for minimal binary size!
    pub fn compile_to_elf(program: &Program, out_path: &str) -> Result<usize, String> {
        let elf = Self::compile_to_elf_bytes(program)?;
        fs::write(out_path, &elf).map_err(|e| format!("failed to write {}: {}", out_path, e))?;
        let mut perms = fs::metadata(out_path)
            .map_err(|e| e.to_string())?
            .permissions();
        perms.set_mode(0o755);
        fs::set_permissions(out_path, perms).map_err(|e| e.to_string())?;
        Ok(elf.len())
    }

    /// Compiles to a position-independent freestanding bare-metal x86-64 flat binary in memory (0 OS/ELF/syscalls).
    pub fn compile_to_baremetal_bytes(
        program: &Program,
        _load_addr: u64,
    ) -> Result<Vec<u8>, String> {
        let mut cg = Self::create(program, true)?;
        let active_fns = collect_reachable_x64_fns(program);

        // Fail-closed upfront validation: reject ANY Linux-only builtin before emitting a single byte!
        for f in &active_fns {
            let mut callees = BTreeSet::new();
            collect_x64_stmt_callees(&f.body, &mut callees, &cg.layouts);
            for callee in &callees {
                if is_linux_only_builtin(callee) {
                    return Err(format!(
                        "codegen (baremetal-x64): Linux-only intrinsic '{}' is forbidden on bare-metal target",
                        callee
                    ));
                }
            }
        }

        // Bare-metal entry trampoline: align stack, call main, halt loop (100% RIP-relative PIC!)
        cg.emit(&[0x48, 0x83, 0xe4, 0xf0]); // and rsp, -16
        cg.emit_call_placeholder("main");
        cg.emit(&[0xf4, 0xeb, 0xfd]); // hlt; jmp -3

        for f in &active_fns {
            cg.compile_fn(f)?;
        }

        cg.patch_calls()?;
        let code_len = cg.code.len();
        cg.patch_strings_rip(code_len);

        let mut raw = Vec::with_capacity(cg.code.len() + cg.rodata.len());
        raw.extend_from_slice(&cg.code);
        raw.extend_from_slice(&cg.rodata);
        Ok(raw)
    }

    /// Compiles to a position-independent freestanding bare-metal x86-64 flat binary (0 OS/ELF/syscalls).
    pub fn compile_to_baremetal(
        program: &Program,
        out_path: &str,
        load_addr: u64,
    ) -> Result<usize, String> {
        let raw = Self::compile_to_baremetal_bytes(program, load_addr)?;
        fs::write(out_path, &raw).map_err(|e| format!("failed to write {}: {}", out_path, e))?;
        Ok(raw.len())
    }

    fn patch_calls(&mut self) -> Result<(), String> {
        for (patch_pos, target) in &self.call_fixups {
            let target_off = *self
                .fn_offsets
                .get(target)
                .ok_or_else(|| format!("codegen: unresolved function '{}'", target))?;
            let next_ip = *patch_pos + 4;
            let rel = (target_off as isize - next_ip as isize) as i32;
            self.code[*patch_pos..*patch_pos + 4].copy_from_slice(&rel.to_le_bytes());
        }
        Ok(())
    }

    fn patch_strings_rip(&mut self, code_len: usize) {
        for (patch_pos, str_off) in &self.str_fixups {
            let target_off = code_len + *str_off;
            let next_ip = *patch_pos + 4;
            let rel = (target_off as isize - next_ip as isize) as i32;
            self.code[*patch_pos..*patch_pos + 4].copy_from_slice(&rel.to_le_bytes());
        }
    }

    fn patch_bss_rip(&mut self, code_vaddr: u64, bss_vaddr: u64) {
        for &patch_pos in &self.bss_fixups {
            let next_ip = code_vaddr + (patch_pos as u64) + 4;
            let rel = (bss_vaddr as i64 - next_ip as i64) as i32;
            self.code[patch_pos..patch_pos + 4].copy_from_slice(&rel.to_le_bytes());
        }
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
        // movzx eax, al (3 bytes; clears bits 8..63 of rax!)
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
                // Use RCX as scratch ptr (caller must ensure src != RCX)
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
        // Save RDI, RSI; rsi = rax (src), rdi = dest, rcx = bytes, cld; rep movsb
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

    fn emit_runtime_print_i64(&mut self) {
        self.fn_offsets
            .insert("__word_print_i64".to_string(), self.code.len());

        self.emit(&[0x55, 0x48, 0x89, 0xe5, 0x48, 0x83, 0xec, 0x40]);
        self.emit(&[0x49, 0x89, 0xe8, 0x49, 0x89, 0xe9]);

        self.emit(&[0x48, 0x85, 0xf6]);
        let skip_nl = self.emit_jz_placeholder();
        self.emit(&[0x49, 0xff, 0xc9, 0x41, 0xc6, 0x01, 0x0a]);
        let after_nl = self.code.len();
        self.patch_rel32(skip_nl, after_nl);

        self.emit(&[0x4d, 0x31, 0xd2, 0x48, 0x89, 0xf8, 0x48, 0x85, 0xc0]);
        let jns_patch = self.emit_jcc_placeholder(0x89);
        self.emit(&[0x41, 0xba, 0x01, 0x00, 0x00, 0x00, 0x48, 0xf7, 0xd8]);
        let non_neg = self.code.len();
        self.patch_rel32(jns_patch, non_neg);

        self.emit(&[0x48, 0xc7, 0xc1, 0x0a, 0x00, 0x00, 0x00]);
        let loop_start = self.code.len();
        self.emit(&[0x48, 0x31, 0xd2, 0x48, 0xf7, 0xf1, 0x80, 0xc2, 0x30]);
        self.emit(&[0x49, 0xff, 0xc9, 0x41, 0x88, 0x11, 0x48, 0x85, 0xc0]);
        let jnz_back = self.emit_jnz_placeholder();
        self.patch_rel32(jnz_back, loop_start);

        self.emit(&[0x4d, 0x85, 0xd2]);
        let skip_minus = self.emit_jz_placeholder();
        self.emit(&[0x49, 0xff, 0xc9, 0x41, 0xc6, 0x01, 0x2d]);
        let after_minus = self.code.len();
        self.patch_rel32(skip_minus, after_minus);

        self.emit(&[0x48, 0xc7, 0xc0, 0x01, 0x00, 0x00, 0x00]);
        self.emit(&[0x48, 0xc7, 0xc7, 0x01, 0x00, 0x00, 0x00]);
        self.emit(&[0x4c, 0x89, 0xce, 0x4c, 0x89, 0xc2, 0x4c, 0x29, 0xca, 0x0f, 0x05]);

        self.emit(&[0x31, 0xc0, 0x48, 0x89, 0xec, 0x5d, 0xc3]);
    }

    /// `__word_fs_open(rdi=path_ptr, rsi=path_len, rdx=flags, rcx=mode) -> fd_or_neg_errno`
    fn emit_runtime_fs_open(&mut self) {
        self.fn_offsets
            .insert("__word_fs_open".to_string(), self.code.len());
        // Fail-closed length validation: len < 0 -> -EINVAL (-22), len > 4095 -> -ENAMETOOLONG (-36)
        self.emit(&[0x48, 0x85, 0xf6]); // test rsi, rsi
        let jns_nonneg = self.emit_jcc_placeholder(0x89);
        self.emit_mov_rax_imm64(-22);
        self.emit(&[0xc3]); // ret
        let nonneg_off = self.code.len();
        self.patch_rel32(jns_nonneg, nonneg_off);
        self.emit(&[0x48, 0x81, 0xfe]); // cmp rsi, 4095
        self.emit_i32(4095);
        let jle_ok = self.emit_jcc_placeholder(0x8e);
        self.emit_mov_rax_imm64(-36);
        self.emit(&[0xc3]); // ret
        let ok_off = self.code.len();
        self.patch_rel32(jle_ok, ok_off);

        self.emit(&[0x55, 0x48, 0x89, 0xe5]); // push rbp; mov rbp, rsp
        self.emit(&[0x48, 0x81, 0xec]); // sub rsp, 4096
        self.emit_u32(4096);
        self.emit_mov_reg_reg(R10, RDX); // flags
        self.emit_mov_reg_reg(R8, RCX); // mode
        self.emit_mov_reg_reg(RCX, RSI); // path_len
        self.emit_mov_reg_reg(RSI, RDI); // src = path_ptr
        self.emit(&[0x48, 0x89, 0xe7]); // mov rdi, rsp (dst = buf)
        self.emit(&[0xfc, 0xf3, 0xa4]); // cld; rep movsb
        self.emit(&[0xc6, 0x07, 0x00]); // mov byte [rdi], 0
        self.emit_mov_reg_imm64(RDI, -100); // AT_FDCWD
        self.emit(&[0x48, 0x89, 0xe6]); // mov rsi, rsp
        self.emit_mov_reg_reg(RDX, R10); // flags
        self.emit_mov_reg_reg(R10, R8); // mode
        self.emit(&[0xb8]); // mov eax, 257 (SYS_OPENAT)
        self.emit_u32(257);
        self.emit(&[0x0f, 0x05, 0xc9, 0xc3]); // syscall; leave; ret
    }

    /// `__word_net_tcp_listen(rdi=port) -> listen_fd_or_neg_errno`
    fn emit_runtime_net_tcp_listen(&mut self) {
        self.fn_offsets
            .insert("__word_net_tcp_listen".to_string(), self.code.len());
        self.emit(&[0x55, 0x48, 0x89, 0xe5, 0x48, 0x83, 0xec, 48]); // frame 48B
        self.emit_store_rbp(-8, RDI, 8); // save port
        // socket(AF_INET=2, SOCK_STREAM=1, 0) -> 41
        self.emit(&[0xbf, 2, 0, 0, 0, 0xbe, 1, 0, 0, 0, 0x31, 0xd2, 0xb8, 41, 0, 0, 0, 0x0f, 0x05]);
        self.emit(&[0x48, 0x85, 0xc0]); // test rax, rax
        let js_sock_err = self.emit_jcc_placeholder(0x88);
        self.emit_store_rbp(-16, RAX, 8); // save fd

        // setsockopt(fd, SOL_SOCKET=1, SO_REUSEADDR=2, &1, 4) -> 54
        self.emit(&[0xc7, 0x44, 0x24, 16, 1, 0, 0, 0]); // mov dword [rsp + 16], 1
        self.emit_load_rbp(RDI, -16, 8);
        self.emit(&[0xbe, 1, 0, 0, 0, 0xba, 2, 0, 0, 0]); // esi=1, edx=2
        self.emit(&[0x4c, 0x8d, 0x54, 0x24, 16]); // lea r10, [rsp + 16]
        self.emit(&[0x41, 0xb8, 4, 0, 0, 0]); // mov r8d, 4
        self.emit(&[0xb8, 54, 0, 0, 0, 0x0f, 0x05]); // SYS_SETSOCKOPT
        self.emit(&[0x48, 0x85, 0xc0]);
        let js_opt_err = self.emit_jcc_placeholder(0x88);

        // sockaddr_in at [rsp + 0..16]: AF_INET=2, htons(port), 127.0.0.1, zero
        self.emit(&[0x31, 0xc0, 0x48, 0x89, 0x44, 0x24, 8]); // mov qword [rsp + 8], 0
        self.emit(&[0x66, 0xc7, 0x04, 0x24, 2, 0]); // mov word [rsp], 2
        self.emit_load_rbp(RAX, -8, 8);
        self.emit(&[0x86, 0xe0]); // xchg al, ah (htons)
        self.emit(&[0x66, 0x89, 0x44, 0x24, 2]); // mov word [rsp + 2], ax
        self.emit(&[0xc7, 0x44, 0x24, 4, 127, 0, 0, 1]); // mov dword [rsp + 4], 127.0.0.1

        // bind(fd, rsp, 16) -> 49
        self.emit_load_rbp(RDI, -16, 8);
        self.emit(&[0x48, 0x89, 0xe6, 0xba, 16, 0, 0, 0, 0xb8, 49, 0, 0, 0, 0x0f, 0x05]);
        self.emit(&[0x48, 0x85, 0xc0]);
        let js_bind_err = self.emit_jcc_placeholder(0x88);

        // listen(fd, 16) -> 50
        self.emit_load_rbp(RDI, -16, 8);
        self.emit(&[0xbe, 16, 0, 0, 0, 0xb8, 50, 0, 0, 0, 0x0f, 0x05]);
        self.emit(&[0x48, 0x85, 0xc0]);
        let js_listen_err = self.emit_jcc_placeholder(0x88);

        // Success: return fd
        self.emit_load_rbp(RAX, -16, 8);
        let jmp_ret = self.emit_jmp_placeholder();

        // Fail after socket: close(fd) and return negative errno
        let fail_close = self.code.len();
        self.patch_rel32(js_opt_err, fail_close);
        self.patch_rel32(js_bind_err, fail_close);
        self.patch_rel32(js_listen_err, fail_close);
        self.emit_mov_reg_reg(R9, RAX);
        self.emit_load_rbp(RDI, -16, 8);
        self.emit(&[0xb8, 3, 0, 0, 0, 0x0f, 0x05]); // SYS_CLOSE
        self.emit_mov_reg_reg(RAX, R9);

        let ret_off = self.code.len();
        self.patch_rel32(js_sock_err, ret_off);
        self.patch_rel32(jmp_ret, ret_off);
        self.emit(&[0xc9, 0xc3]); // leave; ret
    }

    /// `__word_net_tcp_connect(rdi=ip_packed, rsi=port) -> fd_or_neg_errno`
    fn emit_runtime_net_tcp_connect(&mut self) {
        self.fn_offsets
            .insert("__word_net_tcp_connect".to_string(), self.code.len());
        self.emit(&[0x55, 0x48, 0x89, 0xe5, 0x48, 0x83, 0xec, 48]);
        self.emit_store_rbp(-8, RDI, 8); // ip_packed
        self.emit_store_rbp(-16, RSI, 8); // port

        // socket(AF_INET=2, SOCK_STREAM=1, 0) -> 41
        self.emit(&[0xbf, 2, 0, 0, 0, 0xbe, 1, 0, 0, 0, 0x31, 0xd2, 0xb8, 41, 0, 0, 0, 0x0f, 0x05]);
        self.emit(&[0x48, 0x85, 0xc0]);
        let js_sock_err = self.emit_jcc_placeholder(0x88);
        self.emit_store_rbp(-24, RAX, 8); // fd

        // sockaddr_in at [rsp + 0..16]: AF_INET=2, htons(port), htonl(ip_packed), zero
        self.emit(&[0x31, 0xc0, 0x48, 0x89, 0x44, 0x24, 8]); // mov qword [rsp + 8], 0
        self.emit(&[0x66, 0xc7, 0x04, 0x24, 2, 0]); // mov word [rsp], 2
        self.emit_load_rbp(RAX, -16, 8);
        self.emit(&[0x86, 0xe0]); // xchg al, ah (htons)
        self.emit(&[0x66, 0x89, 0x44, 0x24, 2]); // mov word [rsp + 2], ax
        self.emit_load_rbp(RAX, -8, 8);
        self.emit(&[0x0f, 0xc8]); // bswap eax (htonl)
        self.emit(&[0x89, 0x44, 0x24, 4]); // mov dword [rsp + 4], eax

        // connect(fd, rsp, 16) -> 42
        self.emit_load_rbp(RDI, -24, 8);
        self.emit(&[0x48, 0x89, 0xe6, 0xba, 16, 0, 0, 0, 0xb8, 42, 0, 0, 0, 0x0f, 0x05]);
        self.emit(&[0x48, 0x85, 0xc0]);
        let js_conn_err = self.emit_jcc_placeholder(0x88);

        self.emit_load_rbp(RAX, -24, 8);
        let jmp_ret = self.emit_jmp_placeholder();

        let fail_close = self.code.len();
        self.patch_rel32(js_conn_err, fail_close);
        self.emit_mov_reg_reg(R9, RAX);
        self.emit_load_rbp(RDI, -24, 8);
        self.emit(&[0xb8, 3, 0, 0, 0, 0x0f, 0x05]); // SYS_CLOSE
        self.emit_mov_reg_reg(RAX, R9);

        let ret_off = self.code.len();
        self.patch_rel32(js_sock_err, ret_off);
        self.patch_rel32(jmp_ret, ret_off);
        self.emit(&[0xc9, 0xc3]);
    }

    /// `__word_os_exec_sh(rdi=cmd_ptr, rsi=cmd_len) -> exit_code_or_neg_errno`
    fn emit_runtime_os_exec_sh(&mut self) {
        self.fn_offsets
            .insert("__word_os_exec_sh".to_string(), self.code.len());
        self.emit(&[0x55, 0x48, 0x89, 0xe5]);
        // Fail-closed length validation: len < 0 -> -EINVAL (-22), len > 4095 -> -E2BIG (-7)
        self.emit(&[0x48, 0x85, 0xf6]); // test rsi, rsi
        let jns_nonneg = self.emit_jcc_placeholder(0x89);
        self.emit_mov_rax_imm64(-22);
        self.emit(&[0xc9, 0xc3]); // leave; ret
        let nonneg_off = self.code.len();
        self.patch_rel32(jns_nonneg, nonneg_off);
        self.emit(&[0x48, 0x81, 0xfe]); // cmp rsi, 4095
        self.emit_i32(4095);
        let jle_ok = self.emit_jcc_placeholder(0x8e);
        self.emit_mov_rax_imm64(-7);
        self.emit(&[0xc9, 0xc3]); // leave; ret
        let ok_off = self.code.len();
        self.patch_rel32(jle_ok, ok_off);

        self.emit(&[0x48, 0x81, 0xec]); // sub rsp, 4176
        self.emit_u32(4176);

        // Copy cmd_len bytes + NUL to [rsp + 0..]
        self.emit_mov_reg_reg(RCX, RSI);
        self.emit_mov_reg_reg(RSI, RDI);
        self.emit(&[0x48, 0x89, 0xe7, 0xfc, 0xf3, 0xa4, 0xc6, 0x07, 0x00]);

        // Store "/bin/sh\0" at [rsp + 4096], "-c\0" at [rsp + 4104]
        self.emit_mov_rax_imm64(i64::from_le_bytes(*b"/bin/sh\0"));
        self.emit(&[0x48, 0x89, 0x84, 0x24]);
        self.emit_i32(4096);
        self.emit_mov_rax_imm64(i64::from_le_bytes(*b"-c\0\0\0\0\0\0"));
        self.emit(&[0x48, 0x89, 0x84, 0x24]);
        self.emit_i32(4104);

        // argv[0..4] at [rsp + 4112..4144], envp[0] at [rsp + 4144], status at [rsp + 4152]
        self.emit(&[0x48, 0x8d, 0x84, 0x24]);
        self.emit_i32(4096);
        self.emit(&[0x48, 0x89, 0x84, 0x24]);
        self.emit_i32(4112);
        self.emit(&[0x48, 0x8d, 0x84, 0x24]);
        self.emit_i32(4104);
        self.emit(&[0x48, 0x89, 0x84, 0x24]);
        self.emit_i32(4120);
        self.emit(&[0x48, 0x89, 0xe0]); // mov rax, rsp
        self.emit(&[0x48, 0x89, 0x84, 0x24]);
        self.emit_i32(4128);
        self.emit(&[0x31, 0xc0]); // xor eax, eax
        self.emit(&[0x48, 0x89, 0x84, 0x24]);
        self.emit_i32(4136);
        self.emit(&[0x48, 0x89, 0x84, 0x24]);
        self.emit_i32(4144);
        self.emit(&[0x48, 0x89, 0x84, 0x24]);
        self.emit_i32(4152);

        // fork() -> 57
        self.emit(&[0xb8, 57, 0, 0, 0, 0x0f, 0x05]);
        self.emit(&[0x48, 0x85, 0xc0]);
        let js_fork_err = self.emit_jcc_placeholder(0x88);
        let jnz_parent = self.emit_jnz_placeholder();

        // Child: execve("/bin/sh", argv, envp) -> 59; _exit(127) -> 60
        self.emit(&[0x48, 0x8d, 0xbc, 0x24]); // lea rdi, [rsp + 4096]
        self.emit_i32(4096);
        self.emit(&[0x48, 0x8d, 0xb4, 0x24]); // lea rsi, [rsp + 4112]
        self.emit_i32(4112);
        self.emit(&[0x48, 0x8d, 0x94, 0x24]); // lea rdx, [rsp + 4144]
        self.emit_i32(4144);
        self.emit(&[0xb8, 59, 0, 0, 0, 0x0f, 0x05]);
        self.emit(&[0xbf, 127, 0, 0, 0, 0xb8, 60, 0, 0, 0, 0x0f, 0x05]);

        // Parent: wait4(pid, &status, 0, 0) -> 61
        let parent_off = self.code.len();
        self.patch_rel32(jnz_parent, parent_off);
        self.emit_mov_reg_reg(RDI, RAX);
        self.emit(&[0x48, 0x8d, 0xb4, 0x24]); // lea rsi, [rsp + 4152]
        self.emit_i32(4152);
        self.emit(&[0x31, 0xd2, 0x45, 0x31, 0xd2, 0xb8, 61, 0, 0, 0, 0x0f, 0x05]);
        self.emit(&[0x48, 0x85, 0xc0]);
        let js_wait_err = self.emit_jcc_placeholder(0x88);
        self.emit(&[0x8b, 0x84, 0x24]); // mov eax, dword [rsp + 4152]
        self.emit_i32(4152);
        // Decode wait4 status: if (status & 0x7f) != 0 => 128 + (status & 0x7f); else (status >> 8) & 0xff
        self.emit(&[0x89, 0xc1, 0x83, 0xe1, 0x7f]); // mov ecx, eax; and ecx, 0x7f
        let jz_exited = self.emit_jcc_placeholder(0x84);
        self.emit(&[0x8d, 0x81]); // lea eax, [rcx + 128]
        self.emit_i32(128);
        let jmp_ret = self.emit_jmp_placeholder();
        let exited_off = self.code.len();
        self.patch_rel32(jz_exited, exited_off);
        self.emit(&[0xc1, 0xe8, 8, 0x25, 0xff, 0, 0, 0]); // shr eax, 8; and eax, 0xff

        let ret_off = self.code.len();
        self.patch_rel32(js_fork_err, ret_off);
        self.patch_rel32(js_wait_err, ret_off);
        self.patch_rel32(jmp_ret, ret_off);
        self.emit(&[0xc9, 0xc3]);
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

    fn can_inline_callee(&self, callee: &str, current_fn: &str, depth: usize) -> Option<FnDecl> {
        if depth >= 3 || callee == current_fn || callee == "main" {
            return None;
        }
        let target = self.fn_map.get(callee)?;
        if !target.effects.is_empty()
            || target.body.len() > 24
            || self.layouts.is_aggregate_type(&target.ret_ty)
            || matches!(target.ret_ty, Type::Slice(_) | Type::U8)
            || target.params.iter().any(|p| {
                self.layouts.is_aggregate_type(&p.ty)
                    || matches!(p.ty, Type::Slice(_) | Type::U8)
            })
            || stmts_have_loop_or_array_or_struct(&target.body, &self.layouts, &self.consts)
            || stmts_call_fn(&target.body, &target.name)
        {
            return None;
        }
        Some(target.clone())
    }

    fn compile_fn(&mut self, f: &FnDecl) -> Result<(), String> {
        self.fn_offsets.insert(f.name.clone(), self.code.len());

        let has_sret = self.layouts.is_aggregate_type(&f.ret_ty);
        let local_names = collect_local_names(&f.body);
        let is_leaf_noframe = f.name != "main"
            && f.effects.is_empty()
            && !has_sret
            && f.params.len() <= 2
            && local_names.len() <= 2
            && !f.params.iter().any(|p| local_names.contains(&p.name))
            && !matches!(f.ret_ty, Type::Slice(_))
            && f.params.iter().all(|p| {
                !self.layouts.is_aggregate_type(&p.ty) && !matches!(p.ty, Type::Slice(_))
            })
            && !stmts_have_calls_or_arrays_or_div(&f.body, &self.layouts, &self.consts);

        let mut ctx = FnCtx::new(is_leaf_noframe, f.ret_ty.clone());

        if is_leaf_noframe {
            for (idx, p) in f.params.iter().enumerate() {
                ctx.vars
                    .insert(p.name.clone(), VarLoc::Reg(ABI_ARG_REGS[idx]));
                ctx.var_types.insert(p.name.clone(), p.ty.clone());
            }
            for (idx, lname) in local_names.iter().enumerate() {
                ctx.vars
                    .insert(lname.clone(), VarLoc::Reg(CALLER_SCRATCH_REGS[idx]));
            }
            infer_fn_var_types(&f.body, &self.fn_map, &mut ctx.var_types, &self.layouts, &self.consts);
            for stmt in &f.body {
                self.compile_stmt(stmt, &mut ctx, &f.name, 0)?;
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
                if next_slot < 6 {
                    ctx.alloc_callee_reg_or_stack(&p.name);
                } else {
                    let stack_arg_disp = 16 + ((next_slot - 6) as i32) * 8;
                    ctx.vars
                        .insert(p.name.clone(), VarLoc::Scalar(stack_arg_disp));
                }
                next_slot += 1;
            }
        }

        // Pre-infer effective types of untyped `let` / `LetMatch` so hot-var register allocation
        // never assigns a scalar register to an untyped struct/enum/slice/array variable!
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
        assign_callfree_loop_regs(&f.body, &mut ctx, self, &f.name, &inferred_types);
        prealloc_stmts_with_inlines(&f.body, &mut ctx, self, &f.name, 0)?;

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
                    _ => {} // Positive stack args [rbp + 16 + ...] are ABOVE rbp, never shift!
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

        // Move incoming register/stack args into allocated reg or negative stack slots.
        for (pname, pty, slot) in &param_slots {
            if matches!(pty, Type::Slice(_)) {
                let disp = match ctx.vars.get(pname) {
                    Some(VarLoc::LocalSlice(d)) => *d,
                    _ => unreachable!(),
                };
                // slot -> ptr at [rbp + disp]
                if *slot < 6 {
                    self.emit_store_rbp(disp, ABI_ARG_REGS[*slot], 8);
                } else {
                    let caller_disp = 16 + ((*slot - 6) as i32) * 8;
                    self.emit_load_rbp(RAX, caller_disp, 8);
                    self.emit_store_rbp(disp, RAX, 8);
                }
                // slot + 1 -> len at [rbp + disp + 8]
                let len_slot = *slot + 1;
                if len_slot < 6 {
                    self.emit_store_rbp(disp + 8, ABI_ARG_REGS[len_slot], 8);
                } else {
                    let caller_disp = 16 + ((len_slot - 6) as i32) * 8;
                    self.emit_load_rbp(RAX, caller_disp, 8);
                    self.emit_store_rbp(disp + 8, RAX, 8);
                }
            } else if *slot < 6 {
                let src_reg = ABI_ARG_REGS[*slot];
                match ctx.vars.get(pname).unwrap().clone() {
                    VarLoc::Reg(dst) => self.emit_mov_reg_reg(dst, src_reg),
                    VarLoc::Scalar(disp) => self.emit_store_rbp(disp, src_reg, 8),
                    _ => unreachable!(),
                }
            }
        }

        for stmt in &f.body {
            self.compile_stmt(stmt, &mut ctx, &f.name, 0)?;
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
            Some(VarLoc::Const(v)) => self.emit_mov_reg_imm64(dst, *v),
            Some(VarLoc::Reg(r)) => self.emit_mov_reg_reg(dst, *r),
            Some(VarLoc::Scalar(disp)) => self.emit_load_rbp(dst, *disp, 8),
            Some(VarLoc::LocalArray(disp)) | Some(VarLoc::LocalStruct(disp)) => {
                self.emit_lea_rbp(dst, *disp);
            }
            Some(VarLoc::LocalSlice(disp)) => {
                // Loading a slice var as a single value loads its ptr (used e.g. for indexing)
                self.emit_load_rbp(dst, *disp, 8);
            }
            None => {
                if let Some(cv) = self.consts.get_i64(name) {
                    self.emit_mov_reg_imm64(dst, cv);
                } else if let Some(s) = self.consts.get_str(name).map(|s| s.to_string()) {
                    let off = self.intern_string(&s);
                    self.emit(&[
                        rex(true, dst.ext, false, false),
                        0x8d,
                        0x05 | (dst.code << 3),
                    ]);
                    let pos = self.code.len();
                    self.emit_i32(0);
                    self.str_fixups.push((pos, off));
                } else {
                    return Err(format!("codegen: unknown variable '{}'", name));
                }
            }
        }
        Ok(())
    }

    fn try_eval_const(&self, e: &Expr, ctx: &FnCtx) -> Option<i64> {
        eval_checked_const_i64(e, &self.scalar_enums, &self.consts, &|name| {
            ctx.vars.get(name).map(|loc| match loc {
                VarLoc::Const(v) => Some(*v),
                _ => None,
            })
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
            Some(VarLoc::LocalStruct(d)) | Some(VarLoc::LocalArray(d)) => Ok(DestAddr::Rbp(*d)),
            Some(VarLoc::Reg(r)) => Ok(DestAddr::RegDisp(*r, 0)),
            Some(VarLoc::Scalar(disp)) => Ok(DestAddr::IndirectRbp(*disp, 0)),
            _ => Err(format!("codegen: invalid aggregate target '{}'", name)),
        }
    }

    fn emit_init_at_dest(
        &mut self,
        dest: DestAddr,
        ty: &Type,
        value: &Expr,
        ctx: &mut FnCtx,
        cur_fn: &str,
        inline_depth: usize,
    ) -> Result<(), String> {
        match ty {
            Type::NamedArray(_, name) => Err(format!(
                "codegen: unresolved NamedArray length constant '{}'",
                name
            )),
            Type::U8 => {
                self.compile_expr(value, ctx, cur_fn, inline_depth)?;
                self.emit_store_reg_to_dest(dest, RAX, 1);
                Ok(())
            }
            Type::Slice(_) => {
                self.compile_slice_expr(value, ctx, cur_fn, inline_depth)?;
                self.emit_store_slice_to_dest(dest);
                Ok(())
            }
            Type::Array(elem, len) => {
                let esize = self.layouts.type_size(elem)?;
                match &value.kind {
                    ExprKind::ArrayRepeatConst(_, name) => Err(format!(
                        "codegen: unresolved ArrayRepeatConst length constant '{}'",
                        name
                    )),
                    ExprKind::ArrayLit(elems) => {
                        for (i, el) in elems.iter().enumerate() {
                            let off = (i as i32)
                                .checked_mul(esize)
                                .ok_or_else(|| "codegen: array element offset overflow".to_string())?;
                            self.emit_init_at_dest(
                                dest.offset(off),
                                elem,
                                el,
                                ctx,
                                cur_fn,
                                inline_depth,
                            )?;
                        }
                        Ok(())
                    }
                    ExprKind::ArrayRepeat(val_expr, count) => {
                        if *count == 0 {
                            return Ok(());
                        }
                        if **elem == Type::U8 || self.layouts.is_scalar8_type(elem) {
                            let store_sz: u8 = if **elem == Type::U8 { 1 } else { 8 };
                            self.compile_expr(val_expr, ctx, cur_fn, inline_depth)?;
                            if *count <= 8 {
                                for i in 0..*count {
                                    self.emit_store_reg_to_dest(
                                        dest.offset((i as i32) * esize),
                                        RAX,
                                        store_sz,
                                    );
                                }
                            } else {
                                // Hardware REP STOSB / REP STOSQ: ultra-compact for large repeat counts!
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
                            self.compile_slice_expr(val_expr, ctx, cur_fn, inline_depth)?;
                            if *count <= 8 {
                                for i in 0..*count {
                                    self.emit_store_slice_to_dest(dest.offset((i as i32) * 16));
                                }
                            } else {
                                // Save (rax, rdx) into loop: rdi = dest, rcx = count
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
                                    cur_fn,
                                    inline_depth,
                                )?;
                            }
                        } else {
                            // Init element 0, then copy element 0 to elements 1..count in a compact loop.
                            self.emit_init_at_dest(dest, elem, val_expr, ctx, cur_fn, inline_depth)?;
                            if esize > 0 {
                                self.emit_push_reg(RSI);
                                self.emit_push_reg(RDI);
                                self.emit_push_reg(RDX);
                                self.emit_lea_dest(RDI, dest.offset(esize));
                                self.emit_mov_reg_imm64(RDX, (*count - 1) as i64);
                                let loop_top = self.code.len();
                                self.emit_lea_dest(RSI, dest);
                                self.emit_mov_reg_imm64(RCX, esize as i64);
                                self.emit(&[0xfc, 0xf3, 0xa4]); // cld; rep movsb (advances rdi by esize!)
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
                        self.compile_user_call_with_sret(
                            callee,
                            args,
                            Some(dest),
                            ctx,
                            cur_fn,
                            inline_depth,
                        )
                    }
                    _ => {
                        let total = esize
                            .checked_mul(*len as i32)
                            .ok_or_else(|| "codegen: array byte size overflow".to_string())?;
                        self.compile_expr(value, ctx, cur_fn, inline_depth)?;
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
                    .ok_or_else(|| format!("codegen: unknown struct '{}'", sname))?;
                let decl = self
                    .layouts
                    .struct_decls
                    .get(sname)
                    .cloned()
                    .ok_or_else(|| format!("codegen: unknown struct '{}'", sname))?;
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
                                self.emit_init_at_dest(
                                    dest.offset(*foff),
                                    fty,
                                    fval,
                                    ctx,
                                    cur_fn,
                                    inline_depth,
                                )?;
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
                        self.compile_user_call_with_sret(
                            callee,
                            args,
                            Some(dest),
                            ctx,
                            cur_fn,
                            inline_depth,
                        )
                    }
                    _ => {
                        self.compile_expr(value, ctx, cur_fn, inline_depth)?;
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
                    .ok_or_else(|| format!("codegen: unknown payload enum '{}'", ename))?;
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
                                format!("codegen: unknown variant {}::{}", enum_name, variant)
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
                                cur_fn,
                                inline_depth,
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
                        self.compile_user_call_with_sret(
                            callee,
                            args,
                            Some(dest),
                            ctx,
                            cur_fn,
                            inline_depth,
                        )
                    }
                    _ => {
                        self.compile_expr(value, ctx, cur_fn, inline_depth)?;
                        self.emit_memcpy_from_rax(dest, elayout.total_size);
                        Ok(())
                    }
                }
            }
            _ => {
                self.compile_expr(value, ctx, cur_fn, inline_depth)?;
                self.emit_store_reg_to_dest(dest, RAX, 8);
                Ok(())
            }
        }
    }

    /// Evaluates a slice expression, leaving `ptr` in `RAX` and `len` in `RDX`.
    fn compile_slice_expr(
        &mut self,
        expr: &Expr,
        ctx: &mut FnCtx,
        cur_fn: &str,
        inline_depth: usize,
    ) -> Result<(), String> {
        if let Some(s) = self.resolve_str_literal(expr, ctx).map(|s| s.to_string()) {
            let off = self.intern_string(&s);
            self.emit(&[0x48, 0x8d, 0x05]); // lea rax, [rip + disp32]
            let pos = self.code.len();
            self.emit_i32(0);
            self.str_fixups.push((pos, off));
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
                _ => Err(format!("codegen: variable '{}' is not a Slice", name)),
            },
            ExprKind::FieldAccess(_, _) => {
                let (root, fields) = flatten_field_access(expr);
                let root_ty = self
                    .infer_expr_type(root, ctx)
                    .ok_or_else(|| "codegen: cannot infer type of field access base".to_string())?;
                let (total_off, final_ty) = self.layouts.resolve_field_chain(&root_ty, &fields)?;
                if !matches!(final_ty, Type::Slice(_)) {
                    return Err(format!(
                        "codegen: expected Slice field, found '{}'",
                        final_ty.display()
                    ));
                }
                if let ExprKind::Var(vname) = &root.kind {
                    let base = self.var_dest_addr(vname, ctx)?;
                    self.emit_load_slice_from_dest(base.offset(total_off));
                    return Ok(());
                }
                self.compile_expr(root, ctx, cur_fn, inline_depth)?;
                self.emit_mov_reg_reg(RCX, RAX);
                self.emit_load_reg_disp(RAX, RCX, total_off, 8);
                self.emit_load_reg_disp(RDX, RCX, total_off + 8, 8);
                Ok(())
            }
            ExprKind::Index(arr, idx) => {
                let arr_ty = self
                    .infer_expr_type(arr, ctx)
                    .ok_or_else(|| "codegen: cannot infer array type for slice index".to_string())?;
                match arr_ty {
                    Type::Array(ref elem, _) | Type::Slice(ref elem)
                        if matches!(**elem, Type::Slice(_)) =>
                    {
                        self.compile_expr(idx, ctx, cur_fn, inline_depth)?;
                        self.emit(&[0x48, 0xc1, 0xe0, 0x04]); // shl rax, 4 (*16)
                        self.emit(&[0x50]); // push byte offset
                        self.emit_base_ptr_of_indexable(arr, &arr_ty, ctx, cur_fn, inline_depth)?;
                        self.emit(&[0x59, 0x48, 0x01, 0xc1]); // pop rcx; add rcx, rax
                        self.emit_load_reg_disp(RAX, RCX, 0, 8);
                        self.emit_load_reg_disp(RDX, RCX, 8, 8);
                        Ok(())
                    }
                    _ => Err("codegen: indexed element is not a Slice".to_string()),
                }
            }
            ExprKind::Call { callee, args } => {
                if callee == "slice.from_str" && args.len() == 1 {
                    let s = self
                        .resolve_str_literal(&args[0], ctx)
                        .map(|s| s.to_string())
                        .ok_or_else(|| {
                            "codegen: slice.from_str expects a string literal or const string"
                                .to_string()
                        })?;
                    let off = self.intern_string(&s);
                    self.emit(&[0x48, 0x8d, 0x05]); // lea rax, [rip + disp32]
                    let pos = self.code.len();
                    self.emit_i32(0);
                    self.str_fixups.push((pos, off));
                    self.emit_mov_reg_imm64(RDX, s.len() as i64);
                    return Ok(());
                }
                if callee == "slice.from_buf" && args.len() == 3 {
                    self.compile_expr(&args[0], ctx, cur_fn, inline_depth)?;
                    self.emit(&[0x50]); // push buf_ptr
                    self.compile_expr(&args[1], ctx, cur_fn, inline_depth)?;
                    self.emit(&[0x59, 0x48, 0x01, 0xc8, 0x50]); // pop rcx; add rax, rcx; push ptr
                    self.compile_expr(&args[2], ctx, cur_fn, inline_depth)?;
                    self.emit(&[0x48, 0x89, 0xc2, 0x58]); // mov rdx, rax; pop rax
                    return Ok(());
                }
                if callee == "slice.from_array" && args.len() == 3 {
                    let arr_ty = self
                        .infer_expr_type(&args[0], ctx)
                        .ok_or_else(|| "codegen: slice.from_array requires array/slice".to_string())?;
                    let elem_size = match &arr_ty {
                        Type::Array(elem, _) | Type::Slice(elem) => self.layouts.type_size(elem)?,
                        _ => {
                            return Err(format!(
                                "codegen: slice.from_array expects array, got '{}'",
                                arr_ty.display()
                            ))
                        }
                    };
                    self.emit_base_ptr_of_indexable(&args[0], &arr_ty, ctx, cur_fn, inline_depth)?;
                    self.emit(&[0x50]); // push arr_addr
                    self.compile_expr(&args[1], ctx, cur_fn, inline_depth)?;
                    self.emit_scale_rax(elem_size);
                    self.emit(&[0x59, 0x48, 0x01, 0xc8, 0x50]); // pop rcx; add rax, rcx; push ptr
                    self.compile_expr(&args[2], ctx, cur_fn, inline_depth)?;
                    self.emit(&[0x48, 0x89, 0xc2, 0x58]); // mov rdx, rax; pop rax
                    return Ok(());
                }
                if callee == "slice.sub" && args.len() == 3 {
                    let elem_size = match self.infer_expr_type(&args[0], ctx) {
                        Some(Type::Slice(elem)) => self.layouts.type_size(&elem)?,
                        _ => 1,
                    };
                    self.compile_slice_expr(&args[0], ctx, cur_fn, inline_depth)?;
                    self.emit(&[0x50]); // push s.ptr
                    self.compile_expr(&args[1], ctx, cur_fn, inline_depth)?;
                    self.emit(&[0x50]); // push lo
                    self.compile_expr(&args[2], ctx, cur_fn, inline_depth)?;
                    // rax = hi; pop rcx (lo)
                    self.emit(&[0x59]);
                    self.emit(&[0x48, 0x89, 0xc2, 0x48, 0x29, 0xca]); // mov rdx, rax; sub rdx, rcx (len = hi - lo)
                    if elem_size == 8 {
                        self.emit(&[0x48, 0xc1, 0xe1, 0x03]); // shl rcx, 3
                    } else if elem_size != 1 {
                        self.emit(&[0x48, 0x69, 0xc9]); // imul rcx, rcx, elem_size
                        self.emit_i32(elem_size);
                    }
                    self.emit(&[0x58, 0x48, 0x01, 0xc8]); // pop rax (s.ptr); add rax, rcx
                    return Ok(());
                }
                // User function returning Slice<T>: leaves (ptr in RAX, len in RDX)
                self.compile_user_call(callee, args, ctx, cur_fn, inline_depth)?;
                Ok(())
            }
            _ => Err(format!(
                "codegen: expression '{}' does not produce a Slice",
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
                self.emit(&[0x48, 0x69, 0xc0]); // imul rax, rax, n
                self.emit_i32(n);
            }
        }
    }

    fn emit_base_ptr_of_indexable(
        &mut self,
        arr: &Expr,
        arr_ty: &Type,
        ctx: &mut FnCtx,
        cur_fn: &str,
        inline_depth: usize,
    ) -> Result<(), String> {
        if matches!(arr_ty, Type::Slice(_)) {
            self.compile_slice_expr(arr, ctx, cur_fn, inline_depth)?;
            // ptr is in RAX (RDX ignored)
            Ok(())
        } else {
            self.compile_expr(arr, ctx, cur_fn, inline_depth)
        }
    }

    fn emit_jumps_if_false(
        &mut self,
        cond: &Expr,
        ctx: &mut FnCtx,
        cur_fn: &str,
        inline_depth: usize,
        out_patches: &mut Vec<usize>,
    ) -> Result<(), String> {
        if let ExprKind::BinOp(BinOp::And, l, r) = &cond.kind {
            self.emit_jumps_if_false(l, ctx, cur_fn, inline_depth, out_patches)?;
            self.emit_jumps_if_false(r, ctx, cur_fn, inline_depth, out_patches)?;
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
                self.compile_expr(l, ctx, cur_fn, inline_depth)?;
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
                self.compile_expr(r, ctx, cur_fn, inline_depth)?;
                self.emit(&[0x59]);
                self.emit(&[0x48, 0x39, 0xc1]);
                out_patches.push(self.emit_jcc_placeholder(inv_jcc));
                return Ok(());
            }
        }
        self.compile_expr(cond, ctx, cur_fn, inline_depth)?;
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
        cur_fn: &str,
        inline_depth: usize,
    ) -> Result<(), String> {
        let dest_loc = target_loc.or_else(|| ctx.vars.get(name).cloned());
        match dest_loc.clone() {
            Some(VarLoc::LocalArray(base_disp)) | Some(VarLoc::LocalStruct(base_disp)) => {
                self.emit_init_at_dest(
                    DestAddr::Rbp(base_disp),
                    ty,
                    value,
                    ctx,
                    cur_fn,
                    inline_depth,
                )?;
            }
            Some(VarLoc::LocalSlice(base_disp)) => {
                self.compile_slice_expr(value, ctx, cur_fn, inline_depth)?;
                self.emit_store_slice_to_dest(DestAddr::Rbp(base_disp));
            }
            Some(VarLoc::Reg(r)) => {
                let skip_mask = *ty != Type::U8 || self.expr_guaranteed_u8(value, ctx);
                self.compile_expr(value, ctx, cur_fn, inline_depth)?;
                if !skip_mask {
                    self.emit_mask_u8_rax();
                }
                self.emit_mov_reg_rax(r);
            }
            Some(VarLoc::Scalar(disp)) => {
                let skip_mask = *ty != Type::U8 || self.expr_guaranteed_u8(value, ctx);
                self.compile_expr(value, ctx, cur_fn, inline_depth)?;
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
        cur_fn: &str,
        inline_depth: usize,
    ) -> Result<(), String> {
        if let Some((last, prefix)) = body.split_last() {
            for s in prefix {
                self.compile_stmt(s, ctx, cur_fn, inline_depth)?;
            }
            if let StmtKind::Expr(val) = &last.kind {
                self.compile_let_init(name, ty, val, target_loc, ctx, cur_fn, inline_depth)?;
            } else {
                self.compile_stmt(last, ctx, cur_fn, inline_depth)?;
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
            .ok_or_else(|| format!("codegen: missing match arm binding slot for '{}'", bname))?;
        // RAX holds scrutinee_addr on entry!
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

    fn emit_match_pattern_tag(
        &mut self,
        pat: &Expr,
        ctx: &mut FnCtx,
        cur_fn: &str,
        inline_depth: usize,
    ) -> Result<(), String> {
        if let ExprKind::EnumVariant {
            enum_name, variant, ..
        } = &pat.kind
        {
            let tag = self
                .enums
                .get(enum_name)
                .and_then(|m| m.get(variant))
                .copied()
                .ok_or_else(|| format!("codegen: unknown variant {}::{}", enum_name, variant))?;
            self.emit_mov_rax_imm64(tag);
            return Ok(());
        }
        self.compile_expr(pat, ctx, cur_fn, inline_depth)
    }

    fn compile_stmt(
        &mut self,
        stmt: &Stmt,
        ctx: &mut FnCtx,
        cur_fn: &str,
        inline_depth: usize,
    ) -> Result<(), String> {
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
                self.compile_let_init(name, &eff_ty, value, target_loc, ctx, cur_fn, inline_depth)?;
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
                self.compile_expr(scrutinee, ctx, cur_fn, inline_depth)?;
                self.emit(&[0x50]); // save scrutinee (value or payload-enum ptr) on stack [rsp]
                let saved_vars = ctx.vars.clone();
                let saved_var_types = ctx.var_types.clone();
                let mut end_jumps = Vec::new();
                for arm in arms {
                    ctx.vars = saved_vars.clone();
                    ctx.var_types = saved_var_types.clone();
                    if let Some(ref pat) = arm.pattern {
                        self.emit_match_pattern_tag(pat, ctx, cur_fn, inline_depth)?;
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
                            self.emit(&[0x48, 0x83, 0xc4, 0x08]); // pop saved scrutinee before arm body!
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
                            cur_fn,
                            inline_depth,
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
                            cur_fn,
                            inline_depth,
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
                // Fallthrough if no wildcard matched: still pop saved scrutinee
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
                        self.compile_slice_expr(value, ctx, cur_fn, inline_depth)?;
                        self.emit_store_slice_to_dest(DestAddr::Rbp(disp));
                        return Ok(());
                    }
                }
                if let Some(ref ty) = var_ty {
                    if self.layouts.is_aggregate_type(ty) {
                        let dest = self.var_dest_addr(name, ctx)?;
                        let key = stmt as *const Stmt as usize;
                        let tmp_disp = *ctx.temp_slots.get(&key).ok_or_else(|| {
                            format!("codegen: missing temp slot for aggregate assign '{}'", name)
                        })?;
                        self.emit_init_at_dest(
                            DestAddr::Rbp(tmp_disp),
                            ty,
                            value,
                            ctx,
                            cur_fn,
                            inline_depth,
                        )?;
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
                self.compile_expr(value, ctx, cur_fn, inline_depth)?;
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
                    .ok_or_else(|| format!("codegen: '{}' is not a struct", target))?;
                let (total_off, final_ty) = self.layouts.resolve_field_chain(&base_ty, fields)?;
                let base_addr = self.var_dest_addr(target, ctx)?;
                if self.layouts.is_aggregate_type(&final_ty) {
                    let key = stmt as *const Stmt as usize;
                    let tmp_disp = *ctx.temp_slots.get(&key).ok_or_else(|| {
                        format!("codegen: missing temp slot for aggregate field assign '{}'", target)
                    })?;
                    self.emit_init_at_dest(
                        DestAddr::Rbp(tmp_disp),
                        &final_ty,
                        value,
                        ctx,
                        cur_fn,
                        inline_depth,
                    )?;
                    self.emit_lea_rbp(RAX, tmp_disp);
                    let sz = self.layouts.type_size(&final_ty)?;
                    self.emit_memcpy_from_rax(base_addr.offset(total_off), sz);
                } else {
                    self.emit_init_at_dest(
                        base_addr.offset(total_off),
                        &final_ty,
                        value,
                        ctx,
                        cur_fn,
                        inline_depth,
                    )?;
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
                    self.compile_expr(index, ctx, cur_fn, inline_depth)?;
                    self.emit(&[0x50]);
                    self.compile_expr(value, ctx, cur_fn, inline_depth)?;
                    self.emit(&[0x59]); // rcx = idx
                    self.emit_load_var_into(array, RDX, ctx)?;
                    self.emit(&[0x88, 0x04, 0x0a]); // mov byte [rdx + rcx], al
                } else if self.layouts.is_scalar8_type(&elem_ty) {
                    self.compile_expr(index, ctx, cur_fn, inline_depth)?;
                    self.emit(&[0x50]);
                    self.compile_expr(value, ctx, cur_fn, inline_depth)?;
                    self.emit(&[0x59]); // rcx = idx
                    self.emit_load_var_into(array, RDX, ctx)?;
                    self.emit(&[0x48, 0x89, 0x04, 0xca]); // mov [rdx + rcx*8], rax
                } else if matches!(elem_ty, Type::Slice(_)) {
                    self.compile_expr(index, ctx, cur_fn, inline_depth)?;
                    self.emit(&[0x48, 0xc1, 0xe0, 0x04]); // shl rax, 4
                    self.emit(&[0x50]); // push byte offset
                    self.compile_slice_expr(value, ctx, cur_fn, inline_depth)?;
                    self.emit(&[0x59]); // pop rcx (byte offset)
                    self.emit_push_reg(RDX); // save len
                    self.emit_load_var_into(array, RDX, ctx)?; // rdx = base
                    self.emit(&[0x48, 0x01, 0xd1]); // add rcx, rdx (elem addr)
                    self.emit_pop_reg(RDX); // restore len
                    self.emit_store_reg_disp(RCX, 0, RAX, 8);
                    self.emit_store_reg_disp(RCX, 8, RDX, 8);
                } else {
                    let esize = self.layouts.type_size(&elem_ty)?;
                    self.compile_expr(index, ctx, cur_fn, inline_depth)?;
                    self.emit_scale_rax(esize);
                    self.emit(&[0x50]); // push byte offset
                    self.compile_expr(value, ctx, cur_fn, inline_depth)?; // src ptr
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
                            self.compile_stmt(s, ctx, cur_fn, inline_depth)?;
                        }
                    } else {
                        for s in else_body {
                            self.compile_stmt(s, ctx, cur_fn, inline_depth)?;
                        }
                    }
                    ctx.vars = saved_vars;
                    ctx.var_types = saved_var_types;
                    return Ok(());
                }
                let mut false_patches = Vec::new();
                self.emit_jumps_if_false(cond, ctx, cur_fn, inline_depth, &mut false_patches)?;
                for s in then_body {
                    self.compile_stmt(s, ctx, cur_fn, inline_depth)?;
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
                        self.compile_stmt(s, ctx, cur_fn, inline_depth)?;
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
                self.compile_expr(scrutinee, ctx, cur_fn, inline_depth)?;
                self.emit(&[0x50]); // save scrutinee on stack [rsp]
                let saved_vars = ctx.vars.clone();
                let saved_var_types = ctx.var_types.clone();
                let mut end_jumps = Vec::new();
                for arm in arms {
                    ctx.vars = saved_vars.clone();
                    ctx.var_types = saved_var_types.clone();
                    if let Some(ref pat) = arm.pattern {
                        self.emit_match_pattern_tag(pat, ctx, cur_fn, inline_depth)?;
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
                            self.emit(&[0x48, 0x83, 0xc4, 0x08]); // pop saved scrutinee before arm body!
                        }
                        let saved_bind = if is_payload_scrutinee {
                            self.emit_bind_match_arm_payload(arm, ctx)?
                        } else {
                            None
                        };
                        for s in &arm.body {
                            self.compile_stmt(s, ctx, cur_fn, inline_depth)?;
                        }
                        Self::restore_match_arm_binding(ctx, saved_bind);
                        end_jumps.push(self.emit_jmp_placeholder());
                        let next_off = self.code.len();
                        self.patch_rel32(jne_next, next_off);
                    } else {
                        self.emit(&[0x48, 0x83, 0xc4, 0x08]); // pop saved scrutinee
                        for s in &arm.body {
                            self.compile_stmt(s, ctx, cur_fn, inline_depth)?;
                        }
                        end_jumps.push(self.emit_jmp_placeholder());
                    }
                }
                ctx.vars = saved_vars;
                ctx.var_types = saved_var_types;
                // Fallthrough if no wildcard matched: still pop saved scrutinee
                self.emit(&[0x48, 0x83, 0xc4, 0x08]);
                let end_off = self.code.len();
                for j in end_jumps {
                    self.patch_rel32(j, end_off);
                }
            }
            StmtKind::While { cond, body, .. } => {
                let loop_start = self.code.len();
                let mut exit_patches = Vec::new();
                self.emit_jumps_if_false(cond, ctx, cur_fn, inline_depth, &mut exit_patches)?;
                ctx.break_patches.push(Vec::new());
                let saved_vars = ctx.vars.clone();
                let saved_var_types = ctx.var_types.clone();
                for s in body {
                    self.compile_stmt(s, ctx, cur_fn, inline_depth)?;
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
                    self.emit_init_at_dest(sret_dest, &ret_ty, e, ctx, cur_fn, inline_depth)?;
                    self.emit_load_var_into("__word_sret", RAX, ctx)?;
                } else if matches!(ctx.ret_ty, Type::Slice(_)) {
                    self.compile_slice_expr(e, ctx, cur_fn, inline_depth)?;
                } else {
                    let skip_mask = ctx.ret_ty != Type::U8 || self.expr_guaranteed_u8(e, ctx);
                    self.compile_expr(e, ctx, cur_fn, inline_depth)?;
                    if !skip_mask {
                        self.emit_mask_u8_rax();
                    }
                }
                if ctx.inline_ret_patches.is_some() {
                    let jmp = self.emit_jmp_placeholder();
                    ctx.inline_ret_patches.as_mut().unwrap().push(jmp);
                } else {
                    self.emit_epilogue(ctx);
                }
            }
            StmtKind::Expr(e) => {
                self.compile_expr(e, ctx, cur_fn, inline_depth)?;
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
        cur_fn: &str,
        inline_depth: usize,
    ) -> Result<(), String> {
        self.compile_user_call_with_sret(callee, args, None, ctx, cur_fn, inline_depth)
    }

    fn compile_user_call_with_sret(
        &mut self,
        callee: &str,
        args: &[Expr],
        sret_dest: Option<DestAddr>,
        ctx: &mut FnCtx,
        cur_fn: &str,
        inline_depth: usize,
    ) -> Result<(), String> {
        let param_types: Vec<Type> = self
            .fn_map
            .get(callee)
            .map(|f| f.params.iter().map(|p| p.ty.clone()).collect())
            .unwrap_or_default();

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

        if !has_slice_arg && sret_dest.is_none() {
            // Fast path identical to v1.0 for non-slice, non-sret calls (0 binary size regression!)
            let extra_args = args.len().saturating_sub(6);
            let pad_align = extra_args % 2 == 1;
            if pad_align {
                self.emit(&[0x48, 0x83, 0xec, 0x08]);
            }
            for idx in (6..args.len()).rev() {
                self.compile_expr(&args[idx], ctx, cur_fn, inline_depth)?;
                self.emit(&[0x50]);
            }
            let reg_count = args.len().min(6);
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
                    self.compile_expr(a, ctx, cur_fn, inline_depth)?;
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

        // General path supporting optional sret (slot 0) + Slice<T> (2-word fat pointer) args at ANY position!
        if total_slots <= 6 {
            if let Some(dest) = sret_dest {
                self.emit_lea_dest(RAX, dest);
                self.emit(&[0x50]); // push sret ptr (slot 0)
            }
            for (i, a) in args.iter().enumerate() {
                if matches!(param_types.get(i), Some(Type::Slice(_))) {
                    self.compile_slice_expr(a, ctx, cur_fn, inline_depth)?;
                    self.emit(&[0x50, 0x52]); // push rax (slot k = ptr); push rdx (slot k+1 = len)
                } else {
                    self.compile_expr(a, ctx, cur_fn, inline_depth)?;
                    self.emit(&[0x50]);
                }
            }
            for idx in (0..total_slots).rev() {
                self.emit_pop_reg(ABI_ARG_REGS[idx]);
            }
            self.emit_call_placeholder(callee);
        } else {
            // Allocate 16-byte aligned staging buffer for all N slots so left-to-right eval works cleanly!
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
                    self.compile_slice_expr(a, ctx, cur_fn, inline_depth)?;
                    self.emit(&[0x48, 0x89, 0x84, 0x24]);
                    self.emit_i32(slot * 8);
                    self.emit(&[0x48, 0x89, 0x94, 0x24]);
                    self.emit_i32((slot + 1) * 8);
                    slot += 2;
                } else {
                    self.compile_expr(a, ctx, cur_fn, inline_depth)?;
                    self.emit(&[0x48, 0x89, 0x84, 0x24]);
                    self.emit_i32(slot * 8);
                    slot += 1;
                }
            }
            for idx in 0..6 {
                self.emit_pop_reg(ABI_ARG_REGS[idx]);
            }
            self.emit_call_placeholder(callee);
            let remaining = alloc_bytes - 48;
            if remaining > 0 {
                self.emit(&[0x48, 0x81, 0xc4]);
                self.emit_u32(remaining);
            }
        }
        Ok(())
    }

    fn compile_expr(
        &mut self,
        expr: &Expr,
        ctx: &mut FnCtx,
        cur_fn: &str,
        inline_depth: usize,
    ) -> Result<(), String> {
        if let Some(cv) = self.try_eval_const(expr, ctx) {
            self.emit_mov_rax_imm64(cv);
            return Ok(());
        }
        match &expr.kind {
            ExprKind::Int(n) => self.emit_mov_rax_imm64(*n),
            ExprKind::Bool(b) => self.emit_mov_rax_imm64(if *b { 1 } else { 0 }),
            ExprKind::Str(s) => {
                let off = self.intern_string(s);
                self.emit(&[0x48, 0x8d, 0x05]); // lea rax, [rip + disp32] (PIE, 7 bytes)
                let pos = self.code.len();
                self.emit_i32(0);
                self.str_fixups.push((pos, off));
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
                            "codegen: missing temp slot for payload enum {}::{}",
                            enum_name, variant
                        )
                    })?;
                    self.emit_init_at_dest(
                        DestAddr::Rbp(disp),
                        &Type::Enum(enum_name.clone()),
                        expr,
                        ctx,
                        cur_fn,
                        inline_depth,
                    )?;
                    self.emit_lea_rbp(RAX, disp);
                } else {
                    let tag = self
                        .enums
                        .get(enum_name)
                        .and_then(|m| m.get(variant))
                        .copied()
                        .ok_or_else(|| {
                            format!("codegen: unknown variant {}::{}", enum_name, variant)
                        })?;
                    self.emit_mov_rax_imm64(tag);
                }
            }
            ExprKind::Var(name) => self.emit_load_var_into(name, RAX, ctx)?,
            ExprKind::FieldAccess(_, _) => {
                let (root, fields) = flatten_field_access(expr);
                let root_ty = self
                    .infer_expr_type(root, ctx)
                    .ok_or_else(|| "codegen: cannot infer type of field access base".to_string())?;

                // Fast path: `s.len` or `s.ptr` on ANY Slice expression (including `slice.sub(...).len`!)
                if matches!(root_ty, Type::Slice(_)) && fields.len() == 1 {
                    match fields[0].as_str() {
                        "len" => {
                            if let ExprKind::Var(vname) = &root.kind {
                                if let Some(VarLoc::LocalSlice(disp)) = ctx.vars.get(vname) {
                                    self.emit_load_rbp(RAX, *disp + 8, 8);
                                    return Ok(());
                                }
                            }
                            self.compile_slice_expr(root, ctx, cur_fn, inline_depth)?;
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
                            self.compile_slice_expr(root, ctx, cur_fn, inline_depth)?;
                            return Ok(());
                        }
                        other => {
                            return Err(format!("codegen: Slice has no field '{}'", other));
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

                // General root (e.g. `arr[i].field.sub`)
                if let ExprKind::Index(arr, idx) = &root.kind {
                    let arr_ty = self.infer_expr_type(arr, ctx).ok_or_else(|| {
                        "codegen: cannot infer array type for indexed field access".to_string()
                    })?;
                    let elem_size = self.layouts.type_size(&root_ty)?;
                    self.compile_expr(idx, ctx, cur_fn, inline_depth)?;
                    self.emit_scale_rax(elem_size);
                    self.emit(&[0x50]);
                    self.emit_base_ptr_of_indexable(arr, &arr_ty, ctx, cur_fn, inline_depth)?;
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

                self.compile_expr(root, ctx, cur_fn, inline_depth)?;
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
                self.compile_expr(inner, ctx, cur_fn, inline_depth)?;
                self.emit(&[0x48, 0xf7, 0xd8]);
            }
            ExprKind::UnOp(UnOp::Not, inner) => {
                self.compile_expr(inner, ctx, cur_fn, inline_depth)?;
                self.emit(&[0x48, 0x85, 0xc0, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0]);
            }
            ExprKind::BinOp(BinOp::And, l, r) => {
                self.compile_expr(l, ctx, cur_fn, inline_depth)?;
                self.emit(&[0x48, 0x85, 0xc0]);
                let jz = self.emit_jz_placeholder();
                self.compile_expr(r, ctx, cur_fn, inline_depth)?;
                self.emit(&[0x48, 0x85, 0xc0, 0x0f, 0x95, 0xc0, 0x48, 0x0f, 0xb6, 0xc0]);
                let end = self.code.len();
                self.patch_rel32(jz, end);
            }
            ExprKind::BinOp(BinOp::Or, l, r) => {
                self.compile_expr(l, ctx, cur_fn, inline_depth)?;
                self.emit(&[0x48, 0x85, 0xc0]);
                let jnz = self.emit_jnz_placeholder();
                self.compile_expr(r, ctx, cur_fn, inline_depth)?;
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
                    if self.try_compile_binop_imm(*op, l, imm, ctx, cur_fn, inline_depth)? {
                        return Ok(());
                    }
                }
                if let ExprKind::Var(rv) = &r.kind {
                    if let Some(VarLoc::Reg(rr)) = ctx.vars.get(rv).cloned() {
                        if self.try_compile_binop_reg(*op, l, rr, ctx, cur_fn, inline_depth)? {
                            return Ok(());
                        }
                    }
                    if let Some(VarLoc::Scalar(disp)) = ctx.vars.get(rv).cloned() {
                        if self.try_compile_binop_mem(*op, l, disp, ctx, cur_fn, inline_depth)? {
                            return Ok(());
                        }
                    }
                }

                self.compile_expr(l, ctx, cur_fn, inline_depth)?;
                self.emit(&[0x50]);
                self.compile_expr(r, ctx, cur_fn, inline_depth)?;
                self.emit(&[0x59]);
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
                // ZERO BOUNDS CHECKS (SMT-proven) + 1-byte stride for u8 / 8-byte stride for i64!
                let arr_ty = self.infer_expr_type(arr, ctx);
                let elem_ty = match &arr_ty {
                    Some(Type::Array(e, _)) | Some(Type::Slice(e)) => (**e).clone(),
                    _ => Type::I64,
                };
                if elem_ty == Type::U8 {
                    self.compile_expr(idx, ctx, cur_fn, inline_depth)?;
                    if let ExprKind::Var(aname) = &arr.kind {
                        match ctx.vars.get(aname).cloned() {
                            Some(VarLoc::Reg(r)) if r.code != 5 => {
                                // movzx rax, byte [r + rax]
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
                                self.emit(&[0x48, 0x0f, 0xb6, 0x04, 0x01]); // movzx rax, byte [rcx + rax]
                            }
                        }
                    } else {
                        self.emit(&[0x50]); // push idx
                        let ty = arr_ty.unwrap_or(Type::Slice(Box::new(Type::U8)));
                        self.emit_base_ptr_of_indexable(arr, &ty, ctx, cur_fn, inline_depth)?;
                        self.emit(&[0x59, 0x48, 0x0f, 0xb6, 0x04, 0x08]); // pop rcx; movzx rax, byte [rax + rcx]
                    }
                } else if self.layouts.is_scalar8_type(&elem_ty) {
                    self.compile_expr(idx, ctx, cur_fn, inline_depth)?;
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
                        self.emit(&[0x50]); // push idx
                        let ty = arr_ty.unwrap_or(Type::Slice(Box::new(Type::I64)));
                        self.emit_base_ptr_of_indexable(arr, &ty, ctx, cur_fn, inline_depth)?;
                        self.emit(&[0x59, 0x48, 0x8b, 0x04, 0xc8]); // pop rcx; mov rax, [rax + rcx*8]
                    }
                } else {
                    // Aggregate element (Struct/Array): return element address
                    let esize = self.layouts.type_size(&elem_ty)?;
                    self.compile_expr(idx, ctx, cur_fn, inline_depth)?;
                    self.emit_scale_rax(esize);
                    self.emit(&[0x50]);
                    let ty = arr_ty.unwrap_or(Type::Array(Box::new(elem_ty), 0));
                    self.emit_base_ptr_of_indexable(arr, &ty, ctx, cur_fn, inline_depth)?;
                    self.emit(&[0x59, 0x48, 0x01, 0xc8]); // pop rcx; add rax, rcx
                }
            }
            ExprKind::Call { callee, args } => {
                if self.is_baremetal && is_linux_only_builtin(callee) {
                    return Err(format!(
                        "codegen (baremetal-x64): Linux-only intrinsic '{}' is forbidden on bare-metal target",
                        callee
                    ));
                }

                // Slice builtins returning scalars / unit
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
                    self.compile_slice_expr(&args[0], ctx, cur_fn, inline_depth)?;
                    self.emit_mov_reg_reg(RAX, RDX);
                    return Ok(());
                }
                if callee == "slice.ptr" && args.len() == 1 {
                    self.compile_slice_expr(&args[0], ctx, cur_fn, inline_depth)?;
                    return Ok(());
                }
                if callee == "slice.load_u8" && args.len() == 2 {
                    self.compile_slice_expr(&args[0], ctx, cur_fn, inline_depth)?;
                    if self.try_eval_simple_into(&args[1], RCX, ctx) {
                        self.emit(&[0x48, 0x0f, 0xb6, 0x04, 0x08]); // movzx rax, byte [rax + rcx]
                        return Ok(());
                    }
                    self.emit(&[0x50]); // push s.ptr
                    self.compile_expr(&args[1], ctx, cur_fn, inline_depth)?;
                    self.emit(&[0x59, 0x48, 0x0f, 0xb6, 0x04, 0x01]); // pop rcx; movzx rax, byte [rcx + rax]
                    return Ok(());
                }
                if callee == "slice.store_u8" && args.len() == 3 {
                    self.compile_slice_expr(&args[0], ctx, cur_fn, inline_depth)?;
                    self.emit(&[0x50]); // push s.ptr
                    self.compile_expr(&args[1], ctx, cur_fn, inline_depth)?;
                    self.emit(&[0x50]); // push idx
                    self.compile_expr(&args[2], ctx, cur_fn, inline_depth)?;
                    self.emit(&[0x59, 0x5a, 0x88, 0x04, 0x0a]); // pop rcx; pop rdx; mov byte [rdx + rcx], al
                    return Ok(());
                }
                if callee == "slice.load_i64" && args.len() == 2 {
                    self.compile_slice_expr(&args[0], ctx, cur_fn, inline_depth)?;
                    if self.try_eval_simple_into(&args[1], RCX, ctx) {
                        self.emit(&[0x48, 0x8b, 0x04, 0xc8]); // mov rax, [rax + rcx*8]
                        return Ok(());
                    }
                    self.emit(&[0x50]);
                    self.compile_expr(&args[1], ctx, cur_fn, inline_depth)?;
                    self.emit(&[0x59, 0x48, 0x8b, 0x04, 0xc1]); // pop rcx; mov rax, [rcx + rax*8]
                    return Ok(());
                }
                if callee == "slice.store_i64" && args.len() == 3 {
                    self.compile_slice_expr(&args[0], ctx, cur_fn, inline_depth)?;
                    self.emit(&[0x50]);
                    self.compile_expr(&args[1], ctx, cur_fn, inline_depth)?;
                    self.emit(&[0x50]);
                    self.compile_expr(&args[2], ctx, cur_fn, inline_depth)?;
                    self.emit(&[0x59, 0x5a, 0x48, 0x89, 0x04, 0xca]); // pop rcx; pop rdx; mov [rdx + rcx*8], rax
                    return Ok(());
                }
                if matches!(
                    callee.as_str(),
                    "slice.from_buf" | "slice.from_array" | "slice.from_str" | "slice.sub"
                ) {
                    self.compile_slice_expr(expr, ctx, cur_fn, inline_depth)?;
                    return Ok(());
                }

                if matches!(
                    callee.as_str(),
                    "wrapping_add" | "wrapping_sub" | "wrapping_mul"
                ) && args.len() == 2
                {
                    self.compile_expr(&args[0], ctx, cur_fn, inline_depth)?;
                    if self.try_eval_simple_into(&args[1], RCX, ctx) {
                        match callee.as_str() {
                            "wrapping_add" => self.emit(&[0x48, 0x01, 0xc8]),
                            "wrapping_sub" => self.emit(&[0x48, 0x29, 0xc8]),
                            _ => self.emit(&[0x48, 0x0f, 0xaf, 0xc1]),
                        }
                        return Ok(());
                    }
                    self.emit(&[0x50]);
                    self.compile_expr(&args[1], ctx, cur_fn, inline_depth)?;
                    self.emit(&[0x48, 0x89, 0xc1, 0x58]);
                    match callee.as_str() {
                        "wrapping_add" => self.emit(&[0x48, 0x01, 0xc8]),
                        "wrapping_sub" => self.emit(&[0x48, 0x29, 0xc8]),
                        _ => self.emit(&[0x48, 0x0f, 0xaf, 0xc1]),
                    }
                    return Ok(());
                }
                if (callee == "min" || callee == "max" || callee == "sat_sub") && args.len() == 2 {
                    self.compile_expr(&args[0], ctx, cur_fn, inline_depth)?;
                    if self.try_eval_simple_into(&args[1], RCX, ctx) {
                        if callee == "min" {
                            self.emit(&[0x48, 0x39, 0xc8, 0x48, 0x0f, 0x4f, 0xc1]);
                        } else if callee == "max" {
                            self.emit(&[0x48, 0x39, 0xc8, 0x48, 0x0f, 0x4c, 0xc1]);
                        } else {
                            // sub rax, rcx; mov ecx, 0 (preserves RFLAGS!); cmovl rax, rcx
                            self.emit(&[0x48, 0x29, 0xc8, 0xb9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x0f, 0x4c, 0xc1]);
                        }
                        return Ok(());
                    }
                    self.emit(&[0x50]);
                    self.compile_expr(&args[1], ctx, cur_fn, inline_depth)?;
                    self.emit(&[0x59]);
                    if callee == "min" {
                        self.emit(&[0x48, 0x39, 0xc1, 0x48, 0x0f, 0x4c, 0xc1]);
                    } else if callee == "max" {
                        self.emit(&[0x48, 0x39, 0xc1, 0x48, 0x0f, 0x4f, 0xc1]);
                    } else {
                        // sub rcx, rax; mov eax, 0 (preserves RFLAGS!); cmovge rax, rcx
                        self.emit(&[0x48, 0x29, 0xc1, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x0f, 0x4d, 0xc1]);
                    }
                    return Ok(());
                }
                if callee == "str.ptr" && args.len() == 1 {
                    if let Some(s) = self.resolve_str_literal(&args[0], ctx).map(|s| s.to_string())
                    {
                        let off = self.intern_string(&s);
                        self.emit(&[0x48, 0x8d, 0x05]);
                        let pos = self.code.len();
                        self.emit_i32(0);
                        self.str_fixups.push((pos, off));
                        return Ok(());
                    }
                    self.compile_expr(&args[0], ctx, cur_fn, inline_depth)?;
                    return Ok(());
                }
                if callee == "str.len" && args.len() == 1 {
                    if let Some(s) = self.resolve_str_literal(&args[0], ctx) {
                        self.emit_mov_rax_imm64(s.len() as i64);
                        return Ok(());
                    }
                    return Err("str.len expects a string literal or const string".to_string());
                }
                // Bare-metal hardware intrinsics (`eff { hw }`)
                if callee == "hw.rdtsc" {
                    self.emit(&[0x0f, 0x31, 0x48, 0xc1, 0xe2, 0x20, 0x48, 0x09, 0xd0]);
                    return Ok(());
                }
                if callee == "hw.mmio_read64" && args.len() == 1 {
                    self.compile_expr(&args[0], ctx, cur_fn, inline_depth)?;
                    self.emit(&[0x48, 0x8b, 0x00]); // mov rax, [rax]
                    return Ok(());
                }
                if callee == "hw.mmio_write64" && args.len() == 2 {
                    self.compile_expr(&args[0], ctx, cur_fn, inline_depth)?;
                    self.emit(&[0x50]);
                    self.compile_expr(&args[1], ctx, cur_fn, inline_depth)?;
                    self.emit(&[0x59, 0x48, 0x89, 0x01]); // pop rcx; mov [rcx], rax
                    return Ok(());
                }

                if callee == "io.println" || callee == "io.print" || callee == "io.print_i64" {
                    if let Some(arg) = args.first() {
                        self.compile_expr(arg, ctx, cur_fn, inline_depth)?;
                        self.emit(&[0x48, 0x89, 0xc7]);
                        let nl = if callee == "io.println" { 1 } else { 0 };
                        self.emit(&[0x48, 0xc7, 0xc6]);
                        self.emit_u32(nl);
                        self.emit_call_placeholder("__word_print_i64");
                    }
                    return Ok(());
                }
                if callee == "io.write_str" && args.len() == 1 {
                    if let Some(s) = self.resolve_str_literal(&args[0], ctx).map(|s| s.to_string())
                    {
                        let off = self.intern_string(&s);
                        self.emit(&[0x48, 0x8d, 0x35]); // lea rsi, [rip + disp32]
                        let pos = self.code.len();
                        self.emit_i32(0);
                        self.str_fixups.push((pos, off));
                        self.emit_mov_reg_imm64(RDX, s.len() as i64);
                        self.emit(&[0xbf, 0x01, 0x00, 0x00, 0x00]); // mov edi, 1 (stdout)
                        self.emit(&[0xb8, 0x01, 0x00, 0x00, 0x00]); // mov eax, 1 (sys_write)
                        self.emit(&[0x0f, 0x05]); // syscall
                        return Ok(());
                    }
                    return Err("1-arg io.write_str expects a string literal or const string (or use 2-arg io.write_str(ptr, len))".to_string());
                }
                if callee == "io.write_str" && args.len() == 2 {
                    self.compile_expr(&args[0], ctx, cur_fn, inline_depth)?;
                    self.emit(&[0x50]);
                    self.compile_expr(&args[1], ctx, cur_fn, inline_depth)?;
                    self.emit(&[0x48, 0x89, 0xc2, 0x5e]);
                    self.emit(&[0xbf, 0x01, 0x00, 0x00, 0x00]); // mov edi, 1
                    self.emit(&[0xb8, 0x01, 0x00, 0x00, 0x00, 0x0f, 0x05]); // mov eax, 1; syscall
                    return Ok(());
                }
                if callee == "io.write_slice" && args.len() == 2 {
                    self.compile_expr(&args[0], ctx, cur_fn, inline_depth)?;
                    self.emit(&[0x50]); // push fd
                    self.compile_slice_expr(&args[1], ctx, cur_fn, inline_depth)?;
                    // rax = ptr, rdx = len
                    self.emit(&[0x48, 0x89, 0xc6, 0x5f]); // mov rsi, rax; pop rdi (fd)
                    self.emit(&[0xb8, 0x01, 0x00, 0x00, 0x00, 0x0f, 0x05]); // mov eax, 1 (sys_write); syscall
                    return Ok(());
                }
                if callee == "io.write" && args.len() == 3 {
                    self.compile_expr(&args[0], ctx, cur_fn, inline_depth)?;
                    self.emit(&[0x50]); // push fd
                    self.compile_expr(&args[1], ctx, cur_fn, inline_depth)?;
                    self.emit(&[0x50]); // push ptr
                    self.compile_expr(&args[2], ctx, cur_fn, inline_depth)?;
                    self.emit(&[0x48, 0x89, 0xc2, 0x5e, 0x5f]); // mov rdx, rax; pop rsi; pop rdi
                    self.emit(&[0xb8, 0x01, 0x00, 0x00, 0x00, 0x0f, 0x05]); // mov eax, 1; syscall
                    return Ok(());
                }
                if callee == "clock.now_ns" {
                    self.emit(&[0x48, 0x83, 0xec, 0x10]);
                    self.emit(&[0x48, 0xc7, 0xc0, 0xe4, 0x00, 0x00, 0x00]);
                    self.emit(&[0x48, 0xc7, 0xc7, 0x01, 0x00, 0x00, 0x00]);
                    self.emit(&[0x48, 0x89, 0xe6, 0x0f, 0x05]);
                    self.emit(&[0x48, 0x8b, 0x04, 0x24, 0x48, 0x69, 0xc0]);
                    self.emit_u32(1_000_000_000);
                    self.emit(&[0x48, 0x03, 0x44, 0x24, 0x08, 0x48, 0x83, 0xc4, 0x10]);
                    return Ok(());
                }
                if callee == "mem.alloc" && args.len() == 1 {
                    self.compile_expr(&args[0], ctx, cur_fn, inline_depth)?;
                    self.emit(&[0x48, 0x89, 0xc6, 0x31, 0xff]);
                    self.emit(&[0x48, 0xc7, 0xc2, 0x03, 0x00, 0x00, 0x00]);
                    self.emit(&[0x49, 0xc7, 0xc2, 0x22, 0x00, 0x00, 0x00]);
                    self.emit(&[0x49, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff]);
                    self.emit(&[
                        0x4d, 0x31, 0xc9, 0x48, 0xc7, 0xc0, 0x09, 0x00, 0x00, 0x00, 0x0f, 0x05,
                    ]);
                    // Fail-closed runtime check for Linux mmap error [-4095, -1]!
                    self.emit(&[0x48, 0x3d, 0x00, 0xf0, 0xff, 0xff, 0x72, 0x0c]);
                    self.emit(&[
                        0xbf, 0x89, 0x00, 0x00, 0x00, 0xb8, 0x3c, 0x00, 0x00, 0x00, 0x0f, 0x05,
                    ]);
                    return Ok(());
                }
                if callee == "mem.free" && args.len() == 2 {
                    self.compile_expr(&args[0], ctx, cur_fn, inline_depth)?;
                    self.emit(&[0x50]); // push ptr
                    self.compile_expr(&args[1], ctx, cur_fn, inline_depth)?;
                    self.emit(&[0x48, 0x89, 0xc6, 0x5f]); // mov rsi, rax (len); pop rdi (ptr)
                    self.emit(&[0xb8, 0x0b, 0x00, 0x00, 0x00, 0x0f, 0x05]); // mov eax, 11 (sys_munmap); syscall
                    return Ok(());
                }
                if callee == "mem.load_u8" && args.len() == 2 {
                    self.compile_expr(&args[0], ctx, cur_fn, inline_depth)?;
                    if self.try_eval_simple_into(&args[1], RCX, ctx) {
                        self.emit(&[0x48, 0x0f, 0xb6, 0x04, 0x08]);
                        return Ok(());
                    }
                    self.emit(&[0x50]);
                    self.compile_expr(&args[1], ctx, cur_fn, inline_depth)?;
                    self.emit(&[0x59, 0x48, 0x0f, 0xb6, 0x04, 0x01]);
                    return Ok(());
                }
                if callee == "mem.store_u8" && args.len() == 3 {
                    self.compile_expr(&args[0], ctx, cur_fn, inline_depth)?;
                    self.emit(&[0x50]);
                    self.compile_expr(&args[1], ctx, cur_fn, inline_depth)?;
                    self.emit(&[0x50]);
                    self.compile_expr(&args[2], ctx, cur_fn, inline_depth)?;
                    self.emit(&[0x59, 0x5a, 0x88, 0x04, 0x0a]);
                    return Ok(());
                }
                if (callee == "mem.load_u64" || callee == "mem.load_i64") && args.len() == 2 {
                    self.compile_expr(&args[0], ctx, cur_fn, inline_depth)?;
                    if self.try_eval_simple_into(&args[1], RCX, ctx) {
                        self.emit(&[0x48, 0x8b, 0x04, 0x08]);
                        return Ok(());
                    }
                    self.emit(&[0x50]);
                    self.compile_expr(&args[1], ctx, cur_fn, inline_depth)?;
                    self.emit(&[0x59, 0x48, 0x8b, 0x04, 0x01]);
                    return Ok(());
                }
                if (callee == "mem.store_u64" || callee == "mem.store_i64") && args.len() == 3 {
                    self.compile_expr(&args[0], ctx, cur_fn, inline_depth)?;
                    self.emit(&[0x50]);
                    self.compile_expr(&args[1], ctx, cur_fn, inline_depth)?;
                    self.emit(&[0x50]);
                    self.compile_expr(&args[2], ctx, cur_fn, inline_depth)?;
                    self.emit(&[0x59, 0x5a, 0x48, 0x89, 0x04, 0x0a]);
                    return Ok(());
                }
                if callee == "os.argc" {
                    self.emit(&[0x48, 0x8d, 0x05]);
                    let pos = self.code.len();
                    self.emit_i32(0);
                    self.bss_fixups.push(pos);
                    self.emit(&[0x48, 0x8b, 0x00, 0x48, 0x8b, 0x00]);
                    return Ok(());
                }
                if callee == "os.argv" && args.len() == 1 {
                    self.compile_expr(&args[0], ctx, cur_fn, inline_depth)?;
                    self.emit(&[0x48, 0x8d, 0x0d]);
                    let pos = self.code.len();
                    self.emit_i32(0);
                    self.bss_fixups.push(pos);
                    self.emit(&[0x48, 0x8b, 0x09, 0x48, 0x8b, 0x44, 0xc1, 0x08]);
                    return Ok(());
                }
                if callee == "os.envp" {
                    self.emit(&[0x48, 0x8d, 0x0d]);
                    let pos = self.code.len();
                    self.emit_i32(0);
                    self.bss_fixups.push(pos);
                    self.emit(&[
                        0x48, 0x8b, 0x09, 0x48, 0x8b, 0x01, 0x48, 0x8d, 0x44, 0xc1, 0x10,
                    ]);
                    return Ok(());
                }
                if callee == "os.syscall6" && args.len() == 7 {
                    for a in args {
                        self.compile_expr(a, ctx, cur_fn, inline_depth)?;
                        self.emit(&[0x50]);
                    }
                    self.emit(&[
                        0x41, 0x59, 0x41, 0x58, 0x41, 0x5a, 0x5a, 0x5e, 0x5f, 0x58, 0x0f, 0x05,
                    ]);
                    return Ok(());
                }
                // POSIX fs.* / net.* / os.exec_sh Linux x86-64 syscalls
                if callee == "fs.open" && args.len() == 3 {
                    self.compile_slice_expr(&args[0], ctx, cur_fn, inline_depth)?;
                    self.emit(&[0x50, 0x52]); // push ptr; push len
                    self.compile_expr(&args[1], ctx, cur_fn, inline_depth)?;
                    self.emit(&[0x50]); // push flags
                    self.compile_expr(&args[2], ctx, cur_fn, inline_depth)?;
                    self.emit_mov_reg_reg(RCX, RAX); // mode
                    self.emit(&[0x5a, 0x5e, 0x5f]); // pop rdx (flags); pop rsi (len); pop rdi (ptr)
                    self.emit_call_placeholder("__word_fs_open");
                    return Ok(());
                }
                if callee == "fs.read" && args.len() == 2 {
                    self.compile_expr(&args[0], ctx, cur_fn, inline_depth)?;
                    self.emit(&[0x50]); // push fd
                    self.compile_slice_expr(&args[1], ctx, cur_fn, inline_depth)?;
                    self.emit(&[0x48, 0x89, 0xc6, 0x5f, 0x31, 0xc0, 0x0f, 0x05]); // mov rsi, rax; pop rdi; xor eax, eax (SYS_READ=0); syscall
                    return Ok(());
                }
                if callee == "fs.write" && args.len() == 2 {
                    self.compile_expr(&args[0], ctx, cur_fn, inline_depth)?;
                    self.emit(&[0x50]); // push fd
                    self.compile_slice_expr(&args[1], ctx, cur_fn, inline_depth)?;
                    self.emit(&[0x48, 0x89, 0xc6, 0x5f, 0xb8, 1, 0, 0, 0, 0x0f, 0x05]); // mov rsi, rax; pop rdi; mov eax, 1 (SYS_WRITE); syscall
                    return Ok(());
                }
                if (callee == "fs.close" || callee == "net.close") && args.len() == 1 {
                    self.compile_expr(&args[0], ctx, cur_fn, inline_depth)?;
                    self.emit(&[0x48, 0x89, 0xc7, 0xb8, 3, 0, 0, 0, 0x0f, 0x05]); // mov rdi, rax; mov eax, 3 (SYS_CLOSE); syscall
                    return Ok(());
                }
                if callee == "net.tcp_listen" && args.len() == 1 {
                    self.compile_expr(&args[0], ctx, cur_fn, inline_depth)?;
                    self.emit_mov_reg_reg(RDI, RAX);
                    self.emit_call_placeholder("__word_net_tcp_listen");
                    return Ok(());
                }
                if callee == "net.tcp_accept" && args.len() == 1 {
                    self.compile_expr(&args[0], ctx, cur_fn, inline_depth)?;
                    self.emit(&[
                        0x48, 0x89, 0xc7, 0x31, 0xf6, 0x31, 0xd2, 0xb8, 43, 0, 0, 0, 0x0f, 0x05,
                    ]); // accept(rdi, 0, 0)
                    return Ok(());
                }
                if callee == "net.tcp_connect" && args.len() == 2 {
                    self.compile_expr(&args[0], ctx, cur_fn, inline_depth)?;
                    self.emit(&[0x50]); // push ip_packed
                    self.compile_expr(&args[1], ctx, cur_fn, inline_depth)?;
                    self.emit_mov_reg_reg(RSI, RAX); // port
                    self.emit(&[0x5f]); // pop rdi (ip_packed)
                    self.emit_call_placeholder("__word_net_tcp_connect");
                    return Ok(());
                }
                if callee == "net.send" && args.len() == 2 {
                    self.compile_expr(&args[0], ctx, cur_fn, inline_depth)?;
                    self.emit(&[0x50]); // push fd
                    self.compile_slice_expr(&args[1], ctx, cur_fn, inline_depth)?;
                    self.emit(&[
                        0x48, 0x89, 0xc6, 0x5f, 0x45, 0x31, 0xd2, 0x45, 0x31, 0xc0, 0x45, 0x31,
                        0xc9, 0xb8, 44, 0, 0, 0, 0x0f, 0x05,
                    ]); // sendto(fd, ptr, len, 0, 0, 0)
                    return Ok(());
                }
                if callee == "net.recv" && args.len() == 2 {
                    self.compile_expr(&args[0], ctx, cur_fn, inline_depth)?;
                    self.emit(&[0x50]); // push fd
                    self.compile_slice_expr(&args[1], ctx, cur_fn, inline_depth)?;
                    self.emit(&[
                        0x48, 0x89, 0xc6, 0x5f, 0x45, 0x31, 0xd2, 0x45, 0x31, 0xc0, 0x45, 0x31,
                        0xc9, 0xb8, 45, 0, 0, 0, 0x0f, 0x05,
                    ]); // recvfrom(fd, ptr, len, 0, 0, 0)
                    return Ok(());
                }
                if callee == "os.exec_sh" && args.len() == 1 {
                    self.compile_slice_expr(&args[0], ctx, cur_fn, inline_depth)?;
                    self.emit_mov_reg_reg(RDI, RAX); // cmd_ptr
                    self.emit_mov_reg_reg(RSI, RDX); // cmd_len
                    self.emit_call_placeholder("__word_os_exec_sh");
                    return Ok(());
                }

                // Pure function inlining
                if let Some(target_fn) = self.can_inline_callee(callee, cur_fn, inline_depth) {
                    if target_fn.params.len() == args.len() && !ctx.is_leaf_noframe {
                        let prefix = format!("__inl{}_{}_", inline_depth, callee);
                        let saved_vars = ctx.vars.clone();
                        let saved_types = ctx.var_types.clone();
                        let saved_ret_ty = ctx.ret_ty.clone();
                        let saved_patches = ctx.inline_ret_patches.take();

                        let mut new_bindings: Vec<(String, VarLoc, Type)> = Vec::new();
                        for (p, arg) in target_fn.params.iter().zip(args.iter()) {
                            let slot_key = format!("{}{}", prefix, p.name);
                            let param_immutable = !var_assigned_in_stmts(&target_fn.body, &p.name);
                            if param_immutable {
                                if let Some(cv) = self.try_eval_const(arg, ctx) {
                                    new_bindings.push((
                                        p.name.clone(),
                                        VarLoc::Const(cv),
                                        p.ty.clone(),
                                    ));
                                    continue;
                                }
                                if let ExprKind::Var(av) = &arg.kind {
                                    if let Some(loc) = saved_vars.get(av).cloned() {
                                        new_bindings.push((p.name.clone(), loc, p.ty.clone()));
                                        continue;
                                    }
                                }
                            }
                            let loc = saved_vars
                                .get(&slot_key)
                                .cloned()
                                .expect("preallocated inline param slot");
                            self.compile_expr(arg, ctx, cur_fn, inline_depth)?;
                            match &loc {
                                VarLoc::Reg(r) => self.emit_mov_reg_rax(*r),
                                VarLoc::Scalar(disp) => self.emit_store_rbp(*disp, RAX, 8),
                                _ => {}
                            }
                            new_bindings.push((p.name.clone(), loc, p.ty.clone()));
                        }

                        let callee_locals = collect_local_names(&target_fn.body);
                        let callee_is_pure_leaf =
                            !stmts_have_calls_or_arrays_or_div(
                                &target_fn.body,
                                &self.layouts,
                                &self.consts,
                            )
                                && inline_depth == 0
                                && callee_locals.len() <= 2;
                        for (idx, lname) in callee_locals.iter().enumerate() {
                            if callee_is_pure_leaf {
                                new_bindings.push((
                                    lname.clone(),
                                    VarLoc::Reg(CALLER_SCRATCH_REGS[idx]),
                                    Type::I64,
                                ));
                            } else {
                                let slot_key = format!("{}{}", prefix, lname);
                                if let Some(loc) = saved_vars.get(&slot_key).cloned() {
                                    new_bindings.push((lname.clone(), loc, Type::I64));
                                }
                            }
                        }

                        for (k, v, t) in new_bindings {
                            ctx.vars.insert(k.clone(), v);
                            ctx.var_types.insert(k, t);
                        }
                        ctx.ret_ty = target_fn.ret_ty.clone();
                        ctx.inline_ret_patches = Some(Vec::new());
                        for s in &target_fn.body {
                            self.compile_stmt(s, ctx, &target_fn.name, inline_depth + 1)?;
                        }
                        let exit_off = self.code.len();
                        let patches = ctx.inline_ret_patches.take().unwrap();
                        for p in patches {
                            self.patch_rel32(p, exit_off);
                        }
                        ctx.vars = saved_vars;
                        ctx.var_types = saved_types;
                        ctx.ret_ty = saved_ret_ty;
                        ctx.inline_ret_patches = saved_patches;
                        return Ok(());
                    }
                }

                let callee_has_sret = self
                    .fn_map
                    .get(callee)
                    .is_some_and(|f| self.layouts.is_aggregate_type(&f.ret_ty));
                if callee_has_sret {
                    let key = expr as *const Expr as usize;
                    let disp = *ctx.temp_slots.get(&key).ok_or_else(|| {
                        format!("codegen: missing sret temp slot for call '{}'", callee)
                    })?;
                    self.compile_user_call_with_sret(
                        callee,
                        args,
                        Some(DestAddr::Rbp(disp)),
                        ctx,
                        cur_fn,
                        inline_depth,
                    )?;
                } else {
                    self.compile_user_call(callee, args, ctx, cur_fn, inline_depth)?;
                }
            }
            ExprKind::ArrayRepeatConst(_, name) => {
                return Err(format!(
                    "codegen: unresolved ArrayRepeatConst length constant '{}'",
                    name
                ));
            }
            ExprKind::StructLit { name, .. } => {
                let key = expr as *const Expr as usize;
                let disp = *ctx.temp_slots.get(&key).ok_or_else(|| {
                    format!("codegen: missing temp slot for struct literal '{}'", name)
                })?;
                self.emit_init_at_dest(
                    DestAddr::Rbp(disp),
                    &Type::Struct(name.clone()),
                    expr,
                    ctx,
                    cur_fn,
                    inline_depth,
                )?;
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
        cur_fn: &str,
        inline_depth: usize,
    ) -> Result<bool, String> {
        let fits32 = imm >= i32::MIN as i64 && imm <= i32::MAX as i64;
        match op {
            BinOp::Add if fits32 => {
                self.compile_expr(l, ctx, cur_fn, inline_depth)?;
                if imm != 0 {
                    self.emit(&[0x48, 0x05]);
                    self.emit_i32(imm as i32);
                }
                Ok(true)
            }
            BinOp::Sub if fits32 => {
                self.compile_expr(l, ctx, cur_fn, inline_depth)?;
                if imm != 0 {
                    self.emit(&[0x48, 0x2d]);
                    self.emit_i32(imm as i32);
                }
                Ok(true)
            }
            BinOp::Mul => {
                self.compile_expr(l, ctx, cur_fn, inline_depth)?;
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
                self.compile_expr(l, ctx, cur_fn, inline_depth)?;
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
                self.compile_expr(l, ctx, cur_fn, inline_depth)?;
                self.emit(&[0x48, 0x25]);
                self.emit_i32(imm as i32);
                Ok(true)
            }
            BinOp::BitOr if fits32 => {
                self.compile_expr(l, ctx, cur_fn, inline_depth)?;
                self.emit(&[0x48, 0x0d]);
                self.emit_i32(imm as i32);
                Ok(true)
            }
            BinOp::BitXor if fits32 => {
                self.compile_expr(l, ctx, cur_fn, inline_depth)?;
                self.emit(&[0x48, 0x35]);
                self.emit_i32(imm as i32);
                Ok(true)
            }
            BinOp::Shl if imm >= 0 && imm < 64 => {
                self.compile_expr(l, ctx, cur_fn, inline_depth)?;
                self.emit(&[0x48, 0xc1, 0xe0, imm as u8]);
                Ok(true)
            }
            BinOp::Shr if imm >= 0 && imm < 64 => {
                self.compile_expr(l, ctx, cur_fn, inline_depth)?;
                self.emit(&[0x48, 0xc1, 0xe8, imm as u8]);
                Ok(true)
            }
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge if fits32 => {
                self.compile_expr(l, ctx, cur_fn, inline_depth)?;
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
        cur_fn: &str,
        inline_depth: usize,
    ) -> Result<bool, String> {
        match op {
            BinOp::Add => {
                self.compile_expr(l, ctx, cur_fn, inline_depth)?;
                self.emit(&[rex(true, false, false, rr.ext), 0x03, 0xc0 | rr.code]);
                Ok(true)
            }
            BinOp::Sub => {
                self.compile_expr(l, ctx, cur_fn, inline_depth)?;
                self.emit(&[rex(true, false, false, rr.ext), 0x2b, 0xc0 | rr.code]);
                Ok(true)
            }
            BinOp::Mul => {
                self.compile_expr(l, ctx, cur_fn, inline_depth)?;
                self.emit(&[rex(true, false, false, rr.ext), 0x0f, 0xaf, 0xc0 | rr.code]);
                Ok(true)
            }
            BinOp::BitAnd => {
                self.compile_expr(l, ctx, cur_fn, inline_depth)?;
                self.emit(&[rex(true, false, false, rr.ext), 0x23, 0xc0 | rr.code]);
                Ok(true)
            }
            BinOp::BitOr => {
                self.compile_expr(l, ctx, cur_fn, inline_depth)?;
                self.emit(&[rex(true, false, false, rr.ext), 0x0b, 0xc0 | rr.code]);
                Ok(true)
            }
            BinOp::BitXor => {
                self.compile_expr(l, ctx, cur_fn, inline_depth)?;
                self.emit(&[rex(true, false, false, rr.ext), 0x33, 0xc0 | rr.code]);
                Ok(true)
            }
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                self.compile_expr(l, ctx, cur_fn, inline_depth)?;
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
        cur_fn: &str,
        inline_depth: usize,
    ) -> Result<bool, String> {
        match op {
            BinOp::Add => {
                self.compile_expr(l, ctx, cur_fn, inline_depth)?;
                self.emit(&[0x48, 0x03, 0x85]);
                self.emit_i32(disp);
                Ok(true)
            }
            BinOp::Sub => {
                self.compile_expr(l, ctx, cur_fn, inline_depth)?;
                self.emit(&[0x48, 0x2b, 0x85]);
                self.emit_i32(disp);
                Ok(true)
            }
            BinOp::Mul => {
                self.compile_expr(l, ctx, cur_fn, inline_depth)?;
                self.emit(&[0x48, 0x0f, 0xaf, 0x85]);
                self.emit_i32(disp);
                Ok(true)
            }
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                self.compile_expr(l, ctx, cur_fn, inline_depth)?;
                self.emit(&[0x48, 0x3b, 0x85]);
                self.emit_i32(disp);
                self.emit(&[0x0f, cmp_setcc(op), 0xc0, 0x48, 0x0f, 0xb6, 0xc0]);
                Ok(true)
            }
            _ => Ok(false),
        }
    }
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

fn var_assigned_in_stmts(stmts: &[Stmt], target: &str) -> bool {
    for s in stmts {
        match &s.kind {
            StmtKind::Assign { name, .. } if name == target => return true,
            StmtKind::If {
                then_body,
                else_body,
                ..
            } => {
                if var_assigned_in_stmts(then_body, target)
                    || var_assigned_in_stmts(else_body, target)
                {
                    return true;
                }
            }
            StmtKind::Match { arms, .. } | StmtKind::LetMatch { arms, .. } => {
                if arms.iter().any(|a| var_assigned_in_stmts(&a.body, target)) {
                    return true;
                }
            }
            StmtKind::While { body, .. } => {
                if var_assigned_in_stmts(body, target) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

fn stmts_have_loop_or_array_or_struct(
    stmts: &[Stmt],
    layouts: &TypeLayouts,
    consts: &ConstEnv,
) -> bool {
    for s in stmts {
        match &s.kind {
            StmtKind::While { .. } | StmtKind::IndexAssign { .. } | StmtKind::FieldAssign { .. } => {
                return true
            }
            StmtKind::Let { ty, value, .. } => {
                if layouts.is_aggregate_type(ty)
                    || matches!(ty, Type::Slice(_) | Type::U8)
                    || expr_has_calls_or_div(value, layouts, consts)
                {
                    return true;
                }
            }
            StmtKind::LetMatch { ty, arms, .. } => {
                if layouts.is_aggregate_type(ty)
                    || matches!(ty, Type::Slice(_) | Type::U8)
                    || arms.iter().any(|a| {
                        a.binding.is_some()
                            || stmts_have_loop_or_array_or_struct(&a.body, layouts, consts)
                    })
                {
                    return true;
                }
            }
            StmtKind::If {
                then_body,
                else_body,
                ..
            } => {
                if stmts_have_loop_or_array_or_struct(then_body, layouts, consts)
                    || stmts_have_loop_or_array_or_struct(else_body, layouts, consts)
                {
                    return true;
                }
            }
            StmtKind::Match { arms, .. } => {
                if arms.iter().any(|a| {
                    a.binding.is_some()
                        || stmts_have_loop_or_array_or_struct(&a.body, layouts, consts)
                }) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

fn stmts_call_fn(stmts: &[Stmt], name: &str) -> bool {
    for s in stmts {
        match &s.kind {
            StmtKind::Let { value, .. }
            | StmtKind::Assign { value, .. }
            | StmtKind::FieldAssign { value, .. } => {
                if expr_calls_fn(value, name) {
                    return true;
                }
            }
            StmtKind::IndexAssign { index, value, .. } => {
                if expr_calls_fn(index, name) || expr_calls_fn(value, name) {
                    return true;
                }
            }
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                if expr_calls_fn(cond, name)
                    || stmts_call_fn(then_body, name)
                    || stmts_call_fn(else_body, name)
                {
                    return true;
                }
            }
            StmtKind::Match { scrutinee, arms } | StmtKind::LetMatch { scrutinee, arms, .. } => {
                if expr_calls_fn(scrutinee, name)
                    || arms.iter().any(|a| {
                        a.pattern.as_ref().is_some_and(|p| expr_calls_fn(p, name))
                            || stmts_call_fn(&a.body, name)
                    })
                {
                    return true;
                }
            }
            StmtKind::While { cond, body, .. } => {
                if expr_calls_fn(cond, name) || stmts_call_fn(body, name) {
                    return true;
                }
            }
            StmtKind::Return(e) | StmtKind::Expr(e) => {
                if expr_calls_fn(e, name) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

fn expr_calls_fn(e: &Expr, name: &str) -> bool {
    match &e.kind {
        ExprKind::Call { callee, args } => {
            callee == name || args.iter().any(|a| expr_calls_fn(a, name))
        }
        ExprKind::BinOp(_, l, r) => expr_calls_fn(l, name) || expr_calls_fn(r, name),
        ExprKind::UnOp(_, x)
        | ExprKind::FieldAccess(x, _)
        | ExprKind::ArrayRepeat(x, _)
        | ExprKind::ArrayRepeatConst(x, _) => expr_calls_fn(x, name),
        ExprKind::Index(a, i) => expr_calls_fn(a, name) || expr_calls_fn(i, name),
        ExprKind::ArrayLit(xs) => xs.iter().any(|x| expr_calls_fn(x, name)),
        ExprKind::StructLit { fields, .. } => fields.iter().any(|(_, v)| expr_calls_fn(v, name)),
        ExprKind::EnumVariant { payload: Some(p), .. } => expr_calls_fn(p, name),
        _ => false,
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

fn prealloc_match_arms_with_inlines(
    arms: &[MatchArm],
    ctx: &mut FnCtx,
    cg: &CodegenX64,
    cur_fn: &str,
    depth: usize,
) -> Result<(), String> {
    let saved_var_types = ctx.var_types.clone();
    for a in arms {
        ctx.var_types = saved_var_types.clone();
        if let Some(ref p) = a.pattern {
            // Do not allocate rvalue temp for enum pattern tag itself!
            if !matches!(p.kind, ExprKind::EnumVariant { .. }) {
                prealloc_expr_inlines(p, ctx, cg, cur_fn, depth)?;
            }
        }
        if let Some((bname, bty)) = resolve_match_arm_binding_type(a, &cg.layouts) {
            let arm_key = a as *const MatchArm as usize;
            let slot = match &bty {
                Type::Array(_, _) => {
                    let sz = cg.layouts.type_size(&bty)?;
                    VarLoc::LocalArray(ctx.alloc_raw_local_bytes(sz)?)
                }
                ty if cg.layouts.is_aggregate_type(ty) => {
                    let sz = cg.layouts.type_size(ty)?;
                    VarLoc::LocalStruct(ctx.alloc_raw_local_bytes(sz)?)
                }
                Type::Slice(_) => VarLoc::LocalSlice(ctx.alloc_raw_local_slice()),
                _ => ctx.alloc_raw_stack_scalar(),
            };
            ctx.arm_slots.insert(arm_key, slot);
            ctx.var_types.insert(bname, bty);
        }
        prealloc_stmts_with_inlines(&a.body, ctx, cg, cur_fn, depth)?;
    }
    ctx.var_types = saved_var_types;
    Ok(())
}

fn prealloc_stmts_with_inlines(
    stmts: &[Stmt],
    ctx: &mut FnCtx,
    cg: &CodegenX64,
    cur_fn: &str,
    depth: usize,
) -> Result<(), String> {
    for s in stmts {
        match &s.kind {
            StmtKind::Let {
                name, ty, value, ..
            } => {
                let eff_ty = infer_effective_let_type(
                    ty,
                    value,
                    &cg.fn_map,
                    &ctx.var_types,
                    &cg.layouts,
                    &cg.consts,
                );
                prealloc_expr_inlines(value, ctx, cg, cur_fn, depth)?;
                let stmt_key = s as *const Stmt as usize;
                prealloc_let_slot(stmt_key, name, &eff_ty, ctx, &cg.layouts)?;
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
                    &cg.fn_map,
                    &ctx.var_types,
                    &cg.layouts,
                    &cg.consts,
                );
                prealloc_expr_inlines(scrutinee, ctx, cg, cur_fn, depth)?;
                prealloc_match_arms_with_inlines(arms, ctx, cg, cur_fn, depth)?;
                let stmt_key = s as *const Stmt as usize;
                prealloc_let_slot(stmt_key, name, &eff_ty, ctx, &cg.layouts)?;
                ctx.var_types.insert(name.clone(), eff_ty);
            }
            StmtKind::Assign { name, value } => {
                if let Some(ty) = ctx.var_types.get(name).cloned() {
                    if cg.layouts.is_aggregate_type(&ty) {
                        let key = s as *const Stmt as usize;
                        if !ctx.temp_slots.contains_key(&key) {
                            let sz = cg.layouts.type_size(&ty)?;
                            let disp = ctx.alloc_raw_local_bytes(sz)?;
                            ctx.temp_slots.insert(key, disp);
                        }
                    }
                }
                prealloc_expr_inlines(value, ctx, cg, cur_fn, depth)?;
            }
            StmtKind::FieldAssign {
                target,
                fields,
                value,
            } => {
                if let Some(base_ty) = ctx.var_types.get(target).cloned() {
                    if let Ok((_, final_ty)) = cg.layouts.resolve_field_chain(&base_ty, fields) {
                        if cg.layouts.is_aggregate_type(&final_ty) {
                            let key = s as *const Stmt as usize;
                            if !ctx.temp_slots.contains_key(&key) {
                                let sz = cg.layouts.type_size(&final_ty)?;
                                let disp = ctx.alloc_raw_local_bytes(sz)?;
                                ctx.temp_slots.insert(key, disp);
                            }
                        }
                    }
                }
                prealloc_expr_inlines(value, ctx, cg, cur_fn, depth)?;
            }
            StmtKind::IndexAssign { index, value, .. } => {
                prealloc_expr_inlines(index, ctx, cg, cur_fn, depth)?;
                prealloc_expr_inlines(value, ctx, cg, cur_fn, depth)?;
            }
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                prealloc_expr_inlines(cond, ctx, cg, cur_fn, depth)?;
                let saved_var_types = ctx.var_types.clone();
                prealloc_stmts_with_inlines(then_body, ctx, cg, cur_fn, depth)?;
                ctx.var_types = saved_var_types.clone();
                prealloc_stmts_with_inlines(else_body, ctx, cg, cur_fn, depth)?;
                ctx.var_types = saved_var_types;
            }
            StmtKind::Match { scrutinee, arms } => {
                prealloc_expr_inlines(scrutinee, ctx, cg, cur_fn, depth)?;
                prealloc_match_arms_with_inlines(arms, ctx, cg, cur_fn, depth)?;
            }
            StmtKind::While { cond, body, .. } => {
                prealloc_expr_inlines(cond, ctx, cg, cur_fn, depth)?;
                let saved_var_types = ctx.var_types.clone();
                prealloc_stmts_with_inlines(body, ctx, cg, cur_fn, depth)?;
                ctx.var_types = saved_var_types;
            }
            StmtKind::Return(e) | StmtKind::Expr(e) => {
                prealloc_expr_inlines(e, ctx, cg, cur_fn, depth)?;
            }
            _ => {}
        }
    }
    Ok(())
}

fn prealloc_expr_inlines(
    e: &Expr,
    ctx: &mut FnCtx,
    cg: &CodegenX64,
    cur_fn: &str,
    depth: usize,
) -> Result<(), String> {
    match &e.kind {
        ExprKind::BinOp(_, l, r) => {
            prealloc_expr_inlines(l, ctx, cg, cur_fn, depth)?;
            prealloc_expr_inlines(r, ctx, cg, cur_fn, depth)?;
        }
        ExprKind::UnOp(_, x)
        | ExprKind::FieldAccess(x, _)
        | ExprKind::ArrayRepeat(x, _)
        | ExprKind::ArrayRepeatConst(x, _) => {
            prealloc_expr_inlines(x, ctx, cg, cur_fn, depth)?;
        }
        ExprKind::Index(a, i) => {
            prealloc_expr_inlines(a, ctx, cg, cur_fn, depth)?;
            prealloc_expr_inlines(i, ctx, cg, cur_fn, depth)?;
        }
        ExprKind::ArrayLit(xs) => {
            for x in xs {
                prealloc_expr_inlines(x, ctx, cg, cur_fn, depth)?;
            }
        }
        ExprKind::StructLit { name, fields } => {
            let key = e as *const Expr as usize;
            if !ctx.temp_slots.contains_key(&key) {
                let sz = cg.layouts.type_size(&Type::Struct(name.clone()))?;
                let disp = ctx.alloc_raw_local_bytes(sz)?;
                ctx.temp_slots.insert(key, disp);
            }
            for (_, v) in fields {
                prealloc_expr_inlines(v, ctx, cg, cur_fn, depth)?;
            }
            if let Some(decl) = cg.layouts.struct_decls.get(name) {
                for d in decl.defaults.iter().flatten() {
                    prealloc_expr_inlines(d, ctx, cg, cur_fn, depth)?;
                }
            }
        }
        ExprKind::EnumVariant {
            enum_name, payload, ..
        } => {
            if cg.layouts.is_payload_enum(enum_name) {
                let key = e as *const Expr as usize;
                if !ctx.temp_slots.contains_key(&key) {
                    let sz = cg.layouts.type_size(&Type::Enum(enum_name.clone()))?;
                    let disp = ctx.alloc_raw_local_bytes(sz)?;
                    ctx.temp_slots.insert(key, disp);
                }
            }
            if let Some(p) = payload {
                prealloc_expr_inlines(p, ctx, cg, cur_fn, depth)?;
            }
        }
        ExprKind::Call { callee, args } => {
            if let Some(target_fn) = cg.fn_map.get(callee) {
                if cg.layouts.is_aggregate_type(&target_fn.ret_ty) {
                    let key = e as *const Expr as usize;
                    if !ctx.temp_slots.contains_key(&key) {
                        let sz = cg.layouts.type_size(&target_fn.ret_ty)?;
                        let disp = ctx.alloc_raw_local_bytes(sz)?;
                        ctx.temp_slots.insert(key, disp);
                    }
                }
            }
            for a in args {
                prealloc_expr_inlines(a, ctx, cg, cur_fn, depth)?;
            }
            if let Some(target) = cg.can_inline_callee(callee, cur_fn, depth) {
                let prefix = format!("__inl{}_{}_", depth, callee);
                for p in &target.params {
                    let key = format!("{}{}", prefix, p.name);
                    if !ctx.vars.contains_key(&key) {
                        ctx.alloc_stack_scalar(&key);
                    }
                }
                for lname in collect_local_names(&target.body) {
                    let key = format!("{}{}", prefix, lname);
                    if !ctx.vars.contains_key(&key) {
                        ctx.alloc_stack_scalar(&key);
                    }
                }
                prealloc_stmts_with_inlines(&target.body, ctx, cg, &target.name, depth + 1)?;
            }
        }
        _ => {}
    }
    Ok(())
}

fn assign_callfree_loop_regs(
    stmts: &[Stmt],
    ctx: &mut FnCtx,
    cg: &CodegenX64,
    cur_fn: &str,
    inferred_types: &BTreeMap<String, Type>,
) {
    const EXTRA_LOOP_REGS: [Reg; 5] = [R8, R9, RDI, RSI, RDX];
    for s in stmts {
        if let StmtKind::While { body, .. } = &s.kind {
            if stmts_are_fully_inlined_no_div(body, cg, cur_fn, 0) {
                let locals = collect_local_names(body);
                let mut reg_idx = 0usize;
                for name in locals {
                    let is_scalar = inferred_types
                        .get(&name)
                        .map(|t| !cg.layouts.is_aggregate_type(t) && !matches!(t, Type::Slice(_)))
                        .unwrap_or(false);
                    if !ctx.vars.contains_key(&name)
                        && is_scalar
                        && reg_idx < EXTRA_LOOP_REGS.len()
                    {
                        ctx.vars
                            .insert(name, VarLoc::Reg(EXTRA_LOOP_REGS[reg_idx]));
                        reg_idx += 1;
                    }
                }
            }
        }
    }
}

fn stmts_are_fully_inlined_no_div(
    stmts: &[Stmt],
    cg: &CodegenX64,
    cur_fn: &str,
    depth: usize,
) -> bool {
    for s in stmts {
        match &s.kind {
            StmtKind::Let { ty, value, .. } => {
                if cg.layouts.is_aggregate_type(ty)
                    || matches!(ty, Type::Slice(_))
                    || !expr_fully_inlined_no_div(value, cg, cur_fn, depth)
                {
                    return false;
                }
            }
            StmtKind::Assign { value, .. } => {
                if !expr_fully_inlined_no_div(value, cg, cur_fn, depth) {
                    return false;
                }
            }
            StmtKind::IndexAssign { .. } | StmtKind::FieldAssign { .. } => return false,
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                if !expr_fully_inlined_no_div(cond, cg, cur_fn, depth)
                    || !stmts_are_fully_inlined_no_div(then_body, cg, cur_fn, depth)
                    || !stmts_are_fully_inlined_no_div(else_body, cg, cur_fn, depth)
                {
                    return false;
                }
            }
            StmtKind::Match { scrutinee, arms } => {
                if !expr_fully_inlined_no_div(scrutinee, cg, cur_fn, depth)
                    || !arms.iter().all(|a| {
                        a.binding.is_none()
                            && stmts_are_fully_inlined_no_div(&a.body, cg, cur_fn, depth)
                    })
                {
                    return false;
                }
            }
            StmtKind::LetMatch {
                ty,
                scrutinee,
                arms,
                ..
            } => {
                if cg.layouts.is_aggregate_type(ty)
                    || matches!(ty, Type::Slice(_))
                    || !expr_fully_inlined_no_div(scrutinee, cg, cur_fn, depth)
                    || !arms.iter().all(|a| {
                        a.binding.is_none()
                            && stmts_are_fully_inlined_no_div(&a.body, cg, cur_fn, depth)
                    })
                {
                    return false;
                }
            }
            StmtKind::While { cond, body, .. } => {
                if !expr_fully_inlined_no_div(cond, cg, cur_fn, depth)
                    || !stmts_are_fully_inlined_no_div(body, cg, cur_fn, depth)
                {
                    return false;
                }
            }
            StmtKind::Return(e) | StmtKind::Expr(e) => {
                if !expr_fully_inlined_no_div(e, cg, cur_fn, depth) {
                    return false;
                }
            }
            _ => {}
        }
    }
    true
}

fn expr_fully_inlined_no_div(e: &Expr, cg: &CodegenX64, cur_fn: &str, depth: usize) -> bool {
    match &e.kind {
        ExprKind::BinOp(op, l, r) => {
            if matches!(op, BinOp::Div | BinOp::Mod) {
                return false;
            }
            expr_fully_inlined_no_div(l, cg, cur_fn, depth)
                && expr_fully_inlined_no_div(r, cg, cur_fn, depth)
        }
        ExprKind::UnOp(_, x) => expr_fully_inlined_no_div(x, cg, cur_fn, depth),
        ExprKind::FieldAccess(_, _) => false,
        ExprKind::Index(_, i) => expr_fully_inlined_no_div(i, cg, cur_fn, depth),
        ExprKind::Call { callee, args } => {
            if !args
                .iter()
                .all(|a| expr_fully_inlined_no_div(a, cg, cur_fn, depth))
            {
                return false;
            }
            if matches!(
                callee.as_str(),
                "min" | "max" | "sat_sub" | "wrapping_add" | "wrapping_sub" | "wrapping_mul"
            ) {
                return true;
            }
            if let Some(target) = cg.can_inline_callee(callee, cur_fn, depth) {
                return stmts_are_fully_inlined_no_div(&target.body, cg, &target.name, depth + 1);
            }
            false
        }
        ExprKind::ArrayLit(_)
        | ExprKind::ArrayRepeat(_, _)
        | ExprKind::ArrayRepeatConst(_, _)
        | ExprKind::StructLit { .. } => false,
        ExprKind::EnumVariant {
            enum_name, payload, ..
        } => {
            !cg.layouts.is_payload_enum(enum_name)
                && payload
                    .as_ref()
                    .is_none_or(|p| expr_fully_inlined_no_div(p, cg, cur_fn, depth))
        }
        _ => true,
    }
}

fn collect_reachable_x64_fns<'a>(program: &'a Program) -> Vec<&'a FnDecl> {
    if !program.functions.iter().any(|f| f.name == "main") {
        return program.functions.iter().collect();
    }
    let layouts = TypeLayouts::build(program).ok();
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
            if let Some(ref l) = layouts {
                collect_x64_stmt_callees(&f.body, &mut callees, l);
            } else {
                let empty = TypeLayouts::default();
                collect_x64_stmt_callees(&f.body, &mut callees, &empty);
            }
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

fn stmts_call_any(stmts: &[Stmt], targets: &[&str], layouts: &TypeLayouts) -> bool {
    let mut callees = BTreeSet::new();
    collect_x64_stmt_callees(stmts, &mut callees, layouts);
    targets.iter().any(|t| callees.contains(*t))
}

fn collect_x64_stmt_callees(stmts: &[Stmt], out: &mut BTreeSet<String>, layouts: &TypeLayouts) {
    for s in stmts {
        match &s.kind {
            StmtKind::Let { value, .. }
            | StmtKind::Assign { value, .. }
            | StmtKind::FieldAssign { value, .. } => {
                collect_x64_expr_callees(value, out, layouts);
            }
            StmtKind::IndexAssign { index, value, .. } => {
                collect_x64_expr_callees(index, out, layouts);
                collect_x64_expr_callees(value, out, layouts);
            }
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                collect_x64_expr_callees(cond, out, layouts);
                collect_x64_stmt_callees(then_body, out, layouts);
                collect_x64_stmt_callees(else_body, out, layouts);
            }
            StmtKind::Match { scrutinee, arms } | StmtKind::LetMatch { scrutinee, arms, .. } => {
                collect_x64_expr_callees(scrutinee, out, layouts);
                for a in arms {
                    if let Some(ref p) = a.pattern {
                        collect_x64_expr_callees(p, out, layouts);
                    }
                    collect_x64_stmt_callees(&a.body, out, layouts);
                }
            }
            StmtKind::While { cond, body, .. } => {
                collect_x64_expr_callees(cond, out, layouts);
                collect_x64_stmt_callees(body, out, layouts);
            }
            StmtKind::Return(e) | StmtKind::Expr(e) => collect_x64_expr_callees(e, out, layouts),
            _ => {}
        }
    }
}

fn collect_x64_expr_callees(e: &Expr, out: &mut BTreeSet<String>, layouts: &TypeLayouts) {
    match &e.kind {
        ExprKind::BinOp(_, l, r) => {
            collect_x64_expr_callees(l, out, layouts);
            collect_x64_expr_callees(r, out, layouts);
        }
        ExprKind::UnOp(_, x)
        | ExprKind::FieldAccess(x, _)
        | ExprKind::ArrayRepeat(x, _)
        | ExprKind::ArrayRepeatConst(x, _) => collect_x64_expr_callees(x, out, layouts),
        ExprKind::Index(a, i) => {
            collect_x64_expr_callees(a, out, layouts);
            collect_x64_expr_callees(i, out, layouts);
        }
        ExprKind::ArrayLit(es) => {
            for el in es {
                collect_x64_expr_callees(el, out, layouts);
            }
        }
        ExprKind::StructLit { name, fields } => {
            for (_, fe) in fields {
                collect_x64_expr_callees(fe, out, layouts);
            }
            if let Some(decl) = layouts.struct_decls.get(name) {
                for d in decl.defaults.iter().flatten() {
                    collect_x64_expr_callees(d, out, layouts);
                }
            }
        }
        ExprKind::EnumVariant { payload: Some(p), .. } => {
            collect_x64_expr_callees(p, out, layouts);
        }
        ExprKind::Call { callee, args } => {
            out.insert(callee.clone());
            for a in args {
                collect_x64_expr_callees(a, out, layouts);
            }
        }
        _ => {}
    }
}

/// Emits a strict W^X Static PIE (`ET_DYN`, ASLR-enabled) Linux x86-64 ELF64 binary:
/// - PHDR 0: PT_LOAD (PF_R | PF_X = 5) at vaddr 0 — code + rodata ONLY (non-writable!)
/// - Optional PHDR 1 (when os.argc/argv/envp used): PT_LOAD (PF_R | PF_W = 6) — 4KB dynamic .bss (0 file bytes!)
/// - Last PHDR: PT_GNU_STACK (PF_R | PF_W = 6) — non-executable stack (NX!)
fn wrap_elf64_pie_wx(payload: &[u8], with_bss: bool, bss_vaddr: u64) -> Vec<u8> {
    let phdr_count: u64 = if with_bss { 3 } else { 2 };
    let header_size = EHDR_SIZE + PHDR_SIZE * phdr_count;
    let total_size = header_size + payload.len() as u64;
    let mut out = Vec::with_capacity(total_size as usize);

    // ELF64 Header (64 bytes) — ET_DYN (3) Static PIE for full kernel ASLR!
    out.extend_from_slice(&[
        0x7f, b'E', b'L', b'F', 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    ]);
    out.extend_from_slice(&3u16.to_le_bytes()); // ET_DYN (Static PIE!)
    out.extend_from_slice(&62u16.to_le_bytes()); // EM_X86_64
    out.extend_from_slice(&1u32.to_le_bytes());
    out.extend_from_slice(&header_size.to_le_bytes()); // e_entry (offset from PIE base)
    out.extend_from_slice(&EHDR_SIZE.to_le_bytes()); // e_phoff
    out.extend_from_slice(&0u64.to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes());
    out.extend_from_slice(&(EHDR_SIZE as u16).to_le_bytes());
    out.extend_from_slice(&(PHDR_SIZE as u16).to_le_bytes());
    out.extend_from_slice(&(phdr_count as u16).to_le_bytes());
    out.extend_from_slice(&0u16.to_le_bytes());
    out.extend_from_slice(&0u16.to_le_bytes());
    out.extend_from_slice(&0u16.to_le_bytes());

    // PHDR 0: PT_LOAD RX (PF_R | PF_X = 5) at PIE relative vaddr 0
    out.extend_from_slice(&1u32.to_le_bytes()); // PT_LOAD
    out.extend_from_slice(&5u32.to_le_bytes()); // R-X (strict W^X!)
    out.extend_from_slice(&0u64.to_le_bytes()); // p_offset
    out.extend_from_slice(&0u64.to_le_bytes()); // p_vaddr = 0 (PIE base)
    out.extend_from_slice(&0u64.to_le_bytes()); // p_paddr
    out.extend_from_slice(&total_size.to_le_bytes());
    out.extend_from_slice(&total_size.to_le_bytes());
    out.extend_from_slice(&0x1000u64.to_le_bytes());

    // Optional PHDR 1: PT_LOAD RW .bss at dynamically computed page-aligned bss_vaddr (0 file bytes!)
    if with_bss {
        out.extend_from_slice(&1u32.to_le_bytes()); // PT_LOAD
        out.extend_from_slice(&6u32.to_le_bytes()); // RW- (non-executable!)
        out.extend_from_slice(&0u64.to_le_bytes()); // p_offset
        out.extend_from_slice(&bss_vaddr.to_le_bytes());
        out.extend_from_slice(&bss_vaddr.to_le_bytes());
        out.extend_from_slice(&0u64.to_le_bytes()); // filesz = 0 (zero disk overhead!)
        out.extend_from_slice(&0x1000u64.to_le_bytes()); // memsz = 4096
        out.extend_from_slice(&0x1000u64.to_le_bytes());
    }

    // Last PHDR: PT_GNU_STACK RW (NX stack!)
    out.extend_from_slice(&0x6474e551u32.to_le_bytes()); // PT_GNU_STACK
    out.extend_from_slice(&6u32.to_le_bytes()); // RW- (NX!)
    out.extend_from_slice(&0u64.to_le_bytes());
    out.extend_from_slice(&0u64.to_le_bytes());
    out.extend_from_slice(&0u64.to_le_bytes());
    out.extend_from_slice(&0u64.to_le_bytes());
    out.extend_from_slice(&0u64.to_le_bytes());
    out.extend_from_slice(&16u64.to_le_bytes());

    out.extend_from_slice(payload);
    out
}
