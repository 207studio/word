mod abi;
mod indexed;
mod intrinsics;
mod linux;
mod lower;
mod object;
mod runtime;
mod select;
#[cfg(test)]
mod simd;

use encode::*;
use word_x86_encode as encode;

use runtime::{Helper, RuntimeNeeds};
use std::collections::BTreeMap;
#[cfg(test)]
use std::fs;
#[cfg(all(test, unix))]
use std::os::unix::fs::PermissionsExt;

use word_ast::ast::{Expr, ExprKind, Program, Stmt, StmtKind};
use word_ir::debug::DebugInfo;
use word_ir::live::{self, RuntimePlan, SpanKind};
use word_ir::regalloc::{allocate_with_caller_saved, Allocation, CopyOp, Location};
use word_ir::{
    align_up_i32, BasicBlock, Inst, IntrinsicKind, IrFunc, IrModule, IrRetTy, IrType, MemWidth,
    Terminator, ValueId,
};
#[cfg(test)]
use word_ir_lower::{compile_to_ir, LowerOptions};

const EHDR_SIZE: u64 = 64;
const PHDR_SIZE: u64 = 56;
const PAGE_SIZE: u32 = 4096;
const POPCOUNT_BSS_OFFSET: i32 = 8;
const FUTEX_WAIT_PRIVATE: i64 = 128;
const FUTEX_WAKE_PRIVATE: i64 = 129;
const CLOCK_FORBIDDEN: &str = "E_TARGET_UNSUPPORTED: codegen (baremetal-x64): Linux-only intrinsic 'clock.now_ns' is forbidden on bare-metal target";

const RBP: Reg = Reg::new(5);
const CALLEE_SAVED: [u8; 5] = [3, 12, 13, 14, 15];
const CALLER_SAVED: [u8; 2] = [8, 9];
const XMM_POOL: [u8; 8] = [8, 9, 10, 11, 12, 13, 14, 15];
const ABI_ARG_REGS: [Reg; 6] = [RDI, RSI, RDX, RCX, R8, R9];

fn value_type(func: &IrFunc, v: ValueId) -> Result<IrType, String> {
    func.value_types
        .get(v.0 as usize)
        .copied()
        .ok_or_else(|| format!("codegen (x64): value v{} out of range", v.0))
}

fn uses_floats(module: &IrModule) -> bool {
    module
        .functions
        .iter()
        .any(|f| f.value_types.iter().any(|t| t.is_float()))
}

fn reject_externs(module: &IrModule, target: &str) -> Result<(), String> {
    if module.externs.is_empty() {
        return Ok(());
    }
    let names: Vec<&str> = module.externs.iter().map(|e| e.name.as_str()).collect();
    Err(format!(
        "codegen ({}): unresolved external symbols: {}; this target cannot link C code, use compile_to_elf_object_bytes",
        target,
        names.join(", ")
    ))
}

fn is_baremetal_forbidden_intrinsic(kind: IntrinsicKind) -> bool {
    matches!(
        kind,
        IntrinsicKind::IoState
            | IntrinsicKind::IoIsTty
            | IntrinsicKind::IoRead
            | IntrinsicKind::IoWriteStr
            | IntrinsicKind::TimeSleepMs
            | IntrinsicKind::OsCwd
            | IntrinsicKind::FsSeek
            | IntrinsicKind::FsRemoveFile
            | IntrinsicKind::FsStat
            | IntrinsicKind::FsReadDir
            | IntrinsicKind::NetSetReadTimeout
            | IntrinsicKind::NetSetWriteTimeout
            | IntrinsicKind::NetPollReadable
            | IntrinsicKind::MemTryAlloc
            | IntrinsicKind::IoWriteFloat
            | IntrinsicKind::IoWrite
            | IntrinsicKind::IoPrintI64
            | IntrinsicKind::IoPrintln
            | IntrinsicKind::MemAlloc
            | IntrinsicKind::MemRealloc
            | IntrinsicKind::MemFree
            | IntrinsicKind::OsArgc
            | IntrinsicKind::OsArgv
            | IntrinsicKind::OsExecSh
            | IntrinsicKind::SyncWait
            | IntrinsicKind::SyncWakeOne
            | IntrinsicKind::ThreadSpawn
            | IntrinsicKind::ThreadJoin
            | IntrinsicKind::OsExit
            | IntrinsicKind::OsEnvLen
            | IntrinsicKind::OsEnv
            | IntrinsicKind::OsSyscall6
            | IntrinsicKind::FsOpen
            | IntrinsicKind::FsRead
            | IntrinsicKind::FsWrite
            | IntrinsicKind::FsClose
            | IntrinsicKind::NetTcpListen
            | IntrinsicKind::NetTcpAccept
            | IntrinsicKind::NetTcpConnect
            | IntrinsicKind::NetSend
            | IntrinsicKind::NetRecv
            | IntrinsicKind::NetClose
    )
}

fn program_calls_clock_now_ns(program: &Program, module: &IrModule) -> bool {
    let reachable = |name: &str| {
        module.fn_index.contains_key(name)
            || module
                .fn_index
                .keys()
                .any(|k| k.strip_prefix(name).is_some_and(|r| r.starts_with("__")))
    };
    program
        .functions
        .iter()
        .filter(|f| reachable(&f.name))
        .any(|f| stmts_call_callee(&f.body, "clock.now_ns"))
        || program
            .drops
            .iter()
            .any(|d| stmts_call_callee(&d.body, "clock.now_ns"))
}

fn stmts_call_callee(stmts: &[Stmt], target: &str) -> bool {
    for s in stmts {
        match &s.kind {
            StmtKind::Let { value, .. }
            | StmtKind::Assign { value, .. }
            | StmtKind::FieldAssign { value, .. }
            | StmtKind::Return(value)
            | StmtKind::Expr(value) => {
                if expr_calls_callee(value, target) {
                    return true;
                }
            }
            StmtKind::IndexAssign { index, value, .. }
            | StmtKind::PlaceAssign {
                target: index,
                value,
            } => {
                if expr_calls_callee(index, target) || expr_calls_callee(value, target) {
                    return true;
                }
            }
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                if expr_calls_callee(cond, target)
                    || stmts_call_callee(then_body, target)
                    || stmts_call_callee(else_body, target)
                {
                    return true;
                }
            }
            StmtKind::Match { scrutinee, arms }
            | StmtKind::LetMatch {
                scrutinee, arms, ..
            } => {
                if expr_calls_callee(scrutinee, target)
                    || arms.iter().any(|a| {
                        a.pattern
                            .as_ref()
                            .is_some_and(|p| expr_calls_callee(p, target))
                            || stmts_call_callee(&a.body, target)
                    })
                {
                    return true;
                }
            }
            StmtKind::While {
                test_prefix,
                cond,
                body,
                ..
            } if stmts_call_callee(test_prefix, target)
                || expr_calls_callee(cond, target)
                || stmts_call_callee(body, target) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn expr_calls_callee(expr: &Expr, target: &str) -> bool {
    match &expr.kind {
        ExprKind::Call { callee, args, .. } => {
            callee == target || args.iter().any(|a| expr_calls_callee(a, target))
        }
        ExprKind::BinOp(_, l, r) => expr_calls_callee(l, target) || expr_calls_callee(r, target),
        ExprKind::UnOp(_, x)
        | ExprKind::Cast(x, _)
        | ExprKind::FieldAccess(x, _)
        | ExprKind::ArrayRepeat(x, _)
        | ExprKind::ArrayRepeatConst(x, _) => expr_calls_callee(x, target),
        ExprKind::Index(a, i) => expr_calls_callee(a, target) || expr_calls_callee(i, target),
        ExprKind::ArrayLit(xs) => xs.iter().any(|x| expr_calls_callee(x, target)),
        ExprKind::StructLit { fields, .. } => {
            fields.iter().any(|(_, v)| expr_calls_callee(v, target))
        }
        ExprKind::EnumVariant {
            payload: Some(p), ..
        } => expr_calls_callee(p, target),
        _ => false,
    }
}

struct FrameLayout {
    allocation: Allocation,
    sret_disp: Option<i32>,
    slot_disps: Vec<i32>,
    frame_size: u32,
}

impl FrameLayout {
    fn build(func: &IrFunc) -> Result<Self, String> {
        let has_back_edge = func.blocks.iter().any(|b| match b.term {
            Terminator::Jump { target, .. } => target.0 <= b.id.0,
            Terminator::Branch {
                then_bb, else_bb, ..
            } => then_bb.0.min(else_bb.0) <= b.id.0,
            _ => false,
        });
        let uses_string_regs = |inst: &Inst| {
            matches!(inst,
                Inst::MemZero { size, .. }
                    if *size > 0 && CodegenX64::copy_width(*size).is_none()
            )
        };
        let temporaries = if has_back_edge
            && !func
                .blocks
                .iter()
                .flat_map(|b| &b.insts)
                .any(uses_string_regs)
        {
            &[6, 7, 8, 9][..]
        } else {
            &CALLER_SAVED
        };
        let allocation =
            allocate_with_caller_saved(func, &CALLEE_SAVED, &[], temporaries, &XMM_POOL, |v| {
                i32::try_from(v).is_ok()
            });
        let words = allocation.spills + allocation.used_gprs.len();
        let mut used = i32::try_from(words)
            .ok()
            .and_then(|n| n.checked_mul(8))
            .ok_or_else(|| "codegen (x64): stack frame overflow".to_string())?;
        let sret_disp = if matches!(func.ret_ty, IrRetTy::SRet(_)) {
            used = used
                .checked_add(8)
                .ok_or_else(|| "codegen (x64): stack frame overflow".to_string())?;
            Some(-used)
        } else {
            None
        };

        let mut slot_disps = Vec::with_capacity(func.slots.len());
        for slot in &func.slots {
            let sz = slot.size.max(1);
            let align = slot.align.max(1);
            let next = used
                .checked_add(sz)
                .ok_or_else(|| "codegen (x64): stack slot overflow".to_string())?;
            used = align_up_i32(next, align)?;
            slot_disps.push(-used);
        }

        let frame_size = align_up_i32(used, 16)? as u32;
        Ok(Self {
            allocation,
            sret_disp,
            slot_disps,
            frame_size,
        })
    }

    fn saved_bytes(&self) -> u32 {
        self.allocation.used_gprs.len() as u32 * 8
    }

    fn operand(&self, loc: Location) -> Operand {
        match loc {
            Location::Reg(id) => Operand::Reg(Reg::new(id)),
            Location::Stack(i) => Operand::Stack(-(self.saved_bytes() as i32 + (i as i32 + 1) * 8)),
            Location::Immediate(v) => Operand::Imm(v as i32),
            Location::FReg(id) => Operand::Xmm(Reg::new(id)),
        }
    }

    fn value(&self, v: ValueId) -> Result<Operand, String> {
        self.allocation
            .location(v)
            .map(|loc| self.operand(loc))
            .ok_or_else(|| format!("codegen (x64): missing allocation for v{}", v.0))
    }
}

pub struct CodegenX64 {
    code: Vec<u8>,
    rodata: Vec<u8>,
    str_rodata_offs: Vec<usize>,
    str_fixups: Vec<(usize, usize)>,
    bss_fixups: Vec<usize>,
    fn_offsets: BTreeMap<String, usize>,
    lines: word_ir::debug::LineTable,
    call_tables: word_ir::reloc::CallTables,
    call_fixups: Vec<(usize, String)>,
    extern_fixups: Vec<(usize, String)>,
    is_baremetal: bool,
    plan: Option<RuntimePlan>,
}

impl Encode for CodegenX64 {
    const STACK_BASE: Reg = RBP;

    fn buffer(&mut self) -> &mut Vec<u8> {
        &mut self.code
    }
}

impl Integer for CodegenX64 {}

impl Scalar for CodegenX64 {
    fn emit_popcount(&mut self) {
        let helper = Helper::Popcount.name();
        if self.fn_offsets.contains_key(helper) {
            self.emit_call_placeholder(helper);
        } else {
            self.emit_popcount_swar();
        }
    }
}

impl CodegenX64 {
    fn new(module: &IrModule, is_baremetal: bool) -> Self {
        let mut rodata = Vec::new();
        let mut str_rodata_offs = Vec::with_capacity(module.strings.len());
        for s in &module.strings {
            let off = rodata.len();
            rodata.extend_from_slice(s.as_bytes());
            rodata.push(0);
            str_rodata_offs.push(off);
        }
        Self {
            code: Vec::with_capacity(4096),
            rodata,
            str_rodata_offs,
            str_fixups: Vec::new(),
            bss_fixups: Vec::new(),
            fn_offsets: BTreeMap::new(),
            lines: word_ir::debug::LineTable::default(),
            call_tables: Default::default(),
            call_fixups: Vec::new(),
            extern_fixups: Vec::new(),
            is_baremetal,
            plan: live::recording().then(|| {
                let mut plan = RuntimePlan::default();
                for f in &module.functions {
                    if f.is_extern_c {
                        plan.roots.insert(f.name.clone());
                    }
                }
                plan
            }),
        }
    }

    fn validate_target_intrinsics(module: &IrModule, is_baremetal: bool) -> Result<(), String> {
        if is_baremetal {
            for &kind in &module.used_intrinsics {
                if is_baremetal_forbidden_intrinsic(kind) {
                    return Err(format!(
                        "E_TARGET_UNSUPPORTED: codegen (baremetal-x64): Linux-only intrinsic '{:?}' is forbidden on bare-metal target",
                        kind
                    ));
                }
            }
        } else {
            for &kind in &module.used_intrinsics {
                if matches!(kind, IntrinsicKind::HwOut | IntrinsicKind::HwIn) {
                    return Err(format!(
                        "codegen (linux-x64): bare-metal hardware intrinsic '{:?}' is forbidden on Linux ELF target",
                        kind
                    ));
                }
            }
        }
        Ok(())
    }

    #[cfg(test)]
    pub fn compile_to_elf_bytes(program: &Program) -> Result<Vec<u8>, String> {
        let module = compile_to_ir(
            program,
            LowerOptions {
                keep_pub_exports: false,
            },
        )?;
        Self::compile_ir_to_elf_bytes(&module)
    }

    pub fn compile_ir_to_elf_bytes(module: &IrModule) -> Result<Vec<u8>, String> {
        Self::emit_elf(module, None)
    }

    pub fn compile_ir_to_elf_bytes_with_debug(
        module: &IrModule,
        debug: &DebugInfo<'_>,
    ) -> Result<Vec<u8>, String> {
        Self::emit_elf(module, Some(debug))
    }

    fn emit_elf(module: &IrModule, debug: Option<&DebugInfo<'_>>) -> Result<Vec<u8>, String> {
        Self::validate_target_intrinsics(module, false)?;
        reject_externs(module, "linux-x64")?;
        let module = &word_ir::stdio::lower(module, word_ir::stdio::Backend::Posix)?;

        let entry_id = module
            .entry
            .ok_or_else(|| "codegen (linux-x64): module has no entry function".to_string())?;
        let entry_fn = &module.functions[entry_id.0 as usize];

        if module.functions.len() == 1
            && module.strings.is_empty()
            && module.used_intrinsics.is_empty()
        {
            if let Some(c) = entry_fn.leaf_const_ret {
                let mut cg = Self::new(module, false);
                cg.emit_mov_reg_imm64(RDI, c);
                cg.emit(&[0xb8, 231, 0, 0, 0, 0x0f, 0x05]);
                if let Some(plan) = &mut cg.plan {
                    plan.roots.insert(entry_fn.name.clone());
                    plan.span(
                        ".text",
                        0,
                        cg.code.len(),
                        &entry_fn.name,
                        SpanKind::Function,
                    );
                }
                if debug.is_some() {
                    cg.fn_offsets.insert(entry_fn.name.clone(), 0);
                }
                return wrap_elf64_pie_wx(cg, 0, &entry_fn.name, debug);
            }
        }

        let mut cg = Self::new(module, false);
        let needs = RuntimeNeeds::scan(module);
        let popcount = needs.helpers.contains(&Helper::Popcount);
        if popcount {
            let pos = cg.emit_popcount_probe(POPCOUNT_BSS_OFFSET);
            cg.bss_fixups.push(pos);
        }
        if needs.initial_stack {
            let bss_pos = cg.emit_lea_rip(R11);
            cg.bss_fixups.push(bss_pos);
            cg.emit(&[0x49, 0x89, 0x23]);
        }
        cg.emit(&[0x48, 0x83, 0xe4, 0xf0]);
        cg.emit_call_placeholder(&entry_fn.name);
        cg.emit(&[0x48, 0x89, 0xc7, 0xb8, 231, 0, 0, 0, 0x0f, 0x05]);

        cg.record_startup();
        cg.emit_runtime_helpers(&needs);

        for func in word_ir::stdio::emission_order(module) {
            cg.compile_ir_fn(module, func)?;
        }

        cg.patch_calls(module)?;
        cg.patch_strings_rip(cg.code.len());
        let bss_size = if module.uses_intrinsic(IntrinsicKind::IoState) {
            u64::from(word_ir::stdio::STATE_BYTES) + 16
        } else if needs.initial_stack || popcount {
            u64::from(PAGE_SIZE)
        } else {
            0
        };
        wrap_elf64_pie_wx(cg, bss_size, &entry_fn.name, debug)
    }

    #[cfg(test)]
    pub fn compile_to_elf(program: &Program, out_path: &str) -> Result<usize, String> {
        let elf = Self::compile_to_elf_bytes(program)?;
        fs::write(out_path, &elf).map_err(|e| format!("failed to write {}: {}", out_path, e))?;
        #[cfg(unix)]
        fs::set_permissions(out_path, fs::Permissions::from_mode(0o755))
            .map_err(|e| e.to_string())?;
        Ok(elf.len())
    }

    #[cfg(test)]
    pub fn compile_to_baremetal_bytes(
        program: &Program,
        load_addr: u64,
    ) -> Result<Vec<u8>, String> {
        Self::compile_to_baremetal_bytes_with_opt(
            program,
            load_addr,
            word_ir_lower::OptLevel::Release,
        )
    }

    #[cfg(test)]
    pub fn compile_to_baremetal_bytes_with_opt(
        program: &Program,
        _load_addr: u64,
        opt: word_ir_lower::OptLevel,
    ) -> Result<Vec<u8>, String> {
        let module = word_ir_lower::compile_to_ir_with_opt(
            program,
            LowerOptions {
                keep_pub_exports: false,
            },
            opt,
        )?;
        Self::compile_ir_to_baremetal_bytes_for_program(&module, program)
    }

    pub fn compile_ir_to_baremetal_bytes_for_program(
        module: &IrModule,
        program: &Program,
    ) -> Result<Vec<u8>, String> {
        if module.uses_intrinsic(IntrinsicKind::ClockNowNs)
            && program_calls_clock_now_ns(program, module)
        {
            return Err(CLOCK_FORBIDDEN.to_string());
        }
        Self::emit_baremetal(module)
    }

    pub fn compile_ir_to_baremetal_bytes(module: &IrModule) -> Result<Vec<u8>, String> {
        if module.uses_intrinsic(IntrinsicKind::ClockNowNs) {
            return Err(CLOCK_FORBIDDEN.to_string());
        }
        Self::emit_baremetal(module)
    }

    fn emit_baremetal(module: &IrModule) -> Result<Vec<u8>, String> {
        Self::validate_target_intrinsics(module, true)?;
        reject_externs(module, "baremetal-x64")?;

        let entry_id = module
            .entry
            .ok_or_else(|| "codegen (baremetal-x64): module has no entry function".to_string())?;
        let entry_fn = &module.functions[entry_id.0 as usize];

        let mut cg = Self::new(module, true);
        cg.emit(&[0x48, 0x83, 0xe4, 0xf0]);
        if uses_floats(module) {
            cg.emit_enable_sse();
        }
        cg.emit_call_placeholder(&entry_fn.name);
        cg.emit(&[0xf4, 0xeb, 0xfd]);
        cg.record_startup();

        for func in &module.functions {
            cg.compile_ir_fn(module, func)?;
        }

        cg.patch_calls(module)?;
        let code_len = cg.code.len();
        cg.patch_strings_rip(code_len);

        let mut raw = Vec::with_capacity(cg.code.len() + cg.rodata.len());
        raw.extend_from_slice(&cg.code);
        raw.extend_from_slice(&cg.rodata);
        if let Some(plan) = cg.finish_plan(0) {
            live::publish(plan);
        }
        Ok(raw)
    }

    #[cfg(test)]
    pub fn compile_to_baremetal(
        program: &Program,
        out_path: &str,
        load_addr: u64,
    ) -> Result<usize, String> {
        let raw = Self::compile_to_baremetal_bytes(program, load_addr)?;
        fs::write(out_path, &raw).map_err(|e| format!("failed to write {}: {}", out_path, e))?;
        Ok(raw.len())
    }

    #[cfg(test)]
    pub fn compile_to_elf_object_bytes(program: &Program) -> Result<Vec<u8>, String> {
        let module = compile_to_ir(
            program,
            LowerOptions {
                keep_pub_exports: true,
            },
        )?;
        Self::compile_ir_to_elf_object_bytes(&module)
    }

    pub fn compile_ir_to_elf_object_bytes(module: &IrModule) -> Result<Vec<u8>, String> {
        Self::validate_target_intrinsics(module, false)?;
        let module = &word_ir::stdio::lower(module, word_ir::stdio::Backend::Posix)?;
        let mut needs = RuntimeNeeds::scan(module);
        needs.helpers.remove(&Helper::Popcount);
        if needs.initial_stack {
            return Err(
                "E_TARGET_UNSUPPORTED: codegen (x64 object): os.argc/os.argv/os.env need the static executable entry point"
                    .to_string(),
            );
        }
        if needs.helpers.contains(&Helper::ThreadSpawn) && !module.externs.is_empty() {
            return Err(
                "E_TARGET_UNSUPPORTED: codegen (x64 object): thread.spawn threads have no C thread-local storage and cannot be combined with extern C calls"
                    .to_string(),
            );
        }

        let mut cg = Self::new(module, false);
        cg.emit_runtime_helpers(&needs);
        let mut ranges = Vec::with_capacity(module.functions.len());
        for func in word_ir::stdio::emission_order(module) {
            let start = cg.code.len();
            cg.compile_ir_fn(module, func)?;
            ranges.push((start, cg.code.len()));
        }
        cg.patch_calls(module)?;

        let funcs: Vec<object::FuncSym<'_>> = word_ir::stdio::emission_order(module)
            .zip(&ranges)
            .map(|(f, &(start, end))| object::FuncSym {
                name: f.export_name.as_deref().unwrap_or(&f.name),
                offset: start as u64,
                size: (end - start) as u64,
                global: f.is_pub || f.is_extern_c || Some(f.id) == module.entry,
            })
            .collect();
        let mut relocs = Vec::with_capacity(cg.str_fixups.len() + cg.extern_fixups.len());
        for &(pos, str_off) in &cg.str_fixups {
            relocs.push(object::Reloc {
                offset: pos as u64,
                target: object::RelocTarget::Rodata,
                kind: object::R_X86_64_PC32,
                addend: str_off as i64 - 4,
            });
        }
        for &pos in &cg.bss_fixups {
            relocs.push(object::Reloc {
                offset: pos as u64,
                target: object::RelocTarget::Bss,
                kind: object::R_X86_64_PC32,
                addend: -4,
            });
        }
        for (pos, name) in &cg.extern_fixups {
            relocs.push(object::Reloc {
                offset: *pos as u64,
                target: object::RelocTarget::Extern(name),
                kind: object::R_X86_64_PLT32,
                addend: -4,
            });
        }
        let bytes = object::write_elf_object(cg.code.clone(), cg.rodata.clone(), &funcs, &relocs)?;
        if let Some(mut plan) = cg.finish_plan(EHDR_SIZE as usize) {
            plan.stdio_sites
                .extend(cg.bss_fixups.iter().map(|pos| EHDR_SIZE as usize + pos));
            plan.roots.extend(
                module
                    .functions
                    .iter()
                    .filter(|f| f.is_pub || Some(f.id) == module.entry)
                    .map(|f| f.name.clone()),
            );
            plan.exports
                .extend(funcs.iter().filter(|f| f.global).map(|f| f.name.to_owned()));
            live::publish(plan);
        }
        Ok(bytes)
    }

    fn record_startup(&mut self) {
        if let Some(plan) = &mut self.plan {
            plan.roots.insert("$start".into());
            plan.span(".text", 0, self.code.len(), "$start", SpanKind::Startup);
        }
    }

    fn finish_plan(&mut self, base: usize) -> Option<RuntimePlan> {
        let mut plan = self.plan.take()?;
        for span in &mut plan.spans {
            span.start += base;
            span.end += base;
            for edge in &mut span.relocations {
                edge.offset += base;
            }
        }
        for (pos, name) in &self.call_fixups {
            plan.edge(base + pos, name);
        }
        for (pos, name) in &self.extern_fixups {
            plan.imports.insert(name.clone());
            plan.edge(base + pos, name);
        }
        for (pos, off) in &self.str_fixups {
            plan.edge(base + pos, &format!("$str.{off}"));
        }
        let data = base + self.code.len();
        for (i, &off) in self.str_rodata_offs.iter().enumerate() {
            let end = self
                .str_rodata_offs
                .get(i + 1)
                .copied()
                .unwrap_or(self.rodata.len());
            plan.span(
                ".rodata",
                data + off,
                data + end,
                &format!("$str.{off}"),
                SpanKind::Data,
            );
        }
        Some(plan)
    }

    fn emit_runtime_helpers(&mut self, needs: &RuntimeNeeds) {
        if let Some(plan) = &mut self.plan {
            plan.planned
                .extend(needs.helpers.iter().map(|h| h.name().to_owned()));
        }
        for &helper in &needs.helpers {
            let start = self.code.len();
            self.fn_offsets.insert(helper.name().into(), start);
            match helper {
                Helper::PrintI64 => self.emit_runtime_print_i64(),
                Helper::PrintlnStr => self.emit_runtime_println_str(),
                Helper::OsCwd => self.emit_runtime_os_cwd(),
                Helper::FsRemoveFile => self.emit_runtime_fs_remove_file(),
                Helper::FsStat => self.emit_runtime_fs_stat(),
                Helper::FsReadDir => self.emit_runtime_fs_read_dir(),
                Helper::FsOpen => self.emit_runtime_fs_open(),
                Helper::NetListen => self.emit_runtime_net_tcp_listen(),
                Helper::NetConnect => self.emit_runtime_net_tcp_connect(),
                Helper::ExecSh => self.emit_runtime_os_exec_sh(),
                Helper::ThreadSpawn => self.emit_runtime_thread_spawn(),
                Helper::ThreadJoin => self.emit_runtime_thread_join(),
                Helper::Env => self.emit_runtime_env(),
                Helper::Popcount => {
                    let pos = self.emit_popcount_helper(POPCOUNT_BSS_OFFSET);
                    self.bss_fixups.push(pos);
                }
            }
            if let Some(plan) = &mut self.plan {
                plan.span(
                    ".text",
                    start,
                    self.code.len(),
                    helper.name(),
                    SpanKind::Helper,
                );
            }
        }
    }

    fn emit_enable_sse(&mut self) {
        self.emit(&[
            0x0f, 0x20, 0xc0, 0x66, 0x25, 0xfb, 0xff, 0x66, 0x83, 0xc8, 0x02,
        ]);
        self.emit(&[0x0f, 0x22, 0xc0, 0x0f, 0x20, 0xe0, 0x66, 0x0d, 0x00, 0x06]);
        self.emit(&[0x0f, 0x22, 0xe0]);
    }

    fn patch_calls(&mut self, module: &IrModule) -> Result<(), String> {
        self.call_tables.emit(
            &mut self.code,
            |id| {
                self.fn_offsets
                    .get(&module.functions.get(id.0 as usize)?.name)
                    .copied()
            },
            encode::patch_table_address,
        )?;
        if let Some(plan) = &mut self.plan {
            self.call_tables.record(plan, ".text", 0, |id| {
                module.functions[id.0 as usize].name.clone()
            });
        }
        for (patch_pos, target) in &self.call_fixups {
            let target_off = *self
                .fn_offsets
                .get(target)
                .ok_or_else(|| format!("codegen (x64): unresolved function '{}'", target))?;
            write_rel32(&mut self.code, *patch_pos, target_off);
        }
        Ok(())
    }

    fn patch_strings_rip(&mut self, code_len: usize) {
        for (patch_pos, str_off) in &self.str_fixups {
            let target_off = code_len + *str_off;
            write_rel32(&mut self.code, *patch_pos, target_off);
        }
    }

    fn patch_bss_rip(&mut self, code_vaddr: u64, bss_vaddr: u64) {
        for &patch_pos in &self.bss_fixups {
            let next_ip = code_vaddr + (patch_pos as u64) + 4;
            let rel = (bss_vaddr as i64 - next_ip as i64) as i32;
            self.code[patch_pos..patch_pos + 4].copy_from_slice(&rel.to_le_bytes());
        }
    }

    fn emit_rip_address(&mut self, dst: Operand) -> usize {
        let reg = dst.output();
        let pos = self.emit_lea_rip(reg);
        self.emit_write(dst, reg);
        pos
    }

    fn emit_load_rbp(&mut self, dst: Reg, disp: i32) {
        self.emit_load_reg_disp(dst, RBP, disp, MemWidth::I64);
    }

    fn emit_store_rbp(&mut self, disp: i32, src: Reg) {
        self.emit_store_reg_disp(RBP, disp, src, MemWidth::I64);
    }

    fn emit_lea_rbp(&mut self, dst: Reg, disp: i32) {
        self.emit_lea_reg_disp(dst, RBP, disp);
    }

    fn emit_call_placeholder(&mut self, target: &str) {
        let pos = self.emit_call_rel32();
        self.call_fixups.push((pos, target.to_string()));
    }
}

fn wrap_elf64_pie_wx(
    mut cg: CodegenX64,
    bss_size: u64,
    entry: &str,
    debug: Option<&DebugInfo<'_>>,
) -> Result<Vec<u8>, String> {
    let with_bss = bss_size != 0;
    let phdr_count: u64 = if with_bss { 3 } else { 2 };
    let header_size = EHDR_SIZE + PHDR_SIZE * phdr_count;
    let total_size = header_size + cg.code.len() as u64 + cg.rodata.len() as u64;
    let page = u64::from(PAGE_SIZE);
    let bss_vaddr = total_size.next_multiple_of(page);
    let mut out = Vec::with_capacity(total_size as usize);

    out.extend_from_slice(&[0x7f, b'E', b'L', b'F', 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
    out.extend_from_slice(&3u16.to_le_bytes());
    out.extend_from_slice(&62u16.to_le_bytes());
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

    out.extend_from_slice(&1u32.to_le_bytes());
    out.extend_from_slice(&5u32.to_le_bytes());
    out.extend_from_slice(&0u64.to_le_bytes());
    out.extend_from_slice(&0u64.to_le_bytes());
    out.extend_from_slice(&0u64.to_le_bytes());
    out.extend_from_slice(&total_size.to_le_bytes());
    out.extend_from_slice(&total_size.to_le_bytes());
    out.extend_from_slice(&page.to_le_bytes());

    if with_bss {
        cg.patch_bss_rip(header_size, bss_vaddr);
        out.extend_from_slice(&1u32.to_le_bytes());
        out.extend_from_slice(&6u32.to_le_bytes());
        out.extend_from_slice(&0u64.to_le_bytes());
        out.extend_from_slice(&bss_vaddr.to_le_bytes());
        out.extend_from_slice(&bss_vaddr.to_le_bytes());
        out.extend_from_slice(&0u64.to_le_bytes());
        out.extend_from_slice(&bss_size.to_le_bytes());
        out.extend_from_slice(&page.to_le_bytes());
    }

    out.extend_from_slice(&0x6474e551u32.to_le_bytes());
    out.extend_from_slice(&6u32.to_le_bytes());
    out.extend_from_slice(&0u64.to_le_bytes());
    out.extend_from_slice(&0u64.to_le_bytes());
    out.extend_from_slice(&0u64.to_le_bytes());
    out.extend_from_slice(&0u64.to_le_bytes());
    out.extend_from_slice(&0u64.to_le_bytes());
    out.extend_from_slice(&16u64.to_le_bytes());

    let plan = cg.finish_plan(out.len());
    if let Some(debug) = debug {
        let functions = debug.functions(
            &cg.fn_offsets,
            &cg.lines,
            entry,
            header_size,
            cg.call_tables.text_end(cg.code.len()),
        )?;
        object::append_debug_sections(
            &mut out,
            cg.code,
            cg.rodata,
            with_bss.then_some((bss_vaddr, bss_size)),
            &functions,
        )?;
    } else {
        out.extend_from_slice(&cg.code);
        out.extend_from_slice(&cg.rodata);
    }
    if let Some(plan) = plan {
        live::publish(plan);
    }
    Ok(out)
}

#[cfg(test)]
mod tests;
