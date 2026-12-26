mod abi;
mod indexed;
mod integer;
mod object;
mod runtime;
mod scalar;
mod select;

use runtime::{Helper, RuntimeNeeds};
use std::collections::BTreeMap;
use std::fs;
#[cfg(unix)]
use std::os::unix::fs::PermissionsExt;

use word_ast::ast::{Expr, ExprKind, Program, Stmt, StmtKind};
use word_ir::debug::DebugInfo;
use word_ir::live::{self, RuntimePlan, SpanKind};
use word_ir::regalloc::{allocate_with_caller_saved, Allocation, CopyOp, Location};
use word_ir::{
    align_up_i32, BasicBlock, Inst, IntrinsicKind, IrFunc, IrModule, IrRetTy, IrType, IrUnOp,
    MemWidth, Terminator, ValueId,
};
use word_ir_lower::{compile_to_ir, LowerOptions};

const EHDR_SIZE: u64 = 64;
const PHDR_SIZE: u64 = 56;
const PAGE_SIZE: u32 = 4096;
const FUTEX_WAIT_PRIVATE: i64 = 128;
const FUTEX_WAKE_PRIVATE: i64 = 129;
const CLOCK_FORBIDDEN: &str = "E_TARGET_UNSUPPORTED: codegen (baremetal-x64): Linux-only intrinsic 'clock.now_ns' is forbidden on bare-metal target";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Reg {
    code: u8,
    ext: bool,
}

impl Reg {
    const fn new(id: u8) -> Self {
        Self {
            code: id & 7,
            ext: id >= 8,
        }
    }
}

const RAX: Reg = Reg::new(0);
const RCX: Reg = Reg::new(1);
const RDX: Reg = Reg::new(2);
const RSP: Reg = Reg::new(4);
const RBP: Reg = Reg::new(5);
const RSI: Reg = Reg::new(6);
const RDI: Reg = Reg::new(7);
const R8: Reg = Reg::new(8);
const R9: Reg = Reg::new(9);
const R10: Reg = Reg::new(10);
const R11: Reg = Reg::new(11);
const XMM0: Reg = Reg::new(0);

const CALLEE_SAVED: [u8; 5] = [3, 12, 13, 14, 15];
const CALLER_SAVED: [u8; 2] = [8, 9];
const XMM_POOL: [u8; 8] = [8, 9, 10, 11, 12, 13, 14, 15];
const ABI_ARG_REGS: [Reg; 6] = [RDI, RSI, RDX, RCX, R8, R9];

fn rex(w: bool, r: bool, x: bool, b: bool) -> u8 {
    0x40 | ((w as u8) << 3) | ((r as u8) << 2) | ((x as u8) << 1) | (b as u8)
}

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
        IntrinsicKind::IoWriteStr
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
            StmtKind::IndexAssign { index, value, .. } => {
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

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Operand {
    Reg(Reg),
    Xmm(Reg),
    Stack(i32),
    Imm(i32),
}

impl Operand {
    fn output(self) -> Reg {
        match self {
            Self::Reg(reg) => reg,
            Self::Stack(_) | Self::Xmm(_) => RAX,
            Self::Imm(_) => unreachable!("immediate destination"),
        }
    }

    fn float(self) -> Result<Self, String> {
        match self {
            Self::Xmm(_) | Self::Stack(_) => Ok(self),
            _ => Err("codegen (x64): expected a floating-point operand".to_string()),
        }
    }

    fn xmm_output(self) -> Reg {
        match self {
            Self::Xmm(reg) => reg,
            Self::Stack(_) => XMM0,
            _ => unreachable!("expected floating-point destination"),
        }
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
        let allocation =
            allocate_with_caller_saved(func, &CALLEE_SAVED, &[], &CALLER_SAVED, &XMM_POOL, |v| {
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
    call_fixups: Vec<(usize, String)>,
    extern_fixups: Vec<(usize, String)>,
    is_baremetal: bool,
    plan: Option<RuntimePlan>,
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
                return wrap_elf64_pie_wx(cg, false, &entry_fn.name, debug);
            }
        }

        let mut cg = Self::new(module, false);
        let needs = RuntimeNeeds::scan(module);
        if needs.initial_stack {
            cg.emit(&[0x4c, 0x8d, 0x1d]);
            let bss_pos = cg.code.len();
            cg.emit_i32(0);
            cg.bss_fixups.push(bss_pos);
            cg.emit(&[0x49, 0x89, 0x23]);
        }
        cg.emit(&[0x48, 0x83, 0xe4, 0xf0]);
        cg.emit_call_placeholder(&entry_fn.name);
        cg.emit(&[0x48, 0x89, 0xc7, 0xb8, 231, 0, 0, 0, 0x0f, 0x05]);

        cg.record_startup();
        cg.emit_runtime_helpers(&needs);

        for func in &module.functions {
            cg.compile_ir_fn(module, func)?;
        }

        cg.patch_calls()?;
        cg.patch_strings_rip(cg.code.len());
        wrap_elf64_pie_wx(cg, needs.initial_stack, &entry_fn.name, debug)
    }

    pub fn compile_to_elf(program: &Program, out_path: &str) -> Result<usize, String> {
        let elf = Self::compile_to_elf_bytes(program)?;
        fs::write(out_path, &elf).map_err(|e| format!("failed to write {}: {}", out_path, e))?;
        #[cfg(unix)]
        fs::set_permissions(out_path, fs::Permissions::from_mode(0o755))
            .map_err(|e| e.to_string())?;
        Ok(elf.len())
    }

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

        cg.patch_calls()?;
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

    pub fn compile_to_baremetal(
        program: &Program,
        out_path: &str,
        load_addr: u64,
    ) -> Result<usize, String> {
        let raw = Self::compile_to_baremetal_bytes(program, load_addr)?;
        fs::write(out_path, &raw).map_err(|e| format!("failed to write {}: {}", out_path, e))?;
        Ok(raw.len())
    }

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
        let needs = RuntimeNeeds::scan(module);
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
        for func in &module.functions {
            let start = cg.code.len();
            cg.compile_ir_fn(module, func)?;
            ranges.push((start, cg.code.len()));
        }
        cg.patch_calls()?;

        let funcs: Vec<object::FuncSym<'_>> = module
            .functions
            .iter()
            .zip(&ranges)
            .map(|(f, &(start, end))| object::FuncSym {
                name: f.export_name.as_deref().unwrap_or(&f.name),
                offset: start as u64,
                size: (end - start) as u64,
                global: f.is_pub || f.is_extern_c,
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
                Helper::FsOpen => self.emit_runtime_fs_open(),
                Helper::NetListen => self.emit_runtime_net_tcp_listen(),
                Helper::NetConnect => self.emit_runtime_net_tcp_connect(),
                Helper::ExecSh => self.emit_runtime_os_exec_sh(),
                Helper::ThreadSpawn => self.emit_runtime_thread_spawn(),
                Helper::ThreadJoin => self.emit_runtime_thread_join(),
                Helper::Env => self.emit_runtime_env(),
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

    fn compile_ir_fn(&mut self, module: &IrModule, func: &IrFunc) -> Result<(), String> {
        let start = self.code.len();
        self.fn_offsets.insert(func.name.clone(), start);
        self.emit_function_body(module, func)?;
        if let Some(plan) = &mut self.plan {
            plan.span(
                ".text",
                start,
                self.code.len(),
                &func.name,
                SpanKind::Function,
            );
        }
        Ok(())
    }

    fn emit_function_body(&mut self, module: &IrModule, func: &IrFunc) -> Result<(), String> {
        if let Some(c) = func.leaf_const_ret {
            self.emit_mov_rax_imm64(c);
            if matches!(func.ret_ty, IrRetTy::Scalar(t) if t.is_float()) {
                self.emit_gpr_to_xmm(XMM0, RAX);
            }
            self.emit(&[0xc3]);
            return Ok(());
        }

        let frame = FrameLayout::build(func)?;

        self.emit(&[0x55, 0x48, 0x89, 0xe5]);
        for &id in &frame.allocation.used_gprs {
            self.emit_push_pop(Reg::new(id), 0x50);
        }
        self.emit_frame_alloc(frame.frame_size - frame.saved_bytes());
        self.emit_params(func, &frame)?;

        let mut block_offsets: Vec<Option<usize>> = vec![None; func.blocks.len()];
        let mut block_fixups: Vec<(usize, usize)> = Vec::new();

        let uses = func.use_counts();
        let exits = select::plan(func, &frame, &uses);
        for (bb_idx, bb) in func.blocks.iter().enumerate() {
            let mut insts = match &exits[bb_idx] {
                select::Exit::Omit => continue,
                select::Exit::Normal => bb.insts.as_slice(),
                select::Exit::Select(_) => &bb.insts[..bb.insts.len() - 1],
            };
            block_offsets[bb_idx] = Some(self.code.len());
            while let Some((inst, rest)) = insts.split_first() {
                if let Some((load, count)) = indexed::match_load(insts, func, &frame, &uses) {
                    self.emit_indexed_load(load);
                    insts = &insts[count..];
                } else {
                    self.emit_inst(module, func, &frame, inst)?;
                    insts = rest;
                }
            }
            if let select::Exit::Select(select) = &exits[bb_idx] {
                self.emit_select(select);
                if select.target <= bb_idx
                    || exits[bb_idx + 1..select.target]
                        .iter()
                        .any(|exit| !matches!(exit, select::Exit::Omit))
                {
                    block_fixups.push((self.emit_jmp_placeholder(), select.target));
                }
            } else {
                self.emit_terminator(func, &frame, bb, bb_idx, &mut block_fixups)?;
            }
        }

        for (patch_pos, target_idx) in block_fixups {
            let target_off = block_offsets
                .get(target_idx)
                .and_then(|o| *o)
                .ok_or_else(|| {
                    format!(
                        "codegen (x64): unresolved block bb{} in '{}'",
                        target_idx, func.name
                    )
                })?;
            self.patch_rel32(patch_pos, target_off);
        }

        Ok(())
    }

    fn emit_epilogue(&mut self, frame: &FrameLayout) {
        if frame.saved_bytes() == 0 {
            self.emit(&[0xc9, 0xc3]);
            return;
        }
        if frame.frame_size != frame.saved_bytes() {
            self.emit_lea_rbp(RSP, -(frame.saved_bytes() as i32));
        }
        for &id in frame.allocation.used_gprs.iter().rev() {
            self.emit_push_pop(Reg::new(id), 0x58);
        }
        self.emit(&[0x5d, 0xc3]);
    }

    fn emit_push_pop(&mut self, reg: Reg, opcode: u8) {
        if reg.ext {
            self.emit(&[0x41]);
        }
        self.emit(&[opcode | reg.code]);
    }

    fn emit_read(&mut self, dst: Reg, src: Operand) {
        match src {
            Operand::Reg(reg) => self.emit_mov_reg_reg(dst, reg),
            Operand::Xmm(reg) => self.emit_xmm_to_gpr(dst, reg, true),
            Operand::Stack(disp) => self.emit_load_rbp(dst, disp),
            Operand::Imm(v) => self.emit_mov_reg_imm64(dst, i64::from(v)),
        }
    }

    fn emit_write(&mut self, dst: Operand, src: Reg) {
        match dst {
            Operand::Reg(reg) => self.emit_mov_reg_reg(reg, src),
            Operand::Xmm(reg) => self.emit_gpr_to_xmm(reg, src),
            Operand::Stack(disp) => self.emit_store_rbp(disp, src),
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
            (Operand::Stack(disp), Operand::Xmm(reg)) => self.emit_xmm_store(RBP, disp, reg, false),
            _ => {
                self.emit_read(R11, src);
                self.emit_write(dst, R11);
            }
        }
    }

    fn copy_width(size: i32) -> Option<MemWidth> {
        match size {
            1 => Some(MemWidth::U8),
            2 => Some(MemWidth::U16),
            4 => Some(MemWidth::U32),
            8 | 16 => Some(MemWidth::U64),
            _ => None,
        }
    }

    fn emit_inst(
        &mut self,
        module: &IrModule,
        func: &IrFunc,
        frame: &FrameLayout,
        inst: &Inst,
    ) -> Result<(), String> {
        match inst {
            Inst::Debug(event) => self
                .lines
                .event(self.code.len(), event, 6, &frame.slot_disps)?,
            Inst::SourceLine(source) => self.lines.record(self.code.len(), *source),
            Inst::ConstInt { dst, val, .. } => {
                let dst = frame.value(*dst)?;
                if !matches!(dst, Operand::Imm(_)) {
                    self.emit_mov_reg_imm64(dst.output(), *val);
                    self.emit_write(dst, dst.output());
                }
            }
            Inst::StrPtr { dst, str_id } => {
                let str_off = *self
                    .str_rodata_offs
                    .get(str_id.0 as usize)
                    .ok_or_else(|| format!("codegen (x64): invalid StrId({})", str_id.0))?;
                let pos = self.emit_rip_address(frame.value(*dst)?);
                self.str_fixups.push((pos, str_off));
            }
            Inst::BinOp { dst, op, lhs, rhs } => {
                let ty = value_type(func, *lhs)?;
                if ty.is_float() != op.is_float() {
                    return Err(format!("codegen (x64): {:?} on {:?} operands", op, ty));
                }
                let dst = frame.value(*dst)?;
                let lhs = frame.value(*lhs)?;
                let rhs = frame.value(*rhs)?;
                if ty.is_float() {
                    self.emit_float_binop(*op, ty, dst, lhs.float()?, rhs.float()?)?;
                } else {
                    self.emit_int_binop(*op, ty.is_unsigned64(), dst, lhs, rhs)?;
                }
            }
            Inst::UnOp { dst, op, val } => {
                let dst = frame.value(*dst)?;
                let out = dst.output();
                let src = frame.value(*val)?;
                match op {
                    IrUnOp::Neg => {
                        self.emit_read(out, src);
                        self.emit_group(0xf7, 3, out);
                    }
                    IrUnOp::FNeg => {
                        self.emit_read(RAX, src);
                        match value_type(func, *val)? {
                            IrType::F32 => self.emit(&[0x0f, 0xba, 0xf8, 0x1f]),
                            IrType::F64 => self.emit(&[0x48, 0x0f, 0xba, 0xf8, 0x3f]),
                            ty => return Err(format!("codegen (x64): FNeg on {:?}", ty)),
                        }
                    }
                    IrUnOp::Not => {
                        self.emit_test(src);
                        self.emit_setcc(out, 0x94);
                    }
                }
                self.emit_write(dst, out);
            }
            Inst::MaskU8 { dst, val } => {
                self.emit_int_cast(frame.value(*dst)?, frame.value(*val)?, IrType::U8);
            }
            Inst::ConstFloat { dst, bits, .. } => {
                self.emit_mov_rax_imm64(*bits as i64);
                self.emit_write(frame.value(*dst)?, RAX);
            }
            Inst::Cast { dst, val, from, to } => {
                let dst = frame.value(*dst)?;
                let src = frame.value(*val)?;
                if from.is_float() || to.is_float() {
                    self.emit_float_cast(*from, *to, dst, src);
                } else {
                    self.emit_int_cast(dst, src, *to);
                }
            }
            Inst::FuncAddr { dst, func } => {
                let target = module.functions.get(func.0 as usize).ok_or_else(|| {
                    format!("codegen (x64): invalid FuncId({}) in FuncAddr", func.0)
                })?;
                let pos = self.emit_rip_address(frame.value(*dst)?);
                self.call_fixups.push((pos, target.name.clone()));
            }
            Inst::SlotAddr { dst, slot } => {
                let disp = *frame
                    .slot_disps
                    .get(slot.0 as usize)
                    .ok_or_else(|| format!("codegen (x64): invalid SlotId({})", slot.0))?;
                let dst = frame.value(*dst)?;
                self.emit_lea_rbp(dst.output(), disp);
                self.emit_write(dst, dst.output());
            }
            Inst::SRetAddr { dst } => {
                let sret_disp = frame.sret_disp.ok_or_else(|| {
                    "codegen (x64): SRetAddr used in function without SRet".to_string()
                })?;
                self.emit_copy(frame.value(*dst)?, Operand::Stack(sret_disp));
            }
            Inst::Load {
                dst,
                addr,
                offset,
                width,
            } => {
                let base = self.input_reg(frame.value(*addr)?, R10);
                let dst = frame.value(*dst)?;
                self.emit_value_load(dst, base, None, *offset, *width);
            }
            Inst::Store {
                addr,
                offset,
                val,
                width,
            } => {
                let base = self.input_reg(frame.value(*addr)?, R10);
                let src = frame.value(*val)?;
                if let Operand::Xmm(reg) = src {
                    self.emit_xmm_store(base, *offset, reg, *width == MemWidth::F32);
                } else {
                    let reg = self.input_reg(src, R11);
                    self.emit_store_reg_disp(base, *offset, reg, *width);
                }
            }
            Inst::MemCopy { dst, src, size } => {
                if *size <= 0 {
                    return Ok(());
                }
                if let Some(width) = Self::copy_width(*size) {
                    let dst = self.input_reg(frame.value(*dst)?, R10);
                    let src = self.input_reg(frame.value(*src)?, R11);
                    self.emit_load_reg_disp(RAX, src, 0, width);
                    if *size == 16 {
                        self.emit_load_reg_disp(RDX, src, 8, width);
                    }
                    self.emit_store_reg_disp(dst, 0, RAX, width);
                    if *size == 16 {
                        self.emit_store_reg_disp(dst, 8, RDX, width);
                    }
                } else {
                    self.emit_read(RDI, frame.value(*dst)?);
                    self.emit_read(RSI, frame.value(*src)?);
                    self.emit_mov_reg_imm64(RCX, i64::from(*size));
                    self.emit_memmove();
                }
            }
            Inst::MemZero { dst, size } => {
                if *size <= 0 {
                    return Ok(());
                }
                self.emit_mov_reg_imm64(RAX, 0);
                if let Some(width) = Self::copy_width(*size) {
                    let dst = self.input_reg(frame.value(*dst)?, R10);
                    self.emit_store_reg_disp(dst, 0, RAX, width);
                    if *size == 16 {
                        self.emit_store_reg_disp(dst, 8, RAX, width);
                    }
                } else {
                    self.emit_read(RDI, frame.value(*dst)?);
                    self.emit_mov_reg_imm64(RCX, i64::from(*size));
                    self.emit(&[0xfc, 0xf3, 0xaa]);
                }
            }
            Inst::Call { .. } | Inst::ExternCall { .. } => {
                self.emit_call(module, frame, inst)?;
            }
            Inst::Intrinsic {
                dst,
                dst_len,
                kind,
                args,
            } => {
                self.emit_intrinsic(frame, *kind, args, *dst, *dst_len)?;
            }
        }
        Ok(())
    }

    fn emit_intrinsic(
        &mut self,
        frame: &FrameLayout,
        kind: IntrinsicKind,
        args: &[ValueId],
        dst: Option<ValueId>,
        dst_len: Option<ValueId>,
    ) -> Result<(), String> {
        match kind {
            IntrinsicKind::IoWriteStr | IntrinsicKind::IoWriteFloat => {
                if args.len() != 2 {
                    return Err(format!(
                        "codegen (x64): IoWriteStr expects 2 args, got {}",
                        args.len()
                    ));
                }
                self.emit_read(RSI, frame.value(args[0])?);
                self.emit_read(RDX, frame.value(args[1])?);
                self.emit(&[0xbf, 1, 0, 0, 0, 0xb8, 1, 0, 0, 0, 0x0f, 0x05]);
            }
            IntrinsicKind::IoWrite => match args.len() {
                1 => {
                    self.emit_read(RDI, frame.value(args[0])?);
                    self.emit(&[0x31, 0xf6]);
                    self.emit_call_placeholder(Helper::PrintI64.name());
                }
                2 => {
                    self.emit_read(RSI, frame.value(args[0])?);
                    self.emit_read(RDX, frame.value(args[1])?);
                    self.emit(&[0xbf, 1, 0, 0, 0, 0xb8, 1, 0, 0, 0, 0x0f, 0x05]);
                }
                3 => {
                    self.emit_read(RDI, frame.value(args[0])?);
                    self.emit_read(RSI, frame.value(args[1])?);
                    self.emit_read(RDX, frame.value(args[2])?);
                    self.emit(&[0xb8, 1, 0, 0, 0, 0x0f, 0x05]);
                }
                n => {
                    return Err(format!(
                        "codegen (x64): IoWrite expects 1..=3 args, got {}",
                        n
                    ));
                }
            },
            IntrinsicKind::IoPrintI64 => match args.len() {
                1 => {
                    self.emit_read(RDI, frame.value(args[0])?);
                    self.emit(&[0x31, 0xf6]);
                    self.emit_call_placeholder(Helper::PrintI64.name());
                }
                2 => {
                    self.emit_read(RDI, frame.value(args[0])?);
                    self.emit_read(RSI, frame.value(args[1])?);
                    self.emit_call_placeholder(Helper::PrintI64.name());
                }
                n => {
                    return Err(format!(
                        "codegen (x64): IoPrintI64 expects 1 or 2 args, got {}",
                        n
                    ));
                }
            },
            IntrinsicKind::IoPrintln => match args.len() {
                2 => {
                    self.emit_read(RDI, frame.value(args[0])?);
                    self.emit_read(RSI, frame.value(args[1])?);
                    self.emit_call_placeholder(Helper::PrintlnStr.name());
                }
                1 => {
                    self.emit_read(RDI, frame.value(args[0])?);
                    self.emit(&[0xbe, 1, 0, 0, 0]);
                    self.emit_call_placeholder(Helper::PrintI64.name());
                }
                n => {
                    return Err(format!(
                        "codegen (x64): IoPrintln expects 1 or 2 args, got {}",
                        n
                    ));
                }
            },
            IntrinsicKind::ClockNowNs => {
                if self.is_baremetal {
                    self.emit(&[0x0f, 0x31, 0x48, 0xc1, 0xe2, 0x20, 0x48, 0x09, 0xd0]);
                } else {
                    self.emit(&[0x48, 0x83, 0xec, 0x10]);
                    self.emit(&[0x48, 0xc7, 0xc0, 0xe4, 0x00, 0x00, 0x00]);
                    self.emit(&[0x48, 0xc7, 0xc7, 0x01, 0x00, 0x00, 0x00]);
                    self.emit(&[0x48, 0x89, 0xe6, 0x0f, 0x05]);
                    self.emit(&[0x48, 0x8b, 0x04, 0x24, 0x48, 0x69, 0xc0]);
                    self.emit_u32(1_000_000_000);
                    self.emit(&[0x48, 0x03, 0x44, 0x24, 0x08, 0x48, 0x83, 0xc4, 0x10]);
                }
            }
            IntrinsicKind::MemAlloc => {
                if args.len() != 1 {
                    return Err(format!(
                        "codegen (x64): MemAlloc expects 1 arg, got {}",
                        args.len()
                    ));
                }
                self.emit_read(RSI, frame.value(args[0])?);
                self.emit_nonzero_rsi();
                self.emit(&[0x31, 0xff]);
                self.emit(&[0x48, 0xc7, 0xc2, 0x03, 0x00, 0x00, 0x00]);
                self.emit(&[0x49, 0xc7, 0xc2, 0x22, 0x00, 0x00, 0x00]);
                self.emit(&[0x49, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff]);
                self.emit(&[
                    0x4d, 0x31, 0xc9, 0x48, 0xc7, 0xc0, 0x09, 0x00, 0x00, 0x00, 0x0f, 0x05,
                ]);
                self.emit_trap_on_errno();
            }
            IntrinsicKind::MemRealloc => {
                let [ptr, old, new] = args else {
                    return Err(format!(
                        "codegen (x64): MemRealloc expects 3 args, got {}",
                        args.len()
                    ));
                };
                self.emit_read(RDI, frame.value(*ptr)?);
                self.emit_read(RSI, frame.value(*old)?);
                self.emit_read(RDX, frame.value(*new)?);
                self.emit_mremap();
            }
            IntrinsicKind::MemFree => {
                if args.len() != 2 {
                    return Err(format!(
                        "codegen (x64): MemFree expects 2 args, got {}",
                        args.len()
                    ));
                }
                self.emit_read(RDI, frame.value(args[0])?);
                self.emit_read(RSI, frame.value(args[1])?);
                self.emit_nonzero_rsi();
                self.emit(&[0xb8, 0x0b, 0x00, 0x00, 0x00, 0x0f, 0x05]);
            }
            IntrinsicKind::OsArgc => {
                self.emit(&[0x48, 0x8d, 0x05]);
                let pos = self.code.len();
                self.emit_i32(0);
                self.bss_fixups.push(pos);
                self.emit(&[0x48, 0x8b, 0x00, 0x48, 0x8b, 0x00]);
            }
            IntrinsicKind::OsArgv => {
                if args.len() != 1 {
                    return Err(format!(
                        "codegen (x64): OsArgv expects 1 arg, got {}",
                        args.len()
                    ));
                }
                self.emit_read(RAX, frame.value(args[0])?);
                self.emit(&[0x48, 0x8d, 0x0d]);
                let pos = self.code.len();
                self.emit_i32(0);
                self.bss_fixups.push(pos);
                self.emit(&[0x48, 0x8b, 0x09]);
                self.emit(&[0x48, 0x85, 0xc0]);
                let js_oob = self.emit_jcc_placeholder(0x88);
                self.emit(&[0x48, 0x3b, 0x01]);
                let jge_oob = self.emit_jcc_placeholder(0x8d);
                self.emit(&[0x48, 0x8b, 0x44, 0xc1, 0x08]);
                self.emit(&[0x31, 0xd2, 0x48, 0x85, 0xc0]);
                let jz_done = self.emit_jz_placeholder();
                let len_loop = self.code.len();
                self.emit(&[0x80, 0x3c, 0x10, 0x00]);
                let je_done = self.emit_jz_placeholder();
                self.emit(&[0x48, 0xff, 0xc2]);
                let jmp_back = self.emit_jmp_placeholder();
                self.patch_rel32(jmp_back, len_loop);

                let oob_off = self.code.len();
                self.patch_rel32(js_oob, oob_off);
                self.patch_rel32(jge_oob, oob_off);
                self.emit(&[0x31, 0xc0, 0x31, 0xd2]);

                let done_off = self.code.len();
                self.patch_rel32(jz_done, done_off);
                self.patch_rel32(je_done, done_off);
            }
            IntrinsicKind::OsExecSh => {
                if args.len() != 2 {
                    return Err(format!(
                        "codegen (x64): OsExecSh expects 2 args, got {}",
                        args.len()
                    ));
                }
                self.emit_read(RDI, frame.value(args[0])?);
                self.emit_read(RSI, frame.value(args[1])?);
                self.emit_call_placeholder(Helper::ExecSh.name());
            }
            IntrinsicKind::FsOpen => {
                if args.len() != 4 {
                    return Err(format!(
                        "codegen (x64): FsOpen expects 4 args, got {}",
                        args.len()
                    ));
                }
                self.emit_read(RDI, frame.value(args[0])?);
                self.emit_read(RSI, frame.value(args[1])?);
                self.emit_read(RDX, frame.value(args[2])?);
                self.emit_read(RCX, frame.value(args[3])?);
                self.emit_call_placeholder(Helper::FsOpen.name());
            }
            IntrinsicKind::FsRead => {
                if args.len() != 3 {
                    return Err(format!(
                        "codegen (x64): FsRead expects 3 args, got {}",
                        args.len()
                    ));
                }
                self.emit_read(RDI, frame.value(args[0])?);
                self.emit_read(RSI, frame.value(args[1])?);
                self.emit_read(RDX, frame.value(args[2])?);
                self.emit(&[0x31, 0xc0, 0x0f, 0x05]);
            }
            IntrinsicKind::FsWrite => {
                if args.len() != 3 {
                    return Err(format!(
                        "codegen (x64): FsWrite expects 3 args, got {}",
                        args.len()
                    ));
                }
                self.emit_read(RDI, frame.value(args[0])?);
                self.emit_read(RSI, frame.value(args[1])?);
                self.emit_read(RDX, frame.value(args[2])?);
                self.emit(&[0xb8, 1, 0, 0, 0, 0x0f, 0x05]);
            }
            IntrinsicKind::FsClose | IntrinsicKind::NetClose => {
                if args.len() != 1 {
                    return Err(format!(
                        "codegen (x64): {:?} expects 1 arg, got {}",
                        kind,
                        args.len()
                    ));
                }
                self.emit_read(RDI, frame.value(args[0])?);
                self.emit(&[0xb8, 3, 0, 0, 0, 0x0f, 0x05]);
            }
            IntrinsicKind::NetTcpListen => {
                if args.len() != 1 {
                    return Err(format!(
                        "codegen (x64): NetTcpListen expects 1 arg, got {}",
                        args.len()
                    ));
                }
                self.emit_read(RDI, frame.value(args[0])?);
                self.emit_call_placeholder(Helper::NetListen.name());
            }
            IntrinsicKind::NetTcpAccept => {
                if args.len() != 1 {
                    return Err(format!(
                        "codegen (x64): NetTcpAccept expects 1 arg, got {}",
                        args.len()
                    ));
                }
                self.emit_read(RDI, frame.value(args[0])?);
                self.emit(&[0x31, 0xf6, 0x31, 0xd2, 0xb8, 43, 0, 0, 0, 0x0f, 0x05]);
            }
            IntrinsicKind::NetTcpConnect => {
                if args.len() != 2 {
                    return Err(format!(
                        "codegen (x64): NetTcpConnect expects 2 args, got {}",
                        args.len()
                    ));
                }
                self.emit_read(RDI, frame.value(args[0])?);
                self.emit_read(RSI, frame.value(args[1])?);
                self.emit_call_placeholder(Helper::NetConnect.name());
            }
            IntrinsicKind::NetSend => {
                if args.len() != 3 {
                    return Err(format!(
                        "codegen (x64): NetSend expects 3 args, got {}",
                        args.len()
                    ));
                }
                self.emit_read(RDI, frame.value(args[0])?);
                self.emit_read(RSI, frame.value(args[1])?);
                self.emit_read(RDX, frame.value(args[2])?);
                self.emit(&[
                    0x41, 0xba, 0x00, 0x40, 0x00, 0x00, 0x45, 0x31, 0xc0, 0x45, 0x31, 0xc9, 0xb8,
                    44, 0, 0, 0, 0x0f, 0x05,
                ]);
            }
            IntrinsicKind::NetRecv => {
                if args.len() != 3 {
                    return Err(format!(
                        "codegen (x64): NetRecv expects 3 args, got {}",
                        args.len()
                    ));
                }
                self.emit_read(RDI, frame.value(args[0])?);
                self.emit_read(RSI, frame.value(args[1])?);
                self.emit_read(RDX, frame.value(args[2])?);
                self.emit(&[
                    0x45, 0x31, 0xd2, 0x45, 0x31, 0xc0, 0x45, 0x31, 0xc9, 0xb8, 45, 0, 0, 0, 0x0f,
                    0x05,
                ]);
            }
            IntrinsicKind::HwOut => {
                if args.len() != 2 {
                    return Err(format!(
                        "codegen (x64): HwOut expects 2 args, got {}",
                        args.len()
                    ));
                }
                self.emit_read(RDX, frame.value(args[0])?);
                self.emit_read(RAX, frame.value(args[1])?);
                self.emit(&[0xee]);
            }
            IntrinsicKind::HwIn => {
                if args.len() != 1 {
                    return Err(format!(
                        "codegen (x64): HwIn expects 1 arg, got {}",
                        args.len()
                    ));
                }
                self.emit_read(RDX, frame.value(args[0])?);
                self.emit(&[0x31, 0xc0, 0xec]);
            }
            IntrinsicKind::MemMove => {
                self.load_args(frame, kind, args, &[RDI, RSI, RCX])?;
                self.emit_memmove();
            }
            IntrinsicKind::Trap => {
                self.load_args(frame, kind, args, &[])?;
                self.emit(&[0x0f, 0x0b]);
            }
            IntrinsicKind::AtomicLoad => {
                self.load_args(frame, kind, args, &[RCX])?;
                self.emit(&[0x48, 0x8b, 0x01]);
            }
            IntrinsicKind::AtomicStore => {
                self.load_args(frame, kind, args, &[RCX, RAX])?;
                self.emit(&[0x48, 0x87, 0x01]);
            }
            IntrinsicKind::AtomicCas => {
                self.load_args(frame, kind, args, &[RCX, RAX, RDX])?;
                self.emit(&[0xf0, 0x48, 0x0f, 0xb1, 0x11]);
            }
            IntrinsicKind::AtomicFetchAdd => {
                self.load_args(frame, kind, args, &[RCX, RAX])?;
                self.emit(&[0xf0, 0x48, 0x0f, 0xc1, 0x01]);
            }
            IntrinsicKind::SyncWait => {
                self.load_args(frame, kind, args, &[RDI, RDX])?;
                self.emit(&[0x89, 0xd2]);
                self.emit_futex(FUTEX_WAIT_PRIVATE);
            }
            IntrinsicKind::SyncWakeOne => {
                self.load_args(frame, kind, args, &[RDI])?;
                self.emit_mov_reg_imm64(RDX, 1);
                self.emit_futex(FUTEX_WAKE_PRIVATE);
            }
            IntrinsicKind::ThreadSpawn => {
                self.load_args(frame, kind, args, &[RDI, RSI])?;
                self.emit_call_placeholder(Helper::ThreadSpawn.name());
            }
            IntrinsicKind::ThreadJoin => {
                self.load_args(frame, kind, args, &[RDI])?;
                self.emit_call_placeholder(Helper::ThreadJoin.name());
            }
            IntrinsicKind::OsExit => {
                self.load_args(frame, kind, args, &[RDI])?;
                self.emit(&[0xb8, 231, 0, 0, 0, 0x0f, 0x05]);
            }
            IntrinsicKind::OsEnvLen => {
                self.load_args(frame, kind, args, &[RDI, RSI])?;
                self.emit_call_placeholder(Helper::Env.name());
                self.emit_mov_reg_reg(RAX, RDX);
            }
            IntrinsicKind::OsEnv => {
                self.load_args(frame, kind, args, &[RDI, RSI])?;
                self.emit_call_placeholder(Helper::Env.name());
                self.emit(&[0x48, 0x85, 0xd2, 0x79, 0x02, 0x31, 0xd2]);
            }
            IntrinsicKind::OsSyscall6 => {
                self.load_args(frame, kind, args, &[RAX, RDI, RSI, RDX, R10, R8, R9])?;
                self.emit(&[0x0f, 0x05]);
            }
        }

        if let Some(d) = dst {
            self.emit_write(frame.value(d)?, RAX);
        }
        if let Some(dl) = dst_len {
            self.emit_write(frame.value(dl)?, RDX);
        }
        Ok(())
    }

    fn emit_edge_copies(&mut self, frame: &FrameLayout, copies: Vec<CopyOp>) {
        for op in copies {
            match op {
                CopyOp::Move { src, dst } => self.emit_copy(frame.operand(dst), frame.operand(src)),
                CopyOp::SaveToScratch { src } => self.emit_read(R10, frame.operand(src)),
                CopyOp::RestoreFromScratch { dst } => self.emit_write(frame.operand(dst), R10),
            }
        }
    }

    fn emit_terminator(
        &mut self,
        func: &IrFunc,
        frame: &FrameLayout,
        bb: &BasicBlock,
        bb_idx: usize,
        block_fixups: &mut Vec<(usize, usize)>,
    ) -> Result<(), String> {
        match &bb.term {
            Terminator::Jump { target, args } => {
                let target_idx = target.0 as usize;
                let target_bb = func.blocks.get(target_idx).ok_or_else(|| {
                    format!(
                        "codegen (x64): Jump target bb{} out of bounds in '{}'",
                        target.0, func.name
                    )
                })?;
                self.emit_edge_copies(frame, frame.allocation.edge_copies(target_bb, args)?);
                if target_idx != bb_idx + 1 {
                    let pos = self.emit_jmp_placeholder();
                    block_fixups.push((pos, target_idx));
                }
            }
            Terminator::Branch {
                cond,
                then_bb,
                then_args,
                else_bb,
                else_args,
            } => {
                let then_idx = then_bb.0 as usize;
                let else_idx = else_bb.0 as usize;
                let then_block = func.blocks.get(then_idx).ok_or_else(|| {
                    format!(
                        "codegen (x64): Branch then target bb{} out of bounds in '{}'",
                        then_bb.0, func.name
                    )
                })?;
                let else_block = func.blocks.get(else_idx).ok_or_else(|| {
                    format!(
                        "codegen (x64): Branch else target bb{} out of bounds in '{}'",
                        else_bb.0, func.name
                    )
                })?;

                let then_copies = frame.allocation.edge_copies(then_block, then_args)?;
                let else_copies = frame.allocation.edge_copies(else_block, else_args)?;
                self.emit_test(frame.value(*cond)?);

                let (last_idx, last_copies) = if else_copies.is_empty()
                    && (then_idx == bb_idx + 1 || !then_copies.is_empty())
                {
                    block_fixups.push((self.emit_jz_placeholder(), else_idx));
                    (then_idx, then_copies)
                } else if then_copies.is_empty() {
                    block_fixups.push((self.emit_jnz_placeholder(), then_idx));
                    (else_idx, else_copies)
                } else {
                    let jz_else = self.emit_jz_placeholder();
                    self.emit_edge_copies(frame, then_copies);
                    block_fixups.push((self.emit_jmp_placeholder(), then_idx));
                    self.patch_rel32(jz_else, self.code.len());
                    (else_idx, else_copies)
                };
                self.emit_edge_copies(frame, last_copies);
                if last_idx != bb_idx + 1 {
                    block_fixups.push((self.emit_jmp_placeholder(), last_idx));
                }
            }
            Terminator::Return { val, len } => {
                if let Some(sret_disp) = frame.sret_disp {
                    self.emit_load_rbp(RAX, sret_disp);
                } else if matches!(func.ret_ty, IrRetTy::Scalar(t) if t.is_float()) {
                    let v = val.ok_or("codegen (x64): missing float return value")?;
                    self.emit_xmm_read(XMM0, frame.value(v)?.float()?);
                } else {
                    if let Some(v) = val {
                        self.emit_read(RAX, frame.value(*v)?);
                    } else {
                        self.emit(&[0x31, 0xc0]);
                    }
                    if let Some(l) = len {
                        self.emit_read(RDX, frame.value(*l)?);
                    }
                }
                self.emit_epilogue(frame);
            }
            Terminator::Unreachable => {
                self.emit(&[0x0f, 0x0b]);
            }
        }
        Ok(())
    }

    fn patch_calls(&mut self) -> Result<(), String> {
        for (patch_pos, target) in &self.call_fixups {
            let target_off = *self
                .fn_offsets
                .get(target)
                .ok_or_else(|| format!("codegen (x64): unresolved function '{}'", target))?;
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

    fn emit(&mut self, bytes: &[u8]) {
        self.code.extend_from_slice(bytes);
    }

    fn emit_u32(&mut self, v: u32) {
        self.code.extend_from_slice(&v.to_le_bytes());
    }

    fn emit_i32(&mut self, v: i32) {
        self.code.extend_from_slice(&v.to_le_bytes());
    }

    fn emit_rip_address(&mut self, dst: Operand) -> usize {
        let reg = dst.output();
        self.emit(&[
            rex(true, reg.ext, false, false),
            0x8d,
            0x05 | (reg.code << 3),
        ]);
        let pos = self.code.len();
        self.emit_i32(0);
        self.emit_write(dst, reg);
        pos
    }

    fn emit_mov_rax_imm64(&mut self, v: i64) {
        self.emit_mov_reg_imm64(RAX, v);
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
        } else if u32::try_from(v).is_ok() {
            if dst.ext {
                self.emit(&[0x41, 0xb8 | dst.code]);
            } else {
                self.emit(&[0xb8 | dst.code]);
            }
            self.emit_u32(v as u32);
        } else if i32::try_from(v).is_ok() {
            self.emit(&[rex(true, false, false, dst.ext), 0xc7, 0xc0 | dst.code]);
            self.emit_i32(v as i32);
        } else {
            self.emit(&[rex(true, false, false, dst.ext), 0xb8 | dst.code]);
            self.code.extend_from_slice(&v.to_le_bytes());
        }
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

    fn emit_load_rbp(&mut self, dst: Reg, disp: i32) {
        self.emit_mem_operand(true, &[0x8b], dst, RBP, disp);
    }

    fn emit_store_rbp(&mut self, disp: i32, src: Reg) {
        self.emit_mem_operand(true, &[0x89], src, RBP, disp);
    }

    fn emit_lea_rbp(&mut self, dst: Reg, disp: i32) {
        self.emit_lea_reg_disp(dst, RBP, disp);
    }

    fn emit_lea_reg_disp(&mut self, dst: Reg, base: Reg, disp: i32) {
        if disp == 0 {
            self.emit_mov_reg_reg(dst, base);
        } else {
            self.emit_mem_operand(true, &[0x8d], dst, base, disp);
        }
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
        self.emit(&[
            0x4c, 0x89, 0xce, 0x4c, 0x89, 0xc2, 0x4c, 0x29, 0xca, 0x0f, 0x05,
        ]);

        self.emit(&[0x48, 0x89, 0xec, 0x5d, 0xc3]);
    }

    fn emit_runtime_println_str(&mut self) {
        self.emit(&[0x55, 0x48, 0x89, 0xe5, 0x48, 0x83, 0xec, 0x10]);
        self.emit_mov_reg_reg(RDX, RSI);
        self.emit_mov_reg_reg(RSI, RDI);
        self.emit(&[0xbf, 1, 0, 0, 0, 0xb8, 1, 0, 0, 0, 0x0f, 0x05]);
        self.emit_store_rbp(-8, RAX);
        self.emit(&[0xc6, 0x45, 0xf0, 0x0a]);
        self.emit_lea_rbp(RSI, -16);
        self.emit(&[
            0xbf, 1, 0, 0, 0, 0xba, 1, 0, 0, 0, 0xb8, 1, 0, 0, 0, 0x0f, 0x05,
        ]);
        self.emit_load_rbp(RCX, -8);
        self.emit(&[0x48, 0x01, 0xc8, 0xc9, 0xc3]);
    }

    fn emit_runtime_fs_open(&mut self) {
        self.emit(&[0x48, 0x85, 0xf6]);
        let jns_nonneg = self.emit_jcc_placeholder(0x89);
        self.emit_mov_rax_imm64(-22);
        self.emit(&[0xc3]);
        let nonneg_off = self.code.len();
        self.patch_rel32(jns_nonneg, nonneg_off);
        self.emit(&[0x48, 0x81, 0xfe]);
        self.emit_i32(4095);
        let jle_ok = self.emit_jcc_placeholder(0x8e);
        self.emit_mov_rax_imm64(-36);
        self.emit(&[0xc3]);
        let ok_off = self.code.len();
        self.patch_rel32(jle_ok, ok_off);

        self.emit(&[0x55, 0x48, 0x89, 0xe5]);
        self.emit(&[0x48, 0x81, 0xec]);
        self.emit_u32(4096);
        self.emit_mov_reg_reg(R10, RDX);
        self.emit_mov_reg_reg(R8, RCX);
        self.emit_mov_reg_reg(RCX, RSI);
        self.emit_mov_reg_reg(RSI, RDI);
        self.emit(&[0x48, 0x89, 0xe7, 0xfc, 0xf3, 0xa4, 0xc6, 0x07, 0x00]);
        self.emit_mov_reg_imm64(RDI, -100);
        self.emit(&[0x48, 0x89, 0xe6]);
        self.emit_mov_reg_reg(RDX, R10);
        self.emit_mov_reg_reg(R10, R8);
        self.emit(&[0xb8]);
        self.emit_u32(257);
        self.emit(&[0x0f, 0x05, 0xc9, 0xc3]);
    }

    fn emit_runtime_net_tcp_listen(&mut self) {
        self.emit(&[0x55, 0x48, 0x89, 0xe5, 0x48, 0x83, 0xec, 48]);
        self.emit_store_rbp(-8, RDI);
        self.emit(&[
            0xbf, 2, 0, 0, 0, 0xbe, 1, 0, 0, 0, 0x31, 0xd2, 0xb8, 41, 0, 0, 0, 0x0f, 0x05,
        ]);
        self.emit(&[0x48, 0x85, 0xc0]);
        let js_sock_err = self.emit_jcc_placeholder(0x88);
        self.emit_store_rbp(-16, RAX);

        self.emit(&[0xc7, 0x44, 0x24, 16, 1, 0, 0, 0]);
        self.emit_load_rbp(RDI, -16);
        self.emit(&[0xbe, 1, 0, 0, 0, 0xba, 2, 0, 0, 0]);
        self.emit(&[0x4c, 0x8d, 0x54, 0x24, 16]);
        self.emit(&[0x41, 0xb8, 4, 0, 0, 0]);
        self.emit(&[0xb8, 54, 0, 0, 0, 0x0f, 0x05]);
        self.emit(&[0x48, 0x85, 0xc0]);
        let js_opt_err = self.emit_jcc_placeholder(0x88);

        self.emit(&[0x31, 0xc0, 0x48, 0x89, 0x44, 0x24, 8]);
        self.emit(&[0x66, 0xc7, 0x04, 0x24, 2, 0]);
        self.emit_load_rbp(RAX, -8);
        self.emit(&[0x86, 0xe0]);
        self.emit(&[0x66, 0x89, 0x44, 0x24, 2]);
        self.emit(&[0xc7, 0x44, 0x24, 4, 127, 0, 0, 1]);

        self.emit_load_rbp(RDI, -16);
        self.emit(&[
            0x48, 0x89, 0xe6, 0xba, 16, 0, 0, 0, 0xb8, 49, 0, 0, 0, 0x0f, 0x05,
        ]);
        self.emit(&[0x48, 0x85, 0xc0]);
        let js_bind_err = self.emit_jcc_placeholder(0x88);

        self.emit_load_rbp(RDI, -16);
        self.emit(&[0xbe, 16, 0, 0, 0, 0xb8, 50, 0, 0, 0, 0x0f, 0x05]);
        self.emit(&[0x48, 0x85, 0xc0]);
        let js_listen_err = self.emit_jcc_placeholder(0x88);

        self.emit_load_rbp(RAX, -16);
        let jmp_ret = self.emit_jmp_placeholder();

        let fail_close = self.code.len();
        self.patch_rel32(js_opt_err, fail_close);
        self.patch_rel32(js_bind_err, fail_close);
        self.patch_rel32(js_listen_err, fail_close);
        self.emit_mov_reg_reg(R9, RAX);
        self.emit_load_rbp(RDI, -16);
        self.emit(&[0xb8, 3, 0, 0, 0, 0x0f, 0x05]);
        self.emit_mov_reg_reg(RAX, R9);

        let ret_off = self.code.len();
        self.patch_rel32(js_sock_err, ret_off);
        self.patch_rel32(jmp_ret, ret_off);
        self.emit(&[0xc9, 0xc3]);
    }

    fn emit_runtime_net_tcp_connect(&mut self) {
        self.emit(&[0x55, 0x48, 0x89, 0xe5, 0x48, 0x83, 0xec, 48]);
        self.emit_store_rbp(-8, RDI);
        self.emit_store_rbp(-16, RSI);

        self.emit(&[
            0xbf, 2, 0, 0, 0, 0xbe, 1, 0, 0, 0, 0x31, 0xd2, 0xb8, 41, 0, 0, 0, 0x0f, 0x05,
        ]);
        self.emit(&[0x48, 0x85, 0xc0]);
        let js_sock_err = self.emit_jcc_placeholder(0x88);
        self.emit_store_rbp(-24, RAX);

        self.emit(&[0x31, 0xc0, 0x48, 0x89, 0x44, 0x24, 8]);
        self.emit(&[0x66, 0xc7, 0x04, 0x24, 2, 0]);
        self.emit_load_rbp(RAX, -16);
        self.emit(&[0x86, 0xe0]);
        self.emit(&[0x66, 0x89, 0x44, 0x24, 2]);
        self.emit_load_rbp(RAX, -8);
        self.emit(&[0x0f, 0xc8]);
        self.emit(&[0x89, 0x44, 0x24, 4]);

        self.emit_load_rbp(RDI, -24);
        self.emit(&[
            0x48, 0x89, 0xe6, 0xba, 16, 0, 0, 0, 0xb8, 42, 0, 0, 0, 0x0f, 0x05,
        ]);
        self.emit(&[0x48, 0x85, 0xc0]);
        let js_conn_err = self.emit_jcc_placeholder(0x88);

        self.emit_load_rbp(RAX, -24);
        let jmp_ret = self.emit_jmp_placeholder();

        let fail_close = self.code.len();
        self.patch_rel32(js_conn_err, fail_close);
        self.emit_mov_reg_reg(R9, RAX);
        self.emit_load_rbp(RDI, -24);
        self.emit(&[0xb8, 3, 0, 0, 0, 0x0f, 0x05]);
        self.emit_mov_reg_reg(RAX, R9);

        let ret_off = self.code.len();
        self.patch_rel32(js_sock_err, ret_off);
        self.patch_rel32(jmp_ret, ret_off);
        self.emit(&[0xc9, 0xc3]);
    }

    fn emit_runtime_os_exec_sh(&mut self) {
        self.emit(&[0x55, 0x48, 0x89, 0xe5]);
        self.emit(&[0x48, 0x85, 0xf6]);
        let jns_nonneg = self.emit_jcc_placeholder(0x89);
        self.emit_mov_rax_imm64(-22);
        self.emit(&[0xc9, 0xc3]);
        let nonneg_off = self.code.len();
        self.patch_rel32(jns_nonneg, nonneg_off);
        self.emit(&[0x48, 0x81, 0xfe]);
        self.emit_i32(4095);
        let jle_ok = self.emit_jcc_placeholder(0x8e);
        self.emit_mov_rax_imm64(-7);
        self.emit(&[0xc9, 0xc3]);
        let ok_off = self.code.len();
        self.patch_rel32(jle_ok, ok_off);

        self.emit(&[0x48, 0x81, 0xec]);
        self.emit_u32(4176);

        self.emit_mov_reg_reg(RCX, RSI);
        self.emit_mov_reg_reg(RSI, RDI);
        self.emit(&[0x48, 0x89, 0xe7, 0xfc, 0xf3, 0xa4, 0xc6, 0x07, 0x00]);

        self.emit_mov_rax_imm64(i64::from_le_bytes(*b"/bin/sh\0"));
        self.emit(&[0x48, 0x89, 0x84, 0x24]);
        self.emit_i32(4096);
        self.emit_mov_rax_imm64(i64::from_le_bytes(*b"-c\0\0\0\0\0\0"));
        self.emit(&[0x48, 0x89, 0x84, 0x24]);
        self.emit_i32(4104);

        self.emit(&[0x48, 0x8d, 0x84, 0x24]);
        self.emit_i32(4096);
        self.emit(&[0x48, 0x89, 0x84, 0x24]);
        self.emit_i32(4112);
        self.emit(&[0x48, 0x8d, 0x84, 0x24]);
        self.emit_i32(4104);
        self.emit(&[0x48, 0x89, 0x84, 0x24]);
        self.emit_i32(4120);
        self.emit(&[0x48, 0x89, 0xe0]);
        self.emit(&[0x48, 0x89, 0x84, 0x24]);
        self.emit_i32(4128);
        self.emit(&[0x31, 0xc0]);
        self.emit(&[0x48, 0x89, 0x84, 0x24]);
        self.emit_i32(4136);
        self.emit(&[0x48, 0x89, 0x84, 0x24]);
        self.emit_i32(4144);
        self.emit(&[0x48, 0x89, 0x84, 0x24]);
        self.emit_i32(4152);

        self.emit(&[0xb8, 57, 0, 0, 0, 0x0f, 0x05]);
        self.emit(&[0x48, 0x85, 0xc0]);
        let js_fork_err = self.emit_jcc_placeholder(0x88);
        let jnz_parent = self.emit_jnz_placeholder();

        self.emit(&[0x48, 0x8d, 0xbc, 0x24]);
        self.emit_i32(4096);
        self.emit(&[0x48, 0x8d, 0xb4, 0x24]);
        self.emit_i32(4112);
        self.emit(&[0x48, 0x8d, 0x94, 0x24]);
        self.emit_i32(4144);
        self.emit(&[0xb8, 59, 0, 0, 0, 0x0f, 0x05]);
        self.emit(&[0xbf, 127, 0, 0, 0, 0xb8, 60, 0, 0, 0, 0x0f, 0x05]);

        let parent_off = self.code.len();
        self.patch_rel32(jnz_parent, parent_off);
        self.emit_mov_reg_reg(RDI, RAX);
        self.emit(&[0x48, 0x8d, 0xb4, 0x24]);
        self.emit_i32(4152);
        self.emit(&[0x31, 0xd2, 0x45, 0x31, 0xd2, 0xb8, 61, 0, 0, 0, 0x0f, 0x05]);
        self.emit(&[0x48, 0x85, 0xc0]);
        let js_wait_err = self.emit_jcc_placeholder(0x88);
        self.emit(&[0x8b, 0x84, 0x24]);
        self.emit_i32(4152);
        self.emit(&[0x89, 0xc1, 0x83, 0xe1, 0x7f]);
        let jz_exited = self.emit_jcc_placeholder(0x84);
        self.emit(&[0x8d, 0x81]);
        self.emit_i32(128);
        let jmp_ret = self.emit_jmp_placeholder();
        let exited_off = self.code.len();
        self.patch_rel32(jz_exited, exited_off);
        self.emit(&[0xc1, 0xe8, 8, 0x25, 0xff, 0, 0, 0]);

        let ret_off = self.code.len();
        self.patch_rel32(js_fork_err, ret_off);
        self.patch_rel32(js_wait_err, ret_off);
        self.patch_rel32(jmp_ret, ret_off);
        self.emit(&[0xc9, 0xc3]);
    }
}

fn wrap_elf64_pie_wx(
    mut cg: CodegenX64,
    with_bss: bool,
    entry: &str,
    debug: Option<&DebugInfo<'_>>,
) -> Result<Vec<u8>, String> {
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
        out.extend_from_slice(&page.to_le_bytes());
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
        let functions =
            debug.functions(&cg.fn_offsets, &cg.lines, entry, header_size, cg.code.len())?;
        object::append_debug_sections(
            &mut out,
            cg.code,
            cg.rodata,
            with_bss.then_some(bss_vaddr),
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
mod tests {
    use super::CodegenX64;
    use word_parse::lexer::tokenize;
    use word_parse::parser::Parser;

    fn parse(src: &str) -> word_ast::ast::Program {
        let tokens = tokenize(src).expect("tokenize");
        let mut p = Parser::new(tokens);
        p.parse_program().expect("parse")
    }

    #[test]
    fn register_chain_only_allocates_saves_and_real_locals() {
        use word_ir_lower::{compile_to_ir_with_opt, LowerOptions, OptLevel};

        let program = parse(
            r#"
            pub extern "C" fn scale(a: i64) -> i64 {
                ret (((((a + 5) * 7) ^ 9) << 3) - 1024) | 4;
            }
        "#,
        );
        let compile = |opt| {
            compile_to_ir_with_opt(
                &program,
                LowerOptions {
                    keep_pub_exports: true,
                },
                opt,
            )
            .unwrap()
        };
        let fast = compile(OptLevel::Fast);
        let frame = super::FrameLayout::build(&fast.functions[0]).unwrap();
        assert_eq!(frame.allocation.used_gprs, [3, 12]);
        assert_eq!(frame.allocation.spills, 0);
        assert_eq!(frame.slot_disps, [-24]);
        assert_eq!(frame.frame_size, 32);

        let module = compile(OptLevel::Release);
        let f = &module.functions[0];
        let frame = super::FrameLayout::build(f).unwrap();
        assert_eq!(frame.allocation.used_gprs, [3, 12]);
        assert_eq!(frame.allocation.spills, 0);
        assert_eq!(frame.frame_size, 16);
        let mut cg = CodegenX64::new(&module, false);
        cg.compile_ir_fn(&module, f).unwrap();
        assert!(cg.code.windows(4).any(|w| w == [0x4c, 0x6b, 0xc3, 7]));
        assert!(cg
            .code
            .starts_with(&[0x55, 0x48, 0x89, 0xe5, 0x53, 0x41, 0x54]));
        assert!(cg.code.ends_with(&[0x41, 0x5c, 0x5b, 0x5d, 0xc3]));
    }

    #[test]
    fn live_values_avoid_volatile_registers_at_calls_and_intrinsics() {
        use super::{FrameLayout, Inst, Location, CALLEE_SAVED};
        use word_ir::IrBinOp;

        for call in [
            "let _ = clobber(a);",
            "let _ = io.println(a);",
            "let _ = os.syscall6(3, a, 0, 0, 0, 1, 2);",
        ] {
            let program = parse(&format!(
                r#"
                extern "C" {{ fn clobber(a: i64) -> i64; }}
                pub extern "C" fn keep(a: i64, b: f64) -> i64 eff {{ ffi, io, os }} {{
                    let x = a * 7;
                    let z = a * 11;
                    let y = b + 2.5;
                    {call}
                    ret x + z + (y as i64);
                }}"#
            ));
            let module = super::compile_to_ir(
                &program,
                super::LowerOptions {
                    keep_pub_exports: true,
                },
            )
            .unwrap();
            let f = &module.functions[0];
            let frame = FrameLayout::build(f).unwrap();
            let mut live = Vec::new();
            for inst in f.blocks.iter().flat_map(|b| &b.insts) {
                match inst {
                    Inst::BinOp {
                        op: IrBinOp::Mul | IrBinOp::FAdd,
                        dst,
                        ..
                    } => live.push(frame.allocation.location(*dst).unwrap()),
                    Inst::ExternCall { .. } | Inst::Intrinsic { .. } => break,
                    _ => {}
                }
            }
            assert!(
                matches!(live.as_slice(), [Location::Reg(x), Location::Reg(z), Location::Stack(_)]
                    if CALLEE_SAVED.contains(x) && CALLEE_SAVED.contains(z) && x != z),
                "{call}: {live:?}"
            );
            let mut cg = CodegenX64::new(&module, false);
            cg.compile_ir_fn(&module, f).unwrap();
        }
    }

    #[test]
    fn extended_register_alu_comparisons_and_memory_encode_directly() {
        use super::{Operand, Reg, RSI, RSP};
        use word_ir::{IrBinOp, MemWidth};

        let module =
            super::compile_to_ir(&parse("fn main() -> i64 { ret 0; }"), Default::default())
                .unwrap();
        let mut cg = CodegenX64::new(&module, false);
        let [a, b, out] = [12, 13, 14].map(Reg::new);
        let [lhs, rhs, dst] = [a, b, out].map(Operand::Reg);
        cg.emit_int_binop(IrBinOp::Add, false, dst, lhs, rhs)
            .unwrap();
        assert_eq!(cg.code, [0x4d, 0x89, 0xe6, 0x4d, 0x03, 0xf5]);
        cg.code.clear();
        cg.emit_int_binop(IrBinOp::Mul, false, dst, lhs, Operand::Imm(7))
            .unwrap();
        assert_eq!(cg.code, [0x4d, 0x6b, 0xf4, 7]);
        cg.code.clear();
        cg.emit_int_binop(IrBinOp::Shl, false, dst, lhs, Operand::Imm(3))
            .unwrap();
        assert_eq!(cg.code, [0x4d, 0x89, 0xe6, 0x49, 0xc1, 0xe6, 3]);
        cg.code.clear();
        cg.emit_int_binop(IrBinOp::Lt, false, dst, lhs, rhs)
            .unwrap();
        assert_eq!(
            cg.code,
            [0x4d, 0x3b, 0xe5, 0x41, 0x0f, 0x9c, 0xc6, 0x45, 0x0f, 0xb6, 0xf6]
        );
        cg.code.clear();
        cg.emit_load_reg_disp(out, a, 0, MemWidth::U64);
        cg.emit_store_reg_disp(b, 0, out, MemWidth::U8);
        cg.emit_store_reg_disp(RSP, 0, RSI, MemWidth::U8);
        assert_eq!(
            cg.code,
            [0x4d, 0x8b, 0x34, 0x24, 0x45, 0x88, 0x75, 0, 0x40, 0x88, 0x34, 0x24]
        );
    }

    #[test]
    fn test_x64_minimal_elf_and_baremetal_sizes_and_headers() {
        let prog = parse("fn main() -> i64 { ret 42; }");
        let elf = CodegenX64::compile_to_elf_bytes(&prog).expect("elf");
        assert!(elf.len() <= 206, "elf size {} > 206", elf.len());
        assert_eq!(&elf[0..4], b"\x7fELF");
        assert_eq!(u16::from_le_bytes([elf[16], elf[17]]), 3);
        assert_eq!(u16::from_le_bytes([elf[18], elf[19]]), 62);
        assert_eq!(u16::from_le_bytes([elf[56], elf[57]]), 2);

        let bm = CodegenX64::compile_to_baremetal_bytes(&prog, 0x100000).expect("baremetal");
        assert!(bm.len() <= 23, "baremetal size {} > 23", bm.len());
        assert!(!bm.windows(2).any(|w| w == [0x0f, 0x05]));
    }

    #[test]
    fn test_x64_linux_rejects_hw_port_io_and_baremetal_accepts_it() {
        use word_ast::ast::{Expr, ExprKind, FnDecl, Program, Span, Stmt, StmtKind, Type};

        let prog_out = parse("fn main() -> i64 eff { hw } { hw.out(1016, 65); ret 0; }");
        assert!(CodegenX64::compile_to_elf_bytes(&prog_out).is_err());
        let bm_out = CodegenX64::compile_to_baremetal_bytes(&prog_out, 0x100000).expect("bm out");
        assert!(bm_out.contains(&0xee));
        assert!(!bm_out.windows(2).any(|w| w == [0x0f, 0x05]));

        let sp = Span::new(1, 1);
        let prog_in = Program {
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
            functions: vec![FnDecl {
                type_params: Vec::new(),
                type_bounds: Vec::new(),
                mono_origin: None,
                method_of: None,
                method_name: None,
                is_lemma: false,
                is_extern_c: false,
                is_pub: true,
                crate_name: "main".to_string(),
                name: "main".to_string(),
                params: Vec::new(),
                ret_ty: Type::I64,
                ret_ownership: word_ast::ast::Ownership::Copy,
                ret_refinement: None,
                effects: vec!["hw".to_string()],
                requires: Vec::new(),
                ensures: Vec::new(),
                decreases: None,
                body: vec![Stmt {
                    kind: StmtKind::Return(Expr {
                        kind: ExprKind::Call {
                            type_args: Vec::new(),
                            callee: "hw.in".to_string(),
                            args: vec![Expr {
                                kind: ExprKind::Int(1016),
                                span: sp,
                            }],
                        },
                        span: sp,
                    }),
                    span: sp,
                }],
                span: sp,
            }],
        };
        assert!(CodegenX64::compile_to_elf_bytes(&prog_in).is_err());
        let bm_in = CodegenX64::compile_to_baremetal_bytes(&prog_in, 0x100000).expect("bm in");
        assert!(bm_in.contains(&0xec));
        assert!(!bm_in.windows(2).any(|w| w == [0x0f, 0x05]));
    }

    #[test]
    fn test_x64_ir_compiles_all_ops_abi_overflow_aggregates_and_examples() {
        let src = r#"
            struct Pair { a: i64 = 10, b: i64 = 32 }
            enum Msg { Data(Slice<u8>) = 1, Num(i64) = 2, Empty = 3 }

            fn sum8(a: i64, b: i64, c: i64, d: i64, e: i64, f: i64, g: i64, h: i64) -> i64 {
                ret a + b + c + d + e + f + g + h;
            }

            fn swap_pair(p: Pair) -> Pair {
                ret Pair { a: p.b, b: p.a };
            }

            fn all_ops(x: i64, y: i64) -> i64 {
                let r: i64 = (x + y) - (x * 2) + (x / 3) + (x % 3);
                let b: i64 = ((x & y) | (x ^ y)) + (x << 1) + (x >> 1);
                let m: i64 = min(x, y) + max(x, y) + sat_sub(x, y);
                let w: i64 = wrapping_add(x, y) + wrapping_sub(x, y) + wrapping_mul(x, y);
                let c: bool = !(x == y) && (x != y) && (x < y || x <= y || x > y || x >= y);
                if c { ret -r + b + m + w; }
                ret 0;
            }

            fn main() -> i64 eff { io, mem, os } {
                let p = Pair {};
                let q = swap_pair(p);
                let s = sum8(1, 2, 3, 4, 5, 6, 7, 8);
                let o = all_ops(q.a, q.b);
                let argc: i64 = os.argc();
                let arg0: Slice<u8> = os.argv(0);
                let _ = io.println("hi");
                let _ = io.print_i64(s + o + argc + arg0.len);
                let buf: i64 = mem.alloc(64);
                mem.free(buf, 64);
                let m = Msg::Data("ok");
                let k: i64 = match m {
                    Msg::Data(d) => d.len,
                    Msg::Num(n) => n,
                    Msg::Empty => 0
                };
                ret k;
            }
        "#;
        let prog = parse(src);
        let elf = CodegenX64::compile_to_elf_bytes(&prog).expect("elf compile");
        assert_eq!(&elf[0..4], b"\x7fELF");
        assert_eq!(u16::from_le_bytes([elf[56], elf[57]]), 3);

        for path in [
            "../../examples/http_loopback_demo.word",
            "../../examples/v2_1_showcase.word",
        ] {
            let ex_src = std::fs::read_to_string(path).expect(path);
            let ex_prog = parse(&ex_src);
            let ex_elf = CodegenX64::compile_to_elf_bytes(&ex_prog)
                .unwrap_or_else(|e| panic!("failed x64 ELF compile for {}: {}", path, e));
            assert_eq!(&ex_elf[0..4], b"\x7fELF");
        }
    }
}
