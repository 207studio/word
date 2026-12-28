mod frame;
mod image;
mod lower;
mod os;
mod runtime;

use encode::*;
use frame::FnLayout;
use image::SIZE_OF_HEADERS;
use std::collections::{BTreeMap, BTreeSet};
#[cfg(test)]
use std::fs;
#[cfg(test)]
use word_ast::ast::Program;
use word_ir::live::{self, RuntimePlan, SpanKind};
use word_ir::regalloc::{allocate_with_immediates, Allocation, CopyOp, Location};
use word_ir::{
    FuncId, Inst, IntrinsicKind, IrExtern, IrFunc, IrModule, IrParam, IrRetTy, IrType, MemWidth,
    Terminator, ValueId,
};
#[cfg(test)]
use word_ir_lower::{compile_to_ir, LowerOptions};
use word_x86_encode as encode;

const RBX: Reg = Reg::new(3);
const R12: Reg = Reg::new(12);
const ABI_ARG_REGS: [Reg; 4] = [RCX, RDX, R8, R9];

const KERNEL32: &str = "KERNEL32.dll";
const SHELL32: &str = "SHELL32.dll";
const MSVCRT: &str = "msvcrt.dll";
const NTDLL: &str = "ntdll.dll";
const RTL_WAIT: &str = "RtlWaitOnAddress";
const RTL_WAKE_ONE: &str = "RtlWakeAddressSingle";
const WAIT_COMPARE_SLOT: usize = ABI_ARG_REGS.len();
const PAGE_SIZE: u32 = 0x1000;

struct DllImports {
    dll: &'static str,
    names: Vec<String>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum CallTarget {
    Func(FuncId),
    WinWrite,
    WinWriteln,
    PrintI64,
    WinAlloc,
    WinTryAlloc,
    WinRealloc,
    WinFree,
    WinQpc,
    FdHandle,
    LastError,
    WsaError,
    NetStartup,
    FsOpen,
    FsRead,
    FsWrite,
    FsClose,
    FsSeek,
    FsRemoveFile,
    FsStat,
    FsReadDir,
    Cwd,
    SleepMs,
    NetSetReadTimeout,
    NetSetWriteTimeout,
    NetPollReadable,
    NetListen,
    NetAccept,
    NetConnect,
    NetSend,
    NetRecv,
    NetClose,
    ThreadSpawn,
    ThreadStart,
    ThreadJoin,
    Env,
    Popcount,
}

impl CallTarget {
    fn owner(self, module: &IrModule) -> String {
        match self {
            Self::Func(id) => module.functions[id.0 as usize].name.clone(),
            helper => format!("$win.{helper:?}"),
        }
    }

    fn dependencies(self) -> &'static [Self] {
        use CallTarget::*;
        match self {
            WinWriteln | PrintI64 => &[WinWrite],
            WinRealloc => &[WinAlloc, WinFree],
            FsOpen | FsRemoveFile | FsStat | FsReadDir => &[LastError],
            FsRead | FsWrite | FsClose | FsSeek => &[FdHandle, LastError],
            NetListen | NetAccept | NetConnect | NetSend | NetRecv | NetClose
            | NetSetReadTimeout | NetSetWriteTimeout | NetPollReadable => &[WsaError, NetStartup],
            ThreadSpawn => &[LastError, ThreadStart],
            _ => &[],
        }
    }
}

#[derive(Default)]
struct RuntimeNeeds {
    helpers: BTreeSet<CallTarget>,
    argc: bool,
    argv: bool,
    uses_crt: bool,
}

impl RuntimeNeeds {
    fn require(&mut self, target: CallTarget) {
        if self.helpers.insert(target) {
            for &dep in target.dependencies() {
                self.require(dep);
            }
        }
    }

    fn scan(module: &IrModule) -> Result<Self, String> {
        use IntrinsicKind::*;
        let mut needs = Self::default();
        for inst in module
            .functions
            .iter()
            .filter(|f| f.leaf_const_ret.is_none())
            .flat_map(|f| &f.blocks)
            .flat_map(|b| &b.insts)
        {
            match inst {
                Inst::UnOp {
                    op: word_ir::IrUnOp::Popcount,
                    ..
                } => needs.require(CallTarget::Popcount),
                Inst::ExternCall { name, .. } => {
                    if name.is_empty() || name.contains('\0') {
                        return Err(format!(
                            "codegen (pe64): unresolved extern symbol '{}': not a valid import name",
                            name.escape_default()
                        ));
                    }
                    needs.uses_crt = true;
                }
                Inst::Intrinsic { kind, args, .. } => {
                    needs.require(match (*kind, args.len()) {
                        (IoPrintI64, 1 | 2) | (IoWrite | IoPrintln, 1) => CallTarget::PrintI64,
                        (IoPrintln, 2) => CallTarget::WinWriteln,
                        (IoWriteStr | IoWriteFloat, 2) | (IoWrite, 2 | 3) => CallTarget::WinWrite,
                        (OsArgc, 0) => {
                            needs.argc = true;
                            continue;
                        }
                        (OsArgv, 1) => {
                            needs.argv = true;
                            continue;
                        }
                        (MemAlloc, 1) => CallTarget::WinAlloc,
                        (MemRealloc, 3) => CallTarget::WinRealloc,
                        (MemFree, 2) => CallTarget::WinFree,
                        (ClockNowNs, 0) => CallTarget::WinQpc,
                        (kind, n) => match os::os_target(kind) {
                            Some((target, arity)) if n == arity => target,
                            _ => continue,
                        },
                    });
                }
                _ => {}
            }
        }
        Ok(needs)
    }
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

fn forbidden_pe64_intrinsic(kind: IntrinsicKind) -> Option<(&'static str, &'static str)> {
    match kind {
        IntrinsicKind::OsExecSh => Some(("Linux/POSIX-only intrinsic", "os.exec_sh")),
        IntrinsicKind::OsSyscall6 => Some(("Linux-only intrinsic", "os.syscall6")),
        IntrinsicKind::HwOut => Some(("bare-metal hardware intrinsic", "hw.out")),
        IntrinsicKind::HwIn => Some(("bare-metal hardware intrinsic", "hw.in")),
        _ => None,
    }
}

#[cfg(test)]
pub fn compile_to_pe64_bytes(prog: &Program) -> Result<Vec<u8>, String> {
    let module = compile_to_ir(
        prog,
        LowerOptions {
            keep_pub_exports: false,
        },
    )?;
    compile_ir_to_pe64_bytes(&module)
}

pub fn compile_ir_to_pe64_bytes(module: &IrModule) -> Result<Vec<u8>, String> {
    word_ir::verify_module(module)
        .map_err(|errors| format!("codegen (pe64): invalid IR: {}", errors.join("\n")))?;
    CodegenPe64::compile_module(module)
}

#[cfg(test)]
pub fn compile_to_pe64(prog: &Program, path: &str) -> Result<(), String> {
    let bytes = compile_to_pe64_bytes(prog)?;
    fs::write(path, &bytes).map_err(|e| format!("failed to write {}: {}", path, e))
}

struct CodegenPe64 {
    code: Vec<u8>,
    rodata: Vec<u8>,
    str_offsets: Vec<usize>,
    str_fixups: Vec<(usize, usize)>,
    iat_fixups: Vec<(usize, &'static str, String)>,
    externs: BTreeMap<String, IrExtern>,
    bss_fixups: Vec<(usize, u32)>,
    bss_size: u32,
    popcount_offset: u32,
    args_offset: u32,
    targets: BTreeMap<CallTarget, usize>,
    call_tables: word_ir::reloc::CallTables,
    call_fixups: Vec<(usize, CallTarget)>,
    uses_crt: bool,
}

impl Encode for CodegenPe64 {
    const STACK_BASE: Reg = RSP;
    const EXPLICIT_STORE_REX: bool = true;

    fn buffer(&mut self) -> &mut Vec<u8> {
        &mut self.code
    }
}

impl Integer for CodegenPe64 {
    const REG_DST_IN_RM: bool = true;
    const BRANCHLESS_SAT_SUB: bool = false;
}

impl Scalar for CodegenPe64 {
    fn emit_popcount(&mut self) {
        self.emit_call_target(CallTarget::Popcount);
    }
}

impl CodegenPe64 {
    fn new(module: &IrModule) -> Self {
        let mut rodata = Vec::new();
        let mut str_offsets = Vec::with_capacity(module.strings.len());
        for s in &module.strings {
            str_offsets.push(rodata.len());
            rodata.extend_from_slice(s.as_bytes());
            rodata.push(0);
        }
        Self {
            code: Vec::with_capacity(4096),
            rodata,
            str_offsets,
            str_fixups: Vec::new(),
            iat_fixups: Vec::new(),
            externs: module
                .externs
                .iter()
                .map(|e| (e.name.clone(), e.clone()))
                .collect(),
            bss_fixups: Vec::new(),
            bss_size: 0,
            popcount_offset: 0,
            args_offset: 0,
            targets: BTreeMap::new(),
            call_tables: Default::default(),
            call_fixups: Vec::new(),
            uses_crt: false,
        }
    }

    fn compile_module(module: &IrModule) -> Result<Vec<u8>, String> {
        let entry_id = module
            .entry
            .ok_or_else(|| "codegen (pe64): program must define a 'main' function".to_string())?;

        for &kind in &module.used_intrinsics {
            if let Some((cat, name)) = forbidden_pe64_intrinsic(kind) {
                return Err(format!(
                    "codegen (pe64): {} '{}' is not supported on Windows PE32+ target",
                    cat, name
                ));
            }
        }

        let module = &word_ir::stdio::lower(module, word_ir::stdio::Backend::Win32)?;
        let needs = RuntimeNeeds::scan(module)?;
        let mut cg = Self::new(module);
        cg.uses_crt = needs.uses_crt;
        if module.uses_intrinsic(IntrinsicKind::IoState) {
            cg.bss_reserve(word_ir::stdio::STATE_BYTES);
        }

        if needs.helpers.contains(&CallTarget::Popcount) {
            cg.popcount_offset = cg.bss_reserve(4);
            let pos = cg.emit_popcount_probe(0);
            cg.bss_fixups.push((pos, cg.popcount_offset));
        }
        cg.emit(&[0x48, 0x83, 0xe4, 0xf0]);
        cg.emit_alu(
            Alu::Sub,
            RSP,
            Operand::Imm(if needs.argv { 64 } else { 32 }),
        );
        if needs.argc || needs.argv {
            cg.emit_args_init(needs.argv);
        }
        cg.emit_call_target(CallTarget::Func(entry_id));
        if cg.uses_crt {
            cg.emit(&[0x89, 0xc3]);
            cg.emit(&[0x31, 0xc9]);
            cg.emit_import_call(MSVCRT, "fflush");
            cg.emit(&[0x89, 0xd9]);
        } else {
            cg.emit(&[0x89, 0xc1]);
        }
        cg.emit_iat_call("ExitProcess");
        cg.emit(&[0xcc]);

        for &target in &needs.helpers {
            cg.emit_runtime_helper(target);
        }

        for func in &module.functions {
            cg.compile_func(func)?;
        }

        cg.patch_calls()?;

        let mut exports: BTreeMap<String, usize> = BTreeMap::new();
        for func in module.functions.iter().filter(|f| f.is_extern_c) {
            let name = func.export_name.clone().ok_or_else(|| {
                format!(
                    "codegen (pe64): exported function '{}' has no export name",
                    func.name
                )
            })?;
            let off = *cg.targets.get(&CallTarget::Func(func.id)).ok_or_else(|| {
                format!(
                    "codegen (pe64): exported function '{}' was not emitted",
                    name
                )
            })?;
            if exports.insert(name.clone(), off).is_some() {
                return Err(format!(
                    "codegen (pe64): duplicate export symbol '{}'",
                    name
                ));
            }
        }
        let imports = cg.imports();
        let plan = live::recording().then(|| cg.runtime_plan(module, &needs));
        cg.assemble_pe32_plus(&imports, &exports, plan)
    }

    fn imports(&self) -> Vec<DllImports> {
        let mut imports = Vec::new();
        for dll in [KERNEL32, os::WS2_32, NTDLL, MSVCRT, SHELL32] {
            let mut seen = BTreeSet::new();
            let mut names = Vec::new();
            for (_, library, name) in &self.iat_fixups {
                if *library == dll && seen.insert(name) {
                    names.push(name.clone());
                }
            }
            if matches!(dll, MSVCRT | NTDLL) {
                names.sort_unstable();
            }
            if !names.is_empty() {
                imports.push(DllImports { dll, names });
            }
        }
        imports
    }

    fn runtime_plan(&self, module: &IrModule, needs: &RuntimeNeeds) -> RuntimePlan {
        let mut plan = RuntimePlan::default();
        plan.planned
            .extend(needs.helpers.iter().map(|h| h.owner(module)));
        plan.roots.insert("$start".into());
        for f in module.functions.iter().filter(|f| f.is_extern_c) {
            plan.roots.insert(f.name.clone());
        }
        let base = SIZE_OF_HEADERS as usize;
        let mut starts: Vec<_> = self
            .targets
            .iter()
            .map(|(&target, &off)| (base + off, target))
            .collect();
        starts.sort_unstable();
        plan.span(".text", base, starts[0].0, "$start", SpanKind::Startup);
        for (i, &(start, target)) in starts.iter().enumerate() {
            let end = starts
                .get(i + 1)
                .map_or(base + self.call_tables.text_end(self.code.len()), |t| t.0);
            let kind = match target {
                CallTarget::Func(id)
                    if !word_ir::stdio::is_helper(&module.functions[id.0 as usize].name) =>
                {
                    SpanKind::Function
                }
                CallTarget::Func(_) => {
                    plan.planned.insert(target.owner(module));
                    SpanKind::Helper
                }
                _ => SpanKind::Helper,
            };
            plan.span(".text", start, end, &target.owner(module), kind);
        }
        self.call_tables.record(&mut plan, ".text", base, |id| {
            CallTarget::Func(id).owner(module)
        });
        for &(pos, target) in &self.call_fixups {
            plan.edge(base + pos, &target.owner(module));
        }
        for (pos, dll, name) in &self.iat_fixups {
            plan.edge(base + pos, &format!("{dll}!{name}"));
        }
        for (pos, off) in &self.str_fixups {
            plan.edge(base + pos, &format!("$str.{off}"));
        }
        plan
    }

    fn patch_calls(&mut self) -> Result<(), String> {
        self.call_tables.emit(
            &mut self.code,
            |id| self.targets.get(&CallTarget::Func(id)).copied(),
            encode::patch_table_address,
        )?;
        for &(patch_pos, target) in &self.call_fixups {
            let target_off = *self
                .targets
                .get(&target)
                .ok_or_else(|| format!("codegen (pe64): unresolved call target {:?}", target))?;
            Self::patch_checked(
                &mut self.code,
                patch_pos,
                target_off,
                "relative call target",
            )?;
        }
        Ok(())
    }

    fn emit_iat_call(&mut self, sym: &'static str) {
        self.emit_import_call(KERNEL32, sym);
    }

    fn emit_import_call(&mut self, dll: &'static str, sym: &str) {
        let pos = self.emit_rel32(&[0xff, 0x15]);
        self.iat_fixups.push((pos, dll, sym.to_string()));
    }

    fn emit_call_target(&mut self, target: CallTarget) {
        let pos = self.emit_call_rel32();
        self.call_fixups.push((pos, target));
    }

    fn emit_lea_str(&mut self, dst: Reg, rodata_off: usize) {
        let pos = self.emit_lea_rip(dst);
        self.str_fixups.push((pos, rodata_off));
    }

    fn patch_rel32(&mut self, patch_pos: usize, target_off: usize) -> Result<(), String> {
        Self::patch_checked(&mut self.code, patch_pos, target_off, "branch displacement")
    }

    fn patch_checked(code: &mut [u8], pos: usize, target: usize, kind: &str) -> Result<(), String> {
        i32::try_from(target as i64 - (pos + 4) as i64)
            .map_err(|_| format!("codegen (pe64): {kind} out of range"))?;
        write_rel32(code, pos, target);
        Ok(())
    }
}

#[cfg(test)]
mod objdump {
    include!("../tests/support/objdump.rs");
}

#[cfg(test)]
mod tests;
