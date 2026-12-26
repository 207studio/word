mod numeric;
mod os;

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use word_ast::ast::Program;
use word_ir::live::{self, RuntimePlan, SpanKind};
use word_ir::regalloc::{allocate_with_immediates, Allocation, CopyOp, Location};
use word_ir::{
    FuncId, Inst, IntrinsicKind, IrExtern, IrFunc, IrModule, IrParam, IrRetTy, IrType, MemWidth,
    Terminator, ValueId,
};
use word_ir_lower::{compile_to_ir, LowerOptions};

const DOS_HEADER_SIZE: u32 = 0x40;
const PE_OPT_HEADER_SIZE: u16 = 0x00F0;
const FILE_ALIGNMENT: u32 = 0x0200;
const SECTION_ALIGNMENT: u32 = 0x1000;
const SIZE_OF_HEADERS: u32 = 0x0200;
const TEXT_RVA: u32 = 0x1000;
const IMAGE_BASE: u64 = 0x0000_0001_4000_0000;

const IMAGE_FILE_MACHINE_AMD64: u16 = 0x8664;
const IMAGE_FILE_CHARACTERISTICS: u16 = 0x0022;
const IMAGE_NT_OPTIONAL_HDR64_MAGIC: u16 = 0x020B;
const IMAGE_SUBSYSTEM_WINDOWS_CUI: u16 = 3;
const IMAGE_DLLCHARACTERISTICS_WX_ASLR: u16 = 0x8160;

const SCN_TEXT: u32 = 0x6000_0020;
const SCN_RDATA: u32 = 0x4000_0040;
const SCN_BSS: u32 = 0xC000_0080;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Reg {
    code: u8,
    ext: bool,
}

impl Reg {
    fn gpr(id: u8) -> Self {
        Self {
            code: id & 7,
            ext: id >= 8,
        }
    }
}

const CALLEE_SAVED: &[u8] = &[3, 7, 6, 12, 13, 14, 15];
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
const RSP: Reg = Reg {
    code: 4,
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
const R10: Reg = Reg { code: 2, ext: true };
const R11: Reg = Reg { code: 3, ext: true };
const R12: Reg = Reg { code: 4, ext: true };

const ABI_ARG_REGS: [Reg; 4] = [RCX, RDX, R8, R9];

const KERNEL32: &str = "KERNEL32.dll";
const MSVCRT: &str = "msvcrt.dll";
const NTDLL: &str = "ntdll.dll";
const RTL_WAIT: &str = "RtlWaitOnAddress";
const RTL_WAKE_ONE: &str = "RtlWakeAddressSingle";
const WAIT_COMPARE_SLOT: usize = ABI_ARG_REGS.len();
const EXPORT_MODULE_NAME: &str = "word.exe";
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
            FsOpen => &[LastError],
            FsRead | FsWrite | FsClose => &[FdHandle, LastError],
            NetListen | NetAccept | NetConnect | NetSend | NetRecv | NetClose => {
                &[WsaError, NetStartup]
            }
            ThreadSpawn => &[LastError, ThreadStart],
            _ => &[],
        }
    }
}

#[derive(Default)]
struct RuntimeNeeds {
    helpers: BTreeSet<CallTarget>,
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

fn forbidden_pe64_intrinsic(kind: IntrinsicKind) -> Option<(&'static str, &'static str)> {
    match kind {
        IntrinsicKind::OsArgc => Some(("Linux/POSIX-only intrinsic", "os.argc")),
        IntrinsicKind::OsArgv => Some(("Linux/POSIX-only intrinsic", "os.argv")),
        IntrinsicKind::OsExecSh => Some(("Linux/POSIX-only intrinsic", "os.exec_sh")),
        IntrinsicKind::OsSyscall6 => Some(("Linux-only intrinsic", "os.syscall6")),
        IntrinsicKind::HwOut => Some(("bare-metal hardware intrinsic", "hw.out")),
        IntrinsicKind::HwIn => Some(("bare-metal hardware intrinsic", "hw.in")),
        _ => None,
    }
}

pub fn compile_to_pe64_bytes(prog: &Program) -> Result<Vec<u8>, String> {
    let module = compile_to_ir(
        prog,
        LowerOptions {
            keep_pub_exports: false,
        },
    )?;
    CodegenPe64::compile_module(&module)
}

pub fn compile_ir_to_pe64_bytes(module: &IrModule) -> Result<Vec<u8>, String> {
    word_ir::verify_module(module)
        .map_err(|errors| format!("codegen (pe64): invalid IR: {}", errors.join("\n")))?;
    CodegenPe64::compile_module(module)
}

pub fn compile_to_pe64(prog: &Program, path: &str) -> Result<(), String> {
    let bytes = compile_to_pe64_bytes(prog)?;
    fs::write(path, &bytes).map_err(|e| format!("failed to write {}: {}", path, e))
}

struct StackFrame {
    saved: Vec<Reg>,
    size: u32,
}

impl StackFrame {
    fn new(saved: Vec<Reg>, locals: u32) -> Result<Self, String> {
        let header = 8 + saved.len() as u32 * 8;
        let size = if locals == 0 && saved.is_empty() {
            0
        } else {
            let total = locals.checked_add(header).ok_or_else(frame_overflow)?;
            align_up_u32(total, 16)? - 8
        };
        if size > i32::MAX as u32 {
            return Err(frame_overflow());
        }
        Ok(Self { saved, size })
    }

    fn local_bytes(&self) -> u32 {
        self.size - self.saved.len() as u32 * 8
    }
}

fn frame_overflow() -> String {
    "codegen (pe64): stack frame overflow".to_string()
}

fn stack_bytes(slots: usize) -> Result<u32, String> {
    u32::try_from(slots)
        .ok()
        .and_then(|count| count.checked_mul(8))
        .ok_or_else(frame_overflow)
}

fn call_slots(inst: &Inst) -> usize {
    match inst {
        Inst::Call { args, sret, .. } => (args.len() + usize::from(sret.is_some())).max(4),
        Inst::ExternCall { args, .. } => args.len().max(4),
        Inst::Intrinsic {
            kind: IntrinsicKind::SyncWait,
            ..
        } => WAIT_COMPARE_SLOT + 1,
        Inst::Intrinsic {
            kind:
                IntrinsicKind::Trap
                | IntrinsicKind::MemMove
                | IntrinsicKind::AtomicLoad
                | IntrinsicKind::AtomicStore
                | IntrinsicKind::AtomicCas
                | IntrinsicKind::AtomicFetchAdd,
            ..
        } => 0,
        Inst::Intrinsic { .. } => 4,
        _ => 0,
    }
}

struct FnLayout {
    allocation: Allocation,
    spill_base: i32,
    slot_disps: Vec<i32>,
    sret_disp: Option<i32>,
    frame: StackFrame,
}

impl FnLayout {
    fn build(func: &IrFunc) -> Result<Self, String> {
        let allocation =
            allocate_with_immediates(func, CALLEE_SAVED, &[], |v| i32::try_from(v).is_ok());
        let call_space = stack_bytes(
            func.blocks
                .iter()
                .flat_map(|bb| &bb.insts)
                .map(call_slots)
                .max()
                .unwrap_or(0),
        )?;
        let mut offset = call_space
            .checked_add(stack_bytes(allocation.spills)?)
            .ok_or_else(frame_overflow)?;
        let sret_disp = if matches!(func.ret_ty, IrRetTy::SRet(_)) {
            let disp = offset as i32;
            offset = offset.checked_add(8).ok_or_else(frame_overflow)?;
            Some(disp)
        } else {
            None
        };

        let mut slot_disps = Vec::with_capacity(func.slots.len());
        for slot in &func.slots {
            let align = slot.align.max(1) as u32;
            if !align.is_power_of_two() {
                return Err(format!("codegen (pe64): invalid slot alignment {align}"));
            }
            offset = align_up_u32(offset, align.min(16))?
                .checked_add(align.saturating_sub(16))
                .ok_or_else(frame_overflow)?;
            slot_disps.push(offset as i32);
            offset = offset
                .checked_add(slot.size.max(1) as u32)
                .ok_or_else(frame_overflow)?;
        }

        let saved = allocation.used_gprs.iter().copied().map(Reg::gpr).collect();
        Ok(Self {
            allocation,
            spill_base: call_space as i32,
            slot_disps,
            sret_disp,
            frame: StackFrame::new(saved, offset)?,
        })
    }

    fn location(&self, v: ValueId) -> Result<Location, String> {
        self.allocation
            .location(v)
            .ok_or_else(|| format!("codegen (pe64): invalid ValueId({})", v.0))
    }

    fn output(&self, v: ValueId) -> Result<Reg, String> {
        match self.location(v)? {
            Location::Reg(id) => Ok(Reg::gpr(id)),
            Location::Stack(_) => Ok(RAX),
            _ => Err(format!(
                "codegen (pe64): invalid result location for v{}",
                v.0
            )),
        }
    }

    fn spill_disp(&self, slot: usize) -> i32 {
        self.spill_base + slot as i32 * 8
    }

    fn incoming_disp(&self, slot: usize) -> Result<i32, String> {
        let arg_offset = stack_bytes(slot)?;
        let disp = (self.frame.size + 8)
            .checked_add(arg_offset)
            .ok_or_else(frame_overflow)?;
        i32::try_from(disp).map_err(|_| frame_overflow())
    }

    fn slot_disp(&self, s: word_ir::SlotId) -> Result<i32, String> {
        self.slot_disps
            .get(s.0 as usize)
            .copied()
            .ok_or_else(|| format!("codegen (pe64): invalid SlotId({})", s.0))
    }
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
    targets: BTreeMap<CallTarget, usize>,
    call_fixups: Vec<(usize, CallTarget)>,
    uses_crt: bool,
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
            targets: BTreeMap::new(),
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

        let needs = RuntimeNeeds::scan(module)?;
        let mut cg = Self::new(module);
        cg.uses_crt = needs.uses_crt;

        cg.emit(&[0x48, 0x83, 0xe4, 0xf0]);
        cg.emit(&[0x48, 0x83, 0xec, 0x20]);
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
        for dll in [KERNEL32, os::WS2_32, NTDLL, MSVCRT] {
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
            let end = starts.get(i + 1).map_or(base + self.code.len(), |t| t.0);
            let kind = if matches!(target, CallTarget::Func(_)) {
                SpanKind::Function
            } else {
                SpanKind::Helper
            };
            plan.span(".text", start, end, &target.owner(module), kind);
        }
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

    fn compile_func(&mut self, func: &IrFunc) -> Result<(), String> {
        self.targets
            .insert(CallTarget::Func(func.id), self.code.len());

        if func.is_extern_c && matches!(func.ret_ty, IrRetTy::Slice | IrRetTy::SRet(_)) {
            return Err(format!(
                "codegen (pe64): exported function '{}' must return a scalar or unit",
                func.name
            ));
        }

        if let Some(c) = func.leaf_const_ret {
            self.emit_mov_rax_imm64(c);
            self.emit_export_float_return(func);
            self.emit(&[0xc3]);
            return Ok(());
        }

        let layout = FnLayout::build(func)?;

        self.emit_prologue(&layout.frame);

        let mut abi_slot: usize = 0;
        if let Some(sret_disp) = layout.sret_disp {
            self.emit_store_reg_disp(RSP, sret_disp, RCX, MemWidth::I64);
            abi_slot = 1;
        }
        for param in &func.params {
            match *param {
                IrParam::Scalar { val, ty, .. } => {
                    let c_ty = func.is_extern_c.then_some(ty);
                    self.emit_incoming(abi_slot, val, c_ty, &layout)?;
                    abi_slot += 1;
                }
                IrParam::AggPtr { ptr, .. } => {
                    self.emit_incoming(abi_slot, ptr, None, &layout)?;
                    abi_slot += 1;
                }
                IrParam::Slice { ptr, len, .. } => {
                    self.emit_incoming(abi_slot, ptr, None, &layout)?;
                    self.emit_incoming(abi_slot + 1, len, None, &layout)?;
                    abi_slot += 2;
                }
            }
        }

        let mut block_offsets = vec![0usize; func.blocks.len()];
        let mut jump_patches: Vec<(usize, usize)> = Vec::new();

        for (bb_idx, bb) in func.blocks.iter().enumerate() {
            block_offsets[bb_idx] = self.code.len();
            for inst in &bb.insts {
                self.compile_inst(func, inst, &layout)?;
            }
            let next_bb = if bb_idx + 1 < func.blocks.len() {
                Some(bb_idx + 1)
            } else {
                None
            };
            self.compile_terminator(func, &bb.term, next_bb, &layout, &mut jump_patches)?;
        }

        for (patch_pos, target_bb) in jump_patches {
            let target_off = *block_offsets
                .get(target_bb)
                .ok_or_else(|| format!("codegen (pe64): invalid target BlockId({})", target_bb))?;
            self.patch_rel32(patch_pos, target_off)?;
        }

        Ok(())
    }

    fn emit_incoming(
        &mut self,
        slot: usize,
        val: ValueId,
        c_ty: Option<IrType>,
        layout: &FnLayout,
    ) -> Result<(), String> {
        let dst = layout.output(val)?;
        let src = if let Some(&reg) = ABI_ARG_REGS.get(slot) {
            if c_ty.is_some_and(IrType::is_float) {
                let modrm = 0xc0 | ((slot as u8) << 3);
                self.emit(&[0x66, 0x48, 0x0f, 0x7e, modrm]);
                RAX
            } else {
                reg
            }
        } else {
            self.emit_load_reg_disp(dst, RSP, layout.incoming_disp(slot)?, MemWidth::I64);
            dst
        };
        if let Some(ty) = c_ty {
            self.emit_canonical(dst, src, ty);
            self.emit_store_val(val, dst, layout)
        } else {
            self.emit_store_val(val, src, layout)
        }
    }

    fn emit_export_float_return(&mut self, func: &IrFunc) {
        if !func.is_extern_c {
            return;
        }
        match func.ret_ty {
            IrRetTy::Scalar(IrType::F32) => self.emit(&[0x66, 0x0f, 0x6e, 0xc0]),
            IrRetTy::Scalar(IrType::F64) => self.emit(&[0x66, 0x48, 0x0f, 0x6e, 0xc0]),
            _ => {}
        }
    }

    fn value_type(func: &IrFunc, val: ValueId) -> Result<IrType, String> {
        func.value_types
            .get(val.0 as usize)
            .copied()
            .ok_or_else(|| format!("codegen (pe64): invalid ValueId({})", val.0))
    }

    fn emit_call_args(
        &mut self,
        func: &IrFunc,
        args: &[ValueId],
        sret: Option<ValueId>,
        layout: &FnLayout,
    ) -> Result<(), String> {
        for (idx, arg) in sret.into_iter().chain(args.iter().copied()).enumerate() {
            if let Some(&reg) = ABI_ARG_REGS.get(idx) {
                self.emit_load_val(reg, arg, layout)?;
                if Self::value_type(func, arg)?.is_float() {
                    self.emit(&[
                        0x66,
                        rex(true, false, false, reg.ext),
                        0x0f,
                        0x6e,
                        0xc0 | ((idx as u8) << 3) | reg.code,
                    ]);
                }
            } else {
                let src = self.emit_input(arg, RAX, layout)?;
                self.emit_store_reg_disp(RSP, (idx * 8) as i32, src, MemWidth::I64);
            }
        }
        Ok(())
    }

    fn compile_inst(
        &mut self,
        func: &IrFunc,
        inst: &Inst,
        layout: &FnLayout,
    ) -> Result<(), String> {
        match inst {
            Inst::Debug(_) | Inst::SourceLine(_) => {}
            Inst::ConstInt { dst, val, .. } => {
                if !matches!(layout.location(*dst)?, Location::Immediate(_)) {
                    let out = layout.output(*dst)?;
                    self.emit_mov_reg_imm64(out, *val);
                    self.emit_store_val(*dst, out, layout)?;
                }
            }
            Inst::StrPtr { dst, str_id } => {
                let roff = *self
                    .str_offsets
                    .get(str_id.0 as usize)
                    .ok_or_else(|| format!("codegen (pe64): invalid StrId({})", str_id.0))?;
                let out = layout.output(*dst)?;
                self.emit_lea_str(out, roff);
                self.emit_store_val(*dst, out, layout)?;
            }
            Inst::BinOp { dst, op, lhs, rhs } => {
                let ty = Self::value_type(func, *lhs)?;
                self.emit_binop(*op, ty, *dst, *lhs, *rhs, layout)?;
            }
            Inst::UnOp { dst, op, val } => {
                let ty = Self::value_type(func, *val)?;
                self.emit_unop(*op, ty, *dst, *val, layout)?;
            }
            Inst::ConstFloat { dst, bits, .. } => {
                self.emit_mov_rax_imm64(*bits as i64);
                self.emit_store_val(*dst, RAX, layout)?;
            }
            Inst::Cast { dst, val, from, to } => {
                if !from.is_float() && !to.is_float() {
                    self.emit_int_cast(*dst, *val, *to, layout)?;
                } else {
                    self.emit_load_val(RAX, *val, layout)?;
                    self.emit_float_cast(*from, *to)?;
                    self.emit_store_val(*dst, RAX, layout)?;
                }
            }
            Inst::ExternCall {
                dst,
                name,
                args,
                arg_tys,
                ret_ty,
            } => {
                let declared = self.externs.get(name).ok_or_else(|| {
                    format!("codegen (pe64): unresolved extern symbol '{}'", name)
                })?;
                if declared.arg_tys != *arg_tys
                    || declared.ret_ty != *ret_ty
                    || args.len() != arg_tys.len()
                    || dst.is_some() == (*ret_ty == IrType::Unit)
                {
                    return Err(format!(
                        "codegen (pe64): extern call '{}' does not match its declaration",
                        name
                    ));
                }
                for (&arg, &ty) in args.iter().zip(arg_tys) {
                    if ty == IrType::Unit
                        || Self::value_type(func, arg)?.is_float() != ty.is_float()
                    {
                        return Err(format!(
                            "codegen (pe64): extern call '{}' has an argument of the wrong class",
                            name
                        ));
                    }
                }
                self.emit_call_args(func, args, None, layout)?;
                self.emit_import_call(MSVCRT, name);
                if let Some(d) = dst {
                    if ret_ty.is_float() {
                        self.emit_xmm0_to_rax(*ret_ty);
                    } else {
                        self.emit_canonical(RAX, RAX, *ret_ty);
                    }
                    self.emit_store_val(*d, RAX, layout)?;
                }
            }
            Inst::MaskU8 { dst, val } => {
                self.emit_int_cast(*dst, *val, IrType::U8, layout)?;
            }
            Inst::FuncAddr { dst, func: target } => {
                let out = layout.output(*dst)?;
                self.emit_lea_code(out, CallTarget::Func(*target));
                self.emit_store_val(*dst, out, layout)?;
            }
            Inst::SlotAddr { dst, slot } => {
                let disp = layout.slot_disp(*slot)?;
                let out = layout.output(*dst)?;
                self.emit_lea_disp(out, RSP, disp);
                let align = func.slots[slot.0 as usize].align;
                if align > 16 {
                    self.emit_alu_imm(0x21, out, -align);
                }
                self.emit_store_val(*dst, out, layout)?;
            }
            Inst::SRetAddr { dst } => {
                let sret_disp = layout.sret_disp.ok_or_else(|| {
                    "codegen (pe64): SRetAddr in function without SRet return".to_string()
                })?;
                let out = layout.output(*dst)?;
                self.emit_load_reg_disp(out, RSP, sret_disp, MemWidth::I64);
                self.emit_store_val(*dst, out, layout)?;
            }
            Inst::Load {
                dst,
                addr,
                offset,
                width,
            } => {
                let base = self.emit_input(*addr, RCX, layout)?;
                let out = layout.output(*dst)?;
                self.emit_load_reg_disp(out, base, *offset, *width);
                self.emit_store_val(*dst, out, layout)?;
            }
            Inst::Store {
                addr,
                offset,
                val,
                width,
            } => {
                let base = self.emit_input(*addr, RCX, layout)?;
                let src = self.emit_input(*val, RAX, layout)?;
                self.emit_store_reg_disp(base, *offset, src, *width);
            }
            Inst::MemCopy { dst, src, size } => {
                if *size < 0 {
                    return Err(format!("codegen (pe64): negative MemCopy size {}", size));
                }
                if *size > 0 {
                    let to = self.emit_input(*dst, RCX, layout)?;
                    let from = self.emit_input(*src, RDX, layout)?;
                    self.emit_overlap_safe_memcpy(to, from, *size)?;
                }
            }
            Inst::MemZero { dst, size } => {
                if *size < 0 {
                    return Err(format!("codegen (pe64): negative MemZero size {}", size));
                }
                if *size > 0 {
                    let to = self.emit_input(*dst, RCX, layout)?;
                    self.emit_memzero(to, *size)?;
                }
            }
            Inst::Call {
                dst,
                dst_len,
                callee,
                args,
                sret,
            } => {
                self.emit_call_args(func, args, *sret, layout)?;
                self.emit_call_target(CallTarget::Func(*callee));

                if let Some(d) = dst {
                    self.emit_store_val(*d, RAX, layout)?;
                }
                if let Some(dl) = dst_len {
                    self.emit_store_val(*dl, RDX, layout)?;
                }
            }
            Inst::Intrinsic {
                dst,
                dst_len,
                kind,
                args,
            } => {
                self.compile_intrinsic(*kind, args, *dst, *dst_len, layout)?;
            }
        }
        Ok(())
    }

    fn compile_intrinsic(
        &mut self,
        kind: IntrinsicKind,
        args: &[ValueId],
        dst: Option<ValueId>,
        dst_len: Option<ValueId>,
        layout: &FnLayout,
    ) -> Result<(), String> {
        if let Some((cat, name)) = forbidden_pe64_intrinsic(kind) {
            return Err(format!(
                "codegen (pe64): {} '{}' is not supported on Windows PE32+ target",
                cat, name
            ));
        }
        match kind {
            IntrinsicKind::IoWriteStr | IntrinsicKind::IoWriteFloat => {
                if args.len() != 2 {
                    return Err(format!(
                        "codegen (pe64): IoWriteStr expects 2 args, got {}",
                        args.len()
                    ));
                }
                self.emit_mov_reg_imm64(RCX, 1);
                self.emit_load_val(RDX, args[0], layout)?;
                self.emit_load_val(R8, args[1], layout)?;
                self.emit_call_target(CallTarget::WinWrite);
            }
            IntrinsicKind::IoWrite => match args.len() {
                1 => {
                    self.emit_load_val(RCX, args[0], layout)?;
                    self.emit_mov_reg_imm64(RDX, 0);
                    self.emit_call_target(CallTarget::PrintI64);
                }
                2 => {
                    self.emit_mov_reg_imm64(RCX, 1);
                    self.emit_load_val(RDX, args[0], layout)?;
                    self.emit_load_val(R8, args[1], layout)?;
                    self.emit_call_target(CallTarget::WinWrite);
                }
                3 => {
                    self.emit_load_val(RCX, args[0], layout)?;
                    self.emit_load_val(RDX, args[1], layout)?;
                    self.emit_load_val(R8, args[2], layout)?;
                    self.emit_call_target(CallTarget::WinWrite);
                }
                n => {
                    return Err(format!(
                        "codegen (pe64): IoWrite expects 1, 2, or 3 args, got {}",
                        n
                    ));
                }
            },
            IntrinsicKind::IoPrintI64 => match args.len() {
                1 => {
                    self.emit_load_val(RCX, args[0], layout)?;
                    self.emit_mov_reg_imm64(RDX, 0);
                    self.emit_call_target(CallTarget::PrintI64);
                }
                2 => {
                    self.emit_load_val(RCX, args[0], layout)?;
                    self.emit_load_val(RDX, args[1], layout)?;
                    self.emit_call_target(CallTarget::PrintI64);
                }
                n => {
                    return Err(format!(
                        "codegen (pe64): IoPrintI64 expects 1 or 2 args, got {}",
                        n
                    ));
                }
            },
            IntrinsicKind::IoPrintln => match args.len() {
                1 => {
                    self.emit_load_val(RCX, args[0], layout)?;
                    self.emit_mov_reg_imm64(RDX, 1);
                    self.emit_call_target(CallTarget::PrintI64);
                }
                2 => {
                    self.emit_load_val(RCX, args[0], layout)?;
                    self.emit_load_val(RDX, args[1], layout)?;
                    self.emit_call_target(CallTarget::WinWriteln);
                }
                n => {
                    return Err(format!(
                        "codegen (pe64): IoPrintln expects 1 or 2 args, got {}",
                        n
                    ));
                }
            },
            IntrinsicKind::ClockNowNs => {
                if !args.is_empty() {
                    return Err(format!(
                        "codegen (pe64): ClockNowNs expects 0 args, got {}",
                        args.len()
                    ));
                }
                self.emit_call_target(CallTarget::WinQpc);
            }
            IntrinsicKind::MemAlloc => {
                if args.len() != 1 {
                    return Err(format!(
                        "codegen (pe64): MemAlloc expects 1 arg, got {}",
                        args.len()
                    ));
                }
                self.emit_load_val(RCX, args[0], layout)?;
                self.emit_call_target(CallTarget::WinAlloc);
            }
            IntrinsicKind::MemRealloc => {
                let [ptr, old, new] = args else {
                    return Err(format!(
                        "codegen (pe64): MemRealloc expects 3 args, got {}",
                        args.len()
                    ));
                };
                self.emit_load_val(RCX, *ptr, layout)?;
                self.emit_load_val(RDX, *old, layout)?;
                self.emit_load_val(R8, *new, layout)?;
                self.emit_call_target(CallTarget::WinRealloc);
            }
            IntrinsicKind::MemFree => {
                if args.len() != 2 {
                    return Err(format!(
                        "codegen (pe64): MemFree expects 2 args, got {}",
                        args.len()
                    ));
                }
                self.emit_load_val(RCX, args[0], layout)?;
                self.emit_call_target(CallTarget::WinFree);
            }
            _ => return self.compile_os_intrinsic(kind, args, dst, dst_len, layout),
        }
        if let Some(d) = dst {
            self.emit_store_val(d, RAX, layout)?;
        }
        Ok(())
    }

    fn emit_parallel_block_copies(
        &mut self,
        func: &IrFunc,
        target_bb: usize,
        args: &[ValueId],
        layout: &FnLayout,
    ) -> Result<(), String> {
        let target = func
            .blocks
            .get(target_bb)
            .ok_or_else(|| format!("codegen (pe64): invalid target BlockId({})", target_bb))?;
        for op in layout.allocation.edge_copies(target, args)? {
            match op {
                CopyOp::Move {
                    src,
                    dst: Location::Reg(id),
                } => {
                    self.emit_load_location(Reg::gpr(id), src, layout);
                }
                CopyOp::Move { src, dst } => {
                    let reg = self.emit_operand(src, R11, layout);
                    self.emit_store_location(dst, reg, layout);
                }
                CopyOp::SaveToScratch { src } => self.emit_load_location(R10, src, layout),
                CopyOp::RestoreFromScratch { dst } => self.emit_store_location(dst, R10, layout),
            }
        }
        Ok(())
    }

    fn compile_terminator(
        &mut self,
        func: &IrFunc,
        term: &Terminator,
        next_bb: Option<usize>,
        layout: &FnLayout,
        jump_patches: &mut Vec<(usize, usize)>,
    ) -> Result<(), String> {
        match term {
            Terminator::Jump { target, args } => {
                let tid = target.0 as usize;
                self.emit_parallel_block_copies(func, tid, args, layout)?;
                if next_bb != Some(tid) {
                    let pos = self.emit_jmp_placeholder();
                    jump_patches.push((pos, tid));
                }
            }
            Terminator::Branch {
                cond,
                then_bb,
                then_args,
                else_bb,
                else_args,
            } => {
                let tid = then_bb.0 as usize;
                let eid = else_bb.0 as usize;
                let test = self.emit_input(*cond, RAX, layout)?;
                self.emit_reg_op(true, &[0x85], test, test);
                if then_args.is_empty() && else_args.is_empty() {
                    if next_bb == Some(eid) {
                        let pos = self.emit_jnz_placeholder();
                        jump_patches.push((pos, tid));
                    } else if next_bb == Some(tid) {
                        let pos = self.emit_jz_placeholder();
                        jump_patches.push((pos, eid));
                    } else {
                        let pos_t = self.emit_jnz_placeholder();
                        jump_patches.push((pos_t, tid));
                        let pos_e = self.emit_jmp_placeholder();
                        jump_patches.push((pos_e, eid));
                    }
                } else {
                    let jz_else = self.emit_jz_placeholder();
                    self.emit_parallel_block_copies(func, tid, then_args, layout)?;
                    let pos_t = self.emit_jmp_placeholder();
                    jump_patches.push((pos_t, tid));
                    let else_off = self.code.len();
                    self.patch_rel32(jz_else, else_off)?;
                    self.emit_parallel_block_copies(func, eid, else_args, layout)?;
                    if next_bb != Some(eid) {
                        let pos_e = self.emit_jmp_placeholder();
                        jump_patches.push((pos_e, eid));
                    }
                }
            }
            Terminator::Return { val, len } => {
                match func.ret_ty {
                    IrRetTy::Unit => {
                        self.emit(&[0x31, 0xc0]);
                    }
                    IrRetTy::Scalar(_) => {
                        if let Some(v) = val {
                            self.emit_load_val(RAX, *v, layout)?;
                        } else {
                            self.emit(&[0x31, 0xc0]);
                        }
                    }
                    IrRetTy::Slice => {
                        let pv = val.ok_or_else(|| {
                            "codegen (pe64): Slice return missing ptr value".to_string()
                        })?;
                        let lv = len.ok_or_else(|| {
                            "codegen (pe64): Slice return missing len value".to_string()
                        })?;
                        self.emit_load_val(RAX, pv, layout)?;
                        self.emit_load_val(RDX, lv, layout)?;
                    }
                    IrRetTy::SRet(_) => {
                        let sret_disp = layout.sret_disp.ok_or_else(|| {
                            "codegen (pe64): missing sret slot in SRet return".to_string()
                        })?;
                        self.emit_load_reg_disp(RAX, RSP, sret_disp, MemWidth::I64);
                    }
                }
                self.emit_export_float_return(func);
                self.emit_epilogue(&layout.frame);
            }
            Terminator::Unreachable => {
                self.emit(&[0x0f, 0x0b]);
            }
        }
        Ok(())
    }

    fn emit_overlap_safe_memcpy(&mut self, to: Reg, from: Reg, size: i32) -> Result<(), String> {
        match size {
            1 => {
                self.emit_load_reg_disp(RAX, from, 0, MemWidth::U8);
                self.emit_store_reg_disp(to, 0, RAX, MemWidth::U8);
            }
            8 => {
                self.emit_load_reg_disp(RAX, from, 0, MemWidth::I64);
                self.emit_store_reg_disp(to, 0, RAX, MemWidth::I64);
            }
            16 => {
                self.emit_load_reg_disp(RAX, from, 0, MemWidth::I64);
                self.emit_load_reg_disp(R8, from, 8, MemWidth::I64);
                self.emit_store_reg_disp(to, 0, RAX, MemWidth::I64);
                self.emit_store_reg_disp(to, 8, R8, MemWidth::I64);
            }
            n => {
                self.emit_mov_reg_reg(RCX, to);
                self.emit_mov_reg_reg(RDX, from);
                self.emit(&[0x48, 0x39, 0xd1]);
                let je_done = self.emit_jz_placeholder();
                let jb_fwd = self.emit_jcc_placeholder(0x82);

                self.emit_mov_reg_imm64(R8, n as i64);
                let bwd_top = self.code.len();
                self.emit(&[0x49, 0xff, 0xc8]);
                self.emit(&[0x42, 0x8a, 0x04, 0x02]);
                self.emit(&[0x42, 0x88, 0x04, 0x01]);
                self.emit(&[0x4d, 0x85, 0xc0]);
                let jnz_bwd = self.emit_jnz_placeholder();
                self.patch_rel32(jnz_bwd, bwd_top)?;
                let jmp_done = self.emit_jmp_placeholder();

                let fwd_off = self.code.len();
                self.patch_rel32(jb_fwd, fwd_off)?;
                self.emit(&[0x45, 0x31, 0xc0]);
                self.emit_mov_reg_imm64(R9, n as i64);
                let fwd_top = self.code.len();
                self.emit(&[0x42, 0x8a, 0x04, 0x02]);
                self.emit(&[0x42, 0x88, 0x04, 0x01]);
                self.emit(&[0x49, 0xff, 0xc0]);
                self.emit(&[0x4d, 0x39, 0xc8]);
                let jb_loop = self.emit_jcc_placeholder(0x82);
                self.patch_rel32(jb_loop, fwd_top)?;

                let done_off = self.code.len();
                self.patch_rel32(je_done, done_off)?;
                self.patch_rel32(jmp_done, done_off)?;
            }
        }
        Ok(())
    }

    fn emit_memzero(&mut self, to: Reg, size: i32) -> Result<(), String> {
        self.emit(&[0x31, 0xc0]);
        match size {
            1 => self.emit_store_reg_disp(to, 0, RAX, MemWidth::U8),
            8 => self.emit_store_reg_disp(to, 0, RAX, MemWidth::I64),
            16 => {
                self.emit_store_reg_disp(to, 0, RAX, MemWidth::I64);
                self.emit_store_reg_disp(to, 8, RAX, MemWidth::I64);
            }
            n => {
                self.emit_mov_reg_reg(RCX, to);
                self.emit_mov_reg_imm64(R8, n as i64);
                let top = self.code.len();
                self.emit(&[0x49, 0xff, 0xc8]);
                self.emit(&[0x42, 0x88, 0x04, 0x01]);
                self.emit(&[0x4d, 0x85, 0xc0]);
                let jnz = self.emit_jnz_placeholder();
                self.patch_rel32(jnz, top)?;
            }
        }
        Ok(())
    }

    fn emit_runtime_win_write(&mut self) {
        let frame = self.emit_enter(CallTarget::WinWrite, 48, &[RBX, R12]);
        self.emit_mov_reg_reg(RBX, RDX);
        self.emit_mov_reg_reg(R12, R8);

        self.emit(&[0x48, 0x83, 0xf9, 0x01]);
        let jne_stderr = self.emit_jnz_placeholder();
        self.emit(&[0xb9]);
        self.emit_u32((-11i32) as u32);
        self.emit_iat_call("GetStdHandle");
        let jmp_write_1 = self.emit_jmp_placeholder();

        let check_stderr = self.code.len();
        self.patch_rel32_unchecked(jne_stderr, check_stderr);
        self.emit(&[0x48, 0x83, 0xf9, 0x02]);
        let jne_raw = self.emit_jnz_placeholder();
        self.emit(&[0xb9]);
        self.emit_u32((-12i32) as u32);
        self.emit_iat_call("GetStdHandle");
        let jmp_write_2 = self.emit_jmp_placeholder();

        let raw_handle = self.code.len();
        self.patch_rel32_unchecked(jne_raw, raw_handle);
        self.emit_mov_reg_reg(RAX, RCX);

        let do_write = self.code.len();
        self.patch_rel32_unchecked(jmp_write_1, do_write);
        self.patch_rel32_unchecked(jmp_write_2, do_write);

        self.emit(&[0x48, 0xc7, 0x44, 0x24, 0x28, 0x00, 0x00, 0x00, 0x00]);
        self.emit(&[0x48, 0xc7, 0x44, 0x24, 0x20, 0x00, 0x00, 0x00, 0x00]);
        self.emit_mov_reg_reg(RCX, RAX);
        self.emit_mov_reg_reg(RDX, RBX);
        self.emit_mov_reg_reg(R8, R12);
        self.emit(&[0x4c, 0x8d, 0x4c, 0x24, 0x28]);
        self.emit_iat_call("WriteFile");

        self.emit(&[0x85, 0xc0]);
        let jz_err = self.emit_jz_placeholder();
        self.emit(&[0x8b, 0x44, 0x24, 0x28]);
        let jmp_done = self.emit_jmp_placeholder();

        let err_off = self.code.len();
        self.patch_rel32_unchecked(jz_err, err_off);
        self.emit_mov_rax_imm64(-1);

        let done_off = self.code.len();
        self.patch_rel32_unchecked(jmp_done, done_off);
        self.emit_epilogue(&frame);
    }

    fn emit_runtime_win_writeln(&mut self) {
        let frame = self.emit_enter(CallTarget::WinWriteln, 40, &[RBX]);
        self.emit(&[0x31, 0xdb]);
        self.emit(&[0x48, 0x85, 0xd2]);
        let jz_nl = self.emit_jz_placeholder();
        self.emit_mov_reg_reg(R8, RDX);
        self.emit_mov_reg_reg(RDX, RCX);
        self.emit_mov_reg_imm64(RCX, 1);
        self.emit_call_target(CallTarget::WinWrite);
        self.emit(&[0x48, 0x85, 0xc0]);
        let js_err1 = self.emit_jcc_placeholder(0x88);
        self.emit_mov_reg_reg(RBX, RAX);

        let nl_off = self.code.len();
        self.patch_rel32_unchecked(jz_nl, nl_off);
        self.emit(&[0xc6, 0x44, 0x24, 0x20, 0x0a]);
        self.emit_mov_reg_imm64(RCX, 1);
        self.emit(&[0x48, 0x8d, 0x54, 0x24, 0x20]);
        self.emit_mov_reg_imm64(R8, 1);
        self.emit_call_target(CallTarget::WinWrite);
        self.emit(&[0x48, 0x85, 0xc0]);
        let js_err2 = self.emit_jcc_placeholder(0x88);
        self.emit(&[0x48, 0x01, 0xd8]);
        let jmp_done = self.emit_jmp_placeholder();

        let err_off = self.code.len();
        self.patch_rel32_unchecked(js_err1, err_off);
        self.patch_rel32_unchecked(js_err2, err_off);
        self.emit_mov_rax_imm64(-1);

        let done_off = self.code.len();
        self.patch_rel32_unchecked(jmp_done, done_off);
        self.emit_epilogue(&frame);
    }

    fn emit_runtime_print_i64(&mut self) {
        let frame = self.emit_enter(CallTarget::PrintI64, 64, &[]);
        self.emit_lea_disp(R8, RSP, 64);
        self.emit_mov_reg_reg(R9, R8);

        self.emit(&[0x48, 0x85, 0xd2]);
        let skip_nl = self.emit_jz_placeholder();
        self.emit(&[0x49, 0xff, 0xc9, 0x41, 0xc6, 0x01, 0x0a]);
        let after_nl = self.code.len();
        self.patch_rel32_unchecked(skip_nl, after_nl);

        self.emit(&[0x4d, 0x31, 0xd2]);
        self.emit_mov_reg_reg(RAX, RCX);
        self.emit(&[0x48, 0x85, 0xc0]);
        let jns_patch = self.emit_jcc_placeholder(0x89);
        self.emit(&[0x41, 0xba, 0x01, 0x00, 0x00, 0x00, 0x48, 0xf7, 0xd8]);
        let non_neg = self.code.len();
        self.patch_rel32_unchecked(jns_patch, non_neg);

        self.emit(&[0x48, 0xc7, 0xc1, 0x0a, 0x00, 0x00, 0x00]);
        let loop_start = self.code.len();
        self.emit(&[0x48, 0x31, 0xd2, 0x48, 0xf7, 0xf1, 0x80, 0xc2, 0x30]);
        self.emit(&[0x49, 0xff, 0xc9, 0x41, 0x88, 0x11, 0x48, 0x85, 0xc0]);
        let jnz_back = self.emit_jnz_placeholder();
        self.patch_rel32_unchecked(jnz_back, loop_start);

        self.emit(&[0x4d, 0x85, 0xd2]);
        let skip_minus = self.emit_jz_placeholder();
        self.emit(&[0x49, 0xff, 0xc9, 0x41, 0xc6, 0x01, 0x2d]);
        let after_minus = self.code.len();
        self.patch_rel32_unchecked(skip_minus, after_minus);

        self.emit(&[0x4d, 0x29, 0xc8]);
        self.emit_mov_reg_reg(RDX, R9);
        self.emit_mov_reg_imm64(RCX, 1);
        self.emit_call_target(CallTarget::WinWrite);

        self.emit_epilogue(&frame);
    }

    fn emit_runtime_win_alloc(&mut self) {
        let frame = self.emit_enter(CallTarget::WinAlloc, 32, &[]);
        self.emit_mov_reg_reg(RDX, RCX);
        self.emit(&[0x31, 0xc9]);
        self.emit(&[0x41, 0xb8, 0x00, 0x30, 0x00, 0x00]);
        self.emit(&[0x41, 0xb9, 0x04, 0x00, 0x00, 0x00]);
        self.emit_iat_call("VirtualAlloc");

        self.emit(&[0x48, 0x85, 0xc0]);
        let jnz_ok = self.emit_jnz_placeholder();
        self.emit(&[0xb9, 0x89, 0x00, 0x00, 0x00]);
        self.emit_iat_call("ExitProcess");
        self.emit(&[0xcc]);

        let ok_off = self.code.len();
        self.patch_rel32_unchecked(jnz_ok, ok_off);
        self.emit_epilogue(&frame);
    }

    fn emit_runtime_win_realloc(&mut self) {
        let frame = self.emit_enter(CallTarget::WinRealloc, 32, &[RBX, R12, RSI, RDI]);
        for reg in [RCX, RDX, R8] {
            self.emit_reg_op(true, &[0x85], reg, reg);
            self.emit(&[0x7f, 0x02, 0x0f, 0x0b]);
        }
        self.emit_mov_reg_reg(RBX, RCX);
        self.emit_mov_reg_reg(R12, RDX);
        self.emit_reg_op(true, &[0x39], R8, R12);
        self.emit_reg_op(true, &[0x0f, 0x47], R12, R8);
        self.emit_mov_reg_reg(RCX, R8);
        self.emit_call_target(CallTarget::WinAlloc);
        self.emit_mov_reg_reg(RSI, RBX);
        self.emit_mov_reg_reg(RDI, RAX);
        self.emit_mov_reg_reg(RCX, R12);
        self.emit(&[0xf3, 0xa4]);
        self.emit_mov_reg_reg(RCX, RBX);
        self.emit_mov_reg_reg(RBX, RAX);
        self.emit_call_target(CallTarget::WinFree);
        self.emit(&[0x85, 0xc0, 0x74, 0x02, 0x0f, 0x0b]);
        self.emit_mov_reg_reg(RAX, RBX);
        self.emit_epilogue(&frame);
    }

    fn emit_runtime_win_free(&mut self) {
        let frame = self.emit_enter(CallTarget::WinFree, 32, &[]);
        self.emit(&[0x31, 0xd2]);
        self.emit(&[0x41, 0xb8, 0x00, 0x80, 0x00, 0x00]);
        self.emit_iat_call("VirtualFree");

        self.emit(&[0x85, 0xc0]);
        let jz_err = self.emit_jz_placeholder();
        self.emit(&[0x31, 0xc0]);
        let jmp_done = self.emit_jmp_placeholder();

        let err_off = self.code.len();
        self.patch_rel32_unchecked(jz_err, err_off);
        self.emit_mov_rax_imm64(-1);

        let done_off = self.code.len();
        self.patch_rel32_unchecked(jmp_done, done_off);
        self.emit_epilogue(&frame);
    }

    fn emit_runtime_win_qpc(&mut self) {
        let frame = self.emit_enter(CallTarget::WinQpc, 40, &[]);
        self.emit(&[0x48, 0xc7, 0x44, 0x24, 0x20, 0x00, 0x00, 0x00, 0x00]);
        self.emit(&[0x48, 0x8d, 0x4c, 0x24, 0x20]);
        self.emit_iat_call("QueryPerformanceCounter");
        self.emit(&[0x48, 0x8b, 0x44, 0x24, 0x20]);
        self.emit(&[0x48, 0x6b, 0xc0, 0x64]);
        self.emit_epilogue(&frame);
    }

    fn patch_calls(&mut self) -> Result<(), String> {
        for &(patch_pos, target) in &self.call_fixups {
            let target_off = *self
                .targets
                .get(&target)
                .ok_or_else(|| format!("codegen (pe64): unresolved call target {:?}", target))?;
            let next_ip = patch_pos + 4;
            let rel = i32::try_from(target_off as isize - next_ip as isize)
                .map_err(|_| "codegen (pe64): relative call target out of range".to_string())?;
            self.code[patch_pos..patch_pos + 4].copy_from_slice(&rel.to_le_bytes());
        }
        Ok(())
    }

    fn assemble_pe32_plus(
        &mut self,
        imports: &[DllImports],
        exports: &BTreeMap<String, usize>,
        plan: Option<RuntimePlan>,
    ) -> Result<Vec<u8>, String> {
        let text_vsize = u32::try_from(self.code.len())
            .map_err(|_| "codegen (pe64): .text section exceeds u32::MAX".to_string())?;
        let text_raw_size = align_up_u32(text_vsize.max(1), FILE_ALIGNMENT)?;
        let text_raw_ptr = SIZE_OF_HEADERS;

        let text_vsize_aligned = align_up_u32(text_vsize.max(1), SECTION_ALIGNMENT)?;
        let rdata_rva = TEXT_RVA
            .checked_add(text_vsize_aligned)
            .ok_or_else(|| "codegen (pe64): .rdata RVA overflow".to_string())?;

        let thunk_count: usize = imports.iter().map(|d| d.names.len() + 1).sum();
        let iat_size = u32::try_from(thunk_count * 8)
            .map_err(|_| "codegen (pe64): IAT size exceeds u32::MAX".to_string())?;
        let import_dir_off = iat_size
            .checked_mul(2)
            .ok_or_else(|| "codegen (pe64): Import Directory offset overflow".to_string())?;
        let import_dir_size = u32::try_from((imports.len() + 1) * 20)
            .map_err(|_| "codegen (pe64): Import Directory size overflow".to_string())?;
        let fixed_rdata_len = import_dir_off
            .checked_add(import_dir_size)
            .ok_or_else(|| "codegen (pe64): .rdata header overflow".to_string())?;

        let mut rdata_buf = vec![0u8; fixed_rdata_len as usize];
        let mut iat_slot_rvas: BTreeMap<(&'static str, &str), u32> = BTreeMap::new();
        let rva_at = |off: usize| {
            u32::try_from(off)
                .ok()
                .and_then(|o| rdata_rva.checked_add(o))
                .ok_or_else(|| "codegen (pe64): .rdata RVA overflow".to_string())
        };

        let mut thunk_base = 0usize;
        for (d, dll) in imports.iter().enumerate() {
            for (i, sym) in dll.names.iter().enumerate() {
                let hn_rva = rva_at(rdata_buf.len())?;
                rdata_buf.extend_from_slice(&0u16.to_le_bytes());
                rdata_buf.extend_from_slice(sym.as_bytes());
                rdata_buf.push(0);
                if rdata_buf.len() % 2 != 0 {
                    rdata_buf.push(0);
                }

                let slot_off = thunk_base + i * 8;
                let thunk_val = (hn_rva as u64).to_le_bytes();
                rdata_buf[slot_off..slot_off + 8].copy_from_slice(&thunk_val);
                let ilt_slot = iat_size as usize + slot_off;
                rdata_buf[ilt_slot..ilt_slot + 8].copy_from_slice(&thunk_val);
                iat_slot_rvas.insert((dll.dll, sym.as_str()), rva_at(slot_off)?);
            }

            let dll_name_rva = rva_at(rdata_buf.len())?;
            rdata_buf.extend_from_slice(dll.dll.as_bytes());
            rdata_buf.push(0);
            if rdata_buf.len() % 2 != 0 {
                rdata_buf.push(0);
            }

            let id = import_dir_off as usize + d * 20;
            let ilt_rva = rva_at(iat_size as usize + thunk_base)?;
            let iat_rva = rva_at(thunk_base)?;
            rdata_buf[id..id + 4].copy_from_slice(&ilt_rva.to_le_bytes());
            rdata_buf[id + 12..id + 16].copy_from_slice(&dll_name_rva.to_le_bytes());
            rdata_buf[id + 16..id + 20].copy_from_slice(&iat_rva.to_le_bytes());
            thunk_base += (dll.names.len() + 1) * 8;
        }
        let iat_rva = rdata_rva;

        let imports_end = rdata_buf.len();
        let export_dir = if exports.is_empty() {
            (0, 0)
        } else {
            while rdata_buf.len() % 4 != 0 {
                rdata_buf.push(0);
            }
            let dir_off = rdata_buf.len();
            let count = exports.len();
            if count > usize::from(u16::MAX) {
                return Err("codegen (pe64): too many exports".to_string());
            }
            let eat_off = dir_off + 40;
            let names_off = eat_off + count * 4;
            let ords_off = names_off + count * 4;
            let strings_off = ords_off + count * 2;
            rdata_buf.resize(strings_off, 0);
            let module_name_rva = rva_at(rdata_buf.len())?;
            rdata_buf.extend_from_slice(EXPORT_MODULE_NAME.as_bytes());
            rdata_buf.push(0);
            for (i, (name, &code_off)) in exports.iter().enumerate() {
                let name_rva = rva_at(rdata_buf.len())?;
                rdata_buf.extend_from_slice(name.as_bytes());
                rdata_buf.push(0);
                let code_rva = u32::try_from(code_off)
                    .ok()
                    .and_then(|o| TEXT_RVA.checked_add(o))
                    .ok_or_else(|| "codegen (pe64): export RVA overflow".to_string())?;
                let eat = eat_off + i * 4;
                rdata_buf[eat..eat + 4].copy_from_slice(&code_rva.to_le_bytes());
                let np = names_off + i * 4;
                rdata_buf[np..np + 4].copy_from_slice(&name_rva.to_le_bytes());
                let ord = ords_off + i * 2;
                rdata_buf[ord..ord + 2].copy_from_slice(&(i as u16).to_le_bytes());
            }
            let fields = [
                (12, module_name_rva),
                (16, 1),
                (20, count as u32),
                (24, count as u32),
                (28, rva_at(eat_off)?),
                (32, rva_at(names_off)?),
                (36, rva_at(ords_off)?),
            ];
            for (field, value) in fields {
                let at = dir_off + field;
                rdata_buf[at..at + 4].copy_from_slice(&value.to_le_bytes());
            }
            let size = u32::try_from(rdata_buf.len() - dir_off)
                .map_err(|_| "codegen (pe64): export directory too large".to_string())?;
            (rva_at(dir_off)?, size)
        };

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

        for (patch_pos, dll, sym) in &self.iat_fixups {
            let patch_pos = *patch_pos;
            let target_rva = *iat_slot_rvas
                .get(&(*dll, sym.as_str()))
                .ok_or_else(|| format!("codegen (pe64): unresolved IAT symbol '{}'", sym))?;
            let next_rip = (TEXT_RVA as i64) + (patch_pos as i64) + 4;
            let disp = i32::try_from((target_rva as i64) - next_rip).map_err(|_| {
                "codegen (pe64): IAT RIP-relative displacement overflow".to_string()
            })?;
            self.code[patch_pos..patch_pos + 4].copy_from_slice(&disp.to_le_bytes());
        }

        for &(patch_pos, str_off) in &self.str_fixups {
            let target_rva = (rdata_rva as i64) + (rodata_base_off as i64) + (str_off as i64);
            let next_rip = (TEXT_RVA as i64) + (patch_pos as i64) + 4;
            let disp = i32::try_from(target_rva - next_rip).map_err(|_| {
                "codegen (pe64): rodata RIP-relative displacement overflow".to_string()
            })?;
            self.code[patch_pos..patch_pos + 4].copy_from_slice(&disp.to_le_bytes());
        }

        for &(patch_pos, bss_off) in &self.bss_fixups {
            let target_rva = (bss_rva as i64) + (bss_off as i64);
            let next_rip = (TEXT_RVA as i64) + (patch_pos as i64) + 4;
            let disp = i32::try_from(target_rva - next_rip).map_err(|_| {
                "codegen (pe64): .bss RIP-relative displacement overflow".to_string()
            })?;
            self.code[patch_pos..patch_pos + 4].copy_from_slice(&disp.to_le_bytes());
        }

        let total_file_size = rdata_raw_ptr
            .checked_add(rdata_raw_size)
            .ok_or_else(|| "codegen (pe64): total file size overflow".to_string())?;
        let mut out = Vec::with_capacity(total_file_size as usize);

        let mut dos = [0u8; DOS_HEADER_SIZE as usize];
        dos[0] = b'M';
        dos[1] = b'Z';
        dos[0x3C..0x40].copy_from_slice(&DOS_HEADER_SIZE.to_le_bytes());
        out.extend_from_slice(&dos);

        out.extend_from_slice(b"PE\0\0");

        out.extend_from_slice(&IMAGE_FILE_MACHINE_AMD64.to_le_bytes());
        out.extend_from_slice(&num_sections.to_le_bytes());
        out.extend_from_slice(&0u32.to_le_bytes());
        out.extend_from_slice(&0u32.to_le_bytes());
        out.extend_from_slice(&0u32.to_le_bytes());
        out.extend_from_slice(&PE_OPT_HEADER_SIZE.to_le_bytes());
        out.extend_from_slice(&IMAGE_FILE_CHARACTERISTICS.to_le_bytes());

        out.extend_from_slice(&IMAGE_NT_OPTIONAL_HDR64_MAGIC.to_le_bytes());
        out.push(2);
        out.push(0);
        out.extend_from_slice(&text_raw_size.to_le_bytes());
        out.extend_from_slice(&rdata_raw_size.to_le_bytes());
        out.extend_from_slice(&self.bss_size.to_le_bytes());
        out.extend_from_slice(&TEXT_RVA.to_le_bytes());
        out.extend_from_slice(&TEXT_RVA.to_le_bytes());

        out.extend_from_slice(&IMAGE_BASE.to_le_bytes());
        out.extend_from_slice(&SECTION_ALIGNMENT.to_le_bytes());
        out.extend_from_slice(&FILE_ALIGNMENT.to_le_bytes());
        out.extend_from_slice(&6u16.to_le_bytes());
        out.extend_from_slice(&0u16.to_le_bytes());
        out.extend_from_slice(&2u16.to_le_bytes());
        out.extend_from_slice(&0u16.to_le_bytes());
        out.extend_from_slice(&6u16.to_le_bytes());
        out.extend_from_slice(&0u16.to_le_bytes());
        out.extend_from_slice(&0u32.to_le_bytes());
        out.extend_from_slice(&size_of_image.to_le_bytes());
        out.extend_from_slice(&SIZE_OF_HEADERS.to_le_bytes());
        out.extend_from_slice(&0u32.to_le_bytes());
        out.extend_from_slice(&IMAGE_SUBSYSTEM_WINDOWS_CUI.to_le_bytes());
        out.extend_from_slice(&IMAGE_DLLCHARACTERISTICS_WX_ASLR.to_le_bytes());
        out.extend_from_slice(&0x0010_0000u64.to_le_bytes());
        out.extend_from_slice(&0x0000_1000u64.to_le_bytes());
        out.extend_from_slice(&0x0010_0000u64.to_le_bytes());
        out.extend_from_slice(&0x0000_1000u64.to_le_bytes());
        out.extend_from_slice(&0u32.to_le_bytes());
        out.extend_from_slice(&16u32.to_le_bytes());

        let import_dir_rva = rdata_rva
            .checked_add(import_dir_off)
            .ok_or_else(|| "codegen (pe64): Import Directory RVA overflow".to_string())?;
        for idx in 0..16u32 {
            match idx {
                0 => {
                    out.extend_from_slice(&export_dir.0.to_le_bytes());
                    out.extend_from_slice(&export_dir.1.to_le_bytes());
                }
                1 => {
                    out.extend_from_slice(&import_dir_rva.to_le_bytes());
                    out.extend_from_slice(&import_dir_size.to_le_bytes());
                }
                12 => {
                    out.extend_from_slice(&iat_rva.to_le_bytes());
                    out.extend_from_slice(&iat_size.to_le_bytes());
                }
                _ => {
                    out.extend_from_slice(&0u32.to_le_bytes());
                    out.extend_from_slice(&0u32.to_le_bytes());
                }
            }
        }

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

        debug_assert!(out.len() <= SIZE_OF_HEADERS as usize);
        let headers_end = out.len();
        out.resize(SIZE_OF_HEADERS as usize, 0);

        out.extend_from_slice(&self.code);
        out.resize((text_raw_ptr + text_raw_size) as usize, 0);

        out.extend_from_slice(&rdata_buf);
        out.resize((rdata_raw_ptr + rdata_raw_size) as usize, 0);

        if let Some(mut plan) = plan {
            for dll in imports {
                for name in &dll.names {
                    plan.imports.insert(format!("{}!{name}", dll.dll));
                }
            }
            plan.exports.extend(exports.keys().cloned());
            let text = text_raw_ptr as usize;
            let rdata = rdata_raw_ptr as usize;
            let data = rdata + rodata_base_off as usize;
            plan.span(
                ".rdata",
                rdata,
                rdata + imports_end,
                "$imports",
                SpanKind::Import,
            );
            if !exports.is_empty() {
                plan.span(
                    ".rdata",
                    data - export_dir.1 as usize,
                    data,
                    "$exports",
                    SpanKind::Metadata,
                );
            }
            for (i, &off) in self.str_offsets.iter().enumerate() {
                let end = self
                    .str_offsets
                    .get(i + 1)
                    .copied()
                    .unwrap_or(self.rodata.len());
                plan.span(
                    ".rdata",
                    data + off,
                    data + end,
                    &format!("$str.{off}"),
                    SpanKind::Data,
                );
            }
            for (name, start, end) in [
                ("$headers.pad", headers_end, text),
                ("$text.pad", text + self.code.len(), rdata),
                (
                    "$imports.pad",
                    rdata + imports_end,
                    data - export_dir.1 as usize,
                ),
                ("$rdata.pad", rdata + rdata_buf.len(), out.len()),
            ] {
                if start < end {
                    plan.span("padding", start, end, name, SpanKind::Padding);
                }
            }
            live::publish(plan);
        }
        Ok(out)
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

    fn emit_enter(&mut self, target: CallTarget, locals: u32, saved: &[Reg]) -> StackFrame {
        self.targets.insert(target, self.code.len());
        let frame = StackFrame::new(saved.to_vec(), locals).expect("fixed runtime frame");
        self.emit_prologue(&frame);
        frame
    }

    fn emit_prologue(&mut self, frame: &StackFrame) {
        for &reg in &frame.saved {
            self.emit_push_reg(reg);
        }
        if frame.local_bytes() != 0 {
            self.emit_alloc_stack(frame.local_bytes());
        }
    }

    fn emit_epilogue(&mut self, frame: &StackFrame) {
        if frame.local_bytes() != 0 {
            self.emit_add_rsp_imm(frame.local_bytes());
        }
        for &reg in frame.saved.iter().rev() {
            self.emit_pop_reg(reg);
        }
        self.emit(&[0xc3]);
    }

    fn emit_sub_rsp_imm(&mut self, bytes: u32) {
        if bytes <= 127 {
            self.emit(&[0x48, 0x83, 0xec, bytes as u8]);
        } else {
            self.emit(&[0x48, 0x81, 0xec]);
            self.emit_u32(bytes);
        }
    }

    fn emit_add_rsp_imm(&mut self, bytes: u32) {
        if bytes <= 127 {
            self.emit(&[0x48, 0x83, 0xc4, bytes as u8]);
        } else {
            self.emit(&[0x48, 0x81, 0xc4]);
            self.emit_u32(bytes);
        }
    }

    fn emit_alloc_stack(&mut self, bytes: u32) {
        if bytes <= PAGE_SIZE {
            self.emit_sub_rsp_imm(bytes);
            if bytes == PAGE_SIZE {
                self.emit(&[0x85, 0x04, 0x24]);
            }
            return;
        }
        self.emit(&[0xb8]);
        self.emit_u32(bytes);
        let top = self.code.len();
        self.emit_sub_rsp_imm(PAGE_SIZE);
        self.emit(&[0x85, 0x04, 0x24]);
        self.emit(&[0x2d]);
        self.emit_u32(PAGE_SIZE);
        self.emit(&[0x3d]);
        self.emit_u32(PAGE_SIZE);
        let back = (top as isize - (self.code.len() + 2) as isize) as i8;
        self.emit(&[0x77, back as u8]);
        self.emit(&[0x48, 0x29, 0xc4, 0x85, 0x04, 0x24]);
    }

    fn emit_iat_call(&mut self, sym: &'static str) {
        self.emit_import_call(KERNEL32, sym);
    }

    fn emit_import_call(&mut self, dll: &'static str, sym: &str) {
        self.emit(&[0xff, 0x15]);
        let pos = self.code.len();
        self.emit_i32(0);
        self.iat_fixups.push((pos, dll, sym.to_string()));
    }

    fn emit_call_target(&mut self, target: CallTarget) {
        self.emit(&[0xe8]);
        let pos = self.code.len();
        self.emit_i32(0);
        self.call_fixups.push((pos, target));
    }

    fn emit_lea_str(&mut self, dst: Reg, rodata_off: usize) {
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

    fn emit_reg_op(&mut self, wide: bool, op: &[u8], reg: Reg, rm: Reg) {
        self.emit(&[rex(wide, reg.ext, false, rm.ext)]);
        self.emit(op);
        self.emit(&[0xc0 | (reg.code << 3) | rm.code]);
    }

    fn emit_mov_reg_reg(&mut self, dst: Reg, src: Reg) {
        if dst != src {
            self.emit_reg_op(true, &[0x89], src, dst);
        }
    }

    fn emit_operand(&mut self, loc: Location, scratch: Reg, layout: &FnLayout) -> Reg {
        if let Location::Reg(id) = loc {
            return Reg::gpr(id);
        }
        self.emit_load_location(scratch, loc, layout);
        scratch
    }

    fn emit_input(&mut self, val: ValueId, scratch: Reg, layout: &FnLayout) -> Result<Reg, String> {
        Ok(self.emit_operand(layout.location(val)?, scratch, layout))
    }

    fn emit_load_location(&mut self, dst: Reg, src: Location, layout: &FnLayout) {
        match src {
            Location::Reg(id) => self.emit_mov_reg_reg(dst, Reg::gpr(id)),
            Location::Stack(slot) => {
                self.emit_load_reg_disp(dst, RSP, layout.spill_disp(slot), MemWidth::I64);
            }
            Location::Immediate(val) => self.emit_mov_reg_imm64(dst, val),
            Location::FReg(_) => unreachable!("empty PE64 FPR pool"),
        }
    }

    fn emit_store_location(&mut self, dst: Location, src: Reg, layout: &FnLayout) {
        match dst {
            Location::Reg(id) => self.emit_mov_reg_reg(Reg::gpr(id), src),
            Location::Stack(slot) => {
                self.emit_store_reg_disp(RSP, layout.spill_disp(slot), src, MemWidth::I64);
            }
            _ => unreachable!("non-writable PE64 location"),
        }
    }

    fn emit_load_val(&mut self, dst: Reg, val: ValueId, layout: &FnLayout) -> Result<(), String> {
        self.emit_load_location(dst, layout.location(val)?, layout);
        Ok(())
    }

    fn emit_store_val(&mut self, val: ValueId, src: Reg, layout: &FnLayout) -> Result<(), String> {
        self.emit_store_location(layout.location(val)?, src, layout);
        Ok(())
    }

    fn emit_mem_operand(&mut self, reg: Reg, base: Reg, disp: i32) {
        let mode = if disp == 0 && base.code != 5 {
            0
        } else if i8::try_from(disp).is_ok() {
            0x40
        } else {
            0x80
        };
        self.emit(&[mode | (reg.code << 3) | base.code]);
        if base.code == 4 {
            self.emit(&[0x24]);
        }
        match mode {
            0 => {}
            0x40 => self.emit(&[disp as u8]),
            _ => self.emit_i32(disp),
        }
    }

    fn emit_lea_disp(&mut self, dst: Reg, base: Reg, disp: i32) {
        self.emit(&[rex(true, dst.ext, false, base.ext), 0x8d]);
        self.emit_mem_operand(dst, base, disp);
    }

    fn emit_load_reg_disp(&mut self, dst: Reg, base: Reg, disp: i32, width: MemWidth) {
        let (wide, opcode): (bool, &[u8]) = match width {
            MemWidth::I8 => (true, &[0x0f, 0xbe]),
            MemWidth::U8 => (true, &[0x0f, 0xb6]),
            MemWidth::I16 => (true, &[0x0f, 0xbf]),
            MemWidth::U16 => (true, &[0x0f, 0xb7]),
            MemWidth::I32 => (true, &[0x63]),
            MemWidth::U32 | MemWidth::F32 => (false, &[0x8b]),
            MemWidth::I64 | MemWidth::U64 | MemWidth::F64 => (true, &[0x8b]),
        };
        self.emit(&[rex(wide, dst.ext, false, base.ext)]);
        self.emit(opcode);
        self.emit_mem_operand(dst, base, disp);
    }

    fn emit_store_reg_disp(&mut self, base: Reg, disp: i32, src: Reg, width: MemWidth) {
        let size = width.bytes();
        if size == 2 {
            self.emit(&[0x66]);
        }
        self.emit(&[
            rex(size == 8, src.ext, false, base.ext),
            if size == 1 { 0x88 } else { 0x89 },
        ]);
        self.emit_mem_operand(src, base, disp);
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

    fn patch_rel32(&mut self, patch_pos: usize, target_off: usize) -> Result<(), String> {
        let rel = i32::try_from(target_off as isize - (patch_pos + 4) as isize)
            .map_err(|_| "codegen (pe64): branch displacement out of range".to_string())?;
        self.code[patch_pos..patch_pos + 4].copy_from_slice(&rel.to_le_bytes());
        Ok(())
    }

    fn patch_rel32_unchecked(&mut self, patch_pos: usize, target_off: usize) {
        let rel = (target_off as isize - (patch_pos + 4) as isize) as i32;
        self.code[patch_pos..patch_pos + 4].copy_from_slice(&rel.to_le_bytes());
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
    out.extend_from_slice(&0u32.to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes());
    out.extend_from_slice(&0u16.to_le_bytes());
    out.extend_from_slice(&0u16.to_le_bytes());
    out.extend_from_slice(&characteristics.to_le_bytes());
}

#[cfg(test)]
#[path = "../tests/support/objdump.rs"]
mod objdump;

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeSet;
    use std::process::Command;
    use std::sync::atomic::{AtomicU64, Ordering};
    use word_ir::{BasicBlock, BlockId, ConstEnv, IrType, TypeLayouts};
    use word_ir::{IrBinOp, IrExtern, IrUnOp};
    use word_parse::lexer::tokenize;
    use word_parse::parser::Parser;

    static PE_TEST_COUNTER: AtomicU64 = AtomicU64::new(0);

    fn image_path() -> std::path::PathBuf {
        let id = PE_TEST_COUNTER.fetch_add(1, Ordering::Relaxed);
        std::env::temp_dir().join(format!("word_pe64_{}_{id}.exe", std::process::id()))
    }

    fn write_image(prog: &Program, expected: &[u8]) -> std::path::PathBuf {
        let path = image_path();
        compile_to_pe64(prog, path.to_str().unwrap()).expect("compile_to_pe64 failed");
        assert_eq!(fs::read(&path).unwrap(), expected);
        #[cfg(unix)]
        {
            let out = Command::new("file").arg(&path).output().expect("file");
            let text = String::from_utf8_lossy(&out.stdout);
            assert!(out.status.success(), "{text}");
            for needle in ["PE32+ executable", "(console)", "x86-64", "MS Windows"] {
                assert!(text.contains(needle), "{text}");
            }
        }
        path
    }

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

    fn parse_pe_imports(pe: &[u8]) -> Vec<(String, Vec<String>)> {
        let pe_off = read_u32(pe, 0x3C) as usize;
        let opt_off = pe_off + 24;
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
            let mut thunk_off = rva_to_file_offset(pe, orig_first_thunk).expect("valid ILT RVA");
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

        assert!(
            pe1.len() <= 1536,
            "minimal ret 42 .exe must be <= 1,536 bytes, got {}",
            pe1.len()
        );
        assert_eq!(pe1.len(), 1536);

        assert_eq!(sha256(&pe1), sha256(&pe2));

        assert_eq!(&pe1[0..2], b"MZ");
        let e_lfanew = read_u32(&pe1, 0x3C);
        assert_eq!(e_lfanew, 0x40);
        assert_eq!(&pe1[0x40..0x44], b"PE\0\0");

        assert_eq!(read_u16(&pe1, 0x44), 0x8664);
        assert_eq!(read_u16(&pe1, 0x46), 2);
        assert_eq!(read_u32(&pe1, 0x48), 0);
        assert_eq!(read_u16(&pe1, 0x54), 0x00F0);
        assert_eq!(read_u16(&pe1, 0x56), 0x0022);

        let opt = 0x58;
        assert_eq!(read_u16(&pe1, opt), 0x020B);
        assert_eq!(read_u32(&pe1, opt + 16), 0x1000);
        assert_eq!(read_u32(&pe1, opt + 20), 0x1000);
        assert_eq!(read_u32(&pe1, opt + 32), 0x1000);
        assert_eq!(read_u32(&pe1, opt + 36), 0x0200);
        assert_eq!(read_u16(&pe1, opt + 40), 6);
        assert_eq!(read_u16(&pe1, opt + 48), 6);
        assert_eq!(read_u16(&pe1, opt + 68), 3);
        assert_eq!(read_u16(&pe1, opt + 70), 0x8160);
        assert_eq!(read_u32(&pe1, opt + 108), 16);

        let imp_rva = read_u32(&pe1, opt + 112 + 8);
        let imp_sz = read_u32(&pe1, opt + 112 + 12);
        assert_ne!(imp_rva, 0);
        assert_eq!(imp_sz, 40);
        let iat_rva = read_u32(&pe1, opt + 112 + 12 * 8);
        let iat_sz = read_u32(&pe1, opt + 112 + 12 * 8 + 4);
        assert_eq!(iat_rva, 0x2000);
        assert_eq!(iat_sz, 16);

        let sec0 = opt + 240;
        assert_eq!(&pe1[sec0..sec0 + 8], b".text\0\0\0");
        let text_chars = read_u32(&pe1, sec0 + 36);
        assert_eq!(text_chars, 0x6000_0020);
        assert_eq!(
            text_chars & 0x8000_0000,
            0,
            ".text MUST NOT be writable (W^X)"
        );

        let sec1 = sec0 + 40;
        assert_eq!(&pe1[sec1..sec1 + 8], b".rdata\0\0");
        let rdata_chars = read_u32(&pe1, sec1 + 36);
        assert_eq!(rdata_chars, 0x4000_0040);
        assert_eq!(
            rdata_chars & 0x2000_0000,
            0,
            ".rdata MUST NOT be executable"
        );

        let imports = parse_pe_imports(&pe1);
        assert_eq!(
            imports,
            vec![("KERNEL32.dll".to_string(), vec!["ExitProcess".to_string()])]
        );

        let path = write_image(&prog, &pe1);
        #[cfg(windows)]
        assert_eq!(Command::new(&path).status().unwrap().code(), Some(42));
        fs::remove_file(path).unwrap();
    }

    #[test]
    fn sync_imports_are_conditional_and_wait_uses_space_above_shadow_store() {
        for (body, names) in [
            ("sync.wait(8, 0, 1);", vec!["RtlWaitOnAddress"]),
            ("sync.wake_one(8, 0);", vec!["RtlWakeAddressSingle"]),
            (
                "sync.wake_one(8, 0); sync.wait(8, 0, 1); sync.wake_one(8, 0);",
                vec!["RtlWaitOnAddress", "RtlWakeAddressSingle"],
            ),
        ] {
            let program = parse(&format!("fn main() -> i64 {{ {body} ret 0; }}"));
            let module = compile_to_ir(
                &program,
                LowerOptions {
                    keep_pub_exports: false,
                },
            )
            .unwrap();
            let pe = compile_ir_to_pe64_bytes(&module).unwrap();
            assert_eq!(compile_to_pe64_bytes(&program).unwrap(), pe);
            assert_eq!(
                parse_pe_imports(&pe),
                vec![
                    ("KERNEL32.dll".into(), vec!["ExitProcess".into()]),
                    (
                        "ntdll.dll".into(),
                        names.iter().map(|s| s.to_string()).collect()
                    ),
                ]
            );
            let layout = FnLayout::build(&module.functions[0]).unwrap();
            assert_eq!((layout.frame.size + 8) % 16, 0);
            if names.contains(&"RtlWaitOnAddress") {
                assert!(layout.spill_base >= 40);
                let setup = [
                    0x40, 0x89, 0x44, 0x24, 32, 0x48, 0x8d, 0x54, 0x24, 32, 0x41, 0xb8, 4, 0, 0, 0,
                    0x45, 0x31, 0xc9, 0xff, 0x15,
                ];
                assert!(pe.windows(setup.len()).any(|w| w == setup));
            } else {
                assert_eq!(layout.spill_base, 32);
            }
        }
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
                io.println("done");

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
        assert!(
            !imports[0].1.iter().any(|s| s == "QueryPerformanceCounter"),
            "QueryPerformanceCounter must only be imported when clock.now_ns is called"
        );

        let pe2 = compile_to_pe64_bytes(&prog).expect("second complex compile failed");
        assert_eq!(sha256(&pe), sha256(&pe2));

        let path = write_image(&prog, &pe);
        let obj_stdout = objdump::inspect(&path, "-p");
        fs::remove_file(path).unwrap();
        assert!(
            obj_stdout.contains("KERNEL32.dll"),
            "objdump missing KERNEL32.dll"
        );
        assert!(
            obj_stdout.contains("ExitProcess"),
            "objdump missing ExitProcess"
        );
        assert!(
            obj_stdout.contains("WriteFile"),
            "objdump missing WriteFile"
        );
        assert!(
            obj_stdout.contains("VirtualAlloc"),
            "objdump missing VirtualAlloc"
        );
        assert!(
            obj_stdout.contains("VirtualFree"),
            "objdump missing VirtualFree"
        );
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

        let os_prog = parse("fn main() -> i64 { ret os.argc(); }");
        let err = compile_to_pe64_bytes(&os_prog).unwrap_err();
        assert!(err.contains("os.argc"), "unexpected error: {}", err);

        let hw_out_prog = parse("fn main() -> i64 { hw.out(96, 1); ret 0; }");
        let err_hw_out = compile_to_pe64_bytes(&hw_out_prog).unwrap_err();
        assert!(
            err_hw_out.contains("hw.out"),
            "unexpected error: {}",
            err_hw_out
        );

        let forbidden_kinds = [
            (IntrinsicKind::OsArgc, "os.argc"),
            (IntrinsicKind::OsArgv, "os.argv"),
            (IntrinsicKind::OsExecSh, "os.exec_sh"),
            (IntrinsicKind::OsSyscall6, "os.syscall6"),
            (IntrinsicKind::HwOut, "hw.out"),
            (IntrinsicKind::HwIn, "hw.in"),
        ];
        for (kind, expected_name) in forbidden_kinds {
            let mut fn_index = BTreeMap::new();
            fn_index.insert("main".to_string(), FuncId(0));
            let module = IrModule {
                functions: vec![IrFunc {
                    id: FuncId(0),
                    name: "main".to_string(),
                    is_pub: true,
                    crate_name: "main".to_string(),
                    params: Vec::new(),
                    ret_ty: IrRetTy::Scalar(IrType::I64),
                    slots: Vec::new(),
                    blocks: vec![BasicBlock {
                        id: BlockId(0),
                        params: Vec::new(),
                        insts: Vec::new(),
                        term: Terminator::Return {
                            val: None,
                            len: None,
                        },
                    }],
                    value_types: Vec::new(),
                    leaf_const_ret: Some(0),
                    is_extern_c: false,
                    export_name: None,
                }],
                fn_index,
                entry: Some(FuncId(0)),
                strings: Vec::new(),
                layouts: TypeLayouts::default(),
                consts: ConstEnv::default(),
                used_intrinsics: BTreeSet::from([kind]),
                externs: Vec::new(),
            };
            let err = CodegenPe64::compile_module(&module).unwrap_err();
            assert!(
                err.contains(expected_name),
                "expected '{}' in error for {:?}, got: {}",
                expected_name,
                kind,
                err
            );
        }

        let no_main = parse("fn helper() -> i64 { ret 1; }");
        let err3 = compile_to_pe64_bytes(&no_main).unwrap_err();
        assert!(err3.contains("main"), "unexpected error: {}", err3);
    }

    #[test]
    fn test_sat_sub_preserves_rflags_and_alloc_only_omits_virtual_free() {
        let sat_src = r#"
            extern "C" fn f(x: i64, y: i64) -> i64 {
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
        let text = &sat_pe[0x200..0x400];

        let expected_sat_sub = [
            0x48u8, 0x29, 0xc8, 0xb9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x0f, 0x4c, 0xc1,
        ];
        let forbidden_xor_ecx = [0x48u8, 0x29, 0xc8, 0x31, 0xc9];
        let forbidden_xor_eax = [0x48u8, 0x29, 0xc1, 0x31, 0xc0];

        assert!(
            text.windows(expected_sat_sub.len())
                .any(|w| w == expected_sat_sub),
            "pe64 sat_sub must emit `sub rax, rcx; mov ecx, 0; cmovl rax, rcx`"
        );
        assert!(
            !text
                .windows(forbidden_xor_ecx.len())
                .any(|w| w == forbidden_xor_ecx),
            "pe64 sat_sub must NOT emit `xor ecx, ecx` (clobbers RFLAGS!)"
        );
        assert!(
            !text
                .windows(forbidden_xor_eax.len())
                .any(|w| w == forbidden_xor_eax),
            "pe64 sat_sub must NOT emit `xor eax, eax` (clobbers RFLAGS!)"
        );

        let alloc_only_prog =
            parse("fn main() -> i64 { let p: i64 = mem.alloc(4096); ret p & 1; }");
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

    #[test]
    fn test_ir_parallel_block_param_swap_unreachable_and_all_binops() {
        let mut fn_index = BTreeMap::new();
        fn_index.insert("main".to_string(), FuncId(0));

        let func = IrFunc {
            id: FuncId(0),
            name: "main".to_string(),
            is_pub: true,
            crate_name: "main".to_string(),
            params: Vec::new(),
            ret_ty: IrRetTy::Scalar(IrType::I64),
            slots: Vec::new(),
            value_types: vec![
                IrType::I64,
                IrType::I64,
                IrType::I64,
                IrType::I64,
                IrType::I64,
                IrType::Bool,
                IrType::I64,
            ],
            leaf_const_ret: None,
            is_extern_c: false,
            export_name: None,
            blocks: vec![
                BasicBlock {
                    id: BlockId(0),
                    params: Vec::new(),
                    insts: vec![
                        Inst::ConstInt {
                            dst: ValueId(0),
                            val: 10,
                            ty: IrType::I64,
                        },
                        Inst::ConstInt {
                            dst: ValueId(1),
                            val: 32,
                            ty: IrType::I64,
                        },
                    ],
                    term: Terminator::Jump {
                        target: BlockId(1),
                        args: vec![ValueId(0), ValueId(1)],
                    },
                },
                BasicBlock {
                    id: BlockId(1),
                    params: vec![(ValueId(2), IrType::I64), (ValueId(3), IrType::I64)],
                    insts: vec![
                        Inst::BinOp {
                            dst: ValueId(4),
                            op: IrBinOp::Min,
                            lhs: ValueId(2),
                            rhs: ValueId(3),
                        },
                        Inst::BinOp {
                            dst: ValueId(5),
                            op: IrBinOp::Lt,
                            lhs: ValueId(2),
                            rhs: ValueId(3),
                        },
                    ],
                    term: Terminator::Branch {
                        cond: ValueId(5),
                        then_bb: BlockId(1),
                        then_args: vec![ValueId(3), ValueId(2)],
                        else_bb: BlockId(2),
                        else_args: vec![ValueId(4)],
                    },
                },
                BasicBlock {
                    id: BlockId(2),
                    params: vec![(ValueId(6), IrType::I64)],
                    insts: Vec::new(),
                    term: Terminator::Return {
                        val: Some(ValueId(6)),
                        len: None,
                    },
                },
                BasicBlock {
                    id: BlockId(3),
                    params: Vec::new(),
                    insts: Vec::new(),
                    term: Terminator::Unreachable,
                },
            ],
        };

        let module = IrModule {
            functions: vec![func],
            fn_index,
            entry: Some(FuncId(0)),
            strings: Vec::new(),
            layouts: TypeLayouts::default(),
            consts: ConstEnv::default(),
            used_intrinsics: BTreeSet::new(),
            externs: Vec::new(),
        };

        let pe = CodegenPe64::compile_module(&module).expect("IR module compile failed");
        assert_eq!(&pe[0..2], b"MZ");
        let text = &pe[0x200..0x400];
        assert!(
            text.windows(2).any(|w| w == [0x0f, 0x0b]),
            "Terminator::Unreachable must emit ud2 (0f 0b)"
        );
    }

    #[test]
    fn test_all_ir_insts_win64_abi_and_objdump_disassembly() {
        use word_ir::{SlotId, StackSlot, StrId};

        let all_ops = [
            IrBinOp::Add,
            IrBinOp::Sub,
            IrBinOp::Mul,
            IrBinOp::Div,
            IrBinOp::Mod,
            IrBinOp::BitAnd,
            IrBinOp::BitOr,
            IrBinOp::BitXor,
            IrBinOp::Shl,
            IrBinOp::Shr,
            IrBinOp::Eq,
            IrBinOp::Ne,
            IrBinOp::Lt,
            IrBinOp::Le,
            IrBinOp::Gt,
            IrBinOp::Ge,
            IrBinOp::Min,
            IrBinOp::Max,
            IrBinOp::SatSub,
            IrBinOp::WrappingAdd,
            IrBinOp::WrappingSub,
            IrBinOp::WrappingMul,
        ];

        let mut value_types = vec![IrType::I64, IrType::I64];
        let mut insts = vec![
            Inst::ConstInt {
                dst: ValueId(0),
                val: 100,
                ty: IrType::I64,
            },
            Inst::ConstInt {
                dst: ValueId(1),
                val: 7,
                ty: IrType::I64,
            },
        ];
        let mut acc = ValueId(0);
        for op in all_ops {
            let dst = ValueId(value_types.len() as u32);
            value_types.push(IrType::I64);
            insts.push(Inst::BinOp {
                dst,
                op,
                lhs: acc,
                rhs: ValueId(1),
            });
            acc = dst;
        }

        let neg_v = ValueId(value_types.len() as u32);
        value_types.push(IrType::I64);
        insts.push(Inst::UnOp {
            dst: neg_v,
            op: IrUnOp::Neg,
            val: acc,
        });

        let not_v = ValueId(value_types.len() as u32);
        value_types.push(IrType::Bool);
        insts.push(Inst::UnOp {
            dst: not_v,
            op: IrUnOp::Not,
            val: neg_v,
        });

        let u8_v = ValueId(value_types.len() as u32);
        value_types.push(IrType::U8);
        insts.push(Inst::MaskU8 {
            dst: u8_v,
            val: not_v,
        });

        let str_v = ValueId(value_types.len() as u32);
        value_types.push(IrType::Ptr);
        insts.push(Inst::StrPtr {
            dst: str_v,
            str_id: StrId(0),
        });

        let s0_addr = ValueId(value_types.len() as u32);
        value_types.push(IrType::Ptr);
        insts.push(Inst::SlotAddr {
            dst: s0_addr,
            slot: SlotId(0),
        });
        let s1_addr = ValueId(value_types.len() as u32);
        value_types.push(IrType::Ptr);
        insts.push(Inst::SlotAddr {
            dst: s1_addr,
            slot: SlotId(1),
        });

        insts.push(Inst::Store {
            addr: s0_addr,
            offset: 0,
            val: u8_v,
            width: MemWidth::U8,
        });
        insts.push(Inst::Store {
            addr: s0_addr,
            offset: 8,
            val: acc,
            width: MemWidth::I64,
        });
        let ld_u8 = ValueId(value_types.len() as u32);
        value_types.push(IrType::U8);
        insts.push(Inst::Load {
            dst: ld_u8,
            addr: s0_addr,
            offset: 0,
            width: MemWidth::U8,
        });
        let ld_i64 = ValueId(value_types.len() as u32);
        value_types.push(IrType::I64);
        insts.push(Inst::Load {
            dst: ld_i64,
            addr: s0_addr,
            offset: 8,
            width: MemWidth::I64,
        });

        for sz in [1, 8, 16, 37] {
            insts.push(Inst::MemCopy {
                dst: s1_addr,
                src: s0_addr,
                size: sz,
            });
            insts.push(Inst::MemZero {
                dst: s1_addr,
                size: sz,
            });
        }

        let sret_call_slot = ValueId(value_types.len() as u32);
        value_types.push(IrType::Ptr);
        insts.push(Inst::SlotAddr {
            dst: sret_call_slot,
            slot: SlotId(2),
        });
        insts.push(Inst::Call {
            dst: None,
            dst_len: None,
            callee: FuncId(1),
            args: vec![ValueId(0), ValueId(1), ld_u8, ld_i64, ValueId(0)],
            sret: Some(sret_call_slot),
        });

        let sl_ptr = ValueId(value_types.len() as u32);
        value_types.push(IrType::Ptr);
        let sl_len = ValueId(value_types.len() as u32);
        value_types.push(IrType::I64);
        insts.push(Inst::Call {
            dst: Some(sl_ptr),
            dst_len: Some(sl_len),
            callee: FuncId(2),
            args: vec![str_v, ValueId(1)],
            sret: None,
        });

        let io1 = ValueId(value_types.len() as u32);
        value_types.push(IrType::I64);
        insts.push(Inst::Intrinsic {
            dst: Some(io1),
            dst_len: None,
            kind: IntrinsicKind::IoWriteStr,
            args: vec![sl_ptr, sl_len],
        });
        let io2 = ValueId(value_types.len() as u32);
        value_types.push(IrType::I64);
        insts.push(Inst::Intrinsic {
            dst: Some(io2),
            dst_len: None,
            kind: IntrinsicKind::IoWrite,
            args: vec![io1],
        });
        let io3 = ValueId(value_types.len() as u32);
        value_types.push(IrType::I64);
        insts.push(Inst::Intrinsic {
            dst: Some(io3),
            dst_len: None,
            kind: IntrinsicKind::IoPrintln,
            args: vec![sl_ptr, sl_len],
        });
        let io4 = ValueId(value_types.len() as u32);
        value_types.push(IrType::I64);
        insts.push(Inst::Intrinsic {
            dst: Some(io4),
            dst_len: None,
            kind: IntrinsicKind::IoPrintI64,
            args: vec![io3],
        });
        let clk = ValueId(value_types.len() as u32);
        value_types.push(IrType::I64);
        insts.push(Inst::Intrinsic {
            dst: Some(clk),
            dst_len: None,
            kind: IntrinsicKind::ClockNowNs,
            args: Vec::new(),
        });
        let mem_p = ValueId(value_types.len() as u32);
        value_types.push(IrType::Ptr);
        insts.push(Inst::Intrinsic {
            dst: Some(mem_p),
            dst_len: None,
            kind: IntrinsicKind::MemAlloc,
            args: vec![ValueId(0)],
        });
        insts.push(Inst::Intrinsic {
            dst: None,
            dst_len: None,
            kind: IntrinsicKind::MemFree,
            args: vec![mem_p, ValueId(0)],
        });

        let main_fn = IrFunc {
            id: FuncId(0),
            name: "main".to_string(),
            is_pub: true,
            crate_name: "main".to_string(),
            params: Vec::new(),
            ret_ty: IrRetTy::Scalar(IrType::I64),
            slots: vec![
                StackSlot {
                    id: SlotId(0),
                    size: 40,
                    align: 8,
                },
                StackSlot {
                    id: SlotId(1),
                    size: 40,
                    align: 8,
                },
                StackSlot {
                    id: SlotId(2),
                    size: 16,
                    align: 8,
                },
            ],
            blocks: vec![BasicBlock {
                id: BlockId(0),
                params: Vec::new(),
                insts,
                term: Terminator::Return {
                    val: Some(clk),
                    len: None,
                },
            }],
            value_types,
            leaf_const_ret: None,
            is_extern_c: false,
            export_name: None,
        };

        let sret_callee = IrFunc {
            id: FuncId(1),
            name: "fill_sret".to_string(),
            is_pub: false,
            crate_name: "main".to_string(),
            params: vec![
                IrParam::Scalar {
                    name: "a".to_string(),
                    val: ValueId(0),
                    ty: IrType::I64,
                },
                IrParam::Scalar {
                    name: "b".to_string(),
                    val: ValueId(1),
                    ty: IrType::I64,
                },
                IrParam::Scalar {
                    name: "c".to_string(),
                    val: ValueId(2),
                    ty: IrType::I64,
                },
                IrParam::Scalar {
                    name: "d".to_string(),
                    val: ValueId(3),
                    ty: IrType::I64,
                },
                IrParam::Scalar {
                    name: "e".to_string(),
                    val: ValueId(4),
                    ty: IrType::I64,
                },
            ],
            ret_ty: IrRetTy::SRet(16),
            slots: Vec::new(),
            blocks: vec![BasicBlock {
                id: BlockId(0),
                params: Vec::new(),
                insts: vec![
                    Inst::SRetAddr { dst: ValueId(5) },
                    Inst::Store {
                        addr: ValueId(5),
                        offset: 0,
                        val: ValueId(4),
                        width: MemWidth::I64,
                    },
                ],
                term: Terminator::Return {
                    val: None,
                    len: None,
                },
            }],
            value_types: vec![
                IrType::I64,
                IrType::I64,
                IrType::I64,
                IrType::I64,
                IrType::I64,
                IrType::Ptr,
            ],
            leaf_const_ret: None,
            is_extern_c: false,
            export_name: None,
        };

        let slice_callee = IrFunc {
            id: FuncId(2),
            name: "id_slice".to_string(),
            is_pub: false,
            crate_name: "main".to_string(),
            params: vec![IrParam::Slice {
                name: "s".to_string(),
                ptr: ValueId(0),
                len: ValueId(1),
            }],
            ret_ty: IrRetTy::Slice,
            slots: Vec::new(),
            blocks: vec![BasicBlock {
                id: BlockId(0),
                params: Vec::new(),
                insts: Vec::new(),
                term: Terminator::Return {
                    val: Some(ValueId(0)),
                    len: Some(ValueId(1)),
                },
            }],
            value_types: vec![IrType::Ptr, IrType::I64],
            leaf_const_ret: None,
            is_extern_c: false,
            export_name: None,
        };

        let mut fn_index = BTreeMap::new();
        fn_index.insert("main".to_string(), FuncId(0));
        fn_index.insert("fill_sret".to_string(), FuncId(1));
        fn_index.insert("id_slice".to_string(), FuncId(2));

        let module = IrModule {
            functions: vec![main_fn, sret_callee, slice_callee],
            fn_index,
            entry: Some(FuncId(0)),
            strings: vec!["hello".to_string()],
            layouts: TypeLayouts::default(),
            consts: ConstEnv::default(),
            used_intrinsics: BTreeSet::from([
                IntrinsicKind::IoWriteStr,
                IntrinsicKind::IoWrite,
                IntrinsicKind::IoPrintln,
                IntrinsicKind::IoPrintI64,
                IntrinsicKind::ClockNowNs,
                IntrinsicKind::MemAlloc,
                IntrinsicKind::MemFree,
            ]),
            externs: Vec::new(),
        };

        word_ir::verify_module(&module).expect("synthetic IR module must verify");
        let pe = CodegenPe64::compile_module(&module).expect("compile_module failed");

        let path = image_path();
        fs::write(&path, &pe).expect("write temp exe");
        let asm = objdump::inspect(&path, "-d");
        fs::remove_file(path).unwrap();
        assert!(
            !asm.contains("(bad)") && !asm.contains("<unknown>"),
            "objdump -d found invalid x86-64 opcode:\n{}",
            asm
        );
        assert!(asm.contains("cmovl"), "missing cmovl in disassembly");
        assert!(asm.contains("cmovg"), "missing cmovg in disassembly");
        assert!(asm.contains("idiv"), "missing idiv in disassembly");
        assert!(asm.contains("shr"), "missing shr in disassembly");
        assert!(asm.contains("shl"), "missing shl in disassembly");
    }

    fn one_block_module(value_types: Vec<IrType>, insts: Vec<Inst>) -> IrModule {
        let func = IrFunc {
            id: FuncId(0),
            name: "main".to_string(),
            is_pub: true,
            crate_name: "main".to_string(),
            params: Vec::new(),
            ret_ty: IrRetTy::Scalar(IrType::I64),
            slots: Vec::new(),
            blocks: vec![BasicBlock {
                id: BlockId(0),
                params: Vec::new(),
                insts,
                term: Terminator::Return {
                    val: None,
                    len: None,
                },
            }],
            value_types,
            leaf_const_ret: None,
            is_extern_c: false,
            export_name: None,
        };
        IrModule {
            functions: vec![func],
            fn_index: BTreeMap::from([("main".to_string(), FuncId(0))]),
            entry: Some(FuncId(0)),
            strings: Vec::new(),
            layouts: TypeLayouts::default(),
            consts: ConstEnv::default(),
            used_intrinsics: BTreeSet::new(),
            externs: Vec::new(),
        }
    }

    #[test]
    fn io_helpers_follow_ir_operand_count() {
        use IntrinsicKind::{IoPrintI64, IoPrintln, IoWrite};
        for (kind, n, direct) in [
            (IoWrite, 1, "$win.PrintI64"),
            (IoWrite, 2, "$win.WinWrite"),
            (IoWrite, 3, "$win.WinWrite"),
            (IoPrintI64, 2, "$win.PrintI64"),
            (IoPrintln, 1, "$win.PrintI64"),
            (IoPrintln, 2, "$win.WinWriteln"),
        ] {
            let mut module = one_block_module(
                vec![IrType::I64; 2],
                vec![
                    Inst::ConstInt {
                        dst: ValueId(0),
                        val: 1,
                        ty: IrType::I64,
                    },
                    Inst::Intrinsic {
                        dst: Some(ValueId(1)),
                        dst_len: None,
                        kind,
                        args: vec![ValueId(0); n],
                    },
                ],
            );
            module.used_intrinsics.insert(kind);
            module.functions[0].blocks[0].term = Terminator::Return {
                val: Some(ValueId(1)),
                len: None,
            };
            let (pe, plan) = live::capture(true, || compile_ir_to_pe64_bytes(&module).unwrap());
            assert_eq!(pe, compile_ir_to_pe64_bytes(&module).unwrap());
            let plan = plan.unwrap();
            let main = plan.spans.iter().find(|s| s.owner == "main").unwrap();
            assert_eq!(main.relocations.len(), 1);
            assert_eq!(main.relocations[0].target, direct);
            let emitted: BTreeSet<_> = plan
                .spans
                .iter()
                .filter(|s| s.kind == SpanKind::Helper)
                .map(|s| s.owner.clone())
                .collect();
            assert_eq!(emitted, [direct.to_owned(), "$win.WinWrite".into()].into());
            assert_eq!(plan.planned, emitted);
            assert_eq!(
                plan.imports,
                [
                    "KERNEL32.dll!ExitProcess",
                    "KERNEL32.dll!GetStdHandle",
                    "KERNEL32.dll!WriteFile"
                ]
                .map(String::from)
                .into()
            );
        }
    }

    #[test]
    fn register_alu_shift_and_compare_need_no_local_stack() {
        use ValueId as V;
        let mut module = one_block_module(
            vec![IrType::I64; 6],
            vec![
                Inst::ConstInt {
                    dst: V(2),
                    val: 3,
                    ty: IrType::I64,
                },
                Inst::BinOp {
                    dst: V(3),
                    op: IrBinOp::Add,
                    lhs: V(0),
                    rhs: V(1),
                },
                Inst::BinOp {
                    dst: V(4),
                    op: IrBinOp::Shl,
                    lhs: V(3),
                    rhs: V(2),
                },
                Inst::BinOp {
                    dst: V(5),
                    op: IrBinOp::Lt,
                    lhs: V(4),
                    rhs: V(1),
                },
            ],
        );
        let func = &mut module.functions[0];
        func.params = (0..2)
            .map(|id| IrParam::Scalar {
                name: format!("p{id}"),
                val: V(id),
                ty: IrType::I64,
            })
            .collect();
        func.value_types[5] = IrType::Bool;
        func.ret_ty = IrRetTy::Scalar(IrType::Bool);
        func.blocks[0].term = Terminator::Return {
            val: Some(V(5)),
            len: None,
        };
        word_ir::verify_module(&module).unwrap();

        let mut cg = CodegenPe64::new(&module);
        cg.compile_func(&module.functions[0]).unwrap();
        assert_eq!(
            cg.code,
            [
                0x53, 0x56, 0x57, 0x48, 0x89, 0xcb, 0x48, 0x89, 0xd6, 0x48, 0x89, 0xdf, 0x48, 0x01,
                0xf7, 0x48, 0x89, 0xfb, 0x48, 0xc1, 0xe3, 0x03, 0x48, 0x39, 0xf3, 0x40, 0x0f, 0x9c,
                0xc7, 0x40, 0x0f, 0xb6, 0xff, 0x48, 0x89, 0xf8, 0x5f, 0x5e, 0x5b, 0xc3,
            ]
        );
    }

    #[test]
    fn extended_bases_and_low_byte_registers_encode_rex_sib_and_displacement() {
        let mut cg = CodegenPe64::new(&one_block_module(vec![], vec![]));
        let r13 = Reg::gpr(13);
        cg.emit_store_reg_disp(R12, 0, RSI, MemWidth::U8);
        cg.emit_store_reg_disp(r13, 0, RDI, MemWidth::U8);
        cg.emit_load_reg_disp(r13, R12, -8, MemWidth::I64);
        cg.emit_load_reg_disp(R12, r13, 128, MemWidth::I32);
        cg.emit_canonical(RDI, RSI, IrType::U8);
        assert_eq!(
            cg.code,
            [
                0x41, 0x88, 0x34, 0x24, 0x41, 0x88, 0x7d, 0x00, 0x4d, 0x8b, 0x6c, 0x24, 0xf8, 0x4d,
                0x63, 0xa5, 0x80, 0x00, 0x00, 0x00, 0x40, 0x0f, 0xb6, 0xfe,
            ]
        );
    }

    #[test]
    fn win64_call_space_spills_and_page_probes() {
        use word_ir::{SlotId, StackSlot};
        for count in 0..=10 {
            let mut module = one_block_module(vec![IrType::I64; count], vec![]);
            let func = &mut module.functions[0];
            func.params = (0..count)
                .map(|id| IrParam::Scalar {
                    name: format!("p{id}"),
                    val: ValueId(id as u32),
                    ty: IrType::I64,
                })
                .collect();
            func.blocks[0].insts.push(Inst::Call {
                dst: None,
                dst_len: None,
                callee: func.id,
                args: (0..count as u32).map(ValueId).collect(),
                sret: None,
            });
            let layout = FnLayout::build(func).unwrap();
            assert_eq!(layout.frame.saved.len(), count.min(7));
            assert_eq!(layout.allocation.spills, count.saturating_sub(7));
            assert_eq!(layout.spill_base, 8 * count.max(4) as i32);
            let bytes = 8 * (count.max(4) + count) as u32;
            assert_eq!(layout.frame.size, (bytes + 8).next_multiple_of(16) - 8);
            assert_eq!(
                layout.incoming_disp(4).unwrap(),
                layout.frame.size as i32 + 40
            );
        }

        let mut module = one_block_module(
            vec![IrType::Ptr],
            vec![Inst::SlotAddr {
                dst: ValueId(0),
                slot: SlotId(0),
            }],
        );
        for pages in [1, 2, 3] {
            let size = PAGE_SIZE * pages;
            module.functions[0].slots = vec![StackSlot {
                id: SlotId(0),
                size: size as i32,
                align: 16,
            }];
            let mut cg = CodegenPe64::new(&module);
            cg.compile_func(&module.functions[0]).unwrap();
            assert!(cg
                .code
                .windows(10)
                .any(|w| w == [0x48, 0x81, 0xec, 0x00, 0x10, 0x00, 0x00, 0x85, 0x04, 0x24,]));
            if pages > 1 {
                assert!(cg
                    .code
                    .windows(6)
                    .any(|w| w == [0x48, 0x29, 0xc4, 0x85, 0x04, 0x24]));
            }
        }
    }

    fn rejected(module: &IrModule, needle: &str) {
        let err = CodegenPe64::compile_module(module).expect_err(needle);
        assert!(err.contains(needle), "{err}");
    }

    #[test]
    fn invalid_value_ids_are_rejected_before_allocation() {
        let mut module = one_block_module(vec![IrType::I64], vec![]);
        module.functions[0].blocks[0].term = Terminator::Return {
            val: Some(ValueId(9)),
            len: None,
        };
        let err = compile_ir_to_pe64_bytes(&module).unwrap_err();
        assert!(err.contains("v9"), "{err}");
    }

    #[test]
    fn test_operand_class_mismatches_fail_closed() {
        let binop = |op, ty| {
            one_block_module(
                vec![ty, ty, IrType::I64],
                vec![Inst::BinOp {
                    dst: ValueId(2),
                    op,
                    lhs: ValueId(0),
                    rhs: ValueId(1),
                }],
            )
        };
        rejected(&binop(IrBinOp::Add, IrType::F64), "BinOp Add");
        rejected(&binop(IrBinOp::FAdd, IrType::I64), "BinOp FAdd");
        let unop = |op, ty| {
            one_block_module(
                vec![ty, ty],
                vec![Inst::UnOp {
                    dst: ValueId(1),
                    op,
                    val: ValueId(0),
                }],
            )
        };
        rejected(&unop(IrUnOp::Neg, IrType::F32), "UnOp Neg");
        rejected(&unop(IrUnOp::FNeg, IrType::I64), "UnOp FNeg");
    }

    #[test]
    fn test_unresolved_or_mismatched_extern_fails_closed() {
        let call = |name: &str| {
            one_block_module(
                vec![IrType::I64],
                vec![Inst::ExternCall {
                    dst: Some(ValueId(0)),
                    name: name.to_string(),
                    args: Vec::new(),
                    arg_tys: Vec::new(),
                    ret_ty: IrType::I64,
                }],
            )
        };
        rejected(&call("ghost"), "unresolved extern symbol 'ghost'");
        rejected(&call(""), "unresolved extern symbol ''");
        let mut module = call("ghost");
        module.externs = vec![IrExtern {
            name: "ghost".to_string(),
            arg_tys: Vec::new(),
            ret_ty: IrType::I32,
        }];
        rejected(&module, "does not match its declaration");
    }

    #[test]
    fn test_invalid_exports_fail_closed() {
        let mut module = one_block_module(Vec::new(), Vec::new());
        module.functions[0].is_extern_c = true;
        rejected(&module, "has no export name");

        module.functions[0].export_name = Some("x".to_string());
        let mut twin = module.functions[0].clone();
        twin.id = FuncId(1);
        module.functions.push(twin);
        rejected(&module, "duplicate export symbol 'x'");

        module.functions.pop();
        module.functions[0].ret_ty = IrRetTy::Slice;
        rejected(&module, "must return a scalar or unit");
    }

    #[test]
    fn test_malformed_runtime_intrinsics_fail_closed() {
        let intrinsic = |kind, args: Vec<ValueId>, dst| {
            let mut module = one_block_module(
                vec![IrType::I64, IrType::I64],
                vec![Inst::Intrinsic {
                    dst,
                    dst_len: None,
                    kind,
                    args,
                }],
            );
            module.used_intrinsics = BTreeSet::from([kind]);
            module
        };
        for (kind, arity) in [
            (IntrinsicKind::Trap, 0),
            (IntrinsicKind::MemMove, 3),
            (IntrinsicKind::AtomicCas, 3),
            (IntrinsicKind::SyncWait, 2),
            (IntrinsicKind::SyncWakeOne, 1),
            (IntrinsicKind::FsOpen, 4),
            (IntrinsicKind::NetSend, 3),
            (IntrinsicKind::ThreadJoin, 1),
            (IntrinsicKind::OsExit, 1),
        ] {
            let wrong = vec![ValueId(0); arity + 1];
            rejected(
                &intrinsic(kind, wrong, None),
                &format!("expects {arity} args"),
            );
        }
        rejected(
            &intrinsic(IntrinsicKind::OsEnv, vec![ValueId(0); 2], Some(ValueId(1))),
            "OsEnv without a length result",
        );
        let dangling = one_block_module(
            vec![IrType::Ptr],
            vec![Inst::FuncAddr {
                dst: ValueId(0),
                func: FuncId(9),
            }],
        );
        rejected(&dangling, "unresolved call target");
    }
}
