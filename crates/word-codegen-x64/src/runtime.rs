use std::collections::BTreeSet;
use word_ir::{Inst, IntrinsicKind, IrModule, IrUnOp, ValueId};

use super::{Alu, CodegenX64, Encode, FrameLayout, Integer, Reg, PAGE_SIZE, R10, R8, RSI, RSP};

const GUARD_SIZE: u32 = 64 * 1024;
const STACK_SIZE: u32 = 8 * 1024 * 1024;
const THREAD_MAP_SIZE: u32 = GUARD_SIZE + STACK_SIZE;
const CONTROL_SIZE: u32 = 64;
const CLONE_THREAD_FLAGS: u32 =
    0x100 | 0x200 | 0x400 | 0x800 | 0x1_0000 | 0x4_0000 | 0x10_0000 | 0x20_0000;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Helper {
    PrintI64,
    PrintlnStr,
    OsCwd,
    FsRemoveFile,
    FsStat,
    FsReadDir,
    FsOpen,
    NetListen,
    NetConnect,
    ExecSh,
    ThreadSpawn,
    ThreadJoin,
    Env,
    Popcount,
}

impl Helper {
    pub(super) fn name(self) -> &'static str {
        match self {
            Self::PrintI64 => "__word_print_i64",
            Self::PrintlnStr => "__word_println_str",
            Self::OsCwd => "__word_os_cwd",
            Self::FsRemoveFile => "__word_fs_remove_file",
            Self::FsStat => "__word_fs_stat",
            Self::FsReadDir => "__word_fs_read_dir",
            Self::FsOpen => "__word_fs_open",
            Self::NetListen => "__word_net_tcp_listen",
            Self::NetConnect => "__word_net_tcp_connect",
            Self::ExecSh => "__word_os_exec_sh",
            Self::ThreadSpawn => "__word_thread_spawn",
            Self::ThreadJoin => "__word_thread_join",
            Self::Env => "__word_env",
            Self::Popcount => "$word.popcount",
        }
    }
}

#[derive(Default)]
pub(super) struct RuntimeNeeds {
    pub initial_stack: bool,
    pub helpers: BTreeSet<Helper>,
}

impl RuntimeNeeds {
    pub(super) fn scan(module: &IrModule) -> Self {
        use IntrinsicKind::*;
        let mut needs = Self::default();
        for inst in module
            .functions
            .iter()
            .filter(|f| f.leaf_const_ret.is_none())
            .flat_map(|f| &f.blocks)
            .flat_map(|b| &b.insts)
        {
            if let Inst::UnOp {
                op: IrUnOp::Popcount,
                ..
            } = inst
            {
                needs.helpers.insert(Helper::Popcount);
                continue;
            }
            let Inst::Intrinsic { kind, args, .. } = inst else {
                continue;
            };
            needs.initial_stack |= matches!(kind, OsArgc | OsArgv | OsEnvLen | OsEnv);
            needs.helpers.insert(match (kind, args.len()) {
                (IoPrintI64, 1 | 2) | (IoWrite | IoPrintln, 1) => Helper::PrintI64,
                (IoPrintln, 2) => Helper::PrintlnStr,
                (OsCwd, 2) => Helper::OsCwd,
                (FsRemoveFile, 2) => Helper::FsRemoveFile,
                (FsStat, 4) => Helper::FsStat,
                (FsReadDir, 4) => Helper::FsReadDir,
                (FsOpen, 4) => Helper::FsOpen,
                (NetTcpListen, 1) => Helper::NetListen,
                (NetTcpConnect, 2) => Helper::NetConnect,
                (OsExecSh, 2) => Helper::ExecSh,
                (ThreadSpawn, 2) => Helper::ThreadSpawn,
                (ThreadJoin, 1) => Helper::ThreadJoin,
                (OsEnvLen | OsEnv, 2) => Helper::Env,
                _ => continue,
            });
        }
        needs
    }
}

impl CodegenX64 {
    pub(super) fn load_args(
        &mut self,
        frame: &FrameLayout,
        kind: IntrinsicKind,
        args: &[ValueId],
        regs: &[Reg],
    ) -> Result<(), String> {
        if args.len() != regs.len() {
            return Err(format!(
                "codegen (x64): {:?} expects {} args, got {}",
                kind,
                regs.len(),
                args.len()
            ));
        }
        for (&arg, &reg) in args.iter().zip(regs) {
            self.emit_read(reg, frame.value(arg)?);
        }
        Ok(())
    }

    pub(super) fn emit_frame_alloc(&mut self, size: u32) {
        let mut rest = size;
        if size > PAGE_SIZE {
            self.emit(&[0xb8]);
            self.emit_u32(size / PAGE_SIZE);
            self.emit_alu(Alu::Sub, RSP, super::Operand::Imm(PAGE_SIZE as i32));
            self.emit(&[0x85, 0x04, 0x24, 0xff, 0xc8, 0x75, 0xf2]);
            rest = size % PAGE_SIZE;
        }
        if rest == 0 {
            return;
        }
        self.emit_alu(Alu::Sub, RSP, super::Operand::Imm(rest as i32));
    }

    pub(super) fn emit_nonzero_rsi(&mut self) {
        self.emit(&[0x48, 0x85, 0xf6, 0x75, 0x02, 0xff, 0xc6]);
    }

    pub(super) fn emit_trap_on_errno(&mut self) {
        self.emit(&[0x48, 0x3d, 0x01, 0xf0, 0xff, 0xff, 0x72, 0x02, 0x0f, 0x0b]);
    }

    pub(super) fn emit_mremap(&mut self) {
        for operands in [0xff, 0xf6, 0xd2] {
            self.emit(&[0x48, 0x85, operands, 0x7f, 0x02, 0x0f, 0x0b]);
        }
        self.emit(&[0x41, 0xba, 1, 0, 0, 0, 0xb8, 25, 0, 0, 0, 0x0f, 0x05]);
        self.emit_trap_on_errno();
        self.emit(&[0x48, 0x29, 0xf2]);
        let no_growth = self.emit_jcc_placeholder(0x8e);
        self.emit(&[0x49, 0x89, 0xc0, 0x48, 0x8d, 0x3c, 0x30]);
        self.emit(&[0xb9]);
        self.emit_u32(PAGE_SIZE);
        self.emit(&[0x48, 0x39, 0xd1, 0x48, 0x0f, 0x47, 0xca]);
        self.emit(&[0x31, 0xc0, 0xf3, 0xaa, 0x4c, 0x89, 0xc0]);
        self.patch_rel32_unchecked(no_growth, self.code.len());
    }

    pub(super) fn emit_runtime_thread_spawn(&mut self) {
        self.emit(&[0x57, 0x56, 0x31, 0xff, 0xbe]);
        self.emit_u32(THREAD_MAP_SIZE);
        self.emit(&[0xba, 3, 0, 0, 0, 0x41, 0xba, 0x22, 0x40, 0, 0]);
        self.emit(&[0x49, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff, 0x45, 0x31, 0xc9]);
        self.emit(&[0xb8, 9, 0, 0, 0, 0x0f, 0x05]);
        self.emit_trap_on_errno();

        self.emit(&[0x50, 0x48, 0x89, 0xc7, 0xbe]);
        self.emit_u32(GUARD_SIZE);
        self.emit(&[0x31, 0xd2, 0xb8, 10, 0, 0, 0, 0x0f, 0x05]);
        self.emit_trap_on_errno();

        self.emit(&[0x41, 0x59, 0x4d, 0x8d, 0x89]);
        self.emit_u32(THREAD_MAP_SIZE - CONTROL_SIZE);
        self.emit(&[0x5e, 0x5f, 0x49, 0x89, 0x79, 0x10, 0x49, 0x89, 0x71, 0x18]);

        self.emit(&[0xbf]);
        self.emit_u32(CLONE_THREAD_FLAGS);
        self.emit(&[
            0x4c, 0x89, 0xce, 0x4c, 0x89, 0xca, 0x4d, 0x89, 0xca, 0x45, 0x31, 0xc0,
        ]);
        self.emit(&[0xb8, 56, 0, 0, 0, 0x0f, 0x05]);
        self.emit_trap_on_errno();
        self.emit(&[0x48, 0x85, 0xc0]);
        let jz_child = self.emit_jz_placeholder();
        self.emit(&[0x4c, 0x89, 0xc8, 0xc3]);

        let child = self.code.len();
        self.patch_rel32_unchecked(jz_child, child);
        self.emit(&[0x31, 0xed, 0x41, 0x51, 0x41, 0x51]);
        self.emit(&[0x49, 0x8b, 0x79, 0x18, 0x41, 0xff, 0x51, 0x10]);
        self.emit(&[0x59, 0x48, 0x89, 0x41, 0x08]);
        self.emit(&[0x31, 0xff, 0xb8, 60, 0, 0, 0, 0x0f, 0x05, 0x0f, 0x0b]);
    }

    pub(super) fn emit_futex(&mut self, op: i64) {
        self.emit_mov_reg_imm64(RSI, op);
        self.emit_mov_reg_imm64(R10, 0);
        self.emit(&[0xb8, 202, 0, 0, 0, 0x0f, 0x05]);
    }

    pub(super) fn emit_runtime_thread_join(&mut self) {
        let wait = self.code.len();
        self.emit(&[0x8b, 0x07, 0x85, 0xc0]);
        let jz_done = self.emit_jz_placeholder();
        self.emit(&[0x89, 0xc2]);
        self.emit_futex(0);
        let jmp_wait = self.emit_jmp_placeholder();
        self.patch_rel32_unchecked(jmp_wait, wait);

        let done = self.code.len();
        self.patch_rel32_unchecked(jz_done, done);
        self.emit(&[0x48, 0x8b, 0x47, 0x08, 0x50, 0x48, 0x8d, 0xbf]);
        self.emit_u32(CONTROL_SIZE.wrapping_sub(THREAD_MAP_SIZE));
        self.emit(&[0xbe]);
        self.emit_u32(THREAD_MAP_SIZE);
        self.emit(&[0xb8, 11, 0, 0, 0, 0x0f, 0x05]);
        self.emit_trap_on_errno();
        self.emit(&[0x58, 0xc3]);
    }

    pub(super) fn emit_runtime_env(&mut self) {
        let pos = self.emit_lea_rip(R8);
        self.bss_fixups.push(pos);
        self.emit(&[
            0x4d, 0x8b, 0x00, 0x49, 0x8b, 0x00, 0x4d, 0x8d, 0x44, 0xc0, 0x10,
        ]);
        self.emit(&[0x48, 0x85, 0xf6]);
        let jle_empty = self.emit_jcc_placeholder(0x8e);

        let next = self.code.len();
        self.emit(&[0x4d, 0x8b, 0x08, 0x4d, 0x85, 0xc9]);
        let jz_end = self.emit_jz_placeholder();
        self.emit(&[0x49, 0x83, 0xc0, 0x08, 0x31, 0xc9]);

        let compare = self.code.len();
        self.emit(&[0x48, 0x39, 0xf1]);
        let jae_key_done = self.emit_jcc_placeholder(0x83);
        self.emit(&[0x8a, 0x04, 0x0f, 0x3c, b'=']);
        let je_bad_key = self.emit_jz_placeholder();
        self.emit(&[0x41, 0x80, 0x3c, 0x09, 0x00]);
        let je_short = self.emit_jz_placeholder();
        self.patch_rel32_unchecked(je_short, next);
        self.emit(&[0x41, 0x38, 0x04, 0x09]);
        let jne_differs = self.emit_jnz_placeholder();
        self.patch_rel32_unchecked(jne_differs, next);
        self.emit(&[0x48, 0xff, 0xc1]);
        let jmp_compare = self.emit_jmp_placeholder();
        self.patch_rel32_unchecked(jmp_compare, compare);

        let key_done = self.code.len();
        self.patch_rel32_unchecked(jae_key_done, key_done);
        self.emit(&[0x41, 0x80, 0x3c, 0x09, b'=']);
        let jne_longer = self.emit_jnz_placeholder();
        self.patch_rel32_unchecked(jne_longer, next);
        self.emit(&[0x49, 0x8d, 0x44, 0x09, 0x01, 0x31, 0xd2]);
        let measure = self.code.len();
        self.emit(&[0x80, 0x3c, 0x10, 0x00]);
        let je_measured = self.emit_jz_placeholder();
        self.emit(&[0x48, 0xff, 0xc2]);
        let jmp_measure = self.emit_jmp_placeholder();
        self.patch_rel32_unchecked(jmp_measure, measure);

        let missing = self.code.len();
        self.patch_rel32_unchecked(jle_empty, missing);
        self.patch_rel32_unchecked(jz_end, missing);
        self.patch_rel32_unchecked(je_bad_key, missing);
        self.emit(&[0x31, 0xc0, 0x48, 0xc7, 0xc2, 0xff, 0xff, 0xff, 0xff]);

        let done = self.code.len();
        self.patch_rel32_unchecked(je_measured, done);
        self.emit(&[0xc3]);
    }
}
