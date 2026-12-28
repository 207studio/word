use crate::*;

pub(crate) const EINTR: u32 = 4;
pub(crate) const MAX_THREAD_FRAME: u32 = 0xF_0000;
pub(crate) const THREAD_GUARD: u64 = 1 << 20;
pub(crate) const THREAD_STACK: u64 = 8 << 20;
pub(crate) const ENV_KEY_MAX: u32 = 255;

pub(crate) fn enc_ldar(rt: u32, rn: u32) -> u32 {
    0xC8DF_FC00 | ((rn & 31) << 5) | (rt & 31)
}

pub(crate) fn enc_ldar_w(rt: u32, rn: u32) -> u32 {
    0x88DF_FC00 | ((rn & 31) << 5) | (rt & 31)
}

pub(crate) fn enc_stlr(rt: u32, rn: u32) -> u32 {
    0xC89F_FC00 | ((rn & 31) << 5) | (rt & 31)
}

pub(crate) fn enc_ldaxr(rt: u32, rn: u32) -> u32 {
    0xC85F_FC00 | ((rn & 31) << 5) | (rt & 31)
}

pub(crate) fn enc_stlxr(rs: u32, rt: u32, rn: u32) -> u32 {
    0xC800_FC00 | ((rs & 31) << 16) | ((rn & 31) << 5) | (rt & 31)
}

pub(crate) fn enc_blr(rn: u32) -> u32 {
    0xD63F_0000 | ((rn & 31) << 5)
}

pub(crate) fn enc_cbz_w(rt: u32, imm19: i32) -> u32 {
    0x3400_0000 | (((imm19 as u32) & 0x7FFFF) << 5) | (rt & 31)
}

pub(crate) fn enc_cbnz_w(rt: u32, imm19: i32) -> u32 {
    0x3500_0000 | (((imm19 as u32) & 0x7FFFF) << 5) | (rt & 31)
}

pub(crate) fn enc_sxtw(rd: u32, rn: u32) -> u32 {
    0x9340_7C00 | ((rn & 31) << 5) | (rd & 31)
}

pub(crate) fn enc_add_sxtw(rd: u32, rn: u32, rm: u32) -> u32 {
    0x8B20_C000 | ((rm & 31) << 16) | ((rn & 31) << 5) | (rd & 31)
}

pub(crate) fn enc_ldrsw(rt: u32, rn: u32) -> u32 {
    0xB980_0000 | ((rn & 31) << 5) | (rt & 31)
}

pub(crate) fn intrinsic_arity(kind: IntrinsicKind) -> (usize, usize) {
    use IntrinsicKind as K;
    match kind {
        K::IoState | K::ClockNowNs | K::OsArgc | K::Trap => (0, 0),
        K::IoWrite => (1, 3),
        K::IoPrintI64 | K::IoPrintln => (1, 2),
        K::IoIsTty
        | K::TimeSleepMs
        | K::MemTryAlloc
        | K::MemAlloc
        | K::OsArgv
        | K::FsClose
        | K::NetTcpListen
        | K::NetTcpAccept
        | K::NetClose
        | K::HwIn
        | K::AtomicLoad
        | K::SyncWakeOne
        | K::ThreadJoin
        | K::OsExit => (1, 1),
        K::OsCwd
        | K::NetSetReadTimeout
        | K::NetSetWriteTimeout
        | K::NetPollReadable
        | K::FsRemoveFile
        | K::IoWriteStr
        | K::IoWriteFloat
        | K::MemFree
        | K::OsExecSh
        | K::NetTcpConnect
        | K::HwOut
        | K::AtomicStore
        | K::AtomicFetchAdd
        | K::SyncWait
        | K::ThreadSpawn
        | K::OsEnvLen
        | K::OsEnv => (2, 2),
        K::IoRead
        | K::FsSeek
        | K::FsRead
        | K::FsWrite
        | K::NetSend
        | K::NetRecv
        | K::MemMove
        | K::MemRealloc
        | K::AtomicCas => (3, 3),
        K::FsStat | K::FsReadDir | K::FsOpen => (4, 4),
        K::OsSyscall6 => (7, 7),
    }
}

impl CodegenAArch64 {
    pub(super) fn enter(&mut self, locals: u32) {
        self.emit_u32(enc_stp_pre(FP, LR, SP, -2));
        self.emit_u32(enc_mov_sp(FP, SP));
        self.emit_sp_sub(locals);
    }

    pub(super) fn return_unless(&mut self, condition: u32, result: i64) {
        let valid = self.emit_b_cond_placeholder(condition);
        self.emit_mov_imm64(X0, result as u64);
        self.emit_epilogue();
        self.patch_b_cond(valid, condition, self.code.len())
            .unwrap();
    }

    pub(super) fn emit_path_copy(&mut self) {
        self.emit_c_string_copy(if self.apple_abi { -63 } else { -36 }, true);
    }

    pub(super) fn emit_c_string_copy(&mut self, too_long: i64, reject_nul: bool) {
        self.emit_u32(enc_cmp_imm(X1, 0));
        self.return_unless(COND_GE, -22);
        self.emit_u32(enc_cmp_imm(X1, 4095));
        self.return_unless(COND_LE, too_long);

        self.emit_u32(enc_mov_sp(X10, SP));
        self.emit_u32(enc_movz(X9, 0, 0));
        let top = self.code.len();
        self.emit_u32(enc_cmp_reg(X9, X1));
        let done = self.emit_b_cond_placeholder(COND_GE);
        self.emit_u32(enc_ldrb_reg(X11, X0, X9));
        if reject_nul {
            self.emit_u32(enc_cmp_imm(X11, 0));
            self.return_unless(COND_NE, -22);
        }
        self.emit_u32(enc_strb_reg(X11, X10, X9));
        self.emit_u32(enc_add_imm(X9, X9, 1, false));
        self.emit_loop_back(top);
        let done_off = self.code.len();
        let _ = self.patch_b_cond(done, COND_GE, done_off);
        self.emit_u32(enc_strb_reg(XZR, X10, X1));
    }

    pub(crate) fn require_positive(&mut self, reg: u32) {
        self.emit_u32(enc_cmp_imm(reg, 0));
        self.emit_u32(enc_b_cond(COND_GT, 2));
        self.emit_u32(enc_brk(1));
    }

    pub(crate) fn here_branch_back(&mut self, target: usize) -> i32 {
        ((target as isize - self.code.len() as isize) / 4) as i32
    }

    pub(crate) fn emit_loop_back(&mut self, target: usize) {
        let words = self.here_branch_back(target);
        self.emit_u32(enc_b(words));
    }

    pub(crate) fn begin_runtime(&mut self, name: &str) {
        self.fn_offsets.insert(name.to_string(), self.code.len());
    }

    pub(crate) fn emit_func_addr(&mut self, rd: u32, target: &str) {
        self.addr_fixups
            .push((self.code.len(), rd, target.to_string()));
        for _ in 0..4 {
            self.emit_u32(0);
        }
    }

    pub(crate) fn patch_func_addrs(&mut self, module: &IrModule) -> Result<(), String> {
        self.call_tables.emit(
            &mut self.code,
            |id| {
                self.fn_offsets
                    .get(&module.functions.get(id.0 as usize)?.name)
                    .copied()
            },
            |code, site, start| Self::patch_address(code, site, X11, start),
        )?;
        for &(pos, rd, ref target) in &self.addr_fixups {
            let off = *self
                .fn_offsets
                .get(target)
                .ok_or_else(|| format!("codegen (aarch64): unresolved function '{}'", target))?;
            Self::patch_address(&mut self.code, pos, rd, off)?;
        }
        Ok(())
    }

    fn patch_address(code: &mut [u8], pos: usize, rd: u32, off: usize) -> Result<(), String> {
        let delta = i32::try_from(off as i64 - pos as i64)
            .map_err(|_| "codegen (aarch64): function address out of range".to_string())?
            as u32;
        let words = [
            0x1000_0000 | (rd & 31),
            enc_movz(X10, delta as u16, 0),
            enc_movk(X10, (delta >> 16) as u16, 1),
            enc_add_sxtw(rd, rd, X10),
        ];
        for (i, w) in words.iter().enumerate() {
            code[pos + 4 * i..pos + 4 * i + 4].copy_from_slice(&w.to_le_bytes());
        }
        Ok(())
    }

    pub(crate) fn emit_strlen_x0_into_x1(&mut self) {
        self.emit_u32(enc_movz(X1, 0, 0));
        let top = self.code.len();
        self.emit_u32(enc_ldrb_reg(X11, X0, X1));
        self.emit_u32(enc_cbz(X11, 3));
        self.emit_u32(enc_add_imm(X1, X1, 1, false));
        self.emit_loop_back(top);
    }

    pub(crate) fn compile_shared_intrinsic(
        &mut self,
        dst: Option<ValueId>,
        kind: IntrinsicKind,
        args: &[ValueId],
        layout: &FnLayout,
    ) -> Result<bool, String> {
        let atomic_result = || dst.map_or(Ok(X0), |d| layout.output(d, X0));
        let mut result = X0;
        match kind {
            IntrinsicKind::Trap => {
                if self.libsystem_stdout.is_some() {
                    self.emit_darwin_flush();
                }
                self.emit_u32(enc_brk(1));
            }
            IntrinsicKind::AtomicLoad => {
                let addr = self.gpr(args[0], X9, layout)?;
                result = atomic_result()?;
                self.emit_u32(enc_ldar(result, addr));
            }
            IntrinsicKind::AtomicStore => {
                let addr = self.gpr(args[0], X9, layout)?;
                let value = self.gpr(args[1], X10, layout)?;
                self.emit_u32(enc_stlr(value, addr));
            }
            IntrinsicKind::AtomicCas | IntrinsicKind::AtomicFetchAdd => {
                let addr = self.gpr(args[0], X9, layout)?;
                let arg = self.gpr(args[1], X10, layout)?;
                let cas = kind == IntrinsicKind::AtomicCas;
                let value = if cas {
                    self.gpr(args[2], X11, layout)?
                } else {
                    X11
                };
                result = atomic_result()?;
                let top = self.code.len();
                self.emit_u32(enc_ldaxr(result, addr));
                if cas {
                    self.emit_u32(enc_cmp_reg(result, arg));
                    self.emit_u32(enc_b_cond(COND_NE, 3));
                } else {
                    self.emit_u32(enc_add_reg(value, result, arg));
                }
                self.emit_u32(enc_stlxr(X12, value, addr));
                let back = self.here_branch_back(top);
                self.emit_u32(enc_cbnz_w(X12, back));
            }
            IntrinsicKind::ThreadSpawn => {
                self.emit_load_val(X0, args[0], layout)?;
                self.emit_load_val(X1, args[1], layout)?;
                self.emit_runtime_call("$rt_thread_spawn");
            }
            IntrinsicKind::ThreadJoin => {
                self.emit_load_val(X0, args[0], layout)?;
                self.emit_runtime_call("$rt_thread_join");
            }
            _ => return Ok(false),
        }
        if let Some(d) = dst {
            self.emit_store_val(d, result, layout)?;
        }
        Ok(true)
    }

    pub(crate) fn emit_runtime_call(&mut self, name: &'static str) {
        self.runtime_needed.insert(name);
        self.emit_bl_placeholder(name);
    }
}
