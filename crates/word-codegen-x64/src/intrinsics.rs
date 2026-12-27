use super::*;

impl CodegenX64 {
    pub(super) fn emit_intrinsic(
        &mut self,
        frame: &FrameLayout,
        kind: IntrinsicKind,
        args: &[ValueId],
        dst: Option<ValueId>,
        dst_len: Option<ValueId>,
    ) -> Result<(), String> {
        match kind {
            IntrinsicKind::IoRead => return Err("codegen (x64): unlowered stdin read".into()),
            IntrinsicKind::IoState => {
                let pos = self.emit_lea_rip(RAX);
                self.bss_fixups.push(pos);
                self.emit_alu(Alu::Add, RAX, Operand::Imm(16));
            }
            IntrinsicKind::IoIsTty => {
                self.load_args(frame, kind, args, &[RDX])?;
                self.emit_mov_imm32(RDI, 1);
                self.emit_mov_imm32(RSI, 0x5401);
                self.emit_syscall(16);
                self.emit(&[0x48, 0x85, 0xc0, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0]);
            }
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
            IntrinsicKind::MemAlloc | IntrinsicKind::MemTryAlloc => {
                self.load_args(frame, kind, args, &[RSI])?;
                if kind == IntrinsicKind::MemTryAlloc {
                    self.emit_mov_rax_imm64(0);
                    self.emit_lea_reg_disp(RCX, RSI, -1);
                    self.emit_alu(Alu::Cmp, RCX, Operand::Imm(268_435_456 - 1));
                    let invalid = self.emit_jcc_placeholder(0x87);
                    self.emit_mmap();
                    self.emit_test(Operand::Reg(RAX));
                    self.emit_cmov(RAX, Operand::Reg(RDI), 0x08);
                    self.patch_rel32_unchecked(invalid, self.code.len());
                } else {
                    self.emit_nonzero_rsi();
                    self.emit_mmap();
                    self.emit_trap_on_errno();
                }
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
                let pos = self.emit_lea_rip(RAX);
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
                let pos = self.emit_lea_rip(RCX);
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
                self.patch_rel32_unchecked(jmp_back, len_loop);

                let oob_off = self.code.len();
                self.patch_rel32_unchecked(js_oob, oob_off);
                self.patch_rel32_unchecked(jge_oob, oob_off);
                self.emit(&[0x31, 0xc0, 0x31, 0xd2]);

                let done_off = self.code.len();
                self.patch_rel32_unchecked(jz_done, done_off);
                self.patch_rel32_unchecked(je_done, done_off);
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
                self.emit_load_reg_disp(RAX, RCX, 0, MemWidth::I64);
            }
            IntrinsicKind::AtomicStore => {
                self.load_args(frame, kind, args, &[RCX, RAX])?;
                self.emit_atomic_store(RCX);
            }
            IntrinsicKind::AtomicCas => {
                self.load_args(frame, kind, args, &[RCX, RAX, RDX])?;
                self.emit_atomic_cas(RCX, RDX);
            }
            IntrinsicKind::AtomicFetchAdd => {
                self.load_args(frame, kind, args, &[RCX, RAX])?;
                self.emit_atomic_fetch_add(RCX);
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
            IntrinsicKind::OsCwd => {
                self.load_args(frame, kind, args, &[RDI, RSI])?;
                self.emit_call_placeholder(Helper::OsCwd.name());
            }
            IntrinsicKind::FsRemoveFile => {
                self.load_args(frame, kind, args, &[RDI, RSI])?;
                self.emit_call_placeholder(Helper::FsRemoveFile.name());
            }
            IntrinsicKind::FsStat => {
                self.load_args(frame, kind, args, &[RDI, RSI, RDX, RCX])?;
                self.emit_call_placeholder(Helper::FsStat.name());
            }
            IntrinsicKind::FsReadDir => {
                self.load_args(frame, kind, args, &[RDI, RSI, RDX, RCX])?;
                self.emit_call_placeholder(Helper::FsReadDir.name());
            }
            IntrinsicKind::FsSeek => {
                self.load_args(frame, kind, args, &[RDI, RSI, RDX])?;
                let invalid = self.emit_check_limit(RDX, 2);
                self.emit_syscall(8);
                self.patch_rel32_unchecked(invalid, self.code.len());
            }
            IntrinsicKind::TimeSleepMs => {
                self.load_args(frame, kind, args, &[RSI])?;
                let invalid = self.emit_check_limit(RSI, i32::MAX);
                self.emit_time_pair(1_000_000);
                self.emit_mov_reg_reg(RDI, RSP);
                self.emit_mov_reg_imm64(RSI, 0);
                self.emit_syscall(35);
                self.emit_alu(Alu::Add, RSP, Operand::Imm(16));
                self.patch_rel32_unchecked(invalid, self.code.len());
            }
            IntrinsicKind::NetSetReadTimeout | IntrinsicKind::NetSetWriteTimeout => {
                self.load_args(frame, kind, args, &[RDI, RSI])?;
                let invalid = self.emit_check_limit(RSI, i32::MAX);
                self.emit_time_pair(1_000);
                self.emit_mov_imm32(RSI, 1);
                self.emit_mov_imm32(
                    RDX,
                    if kind == IntrinsicKind::NetSetReadTimeout {
                        20
                    } else {
                        21
                    },
                );
                self.emit_mov_reg_reg(R10, RSP);
                self.emit_mov_imm32(R8, 16);
                self.emit_syscall(54);
                self.emit_alu(Alu::Add, RSP, Operand::Imm(16));
                self.patch_rel32_unchecked(invalid, self.code.len());
            }
            IntrinsicKind::NetPollReadable => {
                self.load_args(frame, kind, args, &[RDI, RSI])?;
                self.emit_poll_readable();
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
}
