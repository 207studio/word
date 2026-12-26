use crate::rt::*;
use crate::*;

const CLOCK_MONOTONIC: u16 = 6;
const SOL_SOCKET: u16 = 0xFFFF;
const SO_REUSEADDR: u16 = 4;
const EINVAL: i64 = 22;
const ECANCELED: u32 = 89;
const E2BIG: i64 = 7;
const MSG_NOSIGNAL_HI: u16 = 0x8;
const ENAMETOOLONG: i64 = 63;
const PATH_LIMIT: u32 = 4095;
const COND_HS: u32 = COND_CS;
const MAPPED_ALLOCATION_MIN: u64 = 64 * 1024;
const MAP_PRIVATE_ANON: u16 = 0x1002;
const UL_COMPARE_AND_WAIT: u64 = 1;
const ULF_NO_ERRNO: u64 = 1 << 24;

type RuntimeEmitter = fn(&mut CodegenAArch64);

const RUNTIME: &[(&str, RuntimeEmitter)] = &[
    ("$rt_print_i64", CodegenAArch64::emit_darwin_print_i64),
    ("$rt_println_str", CodegenAArch64::emit_darwin_println_str),
    ("$rt_write_all", CodegenAArch64::emit_darwin_write_all),
    ("$rt_errno", CodegenAArch64::emit_darwin_errno),
    ("$rt_alloc", CodegenAArch64::emit_darwin_alloc),
    ("$rt_realloc", CodegenAArch64::emit_darwin_realloc),
    ("$rt_free", CodegenAArch64::emit_darwin_free),
    ("$rt_fs_open", CodegenAArch64::emit_darwin_fs_open),
    ("$rt_tcp_listen", CodegenAArch64::emit_darwin_tcp_listen),
    ("$rt_tcp_connect", CodegenAArch64::emit_darwin_tcp_connect),
    ("$rt_argv", CodegenAArch64::emit_darwin_argv),
    ("$rt_env", CodegenAArch64::emit_darwin_env),
    ("$rt_exec_sh", CodegenAArch64::emit_darwin_exec_sh),
    ("$rt_thread_spawn", CodegenAArch64::emit_darwin_thread_spawn),
    ("$rt_thread_join", CodegenAArch64::emit_darwin_thread_join),
];

impl CodegenAArch64 {
    pub(crate) fn emit_darwin_runtime(&mut self) -> Result<(), String> {
        loop {
            let pending = self
                .runtime_needed
                .iter()
                .find(|n| !self.fn_offsets.contains_key(**n))
                .copied();
            let Some(name) = pending else {
                return Ok(());
            };
            let (_, emit) = RUNTIME
                .iter()
                .find(|(n, _)| *n == name)
                .ok_or_else(|| format!("codegen (macho-arm64): missing runtime '{}'", name))?;
            self.begin_runtime(name);
            emit(self);
        }
    }

    pub(crate) fn compile_darwin_intrinsic(
        &mut self,
        dst: Option<ValueId>,
        dst_len: Option<ValueId>,
        kind: IntrinsicKind,
        args: &[ValueId],
        layout: &FnLayout,
    ) -> Result<(), String> {
        use IntrinsicKind as K;
        let load_args = self.code.len();
        for (reg, &arg) in args.iter().enumerate().take(6) {
            self.emit_load_val(reg as u32, arg, layout)?;
        }
        match kind {
            K::IoWriteStr | K::IoWriteFloat => self.emit_darwin_stdout_write(),
            K::IoWrite if args.len() == 3 => self.emit_runtime_call("$rt_write_all"),
            K::IoWrite if args.len() == 2 => self.emit_darwin_stdout_write(),
            K::IoWrite | K::IoPrintI64 => {
                if args.len() < 2 {
                    self.emit_u32(enc_movz(X1, 0, 0));
                }
                self.emit_runtime_call("$rt_print_i64");
            }
            K::IoPrintln if args.len() == 1 => {
                self.emit_u32(enc_movz(X1, 1, 0));
                self.emit_runtime_call("$rt_print_i64");
            }
            K::IoPrintln => self.emit_runtime_call("$rt_println_str"),
            K::ClockNowNs => {
                self.emit_u32(enc_movz(X0, CLOCK_MONOTONIC, 0));
                self.emit_extern_call("clock_gettime_nsec_np");
            }
            K::MemAlloc => self.emit_runtime_call("$rt_alloc"),
            K::MemRealloc => self.emit_runtime_call("$rt_realloc"),
            K::MemFree => self.emit_runtime_call("$rt_free"),
            K::MemMove => self.emit_extern_call("memmove"),
            K::SyncWait => {
                self.emit_canonical_from(X2, X1, IrType::U32);
                self.emit_u32(enc_movz(X3, 0, 0));
                self.emit_ulock_call("__ulock_wait");
            }
            K::SyncWakeOne => {
                self.emit_u32(enc_movz(X2, 0, 0));
                self.emit_ulock_call("__ulock_wake");
                for errno in [EINTR, ECANCELED] {
                    self.emit_u32(enc_add_imm(X9, X0, errno, false));
                    let retry = self.here_branch_back(load_args);
                    self.emit_u32(enc_cbz_w(X9, retry));
                }
            }
            K::FsOpen => self.emit_runtime_call("$rt_fs_open"),
            K::FsRead => self.emit_darwin_posix("read", false),
            K::FsWrite => self.emit_darwin_posix("write", false),
            K::FsClose | K::NetClose => self.emit_darwin_posix("close", true),
            K::NetTcpListen => self.emit_runtime_call("$rt_tcp_listen"),
            K::NetTcpConnect => self.emit_runtime_call("$rt_tcp_connect"),
            K::NetTcpAccept => {
                self.emit_u32(enc_movz(X1, 0, 0));
                self.emit_u32(enc_movz(X2, 0, 0));
                self.emit_darwin_posix("accept", true);
            }
            K::NetSend => {
                self.emit_u32(enc_movz(X3, MSG_NOSIGNAL_HI, 1));
                self.emit_darwin_posix("send", false);
            }
            K::NetRecv => {
                self.emit_u32(enc_movz(X3, 0, 0));
                self.emit_darwin_posix("recv", false);
            }
            K::OsArgc => {
                self.emit_extern_call("_NSGetArgc");
                self.emit_u32(enc_ldrsw(X0, X0));
            }
            K::OsArgv => self.emit_runtime_call("$rt_argv"),
            K::OsExit => self.emit_extern_call("exit"),
            K::OsEnvLen => {
                self.emit_runtime_call("$rt_env");
                self.emit_u32(enc_mov_reg(X0, X1));
            }
            K::OsEnv => {
                self.emit_runtime_call("$rt_env");
                self.emit_u32(enc_cmp_imm(X1, 0));
                self.emit_u32(enc_csel(X1, XZR, X1, COND_LT));
            }
            K::OsExecSh => self.emit_runtime_call("$rt_exec_sh"),
            K::HwOut | K::HwIn | K::OsSyscall6 => {
                return Err(format!(
                    "E_TARGET_UNSUPPORTED: codegen (macho-arm64): intrinsic '{:?}' is not available on Apple targets",
                    kind
                ));
            }
            K::Trap
            | K::AtomicLoad
            | K::AtomicStore
            | K::AtomicCas
            | K::AtomicFetchAdd
            | K::ThreadSpawn
            | K::ThreadJoin => {
                return Err(format!(
                    "codegen (macho-arm64): intrinsic '{:?}' reached the libSystem path",
                    kind
                ));
            }
        }
        if let Some(d) = dst {
            self.emit_store_val(d, X0, layout)?;
        }
        if let Some(dl) = dst_len {
            self.emit_store_val(dl, X1, layout)?;
        }
        Ok(())
    }

    fn emit_extern_call(&mut self, symbol: &'static str) {
        self.libsystem.insert(symbol);
        self.extern_relocs.push(Arm64ExternReloc {
            code_offset: self.code.len(),
            symbol: symbol.to_string(),
        });
        self.emit_u32(enc_bl(0));
    }

    fn emit_ulock_call(&mut self, symbol: &'static str) {
        self.emit_u32(enc_mov_reg(X1, X0));
        self.emit_mov_imm64(X0, UL_COMPARE_AND_WAIT | ULF_NO_ERRNO);
        self.emit_extern_call(symbol);
    }

    fn emit_darwin_stdout_write(&mut self) {
        self.emit_u32(enc_mov_reg(X2, X1));
        self.emit_u32(enc_mov_reg(X1, X0));
        self.emit_u32(enc_movz(X0, 1, 0));
        self.emit_runtime_call("$rt_write_all");
    }

    fn emit_darwin_posix(&mut self, symbol: &'static str, returns_int: bool) {
        self.emit_extern_call(symbol);
        if returns_int {
            self.emit_u32(enc_sxtw(X0, X0));
        }
        self.emit_runtime_call("$rt_errno");
    }

    fn enter(&mut self, locals: u32) {
        self.emit_u32(enc_stp_pre(FP, LR, SP, -2));
        self.emit_u32(enc_mov_sp(FP, SP));
        self.emit_sp_sub(locals);
    }

    fn emit_neg_errno(&mut self) {
        self.emit_extern_call("__error");
        self.emit_u32(enc_ldr_w_uimm(X0, X0, 0));
        self.emit_u32(enc_sub_reg(X0, XZR, X0));
    }

    fn emit_return_const(&mut self, value: i64) {
        self.emit_mov_imm64(X0, value as u64);
        self.emit_epilogue();
    }

    fn emit_trap_unless_zero_w0(&mut self) {
        self.emit_u32(enc_cbz_w(X0, 2));
        self.emit_u32(enc_brk(1));
    }

    fn emit_darwin_errno(&mut self) {
        self.enter(0);
        self.emit_u32(enc_cmp_imm(X0, 0));
        let ok = self.emit_b_cond_placeholder(COND_GE);
        self.emit_neg_errno();
        let done = self.code.len();
        let _ = self.patch_b_cond(ok, COND_GE, done);
        self.emit_epilogue();
    }

    fn emit_darwin_write_all(&mut self) {
        self.enter(32);
        self.emit_u32(enc_str_uimm(X0, SP, 0));
        self.emit_u32(enc_str_uimm(X1, SP, 1));
        self.emit_u32(enc_str_uimm(X2, SP, 2));
        self.emit_u32(enc_str_uimm(XZR, SP, 3));
        let top = self.code.len();
        self.emit_u32(enc_ldr_uimm(X9, SP, 3));
        self.emit_u32(enc_ldr_uimm(X10, SP, 2));
        self.emit_u32(enc_cmp_reg(X9, X10));
        let full = self.emit_b_cond_placeholder(COND_GE);
        self.emit_u32(enc_ldr_uimm(X0, SP, 0));
        self.emit_u32(enc_ldr_uimm(X1, SP, 1));
        self.emit_u32(enc_add_reg(X1, X1, X9));
        self.emit_u32(enc_sub_reg(X2, X10, X9));
        self.emit_extern_call("write");
        self.emit_u32(enc_cmp_imm(X0, 0));
        let failed = self.emit_b_cond_placeholder(COND_LT);
        let stalled = self.emit_b_cond_placeholder(COND_EQ);
        self.emit_u32(enc_ldr_uimm(X9, SP, 3));
        self.emit_u32(enc_add_reg(X9, X9, X0));
        self.emit_u32(enc_str_uimm(X9, SP, 3));
        self.emit_loop_back(top);

        let failed_off = self.code.len();
        let _ = self.patch_b_cond(failed, COND_LT, failed_off);
        self.emit_neg_errno();
        self.emit_mov_imm64(X9, (-i64::from(EINTR)) as u64);
        self.emit_u32(enc_cmp_reg(X0, X9));
        let back = self.here_branch_back(top);
        self.emit_u32(enc_b_cond(COND_EQ, back));
        self.emit_epilogue();

        let done = self.code.len();
        let _ = self.patch_b_cond(full, COND_GE, done);
        let _ = self.patch_b_cond(stalled, COND_EQ, done);
        self.emit_u32(enc_ldr_uimm(X0, SP, 3));
        self.emit_epilogue();
    }

    fn emit_darwin_print_i64(&mut self) {
        self.enter(32);
        self.emit_print_i64_digits();
        self.emit_u32(enc_movz(X0, 1, 0));
        self.emit_u32(enc_sub_reg(X2, X9, X10));
        self.emit_u32(enc_mov_reg(X1, X10));
        self.emit_runtime_call("$rt_write_all");
        self.emit_epilogue();
    }

    fn emit_darwin_println_str(&mut self) {
        self.enter(32);
        self.emit_u32(enc_movz(X9, b'\n' as u16, 0));
        self.emit_u32(enc_strb_uimm(X9, SP, 0));
        self.emit_u32(enc_mov_reg(X2, X1));
        self.emit_u32(enc_mov_reg(X1, X0));
        self.emit_u32(enc_movz(X0, 1, 0));
        self.emit_runtime_call("$rt_write_all");
        self.emit_u32(enc_cmp_imm(X0, 0));
        let failed = self.emit_b_cond_placeholder(COND_LT);
        self.emit_u32(enc_str_uimm(X0, SP, 1));
        self.emit_u32(enc_movz(X0, 1, 0));
        self.emit_u32(enc_mov_sp(X1, SP));
        self.emit_u32(enc_movz(X2, 1, 0));
        self.emit_runtime_call("$rt_write_all");
        self.emit_u32(enc_cmp_imm(X0, 0));
        let nl_failed = self.emit_b_cond_placeholder(COND_LT);
        self.emit_u32(enc_ldr_uimm(X9, SP, 1));
        self.emit_u32(enc_add_reg(X0, X9, X0));
        let done = self.code.len();
        let _ = self.patch_b_cond(failed, COND_LT, done);
        let _ = self.patch_b_cond(nl_failed, COND_LT, done);
        self.emit_epilogue();
    }

    fn branch_if_mapped(&mut self, size: u32) -> usize {
        self.emit_mov_imm64(X10, MAPPED_ALLOCATION_MIN);
        self.emit_u32(enc_cmp_reg(size, X10));
        self.emit_b_cond_placeholder(COND_HS)
    }

    fn emit_darwin_alloc(&mut self) {
        self.enter(0);
        self.require_positive(X0);
        self.emit_u32(enc_mov_reg(X1, X0));
        let mapped = self.branch_if_mapped(X1);
        self.emit_u32(enc_movz(X0, 1, 0));
        self.emit_extern_call("calloc");
        self.require_positive(X0);
        self.emit_epilogue();
        let _ = self.patch_b_cond(mapped, COND_HS, self.code.len());
        self.emit_u32(enc_movz(X0, 0, 0));
        self.emit_u32(enc_movz(X2, 3, 0));
        self.emit_u32(enc_movz(X3, MAP_PRIVATE_ANON, 0));
        self.emit_u32(enc_movn(X4, 0, 0));
        self.emit_u32(enc_movz(X5, 0, 0));
        self.emit_extern_call("mmap");
        self.require_positive(X0);
        self.emit_epilogue();
    }

    fn emit_darwin_free(&mut self) {
        self.enter(0);
        let mapped = self.branch_if_mapped(X1);
        self.emit_extern_call("free");
        self.emit_epilogue();
        let _ = self.patch_b_cond(mapped, COND_HS, self.code.len());
        self.emit_extern_call("munmap");
        self.emit_trap_unless_zero_w0();
        self.emit_epilogue();
    }

    fn emit_darwin_realloc(&mut self) {
        self.enter(32);
        self.require_positive(X0);
        self.require_positive(X1);
        self.require_positive(X2);
        self.emit_u32(enc_cmp_reg(X1, X2));
        let unchanged = self.emit_b_cond_placeholder(COND_EQ);
        self.emit_u32(enc_csel(X9, X1, X2, COND_HI));
        let mapped = self.branch_if_mapped(X9);
        self.emit_u32(enc_sub_reg(X9, X2, X1));
        self.emit_u32(enc_str_uimm(X9, SP, 0));
        self.emit_u32(enc_str_uimm(X1, SP, 1));
        self.emit_u32(enc_mov_reg(X1, X2));
        self.emit_extern_call("realloc");
        self.emit_u32(enc_cbnz(X0, 2));
        self.emit_u32(enc_brk(1));
        self.emit_u32(enc_ldr_uimm(X1, SP, 0));
        self.emit_u32(enc_cmp_imm(X1, 0));
        let no_growth = self.emit_b_cond_placeholder(COND_LE);
        self.emit_u32(enc_ldr_uimm(X9, SP, 1));
        self.emit_u32(enc_str_uimm(X0, SP, 0));
        self.emit_u32(enc_add_reg(X0, X0, X9));
        self.emit_extern_call("bzero");
        self.emit_u32(enc_ldr_uimm(X0, SP, 0));
        let _ = self.patch_b_cond(no_growth, COND_LE, self.code.len());
        let _ = self.patch_b_cond(unchanged, COND_EQ, self.code.len());
        self.emit_epilogue();

        let _ = self.patch_b_cond(mapped, COND_HS, self.code.len());
        self.emit_u32(enc_str_uimm(X0, SP, 0));
        self.emit_u32(enc_str_uimm(X1, SP, 1));
        self.emit_u32(enc_cmp_reg(X1, X2));
        self.emit_u32(enc_csel(X9, X1, X2, COND_LS));
        self.emit_u32(enc_str_uimm(X9, SP, 2));
        self.emit_u32(enc_mov_reg(X0, X2));
        self.emit_runtime_call("$rt_alloc");
        self.emit_u32(enc_str_uimm(X0, SP, 3));
        self.emit_u32(enc_ldr_uimm(X1, SP, 0));
        self.emit_u32(enc_ldr_uimm(X2, SP, 2));
        self.emit_extern_call("memcpy");
        self.emit_u32(enc_ldr_uimm(X0, SP, 0));
        self.emit_u32(enc_ldr_uimm(X1, SP, 1));
        self.emit_runtime_call("$rt_free");
        self.emit_u32(enc_ldr_uimm(X0, SP, 3));
        self.emit_epilogue();
    }

    fn emit_c_string_copy(&mut self, limit: u32, negative: i64, too_long: i64) {
        self.emit_u32(enc_cmp_imm(X1, 0));
        let nonneg = self.emit_b_cond_placeholder(COND_GE);
        self.emit_return_const(negative);
        let nonneg_off = self.code.len();
        let _ = self.patch_b_cond(nonneg, COND_GE, nonneg_off);
        self.emit_u32(enc_cmp_imm(X1, limit));
        let fits = self.emit_b_cond_placeholder(COND_LE);
        self.emit_return_const(too_long);
        let fits_off = self.code.len();
        let _ = self.patch_b_cond(fits, COND_LE, fits_off);

        self.emit_u32(enc_mov_sp(X10, SP));
        self.emit_u32(enc_movz(X9, 0, 0));
        let top = self.code.len();
        self.emit_u32(enc_cmp_reg(X9, X1));
        let done = self.emit_b_cond_placeholder(COND_GE);
        self.emit_u32(enc_ldrb_reg(X11, X0, X9));
        self.emit_u32(enc_strb_reg(X11, X10, X9));
        self.emit_u32(enc_add_imm(X9, X9, 1, false));
        self.emit_loop_back(top);
        let done_off = self.code.len();
        let _ = self.patch_b_cond(done, COND_GE, done_off);
        self.emit_u32(enc_strb_reg(XZR, X10, X1));
    }

    fn emit_darwin_fs_open(&mut self) {
        self.enter(4128);
        self.emit_u32(enc_add_imm(X12, SP, 1, true));
        self.emit_u32(enc_str_uimm(X2, X12, 0));
        self.emit_u32(enc_str_uimm(X3, X12, 1));
        self.emit_c_string_copy(PATH_LIMIT, -EINVAL, -ENAMETOOLONG);
        self.emit_u32(enc_add_imm(X12, SP, 1, true));
        self.emit_u32(enc_ldr_uimm(X1, X12, 0));
        self.emit_u32(enc_ldr_uimm(X9, X12, 1));
        self.emit_u32(enc_mov_sp(X0, SP));
        self.emit_sp_sub(16);
        self.emit_u32(enc_str_uimm(X9, SP, 0));
        self.emit_extern_call("open");
        self.emit_sp_add(16);
        self.emit_u32(enc_sxtw(X0, X0));
        self.emit_runtime_call("$rt_errno");
        self.emit_epilogue();
    }

    fn emit_darwin_socket_prelude(&mut self) -> usize {
        self.emit_u32(enc_movz(X0, 2, 0));
        self.emit_u32(enc_movz(X1, 1, 0));
        self.emit_u32(enc_movz(X2, 0, 0));
        self.emit_extern_call("socket");
        self.emit_u32(enc_sxtw(X0, X0));
        self.emit_u32(enc_str_uimm(X0, SP, 4));
        self.emit_u32(enc_cmp_imm(X0, 0));
        self.emit_b_cond_placeholder(COND_LT)
    }

    fn emit_darwin_sockaddr(&mut self, port_slot: u32) {
        self.emit_u32(enc_str_uimm(XZR, SP, 0));
        self.emit_u32(enc_str_uimm(XZR, SP, 1));
        self.emit_u32(enc_movz(X9, 0x0210, 0));
        self.emit_u32(enc_strh_uimm(X9, SP, 0));
        self.emit_u32(enc_ldr_uimm(X9, SP, port_slot));
        self.emit_u32(enc_rev16_32(X9, X9));
        self.emit_u32(enc_strh_uimm(X9, SP, 1));
    }

    fn emit_darwin_socket_epilogue(&mut self, no_socket: usize, failures: &[usize]) {
        self.emit_u32(enc_ldr_uimm(X0, SP, 4));
        self.emit_epilogue();

        let fail = self.code.len();
        for &at in failures {
            let _ = self.patch_b_cond(at, COND_NE, fail);
        }
        self.emit_neg_errno();
        self.emit_u32(enc_str_uimm(X0, SP, 5));
        self.emit_u32(enc_ldr_uimm(X0, SP, 4));
        self.emit_extern_call("close");
        self.emit_u32(enc_ldr_uimm(X0, SP, 5));
        self.emit_epilogue();

        let no_socket_off = self.code.len();
        let _ = self.patch_b_cond(no_socket, COND_LT, no_socket_off);
        self.emit_neg_errno();
        self.emit_epilogue();
    }

    fn emit_fail_if_nonzero_w0(&mut self) -> usize {
        self.emit_u32(enc_sxtw(X0, X0));
        self.emit_u32(enc_cmp_imm(X0, 0));
        self.emit_b_cond_placeholder(COND_NE)
    }

    fn emit_darwin_tcp_listen(&mut self) {
        self.enter(64);
        self.emit_u32(enc_str_uimm(X0, SP, 3));
        let no_socket = self.emit_darwin_socket_prelude();
        self.emit_u32(enc_movz(X9, 1, 0));
        self.emit_u32(enc_str_w_uimm(X9, SP, 4));
        self.emit_u32(enc_movz(X1, SOL_SOCKET, 0));
        self.emit_u32(enc_movz(X2, SO_REUSEADDR, 0));
        self.emit_u32(enc_add_imm(X3, SP, 16, false));
        self.emit_u32(enc_movz(X4, 4, 0));
        self.emit_extern_call("setsockopt");
        let opt = self.emit_fail_if_nonzero_w0();
        self.emit_darwin_sockaddr(3);
        self.emit_mov_imm64(X9, 0x0100_007F);
        self.emit_u32(enc_str_w_uimm(X9, SP, 1));
        self.emit_u32(enc_ldr_uimm(X0, SP, 4));
        self.emit_u32(enc_mov_sp(X1, SP));
        self.emit_u32(enc_movz(X2, 16, 0));
        self.emit_extern_call("bind");
        let bind = self.emit_fail_if_nonzero_w0();
        self.emit_u32(enc_ldr_uimm(X0, SP, 4));
        self.emit_u32(enc_movz(X1, 16, 0));
        self.emit_extern_call("listen");
        let listen = self.emit_fail_if_nonzero_w0();
        self.emit_darwin_socket_epilogue(no_socket, &[opt, bind, listen]);
    }

    fn emit_darwin_tcp_connect(&mut self) {
        self.enter(64);
        self.emit_u32(enc_str_uimm(X0, SP, 3));
        self.emit_u32(enc_str_uimm(X1, SP, 6));
        let no_socket = self.emit_darwin_socket_prelude();
        self.emit_darwin_sockaddr(6);
        self.emit_u32(enc_ldr_uimm(X9, SP, 3));
        self.emit_u32(enc_rev_32(X9, X9));
        self.emit_u32(enc_str_w_uimm(X9, SP, 1));
        self.emit_u32(enc_ldr_uimm(X0, SP, 4));
        self.emit_u32(enc_mov_sp(X1, SP));
        self.emit_u32(enc_movz(X2, 16, 0));
        self.emit_extern_call("connect");
        let connect = self.emit_fail_if_nonzero_w0();
        self.emit_darwin_socket_epilogue(no_socket, &[connect]);
    }

    fn emit_darwin_argv(&mut self) {
        self.enter(16);
        self.emit_u32(enc_str_uimm(X0, SP, 0));
        self.emit_extern_call("_NSGetArgc");
        self.emit_u32(enc_ldrsw(X10, X0));
        self.emit_u32(enc_ldr_uimm(X9, SP, 0));
        self.emit_u32(enc_cmp_reg(X9, X10));
        let out_of_range = self.emit_b_cond_placeholder(COND_HS);
        self.emit_extern_call("_NSGetArgv");
        self.emit_u32(enc_ldr_uimm(X9, X0, 0));
        self.emit_u32(enc_ldr_uimm(X10, SP, 0));
        self.emit_u32(enc_ldr_reg(X0, X9, X10, true));
        let null = self.emit_cbz_placeholder(X0);
        self.emit_strlen_x0_into_x1();
        self.emit_epilogue();
        let empty = self.code.len();
        let _ = self.patch_b_cond(out_of_range, COND_HS, empty);
        let _ = self.patch_cbz(null, X0, empty);
        self.emit_u32(enc_movz(X0, 0, 0));
        self.emit_u32(enc_movz(X1, 0, 0));
        self.emit_epilogue();
    }

    fn emit_darwin_env(&mut self) {
        self.enter(256);
        self.emit_u32(enc_cmp_imm(X1, 0));
        let empty_key = self.emit_b_cond_placeholder(COND_LE);
        self.emit_u32(enc_cmp_imm(X1, ENV_KEY_MAX));
        let long_key = self.emit_b_cond_placeholder(COND_GT);
        self.emit_u32(enc_mov_sp(X10, SP));
        self.emit_u32(enc_movz(X9, 0, 0));
        let top = self.code.len();
        self.emit_u32(enc_ldrb_reg(X11, X0, X9));
        let nul = self.emit_cbz_placeholder(X11);
        self.emit_u32(enc_cmp_imm(X11, b'=' as u32));
        let equals = self.emit_b_cond_placeholder(COND_EQ);
        self.emit_u32(enc_strb_reg(X11, X10, X9));
        self.emit_u32(enc_add_imm(X9, X9, 1, false));
        self.emit_u32(enc_cmp_reg(X9, X1));
        let back = self.here_branch_back(top);
        self.emit_u32(enc_b_cond(COND_LT, back));
        self.emit_u32(enc_strb_reg(XZR, X10, X1));
        self.emit_u32(enc_mov_reg(X0, X10));
        self.emit_extern_call("getenv");
        let unset = self.emit_cbz_placeholder(X0);
        self.emit_strlen_x0_into_x1();
        self.emit_epilogue();
        let miss = self.code.len();
        let _ = self.patch_b_cond(empty_key, COND_LE, miss);
        let _ = self.patch_b_cond(long_key, COND_GT, miss);
        let _ = self.patch_b_cond(equals, COND_EQ, miss);
        let _ = self.patch_cbz(nul, X11, miss);
        let _ = self.patch_cbz(unset, X0, miss);
        self.emit_u32(enc_movz(X0, 0, 0));
        self.emit_u32(enc_movn(X1, 0, 0));
        self.emit_epilogue();
    }

    fn emit_darwin_exec_sh(&mut self) {
        self.enter(4096);
        self.emit_c_string_copy(PATH_LIMIT, -EINVAL, -E2BIG);
        self.emit_u32(enc_mov_sp(X0, SP));
        self.emit_extern_call("system");
        self.emit_u32(enc_sxtw(X0, X0));
        self.emit_u32(enc_cmp_imm(X0, 0));
        let failed = self.emit_b_cond_placeholder(COND_LT);
        self.emit_u32(enc_and_0x7f(X9, X0));
        let exited = self.emit_cbz_placeholder(X9);
        self.emit_u32(enc_add_imm(X0, X9, 128, false));
        self.emit_epilogue();
        let exited_off = self.code.len();
        let _ = self.patch_cbz(exited, X9, exited_off);
        self.emit_u32(enc_lsr_imm(X0, X0, 8));
        self.emit_u32(enc_and_u8(X0, X0));
        self.emit_epilogue();
        let failed_off = self.code.len();
        let _ = self.patch_b_cond(failed, COND_LT, failed_off);
        self.emit_neg_errno();
        self.emit_epilogue();
    }

    fn emit_darwin_thread_spawn(&mut self) {
        self.enter(96);
        self.emit_u32(enc_str_uimm(X0, SP, 1));
        self.emit_u32(enc_str_uimm(X1, SP, 10));
        self.emit_u32(enc_add_imm(X0, SP, 16, false));
        self.emit_extern_call("pthread_attr_init");
        self.emit_trap_unless_zero_w0();
        for (symbol, value) in [
            ("pthread_attr_setstacksize", THREAD_STACK),
            ("pthread_attr_setguardsize", THREAD_GUARD),
        ] {
            self.emit_u32(enc_add_imm(X0, SP, 16, false));
            self.emit_mov_imm64(X1, value);
            self.emit_extern_call(symbol);
            self.emit_trap_unless_zero_w0();
        }
        self.emit_u32(enc_mov_sp(X0, SP));
        self.emit_u32(enc_add_imm(X1, SP, 16, false));
        self.emit_u32(enc_ldr_uimm(X2, SP, 1));
        self.emit_u32(enc_ldr_uimm(X3, SP, 10));
        self.emit_extern_call("pthread_create");
        self.emit_trap_unless_zero_w0();
        self.emit_u32(enc_add_imm(X0, SP, 16, false));
        self.emit_extern_call("pthread_attr_destroy");
        self.emit_u32(enc_ldr_uimm(X0, SP, 0));
        self.emit_epilogue();
    }

    fn emit_darwin_thread_join(&mut self) {
        self.enter(16);
        self.emit_u32(enc_mov_sp(X1, SP));
        self.emit_extern_call("pthread_join");
        self.emit_trap_unless_zero_w0();
        self.emit_u32(enc_ldr_uimm(X0, SP, 0));
        self.emit_epilogue();
    }
}
