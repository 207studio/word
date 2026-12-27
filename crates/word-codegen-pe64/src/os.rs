use super::*;

mod files;
mod strings;

pub(super) const WS2_32: &str = "WS2_32.dll";

const THREAD_STACK_RESERVE: i64 = 8 * 1024 * 1024;
const STACK_SIZE_PARAM_IS_A_RESERVATION: i64 = 0x0001_0000;
const MEM_COMMIT_RESERVE: i64 = 0x3000;
const MEM_RELEASE: i64 = 0x8000;
const PAGE_READWRITE: i64 = 4;

const O_ACCMODE: i64 = 3;
const O_CREAT: u32 = 0x40;
const O_TRUNC: u32 = 0x200;
const O_APPEND: u32 = 0x400;
const GENERIC_READ: i64 = 0x8000_0000;
const GENERIC_WRITE: i64 = 0x4000_0000;
const APPEND_ACCESS: u32 = 0x0010_0004;
const FILE_SHARE_ALL: i64 = 7;
const FILE_ATTRIBUTE_NORMAL: i64 = 0x80;
const CREATE_ALWAYS: i64 = 2;
const OPEN_EXISTING: i64 = 3;
const OPEN_ALWAYS: i64 = 4;
const TRUNCATE_EXISTING: i64 = 5;

const ERROR_HANDLE_EOF: u8 = 38;
const ERROR_INVALID_PARAMETER: i64 = 87;
const ERROR_BROKEN_PIPE: u8 = 109;
const ERROR_FILENAME_EXCED_RANGE: i64 = 206;
const WSAEINVAL: i64 = 10022;

const SOL_SOCKET: i64 = 0xFFFF;
const SO_EXCLUSIVEADDRUSE: i64 = 0xFFFF_FFFB;

const JB: u8 = 0x82;
const JAE: u8 = 0x83;
const JBE: u8 = 0x86;
const JA: u8 = 0x87;
const JS: u8 = 0x88;
const SO_SNDTIMEO: i64 = 0x1005;
const SO_RCVTIMEO: i64 = 0x1006;

pub(super) fn os_target(kind: IntrinsicKind) -> Option<(CallTarget, usize)> {
    Some(match kind {
        IntrinsicKind::MemTryAlloc => (CallTarget::WinTryAlloc, 1),
        IntrinsicKind::OsCwd => (CallTarget::Cwd, 2),
        IntrinsicKind::TimeSleepMs => (CallTarget::SleepMs, 1),
        IntrinsicKind::FsSeek => (CallTarget::FsSeek, 3),
        IntrinsicKind::FsRemoveFile => (CallTarget::FsRemoveFile, 2),
        IntrinsicKind::FsStat => (CallTarget::FsStat, 4),
        IntrinsicKind::FsReadDir => (CallTarget::FsReadDir, 4),
        IntrinsicKind::NetSetReadTimeout => (CallTarget::NetSetReadTimeout, 2),
        IntrinsicKind::NetSetWriteTimeout => (CallTarget::NetSetWriteTimeout, 2),
        IntrinsicKind::NetPollReadable => (CallTarget::NetPollReadable, 2),
        IntrinsicKind::FsOpen => (CallTarget::FsOpen, 4),
        IntrinsicKind::FsRead => (CallTarget::FsRead, 3),
        IntrinsicKind::FsWrite => (CallTarget::FsWrite, 3),
        IntrinsicKind::FsClose => (CallTarget::FsClose, 1),
        IntrinsicKind::NetTcpListen => (CallTarget::NetListen, 1),
        IntrinsicKind::NetTcpAccept => (CallTarget::NetAccept, 1),
        IntrinsicKind::NetTcpConnect => (CallTarget::NetConnect, 2),
        IntrinsicKind::NetSend => (CallTarget::NetSend, 3),
        IntrinsicKind::NetRecv => (CallTarget::NetRecv, 3),
        IntrinsicKind::NetClose => (CallTarget::NetClose, 1),
        IntrinsicKind::ThreadSpawn => (CallTarget::ThreadSpawn, 2),
        IntrinsicKind::ThreadJoin => (CallTarget::ThreadJoin, 1),
        IntrinsicKind::OsEnvLen | IntrinsicKind::OsEnv => (CallTarget::Env, 2),
        _ => return None,
    })
}

fn expect_args(kind: IntrinsicKind, args: &[ValueId], n: usize) -> Result<(), String> {
    if args.len() == n {
        Ok(())
    } else {
        Err(format!(
            "codegen (pe64): {:?} expects {} args, got {}",
            kind,
            n,
            args.len()
        ))
    }
}

impl CodegenPe64 {
    pub(super) fn compile_os_intrinsic(
        &mut self,
        kind: IntrinsicKind,
        args: &[ValueId],
        dst: Option<ValueId>,
        dst_len: Option<ValueId>,
        layout: &FnLayout,
    ) -> Result<(), String> {
        match kind {
            IntrinsicKind::Trap => {
                expect_args(kind, args, 0)?;
                self.emit(&[0x0f, 0x0b]);
            }
            IntrinsicKind::MemMove => {
                expect_args(kind, args, 3)?;
                self.emit_win_memmove(args, layout)?;
            }
            IntrinsicKind::AtomicLoad => {
                expect_args(kind, args, 1)?;
                let base = self.emit_input(args[0], RCX, layout)?;
                let out = dst.map(|v| layout.output(v)).transpose()?.unwrap_or(RAX);
                self.emit_load_reg_disp(out, base, 0, MemWidth::I64);
                if let Some(val) = dst {
                    self.emit_store_val(val, out, layout)?;
                }
                return Ok(());
            }
            IntrinsicKind::AtomicStore | IntrinsicKind::AtomicFetchAdd => {
                expect_args(kind, args, 2)?;
                let base = self.emit_input(args[0], RCX, layout)?;
                self.emit_load_val(RAX, args[1], layout)?;
                if kind == IntrinsicKind::AtomicStore {
                    self.emit_atomic_store(base);
                } else {
                    self.emit_atomic_fetch_add(base);
                }
            }
            IntrinsicKind::AtomicCas => {
                expect_args(kind, args, 3)?;
                let base = self.emit_input(args[0], RCX, layout)?;
                self.emit_load_val(RAX, args[1], layout)?;
                let new = self.emit_input(args[2], RDX, layout)?;
                self.emit_atomic_cas(base, new);
            }
            IntrinsicKind::SyncWait => {
                expect_args(kind, args, 2)?;
                self.emit_load_val(RCX, args[0], layout)?;
                let expected = self.emit_input(args[1], RAX, layout)?;
                let disp = (WAIT_COMPARE_SLOT * 8) as i32;
                self.emit_store_reg_disp(RSP, disp, expected, MemWidth::U32);
                self.emit_lea_reg_disp(RDX, RSP, disp);
                self.emit_mov_reg_imm64(R8, 4);
                self.emit_mov_reg_imm64(R9, 0);
                self.emit_import_call(NTDLL, RTL_WAIT);
            }
            IntrinsicKind::SyncWakeOne => {
                expect_args(kind, args, 1)?;
                self.emit_load_val(RCX, args[0], layout)?;
                self.emit_import_call(NTDLL, RTL_WAKE_ONE);
            }
            IntrinsicKind::OsArgc => {
                expect_args(kind, args, 0)?;
                self.emit_lea_bss(RAX, self.args_offset);
                self.emit_load_reg_disp(RAX, RAX, 0, MemWidth::U32);
            }
            IntrinsicKind::OsArgv => {
                expect_args(kind, args, 1)?;
                let len = dst_len.ok_or("codegen (pe64): OsArgv without a length result")?;
                self.emit_load_val(RCX, args[0], layout)?;
                self.emit_argv();
                self.emit_store_val(len, RDX, layout)?;
            }
            IntrinsicKind::OsExit => {
                expect_args(kind, args, 1)?;
                if self.uses_crt {
                    self.emit(&[0x31, 0xc9]);
                    self.emit_import_call(MSVCRT, "fflush");
                }
                self.emit_load_val(RCX, args[0], layout)?;
                self.emit_iat_call("ExitProcess");
                self.emit(&[0xcc]);
            }
            _ => {
                let (target, arity) = os_target(kind).ok_or_else(|| {
                    format!(
                    "codegen (pe64): intrinsic {kind:?} is not supported on Windows PE32+ target"
                )
                })?;
                expect_args(kind, args, arity)?;
                if kind == IntrinsicKind::OsEnv && dst_len.is_none() {
                    return Err("codegen (pe64): OsEnv without a length result".to_string());
                }
                for (&arg, &reg) in args.iter().zip(ABI_ARG_REGS.iter()) {
                    self.emit_load_val(reg, arg, layout)?;
                }
                self.emit_call_target(target);
                if kind == IntrinsicKind::OsEnvLen {
                    self.emit_mov_reg_reg(RAX, RDX);
                }
                if let (IntrinsicKind::OsEnv, Some(len)) = (kind, dst_len) {
                    self.emit(&[0x48, 0x85, 0xd2, 0x79, 0x02, 0x31, 0xd2]);
                    self.emit_store_val(len, RDX, layout)?;
                }
            }
        }
        if let Some(d) = dst {
            self.emit_store_val(d, RAX, layout)?;
        }
        Ok(())
    }

    fn emit_win_memmove(&mut self, args: &[ValueId], layout: &FnLayout) -> Result<(), String> {
        self.emit_load_val(RAX, args[0], layout)?;
        self.emit_load_val(RDX, args[1], layout)?;
        self.emit_load_val(RCX, args[2], layout)?;
        self.emit_mov_reg_reg(R10, RSI);
        self.emit_mov_reg_reg(R11, RDI);
        self.emit_mov_reg_reg(RDI, RAX);
        self.emit_mov_reg_reg(RSI, RDX);
        self.emit_memmove();
        self.emit_mov_reg_reg(RDI, R11);
        self.emit_mov_reg_reg(RSI, R10);
        Ok(())
    }

    pub(super) fn emit_runtime_helper(&mut self, target: CallTarget) {
        use CallTarget::*;
        match target {
            Func(_) => unreachable!(),
            WinWrite => self.emit_runtime_win_write(),
            WinWriteln => self.emit_runtime_win_writeln(),
            PrintI64 => self.emit_runtime_print_i64(),
            WinAlloc | WinTryAlloc => self.emit_runtime_win_alloc(target),
            WinRealloc => self.emit_runtime_win_realloc(),
            WinFree => self.emit_runtime_win_free(),
            WinQpc => self.emit_runtime_win_qpc(),
            FdHandle => self.emit_runtime_fd_handle(),
            LastError => self.emit_runtime_error(target, KERNEL32, "GetLastError"),
            WsaError => self.emit_runtime_error(target, WS2_32, "WSAGetLastError"),
            NetStartup => self.emit_runtime_net_startup(),
            Cwd => self.emit_runtime_cwd(),
            SleepMs => self.emit_runtime_sleep(),
            FsSeek => self.emit_runtime_seek(),
            FsRemoveFile | FsStat | FsReadDir => self.emit_runtime_path(target),
            NetSetReadTimeout | NetSetWriteTimeout | NetPollReadable => {
                self.emit_runtime_timeout(target)
            }
            FsOpen => self.emit_runtime_fs_open(),
            FsRead => self.emit_runtime_fs_transfer(target, "ReadFile", true),
            FsWrite => self.emit_runtime_fs_transfer(target, "WriteFile", false),
            FsClose => self.emit_runtime_fs_close(),
            NetListen => self.emit_runtime_net_listen(),
            NetAccept => self.emit_runtime_net_accept(),
            NetConnect => self.emit_runtime_net_connect(),
            NetSend => self.emit_runtime_net_transfer(target, "send"),
            NetRecv => self.emit_runtime_net_transfer(target, "recv"),
            NetClose => self.emit_runtime_net_close(),
            ThreadSpawn => self.emit_runtime_thread_spawn(),
            ThreadStart => self.emit_runtime_thread_start(),
            ThreadJoin => self.emit_runtime_thread_join(),
            Env => self.emit_runtime_env(),
            Popcount => {
                self.targets.insert(target, self.code.len());
                let pos = self.emit_popcount_helper(0);
                self.bss_fixups.push((pos, self.popcount_offset));
            }
        }
    }

    fn bind(&mut self, patch_pos: usize) {
        let here = self.code.len();
        self.patch_rel32_unchecked(patch_pos, here);
    }

    fn jump_to(&mut self, patch_pos: usize, target: usize) {
        self.patch_rel32_unchecked(patch_pos, target);
    }

    pub(super) fn bss_reserve(&mut self, bytes: u32) -> u32 {
        let off = self.bss_size;
        self.bss_size += (bytes + 7) & !7;
        off
    }

    fn emit_lea_bss(&mut self, dst: Reg, off: u32) {
        let pos = self.emit_lea_rip(dst);
        self.bss_fixups.push((pos, off));
    }

    pub(super) fn emit_lea_code(&mut self, dst: Reg, target: CallTarget) {
        let pos = self.emit_lea_rip(dst);
        self.call_fixups.push((pos, target));
    }

    fn emit_set_stack(&mut self, off: i32, value: i64) {
        self.emit_mov_reg_imm64(RAX, value);
        self.emit_store_reg_disp(RSP, off, RAX, MemWidth::I64);
    }

    fn emit_runtime_fd_handle(&mut self) {
        let frame = self.emit_enter(CallTarget::FdHandle, 32, &[]);
        self.emit(&[0x48, 0x83, 0xf9, 0x02]);
        let raw = self.emit_jcc_placeholder(JA);
        self.emit_mov_reg_imm64(RAX, -10);
        self.emit(&[0x48, 0x29, 0xc8]);
        self.emit_mov_reg_reg(RCX, RAX);
        self.emit_iat_call("GetStdHandle");
        let done = self.emit_jmp_placeholder();
        self.bind(raw);
        self.emit_mov_reg_reg(RAX, RCX);
        self.bind(done);
        self.emit_epilogue(&frame);
    }

    fn emit_runtime_error(&mut self, target: CallTarget, dll: &'static str, symbol: &str) {
        let frame = self.emit_enter(target, 32, &[]);
        self.emit_import_call(dll, symbol);
        self.emit(&[0x89, 0xc0, 0x48, 0x85, 0xc0]);
        let nonzero = self.emit_jnz_placeholder();
        self.emit_mov_reg_imm64(RAX, 1);
        self.bind(nonzero);
        self.emit(&[0x48, 0xf7, 0xd8]);
        self.emit_epilogue(&frame);
    }

    fn emit_create_file_call(&mut self) {
        self.emit_store_reg_disp(RSP, 0x20, RSI, MemWidth::I64);
        self.emit_set_stack(0x28, FILE_ATTRIBUTE_NORMAL);
        self.emit_set_stack(0x30, 0);
        self.emit_lea_reg_disp(RCX, RSP, 0x40);
        self.emit_mov_reg_reg(RDX, R12);
        self.emit_mov_reg_imm64(R8, FILE_SHARE_ALL);
        self.emit_mov_reg_imm64(R9, 0);
        self.emit_iat_call("CreateFileW");
        self.emit(&[0x48, 0x83, 0xf8, 0xff]);
    }

    fn emit_test_rbx(&mut self, mask: u32) {
        self.emit(&[0x48, 0xf7, 0xc3]);
        self.emit_u32(mask);
    }

    fn emit_runtime_fs_open(&mut self) {
        let frame = self.emit_enter(CallTarget::FsOpen, files::PATH_FRAME, &[RBX, RSI, RDI, R12]);
        self.emit_mov_reg_reg(RBX, R8);
        let bad_path = self.emit_wide_path();

        self.emit_mov_reg_reg(RAX, RBX);
        self.emit_mov_reg_imm64(RCX, !(O_ACCMODE | i64::from(O_CREAT | O_TRUNC | O_APPEND)));
        self.emit(&[0x48, 0x21, 0xc8]);
        let unknown_flag = self.emit_jnz_placeholder();
        self.emit_mov_reg_reg(RAX, RBX);
        self.emit(&[0x83, 0xe0, 0x03, 0x83, 0xf8, 0x03]);
        let bad_mode = self.emit_jz_placeholder();
        self.emit_mov_reg_reg(RDI, RAX);

        self.emit_mov_reg_imm64(R12, GENERIC_READ);
        self.emit(&[0x48, 0x83, 0xff, 0x01]);
        let not_write = self.emit_jnz_placeholder();
        self.emit_mov_reg_imm64(R12, GENERIC_WRITE);
        self.bind(not_write);
        self.emit(&[0x48, 0x83, 0xff, 0x02]);
        let not_both = self.emit_jnz_placeholder();
        self.emit_mov_reg_imm64(R12, GENERIC_READ | GENERIC_WRITE);
        self.bind(not_both);

        self.emit_mov_reg_imm64(RSI, OPEN_EXISTING);
        self.emit_test_rbx(O_CREAT);
        let no_creat = self.emit_jz_placeholder();
        self.emit_mov_reg_imm64(RSI, OPEN_ALWAYS);
        self.bind(no_creat);
        self.emit_test_rbx(O_TRUNC);
        let no_trunc = self.emit_jz_placeholder();
        self.emit(&[0x48, 0x85, 0xff]);
        let read_only_trunc = self.emit_jz_placeholder();
        self.emit_mov_reg_imm64(RSI, TRUNCATE_EXISTING);
        self.emit_test_rbx(O_CREAT);
        let truncate_only = self.emit_jz_placeholder();
        self.emit_mov_reg_imm64(RSI, CREATE_ALWAYS);
        self.bind(truncate_only);
        self.bind(no_trunc);

        self.emit_test_rbx(O_APPEND);
        let plain = self.emit_jz_placeholder();
        self.emit(&[0x48, 0x85, 0xff]);
        let append_read_only = self.emit_jz_placeholder();
        self.emit_test_rbx(O_TRUNC);
        let no_pre_truncate = self.emit_jz_placeholder();
        self.emit_create_file_call();
        let truncate_failed = self.emit_jz_placeholder();
        self.emit_mov_reg_reg(RCX, RAX);
        self.emit_iat_call("CloseHandle");
        self.emit_mov_reg_imm64(RSI, OPEN_EXISTING);
        self.bind(no_pre_truncate);
        self.emit(&[0x41, 0x81, 0xe4]);
        self.emit_u32(GENERIC_READ as u32);
        self.emit(&[0x41, 0x81, 0xcc]);
        self.emit_u32(APPEND_ACCESS);

        self.bind(plain);
        self.bind(append_read_only);
        self.emit_create_file_call();
        let open_failed = self.emit_jz_placeholder();
        let opened = self.emit_jmp_placeholder();

        self.bind(truncate_failed);
        self.bind(open_failed);
        self.emit_call_target(CallTarget::LastError);
        let failed = self.emit_jmp_placeholder();

        self.bind(unknown_flag);
        self.bind(bad_mode);
        self.bind(read_only_trunc);
        self.emit_mov_reg_imm64(RAX, -ERROR_INVALID_PARAMETER);

        self.bind(opened);
        self.bind(failed);
        self.bind(bad_path);
        self.emit_epilogue(&frame);
    }

    fn emit_clamp_rbx(&mut self, max: i64) {
        self.emit_mov_reg_imm64(RAX, max);
        self.emit(&[0x48, 0x39, 0xc3]);
        let fits = self.emit_jcc_placeholder(JBE);
        self.emit_mov_reg_reg(RBX, RAX);
        self.bind(fits);
    }

    fn emit_runtime_fs_transfer(
        &mut self,
        target: CallTarget,
        symbol: &'static str,
        is_read: bool,
    ) {
        let frame = self.emit_enter(target, 48, &[RBX, RSI, RDI]);
        self.emit_mov_reg_reg(RSI, RDX);
        self.emit_mov_reg_reg(RBX, R8);
        self.emit(&[0x48, 0x85, 0xdb]);
        let negative = self.emit_jcc_placeholder(JS);
        self.emit_call_target(CallTarget::FdHandle);
        self.emit_mov_reg_reg(RDI, RAX);
        self.emit_clamp_rbx(0x7FFF_F000);
        self.emit_set_stack(0x20, 0);
        self.emit_set_stack(0x28, 0);
        self.emit_mov_reg_reg(RCX, RDI);
        self.emit_mov_reg_reg(RDX, RSI);
        self.emit_mov_reg_reg(R8, RBX);
        self.emit_lea_reg_disp(R9, RSP, 0x28);
        self.emit_iat_call(symbol);
        self.emit(&[0x85, 0xc0]);
        let failed = self.emit_jz_placeholder();
        self.emit_load_reg_disp(RAX, RSP, 0x28, MemWidth::U32);
        let ok = self.emit_jmp_placeholder();

        self.bind(failed);
        let eof = if is_read {
            self.emit_iat_call("GetLastError");
            self.emit(&[0x83, 0xf8, ERROR_BROKEN_PIPE]);
            let pipe = self.emit_jz_placeholder();
            self.emit(&[0x83, 0xf8, ERROR_HANDLE_EOF]);
            let end = self.emit_jz_placeholder();
            Some((pipe, end))
        } else {
            None
        };
        self.emit_call_target(CallTarget::LastError);
        let errored = self.emit_jmp_placeholder();

        if let Some((pipe, end)) = eof {
            self.bind(pipe);
            self.bind(end);
            self.emit(&[0x31, 0xc0]);
        }
        let at_eof = self.emit_jmp_placeholder();

        self.bind(negative);
        self.emit_mov_reg_imm64(RAX, -ERROR_INVALID_PARAMETER);

        self.bind(ok);
        self.bind(errored);
        self.bind(at_eof);
        self.emit_epilogue(&frame);
    }

    fn emit_runtime_fs_close(&mut self) {
        let frame = self.emit_enter(CallTarget::FsClose, 32, &[]);
        self.emit_call_target(CallTarget::FdHandle);
        self.emit_mov_reg_reg(RCX, RAX);
        self.emit_iat_call("CloseHandle");
        self.emit(&[0x85, 0xc0]);
        let failed = self.emit_jz_placeholder();
        self.emit(&[0x31, 0xc0]);
        let done = self.emit_jmp_placeholder();
        self.bind(failed);
        self.emit_call_target(CallTarget::LastError);
        self.bind(done);
        self.emit_epilogue(&frame);
    }

    fn emit_runtime_net_startup(&mut self) {
        let state = self.bss_reserve(4);
        let frame = self.emit_enter(CallTarget::NetStartup, 0x220, &[RBX]);
        self.emit_lea_bss(RBX, state);
        let retry = self.code.len();
        self.emit(&[0x8b, 0x03, 0x83, 0xf8, 0x02]);
        let ready = self.emit_jz_placeholder();
        self.emit(&[
            0x31, 0xc0, 0xb9, 0x01, 0x00, 0x00, 0x00, 0xf0, 0x0f, 0xb1, 0x0b,
        ]);
        let contended = self.emit_jnz_placeholder();
        self.emit_mov_reg_imm64(RCX, 0x0202);
        self.emit_lea_reg_disp(RDX, RSP, 0x20);
        self.emit_import_call(WS2_32, "WSAStartup");
        self.emit(&[0x85, 0xc0]);
        let failed = self.emit_jnz_placeholder();
        self.emit(&[0xc7, 0x03, 0x02, 0x00, 0x00, 0x00]);
        self.bind(ready);
        self.emit(&[0x31, 0xc0]);
        let ok = self.emit_jmp_placeholder();

        self.bind(contended);
        self.emit(&[0xf3, 0x90]);
        let again = self.emit_jmp_placeholder();
        self.jump_to(again, retry);

        self.bind(failed);
        self.emit(&[0xc7, 0x03, 0x00, 0x00, 0x00, 0x00]);
        self.emit(&[0x89, 0xc0, 0x48, 0xf7, 0xd8]);
        self.bind(ok);
        self.emit_epilogue(&frame);
    }

    fn emit_start_or_return(&mut self) -> usize {
        self.emit_call_target(CallTarget::NetStartup);
        self.emit(&[0x48, 0x85, 0xc0]);
        self.emit_jcc_placeholder(JS)
    }

    fn emit_socket_call(&mut self) -> usize {
        self.emit_mov_reg_imm64(RCX, 2);
        self.emit_mov_reg_imm64(RDX, 1);
        self.emit_mov_reg_imm64(R8, 6);
        self.emit_import_call(WS2_32, "socket");
        self.emit(&[0x48, 0x83, 0xf8, 0xff]);
        let failed = self.emit_jz_placeholder();
        self.emit_mov_reg_reg(RBX, RAX);
        failed
    }

    fn emit_loopback_or_peer_port(&mut self, port: Reg) {
        self.emit_set_stack(0x30, 0);
        self.emit_set_stack(0x38, 0);
        self.emit(&[0x66, 0xc7, 0x44, 0x24, 0x30, 0x02, 0x00]);
        self.emit_mov_reg_reg(RAX, port);
        self.emit(&[0x86, 0xe0, 0x66, 0x89, 0x44, 0x24, 0x32]);
    }

    fn emit_address_call(&mut self, symbol: &'static str) -> usize {
        self.emit_mov_reg_reg(RCX, RBX);
        self.emit_lea_reg_disp(RDX, RSP, 0x30);
        self.emit_mov_reg_imm64(R8, 16);
        self.emit_import_call(WS2_32, symbol);
        self.emit(&[0x85, 0xc0]);
        self.emit_jnz_placeholder()
    }

    fn emit_close_after_error(&mut self) {
        self.emit_call_target(CallTarget::WsaError);
        self.emit_mov_reg_reg(R12, RAX);
        self.emit_mov_reg_reg(RCX, RBX);
        self.emit_import_call(WS2_32, "closesocket");
        self.emit_mov_reg_reg(RAX, R12);
    }

    fn emit_runtime_net_listen(&mut self) {
        let frame = self.emit_enter(CallTarget::NetListen, 0x50, &[RBX, RSI, R12]);
        self.emit_mov_reg_reg(RSI, RCX);
        let not_started = self.emit_start_or_return();
        let no_socket = self.emit_socket_call();

        self.emit_set_stack(0x40, 1);
        self.emit_set_stack(0x20, 4);
        self.emit_mov_reg_reg(RCX, RBX);
        self.emit_mov_reg_imm64(RDX, SOL_SOCKET);
        self.emit_mov_reg_imm64(R8, SO_EXCLUSIVEADDRUSE);
        self.emit_lea_reg_disp(R9, RSP, 0x40);
        self.emit_import_call(WS2_32, "setsockopt");
        self.emit(&[0x85, 0xc0]);
        let option_failed = self.emit_jnz_placeholder();

        self.emit_loopback_or_peer_port(RSI);
        self.emit(&[0xc7, 0x44, 0x24, 0x34, 0x7f, 0x00, 0x00, 0x01]);
        let bind_failed = self.emit_address_call("bind");

        self.emit_mov_reg_reg(RCX, RBX);
        self.emit_mov_reg_imm64(RDX, 16);
        self.emit_import_call(WS2_32, "listen");
        self.emit(&[0x85, 0xc0]);
        let listen_failed = self.emit_jnz_placeholder();
        self.emit_mov_reg_reg(RAX, RBX);
        let ok = self.emit_jmp_placeholder();

        self.bind(option_failed);
        self.bind(bind_failed);
        self.bind(listen_failed);
        self.emit_close_after_error();
        let closed = self.emit_jmp_placeholder();

        self.bind(no_socket);
        self.emit_call_target(CallTarget::WsaError);

        self.bind(not_started);
        self.bind(ok);
        self.bind(closed);
        self.emit_epilogue(&frame);
    }

    fn emit_runtime_net_connect(&mut self) {
        let frame = self.emit_enter(CallTarget::NetConnect, 0x40, &[RBX, RSI, RDI, R12]);
        self.emit_mov_reg_reg(RSI, RCX);
        self.emit_mov_reg_reg(RDI, RDX);
        let not_started = self.emit_start_or_return();
        let no_socket = self.emit_socket_call();

        self.emit_loopback_or_peer_port(RDI);
        self.emit_mov_reg_reg(RAX, RSI);
        self.emit(&[0x0f, 0xc8, 0x89, 0x44, 0x24, 0x34]);
        let connect_failed = self.emit_address_call("connect");
        self.emit_mov_reg_reg(RAX, RBX);
        let ok = self.emit_jmp_placeholder();

        self.bind(connect_failed);
        self.emit_close_after_error();
        let closed = self.emit_jmp_placeholder();

        self.bind(no_socket);
        self.emit_call_target(CallTarget::WsaError);

        self.bind(not_started);
        self.bind(ok);
        self.bind(closed);
        self.emit_epilogue(&frame);
    }

    fn emit_runtime_net_accept(&mut self) {
        let frame = self.emit_enter(CallTarget::NetAccept, 32, &[RBX]);
        self.emit_mov_reg_reg(RBX, RCX);
        let not_started = self.emit_start_or_return();
        self.emit_mov_reg_reg(RCX, RBX);
        self.emit_mov_reg_imm64(RDX, 0);
        self.emit_mov_reg_imm64(R8, 0);
        self.emit_import_call(WS2_32, "accept");
        self.emit(&[0x48, 0x83, 0xf8, 0xff]);
        let ok = self.emit_jnz_placeholder();
        self.emit_call_target(CallTarget::WsaError);
        self.bind(not_started);
        self.bind(ok);
        self.emit_epilogue(&frame);
    }

    fn emit_runtime_net_transfer(&mut self, target: CallTarget, symbol: &'static str) {
        let frame = self.emit_enter(target, 32, &[RBX, RSI, RDI]);
        self.emit_mov_reg_reg(RSI, RCX);
        self.emit_mov_reg_reg(RDI, RDX);
        self.emit_mov_reg_reg(RBX, R8);
        self.emit(&[0x48, 0x85, 0xdb]);
        let negative = self.emit_jcc_placeholder(JS);
        self.emit_clamp_rbx(0x7FFF_FFFF);
        let not_started = self.emit_start_or_return();
        self.emit_mov_reg_reg(RCX, RSI);
        self.emit_mov_reg_reg(RDX, RDI);
        self.emit_mov_reg_reg(R8, RBX);
        self.emit_mov_reg_imm64(R9, 0);
        self.emit_import_call(WS2_32, symbol);
        self.emit(&[0x83, 0xf8, 0xff]);
        let failed = self.emit_jz_placeholder();
        self.emit(&[0x89, 0xc0]);
        let ok = self.emit_jmp_placeholder();

        self.bind(failed);
        self.emit_call_target(CallTarget::WsaError);
        let errored = self.emit_jmp_placeholder();

        self.bind(negative);
        self.emit_mov_reg_imm64(RAX, -WSAEINVAL);

        self.bind(not_started);
        self.bind(ok);
        self.bind(errored);
        self.emit_epilogue(&frame);
    }

    fn emit_runtime_sleep(&mut self) {
        let frame = self.emit_enter(CallTarget::SleepMs, 32, &[]);
        self.emit_mov_reg_imm64(RAX, -ERROR_INVALID_PARAMETER);
        self.emit_alu(Alu::Cmp, RCX, Operand::Imm(i32::MAX));
        let invalid = self.emit_jcc_placeholder(JA);
        self.emit_iat_call("Sleep");
        self.emit_mov_reg_imm64(RAX, 0);
        self.bind(invalid);
        self.emit_epilogue(&frame);
    }

    fn emit_runtime_timeout(&mut self, target: CallTarget) {
        let poll = target == CallTarget::NetPollReadable;
        let frame = self.emit_enter(target, if poll { 48 + 520 } else { 48 }, &[RBX, RSI]);
        self.emit_mov_reg_imm64(RAX, -WSAEINVAL);
        self.emit_alu(Alu::Cmp, RDX, Operand::Imm(i32::MAX));
        let invalid = self.emit_jcc_placeholder(JA);
        self.emit_mov_reg_reg(RBX, RCX);
        self.emit_mov_reg_reg(RSI, RDX);
        let not_started = self.emit_start_or_return();
        if poll {
            self.emit_set_stack(48, 1);
            self.emit_store_reg_disp(RSP, 56, RBX, MemWidth::I64);
            self.emit_mov_reg_reg(RAX, RSI);
            self.emit_mov_reg_imm64(RDX, 0);
            self.emit_mov_reg_imm64(RCX, 1000);
            self.emit(&[0xf7, 0xf1]);
            self.emit_mul(RDX, Operand::Reg(RDX), Operand::Imm(1000));
            self.emit_store_reg_disp(RSP, 40, RAX, MemWidth::U32);
            self.emit_store_reg_disp(RSP, 44, RDX, MemWidth::U32);
            self.emit_lea_reg_disp(RAX, RSP, 40);
            self.emit_store_reg_disp(RSP, 32, RAX, MemWidth::I64);
            self.emit_mov_reg_imm64(RCX, 0);
            self.emit_lea_reg_disp(RDX, RSP, 48);
            self.emit_mov_reg_imm64(R8, 0);
            self.emit_mov_reg_imm64(R9, 0);
            self.emit_import_call(WS2_32, "select");
        } else {
            self.emit_set_stack(32, 4);
            self.emit_store_reg_disp(RSP, 40, RSI, MemWidth::U32);
            self.emit_mov_reg_reg(RCX, RBX);
            self.emit_mov_reg_imm64(RDX, SOL_SOCKET);
            self.emit_mov_reg_imm64(
                R8,
                if target == CallTarget::NetSetReadTimeout {
                    SO_RCVTIMEO
                } else {
                    SO_SNDTIMEO
                },
            );
            self.emit_lea_reg_disp(R9, RSP, 40);
            self.emit_import_call(WS2_32, "setsockopt");
        }
        self.emit(&[0x89, 0xc0, 0x85, 0xc0]);
        let ok = self.emit_jcc_placeholder(0x89);
        self.emit_call_target(CallTarget::WsaError);
        self.bind(ok);
        self.bind(not_started);
        self.bind(invalid);
        self.emit_epilogue(&frame);
    }

    fn emit_runtime_net_close(&mut self) {
        let frame = self.emit_enter(CallTarget::NetClose, 32, &[RBX]);
        self.emit_mov_reg_reg(RBX, RCX);
        let not_started = self.emit_start_or_return();
        self.emit_mov_reg_reg(RCX, RBX);
        self.emit_import_call(WS2_32, "closesocket");
        self.emit(&[0x85, 0xc0]);
        let ok = self.emit_jz_placeholder();
        self.emit_call_target(CallTarget::WsaError);
        let errored = self.emit_jmp_placeholder();
        self.bind(ok);
        self.emit(&[0x31, 0xc0]);
        self.bind(not_started);
        self.bind(errored);
        self.emit_epilogue(&frame);
    }

    pub(super) fn emit_virtual_alloc(&mut self) {
        self.emit_mov_reg_imm64(RCX, 0);
        self.emit_mov_reg_imm64(R8, MEM_COMMIT_RESERVE);
        self.emit_mov_reg_imm64(R9, PAGE_READWRITE);
        self.emit_iat_call("VirtualAlloc");
        self.emit(&[0x48, 0x85, 0xc0]);
    }

    fn emit_virtual_release(&mut self, ptr: Reg) {
        self.emit_mov_reg_reg(RCX, ptr);
        self.emit_mov_reg_imm64(RDX, 0);
        self.emit_mov_reg_imm64(R8, MEM_RELEASE);
        self.emit_iat_call("VirtualFree");
    }

    fn emit_runtime_thread_spawn(&mut self) {
        let frame = self.emit_enter(CallTarget::ThreadSpawn, 48, &[RBX, RSI, RDI, R12]);
        self.emit_mov_reg_reg(RSI, RCX);
        self.emit_mov_reg_reg(RDI, RDX);
        self.emit_mov_reg_imm64(RDX, 32);
        self.emit_virtual_alloc();
        let no_control = self.emit_jz_placeholder();
        self.emit_mov_reg_reg(RBX, RAX);
        self.emit_store_reg_disp(RBX, 0, RSI, MemWidth::I64);
        self.emit_store_reg_disp(RBX, 8, RDI, MemWidth::I64);

        self.emit_set_stack(0x20, STACK_SIZE_PARAM_IS_A_RESERVATION);
        self.emit_set_stack(0x28, 0);
        self.emit_mov_reg_imm64(RCX, 0);
        self.emit_mov_reg_imm64(RDX, THREAD_STACK_RESERVE);
        self.emit_lea_code(R8, CallTarget::ThreadStart);
        self.emit_mov_reg_reg(R9, RBX);
        self.emit_iat_call("CreateThread");
        self.emit(&[0x48, 0x85, 0xc0]);
        let no_thread = self.emit_jz_placeholder();
        self.emit_store_reg_disp(RBX, 24, RAX, MemWidth::I64);
        self.emit_mov_reg_reg(RAX, RBX);
        let ok = self.emit_jmp_placeholder();

        self.bind(no_thread);
        self.emit_call_target(CallTarget::LastError);
        self.emit_mov_reg_reg(R12, RAX);
        self.emit_virtual_release(RBX);
        self.emit_mov_reg_reg(RAX, R12);
        let released = self.emit_jmp_placeholder();

        self.bind(no_control);
        self.emit_call_target(CallTarget::LastError);

        self.bind(ok);
        self.bind(released);
        self.emit_epilogue(&frame);
    }

    fn emit_runtime_thread_start(&mut self) {
        let frame = self.emit_enter(CallTarget::ThreadStart, 32, &[RBX]);
        self.emit_mov_reg_reg(RBX, RCX);
        self.emit_load_reg_disp(RCX, RBX, 8, MemWidth::I64);
        self.emit(&[0xff, 0x13]);
        self.emit_store_reg_disp(RBX, 16, RAX, MemWidth::I64);
        self.emit(&[0x31, 0xc0]);
        self.emit_epilogue(&frame);
    }

    fn emit_runtime_thread_join(&mut self) {
        let frame = self.emit_enter(CallTarget::ThreadJoin, 32, &[RBX, R12]);
        self.emit_mov_reg_reg(RBX, RCX);
        self.emit_load_reg_disp(RCX, RBX, 24, MemWidth::I64);
        self.emit_mov_reg_imm64(RDX, 0xFFFF_FFFF);
        self.emit_iat_call("WaitForSingleObject");
        self.emit(&[0x85, 0xc0, 0x74, 0x02, 0x0f, 0x0b]);
        self.emit_load_reg_disp(RCX, RBX, 24, MemWidth::I64);
        self.emit_iat_call("CloseHandle");
        self.emit_load_reg_disp(R12, RBX, 16, MemWidth::I64);
        self.emit_virtual_release(RBX);
        self.emit_mov_reg_reg(RAX, R12);
        self.emit_epilogue(&frame);
    }

    fn emit_runtime_env(&mut self) {
        const KEY: i32 = 64;
        const KEY_LIMIT: i32 = 255;
        const VALUE: i32 = KEY + 2 * (KEY_LIMIT + 1);
        const FRAME: u32 = (VALUE + 2 * strings::MAX_WCHARS) as u32;

        let head = self.bss_reserve(8);
        let frame = self.emit_enter(CallTarget::Env, FRAME, &[RBX, RSI, RDI, R12]);
        self.emit_mov_reg_reg(RSI, RCX);
        self.emit_mov_reg_reg(RBX, RDX);
        self.emit_lea_reg_disp(RAX, RBX, -1);
        self.emit_alu(Alu::Cmp, RAX, Operand::Imm(KEY_LIMIT - 1));
        let bad_length = self.emit_jcc_placeholder(JA);

        self.emit_mov_reg_imm64(RCX, 0);
        let scan = self.code.len();
        self.emit(&[0x8a, 0x04, 0x0e, 0x84, 0xc0]);
        let nul_in_key = self.emit_jz_placeholder();
        self.emit(&[0x3c, b'=']);
        let equals_in_key = self.emit_jz_placeholder();
        self.emit_alu(Alu::Add, RCX, Operand::Imm(1));
        self.emit_alu(Alu::Cmp, RCX, Operand::Reg(RBX));
        let more = self.emit_jcc_placeholder(JB);
        self.jump_to(more, scan);

        self.emit_mov_reg_reg(R8, RSI);
        self.emit_mov_reg_reg(R9, RBX);
        self.emit_lea_reg_disp(RDI, RSP, KEY);
        self.emit_utf16(RDI, KEY_LIMIT);
        let invalid_key = self.emit_jz_placeholder();
        self.emit_memory(true, &[0x8d], RDX, RDI, Some((RAX, 1)), 0);
        self.emit_mov_reg_imm64(RAX, 0);
        self.emit_store_reg_disp(RDX, 0, RAX, MemWidth::U16);

        let retry = self.code.len();
        self.emit_mov_reg_reg(RCX, RDI);
        self.emit_lea_reg_disp(RDX, RSP, VALUE);
        self.emit_mov_reg_imm64(R8, strings::MAX_WCHARS.into());
        self.emit_iat_call("GetEnvironmentVariableW");
        self.emit(&[0x89, 0xc0, 0x85, 0xc0]);
        let nonempty = self.emit_jnz_placeholder();
        self.emit_mov_reg_reg(RCX, RDI);
        self.emit_mov_reg_imm64(RDX, 0);
        self.emit_mov_reg_imm64(R8, 0);
        self.emit_iat_call("GetEnvironmentVariableW");
        self.emit(&[0x89, 0xc0, 0x85, 0xc0]);
        let unset = self.emit_jz_placeholder();
        self.emit_alu(Alu::Sub, RAX, Operand::Imm(1));
        let changed = self.emit_jnz_placeholder();
        self.jump_to(changed, retry);
        self.emit_store_reg_disp(RSP, VALUE, RAX, MemWidth::U16);

        self.bind(nonempty);
        self.emit_alu(Alu::Cmp, RAX, Operand::Imm(strings::MAX_WCHARS));
        let too_long = self.emit_jcc_placeholder(JAE);
        self.emit_memory(true, &[0x8d], RDI, RAX, Some((RAX, 1)), 1);
        self.emit_memory(true, &[0x8d], RDX, RDI, Some((RBX, 0)), 25);
        self.emit_virtual_alloc();
        self.emit(&[0x75, 0x02, 0x0f, 0x0b]);
        self.emit_mov_reg_reg(R12, RAX);
        self.emit_store_reg_disp(R12, 8, RBX, MemWidth::I64);
        self.emit_mov_reg_reg(R10, RDI);
        self.emit_lea_reg_disp(RDI, R12, 24);
        self.emit_mov_reg_reg(RCX, RBX);
        self.emit(&[0xfc, 0xf3, 0xa4]);
        self.emit_lea_reg_disp(RDI, RDI, 1);
        self.emit_lea_reg_disp(R8, RSP, VALUE);
        self.emit_mov_reg_imm64(R9, -1);
        self.emit_utf8(RDI, R10);
        let invalid_value = self.emit_jz_placeholder();
        self.emit_lea_reg_disp(RDI, RAX, -1);
        self.emit_store_reg_disp(R12, 16, RDI, MemWidth::I64);

        self.emit_lea_bss(RAX, head);
        self.emit(&[0x48, 0x8b, 0x00]);
        let search = self.code.len();
        self.emit(&[0x48, 0x85, 0xc0]);
        let not_cached = self.emit_jz_placeholder();
        self.emit(&[0x48, 0x39, 0x58, 0x08]);
        let other_key_length = self.emit_jnz_placeholder();
        self.emit(&[0x48, 0x39, 0x78, 0x10]);
        let other_value_length = self.emit_jnz_placeholder();
        self.emit(&[0x4c, 0x8d, 0x4c, 0x3b, 0x01, 0x45, 0x31, 0xc0]);
        let compare = self.code.len();
        self.emit(&[0x42, 0x8a, 0x4c, 0x00, 0x18, 0x43, 0x3a, 0x4c, 0x04, 0x18]);
        let differs = self.emit_jnz_placeholder();
        self.emit(&[0x49, 0xff, 0xc0, 0x4d, 0x39, 0xc8]);
        let next_byte = self.emit_jcc_placeholder(JB);
        self.jump_to(next_byte, compare);
        self.emit_mov_reg_reg(RSI, RAX);
        self.emit_virtual_release(R12);
        self.emit_mov_reg_reg(RAX, RSI);
        let cached = self.emit_jmp_placeholder();

        self.bind(other_key_length);
        self.bind(other_value_length);
        self.bind(differs);
        self.emit(&[0x48, 0x8b, 0x00]);
        let next_node = self.emit_jmp_placeholder();
        self.jump_to(next_node, search);

        self.bind(not_cached);
        self.emit_lea_bss(RCX, head);
        let publish = self.code.len();
        self.emit(&[
            0x48, 0x8b, 0x01, 0x49, 0x89, 0x04, 0x24, 0xf0, 0x4c, 0x0f, 0xb1, 0x21,
        ]);
        let raced = self.emit_jnz_placeholder();
        self.jump_to(raced, publish);
        self.emit_mov_reg_reg(RAX, R12);

        self.bind(cached);
        self.emit(&[0x48, 0x8d, 0x44, 0x18, 0x19]);
        self.emit_mov_reg_reg(RDX, RDI);
        let found = self.emit_jmp_placeholder();

        self.bind(invalid_value);
        self.emit_virtual_release(R12);
        self.bind(invalid_key);
        self.bind(too_long);
        self.bind(bad_length);
        self.bind(nul_in_key);
        self.bind(equals_in_key);
        self.bind(unset);
        self.emit(&[0x31, 0xc0]);
        self.emit_mov_reg_imm64(RDX, -1);

        self.bind(found);
        self.emit_epilogue(&frame);
    }
}
