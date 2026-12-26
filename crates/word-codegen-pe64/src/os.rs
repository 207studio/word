use super::*;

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
const JG: u8 = 0x8f;

const FS_KINDS: [IntrinsicKind; 3] = [
    IntrinsicKind::FsRead,
    IntrinsicKind::FsWrite,
    IntrinsicKind::FsClose,
];

const NET_KINDS: [IntrinsicKind; 6] = [
    IntrinsicKind::NetTcpListen,
    IntrinsicKind::NetTcpAccept,
    IntrinsicKind::NetTcpConnect,
    IntrinsicKind::NetSend,
    IntrinsicKind::NetRecv,
    IntrinsicKind::NetClose,
];

pub(super) fn add_os_imports(
    module: &IrModule,
    kernel32: &mut Vec<&'static str>,
) -> Vec<&'static str> {
    let mut need = |used: bool, names: &[&'static str]| {
        if used {
            for &name in names {
                if !kernel32.contains(&name) {
                    kernel32.push(name);
                }
            }
        }
    };
    let uses = |kind| module.uses_intrinsic(kind);
    need(
        uses(IntrinsicKind::FsOpen),
        &["CreateFileA", "CloseHandle", "GetLastError"],
    );
    need(
        module.uses_any_intrinsic(&FS_KINDS),
        &["GetStdHandle", "GetLastError"],
    );
    need(uses(IntrinsicKind::FsRead), &["ReadFile"]);
    need(uses(IntrinsicKind::FsWrite), &["WriteFile"]);
    need(uses(IntrinsicKind::FsClose), &["CloseHandle"]);
    need(
        uses(IntrinsicKind::ThreadSpawn),
        &[
            "VirtualAlloc",
            "VirtualFree",
            "CreateThread",
            "GetLastError",
        ],
    );
    need(
        uses(IntrinsicKind::ThreadJoin),
        &["WaitForSingleObject", "CloseHandle", "VirtualFree"],
    );
    need(
        module.uses_any_intrinsic(&[IntrinsicKind::OsEnvLen, IntrinsicKind::OsEnv]),
        &["GetEnvironmentVariableA", "VirtualAlloc", "VirtualFree"],
    );

    let mut ws2: Vec<&'static str> = Vec::new();
    let mut need_ws2 = |used: bool, names: &[&'static str]| {
        if used {
            for &name in names {
                if !ws2.contains(&name) {
                    ws2.push(name);
                }
            }
        }
    };
    need_ws2(
        module.uses_any_intrinsic(&NET_KINDS),
        &["WSAStartup", "WSAGetLastError"],
    );
    need_ws2(
        uses(IntrinsicKind::NetTcpListen),
        &["socket", "setsockopt", "bind", "listen", "closesocket"],
    );
    need_ws2(uses(IntrinsicKind::NetTcpAccept), &["accept"]);
    need_ws2(
        uses(IntrinsicKind::NetTcpConnect),
        &["socket", "connect", "closesocket"],
    );
    need_ws2(uses(IntrinsicKind::NetSend), &["send"]);
    need_ws2(uses(IntrinsicKind::NetRecv), &["recv"]);
    need_ws2(uses(IntrinsicKind::NetClose), &["closesocket"]);
    ws2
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
                self.emit_memmove(args, layout)?;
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
                let prefix = rex(true, false, false, base.ext);
                if kind == IntrinsicKind::AtomicStore {
                    self.emit(&[prefix, 0x87]);
                } else {
                    self.emit(&[0xf0, prefix, 0x0f, 0xc1]);
                }
                self.emit_mem_operand(RAX, base, 0);
            }
            IntrinsicKind::AtomicCas => {
                expect_args(kind, args, 3)?;
                let base = self.emit_input(args[0], RCX, layout)?;
                self.emit_load_val(RAX, args[1], layout)?;
                let new = self.emit_input(args[2], RDX, layout)?;
                self.emit(&[0xf0, rex(true, new.ext, false, base.ext), 0x0f, 0xb1]);
                self.emit_mem_operand(new, base, 0);
            }
            IntrinsicKind::SyncWait => {
                expect_args(kind, args, 2)?;
                self.emit_load_val(RCX, args[0], layout)?;
                let expected = self.emit_input(args[1], RAX, layout)?;
                let disp = (WAIT_COMPARE_SLOT * 8) as i32;
                self.emit_store_reg_disp(RSP, disp, expected, MemWidth::U32);
                self.emit_lea_disp(RDX, RSP, disp);
                self.emit_mov_reg_imm64(R8, 4);
                self.emit_mov_reg_imm64(R9, 0);
                self.emit_import_call(NTDLL, RTL_WAIT);
            }
            IntrinsicKind::SyncWakeOne => {
                expect_args(kind, args, 1)?;
                self.emit_load_val(RCX, args[0], layout)?;
                self.emit_import_call(NTDLL, RTL_WAKE_ONE);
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
                let (target, arity) = match kind {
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
                    other => {
                        return Err(format!(
                            "codegen (pe64): intrinsic {other:?} is not supported on Windows PE32+ target"
                        ));
                    }
                };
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

    fn emit_memmove(&mut self, args: &[ValueId], layout: &FnLayout) -> Result<(), String> {
        self.emit_load_val(RAX, args[0], layout)?;
        self.emit_load_val(RDX, args[1], layout)?;
        self.emit_load_val(RCX, args[2], layout)?;
        self.emit_mov_reg_reg(R10, RSI);
        self.emit_mov_reg_reg(R11, RDI);
        self.emit_mov_reg_reg(RDI, RAX);
        self.emit_mov_reg_reg(RSI, RDX);
        self.emit(&[0x48, 0x39, 0xf7]);
        let forward = self.emit_jcc_placeholder(JBE);
        self.emit(&[0x48, 0x8d, 0x74, 0x0e, 0xff, 0x48, 0x8d, 0x7c, 0x0f, 0xff]);
        self.emit(&[0xfd, 0xf3, 0xa4, 0xfc]);
        let done = self.emit_jmp_placeholder();
        self.bind(forward);
        self.emit(&[0xf3, 0xa4]);
        self.bind(done);
        self.emit_mov_reg_reg(RDI, R11);
        self.emit_mov_reg_reg(RSI, R10);
        Ok(())
    }

    pub(super) fn emit_os_runtime(&mut self, module: &IrModule) {
        let uses = |kind| module.uses_intrinsic(kind);
        if module.uses_any_intrinsic(&FS_KINDS) {
            self.emit_runtime_fd_handle();
        }
        if module.uses_any_intrinsic(&FS_KINDS)
            || uses(IntrinsicKind::FsOpen)
            || uses(IntrinsicKind::ThreadSpawn)
        {
            self.emit_runtime_error(CallTarget::LastError, KERNEL32, "GetLastError");
        }
        if module.uses_any_intrinsic(&NET_KINDS) {
            self.emit_runtime_error(CallTarget::WsaError, WS2_32, "WSAGetLastError");
            self.emit_runtime_net_startup();
        }
        if uses(IntrinsicKind::FsOpen) {
            self.emit_runtime_fs_open();
        }
        if uses(IntrinsicKind::FsRead) {
            self.emit_runtime_fs_transfer(CallTarget::FsRead, "ReadFile", true);
        }
        if uses(IntrinsicKind::FsWrite) {
            self.emit_runtime_fs_transfer(CallTarget::FsWrite, "WriteFile", false);
        }
        if uses(IntrinsicKind::FsClose) {
            self.emit_runtime_fs_close();
        }
        if uses(IntrinsicKind::NetTcpListen) {
            self.emit_runtime_net_listen();
        }
        if uses(IntrinsicKind::NetTcpAccept) {
            self.emit_runtime_net_accept();
        }
        if uses(IntrinsicKind::NetTcpConnect) {
            self.emit_runtime_net_connect();
        }
        if uses(IntrinsicKind::NetSend) {
            self.emit_runtime_net_transfer(CallTarget::NetSend, "send");
        }
        if uses(IntrinsicKind::NetRecv) {
            self.emit_runtime_net_transfer(CallTarget::NetRecv, "recv");
        }
        if uses(IntrinsicKind::NetClose) {
            self.emit_runtime_net_close();
        }
        if uses(IntrinsicKind::ThreadSpawn) {
            self.emit_runtime_thread_spawn();
        }
        if uses(IntrinsicKind::ThreadJoin) {
            self.emit_runtime_thread_join();
        }
        if module.uses_any_intrinsic(&[IntrinsicKind::OsEnvLen, IntrinsicKind::OsEnv]) {
            self.emit_runtime_env();
        }
    }

    fn bind(&mut self, patch_pos: usize) {
        let here = self.code.len();
        self.patch_rel32_unchecked(patch_pos, here);
    }

    fn jump_to(&mut self, patch_pos: usize, target: usize) {
        self.patch_rel32_unchecked(patch_pos, target);
    }

    fn bss_reserve(&mut self, bytes: u32) -> u32 {
        let off = self.bss_size;
        self.bss_size += (bytes + 7) & !7;
        off
    }

    fn emit_lea_bss(&mut self, dst: Reg, off: u32) {
        self.emit(&[
            rex(true, dst.ext, false, false),
            0x8d,
            0x05 | (dst.code << 3),
        ]);
        let pos = self.code.len();
        self.emit_i32(0);
        self.bss_fixups.push((pos, off));
    }

    pub(super) fn emit_lea_code(&mut self, dst: Reg, target: CallTarget) {
        self.emit(&[
            rex(true, dst.ext, false, false),
            0x8d,
            0x05 | (dst.code << 3),
        ]);
        let pos = self.code.len();
        self.emit_i32(0);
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
        self.emit_lea_disp(RCX, RSP, 0x40);
        self.emit_mov_reg_reg(RDX, R12);
        self.emit_mov_reg_imm64(R8, FILE_SHARE_ALL);
        self.emit_mov_reg_imm64(R9, 0);
        self.emit_iat_call("CreateFileA");
        self.emit(&[0x48, 0x83, 0xf8, 0xff]);
    }

    fn emit_test_rbx(&mut self, mask: u32) {
        self.emit(&[0x48, 0xf7, 0xc3]);
        self.emit_u32(mask);
    }

    fn emit_runtime_fs_open(&mut self) {
        let frame = self.emit_enter(CallTarget::FsOpen, 0x1040, &[RBX, RSI, RDI, R12]);
        self.emit_mov_reg_reg(RSI, RCX);
        self.emit_mov_reg_reg(RBX, R8);
        self.emit(&[0x48, 0x85, 0xd2]);
        let negative = self.emit_jcc_placeholder(JS);
        self.emit(&[0x48, 0x81, 0xfa]);
        self.emit_i32(4095);
        let too_long = self.emit_jcc_placeholder(JG);
        self.emit_mov_reg_reg(RCX, RDX);
        self.emit_lea_disp(RDI, RSP, 0x40);
        self.emit(&[0xfc, 0xf3, 0xa4, 0xc6, 0x07, 0x00]);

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

        self.bind(too_long);
        self.emit_mov_reg_imm64(RAX, -ERROR_FILENAME_EXCED_RANGE);
        let rejected = self.emit_jmp_placeholder();

        self.bind(negative);
        self.bind(unknown_flag);
        self.bind(bad_mode);
        self.bind(read_only_trunc);
        self.emit_mov_reg_imm64(RAX, -ERROR_INVALID_PARAMETER);

        self.bind(opened);
        self.bind(failed);
        self.bind(rejected);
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
        self.emit_lea_disp(R9, RSP, 0x28);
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
        self.emit_lea_disp(RDX, RSP, 0x20);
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
        self.emit_lea_disp(RDX, RSP, 0x30);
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
        self.emit_lea_disp(R9, RSP, 0x40);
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

    fn emit_virtual_alloc(&mut self) {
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

    fn emit_env_query(&mut self) {
        self.emit_lea_disp(RCX, RSP, 0x20);
        self.emit_iat_call("GetEnvironmentVariableA");
        self.emit(&[0x85, 0xc0]);
    }

    fn emit_runtime_env(&mut self) {
        let head = self.bss_reserve(8);
        let frame = self.emit_enter(CallTarget::Env, 0x130, &[RBX, RSI, RDI, R12]);
        self.emit_mov_reg_reg(RSI, RCX);
        self.emit_mov_reg_reg(RBX, RDX);
        self.emit(&[0x48, 0x8d, 0x43, 0xff, 0x48, 0x3d, 0xfe, 0x00, 0x00, 0x00]);
        let bad_length = self.emit_jcc_placeholder(JA);

        self.emit(&[0x31, 0xc9]);
        let copy = self.code.len();
        self.emit(&[0x8a, 0x04, 0x0e, 0x84, 0xc0]);
        let nul_in_key = self.emit_jz_placeholder();
        self.emit(&[0x3c, b'=']);
        let equals_in_key = self.emit_jz_placeholder();
        self.emit(&[0x88, 0x44, 0x0c, 0x20, 0x48, 0xff, 0xc1, 0x48, 0x39, 0xd9]);
        let more = self.emit_jcc_placeholder(JB);
        self.jump_to(more, copy);
        self.emit(&[0xc6, 0x44, 0x1c, 0x20, 0x00]);

        let retry = self.code.len();
        self.emit_mov_reg_imm64(RDX, 0);
        self.emit_mov_reg_imm64(R8, 0);
        self.emit_env_query();
        let unset = self.emit_jz_placeholder();
        self.emit_mov_reg_reg(RDI, RAX);
        self.emit_store_reg_disp(RSP, 0x120, RDI, MemWidth::I64);
        self.emit(&[0x48, 0x8d, 0x54, 0x3b, 0x19]);
        self.emit_virtual_alloc();
        self.emit(&[0x75, 0x02, 0x0f, 0x0b]);
        self.emit_mov_reg_reg(R12, RAX);
        self.emit_store_reg_disp(R12, 8, RBX, MemWidth::I64);
        self.emit_lea_disp(RDI, R12, 24);
        self.emit_lea_disp(RSI, RSP, 0x20);
        self.emit_lea_disp(RCX, RBX, 1);
        self.emit(&[0xfc, 0xf3, 0xa4]);
        self.emit_mov_reg_reg(RSI, RDI);
        self.emit_mov_reg_imm64(RDI, 0);
        self.emit(&[0xc6, 0x06, 0x00]);
        self.emit(&[0x48, 0x83, 0xbc, 0x24, 0x20, 0x01, 0x00, 0x00, 0x01]);
        let empty_value = self.emit_jcc_placeholder(JBE);
        self.emit_mov_reg_reg(RDX, RSI);
        self.emit_load_reg_disp(R8, RSP, 0x120, MemWidth::I64);
        self.emit_env_query();
        let vanished = self.emit_jz_placeholder();
        self.emit(&[0x48, 0x3b, 0x84, 0x24, 0x20, 0x01, 0x00, 0x00]);
        let grown = self.emit_jcc_placeholder(JAE);
        self.emit_mov_reg_reg(RDI, RAX);
        self.bind(empty_value);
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

        self.bind(grown);
        self.emit_virtual_release(R12);
        let again = self.emit_jmp_placeholder();

        self.bind(vanished);
        self.emit_virtual_release(R12);

        self.bind(bad_length);
        self.bind(nul_in_key);
        self.bind(equals_in_key);
        self.bind(unset);
        self.emit(&[0x31, 0xc0]);
        self.emit_mov_reg_imm64(RDX, -1);

        self.bind(found);
        self.emit_epilogue(&frame);

        self.jump_to(again, retry);
    }
}
