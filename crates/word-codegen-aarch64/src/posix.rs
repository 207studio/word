use super::*;
use IntrinsicKind as K;

const SYS_GETCWD: u16 = 17;
const SYS_UNLINKAT: u16 = 35;
const SYS_GETDENTS64: u16 = 61;
const SYS_LSEEK: u16 = 62;
const SYS_PPOLL: u16 = 73;
const SYS_NEWFSTATAT: u16 = 79;
const SYS_NANOSLEEP: u16 = 101;
const AT_FDCWD: i64 = -100;
const O_DIRECTORY: u16 = 0x4000;
const POLLIN: u16 = 1;
const POLLHUP: u16 = 16;
const POLLNVAL: u16 = 32;

type Emitter = fn(&mut CodegenAArch64);

const RUNTIME: &[(K, &str, Emitter)] = &[
    (
        K::TimeSleepMs,
        "$rt_sleep_ms",
        CodegenAArch64::emit_sleep_ms,
    ),
    (K::OsCwd, "$rt_cwd", CodegenAArch64::emit_cwd),
    (K::FsSeek, "$rt_seek", CodegenAArch64::emit_seek),
    (K::FsRemoveFile, "$rt_unlink", CodegenAArch64::emit_unlink),
    (K::FsStat, "$rt_stat", CodegenAArch64::emit_stat),
    (K::FsReadDir, "$rt_read_dir", CodegenAArch64::emit_read_dir),
    (
        K::NetSetReadTimeout,
        "$rt_set_timeout",
        CodegenAArch64::emit_set_timeout,
    ),
    (
        K::NetPollReadable,
        "$rt_poll_readable",
        CodegenAArch64::emit_poll_readable,
    ),
    (
        K::MemTryAlloc,
        "$rt_try_alloc",
        CodegenAArch64::emit_try_alloc,
    ),
];

impl CodegenAArch64 {
    pub(super) fn emit_posix_call(&mut self, kind: K) {
        let key = if matches!(kind, K::NetSetReadTimeout | K::NetSetWriteTimeout) {
            let option = match (self.apple_abi, kind == K::NetSetReadTimeout) {
                (true, true) => 0x1006,
                (true, false) => 0x1005,
                (false, true) => 20,
                (false, false) => 21,
            };
            self.emit_u32(enc_movz(X2, option, 0));
            K::NetSetReadTimeout
        } else {
            kind
        };
        let (_, name, _) = RUNTIME.iter().find(|(k, _, _)| *k == key).unwrap();
        self.emit_runtime_call(name);
    }

    pub(super) fn emit_posix_runtime(&mut self) {
        for &(_, name, emit) in RUNTIME {
            if self.runtime_needed.contains(name) {
                self.begin_runtime(name);
                emit(self);
            }
        }
    }

    fn linux_call(&mut self, number: u16) {
        self.emit_u32(enc_movz(X8, number, 0));
        self.emit_u32(enc_svc0());
    }

    fn emit_try_alloc(&mut self) {
        self.enter(0);
        self.emit_u32(enc_sub_imm(X9, X0, 1, false));
        self.emit_u32(enc_lsr_imm(X9, X9, 28));
        self.emit_u32(enc_cmp_imm(X9, 0));
        self.return_unless(COND_EQ, 0);
        if self.apple_abi {
            self.emit_darwin_alloc_body();
        } else {
            self.emit_u32(enc_mov_reg(X1, X0));
            self.emit_linux_mmap();
        }
        self.emit_u32(enc_cmp_imm(X0, 0));
        self.emit_u32(enc_csel(X0, X0, XZR, COND_GT));
        self.emit_epilogue();
    }

    fn check_ms(&mut self, ms: u32) {
        self.emit_u32(enc_lsr_imm(X9, ms, 31));
        self.emit_u32(enc_cmp_imm(X9, 0));
        self.return_unless(COND_EQ, -22);
    }

    fn check_fd(&mut self) {
        self.emit_u32(enc_lsr_imm(X9, X0, 31));
        self.emit_u32(enc_cmp_imm(X9, 0));
        self.return_unless(COND_EQ, -9);
    }

    fn emit_duration(&mut self, ms: u32, units_per_ms: u64) {
        self.emit_u32(enc_movz(X9, 1000, 0));
        self.emit_u32(enc_udiv(X10, ms, X9));
        self.emit_u32(enc_msub(X11, X10, X9, ms));
        self.emit_mov_imm64(X9, units_per_ms);
        self.emit_u32(enc_mul(X11, X11, X9));
        self.emit_u32(enc_str_uimm(X10, SP, 0));
        self.emit_u32(enc_str_uimm(X11, SP, 1));
    }

    fn emit_sleep_ms(&mut self) {
        self.enter(16);
        self.check_ms(X0);
        self.emit_duration(X0, 1_000_000);
        self.emit_u32(enc_mov_sp(X0, SP));
        self.emit_u32(enc_movz(X1, 0, 0));
        if self.apple_abi {
            self.emit_darwin_posix("nanosleep", true);
        } else {
            self.linux_call(SYS_NANOSLEEP);
        }
        self.emit_epilogue();
    }

    fn emit_set_timeout(&mut self) {
        self.enter(16);
        self.check_ms(X1);
        self.check_fd();
        self.emit_duration(X1, 1000);
        self.emit_u32(enc_movz(X1, if self.apple_abi { 0xffff } else { 1 }, 0));
        self.emit_u32(enc_mov_sp(X3, SP));
        self.emit_u32(enc_movz(X4, 16, 0));
        if self.apple_abi {
            self.emit_darwin_posix("setsockopt", true);
        } else {
            self.linux_call(SYS_SETSOCKOPT as u16);
        }
        self.emit_epilogue();
    }

    fn emit_poll_readable(&mut self) {
        self.enter(32);
        self.check_ms(X1);
        self.check_fd();
        self.emit_u32(enc_str_w_uimm(X0, SP, 4));
        self.emit_u32(enc_movz(X9, POLLIN, 0));
        self.emit_u32(enc_str_w_uimm(X9, SP, 5));
        self.emit_u32(enc_add_imm(X0, SP, 16, false));
        if self.apple_abi {
            self.emit_u32(enc_mov_reg(X2, X1));
            self.emit_u32(enc_movz(X1, 1, 0));
            self.emit_darwin_posix("poll", true);
        } else {
            self.emit_duration(X1, 1_000_000);
            self.emit_u32(enc_movz(X1, 1, 0));
            self.emit_u32(enc_mov_sp(X2, SP));
            self.emit_u32(enc_movz(X3, 0, 0));
            self.emit_u32(enc_movz(X4, 8, 0));
            self.linux_call(SYS_PPOLL);
        }
        self.emit_u32(enc_cmp_imm(X0, 0));
        let done = self.emit_b_cond_placeholder(COND_LE);
        self.emit_u32(enc_mem(true, MemWidth::U16, X9, SP, 22).unwrap());
        self.emit_u32(enc_movz(X10, POLLNVAL, 0));
        self.emit_u32(enc_and(X10, X9, X10));
        self.emit_u32(enc_cmp_imm(X10, 0));
        self.return_unless(COND_EQ, -9);
        self.emit_u32(enc_movz(X10, POLLIN | POLLHUP, 0));
        self.emit_u32(enc_and(X10, X9, X10));
        self.emit_u32(enc_cmp_imm(X10, 0));
        self.return_unless(COND_NE, -5);
        self.patch_b_cond(done, COND_LE, self.code.len()).unwrap();
        self.emit_epilogue();
    }

    fn emit_cwd(&mut self) {
        self.enter(4096 + 32);
        self.emit_u32(enc_cmp_imm(X1, 0));
        self.return_unless(COND_GT, -34);
        self.emit_u32(enc_cmp_imm(X0, 0));
        self.return_unless(COND_NE, -22);
        self.emit_u32(enc_str_uimm(X0, SP, OUTPUT));
        self.emit_u32(enc_str_uimm(X1, SP, CAPACITY));
        self.emit_u32(enc_mov_sp(X0, SP));
        self.emit_u32(enc_movz(X1, 4096, 0));
        if self.apple_abi {
            self.emit_extern_call("getcwd");
            let ok = self.emit_cbnz_placeholder(X0);
            self.emit_neg_errno();
            self.emit_epilogue();
            self.patch_cbnz(ok, X0, self.code.len()).unwrap();
            self.emit_strlen_x0_into_x1();
            self.emit_u32(enc_mov_reg(X0, X1));
        } else {
            self.linux_call(SYS_GETCWD);
            self.emit_u32(enc_cmp_imm(X0, 0));
            let ok = self.emit_b_cond_placeholder(COND_GT);
            self.emit_epilogue();
            self.patch_b_cond(ok, COND_GT, self.code.len()).unwrap();
            self.emit_u32(enc_sub_imm(X0, X0, 1, false));
        }
        self.emit_u32(enc_ldr_uimm(X1, SP, CAPACITY));
        self.emit_u32(enc_cmp_reg(X1, X0));
        self.return_unless(COND_GE, -34);
        self.emit_u32(enc_ldr_uimm(X9, SP, OUTPUT));
        self.emit_u32(enc_mov_sp(X10, SP));
        self.emit_u32(enc_mov_reg(X11, X0));
        self.emit_memmove_loop();
        self.emit_epilogue();
    }

    fn emit_seek(&mut self) {
        self.enter(0);
        self.check_fd();
        self.emit_u32(enc_cmp_imm(X2, 2));
        self.return_unless(COND_LS, -22);
        if self.apple_abi {
            self.emit_darwin_posix("lseek", false);
        } else {
            self.linux_call(SYS_LSEEK);
        }
        self.emit_epilogue();
    }

    fn linux_path_args(&mut self) {
        self.emit_mov_imm64(X0, AT_FDCWD as u64);
        self.emit_u32(enc_mov_sp(X1, SP));
    }

    fn emit_unlink(&mut self) {
        self.enter(4096);
        self.emit_path_copy();
        if self.apple_abi {
            self.emit_u32(enc_mov_sp(X0, SP));
            self.emit_darwin_posix("unlink", true);
        } else {
            self.linux_path_args();
            self.emit_u32(enc_movz(X2, 0, 0));
            self.linux_call(SYS_UNLINKAT);
        }
        self.emit_epilogue();
    }

    fn emit_stat(&mut self) {
        const OUT: u32 = (4096 + 144) / 8;
        self.enter(4096 + 160);
        self.emit_u32(enc_cmp_imm(X3, 3));
        self.return_unless(COND_GE, -22);
        self.emit_path_copy();
        self.emit_u32(enc_str_uimm(X2, SP, OUT));
        let (size, mode, mtime) = if self.apple_abi {
            self.emit_u32(enc_mov_sp(X0, SP));
            self.emit_u32(enc_add_imm(X1, SP, 1, true));
            self.emit_darwin_posix("stat", true);
            (96, 4, 48)
        } else {
            self.linux_path_args();
            self.emit_u32(enc_add_imm(X2, SP, 1, true));
            self.emit_u32(enc_movz(X3, 0, 0));
            self.linux_call(SYS_NEWFSTATAT);
            (48, 16, 88)
        };
        let failed = self.emit_cbnz_placeholder(X0);
        self.emit_u32(enc_ldr_uimm(X9, SP, OUT));
        self.emit_u32(enc_add_imm(X10, SP, 1, true));
        self.emit_u32(enc_ldr_uimm(X11, X10, size / 8));
        self.emit_u32(enc_str_uimm(X11, X9, 0));
        self.emit_u32(enc_ldr_uimm(X11, X10, mtime / 8));
        self.emit_u32(enc_str_uimm(X11, X9, 2));
        self.emit_u32(enc_mem(true, MemWidth::U16, X11, X10, mode).unwrap());
        self.emit_u32(enc_lsr_imm(X11, X11, 12));
        self.emit_u32(enc_cmp_imm(X11, 8));
        self.emit_u32(enc_cset(X12, COND_EQ));
        self.emit_u32(enc_cmp_imm(X11, 4));
        self.emit_u32(enc_movz(X13, 2, 0));
        self.emit_u32(enc_csel(X12, X13, X12, COND_EQ));
        self.emit_u32(enc_str_uimm(X12, X9, 1));
        self.patch_cbnz(failed, X0, self.code.len()).unwrap();
        self.emit_epilogue();
    }

    fn emit_read_dir(&mut self) {
        self.enter(4096 + 48);
        self.emit_u32(enc_cmp_imm(X3, 0));
        self.return_unless(COND_GE, -75);
        self.emit_path_copy();
        self.emit_u32(enc_str_uimm(X2, SP, OUTPUT));
        self.emit_u32(enc_str_uimm(X3, SP, CAPACITY));
        self.emit_u32(enc_str_uimm(XZR, SP, WRITTEN));
        if self.apple_abi {
            self.emit_u32(enc_mov_sp(X0, SP));
            self.emit_extern_call("opendir");
            let opened = self.emit_cbnz_placeholder(X0);
            self.emit_neg_errno();
            self.emit_epilogue();
            self.patch_cbnz(opened, X0, self.code.len()).unwrap();
        } else {
            self.linux_path_args();
            self.emit_u32(enc_movz(X2, O_DIRECTORY, 0));
            self.emit_u32(enc_movz(X3, 0, 0));
            self.linux_call(SYS_OPENAT as u16);
            self.emit_u32(enc_cmp_imm(X0, 0));
            let opened = self.emit_b_cond_placeholder(COND_GE);
            self.emit_epilogue();
            self.patch_b_cond(opened, COND_GE, self.code.len()).unwrap();
        }
        self.emit_u32(enc_str_uimm(X0, SP, HANDLE));
        if self.apple_abi {
            self.emit_darwin_entries();
        } else {
            self.emit_linux_entries();
        }
        self.emit_u32(enc_str_uimm(X0, SP, WRITTEN));
        self.emit_u32(enc_ldr_uimm(X0, SP, HANDLE));
        if self.apple_abi {
            self.emit_darwin_posix("closedir", true);
        } else {
            self.linux_call(SYS_CLOSE as u16);
        }
        self.emit_u32(enc_ldr_uimm(X9, SP, WRITTEN));
        self.emit_u32(enc_cmp_imm(X9, 0));
        self.emit_u32(enc_csel(X0, X9, X0, COND_LT));
        self.emit_u32(enc_cmp_imm(X0, 0));
        self.emit_u32(enc_csel(X0, X0, X9, COND_LT));
        self.emit_epilogue();
    }

    fn emit_darwin_entries(&mut self) {
        self.emit_extern_call("__error");
        self.emit_u32(enc_str_uimm(X0, SP, ERRNO));
        let next = self.code.len();
        self.emit_u32(enc_ldr_uimm(X9, SP, ERRNO));
        self.emit_u32(enc_str_w_uimm(XZR, X9, 0));
        self.emit_u32(enc_ldr_uimm(X0, SP, HANDLE));
        self.emit_extern_call("readdir");
        let end = self.emit_cbz_placeholder(X0);
        self.emit_u32(enc_add_imm(X9, X0, 21, false));
        let overflow = self.emit_append_name();
        self.emit_loop_back(next);
        self.patch_cbz(end, X0, self.code.len()).unwrap();
        self.emit_u32(enc_ldr_uimm(X9, SP, ERRNO));
        self.emit_u32(enc_ldr_w_uimm(X0, X9, 0));
        self.emit_u32(enc_sub_reg(X0, XZR, X0));
        self.emit_dir_result(overflow);
    }

    fn emit_linux_entries(&mut self) {
        let batch = self.code.len();
        self.emit_u32(enc_ldr_uimm(X0, SP, HANDLE));
        self.emit_u32(enc_mov_sp(X1, SP));
        self.emit_u32(enc_movz(X2, 4096, 0));
        self.linux_call(SYS_GETDENTS64);
        self.emit_u32(enc_cmp_imm(X0, 0));
        let end = self.emit_b_cond_placeholder(COND_LE);
        self.emit_u32(enc_mov_sp(X13, SP));
        self.emit_u32(enc_add_reg(X14, X13, X0));
        let next = self.code.len();
        self.emit_u32(enc_mem(true, MemWidth::U16, X15, X13, 16).unwrap());
        self.emit_u32(enc_add_imm(X9, X13, 19, false));
        self.emit_u32(enc_add_reg(X13, X13, X15));
        let overflow = self.emit_append_name();
        self.emit_u32(enc_cmp_reg(X13, X14));
        let back = self.here_branch_back(next);
        self.emit_u32(enc_b_cond(COND_CC, back));
        self.emit_loop_back(batch);
        self.patch_b_cond(end, COND_LE, self.code.len()).unwrap();
        self.emit_dir_result(overflow);
    }

    fn emit_append_name(&mut self) -> usize {
        self.emit_u32(enc_ldr_uimm(X10, SP, OUTPUT));
        self.emit_u32(enc_ldr_uimm(X11, SP, CAPACITY));
        self.emit_u32(enc_ldr_uimm(X12, SP, WRITTEN));
        let copy = self.code.len();
        self.emit_u32(enc_cmp_reg(X12, X11));
        let overflow = self.emit_b_cond_placeholder(COND_CS);
        self.emit_u32(enc_ldrb_reg(X0, X9, XZR));
        self.emit_u32(enc_strb_reg(X0, X10, X12));
        self.emit_u32(enc_add_imm(X9, X9, 1, false));
        self.emit_u32(enc_add_imm(X12, X12, 1, false));
        let back = self.here_branch_back(copy);
        self.emit_u32(enc_cbnz(X0, back));
        self.emit_u32(enc_str_uimm(X12, SP, WRITTEN));
        overflow
    }

    fn emit_dir_result(&mut self, overflow: usize) {
        self.emit_u32(enc_cmp_imm(X0, 0));
        self.emit_u32(enc_ldr_uimm(X9, SP, WRITTEN));
        self.emit_u32(enc_csel(X0, X0, X9, COND_LT));
        let done = self.emit_b_placeholder();
        self.patch_b_cond(overflow, COND_CS, self.code.len())
            .unwrap();
        self.emit_mov_imm64(X0, (-75i64) as u64);
        self.patch_b(done, self.code.len()).unwrap();
    }
}

const HANDLE: u32 = 4096 / 8;
const OUTPUT: u32 = HANDLE + 1;
const CAPACITY: u32 = HANDLE + 2;
const WRITTEN: u32 = HANDLE + 3;
const ERRNO: u32 = HANDLE + 4;
