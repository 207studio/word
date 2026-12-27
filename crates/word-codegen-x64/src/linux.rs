use super::*;

impl CodegenX64 {
    pub(super) fn emit_runtime_print_i64(&mut self) {
        self.emit(&[0x55, 0x48, 0x89, 0xe5, 0x48, 0x83, 0xec, 0x40]);
        self.emit(&[0x49, 0x89, 0xe8, 0x49, 0x89, 0xe9]);

        self.emit(&[0x48, 0x85, 0xf6]);
        let skip_nl = self.emit_jz_placeholder();
        self.emit(&[0x49, 0xff, 0xc9, 0x41, 0xc6, 0x01, 0x0a]);
        let after_nl = self.code.len();
        self.patch_rel32_unchecked(skip_nl, after_nl);

        self.emit(&[0x4d, 0x31, 0xd2, 0x48, 0x89, 0xf8, 0x48, 0x85, 0xc0]);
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

        self.emit(&[0x48, 0xc7, 0xc0, 0x01, 0x00, 0x00, 0x00]);
        self.emit(&[0x48, 0xc7, 0xc7, 0x01, 0x00, 0x00, 0x00]);
        self.emit(&[
            0x4c, 0x89, 0xce, 0x4c, 0x89, 0xc2, 0x4c, 0x29, 0xca, 0x0f, 0x05,
        ]);

        self.emit(&[0x48, 0x89, 0xec, 0x5d, 0xc3]);
    }

    pub(super) fn emit_runtime_println_str(&mut self) {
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

    pub(super) fn emit_syscall(&mut self, number: u32) {
        self.emit_mov_imm32(RAX, number);
        self.emit(&[0x0f, 0x05]);
    }

    pub(super) fn emit_check_limit(&mut self, value: Reg, max: i32) -> usize {
        self.emit_mov_rax_imm64(-22);
        self.emit_alu(Alu::Cmp, value, Operand::Imm(max));
        self.emit_jcc_placeholder(0x87)
    }

    pub(super) fn emit_mmap(&mut self) {
        self.emit_mov_reg_imm64(RDI, 0);
        self.emit_mov_imm32(RDX, 3);
        self.emit_mov_imm32(R10, 0x22);
        self.emit_mov_reg_imm64(R8, -1);
        self.emit_mov_reg_imm64(R9, 0);
        self.emit_syscall(9);
    }

    pub(super) fn emit_time_pair(&mut self, units_per_ms: i32) {
        self.emit_mov_reg_reg(RAX, RSI);
        self.emit_mov_reg_imm64(RDX, 0);
        self.emit_mov_imm32(RCX, 1000);
        self.emit_group(0xf7, 6, RCX);
        self.emit_mul(RDX, Operand::Reg(RDX), Operand::Imm(units_per_ms));
        self.emit_push_pop(RDX, 0x50);
        self.emit_push_pop(RAX, 0x50);
    }

    pub(super) fn emit_poll_readable(&mut self) {
        let invalid_ms = self.emit_check_limit(RSI, i32::MAX);
        self.emit_alu(Alu::Cmp, RDI, Operand::Imm(i32::MAX));
        let invalid_fd = self.emit_jcc_placeholder(0x87);
        self.emit_push_pop(RDI, 0x50);
        self.emit_mov_imm32(RCX, 1);
        self.emit_store_reg_disp(RSP, 4, RCX, MemWidth::U32);
        self.emit_mov_reg_reg(RDX, RSI);
        self.emit_mov_reg_reg(RDI, RSP);
        self.emit_mov_imm32(RSI, 1);
        self.emit_syscall(7);
        self.emit_load_reg_disp(RCX, RSP, 6, MemWidth::U16);
        self.emit_alu(Alu::Add, RSP, Operand::Imm(8));
        self.emit_test(Operand::Reg(RAX));
        let no_event = self.emit_jcc_placeholder(0x8e);
        self.emit_mov_reg_imm64(RDX, -5);
        self.emit_alu(Alu::And, RCX, Operand::Imm(0x01 | 0x10));
        self.emit_cmov(RAX, Operand::Reg(RDX), 0x04);
        for jump in [invalid_ms, invalid_fd, no_event] {
            self.patch_rel32_unchecked(jump, self.code.len());
        }
    }

    pub(super) fn emit_runtime_os_cwd(&mut self) {
        self.emit_test(Operand::Reg(RDI));
        let valid = self.emit_jnz_placeholder();
        self.emit_mov_rax_imm64(-22);
        self.emit(&[0xc3]);
        self.patch_rel32_unchecked(valid, self.code.len());
        self.emit_mov_reg_reg(R8, RDI);
        self.emit_mov_reg_reg(R9, RSI);
        self.emit_frame_alloc(PAGE_SIZE);
        self.emit_mov_reg_reg(RDI, RSP);
        self.emit_mov_imm32(RSI, PAGE_SIZE);
        self.emit_syscall(79);
        self.emit_test(Operand::Reg(RAX));
        let failed = self.emit_jcc_placeholder(0x88);
        self.emit_lea_reg_disp(RCX, RAX, -1);
        self.emit_mov_rax_imm64(-34);
        self.emit_alu(Alu::Cmp, R9, Operand::Reg(RCX));
        let short = self.emit_jcc_placeholder(0x8c);
        self.emit_mov_reg_reg(RAX, RCX);
        self.emit_mov_reg_reg(RSI, RSP);
        self.emit_mov_reg_reg(RDI, R8);
        self.emit(&[0xfc, 0xf3, 0xa4]);
        self.patch_rel32_unchecked(failed, self.code.len());
        self.patch_rel32_unchecked(short, self.code.len());
        self.emit_alu(Alu::Add, RSP, Operand::Imm(PAGE_SIZE as i32));
        self.emit(&[0xc3]);
    }

    fn emit_path(&mut self, extra: u32) {
        self.emit_test(Operand::Reg(RSI));
        let nonnegative = self.emit_jcc_placeholder(0x89);
        self.emit_mov_rax_imm64(-22);
        self.emit(&[0xc3]);
        self.patch_rel32_unchecked(nonnegative, self.code.len());
        self.emit_alu(Alu::Cmp, RSI, Operand::Imm(4095));
        let fits = self.emit_jcc_placeholder(0x86);
        self.emit_mov_rax_imm64(-36);
        self.emit(&[0xc3]);
        self.patch_rel32_unchecked(fits, self.code.len());

        self.emit(&[0x55, 0x48, 0x89, 0xe5]);
        self.emit_frame_alloc(4096 + extra);
        self.emit_mov_reg_reg(R8, RCX);
        self.emit_lea_reg_disp(R10, RSI, 1);
        self.emit_mov_reg_reg(RCX, RSI);
        self.emit_mov_reg_reg(RSI, RDI);
        self.emit_mov_reg_reg(RDI, RSP);
        self.emit_mov_rax_imm64(0);
        self.emit(&[0xfc, 0xf3, 0xa4, 0xaa]);
        self.emit_mov_reg_reg(RDI, RSP);
        self.emit_mov_reg_reg(RCX, R10);
        self.emit(&[0xf2, 0xae]);
        self.emit_test(Operand::Reg(RCX));
        let valid = self.emit_jz_placeholder();
        self.emit_mov_rax_imm64(-22);
        self.emit(&[0xc9, 0xc3]);
        self.patch_rel32_unchecked(valid, self.code.len());
    }

    pub(super) fn emit_runtime_fs_open(&mut self) {
        self.emit_path(0);
        self.emit_mov_reg_imm64(RDI, -100);
        self.emit_mov_reg_reg(RSI, RSP);
        self.emit_mov_reg_reg(R10, R8);
        self.emit_syscall(257);
        self.emit(&[0xc9, 0xc3]);
    }

    pub(super) fn emit_runtime_fs_remove_file(&mut self) {
        self.emit_path(0);
        self.emit_mov_reg_reg(RDI, RSP);
        self.emit_syscall(87);
        self.emit(&[0xc9, 0xc3]);
    }

    pub(super) fn emit_runtime_fs_stat(&mut self) {
        self.emit_alu(Alu::Cmp, RCX, Operand::Imm(3));
        let fits = self.emit_jcc_placeholder(0x8d);
        self.emit_mov_rax_imm64(-22);
        self.emit(&[0xc3]);
        self.patch_rel32_unchecked(fits, self.code.len());

        self.emit_path(144);
        self.emit_mov_reg_reg(R9, RDX);
        self.emit_mov_reg_reg(RDI, RSP);
        self.emit_lea_reg_disp(RSI, RSP, 4096);
        self.emit_syscall(4);
        self.emit_test(Operand::Reg(RAX));
        let failed = self.emit_jcc_placeholder(0x88);
        self.emit_load_reg_disp(RDX, RSI, 24, MemWidth::U32);
        self.emit_alu(Alu::And, RDX, Operand::Imm(0xf000));
        self.emit_mov_reg_imm64(RCX, 0);
        for (mode, kind) in [(0x8000, 1), (0x4000, 2)] {
            self.emit_mov_imm32(R8, kind);
            self.emit_alu(Alu::Cmp, RDX, Operand::Imm(mode));
            self.emit_cmov(RCX, Operand::Reg(R8), 0x04);
        }
        self.emit_load_reg_disp(RDX, RSI, 48, MemWidth::I64);
        self.emit_store_reg_disp(R9, 0, RDX, MemWidth::I64);
        self.emit_store_reg_disp(R9, 8, RCX, MemWidth::I64);
        self.emit_load_reg_disp(RDX, RSI, 88, MemWidth::I64);
        self.emit_store_reg_disp(R9, 16, RDX, MemWidth::I64);
        self.patch_rel32_unchecked(failed, self.code.len());
        self.emit(&[0xc9, 0xc3]);
    }

    fn emit_dir_syscall(&mut self, number: u32) -> usize {
        self.emit_syscall(number);
        self.emit_mov_reg_imm64(RCX, -5);
        self.emit_alu(Alu::Cmp, RAX, Operand::Imm(-75));
        self.emit_cmov(RAX, Operand::Reg(RCX), 0x04);
        self.emit_test(Operand::Reg(RAX));
        self.emit_jcc_placeholder(0x88)
    }

    pub(super) fn emit_runtime_fs_read_dir(&mut self) {
        self.emit_path(0);
        self.emit_mov_rax_imm64(-22);
        self.emit_test(Operand::Reg(R8));
        let invalid = self.emit_jcc_placeholder(0x88);
        self.emit_mov_reg_reg(R9, RDX);
        self.emit_mov_reg_reg(RDI, RSP);
        self.emit_mov_imm32(RSI, 0x10000 | 0x80000);
        let open_error = self.emit_dir_syscall(2);
        self.emit_mov_reg_reg(RDI, RAX);
        self.emit_mov_reg_imm64(R10, 0);
        self.emit_mov_reg_reg(RSI, RSP);

        let batch = self.code.len();
        self.emit_mov_imm32(RDX, 4096);
        let read_error = self.emit_dir_syscall(217);
        let eof = self.emit_jz_placeholder();
        self.emit_mov_reg_reg(RCX, RAX);
        self.emit_alu(Alu::Add, RCX, Operand::Reg(RSI));
        self.emit_mov_reg_reg(RAX, RSI);

        let entry = self.code.len();
        self.emit_load_reg_disp(R11, RAX, 16, MemWidth::U16);
        self.emit_alu(Alu::Add, R11, Operand::Reg(RAX));
        self.emit_alu(Alu::Add, RAX, Operand::Imm(19));

        let copy = self.code.len();
        self.emit_alu(Alu::Cmp, R10, Operand::Reg(R8));
        let full = self.emit_jcc_placeholder(0x83);
        self.emit_load_reg_disp(RDX, RAX, 0, MemWidth::U8);
        self.emit_store_reg_disp(R9, 0, RDX, MemWidth::U8);
        for reg in [R9, R10, RAX] {
            self.emit_alu(Alu::Add, reg, Operand::Imm(1));
        }
        self.emit_test(Operand::Reg(RDX));
        let more = self.emit_jnz_placeholder();
        self.patch_rel32_unchecked(more, copy);
        self.emit_mov_reg_reg(RAX, R11);
        self.emit_alu(Alu::Cmp, RAX, Operand::Reg(RCX));
        let next = self.emit_jcc_placeholder(0x82);
        self.patch_rel32_unchecked(next, entry);
        let refill = self.emit_jmp_placeholder();
        self.patch_rel32_unchecked(refill, batch);

        self.patch_rel32_unchecked(full, self.code.len());
        self.emit_mov_reg_imm64(R10, -75);
        self.patch_rel32_unchecked(eof, self.code.len());
        self.emit_mov_reg_reg(RAX, R10);
        self.patch_rel32_unchecked(read_error, self.code.len());
        self.emit_mov_reg_reg(R9, RAX);
        self.emit_syscall(3);
        self.emit_test(Operand::Reg(RAX));
        self.emit_cmov(RAX, Operand::Reg(R9), 0x04);
        self.patch_rel32_unchecked(invalid, self.code.len());
        self.patch_rel32_unchecked(open_error, self.code.len());
        self.emit(&[0xc9, 0xc3]);
    }

    pub(super) fn emit_runtime_net_tcp_listen(&mut self) {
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
        self.patch_rel32_unchecked(js_opt_err, fail_close);
        self.patch_rel32_unchecked(js_bind_err, fail_close);
        self.patch_rel32_unchecked(js_listen_err, fail_close);
        self.emit_mov_reg_reg(R9, RAX);
        self.emit_load_rbp(RDI, -16);
        self.emit(&[0xb8, 3, 0, 0, 0, 0x0f, 0x05]);
        self.emit_mov_reg_reg(RAX, R9);

        let ret_off = self.code.len();
        self.patch_rel32_unchecked(js_sock_err, ret_off);
        self.patch_rel32_unchecked(jmp_ret, ret_off);
        self.emit(&[0xc9, 0xc3]);
    }

    pub(super) fn emit_runtime_net_tcp_connect(&mut self) {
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
        self.patch_rel32_unchecked(js_conn_err, fail_close);
        self.emit_mov_reg_reg(R9, RAX);
        self.emit_load_rbp(RDI, -24);
        self.emit(&[0xb8, 3, 0, 0, 0, 0x0f, 0x05]);
        self.emit_mov_reg_reg(RAX, R9);

        let ret_off = self.code.len();
        self.patch_rel32_unchecked(js_sock_err, ret_off);
        self.patch_rel32_unchecked(jmp_ret, ret_off);
        self.emit(&[0xc9, 0xc3]);
    }

    pub(super) fn emit_runtime_os_exec_sh(&mut self) {
        self.emit(&[0x55, 0x48, 0x89, 0xe5]);
        self.emit(&[0x48, 0x85, 0xf6]);
        let jns_nonneg = self.emit_jcc_placeholder(0x89);
        self.emit_mov_rax_imm64(-22);
        self.emit(&[0xc9, 0xc3]);
        let nonneg_off = self.code.len();
        self.patch_rel32_unchecked(jns_nonneg, nonneg_off);
        self.emit(&[0x48, 0x81, 0xfe]);
        self.emit_i32(4095);
        let jle_ok = self.emit_jcc_placeholder(0x8e);
        self.emit_mov_rax_imm64(-7);
        self.emit(&[0xc9, 0xc3]);
        let ok_off = self.code.len();
        self.patch_rel32_unchecked(jle_ok, ok_off);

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
        self.patch_rel32_unchecked(jnz_parent, parent_off);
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
        self.patch_rel32_unchecked(jz_exited, exited_off);
        self.emit(&[0xc1, 0xe8, 8, 0x25, 0xff, 0, 0, 0]);

        let ret_off = self.code.len();
        self.patch_rel32_unchecked(js_fork_err, ret_off);
        self.patch_rel32_unchecked(js_wait_err, ret_off);
        self.patch_rel32_unchecked(jmp_ret, ret_off);
        self.emit(&[0xc9, 0xc3]);
    }
}
