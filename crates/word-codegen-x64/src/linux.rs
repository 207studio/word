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

    pub(super) fn emit_runtime_fs_open(&mut self) {
        self.emit(&[0x48, 0x85, 0xf6]);
        let jns_nonneg = self.emit_jcc_placeholder(0x89);
        self.emit_mov_rax_imm64(-22);
        self.emit(&[0xc3]);
        let nonneg_off = self.code.len();
        self.patch_rel32_unchecked(jns_nonneg, nonneg_off);
        self.emit(&[0x48, 0x81, 0xfe]);
        self.emit_i32(4095);
        let jle_ok = self.emit_jcc_placeholder(0x8e);
        self.emit_mov_rax_imm64(-36);
        self.emit(&[0xc3]);
        let ok_off = self.code.len();
        self.patch_rel32_unchecked(jle_ok, ok_off);

        self.emit(&[0x55, 0x48, 0x89, 0xe5]);
        self.emit(&[0x48, 0x81, 0xec]);
        self.emit_u32(4096);
        self.emit_mov_reg_reg(R10, RDX);
        self.emit_mov_reg_reg(R8, RCX);
        self.emit_mov_reg_reg(RCX, RSI);
        self.emit_mov_reg_reg(RSI, RDI);
        self.emit(&[0x48, 0x89, 0xe7, 0xfc, 0xf3, 0xa4, 0xc6, 0x07, 0x00]);
        self.emit_mov_reg_imm64(RDI, -100);
        self.emit(&[0x48, 0x89, 0xe6]);
        self.emit_mov_reg_reg(RDX, R10);
        self.emit_mov_reg_reg(R10, R8);
        self.emit(&[0xb8]);
        self.emit_u32(257);
        self.emit(&[0x0f, 0x05, 0xc9, 0xc3]);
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
