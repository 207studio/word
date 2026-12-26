use super::*;

impl CodegenAArch64 {
    pub(super) fn emit_memmove_loop(&mut self) {
        self.emit_u32(enc_cmp_imm(X11, 0));
        let empty = self.emit_b_cond_placeholder(COND_LE);
        self.emit_u32(enc_cmp_reg(X9, X10));
        let backward = self.emit_b_cond_placeholder(COND_HI);
        self.emit_u32(enc_movz(X13, 0, 0));
        let fwd = self.code.len();
        self.emit_u32(enc_ldrb_reg(X14, X10, X13));
        self.emit_u32(enc_strb_reg(X14, X9, X13));
        self.emit_u32(enc_add_imm(X13, X13, 1, false));
        self.emit_u32(enc_cmp_reg(X13, X11));
        let back = self.here_branch_back(fwd);
        self.emit_u32(enc_b_cond(COND_CC, back));
        let done_fwd = self.emit_b_placeholder();

        let bwd_off = self.code.len();
        let _ = self.patch_b_cond(backward, COND_HI, bwd_off);
        let bwd = self.code.len();
        self.emit_u32(enc_sub_imm(X11, X11, 1, false));
        self.emit_u32(enc_ldrb_reg(X14, X10, X11));
        self.emit_u32(enc_strb_reg(X14, X9, X11));
        let back = self.here_branch_back(bwd);
        self.emit_u32(enc_cbnz(X11, back));

        let done = self.code.len();
        let _ = self.patch_b_cond(empty, COND_LE, done);
        let _ = self.patch_b(done_fwd, done);
    }

    pub(super) fn emit_runtime_print_i64(&mut self) {
        self.begin_runtime("$rt_print_i64");
        self.emit_u32(enc_sub_imm(SP, SP, 32, false));
        self.emit_print_i64_digits();
        self.emit_u32(enc_movz(X0, 1, 0));
        self.emit_u32(enc_mov_reg(X1, X10));
        self.emit_u32(enc_sub_reg(X2, X9, X10));
        self.emit_u32(enc_movz(X8, SYS_WRITE as u16, 0));
        self.emit_u32(enc_svc0());

        self.emit_u32(enc_add_imm(SP, SP, 32, false));
        self.emit_u32(enc_ret());
    }

    pub(super) fn emit_print_i64_digits(&mut self) {
        self.emit_u32(enc_add_imm(X9, SP, 32, false));
        self.emit_u32(enc_mov_reg(X10, X9));

        let skip_nl = self.emit_cbz_placeholder(X1);
        self.emit_u32(enc_sub_imm(X10, X10, 1, false));
        self.emit_u32(enc_movz(X11, b'\n' as u16, 0));
        self.emit_u32(enc_strb_uimm(X11, X10, 0));
        let after_nl = self.code.len();
        let _ = self.patch_cbz(skip_nl, X1, after_nl);

        self.emit_u32(enc_movz(X12, 0, 0));
        self.emit_u32(enc_cmp_imm(X0, 0));
        let not_neg = self.emit_b_cond_placeholder(COND_GE);
        self.emit_u32(enc_movz(X12, 1, 0));
        self.emit_u32(enc_sub_reg(X0, XZR, X0));
        let after_neg = self.code.len();
        let _ = self.patch_b_cond(not_neg, COND_GE, after_neg);

        self.emit_u32(enc_movz(X13, 10, 0));
        let digit_loop = self.code.len();
        self.emit_u32(enc_udiv(X14, X0, X13));
        self.emit_u32(enc_msub(X15, X14, X13, X0));
        self.emit_u32(enc_add_imm(X15, X15, b'0' as u32, false));
        self.emit_u32(enc_sub_imm(X10, X10, 1, false));
        self.emit_u32(enc_strb_uimm(X15, X10, 0));
        self.emit_u32(enc_mov_reg(X0, X14));
        let back_words = ((digit_loop as isize - self.code.len() as isize) / 4) as i32;
        self.emit_u32(enc_cbnz(X0, back_words));

        let skip_minus = self.emit_cbz_placeholder(X12);
        self.emit_u32(enc_sub_imm(X10, X10, 1, false));
        self.emit_u32(enc_movz(X11, b'-' as u16, 0));
        self.emit_u32(enc_strb_uimm(X11, X10, 0));
        let after_minus = self.code.len();
        let _ = self.patch_cbz(skip_minus, X12, after_minus);
    }

    pub(super) fn emit_runtime_println_str(&mut self) {
        self.begin_runtime("$rt_println_str");
        self.emit_u32(enc_sub_imm(SP, SP, 16, false));
        self.emit_u32(enc_movz(X9, b'\n' as u16, 0));
        self.emit_u32(enc_strb_uimm(X9, SP, 0));
        self.emit_u32(enc_movz(X10, 0, 0));

        self.emit_u32(enc_cmp_imm(X1, 0));
        let skip_str = self.emit_b_cond_placeholder(COND_LE);
        self.emit_u32(enc_mov_reg(X2, X1));
        self.emit_u32(enc_mov_reg(X1, X0));
        self.emit_u32(enc_movz(X0, 1, 0));
        self.emit_u32(enc_movz(X8, SYS_WRITE as u16, 0));
        self.emit_u32(enc_svc0());
        self.emit_u32(enc_mov_reg(X10, X0));
        self.emit_u32(enc_cmp_imm(X0, 0));
        let err_ret = self.emit_b_cond_placeholder(COND_LT);

        let write_nl = self.code.len();
        let _ = self.patch_b_cond(skip_str, COND_LE, write_nl);
        self.emit_u32(enc_movz(X0, 1, 0));
        self.emit_u32(enc_mov_sp(X1, SP));
        self.emit_u32(enc_movz(X2, 1, 0));
        self.emit_u32(enc_movz(X8, SYS_WRITE as u16, 0));
        self.emit_u32(enc_svc0());
        self.emit_u32(enc_cmp_imm(X0, 0));
        let nl_err = self.emit_b_cond_placeholder(COND_LT);
        self.emit_u32(enc_add_reg(X0, X10, X0));

        let done = self.code.len();
        let _ = self.patch_b_cond(err_ret, COND_LT, done);
        let _ = self.patch_b_cond(nl_err, COND_LT, done);
        self.emit_u32(enc_add_imm(SP, SP, 16, false));
        self.emit_u32(enc_ret());
    }

    pub(super) fn emit_runtime_os_argv(&mut self) {
        self.begin_runtime("$rt_os_argv");
        self.emit_load_bss_addr(X9);
        self.emit_u32(enc_ldr_uimm(X9, X9, 0));
        self.emit_u32(enc_ldr_uimm(X10, X9, 0));
        self.emit_u32(enc_cmp_imm(X0, 0));
        let blt_empty = self.emit_b_cond_placeholder(COND_LT);
        self.emit_u32(enc_cmp_reg(X0, X10));
        let bge_empty = self.emit_b_cond_placeholder(COND_GE);

        self.emit_u32(enc_add_imm(X9, X9, 8, false));
        self.emit_u32(enc_ldr_reg(X0, X9, X0, true));
        let cbz_empty = self.emit_cbz_placeholder(X0);

        self.emit_u32(enc_movz(X1, 0, 0));
        let strlen_loop = self.code.len();
        self.emit_u32(enc_ldrb_reg(X11, X0, X1));
        let cbz_done = self.emit_cbz_placeholder(X11);
        self.emit_u32(enc_add_imm(X1, X1, 1, false));
        let back = ((strlen_loop as isize - self.code.len() as isize) / 4) as i32;
        self.emit_u32(enc_b(back));

        let empty_off = self.code.len();
        let _ = self.patch_b_cond(blt_empty, COND_LT, empty_off);
        let _ = self.patch_b_cond(bge_empty, COND_GE, empty_off);
        let _ = self.patch_cbz(cbz_empty, X0, empty_off);
        self.emit_u32(enc_movz(X0, 0, 0));
        self.emit_u32(enc_movz(X1, 0, 0));

        let done_off = self.code.len();
        let _ = self.patch_cbz(cbz_done, X11, done_off);
        self.emit_u32(enc_ret());
    }

    pub(super) fn emit_runtime_fs_open(&mut self) {
        self.begin_runtime("$rt_fs_open");
        self.emit_u32(enc_cmp_imm(X1, 0));
        let bge_nonneg = self.emit_b_cond_placeholder(COND_GE);
        self.emit_mov_imm64(X0, (-22i64) as u64);
        self.emit_u32(enc_ret());
        let nonneg_off = self.code.len();
        let _ = self.patch_b_cond(bge_nonneg, COND_GE, nonneg_off);
        self.emit_u32(enc_cmp_imm(X1, 4095));
        let ble_ok = self.emit_b_cond_placeholder(COND_LE);
        self.emit_mov_imm64(X0, (-36i64) as u64);
        self.emit_u32(enc_ret());
        let ok_off = self.code.len();
        let _ = self.patch_b_cond(ble_ok, COND_LE, ok_off);

        self.emit_sp_sub(4096);

        self.emit_u32(enc_mov_sp(X10, SP));
        let skip_copy = self.emit_cbz_placeholder(X1);
        self.emit_u32(enc_mov_reg(X9, X1));
        let loop_pos = self.code.len();
        self.emit_u32(enc_sub_imm(X9, X9, 1, false));
        self.emit_u32(enc_ldrb_reg(X11, X0, X9));
        self.emit_u32(enc_strb_reg(X11, X10, X9));
        let back = ((loop_pos as isize - self.code.len() as isize) / 4) as i32;
        self.emit_u32(enc_cbnz(X9, back));
        let after_copy = self.code.len();
        let _ = self.patch_cbz(skip_copy, X1, after_copy);
        self.emit_u32(enc_strb_reg(XZR, X10, X1));

        self.emit_mov_imm64(X0, (-100i64) as u64);
        self.emit_u32(enc_mov_reg(X1, X10));
        self.emit_u32(enc_movz(X8, SYS_OPENAT as u16, 0));
        self.emit_u32(enc_svc0());
        self.emit_sp_add(4096);
        self.emit_u32(enc_ret());
    }

    pub(super) fn emit_runtime_net_tcp_listen(&mut self) {
        self.begin_runtime("$rt_net_tcp_listen");
        self.emit_sp_sub(48);
        self.emit_u32(enc_str_uimm(X0, SP, 3));

        self.emit_u32(enc_movz(X0, 2, 0));
        self.emit_u32(enc_movz(X1, 1, 0));
        self.emit_u32(enc_movz(X2, 0, 0));
        self.emit_u32(enc_movz(X8, SYS_SOCKET as u16, 0));
        self.emit_u32(enc_svc0());
        self.emit_u32(enc_cmp_imm(X0, 0));
        let blt_sock_err = self.emit_b_cond_placeholder(COND_LT);
        self.emit_u32(enc_str_uimm(X0, SP, 4));

        self.emit_u32(enc_movz(X9, 1, 0));
        self.emit_u32(enc_str_w_uimm(X9, SP, 4));
        self.emit_u32(enc_movz(X1, 1, 0));
        self.emit_u32(enc_movz(X2, 2, 0));
        self.emit_u32(enc_add_imm(X3, SP, 16, false));
        self.emit_u32(enc_movz(X4, 4, 0));
        self.emit_u32(enc_movz(X8, SYS_SETSOCKOPT as u16, 0));
        self.emit_u32(enc_svc0());
        self.emit_u32(enc_cmp_imm(X0, 0));
        let blt_opt_err = self.emit_b_cond_placeholder(COND_LT);

        self.emit_u32(enc_str_uimm(XZR, SP, 1));
        self.emit_u32(enc_movz(X9, 2, 0));
        self.emit_u32(enc_strh_uimm(X9, SP, 0));
        self.emit_u32(enc_ldr_uimm(X9, SP, 3));
        self.emit_u32(enc_rev16_32(X9, X9));
        self.emit_u32(enc_strh_uimm(X9, SP, 1));
        self.emit_mov_imm64(X9, 0x0100_007F);
        self.emit_u32(enc_str_w_uimm(X9, SP, 1));

        self.emit_u32(enc_ldr_uimm(X0, SP, 4));
        self.emit_u32(enc_mov_sp(X1, SP));
        self.emit_u32(enc_movz(X2, 16, 0));
        self.emit_u32(enc_movz(X8, SYS_BIND as u16, 0));
        self.emit_u32(enc_svc0());
        self.emit_u32(enc_cmp_imm(X0, 0));
        let blt_bind_err = self.emit_b_cond_placeholder(COND_LT);

        self.emit_u32(enc_ldr_uimm(X0, SP, 4));
        self.emit_u32(enc_movz(X1, 16, 0));
        self.emit_u32(enc_movz(X8, SYS_LISTEN as u16, 0));
        self.emit_u32(enc_svc0());
        self.emit_u32(enc_cmp_imm(X0, 0));
        let blt_listen_err = self.emit_b_cond_placeholder(COND_LT);

        self.emit_u32(enc_ldr_uimm(X0, SP, 4));
        let b_ret = self.emit_b_placeholder();

        let fail_close = self.code.len();
        let _ = self.patch_b_cond(blt_opt_err, COND_LT, fail_close);
        let _ = self.patch_b_cond(blt_bind_err, COND_LT, fail_close);
        let _ = self.patch_b_cond(blt_listen_err, COND_LT, fail_close);
        self.emit_u32(enc_mov_reg(X11, X0));
        self.emit_u32(enc_ldr_uimm(X0, SP, 4));
        self.emit_u32(enc_movz(X8, SYS_CLOSE as u16, 0));
        self.emit_u32(enc_svc0());
        self.emit_u32(enc_mov_reg(X0, X11));

        let ret_off = self.code.len();
        let _ = self.patch_b_cond(blt_sock_err, COND_LT, ret_off);
        let _ = self.patch_b(b_ret, ret_off);
        self.emit_sp_add(48);
        self.emit_u32(enc_ret());
    }

    pub(super) fn emit_runtime_net_tcp_connect(&mut self) {
        self.begin_runtime("$rt_net_tcp_connect");
        self.emit_sp_sub(48);
        self.emit_u32(enc_str_uimm(X0, SP, 3));
        self.emit_u32(enc_str_uimm(X1, SP, 4));

        self.emit_u32(enc_movz(X0, 2, 0));
        self.emit_u32(enc_movz(X1, 1, 0));
        self.emit_u32(enc_movz(X2, 0, 0));
        self.emit_u32(enc_movz(X8, SYS_SOCKET as u16, 0));
        self.emit_u32(enc_svc0());
        self.emit_u32(enc_cmp_imm(X0, 0));
        let blt_sock_err = self.emit_b_cond_placeholder(COND_LT);
        self.emit_u32(enc_str_uimm(X0, SP, 5));

        self.emit_u32(enc_str_uimm(XZR, SP, 1));
        self.emit_u32(enc_movz(X9, 2, 0));
        self.emit_u32(enc_strh_uimm(X9, SP, 0));
        self.emit_u32(enc_ldr_uimm(X9, SP, 4));
        self.emit_u32(enc_rev16_32(X9, X9));
        self.emit_u32(enc_strh_uimm(X9, SP, 1));
        self.emit_u32(enc_ldr_uimm(X9, SP, 3));
        self.emit_u32(enc_rev_32(X9, X9));
        self.emit_u32(enc_str_w_uimm(X9, SP, 1));

        self.emit_u32(enc_ldr_uimm(X0, SP, 5));
        self.emit_u32(enc_mov_sp(X1, SP));
        self.emit_u32(enc_movz(X2, 16, 0));
        self.emit_u32(enc_movz(X8, SYS_CONNECT as u16, 0));
        self.emit_u32(enc_svc0());
        self.emit_u32(enc_cmp_imm(X0, 0));
        let blt_conn_err = self.emit_b_cond_placeholder(COND_LT);

        self.emit_u32(enc_ldr_uimm(X0, SP, 5));
        let b_ret = self.emit_b_placeholder();

        let fail_close = self.code.len();
        let _ = self.patch_b_cond(blt_conn_err, COND_LT, fail_close);
        self.emit_u32(enc_mov_reg(X11, X0));
        self.emit_u32(enc_ldr_uimm(X0, SP, 5));
        self.emit_u32(enc_movz(X8, SYS_CLOSE as u16, 0));
        self.emit_u32(enc_svc0());
        self.emit_u32(enc_mov_reg(X0, X11));

        let ret_off = self.code.len();
        let _ = self.patch_b_cond(blt_sock_err, COND_LT, ret_off);
        let _ = self.patch_b(b_ret, ret_off);
        self.emit_sp_add(48);
        self.emit_u32(enc_ret());
    }

    pub(super) fn emit_runtime_os_exec_sh(&mut self) {
        self.begin_runtime("$rt_os_exec_sh");
        self.emit_u32(enc_cmp_imm(X1, 0));
        let bge_nonneg = self.emit_b_cond_placeholder(COND_GE);
        self.emit_mov_imm64(X0, (-22i64) as u64);
        self.emit_u32(enc_ret());
        let nonneg_off = self.code.len();
        let _ = self.patch_b_cond(bge_nonneg, COND_GE, nonneg_off);
        self.emit_u32(enc_cmp_imm(X1, 4095));
        let ble_ok = self.emit_b_cond_placeholder(COND_LE);
        self.emit_mov_imm64(X0, (-7i64) as u64);
        self.emit_u32(enc_ret());
        let ok_off = self.code.len();
        let _ = self.patch_b_cond(ble_ok, COND_LE, ok_off);

        self.emit_sp_sub(4176);

        self.emit_u32(enc_mov_sp(X10, SP));
        let skip_copy = self.emit_cbz_placeholder(X1);
        self.emit_u32(enc_mov_reg(X9, X1));
        let loop_pos = self.code.len();
        self.emit_u32(enc_sub_imm(X9, X9, 1, false));
        self.emit_u32(enc_ldrb_reg(X11, X0, X9));
        self.emit_u32(enc_strb_reg(X11, X10, X9));
        let back = ((loop_pos as isize - self.code.len() as isize) / 4) as i32;
        self.emit_u32(enc_cbnz(X9, back));
        let after_copy = self.code.len();
        let _ = self.patch_cbz(skip_copy, X1, after_copy);
        self.emit_u32(enc_strb_reg(XZR, X10, X1));

        self.emit_u32(enc_add_imm(X12, SP, 1, true));
        self.emit_mov_imm64(X9, u64::from_le_bytes(*b"/bin/sh\0"));
        self.emit_u32(enc_str_uimm(X9, X12, 0));
        self.emit_mov_imm64(X9, u64::from_le_bytes(*b"-c\0\0\0\0\0\0"));
        self.emit_u32(enc_str_uimm(X9, X12, 1));
        self.emit_u32(enc_str_uimm(X12, X12, 2));
        self.emit_u32(enc_add_imm(X9, X12, 8, false));
        self.emit_u32(enc_str_uimm(X9, X12, 3));
        self.emit_u32(enc_str_uimm(X10, X12, 4));
        self.emit_u32(enc_str_uimm(XZR, X12, 5));
        self.emit_u32(enc_str_uimm(XZR, X12, 6));
        self.emit_u32(enc_str_uimm(XZR, X12, 7));

        self.emit_u32(enc_movz(X0, 17, 0));
        self.emit_u32(enc_movz(X1, 0, 0));
        self.emit_u32(enc_movz(X2, 0, 0));
        self.emit_u32(enc_movz(X3, 0, 0));
        self.emit_u32(enc_movz(X4, 0, 0));
        self.emit_u32(enc_movz(X8, SYS_CLONE as u16, 0));
        self.emit_u32(enc_svc0());
        self.emit_u32(enc_cmp_imm(X0, 0));
        let blt_clone_err = self.emit_b_cond_placeholder(COND_LT);
        let cbnz_parent = self.emit_cbnz_placeholder(X0);

        self.emit_u32(enc_add_imm(X12, SP, 1, true));
        self.emit_u32(enc_mov_reg(X0, X12));
        self.emit_u32(enc_add_imm(X1, X12, 16, false));
        self.emit_u32(enc_add_imm(X2, X12, 48, false));
        self.emit_u32(enc_movz(X8, SYS_EXECVE as u16, 0));
        self.emit_u32(enc_svc0());
        self.emit_u32(enc_movz(X0, 127, 0));
        self.emit_u32(enc_movz(X8, SYS_EXIT_GROUP as u16, 0));
        self.emit_u32(enc_svc0());

        let parent_off = self.code.len();
        let _ = self.patch_cbnz(cbnz_parent, X0, parent_off);
        self.emit_u32(enc_add_imm(X12, SP, 1, true));
        self.emit_u32(enc_add_imm(X1, X12, 56, false));
        self.emit_u32(enc_movz(X2, 0, 0));
        self.emit_u32(enc_movz(X3, 0, 0));
        self.emit_u32(enc_movz(X8, SYS_WAIT4 as u16, 0));
        self.emit_u32(enc_svc0());
        self.emit_u32(enc_cmp_imm(X0, 0));
        let blt_wait_err = self.emit_b_cond_placeholder(COND_LT);
        self.emit_u32(enc_add_imm(X12, SP, 1, true));
        self.emit_u32(enc_ldr_w_uimm(X0, X12, 14));
        self.emit_u32(enc_and_0x7f(X9, X0));
        let cbz_exited = self.emit_cbz_placeholder(X9);
        self.emit_u32(enc_add_imm(X0, X9, 128, false));
        let b_ret = self.emit_b_placeholder();
        let exited_off = self.code.len();
        let _ = self.patch_cbz(cbz_exited, X9, exited_off);
        self.emit_u32(enc_lsr_imm(X0, X0, 8));
        self.emit_u32(enc_and_u8(X0, X0));

        let ret_off = self.code.len();
        let _ = self.patch_b_cond(blt_clone_err, COND_LT, ret_off);
        let _ = self.patch_b_cond(blt_wait_err, COND_LT, ret_off);
        let _ = self.patch_b(b_ret, ret_off);
        self.emit_sp_add(4176);
        self.emit_u32(enc_ret());
    }
}
