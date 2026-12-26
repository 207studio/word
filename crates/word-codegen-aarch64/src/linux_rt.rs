use crate::rt::*;
use crate::*;

const SYS_EXIT: u16 = 93;
const SYS_FUTEX: u16 = 98;
const SYS_MPROTECT: u16 = 226;
const CLONE_FLAGS: u64 =
    0x100 | 0x200 | 0x400 | 0x800 | 0x1_0000 | 0x4_0000 | 0x10_0000 | 0x20_0000;
const MAP_PRIVATE_ANON_STACK: u64 = 0x2_0022;
const TCB_BYTES: u32 = 64;

impl CodegenAArch64 {
    pub(crate) fn emit_linux_runtime_env(&mut self) {
        self.begin_runtime("$rt_env");
        self.emit_load_bss_addr(X9);
        self.emit_u32(enc_ldr_uimm(X9, X9, 0));
        self.emit_u32(enc_ldr_uimm(X10, X9, 0));
        self.emit_u32(enc_add_imm(X10, X10, 2, false));
        self.emit_u32(enc_lsl_imm(X10, X10, 3));
        self.emit_u32(enc_add_reg(X9, X9, X10));

        self.emit_u32(enc_cmp_imm(X1, 0));
        let miss_empty = self.emit_b_cond_placeholder(COND_LE);
        self.emit_u32(enc_cmp_imm(X1, ENV_KEY_MAX));
        let miss_long = self.emit_b_cond_placeholder(COND_GT);

        self.emit_u32(enc_movz(X11, 0, 0));
        let check = self.code.len();
        self.emit_u32(enc_ldrb_reg(X13, X0, X11));
        let miss_nul = self.emit_cbz_placeholder(X13);
        self.emit_u32(enc_cmp_imm(X13, b'=' as u32));
        let miss_eq = self.emit_b_cond_placeholder(COND_EQ);
        self.emit_u32(enc_add_imm(X11, X11, 1, false));
        self.emit_u32(enc_cmp_reg(X11, X1));
        let back = self.here_branch_back(check);
        self.emit_u32(enc_b_cond(COND_LT, back));

        let entry = self.code.len();
        self.emit_u32(enc_ldr_uimm(X12, X9, 0));
        let miss_end = self.emit_cbz_placeholder(X12);
        self.emit_u32(enc_movz(X11, 0, 0));
        let cmp = self.code.len();
        self.emit_u32(enc_cmp_reg(X11, X1));
        let at_end = self.emit_b_cond_placeholder(COND_EQ);
        self.emit_u32(enc_ldrb_reg(X13, X12, X11));
        self.emit_u32(enc_ldrb_reg(X14, X0, X11));
        self.emit_u32(enc_cmp_reg(X13, X14));
        let differ = self.emit_b_cond_placeholder(COND_NE);
        self.emit_u32(enc_add_imm(X11, X11, 1, false));
        self.emit_loop_back(cmp);

        let at_end_off = self.code.len();
        let _ = self.patch_b_cond(at_end, COND_EQ, at_end_off);
        self.emit_u32(enc_ldrb_reg(X13, X12, X11));
        self.emit_u32(enc_cmp_imm(X13, b'=' as u32));
        let not_eq = self.emit_b_cond_placeholder(COND_NE);
        self.emit_u32(enc_add_reg(X0, X12, X11));
        self.emit_u32(enc_add_imm(X0, X0, 1, false));
        self.emit_strlen_x0_into_x1();
        self.emit_u32(enc_ret());

        let next = self.code.len();
        let _ = self.patch_b_cond(differ, COND_NE, next);
        let _ = self.patch_b_cond(not_eq, COND_NE, next);
        self.emit_u32(enc_add_imm(X9, X9, 8, false));
        self.emit_loop_back(entry);

        let miss = self.code.len();
        let _ = self.patch_b_cond(miss_empty, COND_LE, miss);
        let _ = self.patch_b_cond(miss_long, COND_GT, miss);
        let _ = self.patch_b_cond(miss_eq, COND_EQ, miss);
        let _ = self.patch_cbz(miss_nul, X13, miss);
        let _ = self.patch_cbz(miss_end, X12, miss);
        self.emit_u32(enc_movz(X0, 0, 0));
        self.emit_u32(enc_movn(X1, 0, 0));
        self.emit_u32(enc_ret());
    }

    pub(crate) fn emit_linux_runtime_thread_spawn(&mut self) {
        let total = THREAD_GUARD + THREAD_STACK;
        self.begin_runtime("$rt_thread_spawn");
        self.emit_u32(enc_mov_reg(X9, X0));
        self.emit_u32(enc_mov_reg(X10, X1));
        self.emit_u32(enc_movz(X0, 0, 0));
        self.emit_mov_imm64(X1, total);
        self.emit_u32(enc_movz(X2, 3, 0));
        self.emit_mov_imm64(X3, MAP_PRIVATE_ANON_STACK);
        self.emit_u32(enc_movn(X4, 0, 0));
        self.emit_u32(enc_movz(X5, 0, 0));
        self.emit_u32(enc_movz(X8, SYS_MMAP as u16, 0));
        self.emit_u32(enc_svc0());
        self.emit_u32(enc_adds_imm(XZR, X0, 4095, false));
        self.emit_u32(enc_b_cond(COND_CC, 2));
        self.emit_u32(enc_brk(1));

        self.emit_u32(enc_mov_reg(X11, X0));
        self.emit_mov_imm64(X1, THREAD_GUARD);
        self.emit_u32(enc_movz(X2, 0, 0));
        self.emit_u32(enc_movz(X8, SYS_MPROTECT, 0));
        self.emit_u32(enc_svc0());
        self.emit_u32(enc_cbz(X0, 2));
        self.emit_u32(enc_brk(1));

        self.emit_mov_imm64(X12, total - u64::from(TCB_BYTES));
        self.emit_u32(enc_add_reg(X12, X11, X12));
        self.emit_u32(enc_str_uimm(X11, X12, 2));
        self.emit_mov_imm64(X13, total);
        self.emit_u32(enc_str_uimm(X13, X12, 3));
        self.emit_u32(enc_sub_imm(X1, X12, 32, false));
        self.emit_u32(enc_str_uimm(X9, X1, 0));
        self.emit_u32(enc_str_uimm(X10, X1, 1));
        self.emit_u32(enc_str_uimm(X12, X1, 2));

        self.emit_mov_imm64(X0, CLONE_FLAGS);
        self.emit_u32(enc_mov_reg(X2, X12));
        self.emit_u32(enc_movz(X3, 0, 0));
        self.emit_u32(enc_mov_reg(X4, X12));
        self.emit_u32(enc_movz(X8, SYS_CLONE as u16, 0));
        self.emit_u32(enc_svc0());
        let child = self.emit_cbz_placeholder(X0);
        self.emit_u32(enc_cmp_imm(X0, 0));
        self.emit_u32(enc_b_cond(COND_GT, 2));
        self.emit_u32(enc_brk(1));
        self.emit_u32(enc_mov_reg(X0, X12));
        self.emit_u32(enc_ret());

        let child_off = self.code.len();
        let _ = self.patch_cbz(child, X0, child_off);
        self.emit_u32(enc_movz(FP, 0, 0));
        self.emit_u32(enc_ldr_uimm(X9, SP, 0));
        self.emit_u32(enc_ldr_uimm(X0, SP, 1));
        self.emit_u32(enc_blr(X9));
        self.emit_u32(enc_ldr_uimm(X9, SP, 2));
        self.emit_u32(enc_add_imm(X9, X9, 8, false));
        self.emit_u32(enc_stlr(X0, X9));
        self.emit_u32(enc_movz(X0, 0, 0));
        self.emit_u32(enc_movz(X8, SYS_EXIT, 0));
        self.emit_u32(enc_svc0());
        self.emit_u32(enc_brk(1));
    }

    pub(super) fn emit_linux_futex(&mut self, op: u16) {
        self.emit_u32(enc_movz(X1, op, 0));
        self.emit_u32(enc_movz(X3, 0, 0));
        self.emit_u32(enc_movz(X8, SYS_FUTEX, 0));
        self.emit_u32(enc_svc0());
    }

    pub(crate) fn emit_linux_runtime_thread_join(&mut self) {
        self.begin_runtime("$rt_thread_join");
        self.emit_u32(enc_mov_reg(X9, X0));
        let wait = self.code.len();
        self.emit_u32(enc_ldar_w(X10, X9));
        let done = self.emit_cbz_placeholder(X10);
        self.emit_u32(enc_mov_reg(X0, X9));
        self.emit_u32(enc_mov_reg(X2, X10));
        self.emit_linux_futex(0);
        self.emit_loop_back(wait);

        let done_off = self.code.len();
        let _ = self.patch_cbz(done, X10, done_off);
        self.emit_u32(enc_add_imm(X11, X9, 8, false));
        self.emit_u32(enc_ldar(X12, X11));
        self.emit_u32(enc_ldr_uimm(X0, X9, 2));
        self.emit_u32(enc_ldr_uimm(X1, X9, 3));
        self.emit_u32(enc_movz(X8, SYS_MUNMAP as u16, 0));
        self.emit_u32(enc_svc0());
        self.emit_u32(enc_mov_reg(X0, X12));
        self.emit_u32(enc_ret());
    }
}
