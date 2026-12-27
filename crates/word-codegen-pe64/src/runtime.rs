use super::*;

impl CodegenPe64 {
    pub(super) fn emit_runtime_win_write(&mut self) {
        let frame = self.emit_enter(CallTarget::WinWrite, 48, &[RBX, R12]);
        self.emit_mov_reg_reg(RBX, RDX);
        self.emit_mov_reg_reg(R12, R8);

        self.emit(&[0x48, 0x83, 0xf9, 0x01]);
        let jne_stderr = self.emit_jnz_placeholder();
        self.emit(&[0xb9]);
        self.emit_u32((-11i32) as u32);
        self.emit_iat_call("GetStdHandle");
        let jmp_write_1 = self.emit_jmp_placeholder();

        let check_stderr = self.code.len();
        self.patch_rel32_unchecked(jne_stderr, check_stderr);
        self.emit(&[0x48, 0x83, 0xf9, 0x02]);
        let jne_raw = self.emit_jnz_placeholder();
        self.emit(&[0xb9]);
        self.emit_u32((-12i32) as u32);
        self.emit_iat_call("GetStdHandle");
        let jmp_write_2 = self.emit_jmp_placeholder();

        let raw_handle = self.code.len();
        self.patch_rel32_unchecked(jne_raw, raw_handle);
        self.emit_mov_reg_reg(RAX, RCX);

        let do_write = self.code.len();
        self.patch_rel32_unchecked(jmp_write_1, do_write);
        self.patch_rel32_unchecked(jmp_write_2, do_write);

        self.emit(&[0x48, 0xc7, 0x44, 0x24, 0x28, 0x00, 0x00, 0x00, 0x00]);
        self.emit(&[0x48, 0xc7, 0x44, 0x24, 0x20, 0x00, 0x00, 0x00, 0x00]);
        self.emit_mov_reg_reg(RCX, RAX);
        self.emit_mov_reg_reg(RDX, RBX);
        self.emit_mov_reg_reg(R8, R12);
        self.emit(&[0x4c, 0x8d, 0x4c, 0x24, 0x28]);
        self.emit_iat_call("WriteFile");

        self.emit(&[0x85, 0xc0]);
        let jz_err = self.emit_jz_placeholder();
        self.emit(&[0x8b, 0x44, 0x24, 0x28]);
        let jmp_done = self.emit_jmp_placeholder();

        let err_off = self.code.len();
        self.patch_rel32_unchecked(jz_err, err_off);
        self.emit_mov_rax_imm64(-1);

        let done_off = self.code.len();
        self.patch_rel32_unchecked(jmp_done, done_off);
        self.emit_epilogue(&frame);
    }

    pub(super) fn emit_runtime_win_writeln(&mut self) {
        let frame = self.emit_enter(CallTarget::WinWriteln, 40, &[RBX]);
        self.emit(&[0x31, 0xdb]);
        self.emit(&[0x48, 0x85, 0xd2]);
        let jz_nl = self.emit_jz_placeholder();
        self.emit_mov_reg_reg(R8, RDX);
        self.emit_mov_reg_reg(RDX, RCX);
        self.emit_mov_reg_imm64(RCX, 1);
        self.emit_call_target(CallTarget::WinWrite);
        self.emit(&[0x48, 0x85, 0xc0]);
        let js_err1 = self.emit_jcc_placeholder(0x88);
        self.emit_mov_reg_reg(RBX, RAX);

        let nl_off = self.code.len();
        self.patch_rel32_unchecked(jz_nl, nl_off);
        self.emit(&[0xc6, 0x44, 0x24, 0x20, 0x0a]);
        self.emit_mov_reg_imm64(RCX, 1);
        self.emit(&[0x48, 0x8d, 0x54, 0x24, 0x20]);
        self.emit_mov_reg_imm64(R8, 1);
        self.emit_call_target(CallTarget::WinWrite);
        self.emit(&[0x48, 0x85, 0xc0]);
        let js_err2 = self.emit_jcc_placeholder(0x88);
        self.emit(&[0x48, 0x01, 0xd8]);
        let jmp_done = self.emit_jmp_placeholder();

        let err_off = self.code.len();
        self.patch_rel32_unchecked(js_err1, err_off);
        self.patch_rel32_unchecked(js_err2, err_off);
        self.emit_mov_rax_imm64(-1);

        let done_off = self.code.len();
        self.patch_rel32_unchecked(jmp_done, done_off);
        self.emit_epilogue(&frame);
    }

    pub(super) fn emit_runtime_print_i64(&mut self) {
        let frame = self.emit_enter(CallTarget::PrintI64, 64, &[]);
        self.emit_lea_reg_disp(R8, RSP, 64);
        self.emit_mov_reg_reg(R9, R8);

        self.emit(&[0x48, 0x85, 0xd2]);
        let skip_nl = self.emit_jz_placeholder();
        self.emit(&[0x49, 0xff, 0xc9, 0x41, 0xc6, 0x01, 0x0a]);
        let after_nl = self.code.len();
        self.patch_rel32_unchecked(skip_nl, after_nl);

        self.emit(&[0x4d, 0x31, 0xd2]);
        self.emit_mov_reg_reg(RAX, RCX);
        self.emit(&[0x48, 0x85, 0xc0]);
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

        self.emit(&[0x4d, 0x29, 0xc8]);
        self.emit_mov_reg_reg(RDX, R9);
        self.emit_mov_reg_imm64(RCX, 1);
        self.emit_call_target(CallTarget::WinWrite);

        self.emit_epilogue(&frame);
    }

    pub(super) fn emit_runtime_win_alloc(&mut self, target: CallTarget) {
        let frame = self.emit_enter(target, 32, &[]);
        if target == CallTarget::WinTryAlloc {
            self.emit_lea_reg_disp(RDX, RCX, -1);
            self.emit_mov_reg_imm64(RAX, 0);
            self.emit_alu(Alu::Cmp, RDX, Operand::Imm(268435455));
            let invalid = self.emit_jcc_placeholder(0x87);
            self.emit_mov_reg_reg(RDX, RCX);
            self.emit_virtual_alloc();
            self.patch_rel32_unchecked(invalid, self.code.len());
        } else {
            self.emit_mov_reg_reg(RDX, RCX);
            self.emit_virtual_alloc();
            let ok = self.emit_jnz_placeholder();
            self.emit_mov_reg_imm64(RCX, 137);
            self.emit_iat_call("ExitProcess");
            self.emit(&[0xcc]);
            self.patch_rel32_unchecked(ok, self.code.len());
        }
        self.emit_epilogue(&frame);
    }

    pub(super) fn emit_runtime_win_realloc(&mut self) {
        let frame = self.emit_enter(CallTarget::WinRealloc, 32, &[RBX, R12, RSI, RDI]);
        for reg in [RCX, RDX, R8] {
            self.emit_reg_op(true, &[0x85], reg, reg);
            self.emit(&[0x7f, 0x02, 0x0f, 0x0b]);
        }
        self.emit_mov_reg_reg(RBX, RCX);
        self.emit_mov_reg_reg(R12, RDX);
        self.emit_reg_op(true, &[0x39], R8, R12);
        self.emit_reg_op(true, &[0x0f, 0x47], R12, R8);
        self.emit_mov_reg_reg(RCX, R8);
        self.emit_call_target(CallTarget::WinAlloc);
        self.emit_mov_reg_reg(RSI, RBX);
        self.emit_mov_reg_reg(RDI, RAX);
        self.emit_mov_reg_reg(RCX, R12);
        self.emit(&[0xf3, 0xa4]);
        self.emit_mov_reg_reg(RCX, RBX);
        self.emit_mov_reg_reg(RBX, RAX);
        self.emit_call_target(CallTarget::WinFree);
        self.emit(&[0x85, 0xc0, 0x74, 0x02, 0x0f, 0x0b]);
        self.emit_mov_reg_reg(RAX, RBX);
        self.emit_epilogue(&frame);
    }

    pub(super) fn emit_runtime_win_free(&mut self) {
        let frame = self.emit_enter(CallTarget::WinFree, 32, &[]);
        self.emit(&[0x31, 0xd2]);
        self.emit(&[0x41, 0xb8, 0x00, 0x80, 0x00, 0x00]);
        self.emit_iat_call("VirtualFree");

        self.emit(&[0x85, 0xc0]);
        let jz_err = self.emit_jz_placeholder();
        self.emit(&[0x31, 0xc0]);
        let jmp_done = self.emit_jmp_placeholder();

        let err_off = self.code.len();
        self.patch_rel32_unchecked(jz_err, err_off);
        self.emit_mov_rax_imm64(-1);

        let done_off = self.code.len();
        self.patch_rel32_unchecked(jmp_done, done_off);
        self.emit_epilogue(&frame);
    }

    pub(super) fn emit_runtime_win_qpc(&mut self) {
        let frame = self.emit_enter(CallTarget::WinQpc, 48, &[]);
        self.emit_mov_imm32(RAX, 0);
        self.emit_store_reg_disp(RSP, 32, RAX, MemWidth::I64);
        self.emit_store_reg_disp(RSP, 40, RAX, MemWidth::I64);
        self.emit_lea_reg_disp(RCX, RSP, 40);
        self.emit_iat_call("QueryPerformanceFrequency");
        self.emit_lea_reg_disp(RCX, RSP, 32);
        self.emit_iat_call("QueryPerformanceCounter");
        self.emit_load_reg_disp(RAX, RSP, 32, MemWidth::I64);
        self.emit_mov_imm32(RCX, 1_000_000_000);
        self.emit_group(0xf7, 4, RCX);
        self.emit_load_reg_disp(RCX, RSP, 40, MemWidth::I64);
        self.emit_alu(Alu::Cmp, RDX, Operand::Reg(RCX));
        let fits = self.emit_jcc_placeholder(0x82);
        self.emit_mov_imm32(RAX, 0);
        self.emit_epilogue(&frame);
        self.patch_rel32_unchecked(fits, self.code.len());
        self.emit_group(0xf7, 6, RCX);
        self.emit_epilogue(&frame);
    }
}
