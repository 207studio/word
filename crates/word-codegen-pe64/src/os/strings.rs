use super::*;

const R13: Reg = Reg::new(13);
const CP_UTF8: i64 = 65001;
pub(super) const MAX_WCHARS: i32 = 32768;

impl CodegenPe64 {
    pub(super) fn emit_utf16(&mut self, ptr: Reg, capacity: i32) {
        self.emit_store_reg_disp(RSP, 32, ptr, MemWidth::I64);
        self.emit_set_stack(40, capacity.into());
        self.emit_mov_reg_imm64(RCX, CP_UTF8);
        self.emit_mov_reg_imm64(RDX, 8);
        self.emit_iat_call("MultiByteToWideChar");
        self.emit(&[0x89, 0xc0, 0x85, 0xc0]);
    }

    pub(super) fn emit_utf8(&mut self, ptr: Reg, capacity: Reg) {
        self.emit_store_reg_disp(RSP, 32, ptr, MemWidth::I64);
        self.emit_store_reg_disp(RSP, 40, capacity, MemWidth::I64);
        self.emit_set_stack(48, 0);
        self.emit_set_stack(56, 0);
        self.emit_mov_reg_imm64(RCX, CP_UTF8);
        self.emit_mov_reg_imm64(RDX, 0);
        self.emit_iat_call("WideCharToMultiByte");
        self.emit(&[0x89, 0xc0, 0x85, 0xc0]);
    }

    pub(super) fn emit_runtime_cwd(&mut self) {
        let frame = self.emit_enter(CallTarget::Cwd, 64 + 2 * MAX_WCHARS as u32, &[RBX, RSI]);
        self.emit_mov_reg_reg(RSI, RCX);
        self.emit_mov_reg_reg(RBX, RDX);
        self.emit_test(Operand::Reg(RBX));
        let invalid = self.emit_jcc_placeholder(0x8e);
        self.emit_clamp_rbx(i64::from(MAX_WCHARS) * 3);
        self.emit_mov_reg_imm64(RCX, MAX_WCHARS.into());
        self.emit_lea_reg_disp(RDX, RSP, 64);
        self.emit_iat_call("GetCurrentDirectoryW");
        self.emit(&[0x89, 0xc0, 0x85, 0xc0]);
        let failed = self.emit_jz_placeholder();
        self.emit_alu(Alu::Cmp, RAX, Operand::Imm(MAX_WCHARS));
        let long = self.emit_jcc_placeholder(JAE);
        self.emit_lea_reg_disp(R8, RSP, 64);
        self.emit_mov_reg_reg(R9, RAX);
        self.emit_utf8(RSI, RBX);
        let ok = self.emit_jnz_placeholder();
        self.bind(invalid);
        self.bind(failed);
        self.bind(long);
        self.emit_mov_reg_imm64(RAX, -1);
        self.bind(ok);
        self.emit_epilogue(&frame);
    }

    pub(crate) fn emit_args_init(&mut self, argv: bool) {
        let pointers = if argv { MAX_WCHARS as u32 + 1 } else { 0 };
        self.args_offset = self.bss_reserve(8 + 8 * pointers);
        self.emit_lea_bss(RBX, self.args_offset);
        self.emit_iat_call("GetCommandLineW");
        self.emit_mov_reg_reg(RCX, RAX);
        self.emit_mov_reg_reg(RDX, RBX);
        self.emit_import_call(SHELL32, "CommandLineToArgvW");
        self.emit_test(Operand::Reg(RAX));
        let failed = self.emit_jz_placeholder();
        self.emit_mov_reg_reg(RSI, RAX);
        if argv {
            let data = self.bss_reserve(3 * MAX_WCHARS as u32);
            self.emit_lea_bss(RDI, data);
            self.emit_lea_reg_disp(R12, RDI, 3 * MAX_WCHARS);
            self.emit_load_reg_disp(RAX, RBX, 0, MemWidth::U32);
            self.emit_alu(Alu::Cmp, RAX, Operand::Imm(MAX_WCHARS));
            let too_many = self.emit_jcc_placeholder(JA);
            self.emit_mov_reg_imm64(R13, 0);
            let next = self.code.len();
            self.emit_memory(true, &[0x89], RDI, RBX, Some((R13, 3)), 8);
            self.emit_load_reg_disp(RAX, RBX, 0, MemWidth::U32);
            self.emit_alu(Alu::Cmp, R13, Operand::Reg(RAX));
            let done = self.emit_jz_placeholder();
            self.emit_memory(true, &[0x8b], R8, RSI, Some((R13, 3)), 0);
            self.emit_mov_reg_imm64(R9, -1);
            self.emit_mov_reg_reg(R10, R12);
            self.emit_alu(Alu::Sub, R10, Operand::Reg(RDI));
            let full = self.emit_jz_placeholder();
            self.emit_utf8(RDI, R10);
            let invalid = self.emit_jz_placeholder();
            self.emit_alu(Alu::Add, RDI, Operand::Reg(RAX));
            self.emit_alu(Alu::Add, R13, Operand::Imm(1));
            let again = self.emit_jmp_placeholder();
            self.jump_to(again, next);
            self.bind(too_many);
            self.bind(full);
            self.bind(invalid);
            self.emit_mov_reg_imm64(RAX, 0);
            self.emit_store_reg_disp(RBX, 0, RAX, MemWidth::I64);
            self.bind(done);
        }
        self.emit_mov_reg_reg(RCX, RSI);
        self.emit_iat_call("LocalFree");
        let ready = self.emit_jmp_placeholder();
        self.bind(failed);
        self.emit_store_reg_disp(RBX, 0, RAX, MemWidth::I64);
        self.bind(ready);
    }

    pub(super) fn emit_argv(&mut self) {
        self.emit_lea_bss(R8, self.args_offset);
        self.emit_mov_reg_imm64(RAX, 0);
        self.emit_mov_reg_imm64(RDX, 0);
        self.emit_load_reg_disp(R9, R8, 0, MemWidth::U32);
        self.emit_alu(Alu::Cmp, RCX, Operand::Reg(R9));
        let invalid = self.emit_jcc_placeholder(JAE);
        self.emit_memory(true, &[0x8b], RAX, R8, Some((RCX, 3)), 8);
        self.emit_memory(true, &[0x8b], RDX, R8, Some((RCX, 3)), 16);
        self.emit_alu(Alu::Sub, RDX, Operand::Reg(RAX));
        self.emit_alu(Alu::Sub, RDX, Operand::Imm(1));
        self.bind(invalid);
    }
}
