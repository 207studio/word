use super::*;

const PATH: i32 = 64;
const PATH_LIMIT: i32 = 4095;
pub(super) const PATH_FRAME: u32 = PATH as u32 + 8192;
const INFO: i32 = PATH_FRAME as i32 + 8;
const FIND_NAME: i32 = INFO + 44;
const NAME_UTF8: i32 = INFO + 592;
const FILE_ATTRIBUTE_DIRECTORY: i32 = 0x10;
const FILE_ATTRIBUTE_DEVICE: i32 = 0x40;
const ERROR_NO_MORE_FILES: i32 = 18;
const ERROR_FILE_NOT_FOUND: i32 = 2;
const ERROR_PATH_NOT_FOUND: i32 = 3;
const ERROR_DIRECTORY: i64 = 267;

impl CodegenPe64 {
    pub(super) fn emit_runtime_seek(&mut self) {
        let frame = self.emit_enter(CallTarget::FsSeek, 40, &[RBX, RSI]);
        self.emit_mov_reg_imm64(RAX, -ERROR_INVALID_PARAMETER);
        self.emit_alu(Alu::Cmp, R8, Operand::Imm(2));
        let invalid = self.emit_jcc_placeholder(JA);
        self.emit_mov_reg_reg(RBX, RDX);
        self.emit_mov_reg_reg(RSI, R8);
        self.emit_call_target(CallTarget::FdHandle);
        self.emit_mov_reg_reg(RCX, RAX);
        self.emit_mov_reg_reg(RDX, RBX);
        self.emit_lea_reg_disp(R8, RSP, 32);
        self.emit_mov_reg_reg(R9, RSI);
        self.emit_iat_call("SetFilePointerEx");
        self.emit(&[0x85, 0xc0]);
        let failed = self.emit_jz_placeholder();
        self.emit_load_reg_disp(RAX, RSP, 32, MemWidth::I64);
        let done = self.emit_jmp_placeholder();
        self.bind(failed);
        self.emit_call_target(CallTarget::LastError);
        self.bind(invalid);
        self.bind(done);
        self.emit_epilogue(&frame);
    }

    pub(super) fn emit_wide_path(&mut self) -> usize {
        self.emit_test(Operand::Reg(RDX));
        let empty = self.emit_jcc_placeholder(0x8e);
        self.emit_alu(Alu::Cmp, RDX, Operand::Imm(PATH_LIMIT));
        let long = self.emit_jcc_placeholder(JA);
        self.emit_mov_reg_reg(R8, RCX);
        self.emit_mov_reg_reg(RDI, RCX);
        self.emit_mov_reg_reg(RCX, RDX);
        self.emit_mov_reg_imm64(RAX, 0);
        self.emit(&[0xfc, 0xf2, 0xae]);
        let nul = self.emit_jz_placeholder();
        self.emit_lea_reg_disp(RDI, RSP, PATH);
        self.emit_mov_reg_reg(R9, RDX);
        self.emit_utf16(RDI, PATH_LIMIT);
        let valid = self.emit_jnz_placeholder();
        self.bind(empty);
        self.bind(nul);
        self.emit_mov_reg_imm64(RAX, -ERROR_INVALID_PARAMETER);
        let rejected = self.emit_jmp_placeholder();
        self.bind(long);
        self.emit_mov_reg_imm64(RAX, -ERROR_FILENAME_EXCED_RANGE);
        self.bind(rejected);
        let failed = self.emit_jmp_placeholder();
        self.bind(valid);
        self.emit_memory(true, &[0x8d], RDI, RDI, Some((RAX, 1)), 0);
        self.emit_mov_reg_imm64(RAX, 0);
        self.emit_store_reg_disp(RDI, 0, RAX, MemWidth::U16);
        self.emit_lea_reg_disp(RCX, RSP, PATH);
        failed
    }

    pub(super) fn emit_runtime_path(&mut self, target: CallTarget) {
        let (locals, min) = match target {
            CallTarget::FsStat => (INFO as u32 + 36, 3),
            CallTarget::FsReadDir => (NAME_UTF8 as u32 + 780, 0),
            CallTarget::FsRemoveFile => (PATH_FRAME, 0),
            _ => unreachable!(),
        };
        let frame = self.emit_enter(target, locals, &[RBX, RSI, RDI, R12]);
        let invalid = if target != CallTarget::FsRemoveFile {
            self.emit_mov_reg_imm64(RAX, -ERROR_INVALID_PARAMETER);
            self.emit_alu(Alu::Cmp, R9, Operand::Imm(min));
            let invalid = self.emit_jcc_placeholder(0x8c);
            self.emit_mov_reg_reg(RSI, R8);
            self.emit_mov_reg_reg(RBX, R9);
            Some(invalid)
        } else {
            None
        };
        let bad_path = self.emit_wide_path();
        if target == CallTarget::FsReadDir {
            self.emit_read_dir();
        } else {
            if target == CallTarget::FsStat {
                self.emit_mov_reg_imm64(RDX, 0);
                self.emit_lea_reg_disp(R8, RSP, INFO);
                self.emit_iat_call("GetFileAttributesExW");
            } else {
                self.emit_iat_call("DeleteFileW");
            }
            self.emit(&[0x85, 0xc0]);
            let failed = self.emit_jz_placeholder();
            if target == CallTarget::FsStat {
                self.emit_stat_words();
            }
            self.emit_mov_reg_imm64(RAX, 0);
            let done = self.emit_jmp_placeholder();
            self.bind(failed);
            self.emit_call_target(CallTarget::LastError);
            self.bind(done);
        }
        if let Some(invalid) = invalid {
            self.bind(invalid);
        }
        self.bind(bad_path);
        self.emit_epilogue(&frame);
    }

    fn emit_stat_words(&mut self) {
        self.emit_load_reg_disp(RAX, RSP, INFO + 28, MemWidth::I64);
        self.emit(&[0x48, 0xc1, 0xc0, 32]);
        self.emit_store_reg_disp(RSI, 0, RAX, MemWidth::I64);
        self.emit_load_reg_disp(RBX, RSP, INFO, MemWidth::U32);
        self.emit_mov_reg_imm64(RAX, 0);
        self.emit_test_rbx(FILE_ATTRIBUTE_DEVICE as u32);
        let device = self.emit_jnz_placeholder();
        self.emit_test_rbx(FILE_ATTRIBUTE_DIRECTORY as u32);
        self.emit_setcc(RAX, 0x95);
        self.emit_alu(Alu::Add, RAX, Operand::Imm(1));
        self.bind(device);
        self.emit_store_reg_disp(RSI, 8, RAX, MemWidth::I64);
        self.emit_load_reg_disp(RAX, RSP, INFO + 20, MemWidth::I64);
        self.emit_mov_reg_imm64(RDX, 0);
        self.emit_mov_reg_imm64(RCX, 10_000_000);
        self.emit(&[0x48, 0xf7, 0xf1]);
        self.emit_mov_reg_imm64(RCX, 11_644_473_600);
        self.emit_alu(Alu::Sub, RAX, Operand::Reg(RCX));
        self.emit_store_reg_disp(RSI, 16, RAX, MemWidth::I64);
    }

    fn emit_read_dir(&mut self) {
        self.emit_iat_call("GetFileAttributesW");
        self.emit(&[0x83, 0xf8, 0xff]);
        let missing = self.emit_jz_placeholder();
        self.emit_alu(Alu::And, RAX, Operand::Imm(FILE_ATTRIBUTE_DIRECTORY));
        let not_dir = self.emit_jz_placeholder();
        self.emit_load_reg_disp(RAX, RDI, -2, MemWidth::U16);
        self.emit_alu(Alu::Cmp, RAX, Operand::Imm(92));
        let backslash = self.emit_jz_placeholder();
        self.emit_alu(Alu::Cmp, RAX, Operand::Imm(47));
        let slash = self.emit_jz_placeholder();
        self.emit_mov_reg_imm64(RAX, 92);
        self.emit_store_reg_disp(RDI, 0, RAX, MemWidth::U16);
        self.emit_alu(Alu::Add, RDI, Operand::Imm(2));
        self.bind(backslash);
        self.bind(slash);
        self.emit_mov_reg_imm64(RAX, 42);
        self.emit_store_reg_disp(RDI, 0, RAX, MemWidth::U32);
        self.emit_lea_reg_disp(RCX, RSP, PATH);
        self.emit_lea_reg_disp(RDX, RSP, INFO);
        self.emit_iat_call("FindFirstFileW");
        self.emit_alu(Alu::Cmp, RAX, Operand::Imm(-1));
        let failed = self.emit_jz_placeholder();
        self.emit_mov_reg_reg(R12, RAX);
        self.emit_mov_reg_reg(RDI, RSI);
        let next = self.code.len();
        self.emit_lea_reg_disp(R8, RSP, FIND_NAME);
        self.emit_mov_reg_imm64(R9, -1);
        self.emit_lea_reg_disp(R10, RSP, NAME_UTF8);
        self.emit_mov_reg_imm64(R11, 780);
        self.emit_utf8(R10, R11);
        let conversion = self.emit_jz_placeholder();
        self.emit_alu(Alu::Sub, RBX, Operand::Reg(RAX));
        let overflow = self.emit_jcc_placeholder(JB);
        self.emit_mov_reg_reg(RCX, RAX);
        self.emit_mov_reg_reg(RDX, RSI);
        self.emit_lea_reg_disp(RSI, RSP, NAME_UTF8);
        self.emit(&[0xfc, 0xf3, 0xa4]);
        self.emit_mov_reg_reg(RSI, RDX);
        self.emit_mov_reg_reg(RCX, R12);
        self.emit_lea_reg_disp(RDX, RSP, INFO);
        self.emit_iat_call("FindNextFileW");
        self.emit(&[0x85, 0xc0]);
        let more = self.emit_jnz_placeholder();
        self.jump_to(more, next);
        self.emit_call_target(CallTarget::LastError);
        self.emit_alu(Alu::Cmp, RAX, Operand::Imm(-ERROR_NO_MORE_FILES));
        let enumeration = self.emit_jnz_placeholder();
        self.emit_alu(Alu::Sub, RDI, Operand::Reg(RSI));
        let complete = self.emit_jmp_placeholder();
        self.bind(conversion);
        self.emit_call_target(CallTarget::LastError);
        self.bind(enumeration);
        self.emit_mov_reg_reg(RDI, RAX);
        let error = self.emit_jmp_placeholder();
        self.bind(overflow);
        self.emit_mov_reg_imm64(RDI, -75);
        self.bind(complete);
        self.bind(error);
        self.emit_mov_reg_reg(RCX, R12);
        self.emit_iat_call("FindClose");
        self.emit(&[0x85, 0xc0]);
        let close_failed = self.emit_jz_placeholder();
        self.emit_mov_reg_reg(RAX, RDI);
        let closed = self.emit_jmp_placeholder();

        self.bind(not_dir);
        self.emit_mov_reg_imm64(RAX, -ERROR_DIRECTORY);
        let rejected = self.emit_jmp_placeholder();
        self.bind(failed);
        self.emit_call_target(CallTarget::LastError);
        self.emit_alu(Alu::Cmp, RAX, Operand::Imm(-ERROR_FILE_NOT_FOUND));
        let search_error = self.emit_jnz_placeholder();
        self.emit_mov_reg_imm64(RAX, 0);
        let empty = self.emit_jmp_placeholder();
        self.bind(missing);
        self.bind(close_failed);
        self.emit_call_target(CallTarget::LastError);
        self.bind(search_error);
        self.bind(closed);
        self.emit_alu(Alu::Cmp, RAX, Operand::Imm(-ERROR_PATH_NOT_FOUND));
        let done = self.emit_jnz_placeholder();
        self.emit_mov_reg_imm64(RAX, -i64::from(ERROR_FILE_NOT_FOUND));
        self.bind(empty);
        self.bind(rejected);
        self.bind(done);
    }
}
