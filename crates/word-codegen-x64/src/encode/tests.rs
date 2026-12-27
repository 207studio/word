use super::*;
use word_ir::{IrBinOp, IrType};

#[derive(Default)]
struct Bytes<const BASE: u8>(Vec<u8>);

impl<const BASE: u8> Encode for Bytes<BASE> {
    const STACK_BASE: Reg = Reg::new(BASE);

    fn buffer(&mut self) -> &mut Vec<u8> {
        &mut self.0
    }
}

impl<const BASE: u8> Integer for Bytes<BASE> {}
impl<const BASE: u8> Scalar for Bytes<BASE> {}

#[test]
fn memcopy_snapshots_unaligned_words_and_bounds_large_loops() {
    let encode = |size, simd| {
        let mut code = Bytes::<5>::default();
        memcopy::emit(&mut code, R10, R11, size, simd);
        code.0
    };
    assert_eq!(
        encode(7, true),
        [0x41, 0x8b, 0x03, 0x41, 0x8b, 0x53, 3, 0x41, 0x89, 0x02, 0x41, 0x89, 0x52, 3]
    );
    for simd in [false, true] {
        let code = encode(4099, simd);
        assert_eq!(code.len(), encode(i32::MAX, simd).len());
        assert_eq!(code.windows(4).any(|w| w == [0xf3, 0x41, 0x0f, 0x6f]), simd);
        assert_eq!(
            code.windows(4).any(|w| w == [0x49, 0x8b, 0x0c, 0x03]),
            !simd
        );
    }
}

#[test]
fn immediate_widths_preserve_zero_and_sign_extension() {
    let mut code = Bytes::<5>::default();
    code.emit_mov_reg_imm64(R8, 0);
    code.emit_mov_reg_imm64(R9, u32::MAX.into());
    code.emit_mov_reg_imm64(R10, -1);
    code.emit_mov_reg_imm64(R11, 1 << 32);
    assert_eq!(
        code.0,
        [
            0x45, 0x31, 0xc0, 0x41, 0xb9, 0xff, 0xff, 0xff, 0xff, 0x49, 0xc7, 0xc2, 0xff, 0xff,
            0xff, 0xff, 0x49, 0xbb, 0, 0, 0, 0, 1, 0, 0, 0,
        ]
    );
}

#[test]
fn right_shifts_follow_operand_signedness_for_both_count_forms() {
    use IrType::*;

    let value = Operand::Reg(RAX);
    for (ty, modrm) in [
        (I8, 0xf8),
        (I16, 0xf8),
        (I32, 0xf8),
        (I64, 0xf8),
        (U8, 0xe8),
        (U16, 0xe8),
        (U32, 0xe8),
        (U64, 0xe8),
        (Usize, 0xe8),
    ] {
        let mut code = Bytes::<4>::default();
        code.emit_binop(IrBinOp::Shr, ty, value, value, Operand::Imm(3))
            .unwrap();
        assert_eq!(code.0, [0x48, 0xc1, modrm, 3], "{ty:?} immediate");
        code.0.clear();
        code.emit_binop(IrBinOp::Shr, ty, value, value, Operand::Reg(RDX))
            .unwrap();
        assert_eq!(
            code.0,
            [0x48, 0x89, 0xd1, 0x48, 0xd3, modrm],
            "{ty:?} register"
        );
    }
}

#[test]
fn stack_operands_follow_the_frame_base() {
    let mut rbp = Bytes::<5>::default();
    let mut rsp = Bytes::<4>::default();
    rbp.emit_read(R10, Operand::Stack(0));
    rsp.emit_read(R10, Operand::Stack(0));
    rbp.emit_write(Operand::Stack(-128), R9);
    rsp.emit_write(Operand::Stack(128), R9);
    assert_eq!(rbp.0, [0x4c, 0x8b, 0x55, 0, 0x4c, 0x89, 0x4d, 0x80]);
    assert_eq!(
        rsp.0,
        [0x4c, 0x8b, 0x14, 0x24, 0x4c, 0x89, 0x8c, 0x24, 0x80, 0, 0, 0]
    );
}

#[test]
fn scaled_index_and_low_byte_forms_keep_rex_bits() {
    let mut code = Bytes::<5>::default();
    code.emit_value_load(
        Operand::Reg(R9),
        Reg::new(13),
        Some((R10, 3)),
        0,
        MemWidth::I16,
    );
    code.emit_store_reg_disp(RSP, -1, RSI, MemWidth::U8);
    code.emit_int_cast(Operand::Reg(RDX), Operand::Reg(RDI), IrType::U8);
    assert_eq!(
        code.0,
        [0x4f, 0x0f, 0xbf, 0x4c, 0xd5, 0, 0x40, 0x88, 0x74, 0x24, 0xff, 0x40, 0x0f, 0xb6, 0xd7]
    );
}

#[test]
fn rel32_uses_the_end_of_each_displacement() {
    let mut code = Bytes::<5>::default();
    let call = code.emit_call_rel32();
    let branch = code.emit_jnz_placeholder();
    let lea = code.emit_lea_rip(R11);
    code.patch_rel32_unchecked(call, code.0.len());
    code.patch_rel32_unchecked(branch, 0);
    code.patch_rel32_unchecked(lea, 5);
    assert_eq!(
        code.0,
        [
            0xe8, 13, 0, 0, 0, 0x0f, 0x85, 0xf5, 0xff, 0xff, 0xff, 0x4c, 0x8d, 0x1d, 0xf3, 0xff,
            0xff, 0xff
        ]
    );
}

#[test]
fn scalar_sse_prefix_precedes_extended_register_bits() {
    let mut code = Bytes::<5>::default();
    code.emit_binop(
        IrBinOp::FAdd,
        IrType::F64,
        Operand::Xmm(R10),
        Operand::Xmm(R8),
        Operand::Xmm(R9),
    )
    .unwrap();
    code.emit_xmm_to_gpr(R11, R10, false);
    assert_eq!(
        code.0,
        [
            0xf3, 0x45, 0x0f, 0x7e, 0xd0, 0xf2, 0x45, 0x0f, 0x58, 0xd1, 0x66, 0x45, 0x0f, 0x7e,
            0xd3
        ]
    );
}

#[test]
fn locked_memory_ops_keep_prefix_and_extended_base() {
    let mut code = Bytes::<4>::default();
    code.emit_atomic_store(Reg::new(13));
    code.emit_atomic_cas(Reg::new(12), R11);
    code.emit_atomic_fetch_add(RSP);
    assert_eq!(
        code.0,
        [
            0x49, 0x87, 0x45, 0, 0xf0, 0x4d, 0x0f, 0xb1, 0x1c, 0x24, 0xf0, 0x48, 0x0f, 0xc1, 0x04,
            0x24
        ]
    );
}
