use word_ir::ir::{eval_cast, Inst, IrBinOp, IrModule, IrType, IrUnOp};

use crate::testkit::*;

const COMPARES: [IrBinOp; 6] = [
    IrBinOp::FEq,
    IrBinOp::FNe,
    IrBinOp::FLt,
    IrBinOp::FLe,
    IrBinOp::FGt,
    IrBinOp::FGe,
];

fn d(v: f64) -> u64 {
    v.to_bits()
}

fn s(v: f32) -> u64 {
    u64::from(v.to_bits())
}

fn float_op(op: IrBinOp, ty: IrType, a: u64, b: u64) -> IrModule {
    let result = if op.is_float_compare() {
        IrType::Bool
    } else {
        ty
    };
    single(
        &[],
        result,
        &[],
        vec![
            float_const(0, a, ty),
            float_const(1, b, ty),
            bin(2, op, 0, 1),
        ],
        2,
        vec![ty, ty, result],
    )
}

fn assert_compares(ty: IrType, a: u64, b: u64, truth: [bool; 6]) {
    for (op, expected) in COMPARES.into_iter().zip(truth) {
        let m = float_op(op, ty, a, b);
        let opt = check(&m, &[vec![]]);
        assert!(binops(&opt).is_empty(), "{op:?} not folded");
        assert_eq!(
            opt.functions[0].leaf_const_ret,
            Some(i64::from(expected)),
            "{op:?} {ty:?} {a:#x} {b:#x}"
        );
    }
}

fn assert_folds_to_bits(op: IrBinOp, ty: IrType, a: u64, b: u64, expected: u64) {
    let m = float_op(op, ty, a, b);
    let opt = check(&m, &[vec![]]);
    assert_eq!(
        insts(&opt),
        vec![float_const(2, expected, ty)],
        "{op:?} {a:#x} {b:#x}"
    );
    assert_eq!(run(&opt, &[]), scalar(expected as i64));
}

#[test]
fn folds_nan_comparisons_as_unordered_with_only_fne_true() {
    let unordered = [false, true, false, false, false, false];
    for (a, b) in [(f64::NAN, f64::NAN), (f64::NAN, 1.0), (1.0, f64::NAN)] {
        assert_compares(IrType::F64, d(a), d(b), unordered);
        assert_compares(IrType::F32, s(a as f32), s(b as f32), unordered);
    }
}

#[test]
fn folds_signed_zeros_as_equal_and_orders_infinities() {
    let equal = [true, false, false, true, false, true];
    assert_compares(IrType::F64, d(-0.0), d(0.0), equal);
    assert_compares(IrType::F32, s(0.0), s(-0.0), equal);
    let less = [false, true, true, true, false, false];
    assert_compares(IrType::F64, d(f64::NEG_INFINITY), d(f64::MIN), less);
    assert_compares(IrType::F32, s(f32::MAX), s(f32::INFINITY), less);
}

#[test]
fn folds_arithmetic_preserving_the_sign_of_zero() {
    use IrBinOp::{FAdd, FDiv, FMul, FSub};
    for (op, a, b, expected) in [
        (FDiv, 1.0, -0.0, f64::NEG_INFINITY),
        (FDiv, 1.0, 0.0, f64::INFINITY),
        (FAdd, -0.0, 0.0, 0.0),
        (FAdd, -0.0, -0.0, -0.0),
        (FSub, 0.0, 0.0, 0.0),
        (FSub, -0.0, 0.0, -0.0),
        (FMul, -0.0, 5.0, -0.0),
        (FMul, -5.0, -0.0, 0.0),
    ] {
        assert_folds_to_bits(op, IrType::F64, d(a), d(b), d(expected));
        assert_folds_to_bits(
            op,
            IrType::F32,
            s(a as f32),
            s(b as f32),
            s(expected as f32),
        );
    }
}

#[test]
fn folds_rounding_overflow_and_subnormals_bit_exactly() {
    use IrBinOp::{FAdd, FDiv, FMul};
    assert_folds_to_bits(FAdd, IrType::F64, d(0.1), d(0.2), 0x3FD3_3333_3333_3334);
    assert_folds_to_bits(FMul, IrType::F64, d(1e308), d(10.0), d(f64::INFINITY));
    assert_folds_to_bits(FDiv, IrType::F64, 1, d(2.0), 0);
    assert_folds_to_bits(FAdd, IrType::F64, 1, 1, 2);
    assert_folds_to_bits(FAdd, IrType::F32, s(1.0), s(f32::EPSILON / 2.0), s(1.0));
    assert_folds_to_bits(FDiv, IrType::F32, s(1.0), s(3.0), 0x3EAA_AAAB);
    assert_folds_to_bits(
        FMul,
        IrType::F32,
        s(f32::MAX),
        s(-2.0),
        s(f32::NEG_INFINITY),
    );
}

#[test]
fn leaves_nan_producing_arithmetic_to_the_runtime() {
    use IrBinOp::{FAdd, FDiv, FMul, FSub};
    let inf = f64::INFINITY;
    for (op, a, b) in [
        (FSub, inf, inf),
        (FMul, 0.0, inf),
        (FDiv, 0.0, 0.0),
        (FDiv, inf, inf),
        (FAdd, f64::NAN, 1.0),
    ] {
        for (ty, x, y) in [
            (IrType::F64, d(a), d(b)),
            (IrType::F32, s(a as f32), s(b as f32)),
        ] {
            let opt = check(&float_op(op, ty, x, y), &[vec![]]);
            assert_eq!(binops(&opt), vec![op], "{a} {b} {ty:?}");
        }
    }
}

#[test]
fn applies_no_algebraic_identity_to_float_operations() {
    use IrBinOp::{FAdd, FDiv, FEq, FLe, FMul, FNe, FSub};
    let values = [
        f64::NAN,
        f64::INFINITY,
        f64::NEG_INFINITY,
        -0.0,
        0.0,
        -1.5,
        1e308,
    ];
    let args = unary_args(&values.map(|v| d(v) as i64));
    for (op, constant) in [
        (FAdd, Some(0.0)),
        (FAdd, Some(-0.0)),
        (FSub, Some(0.0)),
        (FMul, Some(1.0)),
        (FMul, Some(0.0)),
        (FDiv, Some(1.0)),
        (FSub, None),
        (FDiv, None),
        (FEq, None),
        (FNe, None),
        (FLe, None),
    ] {
        let result = if op.is_float_compare() {
            IrType::Bool
        } else {
            IrType::F64
        };
        let mut body = Vec::new();
        let rhs = match constant {
            Some(c) => {
                body.push(float_const(1, d(c), IrType::F64));
                1
            }
            None => 0,
        };
        body.push(bin(2, op, 0, rhs));
        let m = single(
            &[IrType::F64],
            result,
            &[],
            body,
            2,
            vec![IrType::F64, IrType::F64, result],
        );
        let opt = check(&m, &args);
        assert_eq!(binops(&opt), vec![op], "{constant:?}");
    }
}

#[test]
fn folds_fneg_by_flipping_only_the_sign_bit() {
    for (ty, bits, sign) in [
        (IrType::F64, 0x7FF8_0000_0000_1234, 1u64 << 63),
        (IrType::F64, 0, 1 << 63),
        (IrType::F64, d(-3.5), 1 << 63),
        (IrType::F32, 0x7FC0_0042, 1 << 31),
        (IrType::F32, s(-0.0), 1 << 31),
    ] {
        let m = single(
            &[],
            ty,
            &[],
            vec![float_const(0, bits, ty), un(1, IrUnOp::FNeg, 0)],
            1,
            vec![ty, ty],
        );
        let opt = check(&m, &[vec![]]);
        assert_eq!(insts(&opt), vec![float_const(1, bits ^ sign, ty)]);
    }
}

fn const_cast(bits: u64, from: IrType, to: IrType) -> IrModule {
    let source = if from.is_float() {
        float_const(0, bits, from)
    } else {
        typed_const(0, bits as i64, from)
    };
    single(
        &[],
        to,
        &[],
        vec![source, cast(1, 0, from, to)],
        1,
        vec![from, to],
    )
}

fn folded_cast(bits: u64, from: IrType, to: IrType) -> i64 {
    let opt = check(&const_cast(bits, from, to), &[vec![]]);
    assert_eq!(
        count(&opt, |i| matches!(i, Inst::Cast { .. })),
        0,
        "{from:?}->{to:?}"
    );
    match insts(&opt)[..] {
        [Inst::ConstInt { val, .. }] => val,
        [Inst::ConstFloat { bits, .. }] => bits as i64,
        ref other => panic!("expected one constant, got {other:?}"),
    }
}

#[test]
fn folds_float_to_int_casts_saturating_and_mapping_nan_to_zero() {
    let values = [
        f64::NAN,
        f64::INFINITY,
        f64::NEG_INFINITY,
        1e300,
        -1e300,
        9.223_372_036_854_776e18,
        4_294_967_296.0,
        300.7,
        -1.5,
        -0.0,
    ];
    for to in [
        IrType::I8,
        IrType::I16,
        IrType::I32,
        IrType::I64,
        IrType::U8,
        IrType::U16,
        IrType::U32,
        IrType::U64,
        IrType::Usize,
    ] {
        for v in values {
            for (from, bits) in [(IrType::F64, d(v)), (IrType::F32, s(v as f32))] {
                assert_eq!(
                    folded_cast(bits, from, to),
                    eval_cast(bits as i64, from, to),
                    "{v} {from:?}->{to:?}"
                );
            }
        }
    }
    assert_eq!(folded_cast(d(f64::NAN), IrType::F64, IrType::I64), 0);
    assert_eq!(
        folded_cast(d(f64::INFINITY), IrType::F64, IrType::I32),
        i64::from(i32::MAX)
    );
    assert_eq!(folded_cast(d(-1.5), IrType::F64, IrType::U8), 0);
    assert_eq!(folded_cast(d(-1.5), IrType::F64, IrType::I64), -1);
    assert_eq!(folded_cast(d(300.7), IrType::F64, IrType::U8), 255);
    assert_eq!(folded_cast(d(1e300), IrType::F64, IrType::U64), -1);
}

#[test]
fn folds_int_to_float_casts_with_nearest_rounding_and_unsigned_sources() {
    let big = (1u64 << 53) + 1;
    assert_eq!(
        folded_cast(big, IrType::I64, IrType::F64),
        d(9_007_199_254_740_992.0) as i64
    );
    assert_eq!(
        folded_cast(u64::MAX, IrType::I64, IrType::F64),
        d(-1.0) as i64
    );
    for ty in [IrType::U64, IrType::Usize] {
        assert_eq!(
            folded_cast(u64::MAX, ty, IrType::F64),
            d(18_446_744_073_709_551_615.0) as i64
        );
        assert_eq!(
            folded_cast(u64::MAX, ty, IrType::F32),
            s(18_446_744_073_709_551_615.0) as i64
        );
    }
    assert_eq!(
        folded_cast(16_777_217, IrType::I32, IrType::F32),
        s(16_777_216.0) as i64
    );
}

#[test]
fn folds_width_conversions_but_leaves_nan_payloads_to_the_runtime() {
    assert_eq!(folded_cast(d(0.1), IrType::F64, IrType::F32), 0x3DCC_CCCD);
    assert_eq!(
        folded_cast(s(0.1), IrType::F32, IrType::F64),
        d(f64::from(0.1f32)) as i64
    );
    assert_eq!(
        folded_cast(d(1e300), IrType::F64, IrType::F32),
        s(f32::INFINITY) as i64
    );
    assert_eq!(
        folded_cast(d(-0.0), IrType::F64, IrType::F32),
        s(-0.0) as i64
    );
    for (bits, from, to) in [
        (0x7FF8_0000_0000_0001, IrType::F64, IrType::F32),
        (0x7FC0_0001, IrType::F32, IrType::F64),
    ] {
        let opt = check(&const_cast(bits, from, to), &[vec![]]);
        assert_eq!(count(&opt, |i| matches!(i, Inst::Cast { .. })), 1);
    }
}

#[test]
fn keeps_both_zero_constants_distinct_where_the_sign_is_observable() {
    let f64_ty = IrType::F64;
    let m = single(
        &[],
        IrType::Bool,
        &[],
        vec![
            float_const(0, d(0.0), f64_ty),
            float_const(1, d(-0.0), f64_ty),
            float_const(2, d(1.0), f64_ty),
            bin(3, IrBinOp::FDiv, 2, 0),
            bin(4, IrBinOp::FDiv, 2, 1),
            bin(5, IrBinOp::FGt, 3, 4),
        ],
        5,
        vec![f64_ty, f64_ty, f64_ty, f64_ty, f64_ty, IrType::Bool],
    );
    let opt = check(&m, &[vec![]]);
    assert!(binops(&opt).is_empty());
    assert_eq!(opt.functions[0].leaf_const_ret, Some(1));
}
