use word_ir::ir::{canonical_int, Inst, IrBinOp, IrModule, IrType, IrUnOp};

use crate::testkit::*;

fn const_op(op: IrBinOp, operand: IrType, result: IrType, a: i64, b: i64) -> IrModule {
    single(
        &[],
        result,
        &[],
        vec![
            typed_const(0, a, operand),
            typed_const(1, b, operand),
            bin(2, op, 0, 1),
        ],
        2,
        vec![operand, operand, result],
    )
}

fn assert_folds_or_traps(
    op: IrBinOp,
    operand: IrType,
    result: IrType,
    a: i64,
    b: i64,
    expected: Option<i64>,
) {
    let m = const_op(op, operand, result, a, b);
    let opt = check(&m, &[vec![]]);
    match expected {
        Some(v) => {
            assert_eq!(run(&m, &[]), scalar(v), "{op:?} {operand:?} {a} {b}");
            assert!(binops(&opt).is_empty(), "{op:?} {a} {b} was not folded");
            assert_eq!(opt.functions[0].leaf_const_ret, Some(v), "{op:?} {a} {b}");
        }
        None => {
            assert!(
                run(&m, &[]).is_err(),
                "{op:?} {operand:?} {a} {b} must trap"
            );
            assert_eq!(binops(&opt), vec![op], "{op:?} {a} {b} lost its trap");
            assert_eq!(opt.functions[0].leaf_const_ret, None);
        }
    }
}

#[test]
fn folds_checked_add_sub_mul_only_inside_the_i64_range() {
    for op in [IrBinOp::Add, IrBinOp::Sub, IrBinOp::Mul] {
        let mut trapped = 0;
        for a in EDGES {
            for b in EDGES {
                let expected = match op {
                    IrBinOp::Add => a.checked_add(b),
                    IrBinOp::Sub => a.checked_sub(b),
                    _ => a.checked_mul(b),
                };
                trapped += usize::from(expected.is_none());
                assert_folds_or_traps(op, WORD, WORD, a, b, expected);
            }
        }
        assert!(trapped >= 2, "{op:?} needs overflowing inputs");
    }
}

#[test]
fn keeps_signed_division_and_modulo_traps_for_zero_and_min_by_minus_one() {
    for a in EDGES {
        for b in EDGES {
            assert_folds_or_traps(IrBinOp::Div, WORD, WORD, a, b, a.checked_div(b));
            assert_folds_or_traps(IrBinOp::Mod, WORD, WORD, a, b, a.checked_rem(b));
        }
    }
    assert_folds_or_traps(IrBinOp::Div, WORD, WORD, -7, 2, Some(-3));
    assert_folds_or_traps(IrBinOp::Mod, WORD, WORD, -7, 2, Some(-1));
}

#[test]
fn folds_shifts_only_for_counts_between_0_and_63() {
    for a in [0, 1, -1, i64::MIN, i64::MAX] {
        for b in [0, 1, 63, 64, 65, -1, i64::MIN, i64::MAX] {
            let count = u32::try_from(b).ok().filter(|&c| c < 64);
            let shl = count.map(|c| ((a as u64) << c) as i64);
            let shr = count.map(|c| a >> c);
            assert_folds_or_traps(IrBinOp::Shl, WORD, WORD, a, b, shl);
            assert_folds_or_traps(IrBinOp::Shr, WORD, WORD, a, b, shr);
        }
    }
}

#[test]
fn right_shift_folds_match_interpretation_at_every_integer_width_and_count() {
    use IrType::*;
    for ty in [I8, I16, I32, I64, U8, U16, U32, U64, Usize] {
        for raw in [-1, -8, -9, 0, 1, 1i64 << (ty.bits() - 1)] {
            let x = canonical_int(raw, ty);
            for k in 0..ty.bits() {
                let expected = if ty.is_signed() {
                    x >> k
                } else {
                    ((x as u64) >> k) as i64
                };
                assert_folds_or_traps(IrBinOp::Shr, ty, ty, x, i64::from(k), Some(expected));
            }
        }
    }
}

#[test]
fn folds_wrapping_ops_across_the_i64_boundaries() {
    for a in EDGES {
        for b in EDGES {
            for (op, v) in [
                (IrBinOp::WrappingAdd, a.wrapping_add(b)),
                (IrBinOp::WrappingSub, a.wrapping_sub(b)),
                (IrBinOp::WrappingMul, a.wrapping_mul(b)),
            ] {
                assert_folds_or_traps(op, WORD, WORD, a, b, Some(v));
            }
        }
    }
}

#[test]
fn folds_signed_comparisons_min_and_max() {
    for a in EDGES {
        for b in EDGES {
            for (op, v) in [
                (IrBinOp::Eq, a == b),
                (IrBinOp::Ne, a != b),
                (IrBinOp::Lt, a < b),
                (IrBinOp::Le, a <= b),
                (IrBinOp::Gt, a > b),
                (IrBinOp::Ge, a >= b),
            ] {
                assert_folds_or_traps(op, WORD, IrType::Bool, a, b, Some(i64::from(v)));
            }
            assert_folds_or_traps(IrBinOp::Min, WORD, WORD, a, b, Some(a.min(b)));
            assert_folds_or_traps(IrBinOp::Max, WORD, WORD, a, b, Some(a.max(b)));
        }
    }
}

#[test]
fn folds_bit_operations_and_signed_saturating_subtraction() {
    for a in EDGES {
        for b in EDGES {
            for (op, v) in [
                (IrBinOp::BitAnd, a & b),
                (IrBinOp::BitOr, a | b),
                (IrBinOp::BitXor, a ^ b),
                (IrBinOp::SatSub, a.saturating_sub(b).max(0)),
            ] {
                assert_folds_or_traps(op, WORD, WORD, a, b, Some(v));
            }
        }
    }
}

#[test]
fn folds_u64_and_usize_ops_with_unsigned_semantics() {
    for ty in [IrType::U64, IrType::Usize] {
        for a in EDGES {
            for b in EDGES {
                let (x, y) = (a as u64, b as u64);
                let word = |v: Option<u64>| v.map(|v| v as i64);
                assert_folds_or_traps(IrBinOp::Add, ty, ty, a, b, word(x.checked_add(y)));
                assert_folds_or_traps(IrBinOp::Sub, ty, ty, a, b, word(x.checked_sub(y)));
                assert_folds_or_traps(IrBinOp::Mul, ty, ty, a, b, word(x.checked_mul(y)));
                assert_folds_or_traps(IrBinOp::Div, ty, ty, a, b, word(x.checked_div(y)));
                assert_folds_or_traps(IrBinOp::Mod, ty, ty, a, b, word(x.checked_rem(y)));
                for (op, v) in [
                    (IrBinOp::Min, x.min(y)),
                    (IrBinOp::Max, x.max(y)),
                    (IrBinOp::SatSub, x.saturating_sub(y)),
                ] {
                    assert_folds_or_traps(op, ty, ty, a, b, Some(v as i64));
                }
                for (op, v) in [
                    (IrBinOp::Lt, x < y),
                    (IrBinOp::Le, x <= y),
                    (IrBinOp::Gt, x > y),
                    (IrBinOp::Ge, x >= y),
                ] {
                    assert_folds_or_traps(op, ty, IrType::Bool, a, b, Some(i64::from(v)));
                }
            }
        }
        assert_folds_or_traps(IrBinOp::Lt, ty, IrType::Bool, -1, 1, Some(0));
        assert_folds_or_traps(IrBinOp::Div, ty, ty, i64::MIN, -1, Some(0));
    }
}

#[test]
fn folds_neg_and_not_but_keeps_the_negation_of_min() {
    for v in EDGES {
        for (op, expected) in [
            (IrUnOp::Neg, v.checked_neg()),
            (IrUnOp::Not, Some(i64::from(v == 0))),
        ] {
            let m = single(
                &[],
                WORD,
                &[],
                vec![constant(0, v), un(1, op, 0)],
                1,
                vec![WORD, WORD],
            );
            let opt = check(&m, &[vec![]]);
            assert_eq!(opt.functions[0].leaf_const_ret, expected, "{op:?} {v}");
            let kept = count(&opt, |i| matches!(i, Inst::UnOp { .. }));
            assert_eq!(kept, usize::from(expected.is_none()), "{op:?} {v}");
            assert_eq!(run(&m, &[]).is_err(), expected.is_none());
        }
    }
}

#[test]
fn folds_mask_u8_to_the_low_byte() {
    for v in [0, 1, -1, 255, 256, 300, i64::MIN, i64::MAX] {
        let m = single(
            &[],
            IrType::U8,
            &[],
            vec![constant(0, v), mask_u8(1, 0)],
            1,
            vec![WORD, IrType::U8],
        );
        let opt = check(&m, &[vec![]]);
        assert_eq!(insts(&opt), vec![typed_const(1, v & 0xFF, IrType::U8)]);
    }
}

#[test]
fn folds_every_integer_cast_with_sign_or_zero_extension() {
    let types = [
        IrType::I8,
        IrType::I16,
        IrType::I32,
        IrType::I64,
        IrType::U8,
        IrType::U16,
        IrType::U32,
        IrType::U64,
        IrType::Usize,
    ];
    let samples = [
        0,
        1,
        -1,
        127,
        128,
        255,
        256,
        32768,
        65535,
        65536,
        1 << 31,
        u32::MAX as i64,
        1 << 32,
        i64::MIN,
        i64::MAX,
    ];
    let cast_of = |v: i64, from: IrType, to: IrType| {
        let m = single(
            &[],
            to,
            &[],
            vec![typed_const(0, v, from), cast(1, 0, from, to)],
            1,
            vec![from, to],
        );
        let opt = check(&m, &[vec![]]);
        assert_eq!(count(&opt, |i| matches!(i, Inst::Cast { .. })), 0);
        opt.functions[0].leaf_const_ret.expect("folded cast")
    };
    for from in types.into_iter().chain([IrType::Bool]) {
        for to in types {
            for raw in samples {
                let v = canonical_int(raw, from);
                assert_eq!(
                    cast_of(v, from, to),
                    canonical_int(v, to),
                    "{v} {from:?}->{to:?}"
                );
            }
        }
    }
    assert_eq!(cast_of(-1, IrType::I32, IrType::U32), 4_294_967_295);
    assert_eq!(cast_of(128, IrType::I64, IrType::I8), -128);
    assert_eq!(cast_of(255, IrType::U8, IrType::I8), -1);
    assert_eq!(cast_of(-1, IrType::I8, IrType::U16), 65535);
}

#[test]
fn keeps_casts_of_unknown_values() {
    let m = single(
        &[WORD],
        WORD,
        &[],
        vec![
            cast(1, 0, WORD, IrType::I8),
            cast(2, 1, IrType::I8, IrType::U16),
            cast(3, 2, IrType::U16, WORD),
        ],
        3,
        vec![WORD, IrType::I8, IrType::U16, WORD],
    );
    let opt = check(&m, &unary_args(&[0, 1, -1, 128, 65536, i64::MIN, i64::MAX]));
    assert_eq!(count(&opt, |i| matches!(i, Inst::Cast { .. })), 3);
    assert_eq!(run(&opt, &[128]), scalar(65408));
}

#[derive(Debug, Clone, Copy)]
enum Arg {
    X,
    K(i64),
}

fn with_unknown(op: IrBinOp, ty: IrType, lhs: Arg, rhs: Arg) -> IrModule {
    let mut body = Vec::new();
    let mut types = vec![ty];
    let mut operand = |arg: Arg| match arg {
        Arg::X => 0,
        Arg::K(k) => {
            let id = types.len() as u32;
            body.push(typed_const(id, k, ty));
            types.push(ty);
            id
        }
    };
    let (l, r) = (operand(lhs), operand(rhs));
    let compare = matches!(
        op,
        IrBinOp::Eq | IrBinOp::Ne | IrBinOp::Lt | IrBinOp::Le | IrBinOp::Gt | IrBinOp::Ge
    );
    let result_ty = if compare { IrType::Bool } else { ty };
    let dst = types.len() as u32;
    types.push(result_ty);
    body.push(bin(dst, op, l, r));
    single(&[ty], result_ty, &[], body, dst, types)
}

#[test]
fn removes_every_algebraic_identity_on_unknown_operands() {
    use Arg::{K, X};
    use IrBinOp::*;
    let identities = [
        (Add, X, K(0)),
        (Add, K(0), X),
        (WrappingAdd, X, K(0)),
        (WrappingAdd, K(0), X),
        (Sub, X, K(0)),
        (WrappingSub, X, K(0)),
        (Sub, X, X),
        (WrappingSub, X, X),
        (Mul, X, K(0)),
        (Mul, K(0), X),
        (Mul, X, K(1)),
        (Mul, K(1), X),
        (WrappingMul, X, K(0)),
        (WrappingMul, K(1), X),
        (Div, X, K(1)),
        (Mod, X, K(1)),
        (BitAnd, X, K(0)),
        (BitAnd, K(0), X),
        (BitAnd, X, K(-1)),
        (BitAnd, K(-1), X),
        (BitAnd, X, X),
        (BitOr, X, K(0)),
        (BitOr, K(0), X),
        (BitOr, X, X),
        (BitXor, X, K(0)),
        (BitXor, K(0), X),
        (BitXor, X, X),
        (Shl, X, K(0)),
        (Shr, X, K(0)),
        (Eq, X, X),
        (Ne, X, X),
        (Lt, X, X),
        (Le, X, X),
        (Gt, X, X),
        (Ge, X, X),
        (Min, X, X),
        (Max, X, X),
        (SatSub, X, X),
    ];
    for ty in [WORD, IrType::U64] {
        for (op, lhs, rhs) in identities {
            if ty == IrType::U64 && matches!((lhs, rhs), (K(-1), _) | (_, K(-1))) {
                continue;
            }
            let m = with_unknown(op, ty, lhs, rhs);
            let opt = check(&m, &unary_args(&EDGES));
            assert!(
                binops(&opt).is_empty(),
                "{op:?} {lhs:?} {rhs:?} {ty:?} survived"
            );
        }
    }
}

#[test]
fn does_not_simplify_operations_that_can_trap_or_change_the_value() {
    use Arg::{K, X};
    use IrBinOp::*;
    for (op, lhs, rhs) in [
        (Sub, K(0), X),
        (Mul, X, K(-1)),
        (Div, X, K(-1)),
        (Mod, X, K(-1)),
        (Div, K(0), X),
        (Mod, K(0), X),
        (Div, X, X),
        (Mod, X, X),
        (Shl, K(0), X),
        (Shr, K(0), X),
        (SatSub, X, K(0)),
        (SatSub, K(0), X),
        (Add, X, K(1)),
    ] {
        let m = with_unknown(op, WORD, lhs, rhs);
        let opt = check(
            &m,
            &unary_args(&[0, 1, -1, 5, -5, 63, 64, i64::MIN, i64::MAX]),
        );
        assert_eq!(binops(&opt), vec![op], "{lhs:?} {rhs:?}");
    }
}

#[test]
fn does_not_alias_an_identity_whose_result_has_another_type() {
    let m = single(
        &[WORD],
        IrType::Ptr,
        &[],
        vec![constant(1, 0), bin(2, IrBinOp::Add, 0, 1)],
        2,
        vec![WORD, WORD, IrType::Ptr],
    );
    let opt = check(&m, &unary_args(&EDGES));
    assert_eq!(binops(&opt), vec![IrBinOp::Add]);
    assert_eq!(returned(&opt).0, 2);
}

#[test]
fn folds_through_a_chain_of_aliased_identities() {
    let m = single(
        &[WORD],
        WORD,
        &[],
        vec![
            constant(1, 0),
            constant(2, 1),
            bin(3, IrBinOp::Add, 0, 1),
            bin(4, IrBinOp::Mul, 3, 2),
            bin(5, IrBinOp::BitOr, 1, 4),
            bin(6, IrBinOp::Sub, 5, 0),
        ],
        6,
        vec![WORD; 7],
    );
    let opt = check(&m, &unary_args(&EDGES));
    assert_eq!(insts(&opt), vec![constant(6, 0)]);
}
