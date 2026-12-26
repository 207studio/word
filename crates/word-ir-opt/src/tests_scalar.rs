use word_ir::{Inst, IrBinOp::*, IrType, IrUnOp};

use crate::testkit::*;

#[test]
fn checked_expression_is_reused_only_after_its_dominating_trap_check() {
    let m = empty_module(vec![func(
        &[WORD, WORD],
        WORD,
        &[],
        vec![
            block(0, vec![bin(2, Div, 0, 1)], branch(0, 1, &[], 2, &[])),
            block(
                1,
                vec![bin(3, Div, 0, 1), bin(4, WrappingAdd, 2, 3)],
                ret(4),
            ),
            block(2, vec![], ret(2)),
        ],
        vec![WORD; 5],
    )]);
    let opt = check(&m, &binary_args(&EDGES, &EDGES));
    assert_eq!(binops(&opt), vec![Div, WrappingAdd]);
    assert!(run(&opt, &[i64::MIN, -1]).is_err());
    assert!(run(&opt, &[0, 0]).is_err());
}

#[test]
fn sibling_expressions_cannot_supply_each_others_operands() {
    let m = empty_module(vec![func(
        &[WORD, WORD],
        WORD,
        &[],
        vec![
            block(0, vec![], branch(0, 1, &[], 2, &[])),
            block(1, vec![bin(2, WrappingSub, 0, 1)], ret(2)),
            block(2, vec![bin(3, WrappingSub, 0, 1)], ret(3)),
        ],
        vec![WORD; 4],
    )]);
    let opt = check(&m, &binary_args(&EDGES, &EDGES));
    assert_eq!(binops(&opt), vec![WrappingSub, WrappingSub]);
}

#[test]
fn cse_never_equates_two_output_types_of_the_same_expression() {
    let m = single(
        &[WORD, WORD],
        WORD,
        &[],
        vec![
            bin(2, BitXor, 0, 1),
            bin(3, BitXor, 0, 1),
            cast(4, 3, IrType::U64, WORD),
            bin(5, WrappingAdd, 2, 4),
        ],
        5,
        vec![WORD, WORD, WORD, IrType::U64, WORD, WORD],
    );
    let opt = check(&m, &binary_args(&EDGES, &EDGES));
    assert_eq!(binops(&opt), vec![BitXor, BitXor, WrappingAdd]);
}

#[test]
fn float_constants_compare_by_payload_and_exact_sign_bits() {
    let ty = IrType::F64;
    let nan = 0x7ff8_0000_0000_0001;
    let m = empty_module(vec![func(
        &[WORD, WORD],
        ty,
        &[],
        vec![
            block(
                0,
                vec![
                    float_const(2, nan, ty),
                    float_const(3, nan, ty),
                    float_const(4, nan + 1, ty),
                    float_const(5, 0, ty),
                    float_const(6, 1 << 63, ty),
                ],
                branch(0, 1, &[2, 4], 2, &[5, 6]),
            ),
            param_block(1, &[(7, ty), (8, ty)], vec![], branch(1, 3, &[7], 4, &[])),
            param_block(
                2,
                &[(9, ty), (10, ty)],
                vec![],
                branch(1, 3, &[9], 3, &[10]),
            ),
            param_block(3, &[(11, ty)], vec![], ret(11)),
            block(4, vec![], branch(1, 3, &[3], 3, &[8])),
        ],
        {
            let mut types = vec![ty; 12];
            types[..2].fill(WORD);
            types
        },
    )]);
    let opt = check(&m, &binary_args(&[0, 1], &[0, 1]));
    assert_eq!(count(&opt, |i| matches!(i, Inst::ConstFloat { .. })), 4);
    assert_eq!(run(&opt, &[1, 1]), scalar(nan as i64));
    assert_eq!(run(&opt, &[1, 0]), scalar(nan as i64 + 1));
    assert_eq!(run(&opt, &[0, 0]), scalar(i64::MIN));
}

#[test]
fn float_unary_cse_preserves_raw_nan_and_signed_zero_inputs() {
    let ty = IrType::F32;
    let m = single(
        &[ty],
        ty,
        &[],
        vec![
            un(1, IrUnOp::FNeg, 0),
            un(2, IrUnOp::FNeg, 0),
            bin(3, FAdd, 1, 2),
        ],
        3,
        vec![ty; 4],
    );
    let opt = check(&m, &unary_args(&[0, 1 << 31, 0x7fc0_1234, 0xff80_0000]));
    assert_eq!(count(&opt, |i| matches!(i, Inst::UnOp { .. })), 1);
    assert_eq!(run(&opt, &[0]), scalar(1 << 31));
}

#[test]
fn unsigned_power_of_two_division_and_remainder_include_the_top_bit() {
    for ty in [IrType::U64, IrType::Usize] {
        for factor in [2, 256, i64::MIN] {
            let m = single(
                &[ty],
                ty,
                &[],
                vec![
                    typed_const(1, factor, ty),
                    bin(2, Div, 0, 1),
                    bin(3, Mod, 0, 1),
                    bin(4, BitXor, 2, 3),
                ],
                4,
                vec![ty; 5],
            );
            let opt = check(&m, &unary_args(&EDGES));
            assert_eq!(binops(&opt), vec![Shr, BitAnd, BitXor]);
        }
    }
}

#[test]
fn wrapping_multiplication_on_either_side_is_a_shift() {
    for factor in [4, 1 << 41, i64::MIN] {
        let m = single(
            &[WORD],
            WORD,
            &[],
            vec![
                constant(1, factor),
                bin(2, WrappingMul, 1, 0),
                bin(3, WrappingMul, 0, 1),
                bin(4, WrappingAdd, 2, 3),
            ],
            4,
            vec![WORD; 5],
        );
        let opt = check(&m, &unary_args(&EDGES));
        assert_eq!(binops(&opt), vec![Shl, WrappingAdd]);
    }
}

#[test]
fn checked_product_and_signed_division_reduce_after_a_bounding_mask() {
    let m = single(
        &[WORD],
        WORD,
        &[],
        vec![
            constant(1, 255),
            bin(2, BitAnd, 0, 1),
            constant(3, 8),
            bin(4, Mul, 2, 3),
            bin(5, Div, 2, 3),
            bin(6, Mod, 2, 3),
            bin(7, BitXor, 4, 5),
            bin(8, BitXor, 7, 6),
        ],
        8,
        vec![WORD; 9],
    );
    let opt = check(&m, &unary_args(&EDGES));
    assert_eq!(binops(&opt), vec![BitAnd, Shl, Shr, BitAnd, BitXor, BitXor]);
}

#[test]
fn checked_products_keep_signed_and_unsigned_overflow() {
    for ty in [WORD, IrType::U64] {
        let m = single(
            &[ty],
            ty,
            &[],
            vec![typed_const(1, 4, ty), bin(2, Mul, 0, 1)],
            2,
            vec![ty; 3],
        );
        let opt = check(&m, &unary_args(&EDGES));
        assert_eq!(binops(&opt), vec![Mul]);
        assert!(run(&opt, &[i64::MAX]).is_err());
    }
}

#[test]
fn signed_quotients_and_remainders_keep_truncation_toward_zero() {
    for op in [Div, Mod] {
        let m = single(
            &[WORD],
            WORD,
            &[],
            vec![constant(1, 8), bin(2, op, 0, 1)],
            2,
            vec![WORD; 3],
        );
        let opt = check(&m, &unary_args(&[-9, -7, -1, 9, i64::MIN]));
        assert_eq!(binops(&opt), vec![op]);
        assert_eq!(run(&opt, &[-9]), scalar(-1));
    }
}

#[test]
fn bsearch_guard_proves_only_the_taken_distance_nonnegative() {
    let m = empty_module(vec![func(
        &[WORD, WORD],
        WORD,
        &[],
        vec![
            block(
                0,
                vec![constant(2, 2), bin(3, Lt, 0, 1)],
                branch(3, 1, &[], 2, &[]),
            ),
            block(1, vec![bin(4, Sub, 1, 0), bin(5, Div, 4, 2)], ret(5)),
            block(2, vec![bin(6, Sub, 1, 0), bin(7, Div, 6, 2)], ret(7)),
        ],
        vec![WORD, WORD, WORD, IrType::Bool, WORD, WORD, WORD, WORD],
    )]);
    let opt = check(&m, &binary_args(&EDGES, &EDGES));
    assert_eq!(binops(&opt), vec![Lt, Sub, Shr, Sub, Div]);
    assert!(run(&opt, &[i64::MIN, i64::MAX]).is_err());
}

#[test]
fn dominated_signed_distance_and_remainder_keep_the_overflow_guard() {
    let m = empty_module(vec![func(
        &[WORD, WORD],
        WORD,
        &[],
        vec![
            block(
                0,
                vec![constant(2, 8), bin(3, Gt, 0, 1)],
                branch(3, 3, &[], 1, &[]),
            ),
            block(1, vec![], branch(0, 2, &[], 3, &[])),
            block(
                2,
                vec![
                    bin(4, Sub, 1, 0),
                    bin(5, Div, 4, 2),
                    bin(6, Mod, 4, 2),
                    bin(7, BitXor, 5, 6),
                ],
                ret(7),
            ),
            block(3, vec![bin(8, Mod, 0, 2)], ret(8)),
        ],
        vec![WORD, WORD, WORD, IrType::Bool, WORD, WORD, WORD, WORD, WORD],
    )]);
    let opt = check(&m, &binary_args(&EDGES, &EDGES));
    assert_eq!(binops(&opt), vec![Gt, Sub, Shr, BitAnd, BitXor, Mod]);
    assert!(run(&opt, &[i64::MIN, i64::MAX]).is_err());
}

#[test]
fn a_signed_lower_bound_applies_only_inside_the_guard() {
    let m = empty_module(vec![func(
        &[WORD],
        WORD,
        &[],
        vec![
            block(
                0,
                vec![constant(1, 0), constant(2, 4), bin(3, Ge, 0, 1)],
                branch(3, 1, &[], 2, &[]),
            ),
            block(1, vec![bin(4, Mod, 0, 2)], ret(4)),
            block(2, vec![bin(5, Mod, 0, 2)], ret(5)),
        ],
        vec![WORD, WORD, WORD, IrType::Bool, WORD, WORD],
    )]);
    let opt = check(&m, &unary_args(&EDGES));
    assert_eq!(binops(&opt), vec![Ge, BitAnd, Mod]);
    assert_eq!(run(&opt, &[-1]), scalar(-1));
}
