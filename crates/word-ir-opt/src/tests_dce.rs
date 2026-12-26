use word_ir::ir::{Inst, IntrinsicKind, IrBinOp, IrModule, IrType, IrUnOp};

use crate::testkit::*;

fn unused_binop(op: IrBinOp, ty: IrType) -> IrModule {
    single(&[ty, ty], ty, &[], vec![bin(2, op, 0, 1)], 0, vec![ty; 3])
}

fn assert_unused_op_keeps_its_trap(op: IrBinOp, ty: IrType, trapping: [i64; 2]) {
    let m = unused_binop(op, ty);
    let mut args = binary_args(&EDGES, &[0, 1, -1, 2, 63, 64, i64::MIN, i64::MAX]);
    args.push(trapping.to_vec());
    let opt = check(&m, &args);
    assert_eq!(binops(&opt), vec![op], "{ty:?}");
    assert!(run(&opt, &trapping).is_err(), "{op:?} {ty:?} {trapping:?}");
}

#[test]
fn removes_an_unused_chain_of_non_trapping_instructions_transitively() {
    let m = single(
        &[WORD],
        WORD,
        &[8],
        vec![
            constant(1, 9),
            bin(2, IrBinOp::WrappingAdd, 0, 1),
            bin(3, IrBinOp::WrappingMul, 2, 2),
            bin(4, IrBinOp::BitXor, 3, 1),
            bin(5, IrBinOp::Lt, 4, 0),
            un(6, IrUnOp::Not, 5),
            mask_u8(7, 4),
            cast(8, 4, WORD, IrType::I16),
            bin(9, IrBinOp::SatSub, 4, 1),
            bin(10, IrBinOp::Min, 9, 0),
            slot_addr(11),
        ],
        0,
        vec![
            WORD,
            WORD,
            WORD,
            WORD,
            WORD,
            IrType::Bool,
            IrType::Bool,
            IrType::U8,
            IrType::I16,
            WORD,
            WORD,
            IrType::Ptr,
        ],
    );
    let opt = check(&m, &unary_args(&EDGES));
    assert!(insts(&opt).is_empty(), "{:?}", insts(&opt));
}

#[test]
fn keeps_unused_checked_add_sub_and_mul() {
    assert_unused_op_keeps_its_trap(IrBinOp::Add, WORD, [i64::MAX, 1]);
    assert_unused_op_keeps_its_trap(IrBinOp::Sub, WORD, [i64::MIN, 1]);
    assert_unused_op_keeps_its_trap(IrBinOp::Mul, WORD, [i64::MAX, 2]);
    assert_unused_op_keeps_its_trap(IrBinOp::Sub, IrType::U64, [0, 1]);
}

#[test]
fn keeps_unused_division_and_modulo() {
    for op in [IrBinOp::Div, IrBinOp::Mod] {
        assert_unused_op_keeps_its_trap(op, WORD, [1, 0]);
        assert_unused_op_keeps_its_trap(op, WORD, [i64::MIN, -1]);
        assert_unused_op_keeps_its_trap(op, IrType::Usize, [1, 0]);
    }
}

#[test]
fn keeps_unused_shifts_with_unknown_counts() {
    for op in [IrBinOp::Shl, IrBinOp::Shr] {
        assert_unused_op_keeps_its_trap(op, WORD, [1, 64]);
        assert_unused_op_keeps_its_trap(op, WORD, [1, -1]);
    }
}

#[test]
fn keeps_an_unused_negation_that_overflows_on_min() {
    let m = single(
        &[WORD],
        WORD,
        &[],
        vec![un(1, IrUnOp::Neg, 0)],
        0,
        vec![WORD; 2],
    );
    let opt = check(&m, &unary_args(&EDGES));
    assert_eq!(count(&opt, |i| matches!(i, Inst::UnOp { .. })), 1);
    assert!(run(&opt, &[i64::MIN]).is_err());
}

#[test]
fn a_dead_trapping_constant_operation_prevents_leaf_const_ret() {
    let m = single(
        &[],
        WORD,
        &[],
        vec![
            constant(0, 1),
            constant(1, 0),
            bin(2, IrBinOp::Div, 0, 1),
            constant(3, 7),
        ],
        3,
        vec![WORD; 4],
    );
    let opt = check(&m, &[vec![]]);
    assert_eq!(binops(&opt), vec![IrBinOp::Div]);
    assert_eq!(opt.functions[0].leaf_const_ret, None);
    assert!(run(&opt, &[]).is_err());
}

#[test]
fn keeps_the_trapping_condition_of_a_branch_with_identical_targets() {
    let m = empty_module(vec![func(
        &[WORD, WORD],
        WORD,
        &[],
        vec![
            block(
                0,
                vec![bin(2, IrBinOp::Div, 0, 1)],
                branch(2, 1, &[], 1, &[]),
            ),
            block(1, vec![], ret(0)),
        ],
        vec![WORD; 3],
    )]);
    let opt = check(&m, &binary_args(&EDGES, &EDGES));
    assert_eq!(opt.functions[0].blocks.len(), 1);
    assert_eq!(binops(&opt), vec![IrBinOp::Div]);
}

#[test]
fn keeps_the_inlined_effect_between_the_clock_and_faulting_load() {
    let main = func(
        &[WORD],
        WORD,
        &[],
        vec![block(
            0,
            vec![
                typed_const(1, 0, IrType::Ptr),
                intrinsic(IntrinsicKind::ClockNowNs, Some(2), &[]),
                call(3, 1, &[0]),
                load(4, 1),
            ],
            ret(0),
        )],
        vec![WORD, IrType::Ptr, WORD, WORD, WORD],
    );
    let printer = func(
        &[WORD],
        WORD,
        &[],
        vec![block(
            0,
            vec![intrinsic(IntrinsicKind::IoPrintI64, Some(1), &[0])],
            ret(1),
        )],
        vec![WORD; 2],
    );
    let m = empty_module(vec![main, named(printer, 1, "printer")]);
    let opt = check(&m, &unary_args(&EDGES));
    let effects = insts(&opt);
    assert_eq!(effects.len(), 4);
    assert_eq!(&effects[..2], &insts(&m)[..2]);
    assert!(matches!(&effects[2], Inst::Intrinsic {
        kind: IntrinsicKind::IoPrintI64, dst: Some(_), args, ..
    } if args == &[word_ir::ValueId(0)]));
    assert_eq!(effects[3], insts(&m)[3]);
    assert!(run(&opt, &[1]).is_err(), "null load must still fault");
}

#[test]
fn keeps_values_that_only_feed_block_parameters_of_live_edges() {
    let m = empty_module(vec![func(
        &[WORD],
        WORD,
        &[],
        vec![
            block(
                0,
                vec![
                    bin(1, IrBinOp::WrappingAdd, 0, 0),
                    bin(2, IrBinOp::BitXor, 0, 1),
                    constant(3, 99),
                ],
                branch(0, 1, &[1], 1, &[2]),
            ),
            param_block(1, &[(4, WORD)], vec![], ret(4)),
        ],
        vec![WORD; 5],
    )]);
    let opt = check(&m, &unary_args(&EDGES));
    assert_eq!(binops(&opt), vec![IrBinOp::WrappingAdd, IrBinOp::BitXor]);
    assert_eq!(count(&opt, |i| matches!(i, Inst::ConstInt { .. })), 0);
}
