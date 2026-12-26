use word_ir::ir::{Inst, IntrinsicKind, IrBinOp, IrModule, IrType};

use crate::testkit::*;

const PTR: IrType = IrType::Ptr;
const BOOL: IrType = IrType::Bool;

fn accumulator_loop() -> IrModule {
    empty_module(vec![func(
        &[WORD, WORD],
        WORD,
        &[8],
        vec![
            block(
                0,
                vec![
                    constant(2, 0),
                    constant(3, 40),
                    constant(4, 2),
                    bin(5, IrBinOp::Div, 3, 4),
                    bin(6, IrBinOp::Max, 0, 2),
                    bin(7, IrBinOp::Min, 6, 5),
                    bin(8, IrBinOp::Add, 7, 2),
                    slot_addr(9),
                    store(9, 2),
                ],
                jump(1, &[2]),
            ),
            param_block(
                1,
                &[(10, WORD)],
                vec![bin(11, IrBinOp::Lt, 10, 8)],
                branch(11, 2, &[], 3, &[]),
            ),
            block(
                2,
                vec![
                    load(12, 9),
                    bin(13, IrBinOp::Add, 12, 1),
                    store(9, 13),
                    load(14, 9),
                    intrinsic(IntrinsicKind::IoPrintI64, Some(15), &[14]),
                    constant(16, 1),
                    bin(17, IrBinOp::WrappingMul, 14, 16),
                    bin(18, IrBinOp::Add, 10, 16),
                ],
                jump(1, &[18]),
            ),
            block(3, vec![load(19, 9)], ret(19)),
        ],
        vec![
            WORD, WORD, WORD, WORD, WORD, WORD, WORD, WORD, WORD, PTR, WORD, BOOL, WORD, WORD,
            WORD, WORD, WORD, WORD, WORD, WORD,
        ],
    )])
}

#[test]
fn optimizes_a_slot_accumulator_loop_without_changing_sums_output_or_overflow() {
    let args = [
        [0, 5],
        [1, 5],
        [2, -3],
        [7, 1],
        [20, 1000],
        [1000, 1],
        [-1, 9],
        [i64::MIN, 9],
        [i64::MAX, i64::MAX / 20],
        [1, i64::MIN],
        [2, i64::MIN],
        [3, i64::MAX],
    ];
    let slices: Vec<&[i64]> = args.iter().map(|a| &a[..]).collect();
    let opt = assert_same_behaviour(&accumulator_loop(), &slices);
    assert_eq!((loads(&opt), stores(&opt)), (0, 0));
    assert!(opt.functions[0].slots.is_empty());
    assert_eq!(opt.functions[0].blocks[1].params.len(), 2);
    assert_eq!(
        binops(&opt),
        vec![
            IrBinOp::Max,
            IrBinOp::Min,
            IrBinOp::Lt,
            IrBinOp::Add,
            IrBinOp::Add,
        ]
    );
    assert!(run(&opt, &[3, i64::MAX]).is_err());
}

fn nested_diamond() -> IrModule {
    empty_module(vec![func(
        &[WORD, WORD],
        WORD,
        &[],
        vec![
            block(
                0,
                vec![bin(2, IrBinOp::Lt, 0, 1)],
                branch(2, 1, &[], 2, &[]),
            ),
            block(
                1,
                vec![constant(3, 0), bin(4, IrBinOp::Lt, 1, 3)],
                branch(4, 3, &[0, 1], 3, &[1, 0]),
            ),
            block(2, vec![typed_const(5, 1, BOOL)], branch(5, 4, &[], 5, &[])),
            param_block(
                3,
                &[(6, WORD), (7, WORD)],
                vec![bin(8, IrBinOp::WrappingSub, 6, 7)],
                jump(6, &[8, 6]),
            ),
            block(4, vec![bin(9, IrBinOp::BitXor, 0, 1)], jump(6, &[9, 1])),
            block(5, vec![constant(10, -1)], jump(6, &[10, 10])),
            param_block(
                6,
                &[(11, WORD), (12, WORD)],
                vec![
                    constant(13, 31),
                    bin(14, IrBinOp::WrappingMul, 11, 13),
                    bin(15, IrBinOp::WrappingAdd, 14, 12),
                ],
                ret(15),
            ),
        ],
        vec![
            WORD, WORD, BOOL, WORD, BOOL, BOOL, WORD, WORD, WORD, WORD, WORD, WORD, WORD, WORD,
            WORD, WORD,
        ],
    )])
}

#[test]
fn optimizes_a_nested_diamond_with_block_parameters() {
    let opt = check(&nested_diamond(), &binary_args(&EDGES, &EDGES));
    assert_eq!(opt.functions[0].blocks.len(), 5);
    assert_eq!(
        count(&opt, |i| matches!(i, Inst::ConstInt { val: -1, .. })),
        0
    );
    assert_eq!(run(&opt, &[2, 7]), scalar(162));
    assert_eq!(run(&opt, &[7, 2]), scalar(157));
}

fn calling_program() -> IrModule {
    let main = func(
        &[WORD, WORD],
        WORD,
        &[8],
        vec![block(
            0,
            vec![
                slot_addr(2),
                store(2, 0),
                call(3, 1, &[0, 1]),
                load(4, 2),
                call(5, 2, &[2]),
                load(6, 2),
                call(7, 3, &[]),
                bin(8, IrBinOp::WrappingAdd, 3, 4),
                bin(9, IrBinOp::WrappingAdd, 8, 6),
                bin(10, IrBinOp::WrappingAdd, 9, 7),
            ],
            ret(10),
        )],
        vec![
            WORD, WORD, PTR, WORD, WORD, WORD, WORD, WORD, WORD, WORD, WORD,
        ],
    );
    let smaller = func(
        &[WORD, WORD],
        WORD,
        &[],
        vec![
            block(
                0,
                vec![bin(2, IrBinOp::Lt, 0, 1)],
                branch(2, 1, &[], 2, &[]),
            ),
            block(1, vec![constant(3, 0), bin(4, IrBinOp::Add, 0, 3)], ret(4)),
            block(2, vec![bin(5, IrBinOp::Min, 1, 1)], ret(5)),
        ],
        vec![WORD, WORD, BOOL, WORD, WORD, WORD],
    );
    let bump = func(
        &[PTR],
        WORD,
        &[],
        vec![block(
            0,
            vec![
                load(1, 0),
                constant(2, 1),
                bin(3, IrBinOp::WrappingAdd, 1, 2),
                store(0, 3),
            ],
            ret(3),
        )],
        vec![PTR, WORD, WORD, WORD],
    );
    let answer = func(
        &[],
        WORD,
        &[],
        vec![block(
            0,
            vec![constant(0, 6), constant(1, 7), bin(2, IrBinOp::Mul, 0, 1)],
            ret(2),
        )],
        vec![WORD; 3],
    );
    empty_module(vec![
        main,
        named(smaller, 1, "smaller"),
        named(bump, 2, "bump"),
        named(answer, 3, "answer"),
    ])
}

#[test]
fn optimizes_a_program_that_calls_between_functions() {
    let opt = check(&calling_program(), &binary_args(&EDGES, &EDGES));
    assert_eq!(opt.functions[3].leaf_const_ret, Some(42));
    assert!(opt.functions[..3]
        .iter()
        .all(|f| f.leaf_const_ret.is_none()));
    assert!(opt.functions[1]
        .blocks
        .iter()
        .all(|b| b.insts.iter().all(|i| !matches!(
            i,
            Inst::BinOp {
                op: IrBinOp::Add | IrBinOp::Min,
                ..
            }
        ))));
    assert_eq!(loads(&opt), 2);
    assert_eq!(run(&opt, &[3, 9]), scalar(3 + 3 + 4 + 42));
}

fn heap_program() -> IrModule {
    empty_module(vec![func(
        &[WORD],
        WORD,
        &[],
        vec![
            block(
                0,
                vec![
                    constant(1, 4),
                    constant(2, 2),
                    bin(3, IrBinOp::Mul, 1, 2),
                    intrinsic(IntrinsicKind::MemAlloc, Some(4), &[3]),
                    store(4, 0),
                    load(5, 4),
                    intrinsic(IntrinsicKind::IoPrintI64, Some(6), &[5]),
                    constant(7, 0),
                    bin(8, IrBinOp::Eq, 0, 7),
                ],
                branch(8, 2, &[], 1, &[]),
            ),
            block(
                1,
                vec![intrinsic(IntrinsicKind::MemFree, None, &[4, 3])],
                jump(2, &[]),
            ),
            block(2, vec![], ret(5)),
        ],
        vec![WORD, WORD, WORD, WORD, PTR, WORD, WORD, WORD, BOOL],
    )])
}

#[test]
fn optimizes_a_heap_program_preserving_output_and_leak_count() {
    let opt = check(
        &heap_program(),
        &unary_args(&[0, 1, -1, 2, 42, 1 << 40, i64::MIN, i64::MAX]),
    );
    assert_eq!(binops(&opt), vec![IrBinOp::Eq]);
    assert_eq!((loads(&opt), stores(&opt)), (1, 1));
    assert_eq!(run(&opt, &[0]).map(|r| r.2), Ok(1));
    assert_eq!(run(&opt, &[5]).map(|r| r.2), Ok(0));
}
