use word_ir::ir::{Inst, IntrinsicKind, IrBinOp, IrFunc, IrModule, IrType, MemWidth, ValueId};

use crate::testkit::*;

const PTR: IrType = IrType::Ptr;

fn poke_callee() -> IrFunc {
    let f = func(
        &[PTR],
        WORD,
        &[],
        vec![block(0, vec![constant(1, 99), store(0, 1)], ret(1))],
        vec![PTR, WORD],
    );
    named(f, 1, "poke")
}

fn peek_callee() -> IrFunc {
    let f = func(
        &[PTR],
        WORD,
        &[],
        vec![block(0, vec![load(1, 0)], ret(1))],
        vec![PTR, WORD],
    );
    named(f, 1, "peek")
}

#[test]
fn forwards_and_drops_the_slot_for_every_naturally_typed_width() {
    let float = |v: f64| v.to_bits() as i64;
    let single_float = |v: f32| i64::from(v.to_bits());
    for (width, ty, samples) in [
        (MemWidth::I8, IrType::I8, vec![0, 1, -1, 127, -128]),
        (MemWidth::I16, IrType::I16, vec![0, -1, 32767, -32768]),
        (
            MemWidth::I32,
            IrType::I32,
            vec![0, -1, i64::from(i32::MIN), i64::from(i32::MAX)],
        ),
        (MemWidth::U16, IrType::U16, vec![0, 1, 65535]),
        (MemWidth::U32, IrType::U32, vec![0, 1, i64::from(u32::MAX)]),
        (MemWidth::I64, WORD, EDGES.to_vec()),
        (MemWidth::U64, IrType::U64, EDGES.to_vec()),
        (
            MemWidth::F32,
            IrType::F32,
            vec![single_float(-0.0), single_float(f32::NAN)],
        ),
        (
            MemWidth::F64,
            IrType::F64,
            vec![float(-0.0), float(f64::NAN), float(1.5)],
        ),
    ] {
        let m = single(
            &[ty],
            ty,
            &[8],
            vec![
                slot_addr(1),
                store_at(1, 0, 0, width),
                load_at(2, 1, 0, width),
            ],
            2,
            vec![ty, PTR, ty],
        );
        let opt = check(&m, &unary_args(&samples));
        assert!(opt.functions[0].slots.is_empty());
        if width.bytes() < 8 && !ty.is_float() {
            assert_eq!(
                insts(&opt),
                vec![cast(returned(&opt).0, 0, ty, ty)],
                "{width:?}"
            );
        } else {
            assert!(insts(&opt).is_empty(), "{width:?}: {:?}", insts(&opt));
            assert_eq!(returned(&opt), ValueId(0), "{width:?}");
        }
    }
}

#[test]
fn forwards_a_constant_through_a_u8_slot_masked_to_one_byte() {
    for (stored, loaded) in [(300, 44), (-1, 255), (i64::MIN, 0), (i64::MAX, 255)] {
        let m = single(
            &[],
            IrType::U8,
            &[8],
            vec![
                constant(0, stored),
                slot_addr(1),
                store_at(1, 0, 0, MemWidth::U8),
                load_at(2, 1, 0, MemWidth::U8),
            ],
            2,
            vec![WORD, PTR, IrType::U8],
        );
        let opt = check(&m, &[vec![]]);
        assert_eq!(insts(&opt), vec![typed_const(2, loaded, IrType::U8)]);
    }
}

#[test]
fn a_single_use_integer_load_widens_without_a_second_conversion() {
    for (width, ty) in [
        (MemWidth::I8, IrType::I8),
        (MemWidth::U8, IrType::U8),
        (MemWidth::I16, IrType::I16),
        (MemWidth::U16, IrType::U16),
        (MemWidth::I32, IrType::I32),
        (MemWidth::U32, IrType::U32),
    ] {
        let m = single(
            &[WORD],
            WORD,
            &[8],
            vec![
                slot_addr(1),
                store(1, 0),
                load_at(2, 1, 0, width),
                cast(3, 2, ty, WORD),
            ],
            3,
            vec![WORD, PTR, ty, WORD],
        );
        let opt = check(&m, &unary_args(&[385, -1, 1 << 31, i64::MIN, i64::MAX]));
        assert_eq!(loads(&opt), 1);
        assert!(
            !insts(&opt)
                .iter()
                .any(|inst| matches!(inst, Inst::Cast { .. })),
            "{width:?}"
        );
    }
}

#[test]
fn does_not_forward_an_unknown_value_through_a_narrowing_width() {
    for (width, loaded_from_385) in [
        (MemWidth::U8, 129),
        (MemWidth::I8, -127),
        (MemWidth::I16, 385),
        (MemWidth::U16, 385),
        (MemWidth::I32, 385),
        (MemWidth::U32, 385),
    ] {
        let m = single(
            &[WORD],
            WORD,
            &[8],
            vec![
                slot_addr(1),
                store_at(1, 0, 0, width),
                load_at(2, 1, 0, width),
            ],
            2,
            vec![WORD, PTR, WORD],
        );
        let opt = check(&m, &unary_args(&[385, -1, 1 << 40, i64::MIN, i64::MAX]));
        assert_eq!((loads(&opt), stores(&opt)), (1, 1), "{width:?}");
        assert_eq!(run(&opt, &[385]), scalar(loaded_from_385), "{width:?}");
    }
}

#[test]
fn does_not_forward_to_a_load_of_another_width_or_offset() {
    let m = single(
        &[WORD],
        WORD,
        &[16],
        vec![
            slot_addr(1),
            store(1, 0),
            load_at(2, 1, 0, MemWidth::I32),
            load_at(3, 1, 4, MemWidth::I32),
            load_at(4, 1, 8, MemWidth::I64),
            bin(5, IrBinOp::BitXor, 2, 3),
            bin(6, IrBinOp::BitXor, 5, 4),
        ],
        6,
        vec![WORD, PTR, WORD, WORD, WORD, WORD, WORD],
    );
    let opt = check(&m, &unary_args(&EDGES));
    assert_eq!((loads(&opt), stores(&opt)), (3, 1));
}

#[test]
fn a_partially_overlapping_store_invalidates_only_the_overlapped_value() {
    let m = single(
        &[WORD, IrType::I8],
        WORD,
        &[8],
        vec![
            slot_addr(2),
            store(2, 0),
            store_at(2, 3, 1, MemWidth::I8),
            load(3, 2),
            load_at(4, 2, 3, MemWidth::I8),
            cast(5, 4, IrType::I8, WORD),
            bin(6, IrBinOp::BitXor, 3, 5),
        ],
        6,
        vec![WORD, IrType::I8, PTR, WORD, IrType::I8, WORD, WORD],
    );
    let opt = check(&m, &binary_args(&EDGES, &[0, 1, -1, 127, -128]));
    assert_eq!((loads(&opt), stores(&opt)), (1, 2));
    assert_eq!(
        count(&opt, |i| matches!(
            i,
            Inst::Load {
                width: MemWidth::I64,
                ..
            }
        )),
        1
    );
}

#[test]
fn a_store_through_an_unknown_pointer_blocks_forwarding() {
    let program = |through_heap: bool| {
        let [size, alloc] = alloc_word(1, 2);
        let mut body = vec![size, alloc, constant(3, 5), slot_addr(4), store(4, 0)];
        if through_heap {
            body.push(store(2, 3));
        }
        body.push(load(5, 4));
        single(
            &[WORD],
            WORD,
            &[16],
            body,
            5,
            vec![WORD, WORD, PTR, WORD, PTR, WORD],
        )
    };
    let blocked = check(&program(true), &unary_args(&EDGES));
    assert_eq!(loads(&blocked), 1);
    let free = check(&program(false), &unary_args(&EDGES));
    assert_eq!(loads(&free), 0);
    assert_eq!(returned(&free), ValueId(0));
}

#[test]
fn a_slot_address_passed_to_a_call_is_reloaded_after_it() {
    let main = func(
        &[WORD],
        WORD,
        &[8],
        vec![block(
            0,
            vec![slot_addr(1), store(1, 0), call(2, 1, &[1]), load(3, 1)],
            ret(3),
        )],
        vec![WORD, PTR, WORD, WORD],
    );
    let m = empty_module(vec![main, poke_callee()]);
    let opt = check(&m, &unary_args(&EDGES));
    assert_eq!((loads(&opt), stores(&opt)), (1, 1));
    assert_eq!(run(&opt, &[1]), scalar(99));
}

#[test]
fn a_slot_address_stored_on_the_heap_stays_escaped() {
    let [size, alloc] = alloc_word(1, 2);
    let m = single(
        &[WORD],
        WORD,
        &[8],
        vec![
            size,
            alloc,
            slot_addr(3),
            store(2, 3),
            load(4, 2),
            constant(5, 99),
            store(3, 0),
            store(4, 5),
            load(6, 3),
        ],
        6,
        vec![WORD, WORD, PTR, PTR, PTR, WORD, WORD],
    );
    let opt = check(&m, &unary_args(&EDGES));
    assert_eq!((loads(&opt), stores(&opt)), (2, 3));
    assert_eq!(run(&opt, &[1]).map(|r| r.2), Ok(1));
}

#[test]
fn a_slot_address_round_tripped_through_a_private_slot_resolves_correctly() {
    let m = single(
        &[WORD],
        WORD,
        &[8, 8],
        vec![
            addr_of(1, 0),
            addr_of(2, 1),
            store(1, 0),
            store(2, 1),
            load_at(3, 2, 0, MemWidth::I64),
            constant(4, 99),
            store(3, 4),
            load(5, 1),
        ],
        5,
        vec![WORD, PTR, PTR, PTR, WORD, WORD],
    );
    let opt = check(&m, &unary_args(&EDGES));
    assert_eq!((loads(&opt), stores(&opt)), (0, 0));
    assert_eq!(run(&opt, &[1]), scalar(99));
}

#[test]
fn constant_slot_offset_forwards_the_latest_derived_write() {
    let m = single(
        &[WORD],
        WORD,
        &[16],
        vec![
            slot_addr(1),
            store_at(1, 8, 0, MemWidth::I64),
            constant(2, 8),
            bin(3, IrBinOp::Add, 1, 2),
            constant(4, 99),
            store(3, 4),
            load_at(5, 1, 8, MemWidth::I64),
        ],
        5,
        vec![WORD, PTR, WORD, PTR, WORD, WORD],
    );
    let opt = check(&m, &unary_args(&EDGES));
    assert_eq!((loads(&opt), stores(&opt)), (0, 0));
    assert_eq!(run(&opt, &[1]), scalar(99));
}

#[test]
fn overlapping_pair_copies_read_both_words_before_writing() {
    for (src, dst, offset, expected) in [(2, 4, 16, 9), (4, 2, 0, 9), (2, 2, 0, 5)] {
        let m = single(
            &[WORD, WORD],
            WORD,
            &[24],
            vec![
                slot_addr(2),
                constant(3, 8),
                bin(4, IrBinOp::Add, 2, 3),
                store(2, 0),
                store_at(2, 8, 1, MemWidth::I64),
                store_at(2, 16, 0, MemWidth::I64),
                Inst::MemCopy {
                    dst: ValueId(dst),
                    src: ValueId(src),
                    size: 16,
                },
                load_at(5, 2, offset, MemWidth::I64),
            ],
            5,
            vec![WORD, WORD, PTR, WORD, PTR, WORD],
        );
        let opt = check(&m, &binary_args(&EDGES, &EDGES));
        assert_eq!(run(&opt, &[5, 9]), scalar(expected));
        assert!(opt.functions[0].slots.is_empty());
    }
}

#[test]
fn memcopy_and_memzero_replace_the_destination_values() {
    let m = single(
        &[WORD, WORD],
        WORD,
        &[8, 8],
        vec![
            addr_of(2, 0),
            addr_of(3, 1),
            store(2, 0),
            store(3, 1),
            Inst::MemCopy {
                dst: ValueId(2),
                src: ValueId(3),
                size: 8,
            },
            load(4, 2),
            Inst::MemZero {
                dst: ValueId(3),
                size: 8,
            },
            load(5, 3),
            bin(6, IrBinOp::BitXor, 4, 5),
        ],
        6,
        vec![WORD, WORD, PTR, PTR, WORD, WORD, WORD],
    );
    let opt = check(&m, &binary_args(&EDGES, &EDGES));
    assert!(opt.functions[0].slots.is_empty());
    assert_eq!(run(&opt, &[1, 7]), scalar(7));
}

#[test]
fn a_memmove_into_a_slot_is_observed_by_the_following_load() {
    let m = single(
        &[WORD, WORD],
        WORD,
        &[8, 8],
        vec![
            addr_of(2, 0),
            addr_of(3, 1),
            store(2, 0),
            store(3, 1),
            constant(4, 8),
            intrinsic(IntrinsicKind::MemMove, None, &[2, 3, 4]),
            load(5, 2),
        ],
        5,
        vec![WORD, WORD, PTR, PTR, WORD, WORD],
    );
    let opt = check(&m, &binary_args(&EDGES, &EDGES));
    assert_eq!((loads(&opt), stores(&opt)), (1, 2));
}

#[test]
fn promotes_the_loop_carried_slot_beside_the_existing_counter() {
    let m = empty_module(vec![func(
        &[WORD],
        WORD,
        &[8],
        vec![
            block(
                0,
                vec![
                    constant(1, 0),
                    constant(2, 5),
                    bin(3, IrBinOp::Max, 0, 1),
                    bin(4, IrBinOp::Min, 3, 2),
                    slot_addr(5),
                    store(5, 1),
                ],
                jump(1, &[1]),
            ),
            param_block(
                1,
                &[(6, WORD)],
                vec![bin(7, IrBinOp::Lt, 6, 4)],
                branch(7, 2, &[], 3, &[]),
            ),
            block(
                2,
                vec![
                    load(8, 5),
                    constant(9, 10),
                    bin(10, IrBinOp::Add, 8, 9),
                    store(5, 10),
                    constant(11, 1),
                    bin(12, IrBinOp::Add, 6, 11),
                ],
                jump(1, &[12]),
            ),
            block(3, vec![load(13, 5)], ret(13)),
        ],
        vec![
            WORD,
            WORD,
            WORD,
            WORD,
            WORD,
            PTR,
            WORD,
            IrType::Bool,
            WORD,
            WORD,
            WORD,
            WORD,
            WORD,
            WORD,
        ],
    )]);
    let opt = check(&m, &unary_args(&[0, 1, 2, 5, 9, -1, i64::MIN, i64::MAX]));
    assert_eq!((loads(&opt), stores(&opt)), (0, 0));
    assert!(opt.functions[0].slots.is_empty());
    assert_eq!(opt.functions[0].blocks[1].params.len(), 2);
    assert_eq!(run(&opt, &[3]), scalar(30));
}

#[test]
fn forwards_across_a_single_predecessor_edge_once_blocks_merge() {
    let m = empty_module(vec![func(
        &[WORD],
        WORD,
        &[8],
        vec![
            block(0, vec![slot_addr(1), store(1, 0)], jump(1, &[])),
            block(1, vec![load(2, 1)], ret(2)),
        ],
        vec![WORD, PTR, WORD],
    )]);
    let opt = check(&m, &unary_args(&EDGES));
    assert_eq!(opt.functions[0].blocks.len(), 1);
    assert!(insts(&opt).is_empty());
    assert_eq!(returned(&opt), ValueId(0));
}

fn diamond_over_slot() -> IrModule {
    empty_module(vec![func(
        &[WORD, WORD, WORD],
        WORD,
        &[8],
        vec![
            block(
                0,
                vec![slot_addr(3), store(3, 1)],
                branch(0, 1, &[], 2, &[]),
            ),
            block(1, vec![store(3, 2)], jump(3, &[])),
            block(2, vec![], jump(3, &[])),
            block(3, vec![load(4, 3)], ret(4)),
        ],
        vec![WORD, WORD, WORD, PTR, WORD],
    )])
}

#[test]
fn joins_both_reaching_stores_in_a_block_parameter() {
    let args = [
        [0, 10, 20],
        [1, 10, 20],
        [-1, 10, 20],
        [i64::MIN, 0, i64::MAX],
    ];
    let slices: Vec<&[i64]> = args.iter().map(|a| &a[..]).collect();
    let opt = assert_same_behaviour(&diamond_over_slot(), &slices);
    assert_eq!((loads(&opt), stores(&opt)), (0, 0));
    assert!(opt.functions[0].slots.is_empty());
    assert_eq!(
        opt.functions[0].blocks[3].params,
        vec![(returned(&opt), WORD)]
    );
    assert_eq!(run(&opt, &[0, 10, 20]), scalar(10));
    assert_eq!(run(&opt, &[1, 10, 20]), scalar(20));
}

#[test]
fn forwards_the_latest_store_and_then_removes_the_overwritten_ones() {
    let m = single(
        &[WORD, WORD],
        WORD,
        &[8],
        vec![
            slot_addr(2),
            store(2, 0),
            load(3, 2),
            store(2, 1),
            load(4, 2),
            bin(5, IrBinOp::WrappingSub, 3, 4),
        ],
        5,
        vec![WORD, WORD, PTR, WORD, WORD, WORD],
    );
    let opt = check(&m, &binary_args(&EDGES, &EDGES));
    assert_eq!(
        insts(&opt),
        vec![Inst::BinOp {
            dst: ValueId(5),
            op: IrBinOp::WrappingSub,
            lhs: ValueId(0),
            rhs: ValueId(1),
        }]
    );
}

#[test]
fn removes_stores_to_a_never_read_slot_but_not_to_the_heap() {
    let [size, alloc] = alloc_word(1, 2);
    let m = single(
        &[WORD],
        WORD,
        &[16],
        vec![
            size,
            alloc,
            slot_addr(3),
            store(3, 0),
            store_at(3, 8, 0, MemWidth::I64),
            store_at(3, 15, 0, MemWidth::I8),
            store(2, 0),
            load(4, 2),
        ],
        4,
        vec![WORD, WORD, PTR, PTR, WORD],
    );
    let opt = check(&m, &unary_args(&EDGES));
    assert_eq!(stores(&opt), 1);
    assert_eq!(count(&opt, |i| matches!(i, Inst::SlotAddr { .. })), 0);
}

#[test]
fn keeps_both_stores_while_a_load_between_them_remains() {
    let m = single(
        &[WORD, WORD],
        WORD,
        &[8],
        vec![
            slot_addr(2),
            store(2, 0),
            load_at(3, 2, 0, MemWidth::I32),
            store(2, 1),
        ],
        3,
        vec![WORD, WORD, PTR, WORD],
    );
    let opt = check(&m, &binary_args(&EDGES, &EDGES));
    assert_eq!((loads(&opt), stores(&opt)), (1, 2));
}

#[test]
fn keeps_a_store_that_only_a_callee_reads() {
    let main = func(
        &[WORD],
        WORD,
        &[8],
        vec![block(
            0,
            vec![slot_addr(1), store(1, 0), call(2, 1, &[1])],
            ret(2),
        )],
        vec![WORD, PTR, WORD],
    );
    let m = empty_module(vec![main, peek_callee()]);
    let opt = check(&m, &unary_args(&EDGES));
    assert_eq!(stores(&opt), 1);
}

#[test]
fn keeps_out_of_bounds_stores_to_an_unread_slot_so_they_still_fault() {
    for offset in [-8, 4, 8] {
        let m = single(
            &[WORD],
            WORD,
            &[8],
            vec![slot_addr(1), store_at(1, offset, 0, MemWidth::I64)],
            0,
            vec![WORD, PTR],
        );
        let opt = check(&m, &unary_args(&EDGES));
        assert_eq!(stores(&opt), 1, "offset {offset}");
        assert!(run(&opt, &[1]).is_err(), "offset {offset}");
    }
}

#[test]
fn keeps_heap_stores_that_precede_a_trap_and_unreachable() {
    let [size, alloc] = alloc_word(0, 1);
    let m = empty_module(vec![func(
        &[],
        WORD,
        &[],
        vec![block(
            0,
            vec![
                size,
                alloc,
                store(1, 0),
                intrinsic(IntrinsicKind::Trap, None, &[]),
            ],
            word_ir::ir::Terminator::Unreachable,
        )],
        vec![WORD, PTR],
    )]);
    let opt = check(&m, &[vec![]]);
    assert_eq!(stores(&opt), 1);
    assert_eq!(insts(&opt), insts(&m));
}

#[test]
fn removes_a_dead_store_but_keeps_the_trapping_value_computation() {
    let m = single(
        &[WORD, WORD],
        WORD,
        &[8],
        vec![bin(2, IrBinOp::Div, 0, 1), slot_addr(3), store(3, 2)],
        0,
        vec![WORD, WORD, WORD, PTR],
    );
    let opt = check(&m, &binary_args(&EDGES, &EDGES));
    assert_eq!(stores(&opt), 0);
    assert_eq!(binops(&opt), vec![IrBinOp::Div]);
}
