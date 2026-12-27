use word_ir::{Inst, IntrinsicKind, IrBinOp::*, IrType, MemWidth, SlotId, ValueId};

use crate::testkit::*;

const PTR: IrType = IrType::Ptr;

#[test]
fn sum_recurrence_has_three_parallel_back_edge_values_and_no_stack() {
    let m = empty_module(vec![func(
        &[WORD, WORD],
        WORD,
        &[8; 3],
        vec![
            block(
                0,
                vec![
                    addr_of(2, 0),
                    addr_of(3, 1),
                    addr_of(4, 2),
                    constant(5, 0),
                    store(2, 0),
                    store(3, 5),
                    store(4, 5),
                ],
                jump(1, &[]),
            ),
            block(
                1,
                vec![load(6, 4), bin(7, Lt, 6, 1)],
                branch(7, 2, &[], 3, &[]),
            ),
            block(
                2,
                vec![
                    load(8, 2),
                    constant(9, 6364136223846793005),
                    bin(10, WrappingMul, 8, 9),
                    constant(11, 1442695040888963407),
                    bin(12, WrappingAdd, 10, 11),
                    store(2, 12),
                    load(13, 3),
                    load(14, 2),
                    constant(15, 33),
                    bin(16, Shr, 14, 15),
                    constant(17, 7),
                    bin(18, Shr, 13, 17),
                    bin(19, BitXor, 16, 18),
                    bin(20, WrappingAdd, 13, 19),
                    store(3, 20),
                    constant(21, 1),
                    bin(22, Add, 6, 21),
                    store(4, 22),
                ],
                jump(1, &[]),
            ),
            block(3, vec![load(23, 3)], ret(23)),
        ],
        {
            let mut types = vec![WORD; 24];
            types[2..5].fill(PTR);
            types[7] = IrType::Bool;
            types
        },
    )]);
    let opt = check(&m, &binary_args(&[0, 12345, i64::MIN, -1], &[0, 1, 2, 100]));
    let f = &opt.functions[0];
    assert!(f.slots.is_empty());
    assert_eq!((loads(&opt), stores(&opt)), (0, 0));
    assert_eq!(f.blocks[1].params.len(), 3);
    let body = &f.blocks[2];
    let args = body.term.uses();
    assert_eq!(body.term.successors(), [f.blocks[1].id]);
    assert_eq!(args.len(), 3);
    assert!(args
        .iter()
        .all(|v| body.insts.iter().any(|i| i.defs().contains(v))));
    let mut products = f
        .blocks
        .iter()
        .map(|b| {
            b.insts
                .iter()
                .filter(|i| {
                    matches!(
                        i,
                        Inst::BinOp {
                            op: WrappingMul,
                            ..
                        }
                    )
                })
                .count()
        })
        .filter(|&n| n != 0)
        .collect::<Vec<_>>();
    products.sort_unstable();
    assert_eq!(products, [1, 4]);
}

#[test]
fn nested_non_rpo_joins_use_iterated_frontiers() {
    let m = empty_module(vec![func(
        &[WORD, WORD, WORD],
        WORD,
        &[8],
        vec![
            block(
                0,
                vec![slot_addr(3), store(3, 2)],
                branch(0, 3, &[], 1, &[]),
            ),
            block(1, vec![load(4, 3)], ret(4)),
            block(
                2,
                vec![
                    load(5, 3),
                    intrinsic(IntrinsicKind::IoPrintI64, Some(6), &[5]),
                ],
                jump(1, &[]),
            ),
            block(3, vec![], branch(1, 4, &[], 5, &[])),
            block(4, vec![constant(7, 11), store(3, 7)], jump(2, &[])),
            block(5, vec![constant(8, 13), store(3, 8)], jump(2, &[])),
        ],
        vec![WORD, WORD, WORD, PTR, WORD, WORD, WORD, WORD, WORD],
    )]);
    let opt = assert_same_behaviour(&m, &[&[0, 0, 5], &[1, 0, 5], &[1, 1, 5]]);
    assert_eq!((loads(&opt), stores(&opt)), (0, 0));
    assert_eq!(opt.functions[0].blocks[1].params.len(), 1);
    assert_eq!(opt.functions[0].blocks[2].params.len(), 1);
}

#[test]
fn parallel_edges_append_the_local_after_distinct_arguments() {
    let m = empty_module(vec![func(
        &[WORD, WORD, WORD],
        WORD,
        &[8],
        vec![
            block(0, vec![slot_addr(3)], branch(0, 1, &[], 2, &[])),
            block(1, vec![store(3, 2)], branch(1, 3, &[0], 3, &[1])),
            block(2, vec![store(3, 1)], jump(3, &[2])),
            param_block(
                3,
                &[(4, WORD)],
                vec![load(5, 3), bin(6, WrappingSub, 4, 5)],
                ret(6),
            ),
        ],
        vec![WORD, WORD, WORD, PTR, WORD, WORD, WORD],
    )]);
    let opt = assert_same_behaviour(&m, &[&[0, 0, 8], &[1, 0, 8], &[1, 1, 8]]);
    let blocks = &opt.functions[0].blocks;
    assert_eq!(blocks[1].term, branch(1, 3, &[0, 2], 3, &[1, 2]));
    assert_eq!(blocks[2].term, jump(3, &[2, 1]));
    assert_eq!(blocks[3].params.len(), 2);
}

#[test]
fn initial_read_on_one_path_blocks_promotion() {
    let m = empty_module(vec![func(
        &[WORD],
        WORD,
        &[8],
        vec![
            block(0, vec![slot_addr(1)], branch(0, 1, &[], 2, &[])),
            block(1, vec![store(1, 0)], jump(2, &[])),
            block(2, vec![load(2, 1)], ret(2)),
        ],
        vec![WORD, PTR, WORD],
    )]);
    let opt = check(&m, &unary_args(&EDGES));
    assert_eq!((loads(&opt), stores(&opt)), (1, 1));
    assert_eq!(opt.functions[0].slots.len(), 1);
}

#[test]
fn overwrite_prunes_a_dead_join_even_without_an_initial_definition() {
    let m = empty_module(vec![func(
        &[WORD, WORD],
        WORD,
        &[8],
        vec![
            block(0, vec![slot_addr(2)], branch(0, 1, &[], 2, &[])),
            block(1, vec![store(2, 0)], jump(2, &[])),
            block(2, vec![store(2, 1), load(3, 2)], ret(3)),
        ],
        vec![WORD, WORD, PTR, WORD],
    )]);
    let opt = check(&m, &binary_args(&EDGES, &EDGES));
    assert!(insts(&opt).is_empty());
    assert!(opt.functions[0].blocks.iter().all(|b| b.params.is_empty()));
    assert_eq!(returned(&opt), ValueId(1));
}

#[test]
fn early_return_never_needs_a_synthetic_initializer() {
    let m = empty_module(vec![func(
        &[WORD, WORD],
        WORD,
        &[8],
        vec![
            block(0, vec![slot_addr(2)], branch(0, 1, &[], 2, &[])),
            block(1, vec![], ret(0)),
            block(2, vec![store(2, 1)], branch(1, 3, &[], 4, &[])),
            block(3, vec![load(3, 2)], ret(3)),
            block(4, vec![load(4, 2), bin(5, Div, 0, 4)], ret(5)),
        ],
        vec![WORD, WORD, PTR, WORD, WORD, WORD],
    )]);
    let opt = check(&m, &binary_args(&EDGES, &EDGES));
    assert!(opt.functions[0].slots.is_empty());
    assert_eq!(binops(&opt), vec![Div]);
    assert!(run(&opt, &[0, 0]).is_err());
    assert_eq!(run(&opt, &[1, 0]), scalar(1));
}

#[test]
fn full_width_byte_locals_promote_without_a_memory_round_trip() {
    let m = single(
        &[IrType::U8],
        WORD,
        &[8],
        vec![slot_addr(1), store(1, 0), load(2, 1)],
        2,
        vec![IrType::U8, PTR, WORD],
    );
    let opt = check(&m, &unary_args(&[0, 1, 127, 128, 255, 385, -1]));
    assert_eq!((loads(&opt), stores(&opt)), (0, 0));
    assert_eq!(run(&opt, &[255]), scalar(255));
}

#[test]
fn narrow_stores_recanonicalize_noncanonical_registers() {
    for (ty, width) in [
        (IrType::I8, MemWidth::I8),
        (IrType::U8, MemWidth::U8),
        (IrType::I16, MemWidth::I16),
        (IrType::U16, MemWidth::U16),
        (IrType::I32, MemWidth::I32),
        (IrType::U32, MemWidth::U32),
    ] {
        for size in [width.bytes() as i32, 8] {
            let m = single(
                &[ty],
                ty,
                &[size],
                vec![
                    slot_addr(1),
                    store_at(1, 0, 0, width),
                    load_at(2, 1, 0, width),
                ],
                2,
                vec![ty, PTR, ty],
            );
            let opt = check(&m, &unary_args(&[385, -1, 65536, i64::MAX, i64::MIN]));
            assert!(opt.functions[0].slots.is_empty());
            assert!(
                matches!(insts(&opt).as_slice(), [Inst::Cast {from, to, ..}] if *from == ty && *to == ty)
            );
            assert_eq!(run(&opt, &[385]), scalar(word_ir::canonical_int(385, ty)));
        }
    }
}

fn raw_join(ty: IrType, width: MemWidth, nan: u64, zero: u64) {
    let m = empty_module(vec![func(
        &[WORD],
        ty,
        &[width.bytes() as i32],
        vec![
            block(0, vec![slot_addr(1)], branch(0, 1, &[], 2, &[])),
            block(
                1,
                vec![float_const(2, nan, ty), store_at(1, 0, 2, width)],
                jump(3, &[]),
            ),
            block(
                2,
                vec![float_const(3, zero, ty), store_at(1, 0, 3, width)],
                jump(3, &[]),
            ),
            block(3, vec![load_at(4, 1, 0, width)], ret(4)),
        ],
        vec![WORD, PTR, ty, ty, ty],
    )]);
    let opt = check(&m, &unary_args(&[0, 1]));
    assert_eq!(
        opt.functions[0].blocks[3].params,
        vec![(returned(&opt), ty)]
    );
    assert_eq!((loads(&opt), stores(&opt)), (0, 0));
    assert_eq!(run(&opt, &[0]), scalar(zero as i64));
    assert_eq!(run(&opt, &[1]), scalar(nan as i64));
}

#[test]
fn f32_join_preserves_nan_payload_and_negative_zero() {
    raw_join(IrType::F32, MemWidth::F32, 0x7fa0_1234, 1 << 31);
}

#[test]
fn f64_join_preserves_nan_payload_and_negative_zero() {
    raw_join(IrType::F64, MemWidth::F64, 0xfff8_1234_5678_abcd, 1 << 63);
}

#[test]
fn promotion_renumbers_the_remaining_memzero_and_aliased_slots() {
    let m = single(
        &[WORD],
        WORD,
        &[8, 72, 8, 80],
        vec![
            addr_of(1, 0),
            addr_of(2, 1),
            addr_of(3, 2),
            addr_of(4, 3),
            store(1, 0),
            store(3, 0),
            Inst::MemZero {
                dst: ValueId(2),
                size: 72,
            },
            Inst::MemCopy {
                dst: ValueId(4),
                src: ValueId(2),
                size: 72,
            },
            load(5, 1),
            load(6, 3),
            load(7, 4),
            bin(8, WrappingAdd, 5, 6),
            bin(9, BitXor, 8, 7),
        ],
        9,
        vec![WORD, PTR, PTR, PTR, PTR, WORD, WORD, WORD, WORD, WORD],
    );
    let opt = check(&m, &unary_args(&EDGES));
    let slots = &opt.functions[0].slots;
    assert_eq!(slots.len(), 2);
    assert_eq!(
        (slots[0].id, slots[1].id, slots[1].size),
        (SlotId(0), SlotId(1), 80)
    );
    assert_eq!(&insts(&opt)[..2], &[addr_of(2, 0), addr_of(4, 1)]);
    assert_eq!((loads(&opt), stores(&opt)), (1, 0));
}

#[test]
fn equal_width_pointer_punning_stays_in_memory() {
    let m = single(
        &[PTR],
        WORD,
        &[8],
        vec![slot_addr(1), store(1, 0), load(2, 1)],
        2,
        vec![PTR, PTR, WORD],
    );
    let opt = check(&m, &unary_args(&EDGES));
    assert_eq!((loads(&opt), stores(&opt)), (1, 1));
}

#[test]
fn passing_two_addresses_to_a_join_keeps_both_slots() {
    let m = empty_module(vec![func(
        &[WORD, WORD],
        WORD,
        &[8, 8],
        vec![
            block(
                0,
                vec![addr_of(2, 0), addr_of(3, 1), store(2, 0), store(3, 1)],
                branch(0, 1, &[2], 1, &[3]),
            ),
            param_block(1, &[(4, PTR)], vec![load(5, 4)], ret(5)),
        ],
        vec![WORD, WORD, PTR, PTR, PTR, WORD],
    )]);
    let opt = check(&m, &binary_args(&EDGES, &EDGES));
    assert_eq!((loads(&opt), stores(&opt)), (1, 2));
    assert_eq!(opt.functions[0].slots.len(), 2);
}

#[test]
fn forwarding_a_narrow_field_preserves_the_store_load_round_trip() {
    let ty = IrType::I16;
    let m = single(
        &[ty],
        ty,
        &[16],
        vec![
            slot_addr(1),
            store_at(1, 4, 0, MemWidth::I16),
            load_at(2, 1, 4, MemWidth::I16),
        ],
        2,
        vec![ty, PTR, ty],
    );
    let opt = check(&m, &unary_args(&[0x8000, -1, 0xffff, 65536]));
    assert_eq!(insts(&opt), vec![cast(2, 0, ty, ty)]);
    assert_eq!(run(&opt, &[0x8000]), scalar(-32768));
}

#[test]
fn two_latches_supply_different_values_to_the_same_header() {
    let m = empty_module(vec![func(
        &[WORD, WORD],
        WORD,
        &[8],
        vec![
            block(
                0,
                vec![constant(2, 0), slot_addr(3), store(3, 2)],
                jump(1, &[2]),
            ),
            param_block(
                1,
                &[(4, WORD)],
                vec![load(5, 3), bin(6, Lt, 4, 0)],
                branch(6, 2, &[], 5, &[]),
            ),
            block(
                2,
                vec![constant(7, 1), bin(8, Add, 4, 7)],
                branch(1, 3, &[], 4, &[]),
            ),
            block(
                3,
                vec![bin(9, WrappingSub, 5, 7), store(3, 9)],
                jump(1, &[8]),
            ),
            block(
                4,
                vec![bin(10, WrappingAdd, 5, 7), store(3, 10)],
                jump(1, &[8]),
            ),
            block(5, vec![], ret(5)),
        ],
        vec![
            WORD,
            WORD,
            WORD,
            PTR,
            WORD,
            WORD,
            IrType::Bool,
            WORD,
            WORD,
            WORD,
            WORD,
        ],
    )]);
    let opt = check(&m, &binary_args(&[0, 1, 6], &[0, 1]));
    let blocks = &opt.functions[0].blocks;
    assert_eq!((loads(&opt), stores(&opt)), (0, 0));
    assert_eq!(blocks[1].params.len(), 2);
    assert_eq!(blocks[3].term, jump(1, &[8, 9]));
    assert_eq!(blocks[4].term, jump(1, &[8, 10]));
}

#[test]
fn crossing_a_slot_boundary_cannot_hide_a_write_to_its_neighbor() {
    let m = single(
        &[WORD, WORD],
        WORD,
        &[8, 8],
        vec![
            addr_of(2, 0),
            addr_of(3, 1),
            store(3, 0),
            store_at(2, 8, 1, MemWidth::I64),
            load(4, 3),
        ],
        4,
        vec![WORD, WORD, PTR, PTR, WORD],
    );
    let opt = check(&m, &binary_args(&[0, 1], &[9, -1]));
    assert_eq!(opt.functions[0].slots.len(), 2);
    assert_eq!((loads(&opt), stores(&opt)), (1, 2));
}

#[test]
fn a_derived_pointer_can_reach_the_next_stack_local() {
    let m = single(
        &[WORD, WORD],
        WORD,
        &[8, 8],
        vec![
            addr_of(2, 0),
            addr_of(3, 1),
            store(3, 0),
            constant(4, 8),
            bin(5, Add, 2, 4),
            store(5, 1),
            load(6, 3),
        ],
        6,
        vec![WORD, WORD, PTR, PTR, WORD, PTR, WORD],
    );
    let opt = check(&m, &binary_args(&[0, 1], &[9, -1]));
    assert_eq!(opt.functions[0].slots.len(), 2);
    assert_eq!((loads(&opt), stores(&opt)), (1, 2));
}

#[test]
fn indexed_write_may_clobber_a_later_read_across_blocks() {
    let m = empty_module(vec![func(
        &[WORD, WORD],
        WORD,
        &[8, 8],
        vec![
            block(
                0,
                vec![
                    slot_addr(2),
                    addr_of(3, 1),
                    store(3, 0),
                    bin(4, Add, 2, 1),
                    store(4, 1),
                ],
                jump(1, &[]),
            ),
            block(1, vec![load(5, 3)], ret(5)),
        ],
        vec![WORD, WORD, PTR, PTR, PTR, WORD],
    )]);
    let opt = check(&m, &binary_args(&[1, 9], &[0, 8, 16]));
    assert_eq!(run(&opt, &[1, 8]), scalar(8));
    assert_eq!((loads(&opt), stores(&opt)), (1, 2));
}

#[test]
fn aggregate_copies_preserve_mixed_fields_and_tails() {
    for size in [15, 24, 31, 48, 63, 64] {
        let mut m = single(
            &[WORD, IrType::I32, IrType::U16, IrType::U8],
            WORD,
            &[size, size],
            vec![
                addr_of(4, 0),
                addr_of(5, 1),
                Inst::MemZero {
                    dst: ValueId(4),
                    size,
                },
                store(4, 0),
                store_at(4, 8, 1, MemWidth::I32),
                store_at(4, 12, 2, MemWidth::U16),
                store_at(4, size - 1, 3, MemWidth::U8),
                Inst::MemCopy {
                    dst: ValueId(5),
                    src: ValueId(4),
                    size,
                },
                load(6, 5),
                load_at(7, 5, 8, MemWidth::I32),
                load_at(8, 5, 12, MemWidth::U16),
                load_at(9, 5, size - 1, MemWidth::U8),
                cast(10, 7, IrType::I32, WORD),
                cast(11, 8, IrType::U16, WORD),
                cast(12, 9, IrType::U8, WORD),
                bin(13, BitXor, 6, 10),
                bin(14, BitXor, 11, 12),
                bin(15, BitXor, 13, 14),
            ],
            15,
            vec![
                WORD,
                IrType::I32,
                IrType::U16,
                IrType::U8,
                PTR,
                PTR,
                WORD,
                IrType::I32,
                IrType::U16,
                IrType::U8,
                WORD,
                WORD,
                WORD,
                WORD,
                WORD,
                WORD,
            ],
        );
        if size % 2 == 0 {
            m.functions[0].blocks[0]
                .insts
                .retain(|inst| !matches!(inst, Inst::MemZero { .. }));
        }
        let opt = assert_same_behaviour(&m, &[&[5, -7, 65535, 255], &[i64::MIN, 1 << 31, -1, 511]]);
        assert!(opt.functions[0].slots.is_empty(), "size={size}");
    }
}

#[test]
fn offset_copies_snapshot_overlapping_ranges_in_both_directions() {
    for (src, dst) in [(2, 4), (4, 2)] {
        let m = single(
            &[WORD, WORD],
            WORD,
            &[40],
            vec![
                slot_addr(2),
                constant(3, 8),
                bin(4, Add, 2, 3),
                store(2, 0),
                store_at(2, 8, 1, MemWidth::I64),
                store_at(2, 16, 0, MemWidth::I64),
                store_at(2, 24, 1, MemWidth::I64),
                store_at(2, 32, 0, MemWidth::I64),
                Inst::MemCopy {
                    src: ValueId(src),
                    dst: ValueId(dst),
                    size: 32,
                },
                load_at(5, 2, 16, MemWidth::I64),
                load_at(6, 2, 24, MemWidth::I64),
                bin(7, WrappingSub, 5, 6),
            ],
            7,
            vec![WORD, WORD, PTR, WORD, PTR, WORD, WORD, WORD],
        );
        let opt = check(&m, &binary_args(&EDGES, &[5, 9]));
        assert_eq!(run(&opt, &[5, 9]), scalar(4));
        assert!(opt.functions[0].slots.is_empty());
    }
}

#[test]
fn temporary_buffers_swap_heap_ranges_using_aligned_lanes() {
    for (size, align) in [(15, 1), (22, 2), (36, 4), (64, 8)] {
        let copy = |dst, src| Inst::MemCopy {
            dst: ValueId(dst),
            src: ValueId(src),
            size,
        };
        let mut m = single(
            &[WORD, WORD],
            WORD,
            &[size, size],
            vec![
                constant(2, i64::from(size * 2)),
                intrinsic(IntrinsicKind::MemAlloc, Some(3), &[2]),
                constant(4, i64::from(size)),
                bin(5, Add, 3, 4),
                store(3, 0),
                store(5, 1),
                addr_of(6, 0),
                addr_of(7, 1),
                copy(6, 3),
                copy(7, 5),
                copy(3, 7),
                copy(5, 6),
                load(8, 3),
                load(9, 5),
                bin(10, WrappingSub, 8, 9),
            ],
            10,
            vec![WORD, WORD, WORD, PTR, WORD, PTR, PTR, PTR, WORD, WORD, WORD],
        );
        for slot in &mut m.functions[0].slots {
            slot.align = align;
        }
        let opt = check(&m, &binary_args(&EDGES, &[7]));
        assert_eq!(run(&opt, &[1, 7]).map(|o| o.0), scalar(6).map(|o| o.0));
        assert!(opt.functions[0].slots.is_empty());
        assert_eq!(count(&opt, |i| matches!(i, Inst::MemCopy { .. })), 0);
        assert_eq!(count(&opt, |i| matches!(i, Inst::Cast { .. })), 0);
        assert_eq!(stores(&opt), 2 + (size / align) as usize * 2);
    }
}

#[test]
fn escaping_or_partially_overwritten_aggregates_stay_addressable() {
    for overwrite in [false, true] {
        let [size, alloc] = alloc_word(1, 2);
        let mut body = vec![
            size,
            alloc,
            slot_addr(3),
            Inst::MemZero {
                dst: ValueId(3),
                size: 32,
            },
            store_at(3, 8, 0, MemWidth::I64),
        ];
        if overwrite {
            body.push(store_at(3, 9, 0, MemWidth::U8));
        } else {
            body.extend([store(2, 3), load(4, 2), store_at(4, 8, 1, MemWidth::I64)]);
        }
        body.push(load_at(5, 3, 8, MemWidth::I64));
        let m = single(
            &[WORD],
            WORD,
            &[32],
            body,
            5,
            vec![WORD, WORD, PTR, PTR, PTR, WORD],
        );
        let opt = check(&m, &unary_args(&EDGES));
        assert_eq!(opt.functions[0].slots.len(), 1);
        assert_eq!(count(&opt, |i| matches!(i, Inst::MemZero { .. })), 1);
    }
}
