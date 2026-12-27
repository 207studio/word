use word_ir::{verify_module, Inst, IntrinsicKind, IrBinOp::*, IrModule, IrType, ValueId};

use crate::testkit::*;

fn counted(start: i64, end: i64, a: i64, b: i64) -> IrModule {
    let mut types = vec![WORD; 17];
    types[9] = IrType::Bool;
    empty_module(vec![func(
        &[WORD],
        WORD,
        &[],
        vec![
            block(
                0,
                vec![
                    constant(1, start),
                    constant(2, end),
                    constant(3, a),
                    constant(4, b),
                    constant(5, 1),
                ],
                jump(1, &[0, 1, 0]),
            ),
            param_block(
                1,
                &[(6, WORD), (7, WORD), (8, WORD)],
                vec![bin(9, Lt, 7, 2)],
                branch(9, 2, &[], 3, &[]),
            ),
            block(
                2,
                vec![
                    bin(10, WrappingMul, 3, 6),
                    bin(11, WrappingAdd, 4, 10),
                    bin(12, Shr, 11, 5),
                    bin(13, BitXor, 12, 7),
                    bin(14, WrappingSub, 8, 13),
                    bin(15, Add, 7, 5),
                ],
                jump(1, &[11, 15, 14]),
            ),
            block(3, vec![bin(16, BitXor, 6, 8)], ret(16)),
        ],
        types,
    )])
}

#[test]
fn both_updates_use_the_original_state() {
    for (start, end, a, b) in [
        (-19, 45, -7, 23),
        (4, 40, 11, 0),
        (i64::MAX - 48, i64::MAX, i64::MAX - 2, i64::MIN + 1),
        (i64::MIN, i64::MIN + 32, 13, -5),
    ] {
        let m = counted(start, end, a, b);
        let opt = check(&m, &unary_args(&EDGES));
        assert!(run(&opt, &[i64::MAX]).is_ok());
        let products = insts(&opt)
            .into_iter()
            .filter(|i| {
                matches!(
                    i,
                    Inst::BinOp {
                        op: WrappingMul,
                        ..
                    }
                )
            })
            .collect::<Vec<_>>();
        assert_eq!(products.len(), 4);
        assert!(products[0].uses().contains(&ValueId(6)));
    }
}

#[test]
fn independent_updates_preserve_shared_products_and_both_accumulator_inputs() {
    let mut m = counted(-32, 32, 5, -17);
    let f = &mut m.functions[0];
    f.value_types.extend([WORD; 3]);
    f.blocks[0].term = jump(1, &[0, 1, 0, 3]);
    f.blocks[1].params.push((ValueId(17), WORD));
    f.blocks[2].insts = vec![
        bin(10, WrappingMul, 6, 3),
        bin(11, WrappingAdd, 10, 4),
        bin(18, WrappingMul, 17, 4),
        bin(19, WrappingAdd, 18, 3),
        bin(12, BitXor, 11, 19),
        bin(13, BitAnd, 10, 12),
        bin(14, WrappingAdd, 8, 13),
        bin(15, WrappingAdd, 7, 5),
    ];
    f.blocks[2].term = jump(1, &[11, 15, 14, 19]);
    let opt = check(&m, &unary_args(&EDGES));
    assert!(run(&opt, &[i64::MIN]).is_ok());
    let mut products = std::collections::BTreeSet::new();
    for inst in insts(&opt) {
        if let Inst::BinOp {
            op: WrappingMul,
            lhs,
            rhs,
            ..
        } = inst
        {
            assert!(products.insert((lhs, rhs)));
        }
    }
    assert!(products.contains(&(ValueId(6), ValueId(3))));
    assert!(products.contains(&(ValueId(17), ValueId(4))));
}

#[test]
fn composes_unsigned_words_but_leaves_narrow_state_alone() {
    for ty in [IrType::U64, IrType::Usize, IrType::I32] {
        let mut m = counted(-2, 38, 23, 5);
        let f = &mut m.functions[0];
        for id in [3, 4, 6, 10, 11] {
            f.value_types[id] = ty;
        }
        f.value_types.extend([ty, WORD]);
        f.blocks[0].insts[2] = typed_const(3, 23, ty);
        f.blocks[0].insts[3] = typed_const(4, 5, ty);
        f.blocks[0].insts.push(cast(17, 0, WORD, ty));
        f.blocks[0].term = jump(1, &[17, 1, 0]);
        f.blocks[1].params[0].1 = ty;
        f.blocks[2].insts[2] = bin(12, Shr, 8, 5);
        f.blocks[3].insts = vec![cast(18, 6, ty, WORD), bin(16, BitXor, 18, 8)];
        let opt = check(&m, &unary_args(&EDGES));
        assert!(run(&opt, &[-1]).is_ok());
        let scaled = insts(&opt).iter().any(|i| {
            matches!(
                i, Inst::ConstInt { val, ty: t, .. } if *val == 23_i64.pow(4) && *t == ty
            )
        });
        assert_eq!(scaled, ty.is_unsigned64());
    }
}

fn unchanged(mut m: IrModule) {
    verify_module(&m).unwrap();
    let f = &mut m.functions[0];
    let cfg = word_ir::cfg::ControlFlow::new(f);
    assert!(!super::run(f, &cfg));
}

#[test]
fn refuses_short_constant_loops_and_mutable_bounds() {
    for (start, end) in [(4, 4), (4, -2), (0, 8)] {
        unchanged(counted(start, end, 7, -3));
    }
    let mut m = counted(0, 64, 7, -3);
    m.functions[0].blocks[1].insts[0] = bin(9, Lt, 7, 6);
    unchanged(m);
}

#[test]
fn refuses_non_unit_steps_and_conditional_back_edges() {
    let mut m = counted(0, 64, 7, -3);
    m.functions[0].blocks[2].insts[5] = bin(15, WrappingAdd, 7, 3);
    unchanged(m);
    let mut m = counted(0, 64, 7, -3);
    m.functions[0].blocks[2].term = branch(9, 1, &[11, 15, 14], 3, &[]);
    unchanged(m);
}

#[test]
fn refuses_traps_and_effects() {
    for inst in [
        bin(12, Mod, 11, 8),
        bin(12, Div, 11, 8),
        bin(12, Shl, 11, 2),
        bin(12, Shr, 11, 0),
        intrinsic(IntrinsicKind::IoPrintI64, Some(12), &[11]),
    ] {
        let mut m = counted(0, 64, 7, -3);
        m.functions[0].blocks[2].insts[2] = inst;
        m = empty_module(m.functions);
        let opt = check(&m, &unary_args(&[0, 1, -1]));
        assert_eq!(
            count(&opt, |i| matches!(
                i,
                Inst::BinOp {
                    op: WrappingMul,
                    ..
                }
            )),
            1
        );
        unchanged(m);
    }
}

#[test]
fn runtime_sum_composes_pairs_and_runs_at_most_one_tail_step() {
    let mut m = counted(0, 0, -17, 29);
    let f = &mut m.functions[0];
    f.value_types.extend([WORD; 3]);
    f.blocks[0].term = jump(1, &[4, 1, 1]);
    f.blocks[1].insts[0] = bin(9, Lt, 7, 0);
    f.blocks[2].insts.splice(
        4..5,
        [
            bin(17, Shr, 8, 5),
            bin(18, BitXor, 17, 13),
            bin(19, BitOr, 18, 5),
            bin(14, WrappingAdd, 8, 19),
        ],
    );
    f.blocks[3] = block(3, vec![], ret(8));
    let ns = [i64::MIN, -7, 0, 1, 2, 3, 17, 100, 101];
    let opt = check(&m, &unary_args(&ns));
    assert_eq!(binops(&opt).iter().filter(|&&op| op == BitOr).count(), 3);
    for n in ns {
        let mut state = 29_i64;
        let mut acc = 0_i64;
        for i in 0..n {
            state = state.wrapping_mul(-17).wrapping_add(29);
            acc = acc.wrapping_add(((acc >> 1) ^ (state >> 1) ^ i) | 1);
        }
        assert_eq!(run(&opt, &[n]), scalar(acc));
    }
}

#[test]
fn runtime_bounds_cover_all_remainders_and_negative_limits() {
    let mut m = counted(-3, 0, -11, 9);
    m.functions[0].blocks[1].insts[0] = bin(9, Lt, 7, 0);
    let args = [
        i64::MIN,
        -4,
        -3,
        -2,
        -1,
        0,
        1,
        2,
        3,
        4,
        8,
        12,
        16,
        17,
        18,
        19,
        55,
    ];
    let opt = check(&m, &unary_args(&args));
    assert_eq!(
        binops(&opt).iter().filter(|&&op| op == WrappingMul).count(),
        5
    );
}

#[test]
fn non_affine_pairs_preserve_edges_and_dominated_values_at_both_limits() {
    let mut types = vec![WORD; 12];
    types[6] = IrType::Bool;
    let m = empty_module(vec![func(
        &[WORD, WORD],
        WORD,
        &[],
        vec![
            block(0, vec![constant(2, 1), constant(3, 0)], jump(1, &[0, 3])),
            param_block(
                1,
                &[(4, WORD), (5, WORD)],
                vec![bin(6, Lt, 4, 1)],
                branch(6, 2, &[5], 3, &[4]),
            ),
            param_block(
                2,
                &[(7, WORD)],
                vec![bin(8, WrappingAdd, 7, 4), bin(9, Add, 4, 2)],
                jump(1, &[9, 8]),
            ),
            param_block(3, &[(10, WORD)], vec![], branch(6, 4, &[], 5, &[])),
            block(4, vec![], ret(2)),
            block(5, vec![bin(11, BitXor, 5, 10)], ret(11)),
        ],
        types,
    )]);
    let ranges = [
        (0, -1),
        (0, 0),
        (0, 1),
        (0, 2),
        (0, 3),
        (-8, 9),
        (149_999_900, 150_000_001),
        (i64::MAX, i64::MIN),
        (i64::MIN, i64::MIN),
        (i64::MIN, i64::MIN + 1),
        (i64::MIN, i64::MIN + 3),
        (i64::MAX - 3, i64::MAX),
        (i64::MAX - 2, i64::MAX),
        (i64::MAX - 1, i64::MAX),
        (i64::MAX, i64::MAX),
    ];
    let args: Vec<_> = ranges
        .iter()
        .map(|&(start, end)| vec![start, end])
        .collect();
    let mut paired = m.clone();
    let f = &mut paired.functions[0];
    assert!(super::run(f, &word_ir::cfg::ControlFlow::new(f)));
    verify_module(&paired).unwrap();
    let opt = check(&m, &args);
    assert!(binops(&opt).contains(&Max));
    for (start, end) in ranges {
        let sum = (start..end).fold(0_i64, i64::wrapping_add);
        assert_eq!(run(&paired, &[start, end]), scalar(sum ^ start.max(end)));
        assert_eq!(run(&opt, &[start, end]), scalar(sum ^ start.max(end)));
    }
}

#[test]
fn constant_distances_cover_the_full_signed_domain() {
    for (start, end, needs_tail) in [
        (i64::MIN, 0, false),
        (i64::MIN, i64::MAX, true),
        (0, 65, true),
    ] {
        let mut m = counted(start, end, 7, -3);
        let f = &mut m.functions[0];
        let cfg = word_ir::cfg::ControlFlow::new(f);
        assert!(super::run(f, &cfg));
        verify_module(&m).unwrap();
        assert_eq!(binops(&m).contains(&Max), needs_tail);
        if end == 65 {
            let original = counted(start, end, 7, -3);
            let opt = check(&original, &unary_args(&EDGES));
            assert_eq!(run(&opt, &[2]), run(&m, &[2]));
        }
    }
}

#[test]
fn inner_loop_recomputes_its_bound_for_each_outer_iteration() {
    let mut types = vec![WORD; 13];
    types[6] = IrType::Bool;
    types[9] = IrType::Bool;
    let m = empty_module(vec![func(
        &[WORD],
        WORD,
        &[],
        vec![
            block(0, vec![constant(1, 0), constant(2, 1)], jump(1, &[1, 1])),
            param_block(
                1,
                &[(4, WORD), (5, WORD)],
                vec![bin(6, Lt, 4, 0)],
                branch(6, 2, &[1, 5], 5, &[]),
            ),
            param_block(
                2,
                &[(7, WORD), (8, WORD)],
                vec![bin(9, Lt, 7, 4)],
                branch(9, 3, &[], 4, &[]),
            ),
            block(
                3,
                vec![bin(10, WrappingAdd, 8, 2), bin(11, WrappingAdd, 7, 2)],
                jump(2, &[11, 10]),
            ),
            block(4, vec![bin(12, Add, 4, 2)], jump(1, &[12, 8])),
            block(5, vec![], ret(5)),
        ],
        types,
    )]);
    let opt = check(&m, &unary_args(&[-1, 0, 1, 2, 3, 17]));
    assert!(binops(&opt).contains(&Max));
    assert_eq!(run(&opt, &[17]), scalar(136));
}

#[test]
fn refuses_large_bodies() {
    let mut m = counted(0, 64, 7, -3);
    let f = &mut m.functions[0];
    let mut acc = 14;
    while f.blocks[2].insts.len() <= super::MAX_BODY {
        let dst = f.value_types.len() as u32;
        f.value_types.push(WORD);
        f.blocks[2].insts.push(bin(dst, BitXor, acc, 11));
        acc = dst;
    }
    f.blocks[2].term = jump(1, &[11, 15, acc]);
    unchanged(m);
}

#[test]
fn checked_arithmetic_executes_in_order_in_each_lane_and_tail() {
    for end in [12, 13, 32, 33, 34, 35] {
        let mut m = counted(0, end, 3, -1);
        let f = &mut m.functions[0];
        f.blocks[2].insts[2] = bin(12, Add, 8, 5);
        f.blocks[2].term = jump(1, &[11, 15, 12]);
        let mut inputs = vec![i64::MIN, -1, 0, i64::MAX - end];
        inputs.extend((0..end).map(|i| i64::MAX - i));
        let optimized = check(&m, &unary_args(&inputs));
        let lanes = if end < 32 { 2 } else { 4 };
        assert_eq!(
            count(&optimized, |inst| matches!(
                inst,
                Inst::BinOp { op: Add, .. }
            )),
            lanes
                + if (end as usize).is_multiple_of(lanes) {
                    0
                } else {
                    2
                }
        );
        assert!(run(&optimized, &[i64::MAX - end]).is_ok());
        assert!(run(&optimized, &[i64::MAX - end + 1]).is_err());
    }
}

#[test]
fn schedules_only_complete_contiguous_updates_before_unrolling() {
    use word_ir::{
        simd::{schedules, Schedule},
        IrType::{Bool, Ptr, F64},
        MemWidth,
    };
    let mut m = empty_module(vec![func(
        &[Ptr, Ptr, WORD],
        WORD,
        &[],
        vec![
            block(
                0,
                vec![constant(3, 0), constant(4, 1), constant(5, 8)],
                jump(1, &[3]),
            ),
            param_block(
                1,
                &[(6, WORD)],
                vec![bin(7, Lt, 6, 2)],
                branch(7, 2, &[], 3, &[]),
            ),
            block(
                2,
                vec![
                    bin(8, Mul, 6, 5),
                    bin(9, Add, 0, 8),
                    load_at(10, 9, 0, MemWidth::F64),
                    bin(11, Add, 1, 8),
                    load_at(12, 11, 0, MemWidth::F64),
                    bin(13, FSub, 10, 12),
                    store_at(9, 0, 13, MemWidth::F64),
                    bin(14, Add, 6, 4),
                ],
                jump(1, &[14]),
            ),
            block(3, vec![], ret(6)),
        ],
        vec![
            Ptr, Ptr, WORD, WORD, WORD, WORD, WORD, Bool, WORD, Ptr, F64, Ptr, F64, F64, WORD,
        ],
    )]);
    verify_module(&m).unwrap();
    let f = &mut m.functions[0];
    assert!(!super::run(f, &word_ir::cfg::ControlFlow::new(f)));
    assert!(matches!(schedules(f)[1], Some(Schedule::Update(_))));
    for (pos, inst) in [
        (0, bin(8, Mul, 6, 4)),
        (3, bin(11, Add, 6, 8)),
        (4, load_at(12, 11, 8, MemWidth::F64)),
        (6, store_at(11, 0, 13, MemWidth::F64)),
        (7, bin(14, Add, 6, 5)),
    ] {
        let mut changed = f.clone();
        changed.blocks[2].insts[pos] = inst;
        assert!(schedules(&changed)[1].is_none());
    }
    f.blocks[2]
        .insts
        .insert(5, store_at(11, 0, 10, MemWidth::F64));
    assert!(schedules(f)[1].is_none());
}
