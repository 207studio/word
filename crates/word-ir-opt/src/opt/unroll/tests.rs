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
            .filter(|i| matches!(i, Inst::BinOp { op: WrappingMul, .. }))
            .collect::<Vec<_>>();
        assert_eq!(products.len(), 2);
        assert!(products.iter().all(|i| i.uses().contains(&ValueId(6))));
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
    for v in [6, 17] {
        assert_eq!(
            count(&opt, |i| matches!(i, Inst::BinOp { op: WrappingMul, lhs, .. } if lhs.0 == v)),
            2
        );
    }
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
        if ty == IrType::I32 {
            unchanged(m);
        } else {
            let opt = check(&m, &unary_args(&EDGES));
            assert!(run(&opt, &[-1]).is_ok());
            assert!(insts(&opt).iter().any(|i| matches!(
                i,
                Inst::ConstInt { val: 529, ty: t, .. } if *t == ty
            )));
        }
    }
}

fn unchanged(mut m: IrModule) {
    verify_module(&m).unwrap();
    let f = &mut m.functions[0];
    let cfg = word_ir::cfg::ControlFlow::new(f);
    assert!(!super::run(f, &cfg));
}

#[test]
fn refuses_short_odd_unknown_and_overflowing_trip_counts() {
    for (start, end) in [(4, 4), (4, -2), (0, 8), (0, 65), (i64::MIN, 0)] {
        unchanged(counted(start, end, 7, -3));
    }
    let mut m = counted(0, 64, 7, -3);
    m.functions[0].blocks[1].insts[0] = bin(9, Lt, 7, 0);
    unchanged(m);
}

#[test]
fn refuses_traps_effects_and_non_affine_updates() {
    for inst in [
        bin(12, Add, 11, 8),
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
            count(&opt, |i| matches!(i, Inst::BinOp { op: WrappingMul, .. })),
            1
        );
        unchanged(m);
    }
    let mut m = counted(0, 64, 7, -3);
    m.functions[0].blocks[2].insts[0] = bin(10, WrappingMul, 6, 8);
    unchanged(m);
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
