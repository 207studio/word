use word_ir::{Inst, IrBinOp::*, IrModule, IrType, MemWidth};

use crate::testkit::*;

const PTR: IrType = IrType::Ptr;

fn loop_with(body: Vec<Inst>, header: Vec<Inst>, result: u32) -> IrModule {
    let [size, alloc] = alloc_word(2, 3);
    let mut header = header;
    header.push(bin(7, Lt, 5, 0));
    let mut body = body;
    body.extend([constant(8, 1), bin(9, Add, 5, 8)]);
    let mut types = vec![WORD; 15];
    types[3] = PTR;
    types[7] = IrType::Bool;
    types[13] = PTR;
    empty_module(vec![func(
        &[WORD, WORD],
        WORD,
        &[],
        vec![
            block(
                0,
                vec![size, alloc, store(3, 1), constant(4, 0)],
                jump(1, &[4, 4]),
            ),
            param_block(
                1,
                &[(5, WORD), (6, WORD)],
                header,
                branch(7, 2, &[], 3, &[]),
            ),
            block(2, body, jump(1, &[9, result])),
            block(3, vec![], ret(6)),
        ],
        types,
    )])
}

fn load_blocks(m: &IrModule) -> Vec<usize> {
    m.functions[0]
        .blocks
        .iter()
        .enumerate()
        .filter(|(_, b)| b.insts.iter().any(|i| matches!(i, Inst::Load { .. })))
        .map(|(b, _)| b)
        .collect()
}

#[test]
fn invariant_expression_chain_moves_while_the_induction_update_stays() {
    let m = loop_with(
        vec![
            constant(10, 15),
            bin(11, BitAnd, 1, 10),
            bin(12, WrappingAdd, 5, 11),
        ],
        vec![],
        12,
    );
    let opt = check(&m, &binary_args(&[0, 1, 4], &EDGES));
    let blocks = &opt.functions[0].blocks;
    assert!(blocks[0].insts.contains(&bin(11, BitAnd, 1, 10)));
    let index = blocks[1].params[0].0;
    assert!(blocks[2].insts.iter().any(|inst| matches!(
        inst, Inst::BinOp { op: WrappingAdd, lhs, .. } if *lhs == index
    )));
    assert_eq!(
        count(&opt, |inst| matches!(inst, Inst::BinOp { op: BitAnd, .. })),
        1
    );
}

#[test]
fn a_guaranteed_header_load_moves_to_the_only_preheader() {
    let m = loop_with(vec![], vec![load(10, 3)], 10);
    let opt = check(&m, &binary_args(&[0, 1, 4], &EDGES));
    assert_eq!(load_blocks(&opt), vec![0]);
    assert_eq!(loads(&opt), 1);
}

#[test]
fn only_exports_with_memory_access_can_invalidate_invariant_loads() {
    for (body, expected) in [
        (vec![cast(1, 0, WORD, WORD)], vec![0]),
        (vec![load(1, 0)], vec![1]),
    ] {
        let mut m = loop_with(vec![], vec![load(10, 3)], 10);
        let mut export = func(
            &[WORD],
            WORD,
            &[],
            vec![block(0, body, ret(1))],
            vec![WORD, WORD],
        );
        export.is_extern_c = true;
        export.export_name = Some("external".into());
        m.functions.push(named(export, 1, "external"));
        let opt = check(&empty_module(m.functions), &binary_args(&[0, 1, 4], &EDGES));
        assert_eq!(load_blocks(&opt), expected);
    }
}

#[test]
fn a_private_slice_length_is_hoisted_and_forwarded_without_promoting_the_aggregate() {
    let mut m = loop_with(
        vec![slot_addr(13), load_at(10, 13, 8, MemWidth::I64)],
        vec![],
        10,
    );
    let f = &mut m.functions[0];
    f.slots = word_slot();
    f.slots[0].size = 16;
    f.value_types[14] = PTR;
    f.blocks[0]
        .insts
        .extend([slot_addr(14), store_at(14, 8, 1, MemWidth::I64)]);
    let opt = check(&m, &binary_args(&[0, 1, 4], &EDGES));
    assert!(opt.functions[0].slots.is_empty());
    assert_eq!((loads(&opt), stores(&opt)), (0, 1));
}

#[test]
fn a_body_division_is_never_speculated_on_a_zero_trip_loop() {
    let m = loop_with(vec![bin(10, Div, 0, 1)], vec![], 10);
    let opt = check(&m, &binary_args(&[0, 1, 4], &[0, 1, -1]));
    assert!(opt.functions[0].blocks[2]
        .insts
        .contains(&bin(10, Div, 0, 1)));
    assert!(run(&opt, &[0, 0]).is_ok());
    assert!(run(&opt, &[1, 0]).is_err());
}

#[test]
fn a_conditional_null_load_stays_in_the_loop_body() {
    let m = loop_with(vec![typed_const(13, 0, PTR), load(10, 13)], vec![], 10);
    let opt = check(&m, &binary_args(&[0, 1], &[0, 1]));
    assert_eq!(load_blocks(&opt), vec![2]);
    assert!(run(&opt, &[0, 0]).is_ok());
    assert!(run(&opt, &[1, 0]).is_err());
}

#[test]
fn a_faulting_header_load_never_overtakes_a_division() {
    let m = loop_with(
        vec![],
        vec![bin(11, Div, 0, 1), typed_const(13, 0, PTR), load(10, 13)],
        10,
    );
    let opt = check(&m, &binary_args(&[0, 1], &[0, 1]));
    assert_eq!(load_blocks(&opt), vec![1]);
    assert!(run(&opt, &[0, 0]).unwrap_err().contains("division by zero"));
}

#[test]
fn a_write_through_an_alias_blocks_header_load_motion() {
    let m = loop_with(
        vec![cast(13, 3, PTR, PTR), store(13, 5)],
        vec![load(10, 3)],
        10,
    );
    let opt = check(&m, &binary_args(&[0, 1, 4], &EDGES));
    assert_eq!(load_blocks(&opt), vec![1]);
    assert_eq!(
        run(&opt, &[4, 7]).unwrap().0,
        word_ir_interp::InterpVal::Scalar(2)
    );
}

#[test]
fn a_call_with_the_heap_pointer_prevents_load_motion() {
    let mut m = loop_with(vec![call(11, 1, &[3, 5])], vec![load(10, 3)], 10);
    let mut writer = func(
        &[PTR, WORD],
        WORD,
        &[],
        vec![block(0, vec![store(0, 1)], ret(1))],
        vec![PTR, WORD],
    );
    writer.is_extern_c = true;
    writer.export_name = Some("write_value".into());
    m.functions.push(named(writer, 1, "write_value"));
    let m = empty_module(m.functions);
    let opt = check(&m, &binary_args(&[0, 1, 4], &EDGES));
    assert_eq!(load_blocks(&opt), vec![1]);
    assert_eq!(count(&opt, |i| matches!(i, Inst::Call { .. })), 1);
}

#[test]
fn conditional_stack_fields_coalesce_in_a_read_only_loop() {
    let mut m = loop_with(
        vec![
            load_at(10, 13, 8, MemWidth::I64),
            load_at(11, 13, 8, MemWidth::I64),
            bin(12, WrappingAdd, 10, 11),
        ],
        vec![],
        12,
    );
    let f = &mut m.functions[0];
    f.slots = word_slot();
    f.slots[0].size = 16;
    f.blocks[0].insts.extend([
        slot_addr(13),
        store_at(13, 8, 1, MemWidth::I64),
        store(3, 13),
    ]);
    let opt = check(&m, &binary_args(&[0, 1, 3], &EDGES));
    assert_eq!(loads(&opt), 1);
    assert_eq!(load_blocks(&opt), vec![0]);
}

#[test]
fn a_write_between_equivalent_loads_kills_the_cached_value() {
    let m = loop_with(
        vec![
            load(10, 3),
            cast(13, 3, PTR, PTR),
            store(13, 5),
            load(11, 3),
            bin(12, WrappingSub, 10, 11),
        ],
        vec![],
        12,
    );
    let opt = check(&m, &binary_args(&[0, 1, 3], &EDGES));
    assert_eq!(loads(&opt), 2);
    assert_eq!(load_blocks(&opt), vec![2]);
}

#[test]
fn invariant_fields_can_move_past_disjoint_writes_only() {
    for (offset, expected) in [(0, 0), (4, 2), (8, 2)] {
        let mut m = loop_with(
            vec![
                slot_addr(13),
                load_at(10, 13, 8, MemWidth::I64),
                store_at(13, offset, 5, MemWidth::I64),
            ],
            vec![],
            10,
        );
        let f = &mut m.functions[0];
        f.slots = word_slot();
        f.slots[0].size = 16;
        f.value_types[14] = PTR;
        f.blocks[0].insts.extend([
            slot_addr(14),
            store_at(14, 8, 1, MemWidth::I64),
            store(3, 14),
        ]);
        let opt = check(&m, &binary_args(&[0, 1, 2, 9], &EDGES));
        assert_eq!(load_blocks(&opt), vec![expected]);
    }
}

#[test]
fn induction_products_become_incremental_without_losing_checked_overflow() {
    for (op, scale) in [
        (WrappingMul, -13),
        (WrappingMul, i64::MAX),
        (Mul, 17),
        (Mul, i64::MAX),
    ] {
        let mut m = loop_with(
            vec![
                constant(10, scale),
                bin(11, op, 5, 10),
                bin(12, WrappingAdd, 6, 11),
            ],
            vec![],
            12,
        );
        let f = &mut m.functions[0];
        f.blocks[0].insts.push(constant(14, 37));
        f.blocks[1].insts[0] = bin(7, Lt, 5, 14);
        let opt = check(&m, &[vec![0, 1]]);
        let checked_overflow = op == Mul && scale == i64::MAX;
        assert_eq!(run(&opt, &[0, 1]).is_err(), checked_overflow);
        assert_eq!(
            binops(&opt).iter().any(|&o| matches!(o, Mul | WrappingMul)),
            checked_overflow
        );
    }
}

#[test]
fn contiguous_plans_leave_ir_scalar_and_reject_irregular_or_trapping_loops() {
    use word_ir::{
        simd::{plans, Element, Kernel, Reduction},
        StrId, ValueId,
    };
    let mut types = vec![WORD; 13];
    types[1] = PTR;
    types[7] = IrType::Bool;
    types[9] = PTR;
    let mut m = empty_module(vec![func(
        &[WORD],
        WORD,
        &[],
        vec![
            block(
                0,
                vec![
                    Inst::StrPtr {
                        dst: ValueId(1),
                        str_id: StrId(0),
                    },
                    constant(2, 0),
                    constant(3, 1),
                    constant(4, 8),
                ],
                jump(1, &[2, 2]),
            ),
            param_block(
                1,
                &[(5, WORD), (6, WORD)],
                vec![bin(7, Lt, 5, 0)],
                branch(7, 2, &[], 3, &[]),
            ),
            block(
                2,
                vec![
                    bin(8, Mul, 5, 4),
                    bin(9, Add, 1, 8),
                    load(10, 9),
                    bin(11, WrappingAdd, 6, 10),
                    bin(12, Add, 5, 3),
                ],
                jump(1, &[12, 11]),
            ),
            block(3, vec![], ret(6)),
        ],
        types,
    )]);
    m.strings
        .push(String::from_utf8((0i64..70).flat_map(i64::to_le_bytes).collect()).unwrap());
    let opt = check(&m, &unary_args(&[-1, 0, 1, 2, 3, 15, 16, 17, 33, 69, 70]));
    assert_eq!(run(&opt, &[70]), scalar(2415));
    let plan = plans(&opt.functions[0])[1].unwrap();
    assert_eq!(plan.element, Element::Long);
    assert!(matches!(
        plan.kernel,
        Kernel::Reduce {
            kind: Reduction::Sum,
            ..
        }
    ));
    assert_eq!(loads(&opt), 1);
    for (pos, inst) in [
        (0, bin(8, Mul, 5, 3)),
        (1, bin(9, Add, 6, 8)),
        (2, load_at(10, 9, 1, MemWidth::I64)),
        (3, bin(11, Add, 6, 10)),
        (4, bin(12, Add, 5, 4)),
    ] {
        let mut f = m.functions[0].clone();
        f.blocks[2].insts[pos] = inst;
        assert!(plans(&f).iter().all(Option::is_none));
    }
}
