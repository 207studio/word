use word_ir::{
    FuncId, Inst, IntrinsicKind, IrBinOp::*, IrFunc, IrModule, IrParam, IrRetTy, IrType,
    Terminator, ValueId,
};

use crate::testkit::*;

const PTR: IrType = IrType::Ptr;

fn calls(m: &IrModule) -> usize {
    count(m, |i| matches!(i, Inst::Call { .. }))
}

fn unary_caller() -> IrFunc {
    func(
        &[WORD],
        WORD,
        &[],
        vec![block(0, vec![call(1, 1, &[0])], ret(1))],
        vec![WORD; 2],
    )
}

fn unary_module(f: IrFunc) -> IrModule {
    empty_module(vec![unary_caller(), named(f, 1, "helper")])
}

fn print(v: u32, dst: u32) -> Inst {
    intrinsic(IntrinsicKind::IoPrintI64, Some(dst), &[v])
}

#[test]
fn multi_return_continuation_preserves_effects_and_old_successor_arguments() {
    let caller = func(
        &[WORD, WORD],
        WORD,
        &[],
        vec![
            block(
                0,
                vec![print(0, 2), call(3, 1, &[0, 1]), print(3, 4)],
                branch(1, 1, &[3, 0], 1, &[0, 3]),
            ),
            param_block(
                1,
                &[(5, WORD), (6, WORD)],
                vec![bin(7, WrappingSub, 5, 6)],
                ret(7),
            ),
        ],
        vec![WORD; 8],
    );
    let choose = func(
        &[WORD, WORD],
        WORD,
        &[],
        vec![
            block(0, vec![], branch(0, 1, &[], 2, &[])),
            block(1, vec![print(1, 2)], ret(1)),
            block(2, vec![constant(3, 12), print(3, 4)], ret(3)),
        ],
        vec![WORD; 5],
    );
    let m = empty_module(vec![caller, named(choose, 1, "choose")]);
    let opt = check(&m, &binary_args(&EDGES, &[0, 1, 2]));
    assert_eq!(calls(&opt), 0);
    assert_eq!(count(&opt, |i| matches!(i, Inst::Intrinsic { .. })), 4);
    assert_eq!(
        opt.functions[0]
            .blocks
            .iter()
            .map(|b| b.params.len())
            .sum::<usize>(),
        3
    );
    assert_eq!(opt.functions.len(), 2);
    assert_eq!(opt.fn_index, m.fn_index);
}

#[test]
fn constant_helper_becomes_a_leaf_in_both_exported_functions() {
    let caller = func(
        &[],
        WORD,
        &[],
        vec![block(0, vec![call(0, 1, &[])], ret(0))],
        vec![WORD],
    );
    let answer = func(
        &[],
        WORD,
        &[],
        vec![block(0, vec![constant(0, 42)], ret(0))],
        vec![WORD],
    );
    let opt = check(
        &empty_module(vec![caller, named(answer, 1, "answer")]),
        &[vec![]],
    );
    assert_eq!(calls(&opt), 0);
    assert_eq!(opt.functions.len(), 2);
    assert!(opt
        .functions
        .iter()
        .all(|f| f.leaf_const_ret == Some(42) && f.is_pub));
}

fn aggregate(f: &mut IrFunc) {
    f.params[0] = IrParam::AggPtr {
        name: "xs".into(),
        ptr: ValueId(0),
        size: 24,
    };
}

#[test]
fn public_vec_and_rawbuf_getters_inline_transitively_after_local_cleanup() {
    let caller = func(
        &[WORD],
        WORD,
        &[24],
        vec![block(
            0,
            vec![slot_addr(1), store(1, 0), call(2, 1, &[1, 0])],
            ret(2),
        )],
        vec![WORD, PTR, WORD],
    );
    let mut wrapper = func(
        &[PTR, WORD],
        WORD,
        &[],
        vec![block(0, vec![call(2, 2, &[0, 1])], ret(2))],
        vec![PTR, WORD, WORD],
    );
    aggregate(&mut wrapper);
    let mut body = vec![slot_addr(2)];
    for _ in 0..45 {
        body.push(store(2, 1));
    }
    body.extend([load(3, 2), load(4, 0), bin(5, WrappingAdd, 4, 3)]);
    let mut getter = func(
        &[PTR, WORD],
        WORD,
        &[8],
        vec![block(0, body, ret(5))],
        vec![PTR, WORD, PTR, WORD, WORD, WORD],
    );
    aggregate(&mut getter);
    let m = empty_module(vec![
        caller,
        named(wrapper, 1, "vec_get"),
        named(getter, 2, "rawbuf_get"),
    ]);
    let opt = check(&m, &unary_args(&EDGES));
    assert_eq!((calls(&opt), loads(&opt), stores(&opt)), (0, 0, 0));
    assert_eq!(binops(&opt), vec![WrappingAdd]);
    assert_eq!(opt.functions.len(), 3);
    assert!(opt.functions.iter().all(|f| f.is_pub && f.slots.is_empty()));
}

#[test]
fn unit_setter_updates_an_aggregate_before_the_following_read() {
    let caller = func(
        &[WORD],
        WORD,
        &[24],
        vec![block(
            0,
            vec![
                slot_addr(1),
                Inst::Call {
                    dst: None,
                    dst_len: None,
                    callee: FuncId(1),
                    args: vec![ValueId(1), ValueId(0)],
                    sret: None,
                },
                load(2, 1),
            ],
            ret(2),
        )],
        vec![WORD, PTR, WORD],
    );
    let mut setter = func(
        &[PTR, WORD],
        WORD,
        &[],
        vec![block(
            0,
            vec![store(0, 1), print(1, 2)],
            Terminator::Return {
                val: None,
                len: None,
            },
        )],
        vec![PTR, WORD, WORD],
    );
    setter.ret_ty = IrRetTy::Unit;
    aggregate(&mut setter);
    let opt = check(
        &empty_module(vec![caller, named(setter, 1, "vec_set")]),
        &unary_args(&EDGES),
    );
    assert_eq!(calls(&opt), 0);
    assert_eq!((loads(&opt), stores(&opt)), (1, 1));
    assert_eq!(count(&opt, |i| matches!(i, Inst::Intrinsic { .. })), 1);
}

#[test]
fn slice_argument_and_result_both_keep_pointer_and_length() {
    let mut split = call(2, 1, &[0, 1]);
    if let Inst::Call { dst_len, .. } = &mut split {
        *dst_len = Some(ValueId(3));
    }
    let caller = func(
        &[PTR, WORD],
        WORD,
        &[],
        vec![block(
            0,
            vec![split, cast(4, 2, PTR, WORD), bin(5, BitXor, 4, 3)],
            ret(5),
        )],
        vec![PTR, WORD, PTR, WORD, WORD, WORD],
    );
    let callee = make_func(
        vec![IrParam::Slice {
            name: "s".into(),
            ptr: ValueId(0),
            len: ValueId(1),
        }],
        IrRetTy::Slice,
        vec![],
        vec![block(
            0,
            vec![],
            Terminator::Return {
                val: Some(ValueId(0)),
                len: Some(ValueId(1)),
            },
        )],
        vec![PTR, WORD],
    );
    let opt = check(
        &empty_module(vec![caller, named(callee, 1, "slice")]),
        &binary_args(&EDGES, &[2, 4]),
    );
    assert_eq!(calls(&opt), 0);
    assert_eq!(binops(&opt), vec![BitXor]);
}

fn recursive(target: u32) -> IrFunc {
    func(
        &[WORD],
        WORD,
        &[],
        vec![
            block(0, vec![], branch(0, 1, &[], 2, &[])),
            block(
                1,
                vec![constant(1, 1), bin(2, Sub, 0, 1), call(3, target, &[2])],
                ret(3),
            ),
            block(2, vec![], ret(0)),
        ],
        vec![WORD; 4],
    )
}

#[test]
fn direct_recursion_stays_out_of_the_caller() {
    let opt = check(&unary_module(recursive(1)), &unary_args(&[0, 1, 9]));
    assert_eq!(calls(&opt), 1);
    assert_eq!(opt.functions[1].blocks.len(), 3);
}

#[test]
fn mutual_recursion_keeps_the_whole_component() {
    let m = empty_module(vec![
        unary_caller(),
        named(recursive(2), 1, "even"),
        named(recursive(1), 2, "odd"),
    ]);
    let opt = check(&m, &unary_args(&[0, 1, 10]));
    for f in &opt.functions {
        assert_eq!(
            f.blocks
                .iter()
                .flat_map(|b| &b.insts)
                .filter(|i| matches!(i, Inst::Call { .. }))
                .count(),
            1
        );
    }
}

#[test]
fn c_export_keeps_its_call_boundary() {
    let mut callee = func(
        &[WORD],
        WORD,
        &[],
        vec![block(0, vec![], ret(0))],
        vec![WORD],
    );
    callee.is_extern_c = true;
    callee.export_name = Some("helper".into());
    let opt = check(&unary_module(callee), &unary_args(&EDGES));
    assert_eq!(calls(&opt), 1);
    assert_eq!(opt.functions[1].export_name.as_deref(), Some("helper"));
}

#[test]
fn register_compatible_but_different_argument_type_is_rejected() {
    let callee = func(
        &[IrType::U64],
        WORD,
        &[],
        vec![block(0, vec![cast(1, 0, IrType::U64, WORD)], ret(1))],
        vec![IrType::U64, WORD],
    );
    let opt = check(&unary_module(callee), &unary_args(&EDGES));
    assert_eq!(calls(&opt), 1);
}

#[test]
fn sret_writes_directly_into_the_callers_storage() {
    let callee = make_func(
        vec![],
        IrRetTy::SRet(8),
        vec![],
        vec![block(
            0,
            vec![
                Inst::SRetAddr { dst: ValueId(0) },
                constant(1, 17),
                store(0, 1),
            ],
            Terminator::Return {
                val: None,
                len: None,
            },
        )],
        vec![PTR, WORD],
    );
    let caller = func(
        &[],
        WORD,
        &[8],
        vec![block(
            0,
            vec![
                slot_addr(0),
                Inst::Call {
                    dst: None,
                    dst_len: None,
                    callee: FuncId(1),
                    args: vec![],
                    sret: Some(ValueId(0)),
                },
                load(1, 0),
            ],
            ret(1),
        )],
        vec![PTR, WORD],
    );
    let opt = check(
        &empty_module(vec![caller, named(callee, 1, "make")]),
        &[vec![]],
    );
    assert_eq!((calls(&opt), loads(&opt), stores(&opt)), (0, 0, 0));
    assert!(opt.functions[0].slots.is_empty());
    assert_eq!(run(&opt, &[]), scalar(17));
}

#[test]
fn returning_a_local_address_does_not_extend_its_lifetime() {
    let caller = func(
        &[],
        WORD,
        &[],
        vec![block(0, vec![call(0, 1, &[]), load(1, 0)], ret(1))],
        vec![PTR, WORD],
    );
    let callee = func(
        &[],
        PTR,
        &[8],
        vec![block(
            0,
            vec![slot_addr(0), constant(1, 5), store(0, 1)],
            ret(0),
        )],
        vec![PTR, WORD],
    );
    let opt = check(
        &empty_module(vec![caller, named(callee, 1, "escape")]),
        &[vec![]],
    );
    assert_eq!(calls(&opt), 1);
    assert!(run(&opt, &[]).is_err());
}

#[test]
fn two_inlined_frames_have_disjoint_remapped_slots() {
    let caller = func(
        &[WORD, WORD],
        WORD,
        &[],
        vec![block(
            0,
            vec![
                call(2, 1, &[0]),
                call(3, 1, &[1]),
                bin(4, WrappingSub, 2, 3),
            ],
            ret(4),
        )],
        vec![WORD; 5],
    );
    let callee = func(
        &[WORD],
        WORD,
        &[16],
        vec![block(
            0,
            vec![slot_addr(1), store(1, 0), print(0, 2), load(3, 1)],
            ret(3),
        )],
        vec![WORD, PTR, WORD, WORD],
    );
    let opt = check(
        &empty_module(vec![caller, named(callee, 1, "local")]),
        &binary_args(&EDGES, &[5, -2]),
    );
    assert_eq!(calls(&opt), 0);
    assert_eq!(opt.functions[0].slots.len(), 2);
    assert_eq!((loads(&opt), stores(&opt)), (2, 2));
}

#[test]
fn uninitialized_callee_slot_cannot_reuse_a_previous_invocation() {
    let helper = func(
        &[WORD],
        WORD,
        &[8],
        vec![
            block(0, vec![slot_addr(1)], branch(0, 1, &[], 2, &[])),
            block(1, vec![store(1, 0)], jump(2, &[])),
            block(2, vec![load(2, 1)], ret(2)),
        ],
        vec![WORD, PTR, WORD],
    );
    let opt = check(&unary_module(helper), &unary_args(&[0, 1]));
    assert_eq!(calls(&opt), 1);
}

#[test]
fn large_effectful_body_exceeds_the_instruction_limit() {
    let body = (1..=40).map(|v| print(0, v)).collect();
    let helper = func(
        &[WORD],
        WORD,
        &[],
        vec![block(0, body, ret(0))],
        vec![WORD; 41],
    );
    let opt = check(&unary_module(helper), &unary_args(&[1, -1]));
    assert_eq!(calls(&opt), 1);
}

#[test]
fn a_single_invocation_budgets_all_siblings_and_nested_expansions() {
    let caller = func(
        &[WORD],
        WORD,
        &[],
        vec![block(
            0,
            (1..=32).map(|v| call(v, 1, &[v - 1])).collect(),
            ret(32),
        )],
        vec![WORD; 33],
    );
    let wrapper = func(
        &[WORD],
        WORD,
        &[],
        vec![block(0, vec![call(1, 2, &[0])], ret(1))],
        vec![WORD; 2],
    );
    let leaf = func(
        &[WORD],
        WORD,
        &[128],
        vec![block(
            0,
            vec![slot_addr(1), store(1, 0), print(0, 2), load(3, 1)],
            ret(3),
        )],
        vec![WORD, PTR, WORD, WORD],
    );
    let m = empty_module(vec![
        caller,
        named(wrapper, 1, "wrap"),
        named(leaf, 2, "leaf"),
    ]);
    let mut opt = m.clone();
    optimize_and_verify(&mut opt);
    for value in EDGES {
        assert_eq!(run(&m, &[value]), run(&opt, &[value]));
    }
    assert_eq!(opt.functions[0].slots.len(), 7);
    assert_eq!(calls(&opt), 25);
    assert_eq!(loads(&opt), 7);
}

#[test]
fn inlined_loop_keeps_the_back_edge_and_the_trapping_exit() {
    let helper = func(
        &[WORD],
        WORD,
        &[8],
        vec![
            block(
                0,
                vec![constant(1, 0), slot_addr(2), store(2, 1), bin(3, Lt, 0, 1)],
                branch(3, 4, &[], 1, &[]),
            ),
            block(
                1,
                vec![load(4, 2), bin(5, Lt, 4, 0)],
                branch(5, 2, &[], 3, &[]),
            ),
            block(
                2,
                vec![print(4, 6), constant(7, 1), bin(8, Add, 4, 7), store(2, 8)],
                jump(1, &[]),
            ),
            block(3, vec![load(9, 2)], ret(9)),
            block(
                4,
                vec![intrinsic(IntrinsicKind::Trap, None, &[])],
                Terminator::Unreachable,
            ),
        ],
        vec![
            WORD,
            WORD,
            PTR,
            IrType::Bool,
            WORD,
            IrType::Bool,
            WORD,
            WORD,
            WORD,
            WORD,
        ],
    );
    let opt = check(&unary_module(helper), &unary_args(&[-1, 0, 1, 7]));
    assert_eq!((calls(&opt), loads(&opt), stores(&opt)), (0, 0, 0));
    assert_eq!(
        opt.functions[0]
            .blocks
            .iter()
            .filter(|b| !b.params.is_empty())
            .count(),
        1
    );
    assert!(run(&opt, &[-1]).unwrap_err().contains("rt.trap"));
}

#[test]
fn many_small_bodies_share_one_code_budget() {
    let caller = func(
        &[WORD],
        WORD,
        &[],
        vec![block(
            0,
            (1..=10).map(|v| call(v, 1, &[v - 1])).collect(),
            ret(10),
        )],
        vec![WORD; 11],
    );
    let helper = func(
        &[WORD],
        WORD,
        &[],
        vec![block(0, (1..=20).map(|v| print(0, v)).collect(), ret(0))],
        vec![WORD; 21],
    );
    let m = empty_module(vec![caller, named(helper, 1, "print_many")]);
    let mut opt = m.clone();
    optimize_and_verify(&mut opt);
    for value in [0, -1, 10] {
        assert_eq!(run(&m, &[value]), run(&opt, &[value]));
    }
    assert_eq!(calls(&opt), 3);
    assert_eq!(count(&opt, |i| matches!(i, Inst::Intrinsic { .. })), 140);
}

fn sret_call(callee: u32, out: u32, args: &[u32]) -> Inst {
    Inst::Call {
        dst: None,
        dst_len: None,
        callee: FuncId(callee),
        args: args.iter().copied().map(ValueId).collect(),
        sret: Some(ValueId(out)),
    }
}

fn finish() -> Terminator {
    Terminator::Return {
        val: None,
        len: None,
    }
}

fn option_match(zero: bool, forward: bool) -> IrModule {
    let mut none = vec![
        Inst::SRetAddr { dst: ValueId(1) },
        constant(2, 1),
        store(1, 2),
    ];
    if zero {
        none.extend([
            constant(3, 8),
            bin(4, Add, 1, 3),
            Inst::MemZero {
                dst: ValueId(4),
                size: 8,
            },
        ]);
    }
    let mut callee = func(
        &[WORD],
        WORD,
        &[],
        vec![
            block(0, vec![], branch(0, 1, &[], 2, &[])),
            block(
                1,
                vec![
                    Inst::SRetAddr { dst: ValueId(5) },
                    constant(6, 0),
                    store(5, 6),
                    constant(7, 8),
                    bin(8, Add, 5, 7),
                    constant(9, 64),
                    bin(10, Div, 9, 0),
                    store(8, 10),
                ],
                finish(),
            ),
            block(2, none, finish()),
        ],
        vec![WORD, PTR, WORD, WORD, PTR, PTR, WORD, WORD, PTR, WORD, WORD],
    );
    callee.ret_ty = IrRetTy::SRet(16);
    let caller = func(
        &[WORD],
        WORD,
        &[16],
        vec![
            block(
                0,
                vec![
                    slot_addr(1),
                    sret_call(1, 1, &[0]),
                    load(2, 1),
                    constant(3, 0),
                    bin(4, Eq, 2, 3),
                ],
                branch(4, 1, &[], 2, &[]),
            ),
            block(
                1,
                vec![constant(5, 8), bin(6, Add, 1, 5), load(7, 6)],
                ret(7),
            ),
            block(2, vec![], ret(2)),
        ],
        vec![WORD, PTR, WORD, WORD, IrType::Bool, WORD, PTR, WORD],
    );
    let mut functions = vec![caller];
    if forward {
        let mut wrapper = func(
            &[WORD],
            WORD,
            &[],
            vec![block(
                0,
                vec![Inst::SRetAddr { dst: ValueId(1) }, sret_call(2, 1, &[0])],
                finish(),
            )],
            vec![WORD, PTR],
        );
        wrapper.ret_ty = IrRetTy::SRet(16);
        functions.push(named(wrapper, 1, "forward"));
    }
    functions.push(named(callee, functions.len() as u32, "lookup"));
    empty_module(functions)
}

#[test]
fn forwarded_option_promotes_both_return_paths_without_speculating_division() {
    for zero in [false, true] {
        for forward in [false, true] {
            let m = option_match(zero, forward);
            let opt = check(&m, &unary_args(&EDGES));
            assert_eq!(run(&opt, &[0]), scalar(1));
            assert_eq!(run(&opt, &[-1]), scalar(-64));
            assert_eq!(
                (calls(&opt), loads(&opt), stores(&opt)),
                (0, 0, 0),
                "zero={zero} forward={forward}"
            );
            assert!(opt.functions[0].slots.is_empty());
            assert_eq!(
                count(&opt, |i| matches!(
                    i,
                    Inst::SRetAddr { .. } | Inst::MemZero { .. }
                )),
                0
            );
        }
    }
}

#[test]
fn an_unguarded_payload_read_cannot_take_a_dummy_value() {
    let mut m = option_match(false, false);
    m.functions[0].blocks[0].term = jump(1, &[]);
    let opt = check(&m, &unary_args(&EDGES));
    assert_eq!(run(&opt, &[0]), scalar(0));
    assert_eq!((loads(&opt), stores(&opt)), (1, 1));
}

#[test]
fn an_overlapping_byte_write_invalidates_the_returned_payload() {
    let mut m = option_match(true, false);
    m.functions[0].blocks[1]
        .insts
        .insert(2, store_at(1, 9, 0, word_ir::MemWidth::U8));
    let opt = check(&m, &unary_args(&EDGES));
    assert_eq!(run(&opt, &[1]), scalar(320));
    assert!(loads(&opt) > 0);
}

#[test]
fn an_sret_result_cannot_extend_the_lifetime_of_a_callee_slot() {
    let caller = func(
        &[],
        WORD,
        &[8],
        vec![block(
            0,
            vec![slot_addr(0), sret_call(1, 0, &[]), load(1, 0), load(2, 1)],
            ret(2),
        )],
        vec![PTR, PTR, WORD],
    );
    let mut callee = func(
        &[],
        WORD,
        &[8],
        vec![block(
            0,
            vec![
                Inst::SRetAddr { dst: ValueId(0) },
                slot_addr(1),
                store(0, 1),
            ],
            finish(),
        )],
        vec![PTR, PTR],
    );
    callee.ret_ty = IrRetTy::SRet(8);
    let m = empty_module(vec![caller, named(callee, 1, "escape")]);
    let opt = check(&m, &[vec![]]);
    assert_eq!(calls(&opt), 1);
    assert!(run(&opt, &[]).is_err());
}

#[test]
fn a_nested_private_result_is_consumed_before_reusing_the_frame() {
    let mut m = option_match(false, false);
    let mut lookup = m.functions.pop().unwrap();
    lookup.id = FuncId(2);
    let mut wrapper = m.functions.pop().unwrap();
    wrapper.blocks[0].insts[1] = sret_call(2, 1, &[0]);
    let m = empty_module(vec![unary_caller(), named(wrapper, 1, "unwrap"), lookup]);
    let opt = check(&m, &unary_args(&EDGES));
    assert_eq!((calls(&opt), loads(&opt), stores(&opt)), (0, 0, 0));
}

#[test]
fn hot_getter_chain_has_priority_over_cold_siblings() {
    let mut cold: Vec<_> = (1..=10).map(|v| call(v, 1, &[v - 1])).collect();
    cold.push(constant(11, 0));
    let mut types = vec![WORD; 19];
    types[14] = IrType::Bool;
    let caller = func(
        &[WORD],
        WORD,
        &[],
        vec![
            block(0, cold, jump(1, &[11, 11])),
            param_block(
                1,
                &[(12, WORD), (13, WORD)],
                vec![bin(14, Lt, 12, 10)],
                branch(14, 2, &[], 3, &[]),
            ),
            block(
                2,
                vec![
                    call(15, 2, &[12]),
                    bin(16, WrappingAdd, 13, 15),
                    constant(17, 1),
                    bin(18, Add, 12, 17),
                ],
                jump(1, &[18, 16]),
            ),
            block(3, vec![], ret(13)),
        ],
        types,
    );
    let cold = func(
        &[WORD],
        WORD,
        &[],
        vec![block(0, (1..=20).map(|v| print(0, v)).collect(), ret(0))],
        vec![WORD; 21],
    );
    let wrapper = func(
        &[WORD],
        WORD,
        &[],
        vec![block(0, vec![call(1, 3, &[0])], ret(1))],
        vec![WORD; 2],
    );
    let leaf = func(
        &[WORD],
        WORD,
        &[],
        vec![block(
            0,
            vec![constant(1, 5), bin(2, WrappingAdd, 0, 1)],
            ret(2),
        )],
        vec![WORD; 3],
    );
    let m = empty_module(vec![
        caller,
        named(cold, 1, "cold"),
        named(wrapper, 2, "get"),
        named(leaf, 3, "read"),
    ]);
    let mut opt = m.clone();
    optimize_and_verify(&mut opt);
    for n in [0, 1, 4] {
        assert_eq!(run(&m, &[n]), run(&opt, &[n]));
    }
    assert!(calls(&opt) > 0);
    assert_eq!(
        count(&opt, |i| matches!(
            i,
            Inst::Call {
                callee: FuncId(1),
                ..
            }
        )),
        calls(&opt)
    );
}

#[test]
fn inlined_pair_return_preserves_the_snapshot_across_an_aliased_write() {
    let caller = func(
        &[WORD],
        WORD,
        &[24],
        vec![block(
            0,
            vec![
                slot_addr(1),
                store(1, 0),
                constant(2, 7),
                store_at(1, 8, 2, word_ir::MemWidth::I64),
                sret_call(1, 1, &[1]),
                load(3, 1),
                load_at(4, 1, 8, word_ir::MemWidth::I64),
                bin(5, WrappingSub, 3, 4),
            ],
            ret(5),
        )],
        vec![WORD, PTR, WORD, WORD, WORD, WORD],
    );
    let mut callee = func(
        &[PTR],
        WORD,
        &[16],
        vec![block(
            0,
            vec![
                slot_addr(1),
                Inst::MemCopy {
                    dst: ValueId(1),
                    src: ValueId(0),
                    size: 16,
                },
                constant(2, 42),
                store(0, 2),
                Inst::SRetAddr { dst: ValueId(3) },
                Inst::MemCopy {
                    dst: ValueId(3),
                    src: ValueId(1),
                    size: 16,
                },
            ],
            finish(),
        )],
        vec![PTR, PTR, WORD, PTR],
    );
    aggregate(&mut callee);
    callee.ret_ty = IrRetTy::SRet(16);
    let m = empty_module(vec![caller, named(callee, 1, "snapshot")]);
    let opt = check(&m, &unary_args(&EDGES));
    assert_eq!(run(&opt, &[19]), scalar(12));
    assert_eq!((calls(&opt), loads(&opt), stores(&opt)), (0, 0, 0));
}

#[test]
fn an_aggregate_argument_aliasing_the_output_observes_the_first_write() {
    let caller = func(
        &[WORD],
        WORD,
        &[24],
        vec![block(
            0,
            vec![
                slot_addr(1),
                store(1, 0),
                sret_call(1, 1, &[1]),
                load_at(2, 1, 8, word_ir::MemWidth::I64),
            ],
            ret(2),
        )],
        vec![WORD, PTR, WORD],
    );
    let mut callee = func(
        &[PTR],
        WORD,
        &[],
        vec![block(
            0,
            vec![
                Inst::SRetAddr { dst: ValueId(1) },
                constant(2, 27),
                store(1, 2),
                load(3, 0),
                store_at(1, 8, 3, word_ir::MemWidth::I64),
            ],
            finish(),
        )],
        vec![PTR, PTR, WORD, WORD],
    );
    aggregate(&mut callee);
    callee.ret_ty = IrRetTy::SRet(24);
    let m = empty_module(vec![caller, named(callee, 1, "alias")]);
    let opt = check(&m, &unary_args(&EDGES));
    assert_eq!(calls(&opt), 0);
    assert_eq!(run(&opt, &[-1]), scalar(27));
}

#[test]
fn undersized_result_storage_keeps_the_faulting_call() {
    let mut m = option_match(true, false);
    m.functions[0].slots[0].size = 8;
    m.functions[0].blocks.truncate(1);
    m.functions[0].blocks[0].term = ret(2);
    let opt = check(&m, &unary_args(&EDGES));
    assert_eq!(calls(&opt), 1);
    assert!(run(&opt, &[1]).is_err());
}

#[test]
fn merged_result_addresses_keep_the_call_until_capacity_is_known() {
    let mut m = option_match(true, false);
    m.functions[0] = func(
        &[WORD],
        WORD,
        &[16, 8],
        vec![
            block(
                0,
                vec![addr_of(1, 0), addr_of(2, 1)],
                branch(0, 1, &[1], 1, &[2]),
            ),
            param_block(
                1,
                &[(3, PTR)],
                vec![sret_call(1, 3, &[0]), load(4, 3)],
                ret(4),
            ),
        ],
        vec![WORD, PTR, PTR, PTR, WORD],
    );
    let opt = check(&m, &unary_args(&EDGES));
    assert_eq!(calls(&opt), 1);
    assert_eq!(run(&opt, &[1]), scalar(0));
    assert!(run(&opt, &[0]).is_err());
}

#[test]
fn late_indexed_store_preserves_loop_inlining_and_prior_counter_promotion() {
    let caller = func(
        &[WORD, WORD],
        WORD,
        &[8, 8],
        vec![
            block(
                0,
                vec![slot_addr(2), constant(3, 0), store(2, 3)],
                jump(1, &[]),
            ),
            block(
                1,
                vec![load(4, 2), call(5, 1, &[4, 0])],
                branch(5, 2, &[], 3, &[]),
            ),
            block(2, vec![call(6, 2, &[4]), store(2, 6)], jump(1, &[])),
            block(
                3,
                vec![addr_of(7, 1), bin(8, Add, 7, 1), store(8, 0)],
                ret(4),
            ),
        ],
        vec![WORD, WORD, PTR, WORD, WORD, IrType::Bool, WORD, PTR, PTR],
    );
    let less = func(
        &[WORD, WORD],
        IrType::Bool,
        &[],
        vec![block(0, vec![bin(2, Lt, 0, 1)], ret(2))],
        vec![WORD, WORD, IrType::Bool],
    );
    let wrapper = func(
        &[WORD],
        WORD,
        &[],
        vec![block(0, vec![call(1, 3, &[0])], ret(1))],
        vec![WORD; 2],
    );
    let next = func(
        &[WORD],
        WORD,
        &[],
        vec![block(0, vec![constant(1, 1), bin(2, Add, 0, 1)], ret(2))],
        vec![WORD; 3],
    );
    let m = empty_module(vec![
        caller,
        named(less, 1, "less"),
        named(wrapper, 2, "step"),
        named(next, 3, "next"),
    ]);
    let opt = check(&m, &binary_args(&[0, 1, 5], &[0, -8, 8]));
    assert_eq!((calls(&opt), loads(&opt), stores(&opt)), (0, 0, 1));
    assert_eq!(opt.functions[0].slots.len(), 2);
}

fn trace(n: u32) -> IrFunc {
    func(
        &[WORD],
        WORD,
        &[],
        vec![block(0, (1..=n).map(|v| print(0, v)).collect(), ret(0))],
        vec![WORD; n as usize + 1],
    )
}

#[test]
fn outer_growth_does_not_strand_calls_in_a_busy_loop() {
    let mut setup: Vec<_> = (1..=6).map(|v| call(v, 3, &[v - 1])).collect();
    setup.push(call(7, 1, &[6]));
    let caller = func(
        &[WORD],
        WORD,
        &[],
        vec![block(0, setup, ret(7))],
        vec![WORD; 8],
    );
    let mut body: Vec<_> = (4..=10).map(|v| call(v, 2, &[v - 1])).collect();
    body.push(bin(11, Add, 10, 2));
    let mut types = vec![WORD; 13];
    types[12] = IrType::Bool;
    let worker = func(
        &[WORD],
        WORD,
        &[],
        vec![
            block(0, vec![constant(1, 0), constant(2, 1)], jump(1, &[1])),
            param_block(
                1,
                &[(3, WORD)],
                vec![bin(12, Lt, 3, 0)],
                branch(12, 2, &[], 3, &[]),
            ),
            block(2, body, jump(1, &[11])),
            block(3, vec![], ret(3)),
        ],
        types,
    );
    let mut step = named(trace(2), 2, "step");
    step.is_pub = false;
    let m = empty_module(vec![
        caller,
        named(worker, 1, "worker"),
        step,
        named(trace(20), 3, "setup"),
    ]);
    let mut opt = m.clone();
    optimize_and_verify(&mut opt);
    for n in [0, 1, 5] {
        assert_eq!(run(&m, &[n]), run(&opt, &[n]));
    }
    assert!(!opt.fn_index.contains_key("step"));
}

#[test]
fn tiny_comparisons_leave_the_full_loop_budget_for_larger_siblings() {
    let mut work: Vec<_> = (2..=9).map(|v| call(v, 1, &[v - 1])).collect();
    work.push(call(10, 2, &[9, 0]));
    let mut types = vec![WORD; 14];
    types[10] = IrType::Bool;
    let caller = func(
        &[WORD],
        WORD,
        &[],
        vec![
            block(0, vec![constant(11, 0)], jump(1, &[11])),
            param_block(1, &[(1, WORD)], work, branch(10, 2, &[], 3, &[])),
            block(
                2,
                vec![constant(12, 1), bin(13, Add, 1, 12)],
                jump(1, &[13]),
            ),
            block(3, vec![], ret(9)),
        ],
        types,
    );
    let large = func(
        &[WORD],
        WORD,
        &[],
        vec![block(0, (1..=18).map(|v| print(0, v)).collect(), ret(0))],
        vec![WORD; 19],
    );
    let less = func(
        &[WORD, WORD],
        IrType::Bool,
        &[],
        vec![block(0, vec![bin(2, Lt, 0, 1)], ret(2))],
        vec![WORD, WORD, IrType::Bool],
    );
    let m = empty_module(vec![
        caller,
        named(large, 1, "trace"),
        named(less, 2, "less"),
    ]);
    let mut opt = m.clone();
    optimize_and_verify(&mut opt);
    for n in [0, 1, 3] {
        assert_eq!(run(&m, &[n]), run(&opt, &[n]));
    }
    assert_eq!(calls(&opt), 0);
    assert_eq!(count(&opt, |i| matches!(i, Inst::Intrinsic { .. })), 144);
}

fn offset_chain(n: u32, delta: i64) -> IrModule {
    let caller = func(
        &[WORD],
        WORD,
        &[],
        vec![block(
            0,
            (1..=n).map(|v| call(v, 1, &[v - 1])).collect(),
            ret(n),
        )],
        vec![WORD; n as usize + 1],
    );
    let mut wrapper = unary_caller();
    wrapper.blocks[0].insts[0] = call(1, 2, &[0]);
    let leaf = func(
        &[WORD],
        WORD,
        &[],
        vec![block(
            0,
            vec![constant(1, delta), bin(2, WrappingAdd, 0, 1)],
            ret(2),
        )],
        vec![WORD; 3],
    );
    empty_module(vec![
        caller,
        named(wrapper, 1, "wrapper"),
        named(leaf, 2, "leaf"),
    ])
}

#[test]
fn tiny_leaf_chain_is_independent_of_caller_growth() {
    for n in [1, 257] {
        let opt = check(&offset_chain(n, 3), &unary_args(&EDGES));
        assert_eq!(calls(&opt), 0);
    }
}

#[test]
fn discarded_leaf_chain_preserves_its_live_prefix() {
    let mut module = offset_chain(2048, 3);
    module.functions[0].blocks[0].term = ret(2);
    optimize_and_verify(&mut module);
    assert_eq!(run(&module, &[11]), scalar(17));
    assert_eq!(calls(&module), 0);
    let mut prefix = offset_chain(2, 3);
    optimize_and_verify(&mut prefix);
    assert_eq!(count(&module, |_| true), count(&prefix, |_| true));
}

#[test]
fn recursive_members_expand_only_their_leaf_calls() {
    let mut even = recursive(2);
    even.blocks[1].insts[1] = call(2, 3, &[0, 1]);
    let step = func(
        &[WORD, WORD],
        WORD,
        &[],
        vec![block(0, vec![bin(2, Sub, 0, 1)], ret(2))],
        vec![WORD; 3],
    );
    let m = empty_module(vec![
        unary_caller(),
        named(even, 1, "even"),
        named(recursive(1), 2, "odd"),
        named(step, 3, "step"),
    ]);
    let opt = check(&m, &unary_args(&[0, 1, 12]));
    for (f, target) in opt.functions.iter().zip([1, 2, 1]) {
        let edges: Vec<_> = f
            .blocks
            .iter()
            .flat_map(|b| &b.insts)
            .filter_map(|inst| match inst {
                Inst::Call { callee, .. } => Some(*callee),
                _ => None,
            })
            .collect();
        assert_eq!(edges, [FuncId(target)]);
    }
}

#[test]
fn cached_leaf_changes_reach_transitive_callers() {
    use std::collections::{hash_map::DefaultHasher, BTreeMap};
    use std::hash::{Hash, Hasher};
    use word_ir::reloc::{FragmentCache, OriginTable};

    #[derive(Default)]
    struct Cache(BTreeMap<String, Vec<u8>>);

    impl FragmentCache for Cache {
        fn digest(&self, domain: &str, fields: &[&[u8]]) -> String {
            let mut h = DefaultHasher::new();
            (domain, fields).hash(&mut h);
            format!("{:064x}", h.finish())
        }

        fn load(&self, _: &str, key: &str) -> Option<Vec<u8>> {
            self.0.get(key).cloned()
        }
        fn store(&self, _: &str, _: &str, _: &[u8]) {
            unreachable!()
        }
        fn proof(&self, _: &str) -> Option<&str> {
            None
        }
        fn target(&self) -> &str {
            "test"
        }
    }

    let mut cache = Cache::default();
    for (n, delta, hits) in [(2, 4, 0), (2, 4, 3), (3, 4, 2), (3, 7, 0), (3, 7, 3)] {
        let mut m = offset_chain(n, delta);
        let lower = BTreeMap::from([
            ("test".into(), format!("root{n}")),
            ("wrapper".into(), "middle".into()),
            ("leaf".into(), delta.to_string()),
        ]);
        let report =
            crate::optimize_cached(&mut m, &cache, &lower, &OriginTable::default()).unwrap();
        assert_eq!(report.hits, hits);
        assert_eq!(calls(&m), 0);
        assert_eq!(run(&m, &[10]), scalar(10 + i64::from(n) * delta));
        cache.0.extend(report.pending);
    }
}

#[test]
fn a_nested_loop_retains_priority_after_its_parent_is_inlined() {
    let mut setup: Vec<_> = (1..=5).map(|v| call(v, 2, &[v - 1])).collect();
    setup.extend([constant(6, 0), constant(7, 1)]);
    let mut types = vec![WORD; 12];
    types[9] = IrType::Bool;
    let worker = func(
        &[WORD],
        WORD,
        &[],
        vec![
            block(0, setup, jump(1, &[6])),
            param_block(
                1,
                &[(8, WORD)],
                vec![bin(9, Lt, 8, 5)],
                branch(9, 2, &[], 3, &[]),
            ),
            block(
                2,
                vec![call(10, 3, &[8]), bin(11, Add, 10, 7)],
                jump(1, &[11]),
            ),
            block(3, vec![], ret(8)),
        ],
        types,
    );
    let m = empty_module(vec![
        unary_caller(),
        named(worker, 1, "worker"),
        named(trace(28), 2, "setup"),
        named(trace(42), 3, "step"),
    ]);
    let mut opt = m.clone();
    optimize_and_verify(&mut opt);
    for n in [0, 1, 3] {
        assert_eq!(run(&opt, &[n]), run(&m, &[n]));
    }
    assert!(calls(&opt) > 0);
    assert_eq!(
        count(&opt, |i| matches!(
            i,
            Inst::Call {
                callee: FuncId(2),
                ..
            }
        )),
        calls(&opt)
    );
}

#[test]
fn contiguous_lanes_share_the_transfer_cost_across_repeated_calls() {
    let mut body = vec![
        constant(2, 128),
        intrinsic(IntrinsicKind::MemAlloc, Some(3), &[2]),
        Inst::MemZero {
            dst: ValueId(3),
            size: 128,
        },
        store(3, 0),
        store_at(3, 64, 1, word_ir::MemWidth::I64),
    ];
    body.extend((0..9).map(|_| Inst::Call {
        dst: None,
        dst_len: None,
        callee: FuncId(1),
        args: vec![ValueId(3)],
        sret: None,
    }));
    body.extend([
        load(4, 3),
        load_at(5, 3, 64, word_ir::MemWidth::I64),
        bin(6, WrappingSub, 4, 5),
    ]);
    let caller = func(
        &[WORD, WORD],
        WORD,
        &[],
        vec![block(0, body, ret(6))],
        vec![WORD, WORD, WORD, PTR, WORD, WORD, WORD],
    );
    let mut exchange = Vec::new();
    for i in 0..16 {
        exchange.push(load_at(i + 1, 0, 8 * i as i32, word_ir::MemWidth::I64));
    }
    for i in 0..16 {
        exchange.push(store_at(
            0,
            8 * i as i32,
            (i ^ 8) + 1,
            word_ir::MemWidth::I64,
        ));
    }
    let mut helper = func(
        &[PTR],
        WORD,
        &[],
        vec![block(0, exchange, finish())],
        [vec![PTR], vec![WORD; 16]].concat(),
    );
    helper.ret_ty = IrRetTy::Unit;
    let input = empty_module(vec![caller, named(helper, 1, "exchange")]);
    let optimized = check(&input, &binary_args(&EDGES, &[7]));
    assert_eq!(calls(&optimized), 0);
    assert_eq!(
        run(&optimized, &[1, 7]).map(|o| o.0),
        scalar(6).map(|o| o.0)
    );
}

#[test]
fn repeated_indexed_replacements_return_each_snapshot_without_calls() {
    let mut body = vec![
        constant(1, 24),
        intrinsic(IntrinsicKind::MemAlloc, Some(2), &[1]),
        slot_addr(3),
        store(3, 2),
        constant(4, 2),
        store_at(2, 16, 0, word_ir::MemWidth::I64),
    ];
    for v in 5..=68 {
        body.push(call(v, 1, &[3, 4, v - 1]));
    }
    body.extend([
        load_at(69, 2, 16, word_ir::MemWidth::I64),
        bin(70, WrappingSub, 68, 69),
    ]);
    let mut types = vec![WORD; 71];
    types[2] = PTR;
    types[3] = PTR;
    let caller = func(&[WORD], WORD, &[24], vec![block(0, body, ret(70))], types);
    let mut replace = func(
        &[PTR, WORD, WORD],
        WORD,
        &[],
        vec![block(
            0,
            vec![
                load(3, 0),
                constant(4, 8),
                bin(5, Mul, 1, 4),
                bin(6, Add, 3, 5),
                load(7, 6),
                store(6, 2),
            ],
            ret(7),
        )],
        vec![PTR, WORD, WORD, PTR, WORD, WORD, PTR, WORD],
    );
    aggregate(&mut replace);
    let m = empty_module(vec![caller, named(replace, 1, "exchange")]);
    let opt = check(&m, &unary_args(&EDGES));
    assert!(opt.functions[0].slots.is_empty());
    assert_eq!(calls(&opt), 0);
    assert_eq!(run(&opt, &[13]).map(|o| o.0), scalar(-11).map(|o| o.0));
}

#[test]
fn inlined_table_dispatch_retains_order_and_traps_after_compaction() {
    let target = |id, name, n| {
        let mut f = named(
            func(
                &[WORD],
                WORD,
                &[],
                vec![block(0, vec![constant(1, n), bin(2, Add, 0, 1)], ret(2))],
                vec![WORD; 3],
            ),
            id,
            name,
        );
        f.is_pub = false;
        f
    };
    let mut dispatch = named(
        func(
            &[WORD],
            WORD,
            &[],
            vec![block(
                0,
                vec![
                    constant(1, 40),
                    Inst::CallTable {
                        index: ValueId(0),
                        callees: vec![FuncId(4), FuncId(3)],
                        args: vec![ValueId(1)],
                        dst: Some(ValueId(2)),
                        dst_len: None,
                        sret: None,
                    },
                ],
                ret(2),
            )],
            vec![WORD; 3],
        ),
        1,
        "dispatch",
    );
    dispatch.is_pub = false;
    let module = empty_module(vec![
        unary_caller(),
        dispatch,
        target(2, "unused", 3),
        target(3, "second", 2),
        target(4, "first", 1),
    ]);
    let optimized = check(&module, &unary_args(&[0, 1, -1, 2, 1 << 32]));
    assert!(!optimized.fn_index.contains_key("unused"));
    assert!(word_ir::format_module(&optimized).contains("[@first, @second]"));
    assert_eq!(run(&optimized, &[0]), scalar(41));
    assert_eq!(run(&optimized, &[1]), scalar(42));
    for index in [-1, 2, 1 << 32] {
        assert!(run(&optimized, &[index]).unwrap_err().contains("trap"));
    }
}

#[test]
fn discarded_table_result_still_traps_for_invalid_selectors() {
    let mut caller = unary_caller();
    caller.blocks[0].insts[0] = Inst::CallTable {
        dst: Some(ValueId(1)),
        dst_len: None,
        sret: None,
        index: ValueId(0),
        callees: vec![FuncId(1)],
        args: vec![ValueId(0)],
    };
    caller.blocks[0].term = ret(0);
    let id = func(
        &[WORD],
        WORD,
        &[],
        vec![block(0, vec![], ret(0))],
        vec![WORD],
    );
    let m = empty_module(vec![caller, named(id, 1, "identity")]);
    let optimized = check(&m, &unary_args(&[0, 1]));
    assert_eq!(run(&optimized, &[0]), scalar(0));
    assert!(run(&optimized, &[1]).unwrap_err().contains("trap"));
}
