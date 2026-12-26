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
fn sret_keeps_the_original_storage_and_call() {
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
    assert_eq!(calls(&opt), 1);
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
