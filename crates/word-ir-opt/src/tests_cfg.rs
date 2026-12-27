use word_ir::ir::{Inst, IntrinsicKind, IrBinOp, IrModule, IrType, Terminator};

use crate::testkit::*;

fn print(dst: u32, val: u32) -> Inst {
    intrinsic(IntrinsicKind::IoPrintI64, Some(dst), &[val])
}

fn printing_diamond(cond: Vec<Inst>, cond_value: u32) -> IrModule {
    let mut types = vec![WORD; 8];
    types[cond_value as usize] = IrType::Bool;
    empty_module(vec![func(
        &[WORD],
        WORD,
        &[],
        vec![
            block(0, cond, branch(cond_value, 1, &[], 2, &[])),
            block(1, vec![constant(1, 10), print(2, 1)], ret(1)),
            block(2, vec![constant(3, 20), print(4, 3)], ret(3)),
        ],
        types,
    )])
}

fn jumps(m: &IrModule) -> Vec<(u32, Vec<u32>)> {
    m.functions[0]
        .blocks
        .iter()
        .filter_map(|b| match &b.term {
            Terminator::Jump { target, args } => {
                Some((target.0, args.iter().map(|a| a.0).collect()))
            }
            _ => None,
        })
        .collect()
}

#[test]
fn boolean_guards_preserve_branchless_three_way_comparisons() {
    use IrBinOp::{Eq, Gt, Lt};
    let mut types = vec![WORD; 11];
    types[2..7].fill(IrType::Bool);
    let m = empty_module(vec![func(
        &[WORD, WORD],
        WORD,
        &[],
        vec![
            block(
                0,
                vec![
                    bin(2, Lt, 0, 1),
                    typed_const(3, 1, IrType::Bool),
                    bin(4, Eq, 2, 3),
                ],
                branch(4, 1, &[], 2, &[]),
            ),
            block(1, vec![constant(7, -1)], jump(5, &[7])),
            block(
                2,
                vec![bin(5, Gt, 0, 1), bin(6, Eq, 3, 5)],
                branch(6, 3, &[], 4, &[]),
            ),
            block(3, vec![constant(8, 1)], jump(5, &[8])),
            block(4, vec![constant(9, 0)], jump(5, &[9])),
            param_block(5, &[(10, WORD)], vec![], ret(10)),
        ],
        types,
    )]);
    let opt = check(&m, &binary_args(&EDGES, &EDGES));
    assert_eq!(opt.functions[0].blocks.len(), 1);
}

#[test]
fn folds_a_constant_condition_to_the_taken_side_for_both_polarities() {
    for (cond, taken) in [(1, 10_i64), (0, 20)] {
        let m = printing_diamond(vec![typed_const(5, cond, IrType::Bool)], 5);
        let opt = check(&m, &unary_args(&EDGES));
        assert_eq!(opt.functions[0].blocks.len(), 1);
        assert_eq!(count(&opt, |i| matches!(i, Inst::Intrinsic { .. })), 1);
        assert_eq!(
            run(&opt, &[0]).map(|r| r.1),
            Ok(taken.to_string().into_bytes())
        );
    }
}

#[test]
fn folds_a_branch_on_a_computed_constant_comparison() {
    let m = printing_diamond(
        vec![constant(5, 3), constant(6, 4), bin(7, IrBinOp::Gt, 5, 6)],
        7,
    );
    let opt = check(&m, &unary_args(&EDGES));
    assert_eq!(opt.functions[0].blocks.len(), 1);
    assert_eq!(insts(&opt), vec![constant(3, 20), print(4, 3)]);
}

#[test]
fn collapses_a_branch_whose_targets_and_arguments_are_identical() {
    let m = empty_module(vec![func(
        &[WORD, WORD],
        WORD,
        &[],
        vec![
            block(0, vec![], branch(0, 1, &[1], 1, &[1])),
            param_block(1, &[(2, WORD)], vec![], ret(2)),
        ],
        vec![WORD; 3],
    )]);
    let opt = check(&m, &binary_args(&EDGES, &EDGES));
    assert_eq!(opt.functions[0].blocks.len(), 1);
    assert_eq!(returned(&opt).0, 1);
}

#[test]
fn keeps_a_branch_whose_identical_target_receives_different_arguments() {
    let m = empty_module(vec![func(
        &[WORD, WORD, WORD],
        WORD,
        &[],
        vec![
            block(0, vec![], branch(0, 1, &[1], 1, &[2])),
            param_block(1, &[(3, WORD)], vec![], ret(3)),
        ],
        vec![WORD; 4],
    )]);
    let args = [[0, 4, 5], [1, 4, 5], [-1, i64::MIN, i64::MAX], [0, 0, -1]];
    let slices: Vec<&[i64]> = args.iter().map(|a| &a[..]).collect();
    let opt = assert_same_behaviour(&m, &slices);
    assert!(matches!(
        opt.functions[0].blocks[0].term,
        Terminator::Branch { .. }
    ));
    assert_eq!(run(&opt, &[0, 4, 5]), scalar(5));
}

#[test]
fn edges_bypass_an_identity_join_without_duplicating_parallel_copies() {
    let m = empty_module(vec![func(
        &[WORD, WORD, WORD],
        WORD,
        &[],
        vec![
            block(0, vec![], branch(0, 1, &[], 3, &[0])),
            block(1, vec![], branch(1, 2, &[1], 2, &[2])),
            param_block(2, &[(3, WORD)], vec![], jump(3, &[3])),
            param_block(3, &[(4, WORD)], vec![], ret(4)),
        ],
        vec![WORD; 5],
    )]);
    let opt = assert_same_behaviour(&m, &[&[0, 1, 7], &[1, 4, 8], &[1, 0, -3]]);
    let blocks = &opt.functions[0].blocks;
    assert_eq!(blocks.len(), 3);
    assert_eq!(blocks[1].term, branch(1, 2, &[1], 2, &[2]));
}

#[test]
fn downstream_uses_of_forwarded_parameters_keep_their_dominator() {
    let m = empty_module(vec![func(
        &[WORD, WORD, WORD],
        WORD,
        &[],
        vec![
            block(0, vec![], branch(0, 1, &[1], 1, &[2])),
            param_block(1, &[(3, WORD)], vec![], jump(2, &[3])),
            param_block(2, &[(4, WORD)], vec![], branch(4, 3, &[], 4, &[])),
            block(3, vec![constant(5, 0)], jump(2, &[5])),
            block(4, vec![], ret(3)),
        ],
        vec![WORD; 6],
    )]);
    let opt = assert_same_behaviour(&m, &[&[0, 1, 7], &[1, 4, 8], &[1, 0, -3]]);
    assert_eq!(run(&opt, &[1, 41, 0]), scalar(41));
}

#[test]
fn merges_a_chain_of_single_predecessor_blocks_and_substitutes_params() {
    let step = IrBinOp::WrappingSub;
    let m = empty_module(vec![func(
        &[WORD, WORD],
        WORD,
        &[],
        vec![
            block(0, vec![], jump(1, &[0])),
            param_block(1, &[(2, WORD)], vec![bin(3, step, 2, 1)], jump(2, &[3])),
            param_block(2, &[(4, WORD)], vec![bin(5, step, 4, 1)], jump(3, &[5])),
            param_block(3, &[(6, WORD)], vec![bin(7, step, 6, 1)], ret(7)),
        ],
        vec![WORD; 8],
    )]);
    let opt = check(&m, &binary_args(&EDGES, &EDGES));
    assert_eq!(opt.functions[0].blocks.len(), 1);
    assert_eq!(
        insts(&opt),
        vec![bin(3, step, 0, 1), bin(5, step, 3, 1), bin(7, step, 5, 1)]
    );
}

#[test]
fn substitutes_swapped_and_duplicated_block_arguments_in_parallel() {
    let sub = IrBinOp::WrappingSub;
    let m = empty_module(vec![func(
        &[WORD, WORD],
        WORD,
        &[],
        vec![
            block(0, vec![], jump(1, &[1, 0])),
            param_block(1, &[(2, WORD), (3, WORD)], vec![], jump(2, &[3, 2, 2])),
            param_block(
                2,
                &[(4, WORD), (5, WORD), (6, WORD)],
                vec![
                    bin(7, sub, 4, 5),
                    constant(8, 3),
                    bin(9, IrBinOp::WrappingMul, 6, 8),
                    bin(10, sub, 7, 9),
                ],
                ret(10),
            ),
        ],
        vec![WORD; 11],
    )]);
    let opt = check(&m, &binary_args(&EDGES, &EDGES));
    assert_eq!(opt.functions[0].blocks.len(), 1);
    assert_eq!(
        insts(&opt),
        vec![
            bin(7, sub, 0, 1),
            constant(8, 3),
            bin(9, IrBinOp::WrappingMul, 1, 8),
            bin(10, sub, 7, 9),
        ]
    );
    assert_eq!(run(&opt, &[10, 3]), scalar(-2));
}

fn swapping_loop() -> IrModule {
    empty_module(vec![func(
        &[WORD, WORD, WORD],
        WORD,
        &[],
        vec![
            block(
                0,
                vec![constant(3, 0), constant(4, 5), bin(5, IrBinOp::Min, 0, 4)],
                jump(1, &[3, 1, 2]),
            ),
            param_block(
                1,
                &[(6, WORD), (7, WORD), (8, WORD)],
                vec![bin(9, IrBinOp::Lt, 6, 5)],
                branch(9, 2, &[], 4, &[]),
            ),
            block(
                2,
                vec![constant(10, 1), bin(11, IrBinOp::Add, 6, 10)],
                jump(3, &[8, 7]),
            ),
            param_block(3, &[(12, WORD), (13, WORD)], vec![], jump(1, &[11, 12, 13])),
            block(
                4,
                vec![
                    constant(14, 10),
                    bin(15, IrBinOp::WrappingMul, 7, 14),
                    bin(16, IrBinOp::WrappingAdd, 15, 8),
                ],
                ret(16),
            ),
        ],
        vec![
            WORD,
            WORD,
            WORD,
            WORD,
            WORD,
            WORD,
            WORD,
            WORD,
            WORD,
            IrType::Bool,
            WORD,
            WORD,
            WORD,
            WORD,
            WORD,
            WORD,
            WORD,
        ],
    )])
}

#[test]
fn merges_a_loop_latch_and_swaps_only_on_the_odd_tail() {
    let args = [
        [0, 1, 2],
        [1, 1, 2],
        [2, 1, 2],
        [3, 1, 2],
        [5, 1, 2],
        [99, 1, 2],
        [-1, i64::MIN, i64::MAX],
        [3, i64::MAX, -1],
    ];
    let slices: Vec<&[i64]> = args.iter().map(|a| &a[..]).collect();
    let opt = assert_same_behaviour(&swapping_loop(), &slices);
    for n in 0..=19 {
        assert_eq!(
            run(&opt, &[n, 1, 2]),
            scalar(if n.min(5) % 2 == 0 { 12 } else { 21 })
        );
    }
}

#[test]
fn drops_unreachable_blocks_and_remaps_branch_targets() {
    let m = empty_module(vec![func(
        &[WORD],
        WORD,
        &[],
        vec![
            block(0, vec![], branch(0, 2, &[], 4, &[])),
            block(1, vec![constant(1, 111), print(2, 1)], ret(1)),
            block(2, vec![constant(3, 22)], ret(3)),
            block(3, vec![], jump(1, &[])),
            block(4, vec![constant(4, 44)], ret(4)),
        ],
        vec![WORD; 5],
    )]);
    let opt = check(&m, &unary_args(&EDGES));
    let blocks = &opt.functions[0].blocks;
    assert_eq!(
        blocks.iter().map(|b| b.id.0).collect::<Vec<_>>(),
        vec![0, 1, 2]
    );
    assert_eq!(blocks[0].term, branch(0, 1, &[], 2, &[]));
    assert_eq!(insts(&opt), vec![constant(3, 22), constant(4, 44)]);
    assert!(opt.used_intrinsics.is_empty());
}

#[test]
fn keeps_effects_and_traps_on_the_taken_side_of_a_folded_branch() {
    let m = empty_module(vec![func(
        &[WORD, WORD],
        WORD,
        &[],
        vec![
            block(
                0,
                vec![typed_const(2, 1, IrType::Bool)],
                branch(2, 1, &[], 2, &[]),
            ),
            block(1, vec![print(3, 0), bin(4, IrBinOp::Div, 0, 1)], ret(0)),
            block(2, vec![], ret(1)),
        ],
        vec![WORD, WORD, IrType::Bool, WORD, WORD],
    )]);
    let opt = check(&m, &binary_args(&EDGES, &EDGES));
    assert_eq!(opt.functions[0].blocks.len(), 1);
    assert_eq!(insts(&opt), vec![print(3, 0), bin(4, IrBinOp::Div, 0, 1)]);
    assert!(run(&opt, &[1, 0]).is_err());
}

#[test]
fn removes_the_untaken_side_including_its_trap() {
    let m = empty_module(vec![func(
        &[WORD],
        WORD,
        &[],
        vec![
            block(
                0,
                vec![typed_const(1, 0, IrType::Bool)],
                branch(1, 1, &[], 2, &[]),
            ),
            block(
                1,
                vec![intrinsic(IntrinsicKind::Trap, None, &[])],
                Terminator::Unreachable,
            ),
            block(2, vec![], ret(0)),
        ],
        vec![WORD, IrType::Bool],
    )]);
    let opt = check(&m, &unary_args(&EDGES));
    assert_eq!(opt.functions[0].blocks.len(), 1);
    assert!(insts(&opt).is_empty());
    assert!(opt.used_intrinsics.is_empty());
}

#[test]
fn does_not_merge_a_join_with_two_predecessors() {
    let m = empty_module(vec![func(
        &[WORD],
        WORD,
        &[],
        vec![
            block(0, vec![], branch(0, 1, &[], 2, &[])),
            block(1, vec![constant(1, 1)], jump(3, &[1])),
            block(2, vec![constant(2, 2)], jump(3, &[2])),
            param_block(3, &[(3, WORD)], vec![print(4, 3)], ret(3)),
        ],
        vec![WORD; 5],
    )]);
    let opt = check(&m, &unary_args(&EDGES));
    assert_eq!(opt.functions[0].blocks.len(), 4);
    assert_eq!(opt.functions[0].blocks[3].params.len(), 1);
    assert_eq!(jumps(&opt), vec![(3, vec![1]), (3, vec![2])]);
}
