use std::collections::{BTreeMap, BTreeSet};

use crate::cfg::ControlFlow;
use crate::regalloc::{
    allocate, allocate_with_immediates, schedule_parallel_copies, Allocation, CopyOp, Location,
};
use crate::{
    BasicBlock, BlockId, FuncId, Inst, IntrinsicKind, IrBinOp, IrFunc, IrParam, IrRetTy, IrType,
    Terminator, ValueId,
};
use IrType::{Bool, Ptr, Usize, F32, F64, I64};
use Location::{FReg, Reg, Stack};
use ValueId as V;

fn function(types: &[IrType], terms: Vec<Terminator>) -> IrFunc {
    IrFunc {
        id: FuncId(0),
        name: "test".into(),
        is_pub: false,
        crate_name: String::new(),
        params: vec![],
        ret_ty: IrRetTy::Unit,
        slots: vec![],
        blocks: terms
            .into_iter()
            .enumerate()
            .map(|(i, term)| BasicBlock {
                id: BlockId(i as u32),
                params: vec![],
                insts: vec![],
                term,
            })
            .collect(),
        value_types: types.to_vec(),
        leaf_const_ret: None,
        is_extern_c: false,
        export_name: None,
    }
}

fn jump(target: u32) -> Terminator {
    Terminator::Jump {
        target: BlockId(target),
        args: vec![],
    }
}

fn branch(cond: u32, yes: u32, no: u32) -> Terminator {
    Terminator::Branch {
        cond: V(cond),
        then_bb: BlockId(yes),
        then_args: vec![],
        else_bb: BlockId(no),
        else_args: vec![],
    }
}

fn ret() -> Terminator {
    Terminator::Return {
        val: None,
        len: None,
    }
}

fn constant(dst: u32, ty: IrType) -> Inst {
    Inst::ConstInt {
        dst: V(dst),
        val: 1,
        ty,
    }
}

fn add(dst: u32, lhs: u32, rhs: u32) -> Inst {
    Inst::BinOp {
        dst: V(dst),
        op: IrBinOp::Add,
        lhs: V(lhs),
        rhs: V(rhs),
    }
}

fn distinct(alloc: &Allocation, values: &[u32]) {
    let locations: BTreeSet<_> = values
        .iter()
        .map(|&v| alloc.location(V(v)).unwrap())
        .collect();
    assert_eq!(locations.len(), values.len(), "{alloc:?} for {values:?}");
}

#[test]
fn temporaries_do_not_cross_call_boundaries_or_clobber_arguments() {
    let mut f = function(&[I64; 6], vec![ret()]);
    f.params.push(IrParam::Scalar {
        name: "x".into(),
        val: V(0),
        ty: I64,
    });
    f.blocks[0].insts = vec![
        constant(1, I64),
        add(2, 0, 1),
        constant(3, I64),
        Inst::Call {
            dst: Some(V(4)),
            dst_len: None,
            callee: FuncId(1),
            args: vec![V(3)],
            sret: None,
        },
        add(5, 2, 4),
    ];
    let a = crate::regalloc::allocate_with_temporaries(&f, &[19, 20, 21], &[], &[0, 1], |_| false);
    assert_eq!(a.spills, 0);
    for i in [0, 2, 3, 4] {
        assert!(matches!(a.location(V(i)), Some(Reg(19..=21))));
    }
    distinct(&a, &[2, 3, 4]);
    assert!(matches!(a.location(V(1)), Some(Reg(0..=1))));
    assert_eq!(a.used_gprs, [19, 20, 21]);
}

#[test]
fn non_argument_temporaries_reduce_spills_only_at_normal_call_endpoints() {
    let mut f = function(&[I64; 5], vec![ret()]);
    f.blocks[0].insts = vec![
        constant(0, I64),
        constant(1, I64),
        Inst::Call {
            dst: Some(V(2)),
            dst_len: None,
            callee: FuncId(1),
            args: vec![V(1)],
            sret: None,
        },
        add(3, 0, 2),
        Inst::Intrinsic {
            dst: Some(V(4)),
            dst_len: None,
            kind: IntrinsicKind::IoPrintI64,
            args: vec![V(3)],
        },
    ];
    let allocate = |scratch: &[u8]| {
        crate::regalloc::allocate_with_call_scratch(
            &f,
            &[19],
            &[],
            &[0, 1, 16, 17],
            &[],
            scratch,
            |_| false,
        )
    };
    let a = allocate(&[16, 17]);
    assert!(a.spills < allocate(&[]).spills);
    assert_eq!(a.location(V(0)), Some(Reg(19)));
    for i in [1, 2] {
        assert!(matches!(a.location(V(i)), Some(Reg(16 | 17))));
    }
    distinct(&a, &[0, 1, 2]);
    for i in [3, 4] {
        assert!(matches!(a.location(V(i)), Some(Reg(19) | Stack(_))));
    }
}

#[test]
fn volatile_fprs_accept_call_endpoints_but_spill_values_live_across_calls() {
    let mut f = function(
        &[F64; 4],
        vec![Terminator::Return {
            val: Some(V(3)),
            len: None,
        }],
    );
    f.ret_ty = IrRetTy::Scalar(F64);
    f.params = (0..2)
        .map(|i| IrParam::Scalar {
            name: format!("p{i}"),
            val: V(i),
            ty: F64,
        })
        .collect();
    f.blocks[0].insts = vec![
        Inst::ExternCall {
            dst: Some(V(2)),
            name: "round".into(),
            args: vec![V(0)],
            arg_tys: vec![F64],
            ret_ty: F64,
        },
        add(3, 1, 2),
    ];
    let allocate = |saved: &[u8]| {
        crate::regalloc::allocate_with_caller_saved(&f, &[], saved, &[], &[8, 9], |_| false)
    };
    let a = allocate(&[]);
    assert!(matches!(a.location(V(1)), Some(Stack(_))));
    for i in [0, 2, 3] {
        assert!(matches!(a.location(V(i)), Some(FReg(8..=9))));
    }
    assert!(a.used_fprs.is_empty());
    assert_eq!(a.spills, 1);
    let b = allocate(&[10]);
    assert_eq!(b.location(V(1)), Some(FReg(10)));
    assert_eq!(b.used_fprs, [10]);
    assert_eq!(b.spills, 0);
}

#[test]
fn diamond_uses_block_indices_and_excludes_dead_incoming_edges() {
    let func = function(
        &[Bool],
        vec![branch(0, 4, 2), ret(), jump(3), jump(1), jump(3), jump(3)],
    );
    let cfg = ControlFlow::new(&func);
    assert_eq!(cfg.rpo, [0, 2, 4, 3, 1]);
    assert_eq!(
        cfg.preds,
        [vec![], vec![3], vec![0], vec![2, 4], vec![0], vec![]]
    );
    assert_eq!(cfg.idom, [None, Some(3), Some(0), Some(0), Some(0), None]);
    assert_eq!(
        cfg.children,
        [vec![2, 3, 4], vec![], vec![], vec![1], vec![], vec![]]
    );
    assert!(cfg.dominates(0, 1));
    assert!(cfg.dominates(3, 1));
    assert!(cfg.dominates(4, 4));
    assert!(!cfg.dominates(2, 3));
    assert!(!cfg.dominates(5, 5));
    assert!(!cfg.dominates(0, 5));
    assert!(!cfg.dominates(5, 3));
}

#[test]
fn empty_invalid_and_parallel_edges_are_safe() {
    let empty = ControlFlow::new(&function(&[], vec![]));
    assert!(empty.rpo.is_empty());
    assert!(!empty.dominates(0, 0));
    let cfg = ControlFlow::new(&function(
        &[Bool],
        vec![branch(0, u32::MAX, 1), branch(0, 2, 2), ret()],
    ));
    assert_eq!(cfg.rpo, [0, 1, 2]);
    assert_eq!(cfg.preds[2], [1]);
    assert!(!cfg.dominates(0, 3));
}

#[test]
fn adjacent_loop_headers_reuse_a_volatile_register_across_a_direct_exit() {
    for head in [branch(0, 2, 3), branch(0, 3, 2)] {
        let mut f = function(
            &[Bool, Bool],
            vec![jump(1), head, jump(1), branch(1, 4, 5), jump(3), ret()],
        );
        f.blocks[0].insts.push(constant(0, Bool));
        f.blocks[3].insts.push(constant(1, Bool));
        let a = crate::regalloc::allocate_with_temporaries(&f, &[], &[], &[3], |_| false);
        assert_eq!(a.spills, 0);
        assert_eq!(a.location(V(0)), Some(Reg(3)));
        assert_eq!(a.location(V(1)), Some(Reg(3)));
    }
}

#[test]
fn sequential_loops_reuse_one_volatile_register_before_the_return() {
    let mut f = function(
        &[Bool, Bool],
        vec![
            jump(1),
            branch(0, 2, 3),
            jump(1),
            jump(4),
            branch(1, 5, 6),
            jump(4),
            ret(),
        ],
    );
    f.blocks[0].insts.push(constant(0, Bool));
    f.blocks[3].insts.push(constant(1, Bool));
    let allocation = crate::regalloc::allocate_with_temporaries(&f, &[], &[], &[3], |_| false);
    assert_eq!(allocation.spills, 0);
    assert_eq!(allocation.location(V(0)), Some(Reg(3)));
    assert_eq!(allocation.location(V(1)), Some(Reg(3)));
}

#[test]
fn nested_loops_extend_outer_and_inner_inputs_past_their_last_textual_use() {
    let mut f = function(
        &[Bool, Bool, I64, I64],
        vec![
            jump(5),
            jump(5),
            jump(4),
            ret(),
            branch(1, 2, 1),
            branch(0, 4, 3),
        ],
    );
    f.blocks[0].insts.push(constant(0, Bool));
    f.blocks[5].insts.push(constant(1, Bool));
    f.blocks[2].insts.push(constant(2, I64));
    f.blocks[1].insts.push(constant(3, I64));
    assert_eq!(ControlFlow::new(&f).rpo, [0, 5, 3, 4, 1, 2]);
    for pool in [&[][..], &[4], &[4, 6, 8]] {
        let alloc = allocate(&f, pool, &[]);
        distinct(&alloc, &[0, 1, 2]);
        distinct(&alloc, &[0, 3]);
    }
}

#[test]
fn irreducible_loop_preserves_live_through_values_across_calls() {
    let mut f = function(
        &[Bool, Bool, I64],
        vec![branch(0, 1, 2), branch(1, 2, 3), jump(1), ret()],
    );
    f.blocks[0].insts = vec![constant(0, Bool), constant(1, Bool)];
    f.blocks[2].insts.push(constant(2, I64));
    assert_eq!(ControlFlow::new(&f).idom, [None, Some(0), Some(0), Some(1)]);
    distinct(&allocate(&f, &[2, 3], &[]), &[1, 2]);
    f.blocks[2].insts.push(Inst::ExternCall {
        dst: None,
        name: "clobber".into(),
        args: vec![],
        arg_tys: vec![],
        ret_ty: IrType::Unit,
    });
    let alloc = allocate(&f, &[19, 20], &[]);
    assert_eq!(alloc.spills, 0);
    distinct(&alloc, &[1, 2]);
    assert!(matches!(alloc.location(V(1)), Some(Reg(_))));
    assert!(matches!(alloc.location(V(0)), Some(Reg(_))));
}

#[test]
fn inner_loop_operand_outranks_more_frequent_outer_control_uses() {
    let mut f = function(
        &[Bool, Bool],
        vec![
            jump(1),
            branch(0, 2, 4),
            branch(1, 2, 3),
            branch(0, 1, 4),
            ret(),
        ],
    );
    f.blocks[0].insts = vec![constant(0, Bool), constant(1, Bool)];
    let a = allocate(&f, &[19], &[]);
    assert_eq!(a.location(V(1)), Some(Reg(19)));
    assert_eq!(a.location(V(0)), Some(Stack(0)));
}

#[test]
fn hot_loop_use_evicts_cold_value_without_reusing_its_earlier_spill() {
    let mut f = function(
        &[I64, I64, Bool, I64],
        vec![jump(1), branch(2, 1, 2), ret()],
    );
    f.blocks[0].insts = vec![constant(0, I64), add(1, 0, 0), constant(2, Bool)];
    f.blocks[2].insts.push(add(3, 0, 0));
    let alloc = allocate(&f, &[7, 7], &[]);
    assert_eq!(alloc.location(V(2)), Some(Reg(7)));
    assert!(matches!(alloc.location(V(0)), Some(Stack(_))));
    distinct(&alloc, &[0, 1]);
    distinct(&alloc, &[0, 3]);
    assert_eq!(alloc.spills, 2);
    assert_eq!(alloc.used_gprs, [7]);
    assert_eq!(alloc, allocate(&f, &[7], &[]));
}

#[test]
fn function_parameters_holes_mixed_banks_and_unreachable_defs() {
    let mut f = function(&[Ptr, Usize, Ptr, F32, F64, I64, I64], vec![ret(), ret()]);
    f.params = vec![
        IrParam::Slice {
            name: "s".into(),
            ptr: V(0),
            len: V(1),
        },
        IrParam::AggPtr {
            name: "a".into(),
            ptr: V(2),
            size: 16,
        },
        IrParam::Scalar {
            name: "x".into(),
            val: V(3),
            ty: F32,
        },
        IrParam::Scalar {
            name: "y".into(),
            val: V(4),
            ty: F64,
        },
    ];
    f.blocks[1].insts.push(constant(6, I64));
    let alloc = allocate(&f, &[9, 2, 6], &[9, 2]);
    distinct(&alloc, &[0, 1, 2, 3, 4]);
    assert_eq!(alloc.used_gprs, [2, 6, 9]);
    assert_eq!(alloc.used_fprs, [2, 9]);
    assert_eq!(alloc.spills, 0);
    for v in [3, 4] {
        assert!(matches!(alloc.location(V(v)), Some(FReg(_))));
    }
    assert_eq!(alloc.location(V(5)), None);
    assert_eq!(alloc.location(V(99)), None);
    assert!(matches!(alloc.location(V(6)), Some(Reg(_))));
    let floats = allocate(&f, &[1, 2, 3, 4, 5], &[]);
    assert_eq!(floats.spills, 2);
    assert!(floats.used_fprs.is_empty());
    distinct(&floats, &[0, 1, 2, 3, 4]);
    let stack = allocate(&f, &[], &[]);
    assert_eq!(stack.spills, 5);
    assert_eq!(stack.location(V(5)), None);
    assert_eq!(stack.location(V(6)), Some(Stack(0)));
}

#[test]
fn both_call_defs_overlap_inputs_and_return_operands_survive_until_the_terminator() {
    let mut f = function(
        &[I64, Ptr, Usize, I64],
        vec![Terminator::Return {
            val: Some(V(1)),
            len: Some(V(2)),
        }],
    );
    f.ret_ty = IrRetTy::Slice;
    f.blocks[0].insts = vec![
        constant(0, I64),
        Inst::Intrinsic {
            dst: Some(V(1)),
            dst_len: Some(V(2)),
            kind: IntrinsicKind::OsArgv,
            args: vec![V(0)],
        },
        constant(3, I64),
    ];
    for pool in [&[][..], &[8, 9], &[8, 9, 10]] {
        let a = allocate(&f, pool, &[]);
        distinct(&a, &[0, 1, 2]);
        distinct(&a, &[1, 2, 3]);
        assert_eq!(a.spills, 3 - pool.len());
    }
}

#[test]
fn callee_saved_banks_keep_values_live_across_calls_without_spills() {
    let mut f = function(&[F64, I64, Ptr, F64, I64], vec![ret()]);
    f.blocks[0].insts = vec![
        Inst::ConstFloat {
            dst: V(0),
            bits: 0,
            ty: F64,
        },
        constant(1, I64),
        constant(2, Ptr),
        Inst::Call {
            dst: None,
            dst_len: None,
            callee: FuncId(1),
            args: vec![],
            sret: Some(V(2)),
        },
        Inst::BinOp {
            dst: V(3),
            op: IrBinOp::FAdd,
            lhs: V(0),
            rhs: V(0),
        },
        add(4, 1, 1),
    ];
    let a = allocate(&f, &[19, 20], &[8, 9]);
    assert_eq!(a.spills, 0);
    distinct(&a, &[0, 1, 2]);
    distinct(&a, &[0, 3]);
    distinct(&a, &[1, 4]);
    assert!(matches!(a.location(V(0)), Some(FReg(_))));
    assert!(matches!(a.location(V(1)), Some(Reg(_))));
    assert!(matches!(a.location(V(2)), Some(Reg(_))));
    assert_eq!(a.used_gprs, [19, 20]);
    assert_eq!(a.used_fprs, [8, 9]);
}

fn simulate(copies: &[(Location, Location)]) {
    let mut values = BTreeMap::new();
    for &(src, dst) in copies {
        values.insert(src, src);
        values.insert(dst, dst);
    }
    let mut expected = values.clone();
    for &(src, dst) in copies {
        expected.insert(dst, src);
    }
    let mut scratch = None;
    let ops = schedule_parallel_copies(copies);
    assert_eq!(ops, schedule_parallel_copies(copies));
    for op in ops {
        match op {
            CopyOp::Move { src, dst } => {
                assert_ne!(src, dst);
                let transfer = values[&src];
                values.insert(dst, transfer);
            }
            CopyOp::SaveToScratch { src } => assert!(scratch.replace(values[&src]).is_none()),
            CopyOp::RestoreFromScratch { dst } => {
                values.insert(dst, scratch.take().unwrap());
            }
        }
    }
    assert_eq!(scratch, None);
    assert_eq!(values, expected, "{copies:?}");
}

#[test]
fn immediate_operands_and_edge_arguments_do_not_consume_registers_or_spills() {
    let mut f = function(
        &[I64; 5],
        vec![
            Terminator::Jump {
                target: BlockId(1),
                args: vec![V(0), V(2)],
            },
            ret(),
        ],
    );
    f.blocks[0].insts = vec![
        constant(0, I64),
        Inst::ConstInt {
            dst: V(1),
            val: 1 << 40,
            ty: I64,
        },
        add(2, 0, 1),
    ];
    f.blocks[1].params = vec![(V(3), I64), (V(4), I64)];
    assert_eq!(allocate(&f, &[19, 20], &[]).spills, 1);
    let a = allocate_with_immediates(&f, &[19, 20], &[], |n| (0..4096).contains(&n));
    assert_eq!(a.spills, 0);
    assert_eq!(a.location(V(0)), Some(Location::Immediate(1)));
    assert!(matches!(a.location(V(1)), Some(Reg(_))));
    assert_eq!(
        a.edge_copies(&f.blocks[1], &[V(0), V(2)]).unwrap(),
        [CopyOp::Move {
            src: Location::Immediate(1),
            dst: a.location(V(3)).unwrap()
        }]
    );
}

#[test]
fn branch_edges_and_simultaneous_parameters_require_physical_swaps() {
    let mut f = function(
        &[I64, I64, Bool, I64, I64],
        vec![
            Terminator::Branch {
                cond: V(2),
                then_bb: BlockId(1),
                then_args: vec![V(1), V(0)],
                else_bb: BlockId(1),
                else_args: vec![V(0), V(1)],
            },
            ret(),
        ],
    );
    f.blocks[0].insts = vec![constant(0, I64), constant(1, I64), constant(2, Bool)];
    f.blocks[1].params = vec![(V(3), I64), (V(4), I64)];
    for pool in [&[][..], &[1, 2, 3]] {
        let a = allocate(&f, pool, &[]);
        distinct(&a, &[0, 1, 2]);
        distinct(&a, &[3, 4]);
        let loc = |v| a.location(V(v)).unwrap();
        assert_eq!(loc(0), loc(3));
        assert_eq!(loc(1), loc(4));
        let target = &f.blocks[1];
        let swap = [(loc(1), loc(3)), (loc(0), loc(4))];
        assert_eq!(
            a.edge_copies(target, &[V(1), V(0)]).unwrap(),
            schedule_parallel_copies(&swap)
        );
        assert!(a.edge_copies(target, &[V(0), V(1)]).unwrap().is_empty());
        assert!(a.edge_copies(target, &[V(0)]).is_err());
        assert!(a.edge_copies(target, &[V(0), V(9)]).is_err());
        simulate(&swap);
    }
}

#[test]
fn parallel_copies_handle_disjoint_cycles_fanout_and_identity() {
    simulate(&[
        (Stack(1), Stack(2)),
        (Stack(2), Stack(1)),
        (Stack(1), Reg(1)),
        (Stack(1), Reg(1)),
        (Stack(1), Stack(3)),
        (Reg(2), FReg(2)),
        (FReg(2), Stack(4)),
        (Stack(4), Reg(2)),
        (FReg(0), FReg(1)),
        (FReg(1), FReg(0)),
        (Reg(5), Reg(5)),
        (Reg(5), Stack(5)),
    ]);
}

#[test]
fn all_four_location_parallel_assignments_match_snapshot_semantics() {
    let locations = [Reg(0), FReg(0), Stack(0), Stack(1)];
    for mut pattern in 0..256 {
        let copies = locations.map(|dst| {
            let src = locations[pattern % 4];
            pattern /= 4;
            (src, dst)
        });
        simulate(&copies);
    }
}

#[test]
fn backedge_arguments_survive_the_body_until_the_parallel_copy() {
    let mut f = function(
        &[I64, I64, Bool, I64, I64, I64],
        vec![
            Terminator::Jump {
                target: BlockId(2),
                args: vec![V(0), V(1)],
            },
            Terminator::Jump {
                target: BlockId(2),
                args: vec![V(4), V(3)],
            },
            branch(2, 1, 3),
            ret(),
        ],
    );
    f.blocks[0].insts = vec![constant(0, I64), constant(1, I64), constant(2, Bool)];
    f.blocks[2].params = vec![(V(3), I64), (V(4), I64)];
    f.blocks[1].insts.push(constant(5, I64));
    for pool in [&[][..], &[1, 2], &[1, 2, 3, 4]] {
        let a = allocate(&f, pool, &[]);
        distinct(&a, &[0, 1, 2]);
        distinct(&a, &[2, 3, 4, 5]);
        assert_eq!(a.spills, 4 - pool.len());
    }
}

#[test]
fn a_call_on_a_disjoint_branch_does_not_force_a_spill() {
    let mut f = function(&[Bool, I64, I64], vec![branch(0, 1, 2), ret(), ret()]);
    f.blocks[0].insts = vec![constant(0, Bool), constant(1, I64)];
    f.blocks[1].insts.push(add(2, 1, 1));
    f.blocks[2].insts.push(Inst::Intrinsic {
        dst: None,
        dst_len: None,
        kind: IntrinsicKind::IoPrintI64,
        args: vec![V(1)],
    });
    assert_eq!(ControlFlow::new(&f).rpo, [0, 2, 1]);
    let a = allocate(&f, &[1, 2], &[]);
    assert_eq!(a.spills, 0);
    distinct(&a, &[0, 1]);
    distinct(&a, &[1, 2]);
}
