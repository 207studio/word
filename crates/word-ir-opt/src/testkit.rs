use std::collections::{BTreeMap, BTreeSet};

use word_ir::ir::{
    BasicBlock, BlockId, FuncId, Inst, IntrinsicKind, IrBinOp, IrFunc, IrModule, IrParam, IrRetTy,
    IrType, IrUnOp, MemWidth, SlotId, StackSlot, Terminator, ValueId,
};
use word_ir::layout::{ConstEnv, TypeLayouts};
use word_ir::verify::verify_module;
use word_ir_interp::{interpret_fn_with_hosts, HostRegistry, InterpVal};

use crate::optimize_module;

pub(crate) const WORD: IrType = IrType::I64;
pub(crate) const EDGES: [i64; 7] = [0, 1, -1, 2, 7, i64::MIN, i64::MAX];
const STEP_LIMIT: u64 = 1_000_000;

pub(crate) type Outcome = Result<(InterpVal, Vec<u8>, usize), String>;

pub(crate) fn empty_module(funcs: Vec<IrFunc>) -> IrModule {
    let mut fn_index = BTreeMap::new();
    for f in &funcs {
        fn_index.insert(f.name.clone(), f.id);
    }
    let mut used_intrinsics = BTreeSet::new();
    for f in &funcs {
        for b in &f.blocks {
            for inst in &b.insts {
                if let Inst::Intrinsic { kind, .. } = *inst {
                    used_intrinsics.insert(kind);
                }
            }
        }
    }
    IrModule {
        functions: funcs,
        fn_index,
        entry: Some(FuncId(0)),
        strings: Vec::new(),
        layouts: TypeLayouts::default(),
        consts: ConstEnv::default(),
        used_intrinsics,
        externs: Vec::new(),
    }
}

pub(crate) fn make_func(
    params: Vec<IrParam>,
    ret_ty: IrRetTy,
    slots: Vec<StackSlot>,
    blocks: Vec<BasicBlock>,
    value_types: Vec<IrType>,
) -> IrFunc {
    IrFunc {
        id: FuncId(0),
        name: "test".to_string(),
        is_pub: true,
        crate_name: "main".to_string(),
        params,
        ret_ty,
        slots,
        blocks,
        value_types,
        leaf_const_ret: None,
        is_extern_c: false,
        export_name: None,
    }
}

pub(crate) fn func(
    params: &[IrType],
    ret_ty: IrType,
    slot_sizes: &[i32],
    blocks: Vec<BasicBlock>,
    value_types: Vec<IrType>,
) -> IrFunc {
    let params = params
        .iter()
        .enumerate()
        .map(|(i, &ty)| IrParam::Scalar {
            name: format!("p{i}"),
            val: ValueId(i as u32),
            ty,
        })
        .collect();
    let slots = slot_sizes
        .iter()
        .enumerate()
        .map(|(i, &size)| StackSlot {
            id: SlotId(i as u32),
            size,
            align: 8,
        })
        .collect();
    make_func(params, IrRetTy::Scalar(ret_ty), slots, blocks, value_types)
}

pub(crate) fn single(
    params: &[IrType],
    ret_ty: IrType,
    slot_sizes: &[i32],
    insts: Vec<Inst>,
    result: u32,
    value_types: Vec<IrType>,
) -> IrModule {
    empty_module(vec![func(
        params,
        ret_ty,
        slot_sizes,
        vec![block(0, insts, ret(result))],
        value_types,
    )])
}

pub(crate) fn named(mut f: IrFunc, id: u32, name: &str) -> IrFunc {
    f.id = FuncId(id);
    f.name = name.to_string();
    f
}

pub(crate) fn optimize_and_verify(m: &mut IrModule) {
    verify_module(m).expect("IR must be valid before optimization");
    optimize_module(m);
    verify_module(m).expect("IR must be valid after optimization");
}

fn snapshot(m: &IrModule) -> String {
    format!(
        "{:?}",
        (&m.functions, &m.fn_index, &m.used_intrinsics, &m.externs)
    )
}

pub(crate) fn run(m: &IrModule, args: &[i64]) -> Outcome {
    let entry = &m.functions[m.entry.expect("entry").0 as usize].name;
    let mut hosts = HostRegistry::new();
    hosts.set_step_limit(STEP_LIMIT);
    interpret_fn_with_hosts(m, entry, args, &hosts)
        .map(|r| (r.ret, r.stdout, r.live_heap_blocks))
        .map_err(|e| {
            if e.contains("reached Unreachable") {
                "unreachable".to_string()
            } else {
                e
            }
        })
}

pub(crate) fn assert_same_behaviour(unopt: &IrModule, args: &[&[i64]]) -> IrModule {
    let mut opt = unopt.clone();
    optimize_and_verify(&mut opt);
    let mut twice = opt.clone();
    optimize_and_verify(&mut twice);
    assert_eq!(
        snapshot(&opt),
        snapshot(&twice),
        "optimizer is not idempotent"
    );
    assert!(!args.is_empty(), "differential run needs argument vectors");
    let expected: Vec<_> = args.iter().map(|a| run(unopt, a)).collect();
    let compare = |stage: &str, module: &IrModule| {
        verify_module(module)
            .unwrap_or_else(|errors| panic!("invalid IR after {stage}: {errors:?}"));
        for (a, want) in args.iter().zip(&expected) {
            assert_eq!(&run(module, a), want, "{stage} changed behaviour for {a:?}");
        }
    };
    crate::opt::check_stages(unopt, compare);
    compare("optimizer", &opt);
    opt
}

pub(crate) fn unary_args(values: &[i64]) -> Vec<Vec<i64>> {
    values.iter().map(|&a| vec![a]).collect()
}

pub(crate) fn binary_args(lhs: &[i64], rhs: &[i64]) -> Vec<Vec<i64>> {
    lhs.iter()
        .flat_map(|&a| rhs.iter().map(move |&b| vec![a, b]))
        .collect()
}

pub(crate) fn check(unopt: &IrModule, args: &[Vec<i64>]) -> IrModule {
    let slices: Vec<&[i64]> = args.iter().map(Vec::as_slice).collect();
    assert_same_behaviour(unopt, &slices)
}

pub(crate) fn scalar(v: i64) -> Outcome {
    Ok((InterpVal::Scalar(v), Vec::new(), 0))
}

pub(crate) fn insts(m: &IrModule) -> Vec<Inst> {
    m.functions[0]
        .blocks
        .iter()
        .flat_map(|b| b.insts.clone())
        .collect()
}

pub(crate) fn count(m: &IrModule, pred: impl Fn(&Inst) -> bool) -> usize {
    insts(m).iter().filter(|i| pred(i)).count()
}

pub(crate) fn binops(m: &IrModule) -> Vec<IrBinOp> {
    insts(m)
        .iter()
        .filter_map(|i| match i {
            Inst::BinOp { op, .. } => Some(*op),
            _ => None,
        })
        .collect()
}

pub(crate) fn loads(m: &IrModule) -> usize {
    count(m, |i| matches!(i, Inst::Load { .. }))
}

pub(crate) fn stores(m: &IrModule) -> usize {
    count(m, |i| matches!(i, Inst::Store { .. }))
}

pub(crate) fn returned(m: &IrModule) -> ValueId {
    match m.functions[0].blocks.last().expect("block").term {
        Terminator::Return { val: Some(v), .. } => v,
        ref other => panic!("expected a value return, got {other:?}"),
    }
}

pub(crate) fn constant(dst: u32, val: i64) -> Inst {
    typed_const(dst, val, WORD)
}

pub(crate) fn typed_const(dst: u32, val: i64, ty: IrType) -> Inst {
    Inst::ConstInt {
        dst: ValueId(dst),
        val,
        ty,
    }
}

pub(crate) fn float_const(dst: u32, bits: u64, ty: IrType) -> Inst {
    Inst::ConstFloat {
        dst: ValueId(dst),
        bits,
        ty,
    }
}

pub(crate) fn bin(dst: u32, op: IrBinOp, lhs: u32, rhs: u32) -> Inst {
    Inst::BinOp {
        dst: ValueId(dst),
        op,
        lhs: ValueId(lhs),
        rhs: ValueId(rhs),
    }
}

pub(crate) fn un(dst: u32, op: IrUnOp, val: u32) -> Inst {
    Inst::UnOp {
        dst: ValueId(dst),
        op,
        val: ValueId(val),
    }
}

pub(crate) fn mask_u8(dst: u32, val: u32) -> Inst {
    Inst::MaskU8 {
        dst: ValueId(dst),
        val: ValueId(val),
    }
}

pub(crate) fn cast(dst: u32, val: u32, from: IrType, to: IrType) -> Inst {
    Inst::Cast {
        dst: ValueId(dst),
        val: ValueId(val),
        from,
        to,
    }
}

pub(crate) fn intrinsic(kind: IntrinsicKind, dst: Option<u32>, args: &[u32]) -> Inst {
    Inst::Intrinsic {
        dst: dst.map(ValueId),
        dst_len: None,
        kind,
        args: args.iter().map(|&a| ValueId(a)).collect(),
    }
}

pub(crate) fn call(dst: u32, callee: u32, args: &[u32]) -> Inst {
    Inst::Call {
        dst: Some(ValueId(dst)),
        dst_len: None,
        callee: FuncId(callee),
        args: args.iter().map(|&a| ValueId(a)).collect(),
        sret: None,
    }
}

pub(crate) fn addr_of(dst: u32, slot: u32) -> Inst {
    Inst::SlotAddr {
        dst: ValueId(dst),
        slot: SlotId(slot),
    }
}

pub(crate) fn slot_addr(dst: u32) -> Inst {
    addr_of(dst, 0)
}

pub(crate) fn store_at(addr: u32, offset: i32, val: u32, width: MemWidth) -> Inst {
    Inst::Store {
        addr: ValueId(addr),
        offset,
        val: ValueId(val),
        width,
    }
}

pub(crate) fn load_at(dst: u32, addr: u32, offset: i32, width: MemWidth) -> Inst {
    Inst::Load {
        dst: ValueId(dst),
        addr: ValueId(addr),
        offset,
        width,
    }
}

pub(crate) fn store(addr: u32, val: u32) -> Inst {
    store_at(addr, 0, val, MemWidth::I64)
}

pub(crate) fn load(dst: u32, addr: u32) -> Inst {
    load_at(dst, addr, 0, MemWidth::I64)
}

pub(crate) fn block(id: u32, insts: Vec<Inst>, term: Terminator) -> BasicBlock {
    param_block(id, &[], insts, term)
}

pub(crate) fn param_block(
    id: u32,
    params: &[(u32, IrType)],
    insts: Vec<Inst>,
    term: Terminator,
) -> BasicBlock {
    BasicBlock {
        id: BlockId(id),
        params: params.iter().map(|&(v, t)| (ValueId(v), t)).collect(),
        insts,
        term,
    }
}

fn values(ids: &[u32]) -> Vec<ValueId> {
    ids.iter().map(|&v| ValueId(v)).collect()
}

pub(crate) fn jump(target: u32, args: &[u32]) -> Terminator {
    Terminator::Jump {
        target: BlockId(target),
        args: values(args),
    }
}

pub(crate) fn branch(
    cond: u32,
    then_bb: u32,
    then_args: &[u32],
    else_bb: u32,
    else_args: &[u32],
) -> Terminator {
    Terminator::Branch {
        cond: ValueId(cond),
        then_bb: BlockId(then_bb),
        then_args: values(then_args),
        else_bb: BlockId(else_bb),
        else_args: values(else_args),
    }
}

pub(crate) fn ret(v: u32) -> Terminator {
    Terminator::Return {
        val: Some(ValueId(v)),
        len: None,
    }
}

pub(crate) fn word_slot() -> Vec<StackSlot> {
    vec![StackSlot {
        id: SlotId(0),
        size: 8,
        align: 8,
    }]
}

pub(crate) fn one_block(insts: Vec<Inst>, result: u32, value_types: Vec<IrType>) -> IrModule {
    empty_module(vec![make_func(
        vec![],
        IrRetTy::Scalar(WORD),
        word_slot(),
        vec![block(0, insts, ret(result))],
        value_types,
    )])
}

pub(crate) fn alloc_word(size_dst: u32, ptr_dst: u32) -> [Inst; 2] {
    [
        constant(size_dst, 8),
        intrinsic(IntrinsicKind::MemAlloc, Some(ptr_dst), &[size_dst]),
    ]
}
