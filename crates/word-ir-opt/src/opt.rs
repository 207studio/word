use std::collections::{BTreeMap, BTreeSet, VecDeque};

mod cache;
pub use cache::{optimize_cached, optimize_cached_selected, OptReport};
mod comparison;
mod cse;
mod inline;
mod loops;
mod promote;
mod reassociate;
mod strength;
mod thread;
mod unroll;

use word_ir::cfg::ControlFlow;
use word_ir::ir::{
    eval_cast, BlockId, Inst, IntrinsicKind, IrBinOp, IrFunc, IrModule, IrRetTy, IrType, IrUnOp,
    MemWidth, SlotId, Terminator, ValueId,
};

const MAX_OPT_ITERS: usize = 64;

fn single_threaded(module: &IrModule) -> bool {
    if module
        .functions
        .iter()
        .any(|f| f.is_extern_c && f.blocks.iter().flat_map(|b| &b.insts).any(|i| !i.is_pure()))
    {
        return false;
    }
    !module
        .functions
        .iter()
        .flat_map(|f| &f.blocks)
        .flat_map(|b| &b.insts)
        .any(|i| {
            matches!(
                i,
                Inst::ExternCall { .. }
                    | Inst::Intrinsic {
                        kind: IntrinsicKind::ThreadSpawn | IntrinsicKind::OsSyscall6,
                        ..
                    }
            )
        })
}

fn has_calls(module: &IrModule) -> bool {
    module
        .functions
        .iter()
        .flat_map(|f| &f.blocks)
        .flat_map(|b| &b.insts)
        .any(|i| !i.callees().is_empty())
}

fn prepare(func: &mut IrFunc, stable: bool) {
    if !func.blocks.is_empty() {
        prune_unreachable_blocks(func);
        simplify(func, stable);
    }
}

pub fn optimize_module(module: &mut IrModule) {
    optimize_selected(module, &BTreeSet::new()).expect("invalid optimized IR references");
}

pub fn optimize_selected(module: &mut IrModule, excluded: &BTreeSet<String>) -> Result<(), String> {
    let mut stable = single_threaded(module);
    if has_calls(module) {
        for func in &mut module.functions {
            prepare(func, stable);
        }
        stable = stable || single_threaded(module);
        inline::run(module, stable);
    }
    for func in &mut module.functions {
        optimize_func(func, stable);
    }
    word_ir::live::compact(module, excluded)
}

fn optimize_func(func: &mut IrFunc, stable: bool) {
    if func.blocks.is_empty() {
        func.leaf_const_ret = None;
        return;
    }

    prune_unreachable_blocks(func);

    for _ in 0..MAX_OPT_ITERS {
        if !simplify(func, stable) {
            break;
        }
    }

    fold_widening_loads(func);
    func.leaf_const_ret = detect_leaf_const_ret(func);
}

fn fold_widening_loads(func: &mut IrFunc) {
    if !func
        .blocks
        .iter()
        .flat_map(|b| &b.insts)
        .any(|inst| matches!(inst, Inst::Cast { .. }))
    {
        return;
    }
    let uses = func.use_counts();
    for block in &mut func.blocks {
        let mut write = 0;
        for read in 0..block.insts.len() {
            if let Inst::Cast {
                val,
                dst,
                from,
                to: IrType::I64 | IrType::U64 | IrType::Usize,
            } = block.insts[read]
            {
                if !from.is_float() && uses[val.0 as usize] == 1 {
                    if let Some(Inst::Load {
                        dst: loaded, width, ..
                    }) = block.insts[..write].last_mut()
                    {
                        if *loaded == val && width.bytes() < 8 && width_matches(*width, from) {
                            *loaded = dst;
                            continue;
                        }
                    }
                }
            }
            if read != write {
                block.insts.swap(read, write);
            }
            write += 1;
        }
        block.insts.truncate(write);
    }
}

fn simplify(func: &mut IrFunc, stable: bool) -> bool {
    let mut changed = false;
    changed |= fold_and_simplify_func(func);
    let cfg = ControlFlow::new(func);
    changed |= cse::simplify_params(func);
    let debug = matches!(func.blocks[0].insts.first(), Some(Inst::Debug(_)));
    let mut pinned = debug;
    let mut indexed_writes = false;
    if !func.slots.is_empty() {
        changed |= promote::fold_addresses(func, &cfg, stable && !debug);
        let slots = analyze_slots(func);
        pinned |= slots.crosses_boundary;
        indexed_writes = slots.indexed_writes;
        if !pinned {
            changed |= promote::run(func, &cfg, slots);
        }
    }
    changed |= strength::run(func, &cfg);
    if !pinned && !indexed_writes && !func.slots.is_empty() {
        changed |= forward_local_stores(func);
        changed |= eliminate_dead_slot_stores(func);
    }
    if debug && !func.slots.is_empty() {
        changed |= forward_local_stores(func);
    }
    changed |= eliminate_dead_pure_insts(func);
    if !pinned {
        changed |= loops::run(func, &cfg, stable);
    }
    changed |= cse::run(func, &cfg, stable);
    changed |= fold_const_branches(func);
    changed |= bypass_identity_joins(func);
    changed |= prune_unreachable_blocks(func);
    if merge_single_pred_blocks(func) {
        changed = true;
        prune_unreachable_blocks(func);
    }
    if !pinned {
        if !indexed_writes {
            promote::compact_slots(func);
        }
        if !changed {
            changed = thread::run(func, &cfg)
                || comparison::run(func, &cfg)
                || reassociate::run(func)
                || strength::induction(func, &cfg)
                || unroll::run(func, &cfg);
        }
    }
    changed
}

fn value_type(func: &IrFunc, v: ValueId) -> Option<IrType> {
    func.value_types.get(v.0 as usize).copied()
}

fn collect_consts(func: &IrFunc) -> BTreeMap<ValueId, i64> {
    let mut const_map = BTreeMap::new();
    for block in &func.blocks {
        for inst in &block.insts {
            if let Inst::ConstInt { dst, val, .. } = *inst {
                const_map.insert(dst, val);
            }
        }
    }
    const_map
}

fn resolve_alias(alias: &BTreeMap<ValueId, ValueId>, mut v: ValueId) -> ValueId {
    let max_steps = alias.len();
    for _ in 0..max_steps {
        match alias.get(&v) {
            Some(&next) if next != v => v = next,
            _ => break,
        }
    }
    v
}

fn rewrite_inst_uses(inst: &mut Inst, alias: &BTreeMap<ValueId, ValueId>) -> bool {
    let mut changed = false;
    visit_inst_uses(inst, |v| {
        let resolved = resolve_alias(alias, *v);
        if resolved != *v {
            *v = resolved;
            changed = true;
        }
    });
    changed
}

fn visit_inst_uses(inst: &mut Inst, mut rw: impl FnMut(&mut ValueId)) {
    match inst {
        Inst::Debug(_)
        | Inst::SourceLine(_)
        | Inst::ConstInt { .. }
        | Inst::StrPtr { .. }
        | Inst::SlotAddr { .. }
        | Inst::SRetAddr { .. }
        | Inst::FuncAddr { .. }
        | Inst::ConstFloat { .. } => {}
        Inst::Cast { val, .. } => {
            rw(val);
        }
        Inst::ExternCall { args, .. } => {
            for arg in args {
                rw(arg);
            }
        }
        Inst::BinOp { lhs, rhs, .. } => {
            rw(lhs);
            rw(rhs);
        }
        Inst::UnOp { val, .. } | Inst::MaskU8 { val, .. } => {
            rw(val);
        }
        Inst::Load { addr, .. } => {
            rw(addr);
        }
        Inst::Store { addr, val, .. } => {
            rw(addr);
            rw(val);
        }
        Inst::MemCopy { dst, src, .. } => {
            rw(dst);
            rw(src);
        }
        Inst::MemZero { dst, .. } => {
            rw(dst);
        }
        Inst::CallTable {
            index, args, sret, ..
        } => {
            rw(index);
            args.iter_mut().chain(sret).for_each(rw);
        }
        Inst::Call { args, sret, .. } => {
            for arg in args {
                rw(arg);
            }
            if let Some(s) = sret {
                rw(s);
            }
        }
        Inst::Intrinsic { args, .. } => {
            for arg in args {
                rw(arg);
            }
        }
    }
}

fn rewrite_term_uses(term: &mut Terminator, alias: &BTreeMap<ValueId, ValueId>) -> bool {
    let mut changed = false;
    visit_term_uses(term, |v| {
        let resolved = resolve_alias(alias, *v);
        if resolved != *v {
            *v = resolved;
            changed = true;
        }
    });
    changed
}

fn visit_term_uses(term: &mut Terminator, mut rw: impl FnMut(&mut ValueId)) {
    match term {
        Terminator::Jump { args, .. } => {
            for arg in args {
                rw(arg);
            }
        }
        Terminator::Branch {
            cond,
            then_args,
            else_args,
            ..
        } => {
            rw(cond);
            for arg in then_args {
                rw(arg);
            }
            for arg in else_args {
                rw(arg);
            }
        }
        Terminator::Return { val, len } => {
            if let Some(v) = val {
                rw(v);
            }
            if let Some(l) = len {
                rw(l);
            }
        }
        Terminator::Unreachable => {}
    }
}

fn for_edges(term: &mut Terminator, mut visit: impl FnMut(&mut BlockId, &mut Vec<ValueId>)) {
    match term {
        Terminator::Jump { target, args } => visit(target, args),
        Terminator::Branch {
            then_bb,
            then_args,
            else_bb,
            else_args,
            ..
        } => {
            visit(then_bb, then_args);
            visit(else_bb, else_args);
        }
        Terminator::Return { .. } | Terminator::Unreachable => {}
    }
}

fn rewrite_func_aliases(func: &mut IrFunc, alias: &BTreeMap<ValueId, ValueId>) -> bool {
    if alias.is_empty() {
        return false;
    }
    let mut changed = false;
    for block in &mut func.blocks {
        for inst in &mut block.insts {
            changed |= rewrite_inst_uses(inst, alias);
        }
        changed |= rewrite_term_uses(&mut block.term, alias);
    }
    changed
}

fn collect_float_consts(func: &IrFunc) -> BTreeMap<ValueId, u64> {
    func.blocks
        .iter()
        .flat_map(|b| &b.insts)
        .filter_map(|inst| match *inst {
            Inst::ConstFloat { dst, bits, .. } => Some((dst, bits)),
            _ => None,
        })
        .collect()
}

/// Bit-exact float folding. NaN results are left to the target, whose default
/// NaN payload may differ from the host's.
fn fold_float(op: IrBinOp, ty: IrType, a: u64, b: u64) -> Option<FoldedFloat> {
    macro_rules! fold {
        ($x:expr, $y:expr) => {{
            let (x, y) = ($x, $y);
            let arith = match op {
                IrBinOp::FAdd => x + y,
                IrBinOp::FSub => x - y,
                IrBinOp::FMul => x * y,
                IrBinOp::FDiv => x / y,
                IrBinOp::FEq => return Some(FoldedFloat::Bool(x == y)),
                IrBinOp::FNe => return Some(FoldedFloat::Bool(x != y)),
                IrBinOp::FLt => return Some(FoldedFloat::Bool(x < y)),
                IrBinOp::FLe => return Some(FoldedFloat::Bool(x <= y)),
                IrBinOp::FGt => return Some(FoldedFloat::Bool(x > y)),
                IrBinOp::FGe => return Some(FoldedFloat::Bool(x >= y)),
                _ => return None,
            };
            (!arith.is_nan()).then(|| FoldedFloat::Bits(arith.to_bits() as u64))
        }};
    }
    match ty {
        IrType::F32 => fold!(f32::from_bits(a as u32), f32::from_bits(b as u32)),
        IrType::F64 => fold!(f64::from_bits(a), f64::from_bits(b)),
        _ => None,
    }
}

enum FoldedFloat {
    Bits(u64),
    Bool(bool),
}

fn fold_unsigned(op: IrBinOp, a: i64, b: i64) -> Option<i64> {
    let (x, y) = (a as u64, b as u64);
    let v = match op {
        IrBinOp::Add => x.checked_add(y)?,
        IrBinOp::Sub => x.checked_sub(y)?,
        IrBinOp::Mul => x.checked_mul(y)?,
        IrBinOp::Div => x.checked_div(y)?,
        IrBinOp::Mod => x.checked_rem(y)?,
        IrBinOp::Shr => x.checked_shr(u32::try_from(y).ok()?)?,
        IrBinOp::Lt => (x < y) as u64,
        IrBinOp::Le => (x <= y) as u64,
        IrBinOp::Gt => (x > y) as u64,
        IrBinOp::Ge => (x >= y) as u64,
        IrBinOp::Min => x.min(y),
        IrBinOp::Max => x.max(y),
        IrBinOp::SatSub => x.saturating_sub(y),
        _ => return fold_binop(op, a, b),
    };
    Some(v as i64)
}

fn fold_binop(op: IrBinOp, a: i64, b: i64) -> Option<i64> {
    match op {
        IrBinOp::FAdd
        | IrBinOp::FSub
        | IrBinOp::FMul
        | IrBinOp::FDiv
        | IrBinOp::FEq
        | IrBinOp::FNe
        | IrBinOp::FLt
        | IrBinOp::FLe
        | IrBinOp::FGt
        | IrBinOp::FGe => None,
        IrBinOp::Add => a.checked_add(b),
        IrBinOp::Sub => a.checked_sub(b),
        IrBinOp::Mul => a.checked_mul(b),
        IrBinOp::Div => {
            if b == 0 || (a == i64::MIN && b == -1) {
                None
            } else {
                Some(a / b)
            }
        }
        IrBinOp::Mod => {
            if b == 0 || (a == i64::MIN && b == -1) {
                None
            } else {
                Some(a % b)
            }
        }
        IrBinOp::BitAnd => Some(a & b),
        IrBinOp::BitOr => Some(a | b),
        IrBinOp::BitXor => Some(a ^ b),
        IrBinOp::Shl => {
            if (0..64).contains(&b) {
                a.checked_shl(b as u32)
            } else {
                None
            }
        }
        IrBinOp::Shr => a.checked_shr(u32::try_from(b).ok()?),
        IrBinOp::Eq => Some(if a == b { 1 } else { 0 }),
        IrBinOp::Ne => Some(if a != b { 1 } else { 0 }),
        IrBinOp::Lt => Some(if a < b { 1 } else { 0 }),
        IrBinOp::Le => Some(if a <= b { 1 } else { 0 }),
        IrBinOp::Gt => Some(if a > b { 1 } else { 0 }),
        IrBinOp::Ge => Some(if a >= b { 1 } else { 0 }),
        IrBinOp::Min => Some(a.min(b)),
        IrBinOp::Max => Some(a.max(b)),
        IrBinOp::SatSub => Some(a.saturating_sub(b).max(0)),
        IrBinOp::WrappingAdd => Some(a.wrapping_add(b)),
        IrBinOp::WrappingSub => Some(a.wrapping_sub(b)),
        IrBinOp::WrappingMul => Some(a.wrapping_mul(b)),
    }
}

fn fold_unop(op: IrUnOp, v: i64) -> Option<i64> {
    match op {
        IrUnOp::Neg => v.checked_neg(),
        IrUnOp::Not => Some(if v == 0 { 1 } else { 0 }),
        IrUnOp::Popcount => Some(i64::from(v.count_ones())),
        IrUnOp::Clz => Some(i64::from(v.leading_zeros())),
        IrUnOp::Ctz => Some(i64::from(v.trailing_zeros())),
        IrUnOp::FNeg | IrUnOp::SqrtF64 => None,
    }
}

enum AlgebraicSimplification {
    Alias(ValueId),
    Const(i64),
}

fn simplify_binop(
    op: IrBinOp,
    lhs: ValueId,
    rhs: ValueId,
    lc: Option<i64>,
    rc: Option<i64>,
) -> Option<AlgebraicSimplification> {
    match op {
        IrBinOp::Add | IrBinOp::WrappingAdd => {
            if rc == Some(0) {
                return Some(AlgebraicSimplification::Alias(lhs));
            }
            if lc == Some(0) {
                return Some(AlgebraicSimplification::Alias(rhs));
            }
        }
        IrBinOp::Sub | IrBinOp::WrappingSub => {
            if rc == Some(0) {
                return Some(AlgebraicSimplification::Alias(lhs));
            }
            if lhs == rhs {
                return Some(AlgebraicSimplification::Const(0));
            }
        }
        IrBinOp::Mul | IrBinOp::WrappingMul => {
            if lc == Some(0) || rc == Some(0) {
                return Some(AlgebraicSimplification::Const(0));
            }
            if rc == Some(1) {
                return Some(AlgebraicSimplification::Alias(lhs));
            }
            if lc == Some(1) {
                return Some(AlgebraicSimplification::Alias(rhs));
            }
        }
        IrBinOp::Div => {
            if rc == Some(1) {
                return Some(AlgebraicSimplification::Alias(lhs));
            }
        }
        IrBinOp::Mod => {
            if rc == Some(1) {
                return Some(AlgebraicSimplification::Const(0));
            }
        }
        IrBinOp::BitAnd => {
            if lc == Some(0) || rc == Some(0) {
                return Some(AlgebraicSimplification::Const(0));
            }
            if rc == Some(-1) || lhs == rhs {
                return Some(AlgebraicSimplification::Alias(lhs));
            }
            if lc == Some(-1) {
                return Some(AlgebraicSimplification::Alias(rhs));
            }
        }
        IrBinOp::BitOr => {
            if rc == Some(0) || lhs == rhs {
                return Some(AlgebraicSimplification::Alias(lhs));
            }
            if lc == Some(0) {
                return Some(AlgebraicSimplification::Alias(rhs));
            }
        }
        IrBinOp::BitXor => {
            if rc == Some(0) {
                return Some(AlgebraicSimplification::Alias(lhs));
            }
            if lc == Some(0) {
                return Some(AlgebraicSimplification::Alias(rhs));
            }
            if lhs == rhs {
                return Some(AlgebraicSimplification::Const(0));
            }
        }
        IrBinOp::Shl | IrBinOp::Shr => {
            if rc == Some(0) {
                return Some(AlgebraicSimplification::Alias(lhs));
            }
        }
        IrBinOp::Eq | IrBinOp::Le | IrBinOp::Ge => {
            if lhs == rhs {
                return Some(AlgebraicSimplification::Const(1));
            }
        }
        IrBinOp::Ne | IrBinOp::Lt | IrBinOp::Gt => {
            if lhs == rhs {
                return Some(AlgebraicSimplification::Const(0));
            }
        }
        IrBinOp::Min | IrBinOp::Max => {
            if lhs == rhs {
                return Some(AlgebraicSimplification::Alias(lhs));
            }
        }
        IrBinOp::SatSub => {
            if lhs == rhs {
                return Some(AlgebraicSimplification::Const(0));
            }
        }
        IrBinOp::FAdd
        | IrBinOp::FSub
        | IrBinOp::FMul
        | IrBinOp::FDiv
        | IrBinOp::FEq
        | IrBinOp::FNe
        | IrBinOp::FLt
        | IrBinOp::FLe
        | IrBinOp::FGt
        | IrBinOp::FGe => {}
    }
    None
}

fn fold_and_simplify_func(func: &mut IrFunc) -> bool {
    let mut const_map = collect_consts(func);
    let mut float_map = collect_float_consts(func);
    let mut comparisons = vec![false; func.value_types.len()];
    let mut alias: BTreeMap<ValueId, ValueId> = BTreeMap::new();
    let mut changed = false;

    for b_idx in 0..func.blocks.len() {
        let mut new_insts = Vec::with_capacity(func.blocks[b_idx].insts.len());
        let old_insts = std::mem::take(&mut func.blocks[b_idx].insts);

        for mut inst in old_insts {
            if !alias.is_empty() {
                changed |= rewrite_inst_uses(&mut inst, &alias);
            }

            match inst {
                Inst::ConstInt { dst, val, .. } => {
                    const_map.insert(dst, val);
                    new_insts.push(inst);
                }
                Inst::ConstFloat { dst, bits, .. } => {
                    float_map.insert(dst, bits);
                    new_insts.push(inst);
                }
                Inst::Cast { dst, val, from, to } => {
                    let source = if from.is_float() {
                        float_map.get(&val).map(|&b| b as i64)
                    } else {
                        const_map.get(&val).copied()
                    };
                    if let Some(c) = source {
                        let out = eval_cast(c, from, to);
                        let nan = match to {
                            IrType::F32 => f32::from_bits(out as u32).is_nan(),
                            IrType::F64 => f64::from_bits(out as u64).is_nan(),
                            _ => false,
                        };
                        if to.is_float() && !nan {
                            let bits = out as u64;
                            float_map.insert(dst, bits);
                            new_insts.push(Inst::ConstFloat { dst, bits, ty: to });
                            changed = true;
                            continue;
                        }
                        if !to.is_float() {
                            const_map.insert(dst, out);
                            new_insts.push(Inst::ConstInt {
                                dst,
                                val: out,
                                ty: to,
                            });
                            changed = true;
                            continue;
                        }
                    }
                    new_insts.push(Inst::Cast { dst, val, from, to });
                }
                Inst::BinOp { dst, op, lhs, rhs } if op.is_float() => {
                    let operands = float_map.get(&lhs).zip(float_map.get(&rhs));
                    let folded =
                        operands.and_then(|(&a, &b)| fold_float(op, value_type(func, lhs)?, a, b));
                    match (folded, value_type(func, dst)) {
                        (Some(FoldedFloat::Bits(bits)), Some(ty)) => {
                            float_map.insert(dst, bits);
                            new_insts.push(Inst::ConstFloat { dst, bits, ty });
                            changed = true;
                        }
                        (Some(FoldedFloat::Bool(b)), Some(ty)) => {
                            const_map.insert(dst, b as i64);
                            new_insts.push(Inst::ConstInt {
                                dst,
                                val: b as i64,
                                ty,
                            });
                            changed = true;
                        }
                        _ => new_insts.push(inst),
                    }
                }
                Inst::UnOp {
                    dst,
                    op: IrUnOp::FNeg,
                    val,
                } => match (float_map.get(&val).copied(), value_type(func, dst)) {
                    (Some(c), Some(ty)) => {
                        let sign = if ty == IrType::F32 {
                            1u64 << 31
                        } else {
                            1u64 << 63
                        };
                        let bits = c ^ sign;
                        float_map.insert(dst, bits);
                        new_insts.push(Inst::ConstFloat { dst, bits, ty });
                        changed = true;
                    }
                    _ => new_insts.push(inst),
                },
                Inst::BinOp { dst, op, lhs, rhs } => {
                    let unsigned = value_type(func, lhs).is_some_and(IrType::is_unsigned64);
                    let lc = const_map.get(&lhs).copied();
                    let rc = const_map.get(&rhs).copied();
                    if let (Some(a), Some(b), Some(ty)) = (lc, rc, value_type(func, dst)) {
                        let fold = if unsigned { fold_unsigned } else { fold_binop };
                        if let Some(val) = fold(op, a, b) {
                            const_map.insert(dst, val);
                            new_insts.push(Inst::ConstInt { dst, val, ty });
                            changed = true;
                            continue;
                        }
                    }

                    use IrBinOp::{Eq, Ge, Gt, Le, Lt, Ne};
                    comparisons[dst.0 as usize] = matches!(op, Eq | Ne | Lt | Le | Gt | Ge);
                    let identity = match (op, lc, rc) {
                        (Eq, _, Some(1)) | (Ne, _, Some(0)) => Some(lhs),
                        (Eq, Some(1), _) | (Ne, Some(0), _) => Some(rhs),
                        _ => None,
                    };
                    let simp = identity
                        .filter(|v| comparisons[v.0 as usize])
                        .map(AlgebraicSimplification::Alias)
                        .or_else(|| simplify_binop(op, lhs, rhs, lc, rc));
                    if let Some(simp) = simp {
                        match simp {
                            AlgebraicSimplification::Alias(target) => {
                                let target = resolve_alias(&alias, target);
                                if target != dst
                                    && value_type(func, dst).is_some()
                                    && value_type(func, dst) == value_type(func, target)
                                {
                                    alias.insert(dst, target);
                                    if let Some(&c) = const_map.get(&target) {
                                        const_map.insert(dst, c);
                                    }
                                    changed = true;
                                    continue;
                                }
                            }
                            AlgebraicSimplification::Const(val) => {
                                if let Some(ty) = value_type(func, dst) {
                                    const_map.insert(dst, val);
                                    new_insts.push(Inst::ConstInt { dst, val, ty });
                                    changed = true;
                                    continue;
                                }
                            }
                        }
                    }

                    new_insts.push(Inst::BinOp { dst, op, lhs, rhs });
                }
                Inst::UnOp { dst, op, val } => {
                    if let (Some(&c), Some(ty)) = (const_map.get(&val), value_type(func, dst)) {
                        if let Some(folded) = fold_unop(op, c) {
                            const_map.insert(dst, folded);
                            new_insts.push(Inst::ConstInt {
                                dst,
                                val: folded,
                                ty,
                            });
                            changed = true;
                            continue;
                        }
                    }
                    new_insts.push(Inst::UnOp { dst, op, val });
                }
                Inst::MaskU8 { dst, val } => {
                    if let (Some(&c), Some(ty)) = (const_map.get(&val), value_type(func, dst)) {
                        let folded = c & 0xFF;
                        const_map.insert(dst, folded);
                        new_insts.push(Inst::ConstInt {
                            dst,
                            val: folded,
                            ty,
                        });
                        changed = true;
                        continue;
                    }
                    new_insts.push(Inst::MaskU8 { dst, val });
                }
                other => {
                    new_insts.push(other);
                }
            }
        }

        func.blocks[b_idx].insts = new_insts;
        if !alias.is_empty() {
            changed |= rewrite_term_uses(&mut func.blocks[b_idx].term, &alias);
        }
    }

    changed |= rewrite_func_aliases(func, &alias);
    changed
}

struct SlotAnalysis {
    val_to_slot: BTreeMap<ValueId, SlotId>,
    escaped: BTreeSet<SlotId>,
    read: BTreeSet<SlotId>,
    crosses_boundary: bool,
    indexed_writes: bool,
}

fn analyze_slots(func: &IrFunc) -> SlotAnalysis {
    let mut val_to_slot = BTreeMap::new();
    for block in &func.blocks {
        for inst in &block.insts {
            if let Inst::SlotAddr { dst, slot } = *inst {
                val_to_slot.insert(dst, slot);
            }
        }
    }

    let mut escaped = BTreeSet::new();
    let mut read = BTreeSet::new();
    let mut crosses_boundary = false;

    if val_to_slot.is_empty() {
        return SlotAnalysis {
            val_to_slot,
            escaped,
            read,
            crosses_boundary,
            indexed_writes: false,
        };
    }

    let mut remaining = BTreeMap::new();
    let mut indexed = BTreeSet::new();
    let mut constants = None;
    for inst in func.blocks.iter().flat_map(|block| &block.insts) {
        let Inst::BinOp { dst, op, lhs, rhs } = *inst else {
            continue;
        };
        let (slot, offset) = match (val_to_slot.get(&lhs), val_to_slot.get(&rhs)) {
            (Some(slot), _) => (slot, rhs),
            (_, Some(slot)) => (slot, lhs),
            _ => continue,
        };
        let limit = i64::from(func.slots[slot.0 as usize].size);
        let delta = constants
            .get_or_insert_with(|| collect_consts(func))
            .get(&offset);
        match (op, delta) {
            (IrBinOp::Add | IrBinOp::WrappingAdd, Some(&n)) if (0..limit).contains(&n) => {
                remaining.insert(dst, (limit - n) as i32);
            }
            (IrBinOp::Add | IrBinOp::WrappingAdd, None)
                if func.value_types[dst.0 as usize] == IrType::Ptr =>
            {
                indexed.insert(dst);
            }
            _ => crosses_boundary = true,
        }
    }
    let uses = (!indexed.is_empty()).then(|| func.use_counts());
    let mut clobbers = Vec::new();
    let exceeds = |addr: &ValueId, offset: i32, size: i32| {
        let direct = val_to_slot.get(addr).map(|s| func.slots[s.0 as usize].size);
        direct
            .or_else(|| remaining.get(addr).copied())
            .is_some_and(|limit| {
                offset < 0 || size < 0 || i64::from(offset) + i64::from(size) > i64::from(limit)
            })
    };
    for block in &func.blocks {
        for inst in &block.insts {
            match inst {
                Inst::Load {
                    addr,
                    offset,
                    width,
                    ..
                } => {
                    crosses_boundary |= exceeds(addr, *offset, width.bytes() as i32);
                    if let Some(&slot) = val_to_slot.get(addr) {
                        read.insert(slot);
                    }
                }
                Inst::Store {
                    addr,
                    offset,
                    val,
                    width,
                } => {
                    crosses_boundary |= exceeds(addr, *offset, width.bytes() as i32);
                    if let Some(uses) = &uses {
                        if uses[addr.0 as usize] == 1 && indexed.remove(addr) {
                            clobbers.push(block.id.0 as usize);
                        }
                    }
                    if let Some(&slot) = val_to_slot.get(val) {
                        escaped.insert(slot);
                    }
                }
                _ => {
                    for u in inst.uses() {
                        if let Inst::MemCopy { size, .. } | Inst::MemZero { size, .. } = inst {
                            crosses_boundary |= exceeds(&u, 0, *size);
                        } else if remaining.contains_key(&u)
                            || (matches!(inst, Inst::Cast { .. }) && val_to_slot.contains_key(&u))
                        {
                            crosses_boundary = true;
                        }
                        if let Some(&slot) = val_to_slot.get(&u) {
                            escaped.insert(slot);
                        }
                    }
                }
            }
        }
        for u in block.term.uses() {
            if let Some(&slot) = val_to_slot.get(&u) {
                escaped.insert(slot);
            }
        }
    }

    let mut analysis = SlotAnalysis {
        val_to_slot,
        escaped,
        read,
        crosses_boundary: crosses_boundary || !indexed.is_empty(),
        indexed_writes: !clobbers.is_empty(),
    };
    if analysis.indexed_writes && !analysis.crosses_boundary {
        analysis.exclude_clobbered(func, clobbers);
    }
    analysis
}

impl SlotAnalysis {
    fn pins_frame(&self) -> bool {
        self.crosses_boundary || self.indexed_writes
    }

    fn exclude_clobbered(&mut self, func: &IrFunc, mut pending: Vec<usize>) {
        let mut visited = vec![false; func.blocks.len()];
        while let Some(b) = pending.pop() {
            if std::mem::replace(&mut visited[b], true) {
                continue;
            }
            let block = &func.blocks[b];
            for inst in &block.insts {
                if let Inst::Load { addr, .. } = inst {
                    self.escaped.extend(self.val_to_slot.get(addr));
                }
            }
            pending.extend(block.term.successors().into_iter().map(|id| id.0 as usize));
        }
    }
}

fn width_bytes(width: MemWidth) -> i64 {
    width.bytes() as i64
}

fn width_matches(width: MemWidth, ty: IrType) -> bool {
    matches!(
        (width, ty),
        (MemWidth::I64, IrType::I64 | IrType::Ptr | IrType::Bool)
            | (MemWidth::U64, IrType::U64 | IrType::Usize)
            | (MemWidth::I8, IrType::I8)
            | (MemWidth::U8, IrType::U8)
            | (MemWidth::I16, IrType::I16)
            | (MemWidth::U16, IrType::U16)
            | (MemWidth::I32, IrType::I32)
            | (MemWidth::U32, IrType::U32)
            | (MemWidth::F32, IrType::F32)
            | (MemWidth::F64, IrType::F64)
    )
}

fn ranges_overlap(a_off: i32, a_width: MemWidth, b_off: i32, b_width: MemWidth) -> bool {
    let a_start = a_off as i64;
    let a_end = a_start + width_bytes(a_width);
    let b_start = b_off as i64;
    let b_end = b_start + width_bytes(b_width);
    a_start < b_end && b_start < a_end
}

fn forward_local_stores(func: &mut IrFunc) -> bool {
    let analysis = analyze_slots(func);
    if analysis.pins_frame() || analysis.val_to_slot.is_empty() {
        return false;
    }

    let mut const_map = collect_consts(func);
    let mut alias: BTreeMap<ValueId, ValueId> = BTreeMap::new();
    let mut changed = false;

    for b_idx in 0..func.blocks.len() {
        let mut slot_state: BTreeMap<(SlotId, i32), (MemWidth, ValueId)> = BTreeMap::new();
        let old_insts = std::mem::take(&mut func.blocks[b_idx].insts);
        let mut new_insts = Vec::with_capacity(old_insts.len());

        for mut inst in old_insts {
            if !alias.is_empty() {
                changed |= rewrite_inst_uses(&mut inst, &alias);
            }

            match inst {
                Inst::Store {
                    addr,
                    offset,
                    val,
                    width,
                } => {
                    if let Some(&slot) = analysis.val_to_slot.get(&addr) {
                        if !analysis.escaped.contains(&slot) {
                            slot_state.retain(|&(s, existing_off), &mut (existing_w, _)| {
                                s != slot
                                    || !ranges_overlap(existing_off, existing_w, offset, width)
                            });
                            slot_state.insert((slot, offset), (width, val));
                        } else {
                            slot_state.clear();
                        }
                    } else {
                        slot_state.clear();
                    }
                    new_insts.push(Inst::Store {
                        addr,
                        offset,
                        val,
                        width,
                    });
                }
                Inst::Load {
                    dst,
                    addr,
                    offset,
                    width,
                } => {
                    let stored = analysis
                        .val_to_slot
                        .get(&addr)
                        .filter(|slot| !analysis.escaped.contains(slot))
                        .and_then(|&slot| slot_state.get(&(slot, offset)))
                        .filter(|(stored_width, _)| *stored_width == width);
                    let Some(&(_, stored_val)) = stored else {
                        new_insts.push(inst);
                        continue;
                    };
                    let val = resolve_alias(&alias, stored_val);
                    let ty = func.value_types[dst.0 as usize];
                    if let (MemWidth::U8, Some(&c)) = (width, const_map.get(&val)) {
                        let val = c & 0xFF;
                        const_map.insert(dst, val);
                        new_insts.push(Inst::ConstInt { dst, val, ty });
                    } else if width_matches(width, ty)
                        && val != dst
                        && value_type(func, val) == Some(ty)
                    {
                        if width.bytes() < 8 && !ty.is_float() {
                            new_insts.push(Inst::Cast {
                                dst,
                                val,
                                from: ty,
                                to: ty,
                            });
                        } else {
                            alias.insert(dst, val);
                        }
                    } else {
                        new_insts.push(inst);
                        continue;
                    }
                    changed = true;
                }
                Inst::MemCopy { .. }
                | Inst::MemZero { .. }
                | Inst::Call { .. }
                | Inst::CallTable { .. }
                | Inst::Intrinsic { .. }
                | Inst::ExternCall { .. } => {
                    slot_state.clear();
                    new_insts.push(inst);
                }
                other => {
                    new_insts.push(other);
                }
            }
        }

        func.blocks[b_idx].insts = new_insts;
        if !alias.is_empty() {
            changed |= rewrite_term_uses(&mut func.blocks[b_idx].term, &alias);
        }
    }

    changed |= rewrite_func_aliases(func, &alias);
    changed
}

fn eliminate_dead_slot_stores(func: &mut IrFunc) -> bool {
    let analysis = analyze_slots(func);
    if analysis.pins_frame() || analysis.val_to_slot.is_empty() {
        return false;
    }

    let mut slot_sizes: BTreeMap<SlotId, i32> = BTreeMap::new();
    for slot in &func.slots {
        slot_sizes.insert(slot.id, slot.size);
    }

    let mut changed = false;
    for block in &mut func.blocks {
        let orig_len = block.insts.len();
        block.insts.retain(|inst| {
            if let Inst::Store {
                addr,
                offset,
                width,
                ..
            } = *inst
            {
                if let Some(&slot) = analysis.val_to_slot.get(&addr) {
                    if !analysis.escaped.contains(&slot) && !analysis.read.contains(&slot) {
                        if let Some(&size) = slot_sizes.get(&slot) {
                            if offset >= 0 && (offset as i64) + width_bytes(width) <= size as i64 {
                                return false;
                            }
                        }
                    }
                }
            }
            true
        });
        if block.insts.len() != orig_len {
            changed = true;
        }
    }
    changed
}

fn fold_const_branches(func: &mut IrFunc) -> bool {
    let const_map = collect_consts(func);
    let mut changed = false;

    for block in &mut func.blocks {
        let replacement = match &block.term {
            Terminator::Branch {
                cond,
                then_bb,
                then_args,
                else_bb,
                else_args,
            } => {
                if let Some(&c) = const_map.get(cond) {
                    if c != 0 {
                        Some(Terminator::Jump {
                            target: *then_bb,
                            args: then_args.clone(),
                        })
                    } else {
                        Some(Terminator::Jump {
                            target: *else_bb,
                            args: else_args.clone(),
                        })
                    }
                } else if then_bb == else_bb && then_args == else_args {
                    Some(Terminator::Jump {
                        target: *then_bb,
                        args: then_args.clone(),
                    })
                } else {
                    None
                }
            }
            _ => None,
        };

        if let Some(term) = replacement {
            block.term = term;
            changed = true;
        }
    }

    changed
}

fn remap_edges(term: &mut Terminator, remap: &BTreeMap<BlockId, BlockId>) {
    for_edges(term, |target, _| {
        if let Some(&new) = remap.get(target) {
            *target = new;
        }
    });
}

fn bypass_identity_joins(func: &mut IrFunc) -> bool {
    let mut remap = BTreeMap::new();
    for block in func.blocks.iter().skip(1) {
        let Terminator::Jump { target, args } = &block.term else {
            continue;
        };
        if block.id != *target
            && block.insts.is_empty()
            && block.params.iter().map(|p| p.0).eq(args.iter().copied())
        {
            remap.insert(block.id, *target);
        }
    }
    if remap.is_empty() {
        return false;
    }
    let uses = func.use_counts();
    remap.retain(|id, _| {
        func.blocks[id.0 as usize]
            .params
            .iter()
            .all(|(v, _)| uses[v.0 as usize] == 1)
    });
    for block in &mut func.blocks {
        remap_edges(&mut block.term, &remap);
    }
    !remap.is_empty()
}

fn prune_unreachable_blocks(func: &mut IrFunc) -> bool {
    let n = func.blocks.len();
    if n == 0 {
        return false;
    }

    let mut visited = vec![false; n];
    let mut queue = VecDeque::new();
    visited[0] = true;
    queue.push_back(0usize);

    while let Some(idx) = queue.pop_front() {
        for succ in func.blocks[idx].term.successors() {
            let s_idx = succ.0 as usize;
            if s_idx < n && !visited[s_idx] {
                visited[s_idx] = true;
                queue.push_back(s_idx);
            }
        }
    }

    if visited.iter().all(|&v| v) {
        return false;
    }

    let old_blocks = std::mem::take(&mut func.blocks);
    let mut remap: BTreeMap<BlockId, BlockId> = BTreeMap::new();
    let mut new_blocks = Vec::with_capacity(n);

    for (old_idx, mut block) in old_blocks.into_iter().enumerate() {
        if visited[old_idx] {
            let new_id = BlockId(new_blocks.len() as u32);
            remap.insert(block.id, new_id);
            remap.insert(BlockId(old_idx as u32), new_id);
            block.id = new_id;
            new_blocks.push(block);
        }
    }

    for block in &mut new_blocks {
        remap_edges(&mut block.term, &remap);
    }

    func.blocks = new_blocks;
    true
}

fn merge_single_pred_blocks(func: &mut IrFunc) -> bool {
    let n = func.blocks.len();
    if n <= 1 {
        return false;
    }

    let mut pred_count = vec![0usize; n];
    for block in &func.blocks {
        for succ in block.term.successors() {
            let s_idx = succ.0 as usize;
            if s_idx < n {
                pred_count[s_idx] += 1;
            }
        }
    }

    let mut alias: BTreeMap<ValueId, ValueId> = BTreeMap::new();
    let mut merged_any = false;

    for a in 0..n {
        if a != 0 && pred_count[a] == 0 {
            continue;
        }
        loop {
            let candidate = match &func.blocks[a].term {
                Terminator::Jump { target, args } => {
                    let b = target.0 as usize;
                    if b != 0
                        && b != a
                        && b < n
                        && pred_count[b] == 1
                        && args.len() == func.blocks[b].params.len()
                    {
                        let types_ok = args.iter().zip(func.blocks[b].params.iter()).all(
                            |(&arg, &(param, param_ty))| {
                                let resolved = resolve_alias(&alias, arg);
                                resolved != param
                                    && value_type(func, resolved) == Some(param_ty)
                                    && value_type(func, param) == Some(param_ty)
                            },
                        );
                        if types_ok {
                            Some((b, args.clone()))
                        } else {
                            None
                        }
                    } else {
                        None
                    }
                }
                _ => None,
            };

            let Some((b, args)) = candidate else {
                break;
            };

            let b_params = std::mem::take(&mut func.blocks[b].params);
            for (arg, (param, _)) in args.into_iter().zip(b_params) {
                let resolved = resolve_alias(&alias, arg);
                alias.insert(param, resolved);
            }

            let mut b_insts = std::mem::take(&mut func.blocks[b].insts);
            let b_term = std::mem::replace(&mut func.blocks[b].term, Terminator::Unreachable);
            func.blocks[a].insts.append(&mut b_insts);
            func.blocks[a].term = b_term;
            pred_count[b] = 0;
            merged_any = true;
        }
    }

    if merged_any {
        rewrite_func_aliases(func, &alias);
    }
    merged_any
}

fn may_trap(inst: &Inst) -> bool {
    matches!(
        inst,
        Inst::BinOp {
            op: IrBinOp::Add
                | IrBinOp::Sub
                | IrBinOp::Mul
                | IrBinOp::Div
                | IrBinOp::Mod
                | IrBinOp::Shl
                | IrBinOp::Shr,
            ..
        } | Inst::UnOp {
            op: IrUnOp::Neg,
            ..
        }
    )
}

fn is_removable(inst: &Inst) -> bool {
    inst.is_pure() && !may_trap(inst)
}

fn eliminate_dead_pure_insts(func: &mut IrFunc) -> bool {
    let mut producers = vec![None; func.value_types.len()];
    let mut live = vec![false; func.value_types.len()];
    let mut pending = Vec::new();
    for block in &func.blocks {
        pending.extend(block.term.uses());
        for inst in &block.insts {
            if is_removable(inst) {
                for dst in inst.defs() {
                    producers[dst.0 as usize] = Some(inst);
                }
            } else {
                pending.extend(inst.uses());
            }
        }
    }
    while let Some(ValueId(id)) = pending.pop() {
        if let Some(inst) = producers[id as usize].take() {
            live[id as usize] = true;
            pending.extend(inst.uses());
        }
    }
    let mut changed = false;
    for block in &mut func.blocks {
        let before = block.insts.len();
        block
            .insts
            .retain(|inst| !is_removable(inst) || inst.defs().iter().any(|d| live[d.0 as usize]));
        changed |= before != block.insts.len();
    }
    changed
}

fn detect_leaf_const_ret(func: &IrFunc) -> Option<i64> {
    if func.blocks.len() != 1
        || !func.params.is_empty()
        || !matches!(func.ret_ty, IrRetTy::Scalar(_))
    {
        return None;
    }

    let bb0 = &func.blocks[0];
    if !bb0.params.is_empty() || !bb0.insts.iter().all(is_removable) {
        return None;
    }

    let Terminator::Return {
        val: Some(ret_val),
        len: None,
    } = bb0.term
    else {
        return None;
    };

    for inst in &bb0.insts {
        if let Inst::ConstInt { dst, val, .. } = *inst {
            if dst == ret_val {
                return Some(val);
            }
        }
    }
    None
}

#[cfg(test)]
pub(crate) fn check_stages(input: &IrModule, mut check: impl FnMut(&str, &IrModule)) {
    let mut module = input.clone();
    let stable = single_threaded(input);
    inline::run(&mut module, stable);
    check("inlining", &module);
    for func in &mut module.functions {
        prune_unreachable_blocks(func);
        promote::fold_addresses(func, &ControlFlow::new(func), stable);
        let slots = analyze_slots(func);
        if !slots.crosses_boundary {
            let compact = !slots.indexed_writes;
            promote::run(func, &ControlFlow::new(func), slots);
            if compact {
                promote::compact_slots(func);
            }
        }
    }
    word_ir::live::reindex(&mut module).unwrap();
    check("mem2reg", &module);
    for func in &mut module.functions {
        cse::simplify_params(func);
        strength::run(func, &ControlFlow::new(func));
    }
    check("strength reduction", &module);
    for func in &mut module.functions {
        if !analyze_slots(func).crosses_boundary {
            loops::run(func, &ControlFlow::new(func), stable);
        }
    }
    check("LICM", &module);
    for func in &mut module.functions {
        cse::run(func, &ControlFlow::new(func), stable);
    }
    check("CSE", &module);
    for func in &mut module.functions {
        if !analyze_slots(func).crosses_boundary {
            thread::run(func, &ControlFlow::new(func));
        }
    }
    check("jump threading", &module);
    for func in &mut module.functions {
        comparison::run(func, &ControlFlow::new(func));
    }
    check("integer comparisons", &module);
    for func in &mut module.functions {
        if !analyze_slots(func).crosses_boundary {
            unroll::run(func, &ControlFlow::new(func));
        }
    }
    check("loop unrolling", &module);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testkit::*;
    use word_ir::ir::{BasicBlock, FuncId, IrParam, StackSlot};

    #[test]
    fn inline_scalar_update_promotes_the_callers_cursor() {
        let caller = func(
            &[WORD, IrType::Ptr, WORD],
            WORD,
            &[8],
            vec![block(
                0,
                vec![
                    slot_addr(3),
                    store(3, 0),
                    call(4, 1, &[3, 1, 2]),
                    load(5, 3),
                ],
                ret(5),
            )],
            vec![WORD, IrType::Ptr, WORD, IrType::Ptr, WORD, WORD],
        );
        let helper = make_func(
            vec![
                IrParam::Scalar {
                    name: "pos".into(),
                    val: ValueId(0),
                    ty: IrType::Ptr,
                },
                IrParam::Slice {
                    name: "s".into(),
                    ptr: ValueId(1),
                    len: ValueId(2),
                },
            ],
            IrRetTy::Scalar(WORD),
            vec![],
            vec![block(
                0,
                vec![load(3, 0), bin(4, IrBinOp::WrappingAdd, 3, 2), store(0, 4)],
                ret(3),
            )],
            vec![IrType::Ptr, IrType::Ptr, WORD, WORD, WORD],
        );
        let opt = assert_same_behaviour(
            &empty_module(vec![caller, named(helper, 1, "advance")]),
            &[&[0, 0, 0], &[5, 0, 7], &[i64::MAX, 0, 1]],
        );
        assert!(opt.functions[0].slots.is_empty());
        assert_eq!(
            (
                loads(&opt),
                stores(&opt),
                count(&opt, |i| matches!(i, Inst::Call { .. }))
            ),
            (0, 0, 0)
        );
    }

    #[test]
    fn scalarizes_the_last_word_of_a_private_large_copy() {
        for size in [72, 96] {
            let m = single(
                &[WORD],
                WORD,
                &[size, size],
                vec![
                    addr_of(1, 0),
                    addr_of(2, 1),
                    Inst::MemZero {
                        dst: ValueId(1),
                        size,
                    },
                    store_at(1, size - 8, 0, MemWidth::I64),
                    Inst::MemCopy {
                        dst: ValueId(2),
                        src: ValueId(1),
                        size,
                    },
                    load_at(3, 2, size - 8, MemWidth::I64),
                ],
                3,
                vec![WORD, IrType::Ptr, IrType::Ptr, WORD],
            );
            let opt = check(&m, &unary_args(&EDGES));
            assert!(opt.functions[0].slots.is_empty());
            assert_eq!(returned(&opt), ValueId(0));
        }
    }

    #[test]
    fn forwards_a_private_return_buffer_beside_a_scalar_slot() {
        let ptr = IrType::Ptr;
        let mut f = func(
            &[ptr, WORD],
            WORD,
            &[8, 72],
            vec![block(
                0,
                vec![
                    addr_of(2, 0),
                    store(2, 1),
                    Inst::SRetAddr { dst: ValueId(3) },
                    load(4, 2),
                    bin(5, IrBinOp::Add, 0, 4),
                    addr_of(6, 1),
                    Inst::MemCopy {
                        dst: ValueId(6),
                        src: ValueId(5),
                        size: 72,
                    },
                    Inst::MemCopy {
                        dst: ValueId(3),
                        src: ValueId(6),
                        size: 72,
                    },
                ],
                Terminator::Return {
                    val: None,
                    len: None,
                },
            )],
            vec![ptr, WORD, ptr, ptr, WORD, ptr, ptr],
        );
        f.ret_ty = IrRetTy::SRet(72);
        let mut m = empty_module(vec![f]);
        optimize_and_verify(&mut m);
        assert!(m.functions[0].slots.is_empty());
        assert_eq!(
            count(&m, |i| matches!(i, Inst::MemCopy { size: 72, .. })),
            1
        );
        assert_eq!((loads(&m), stores(&m)), (0, 0));
    }

    #[test]
    fn reversed_bounds_are_known_only_on_the_dominating_edge() {
        let m = empty_module(vec![func(
            &[WORD, WORD],
            WORD,
            &[],
            vec![
                block(
                    0,
                    vec![bin(2, IrBinOp::Lt, 0, 1)],
                    branch(2, 1, &[], 2, &[]),
                ),
                block(
                    1,
                    vec![bin(3, IrBinOp::Le, 1, 0)],
                    branch(3, 3, &[], 4, &[]),
                ),
                block(
                    2,
                    vec![bin(4, IrBinOp::Ge, 0, 1)],
                    branch(4, 5, &[], 3, &[]),
                ),
                block(3, vec![constant(5, -1)], ret(5)),
                block(4, vec![], ret(0)),
                block(5, vec![], ret(1)),
            ],
            vec![WORD, WORD, IrType::Bool, IrType::Bool, IrType::Bool, WORD],
        )]);
        let opt = check(&m, &binary_args(&EDGES, &EDGES));
        assert_eq!(binops(&opt), [IrBinOp::Lt]);
    }

    #[test]
    fn folds_arithmetic_and_sets_leaf_const_ret() {
        let f = make_func(
            vec![],
            IrRetTy::Scalar(IrType::I64),
            vec![],
            vec![BasicBlock {
                id: BlockId(0),
                params: vec![],
                insts: vec![
                    Inst::ConstInt {
                        dst: ValueId(0),
                        val: 20,
                        ty: IrType::I64,
                    },
                    Inst::ConstInt {
                        dst: ValueId(1),
                        val: 22,
                        ty: IrType::I64,
                    },
                    Inst::BinOp {
                        dst: ValueId(2),
                        op: IrBinOp::Add,
                        lhs: ValueId(0),
                        rhs: ValueId(1),
                    },
                ],
                term: Terminator::Return {
                    val: Some(ValueId(2)),
                    len: None,
                },
            }],
            vec![IrType::I64, IrType::I64, IrType::I64],
        );
        let mut m = empty_module(vec![f]);
        optimize_and_verify(&mut m);
        assert_eq!(m.functions[0].leaf_const_ret, Some(42));
        assert_eq!(
            m.functions[0].blocks[0].insts,
            vec![Inst::ConstInt {
                dst: ValueId(2),
                val: 42,
                ty: IrType::I64,
            }]
        );
    }

    #[test]
    fn preserves_overflow_div_zero_and_oob_shifts() {
        let f = make_func(
            vec![],
            IrRetTy::Scalar(IrType::I64),
            vec![],
            vec![BasicBlock {
                id: BlockId(0),
                params: vec![],
                insts: vec![
                    Inst::ConstInt {
                        dst: ValueId(0),
                        val: i64::MAX,
                        ty: IrType::I64,
                    },
                    Inst::ConstInt {
                        dst: ValueId(1),
                        val: 1,
                        ty: IrType::I64,
                    },
                    Inst::BinOp {
                        dst: ValueId(2),
                        op: IrBinOp::Add,
                        lhs: ValueId(0),
                        rhs: ValueId(1),
                    },
                    Inst::ConstInt {
                        dst: ValueId(3),
                        val: 0,
                        ty: IrType::I64,
                    },
                    Inst::BinOp {
                        dst: ValueId(4),
                        op: IrBinOp::Div,
                        lhs: ValueId(1),
                        rhs: ValueId(3),
                    },
                    Inst::ConstInt {
                        dst: ValueId(5),
                        val: 64,
                        ty: IrType::I64,
                    },
                    Inst::BinOp {
                        dst: ValueId(6),
                        op: IrBinOp::Shl,
                        lhs: ValueId(1),
                        rhs: ValueId(5),
                    },
                    Inst::BinOp {
                        dst: ValueId(7),
                        op: IrBinOp::BitXor,
                        lhs: ValueId(2),
                        rhs: ValueId(4),
                    },
                    Inst::BinOp {
                        dst: ValueId(8),
                        op: IrBinOp::BitXor,
                        lhs: ValueId(7),
                        rhs: ValueId(6),
                    },
                ],
                term: Terminator::Return {
                    val: Some(ValueId(8)),
                    len: None,
                },
            }],
            vec![IrType::I64; 9],
        );
        let mut m = empty_module(vec![f]);
        optimize_and_verify(&mut m);
        assert_eq!(m.functions[0].leaf_const_ret, None);
        assert!(m.functions[0].blocks[0].insts.iter().any(|i| matches!(
            i,
            Inst::BinOp {
                op: IrBinOp::Add,
                ..
            }
        )));
        assert!(m.functions[0].blocks[0].insts.iter().any(|i| matches!(
            i,
            Inst::BinOp {
                op: IrBinOp::Div,
                ..
            }
        )));
        assert!(m.functions[0].blocks[0].insts.iter().any(|i| matches!(
            i,
            Inst::BinOp {
                op: IrBinOp::Shl,
                ..
            }
        )));
    }

    #[test]
    fn folds_wrapping_typed_shr_satsub_unop_and_mask() {
        assert_eq!(
            fold_binop(IrBinOp::WrappingAdd, i64::MAX, 1),
            Some(i64::MIN)
        );
        assert_eq!(
            fold_binop(IrBinOp::WrappingSub, i64::MIN, 1),
            Some(i64::MAX)
        );
        assert_eq!(fold_binop(IrBinOp::WrappingMul, i64::MAX, 2), Some(-2));
        assert_eq!(fold_binop(IrBinOp::Shr, -1, 1), Some(-1));
        assert_eq!(fold_unsigned(IrBinOp::Shr, -1, 1), Some(i64::MAX));
        assert_eq!(fold_binop(IrBinOp::Shr, 16, -1), None);
        assert_eq!(fold_binop(IrBinOp::Shr, 16, 64), None);
        assert_eq!(fold_binop(IrBinOp::Div, i64::MIN, -1), None);
        assert_eq!(fold_binop(IrBinOp::Mod, i64::MIN, -1), None);
        assert_eq!(fold_binop(IrBinOp::SatSub, 3, 10), Some(0));
        assert_eq!(fold_binop(IrBinOp::SatSub, 10, 3), Some(7));
        assert_eq!(fold_binop(IrBinOp::SatSub, -5, 1), Some(0));
        assert_eq!(fold_unop(IrUnOp::Neg, i64::MIN), None);
        assert_eq!(fold_unop(IrUnOp::Neg, 5), Some(-5));
        assert_eq!(fold_unop(IrUnOp::Not, 0), Some(1));
        assert_eq!(fold_unop(IrUnOp::Not, 7), Some(0));

        let f = make_func(
            vec![],
            IrRetTy::Scalar(IrType::U8),
            vec![],
            vec![BasicBlock {
                id: BlockId(0),
                params: vec![],
                insts: vec![
                    Inst::ConstInt {
                        dst: ValueId(0),
                        val: 300,
                        ty: IrType::I64,
                    },
                    Inst::MaskU8 {
                        dst: ValueId(1),
                        val: ValueId(0),
                    },
                ],
                term: Terminator::Return {
                    val: Some(ValueId(1)),
                    len: None,
                },
            }],
            vec![IrType::I64, IrType::U8],
        );
        let mut m = empty_module(vec![f]);
        optimize_and_verify(&mut m);
        assert_eq!(m.functions[0].leaf_const_ret, Some(44));
    }

    #[test]
    fn simplifies_algebraic_identities_and_zero_absorbers() {
        let f = make_func(
            vec![IrParam::Scalar {
                name: "x".to_string(),
                val: ValueId(0),
                ty: IrType::I64,
            }],
            IrRetTy::Scalar(IrType::I64),
            vec![],
            vec![BasicBlock {
                id: BlockId(0),
                params: vec![],
                insts: vec![
                    Inst::ConstInt {
                        dst: ValueId(1),
                        val: 0,
                        ty: IrType::I64,
                    },
                    Inst::ConstInt {
                        dst: ValueId(2),
                        val: 1,
                        ty: IrType::I64,
                    },
                    Inst::BinOp {
                        dst: ValueId(3),
                        op: IrBinOp::Add,
                        lhs: ValueId(0),
                        rhs: ValueId(1),
                    },
                    Inst::BinOp {
                        dst: ValueId(4),
                        op: IrBinOp::Mul,
                        lhs: ValueId(3),
                        rhs: ValueId(2),
                    },
                    Inst::BinOp {
                        dst: ValueId(5),
                        op: IrBinOp::BitOr,
                        lhs: ValueId(1),
                        rhs: ValueId(4),
                    },
                    Inst::BinOp {
                        dst: ValueId(6),
                        op: IrBinOp::Shl,
                        lhs: ValueId(5),
                        rhs: ValueId(1),
                    },
                    Inst::BinOp {
                        dst: ValueId(7),
                        op: IrBinOp::Shr,
                        lhs: ValueId(6),
                        rhs: ValueId(1),
                    },
                    Inst::BinOp {
                        dst: ValueId(8),
                        op: IrBinOp::BitXor,
                        lhs: ValueId(7),
                        rhs: ValueId(1),
                    },
                    Inst::BinOp {
                        dst: ValueId(9),
                        op: IrBinOp::Sub,
                        lhs: ValueId(8),
                        rhs: ValueId(1),
                    },
                    Inst::BinOp {
                        dst: ValueId(10),
                        op: IrBinOp::Mul,
                        lhs: ValueId(0),
                        rhs: ValueId(1),
                    },
                    Inst::BinOp {
                        dst: ValueId(11),
                        op: IrBinOp::BitAnd,
                        lhs: ValueId(0),
                        rhs: ValueId(1),
                    },
                    Inst::BinOp {
                        dst: ValueId(12),
                        op: IrBinOp::Add,
                        lhs: ValueId(9),
                        rhs: ValueId(10),
                    },
                    Inst::BinOp {
                        dst: ValueId(13),
                        op: IrBinOp::Add,
                        lhs: ValueId(11),
                        rhs: ValueId(12),
                    },
                ],
                term: Terminator::Return {
                    val: Some(ValueId(13)),
                    len: None,
                },
            }],
            vec![IrType::I64; 14],
        );
        let mut m = empty_module(vec![f]);
        optimize_and_verify(&mut m);
        assert!(m.functions[0].blocks[0].insts.is_empty());
        assert_eq!(
            m.functions[0].blocks[0].term,
            Terminator::Return {
                val: Some(ValueId(0)),
                len: None,
            }
        );
        assert_eq!(m.functions[0].leaf_const_ret, None);
    }

    #[test]
    fn folds_const_branch_prunes_dead_intrinsic_and_merges() {
        let f = make_func(
            vec![],
            IrRetTy::Scalar(IrType::I64),
            vec![],
            vec![
                BasicBlock {
                    id: BlockId(0),
                    params: vec![],
                    insts: vec![Inst::ConstInt {
                        dst: ValueId(0),
                        val: 1,
                        ty: IrType::Bool,
                    }],
                    term: Terminator::Branch {
                        cond: ValueId(0),
                        then_bb: BlockId(1),
                        then_args: vec![],
                        else_bb: BlockId(2),
                        else_args: vec![],
                    },
                },
                BasicBlock {
                    id: BlockId(1),
                    params: vec![],
                    insts: vec![Inst::ConstInt {
                        dst: ValueId(1),
                        val: 77,
                        ty: IrType::I64,
                    }],
                    term: Terminator::Jump {
                        target: BlockId(3),
                        args: vec![ValueId(1)],
                    },
                },
                BasicBlock {
                    id: BlockId(2),
                    params: vec![],
                    insts: vec![
                        Inst::ConstInt {
                            dst: ValueId(2),
                            val: 99,
                            ty: IrType::I64,
                        },
                        Inst::Intrinsic {
                            dst: Some(ValueId(3)),
                            dst_len: None,
                            kind: IntrinsicKind::IoPrintI64,
                            args: vec![ValueId(2)],
                        },
                    ],
                    term: Terminator::Jump {
                        target: BlockId(3),
                        args: vec![ValueId(2)],
                    },
                },
                BasicBlock {
                    id: BlockId(3),
                    params: vec![(ValueId(4), IrType::I64)],
                    insts: vec![],
                    term: Terminator::Return {
                        val: Some(ValueId(4)),
                        len: None,
                    },
                },
            ],
            vec![
                IrType::Bool,
                IrType::I64,
                IrType::I64,
                IrType::I64,
                IrType::I64,
            ],
        );
        let mut m = empty_module(vec![f]);
        assert!(m.used_intrinsics.contains(&IntrinsicKind::IoPrintI64));
        optimize_and_verify(&mut m);
        assert_eq!(m.functions[0].blocks.len(), 1);
        assert_eq!(m.functions[0].blocks[0].id, BlockId(0));
        assert_eq!(m.functions[0].leaf_const_ret, Some(77));
        assert!(!m.used_intrinsics.contains(&IntrinsicKind::IoPrintI64));
    }

    #[test]
    fn prunes_unreachable_blocks_and_remaps_ids() {
        let f = make_func(
            vec![IrParam::Scalar {
                name: "cond".to_string(),
                val: ValueId(0),
                ty: IrType::Bool,
            }],
            IrRetTy::Scalar(IrType::I64),
            vec![],
            vec![
                BasicBlock {
                    id: BlockId(0),
                    params: vec![],
                    insts: vec![],
                    term: Terminator::Branch {
                        cond: ValueId(0),
                        then_bb: BlockId(2),
                        then_args: vec![],
                        else_bb: BlockId(4),
                        else_args: vec![],
                    },
                },
                BasicBlock {
                    id: BlockId(1),
                    params: vec![],
                    insts: vec![],
                    term: Terminator::Unreachable,
                },
                BasicBlock {
                    id: BlockId(2),
                    params: vec![],
                    insts: vec![Inst::ConstInt {
                        dst: ValueId(1),
                        val: 10,
                        ty: IrType::I64,
                    }],
                    term: Terminator::Return {
                        val: Some(ValueId(1)),
                        len: None,
                    },
                },
                BasicBlock {
                    id: BlockId(3),
                    params: vec![],
                    insts: vec![],
                    term: Terminator::Unreachable,
                },
                BasicBlock {
                    id: BlockId(4),
                    params: vec![],
                    insts: vec![Inst::ConstInt {
                        dst: ValueId(2),
                        val: 20,
                        ty: IrType::I64,
                    }],
                    term: Terminator::Return {
                        val: Some(ValueId(2)),
                        len: None,
                    },
                },
            ],
            vec![IrType::Bool, IrType::I64, IrType::I64],
        );
        let mut m = empty_module(vec![f]);
        optimize_and_verify(&mut m);
        assert_eq!(m.functions[0].blocks.len(), 3);
        for (i, bb) in m.functions[0].blocks.iter().enumerate() {
            assert_eq!(bb.id, BlockId(i as u32));
        }
    }

    #[test]
    fn forwards_local_slot_store_to_load_and_sets_leaf_const_ret() {
        let f = make_func(
            vec![],
            IrRetTy::Scalar(IrType::I64),
            vec![
                StackSlot {
                    id: SlotId(0),
                    size: 8,
                    align: 8,
                },
                StackSlot {
                    id: SlotId(1),
                    size: 8,
                    align: 8,
                },
            ],
            vec![BasicBlock {
                id: BlockId(0),
                params: vec![],
                insts: vec![
                    Inst::ConstInt {
                        dst: ValueId(0),
                        val: 20,
                        ty: IrType::I64,
                    },
                    Inst::SlotAddr {
                        dst: ValueId(1),
                        slot: SlotId(0),
                    },
                    Inst::Store {
                        addr: ValueId(1),
                        offset: 0,
                        val: ValueId(0),
                        width: MemWidth::I64,
                    },
                    Inst::ConstInt {
                        dst: ValueId(2),
                        val: 22,
                        ty: IrType::I64,
                    },
                    Inst::SlotAddr {
                        dst: ValueId(3),
                        slot: SlotId(1),
                    },
                    Inst::Store {
                        addr: ValueId(3),
                        offset: 0,
                        val: ValueId(2),
                        width: MemWidth::I64,
                    },
                    Inst::Load {
                        dst: ValueId(4),
                        addr: ValueId(1),
                        offset: 0,
                        width: MemWidth::I64,
                    },
                    Inst::Load {
                        dst: ValueId(5),
                        addr: ValueId(3),
                        offset: 0,
                        width: MemWidth::I64,
                    },
                    Inst::BinOp {
                        dst: ValueId(6),
                        op: IrBinOp::Add,
                        lhs: ValueId(4),
                        rhs: ValueId(5),
                    },
                ],
                term: Terminator::Return {
                    val: Some(ValueId(6)),
                    len: None,
                },
            }],
            vec![
                IrType::I64,
                IrType::Ptr,
                IrType::I64,
                IrType::Ptr,
                IrType::I64,
                IrType::I64,
                IrType::I64,
            ],
        );
        let mut m = empty_module(vec![f]);
        optimize_and_verify(&mut m);
        assert_eq!(m.functions[0].leaf_const_ret, Some(42));
        assert_eq!(m.functions[0].blocks[0].insts.len(), 1);
    }

    #[test]
    fn does_not_forward_across_intrinsic_or_partial_overlap() {
        let f = make_func(
            vec![],
            IrRetTy::Scalar(IrType::I64),
            vec![
                StackSlot {
                    id: SlotId(0),
                    size: 16,
                    align: 8,
                },
                StackSlot {
                    id: SlotId(1),
                    size: 8,
                    align: 8,
                },
            ],
            vec![BasicBlock {
                id: BlockId(0),
                params: vec![],
                insts: vec![
                    Inst::ConstInt {
                        dst: ValueId(0),
                        val: 42,
                        ty: IrType::I64,
                    },
                    Inst::SlotAddr {
                        dst: ValueId(1),
                        slot: SlotId(0),
                    },
                    Inst::Store {
                        addr: ValueId(1),
                        offset: 0,
                        val: ValueId(0),
                        width: MemWidth::I64,
                    },
                    Inst::Intrinsic {
                        dst: Some(ValueId(2)),
                        dst_len: None,
                        kind: IntrinsicKind::IoPrintI64,
                        args: vec![ValueId(0)],
                    },
                    Inst::Load {
                        dst: ValueId(3),
                        addr: ValueId(1),
                        offset: 0,
                        width: MemWidth::I64,
                    },
                    Inst::SlotAddr {
                        dst: ValueId(4),
                        slot: SlotId(1),
                    },
                    Inst::Store {
                        addr: ValueId(4),
                        offset: 0,
                        val: ValueId(0),
                        width: MemWidth::I64,
                    },
                    Inst::Store {
                        addr: ValueId(4),
                        offset: 1,
                        val: ValueId(0),
                        width: MemWidth::U8,
                    },
                    Inst::Load {
                        dst: ValueId(5),
                        addr: ValueId(4),
                        offset: 0,
                        width: MemWidth::I64,
                    },
                    Inst::BinOp {
                        dst: ValueId(6),
                        op: IrBinOp::Add,
                        lhs: ValueId(3),
                        rhs: ValueId(5),
                    },
                ],
                term: Terminator::Return {
                    val: Some(ValueId(6)),
                    len: None,
                },
            }],
            vec![
                IrType::I64,
                IrType::Ptr,
                IrType::I64,
                IrType::I64,
                IrType::Ptr,
                IrType::I64,
                IrType::I64,
            ],
        );
        let m = check(&empty_module(vec![f]), &[vec![]]);
        assert_eq!(m.functions[0].leaf_const_ret, None);
        let loads = m.functions[0].blocks[0]
            .insts
            .iter()
            .filter(|i| matches!(i, Inst::Load { .. }))
            .count();
        assert_eq!(loads, 2);
    }

    #[test]
    fn preserves_loop_ssa_and_block_params() {
        let f = make_func(
            vec![IrParam::Scalar {
                name: "n".to_string(),
                val: ValueId(0),
                ty: IrType::I64,
            }],
            IrRetTy::Scalar(IrType::I64),
            vec![],
            vec![
                BasicBlock {
                    id: BlockId(0),
                    params: vec![],
                    insts: vec![Inst::ConstInt {
                        dst: ValueId(1),
                        val: 0,
                        ty: IrType::I64,
                    }],
                    term: Terminator::Jump {
                        target: BlockId(1),
                        args: vec![ValueId(1)],
                    },
                },
                BasicBlock {
                    id: BlockId(1),
                    params: vec![(ValueId(2), IrType::I64)],
                    insts: vec![Inst::BinOp {
                        dst: ValueId(3),
                        op: IrBinOp::Lt,
                        lhs: ValueId(2),
                        rhs: ValueId(0),
                    }],
                    term: Terminator::Branch {
                        cond: ValueId(3),
                        then_bb: BlockId(2),
                        then_args: vec![],
                        else_bb: BlockId(3),
                        else_args: vec![],
                    },
                },
                BasicBlock {
                    id: BlockId(2),
                    params: vec![],
                    insts: vec![
                        Inst::ConstInt {
                            dst: ValueId(4),
                            val: 1,
                            ty: IrType::I64,
                        },
                        Inst::BinOp {
                            dst: ValueId(5),
                            op: IrBinOp::Add,
                            lhs: ValueId(2),
                            rhs: ValueId(4),
                        },
                    ],
                    term: Terminator::Jump {
                        target: BlockId(1),
                        args: vec![ValueId(5)],
                    },
                },
                BasicBlock {
                    id: BlockId(3),
                    params: vec![],
                    insts: vec![],
                    term: Terminator::Return {
                        val: Some(ValueId(2)),
                        len: None,
                    },
                },
            ],
            vec![
                IrType::I64,
                IrType::I64,
                IrType::I64,
                IrType::Bool,
                IrType::I64,
                IrType::I64,
            ],
        );
        let mut m = empty_module(vec![f]);
        optimize_and_verify(&mut m);
        assert_eq!(m.functions[0].leaf_const_ret, None);
        assert_eq!(m.functions[0].blocks.len(), 4);
    }

    #[test]
    fn folds_non_rpo_blocks_and_clears_stale_leaf_const_ret() {
        let mut f = make_func(
            vec![IrParam::Scalar {
                name: "x".to_string(),
                val: ValueId(0),
                ty: IrType::I64,
            }],
            IrRetTy::Scalar(IrType::I64),
            vec![],
            vec![
                BasicBlock {
                    id: BlockId(0),
                    params: vec![],
                    insts: vec![],
                    term: Terminator::Jump {
                        target: BlockId(2),
                        args: vec![],
                    },
                },
                BasicBlock {
                    id: BlockId(1),
                    params: vec![],
                    insts: vec![
                        Inst::BinOp {
                            dst: ValueId(3),
                            op: IrBinOp::Add,
                            lhs: ValueId(1),
                            rhs: ValueId(2),
                        },
                        Inst::BinOp {
                            dst: ValueId(4),
                            op: IrBinOp::Add,
                            lhs: ValueId(0),
                            rhs: ValueId(3),
                        },
                    ],
                    term: Terminator::Return {
                        val: Some(ValueId(4)),
                        len: None,
                    },
                },
                BasicBlock {
                    id: BlockId(2),
                    params: vec![],
                    insts: vec![
                        Inst::ConstInt {
                            dst: ValueId(1),
                            val: 3,
                            ty: IrType::I64,
                        },
                        Inst::ConstInt {
                            dst: ValueId(2),
                            val: -3,
                            ty: IrType::I64,
                        },
                    ],
                    term: Terminator::Jump {
                        target: BlockId(1),
                        args: vec![],
                    },
                },
            ],
            vec![IrType::I64; 5],
        );
        f.leaf_const_ret = Some(999);
        let mut m = empty_module(vec![f]);
        optimize_and_verify(&mut m);
        assert_eq!(m.functions[0].leaf_const_ret, None);
        assert_eq!(m.functions[0].blocks.len(), 1);
        assert!(m.functions[0].blocks[0].insts.is_empty());
        assert_eq!(
            m.functions[0].blocks[0].term,
            Terminator::Return {
                val: Some(ValueId(0)),
                len: None,
            }
        );
    }

    fn thread_target(id: u32) -> IrFunc {
        let mut f = make_func(
            vec![IrParam::Scalar {
                name: "cell".to_string(),
                val: ValueId(0),
                ty: IrType::Ptr,
            }],
            IrRetTy::Scalar(WORD),
            vec![],
            vec![block(0, vec![constant(1, 7)], ret(1))],
            vec![IrType::Ptr, WORD],
        );
        f.id = FuncId(id);
        f.name = "thread$work".to_string();
        f.is_pub = false;
        f
    }

    fn func_addr(dst: u32, func: u32) -> Inst {
        Inst::FuncAddr {
            dst: ValueId(dst),
            func: FuncId(func),
        }
    }

    fn barriers() -> Vec<(IntrinsicKind, Vec<u32>, bool)> {
        use IntrinsicKind as K;
        vec![
            (K::MemMove, vec![0, 0, 0], false),
            (K::Trap, vec![], false),
            (K::AtomicLoad, vec![0], true),
            (K::AtomicStore, vec![0, 0], false),
            (K::AtomicCas, vec![0, 0, 0], true),
            (K::AtomicFetchAdd, vec![0, 0], true),
            (K::SyncWait, vec![0, 0], false),
            (K::SyncWakeOne, vec![0], false),
            (K::ThreadSpawn, vec![0, 0], true),
            (K::ThreadJoin, vec![0], true),
            (K::OsExit, vec![0], false),
            (K::OsSyscall6, vec![0; 7], true),
        ]
    }

    #[test]
    fn keeps_every_thread_and_memory_intrinsic_in_order() {
        let mut insts = vec![constant(0, 0)];
        let mut types = vec![WORD];
        for (kind, args, has_dst) in barriers() {
            for _ in 0..2 {
                let dst = has_dst.then(|| {
                    types.push(WORD);
                    types.len() as u32 - 1
                });
                insts.push(intrinsic(kind, dst, &args));
            }
        }
        let mut m = one_block(insts.clone(), 0, types);
        optimize_and_verify(&mut m);
        assert_eq!(m.functions[0].blocks[0].insts, insts);
        assert_eq!(m.used_intrinsics.len(), barriers().len());
        assert_eq!(m.functions[0].leaf_const_ret, None);
    }

    fn loads_after_private_store(between: Option<Inst>, extra: &[IrType]) -> usize {
        let mut insts = vec![constant(0, 0), slot_addr(1), store(1, 0)];
        insts.extend(between);
        insts.push(load(2, 1));
        let mut types = vec![WORD, IrType::Ptr, WORD];
        types.extend_from_slice(extra);
        let mut m = single(&[], WORD, &[16], insts, 2, types);
        optimize_and_verify(&mut m);
        m.functions[0].blocks[0]
            .insts
            .iter()
            .filter(|i| matches!(i, Inst::Load { .. }))
            .count()
    }

    #[test]
    fn barriers_invalidate_store_to_load_forwarding() {
        assert_eq!(loads_after_private_store(None, &[]), 0);
        for (kind, args, has_dst) in barriers() {
            let extra: &[IrType] = if has_dst { &[WORD] } else { &[] };
            let barrier = intrinsic(kind, has_dst.then_some(3), &args);
            assert_eq!(
                loads_after_private_store(Some(barrier), extra),
                1,
                "{kind:?}"
            );
        }
    }

    #[test]
    fn call_invalidates_store_to_load_forwarding() {
        let caller = make_func(
            vec![],
            IrRetTy::Scalar(WORD),
            word_slot(),
            vec![block(
                0,
                vec![
                    constant(0, 0),
                    slot_addr(1),
                    store(1, 0),
                    Inst::Call {
                        dst: Some(ValueId(3)),
                        dst_len: None,
                        callee: FuncId(1),
                        args: vec![ValueId(1)],
                        sret: None,
                    },
                    load(2, 1),
                ],
                ret(2),
            )],
            vec![WORD, IrType::Ptr, WORD, WORD],
        );
        let mut m = empty_module(vec![caller, thread_target(1)]);
        optimize_and_verify(&mut m);
        let insts = &m.functions[0].blocks[0].insts;
        assert!(insts.iter().any(|i| matches!(i, Inst::Call { .. })));
        assert!(insts.iter().any(|i| matches!(i, Inst::Load { .. })));
    }

    #[test]
    fn never_forwards_a_slot_shared_with_a_thread() {
        let caller = make_func(
            vec![],
            IrRetTy::Scalar(WORD),
            word_slot(),
            vec![
                block(
                    0,
                    vec![
                        slot_addr(0),
                        func_addr(1, 1),
                        intrinsic(IntrinsicKind::ThreadSpawn, Some(2), &[1, 0]),
                    ],
                    Terminator::Jump {
                        target: BlockId(1),
                        args: vec![],
                    },
                ),
                block(
                    1,
                    vec![constant(3, 5), slot_addr(4), store(4, 3), load(5, 4)],
                    ret(5),
                ),
            ],
            vec![IrType::Ptr, IrType::Ptr, WORD, WORD, IrType::Ptr, WORD],
        );
        let mut m = empty_module(vec![caller, thread_target(1)]);
        optimize_and_verify(&mut m);
        let insts = &m.functions[0].blocks[0].insts;
        assert!(insts.iter().any(|i| matches!(i, Inst::Load { .. })));
        assert!(insts.iter().any(|i| matches!(i, Inst::Store { .. })));
    }

    #[test]
    fn keeps_repeated_shared_memory_loads_around_atomic_load() {
        let f = make_func(
            vec![IrParam::Scalar {
                name: "p".to_string(),
                val: ValueId(0),
                ty: IrType::Ptr,
            }],
            IrRetTy::Scalar(WORD),
            vec![],
            vec![block(
                0,
                vec![
                    load(1, 0),
                    intrinsic(IntrinsicKind::AtomicLoad, Some(2), &[0]),
                    load(3, 0),
                    Inst::BinOp {
                        dst: ValueId(4),
                        op: IrBinOp::Sub,
                        lhs: ValueId(3),
                        rhs: ValueId(1),
                    },
                ],
                ret(4),
            )],
            vec![IrType::Ptr, WORD, WORD, WORD, WORD],
        );
        let before = f.blocks[0].insts.clone();
        let mut m = empty_module(vec![f]);
        optimize_and_verify(&mut m);
        assert_eq!(m.functions[0].blocks[0].insts, before);
    }

    #[test]
    fn func_addr_is_pure_and_its_target_survives() {
        let caller = make_func(
            vec![],
            IrRetTy::Scalar(WORD),
            vec![],
            vec![block(
                0,
                vec![
                    constant(0, 0),
                    func_addr(1, 1),
                    func_addr(2, 1),
                    intrinsic(IntrinsicKind::ThreadSpawn, Some(3), &[2, 0]),
                ],
                ret(3),
            )],
            vec![WORD, IrType::Ptr, IrType::Ptr, WORD],
        );
        let mut m = empty_module(vec![caller, thread_target(1)]);
        optimize_and_verify(&mut m);
        assert_eq!(
            m.functions[0].blocks[0].insts,
            vec![
                constant(0, 0),
                func_addr(2, 1),
                intrinsic(IntrinsicKind::ThreadSpawn, Some(3), &[2, 0]),
            ]
        );
        assert_eq!(m.functions.len(), 2);
        assert_eq!(m.functions[1].name, "thread$work");
        assert_eq!(m.fn_index["thread$work"], FuncId(1));
    }

    #[test]
    fn removes_code_after_unreachable_and_keeps_trap() {
        let f = make_func(
            vec![],
            IrRetTy::Scalar(WORD),
            vec![],
            vec![
                block(
                    0,
                    vec![intrinsic(IntrinsicKind::Trap, None, &[])],
                    Terminator::Unreachable,
                ),
                block(
                    1,
                    vec![
                        constant(0, 1),
                        intrinsic(IntrinsicKind::IoPrintI64, Some(1), &[0]),
                    ],
                    ret(1),
                ),
            ],
            vec![WORD, WORD],
        );
        let mut m = empty_module(vec![f]);
        optimize_and_verify(&mut m);
        assert_eq!(
            m.functions[0].blocks,
            vec![block(
                0,
                vec![intrinsic(IntrinsicKind::Trap, None, &[])],
                Terminator::Unreachable
            )]
        );
        assert_eq!(m.used_intrinsics, BTreeSet::from([IntrinsicKind::Trap]));
    }
}
