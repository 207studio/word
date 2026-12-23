use crate::ir::{
    BlockId, FuncId, Inst, IntrinsicKind, IrBinOp, IrFunc, IrModule, IrParam, IrRetTy, IrType,
    IrUnOp, MemWidth, SlotId, Terminator, ValueId,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum DefSite {
    FuncParam,
    BlockParam { block: usize },
    Inst { block: usize, inst_idx: usize },
}

pub fn verify_module(module: &IrModule) -> Result<(), Vec<String>> {
    let mut errors = Vec::new();
    let fn_count = module.functions.len();

    if let Some(entry) = module.entry {
        if (entry.0 as usize) >= fn_count {
            errors.push(format!(
                "module entry FuncId({}) out of bounds (functions.len() = {})",
                entry.0, fn_count
            ));
        }
    }

    for (name, &fid) in &module.fn_index {
        let idx = fid.0 as usize;
        if idx >= fn_count {
            errors.push(format!(
                "fn_index entry '{}' -> FuncId({}) out of bounds (functions.len() = {})",
                name, fid.0, fn_count
            ));
        } else if module.functions[idx].name != *name {
            errors.push(format!(
                "fn_index entry '{}' -> FuncId({}) mismatches function name '{}'",
                name, fid.0, module.functions[idx].name
            ));
        }
    }

    for pair in module.externs.windows(2) {
        if pair[0].name >= pair[1].name {
            errors.push(format!(
                "module externs are not sorted and unique at '{}'",
                pair[1].name
            ));
        }
    }

    for (fn_idx, func) in module.functions.iter().enumerate() {
        verify_func(module, fn_idx, func, &mut errors);
    }

    if errors.is_empty() {
        Ok(())
    } else {
        Err(errors)
    }
}

fn verify_func(module: &IrModule, fn_idx: usize, func: &IrFunc, errors: &mut Vec<String>) {
    let fctx = format!("fn {} (FuncId({}))", func.name, fn_idx);

    if func.id != FuncId(fn_idx as u32) {
        errors.push(format!(
            "{}: func.id is FuncId({}), expected FuncId({})",
            fctx, func.id.0, fn_idx
        ));
    }

    for (slot_idx, slot) in func.slots.iter().enumerate() {
        if slot.id != SlotId(slot_idx as u32) {
            errors.push(format!(
                "{}: slots[{}].id is SlotId({}), expected SlotId({})",
                fctx, slot_idx, slot.id.0, slot_idx
            ));
        }
        if slot.size < 0 {
            errors.push(format!(
                "{}: slot ss{} has negative size {}",
                fctx, slot_idx, slot.size
            ));
        }
        if slot.align < 1 || (slot.align & (slot.align - 1)) != 0 {
            errors.push(format!(
                "{}: slot ss{} has invalid align {} (must be power of 2 >= 1)",
                fctx, slot_idx, slot.align
            ));
        }
    }

    if func.blocks.is_empty() {
        errors.push(format!("{}: function has no basic blocks", fctx));
        return;
    }

    let block_count = func.blocks.len();
    for (bb_idx, bb) in func.blocks.iter().enumerate() {
        if bb.id != BlockId(bb_idx as u32) {
            errors.push(format!(
                "{}: blocks[{}].id is BlockId({}), expected BlockId({})",
                fctx, bb_idx, bb.id.0, bb_idx
            ));
        }
    }

    let val_count = func.value_types.len();
    let mut def_sites: Vec<Option<DefSite>> = vec![None; val_count];

    for param in &func.params {
        match param {
            IrParam::Scalar { name, val, ty } => {
                record_def(
                    *val,
                    DefSite::FuncParam,
                    Some(*ty),
                    &func.value_types,
                    &mut def_sites,
                    &format!("{}: param '{}'", fctx, name),
                    errors,
                );
            }
            IrParam::Slice { name, ptr, len } => {
                record_def(
                    *ptr,
                    DefSite::FuncParam,
                    None,
                    &func.value_types,
                    &mut def_sites,
                    &format!("{}: slice param '{}'.ptr", fctx, name),
                    errors,
                );
                record_def(
                    *len,
                    DefSite::FuncParam,
                    None,
                    &func.value_types,
                    &mut def_sites,
                    &format!("{}: slice param '{}'.len", fctx, name),
                    errors,
                );
            }
            IrParam::AggPtr { name, ptr, .. } => {
                record_def(
                    *ptr,
                    DefSite::FuncParam,
                    None,
                    &func.value_types,
                    &mut def_sites,
                    &format!("{}: agg param '{}'.ptr", fctx, name),
                    errors,
                );
            }
        }
    }

    for (bb_idx, bb) in func.blocks.iter().enumerate() {
        for &(val, ty) in &bb.params {
            record_def(
                val,
                DefSite::BlockParam { block: bb_idx },
                Some(ty),
                &func.value_types,
                &mut def_sites,
                &format!("{}: bb{} param", fctx, bb_idx),
                errors,
            );
        }

        for (inst_idx, inst) in bb.insts.iter().enumerate() {
            let expected_ty = match inst {
                Inst::ConstInt { ty, .. } | Inst::ConstFloat { ty, .. } => Some(*ty),
                _ => None,
            };
            let defs = inst.defs();
            for def in defs {
                record_def(
                    def,
                    DefSite::Inst {
                        block: bb_idx,
                        inst_idx,
                    },
                    expected_ty,
                    &func.value_types,
                    &mut def_sites,
                    &format!("{}: bb{} inst {}", fctx, bb_idx, inst_idx),
                    errors,
                );
            }
        }
    }

    let mut succ_list: Vec<Vec<usize>> = vec![Vec::new(); block_count];

    for (bb_idx, bb) in func.blocks.iter().enumerate() {
        for (inst_idx, inst) in bb.insts.iter().enumerate() {
            let ictx = format!("{}: bb{} inst {}", fctx, bb_idx, inst_idx);
            for u in inst.uses() {
                check_use_defined(u, val_count, &def_sites, &ictx, errors);
            }
            verify_inst(module, func, inst, &ictx, errors);
        }

        let tctx = format!("{}: bb{} term", fctx, bb_idx);
        for u in bb.term.uses() {
            check_use_defined(u, val_count, &def_sites, &tctx, errors);
        }

        match &bb.term {
            Terminator::Jump { target, args } => {
                verify_edge(func, *target, args, &tctx, &mut succ_list[bb_idx], errors);
            }
            Terminator::Branch {
                then_bb,
                then_args,
                else_bb,
                else_args,
                ..
            } => {
                verify_edge(
                    func,
                    *then_bb,
                    then_args,
                    &format!("{} (then)", tctx),
                    &mut succ_list[bb_idx],
                    errors,
                );
                verify_edge(
                    func,
                    *else_bb,
                    else_args,
                    &format!("{} (else)", tctx),
                    &mut succ_list[bb_idx],
                    errors,
                );
            }
            Terminator::Return { val, len } => {
                let valid = match func.ret_ty {
                    IrRetTy::Unit | IrRetTy::SRet(_) => val.is_none() && len.is_none(),
                    IrRetTy::Scalar(_) => val.is_some() && len.is_none(),
                    IrRetTy::Slice => val.is_some() && len.is_some(),
                };
                if let (IrRetTy::Scalar(want), Some(v)) = (func.ret_ty, val) {
                    if let Some(got) = type_of(func, *v) {
                        if !compatible(got, want) {
                            errors.push(format!(
                                "{}: Return value has type {:?}, expected {:?}",
                                tctx, got, want
                            ));
                        }
                    }
                }
                if !valid {
                    errors.push(format!(
                        "{}: Return(val={}, len={}) mismatches ret_ty {:?}",
                        tctx,
                        val.is_some(),
                        len.is_some(),
                        func.ret_ty
                    ));
                }
            }
            Terminator::Unreachable => {}
        }
    }

    let (rpo, rpo_num, doms) = compute_dominators(block_count, &succ_list);

    for (b_rpo, &bb_idx) in rpo.iter().enumerate() {
        let bb = &func.blocks[bb_idx];
        for (inst_idx, inst) in bb.insts.iter().enumerate() {
            for u in inst.uses() {
                let idx = u.0 as usize;
                let Some(Some(site)) = def_sites.get(idx) else {
                    continue;
                };
                if !def_dominates_inst(*site, bb_idx, inst_idx, b_rpo, &rpo_num, &doms) {
                    errors.push(format!(
                        "{}: bb{} inst {}: use of v{} not dominated by its definition ({:?})",
                        fctx, bb_idx, inst_idx, u.0, site
                    ));
                }
            }
        }

        for u in bb.term.uses() {
            let idx = u.0 as usize;
            let Some(Some(site)) = def_sites.get(idx) else {
                continue;
            };
            if !def_dominates_term(*site, b_rpo, &rpo_num, &doms) {
                errors.push(format!(
                    "{}: bb{} term: use of v{} not dominated by its definition ({:?})",
                    fctx, bb_idx, u.0, site
                ));
            }
        }
    }
}

fn record_def(
    val: ValueId,
    site: DefSite,
    expected_ty: Option<IrType>,
    value_types: &[IrType],
    def_sites: &mut [Option<DefSite>],
    ctx: &str,
    errors: &mut Vec<String>,
) {
    let idx = val.0 as usize;
    if idx >= value_types.len() {
        errors.push(format!(
            "{}: defined v{} out of bounds (value_types.len() = {})",
            ctx,
            val.0,
            value_types.len()
        ));
        return;
    }
    if let Some(prev) = def_sites[idx] {
        errors.push(format!(
            "{}: v{} defined more than once (previous: {:?})",
            ctx, val.0, prev
        ));
    } else {
        def_sites[idx] = Some(site);
    }
    if let Some(ty) = expected_ty {
        if value_types[idx] != ty {
            errors.push(format!(
                "{}: v{} has value_types {:?}, expected {:?}",
                ctx, val.0, value_types[idx], ty
            ));
        }
    }
}

fn check_use_defined(
    val: ValueId,
    val_count: usize,
    def_sites: &[Option<DefSite>],
    ctx: &str,
    errors: &mut Vec<String>,
) {
    let idx = val.0 as usize;
    if idx >= val_count {
        errors.push(format!(
            "{}: used v{} out of bounds (value_types.len() = {})",
            ctx, val.0, val_count
        ));
    } else if def_sites[idx].is_none() {
        errors.push(format!("{}: used undefined v{}", ctx, val.0));
    }
}

fn verify_inst(
    module: &IrModule,
    func: &IrFunc,
    inst: &Inst,
    ctx: &str,
    errors: &mut Vec<String>,
) {
    match inst {
        Inst::StrPtr { str_id, .. } => {
            if (str_id.0 as usize) >= module.strings.len() {
                errors.push(format!(
                    "{}: StrPtr str_id {} out of bounds (strings.len() = {})",
                    ctx,
                    str_id.0,
                    module.strings.len()
                ));
            }
        }
        Inst::SlotAddr { slot, .. } => {
            if (slot.0 as usize) >= func.slots.len() {
                errors.push(format!(
                    "{}: SlotAddr ss{} out of bounds (slots.len() = {})",
                    ctx,
                    slot.0,
                    func.slots.len()
                ));
            }
        }
        Inst::SRetAddr { .. } => {
            if !matches!(func.ret_ty, IrRetTy::SRet(_)) {
                errors.push(format!(
                    "{}: SRetAddr used in function with ret_ty {:?}",
                    ctx, func.ret_ty
                ));
            }
        }
        Inst::Call {
            dst,
            dst_len,
            callee,
            args,
            sret,
        } => {
            let cid = callee.0 as usize;
            if cid >= module.functions.len() {
                errors.push(format!(
                    "{}: Call callee FuncId({}) out of bounds (functions.len() = {})",
                    ctx,
                    callee.0,
                    module.functions.len()
                ));
                return;
            }
            let target = &module.functions[cid];
            let callee_is_sret = matches!(target.ret_ty, IrRetTy::SRet(_));
            if sret.is_some() != callee_is_sret {
                errors.push(format!(
                    "{}: Call to '{}' has sret={}, but callee ret_ty is {:?}",
                    ctx,
                    target.name,
                    sret.is_some(),
                    target.ret_ty
                ));
            }
            let callee_is_slice = matches!(target.ret_ty, IrRetTy::Slice);
            if dst_len.is_some() != callee_is_slice {
                errors.push(format!(
                    "{}: Call to '{}' has dst_len={}, but callee ret_ty is {:?}",
                    ctx,
                    target.name,
                    dst_len.is_some(),
                    target.ret_ty
                ));
            }
            if callee_is_slice && dst.is_none() {
                errors.push(format!(
                    "{}: Call to slice-returning '{}' missing dst ptr",
                    ctx, target.name
                ));
            }
            if args.len() == non_sret_param_count(target) {
                let expected = target.params.iter().flat_map(|p| match p {
                    IrParam::Scalar { ty, .. } => vec![*ty],
                    IrParam::Slice { .. } => vec![IrType::Ptr, IrType::I64],
                    IrParam::AggPtr { .. } => vec![IrType::Ptr],
                });
                for (i, (&arg, want)) in args.iter().zip(expected).enumerate() {
                    if let Some(got) = type_of(func, arg) {
                        if !compatible(got, want) {
                            errors.push(format!(
                                "{}: Call to '{}' arg {} has type {:?}, expected {:?}",
                                ctx, target.name, i, got, want
                            ));
                        }
                    }
                }
            }
            let expected_args = non_sret_param_count(target);
            if args.len() != expected_args {
                errors.push(format!(
                    "{}: Call to '{}' passes {} args, expected {}",
                    ctx,
                    target.name,
                    args.len(),
                    expected_args
                ));
            }
        }
        Inst::MemCopy { size, .. } => {
            if *size < 0 {
                errors.push(format!("{}: MemCopy has negative size {}", ctx, size));
            }
        }
        Inst::MemZero { size, .. } => {
            if *size < 0 {
                errors.push(format!("{}: MemZero has negative size {}", ctx, size));
            }
        }
        Inst::ConstInt { ty, .. } => {
            if ty.is_float() {
                errors.push(format!("{}: ConstInt of float type {:?}", ctx, ty));
            }
        }
        Inst::ConstFloat { ty, bits, .. } => {
            if !ty.is_float() {
                errors.push(format!("{}: ConstFloat of non-float type {:?}", ctx, ty));
            } else if *ty == IrType::F32 && *bits > u32::MAX as u64 {
                errors.push(format!("{}: ConstFloat f32 has high bits set", ctx));
            }
        }
        Inst::BinOp { dst, op, lhs, rhs } => {
            if let (Some(a), Some(b), Some(d)) = (
                type_of(func, *lhs),
                type_of(func, *rhs),
                type_of(func, *dst),
            ) {
                if let Some(why) = binop_error(*op, a, b, d) {
                    errors.push(format!(
                        "{}: {:?}({:?}, {:?}) -> {:?}: {}",
                        ctx, op, a, b, d, why
                    ));
                }
            }
        }
        Inst::UnOp { dst, op, val } => {
            if let (Some(v), Some(d)) = (type_of(func, *val), type_of(func, *dst)) {
                let ok = if *op == IrUnOp::FNeg {
                    v.is_float() && d == v
                } else {
                    !v.is_float() && !d.is_float()
                };
                if !ok {
                    errors.push(format!("{}: {:?} on {:?} -> {:?}", ctx, op, v, d));
                }
            }
        }
        Inst::MaskU8 { val, .. } => {
            if type_of(func, *val).is_some_and(IrType::is_float) {
                errors.push(format!("{}: MaskU8 of a float", ctx));
            }
        }
        Inst::Cast { dst, val, from, to } => {
            if type_of(func, *val).is_some_and(|t| t != *from)
                || type_of(func, *dst).is_some_and(|t| t != *to)
            {
                errors.push(format!(
                    "{}: Cast {:?} -> {:?} disagrees with value_types",
                    ctx, from, to
                ));
            }
            let bad_float = from.is_float() && matches!(to, IrType::Ptr | IrType::Unit)
                || to.is_float() && matches!(from, IrType::Ptr | IrType::Unit)
                || *to == IrType::Bool && *from != IrType::Bool
                || *to == IrType::Unit;
            if bad_float {
                errors.push(format!("{}: invalid Cast {:?} -> {:?}", ctx, from, to));
            }
        }
        Inst::Load { dst, width, .. } => {
            if let Some(d) = type_of(func, *dst) {
                if !width_class_ok(*width, d) {
                    errors.push(format!("{}: load.{:?} into {:?}", ctx, width, d));
                }
            }
        }
        Inst::Store { val, width, .. } => {
            if let Some(v) = type_of(func, *val) {
                if !width_class_ok(*width, v) {
                    errors.push(format!("{}: store.{:?} of {:?}", ctx, width, v));
                }
            }
        }
        Inst::ExternCall {
            dst,
            name,
            args,
            arg_tys,
            ret_ty,
        } => {
            match module.externs.iter().find(|e| e.name == *name) {
                None => errors.push(format!("{}: extern '{}' is not declared", ctx, name)),
                Some(e) if e.arg_tys != *arg_tys || e.ret_ty != *ret_ty => errors.push(format!(
                    "{}: extern '{}' signature differs from its declaration",
                    ctx, name
                )),
                Some(_) => {}
            }
            if args.len() != arg_tys.len() {
                errors.push(format!(
                    "{}: extern '{}' passes {} args for {} types",
                    ctx,
                    name,
                    args.len(),
                    arg_tys.len()
                ));
            }
            for (&arg, &want) in args.iter().zip(arg_tys) {
                if let Some(got) = type_of(func, arg) {
                    if got != want {
                        errors.push(format!(
                            "{}: extern '{}' arg has type {:?}, expected {:?}",
                            ctx, name, got, want
                        ));
                    }
                }
            }
            if dst.is_some() == (*ret_ty == IrType::Unit)
                || dst.and_then(|d| type_of(func, d)).is_some_and(|t| t != *ret_ty)
            {
                errors.push(format!(
                    "{}: extern '{}' result does not match ret_ty {:?}",
                    ctx, name, ret_ty
                ));
            }
        }
        Inst::FuncAddr { dst, func: target } => {
            if type_of(func, *dst).is_some_and(|t| t != IrType::Ptr) {
                errors.push(format!("{}: FuncAddr dst must be Ptr", ctx));
            }
            match module.functions.get(target.0 as usize) {
                None => errors.push(format!(
                    "{}: FuncAddr target FuncId({}) out of bounds (functions.len() = {})",
                    ctx,
                    target.0,
                    module.functions.len()
                )),
                Some(f) => {
                    let one_ptr = matches!(
                        f.params.as_slice(),
                        [IrParam::Scalar {
                            ty: IrType::Ptr,
                            ..
                        }]
                    );
                    if !one_ptr || f.ret_ty != IrRetTy::Scalar(IrType::I64) {
                        errors.push(format!(
                            "{}: FuncAddr target '{}' must have signature (Ptr) -> I64",
                            ctx, f.name
                        ));
                    }
                }
            }
        }
        Inst::Intrinsic {
            dst,
            dst_len,
            kind,
            args,
        } => {
            if args
                .iter()
                .any(|&a| type_of(func, a).is_some_and(IrType::is_float))
            {
                errors.push(format!("{}: float passed to an intrinsic", ctx));
            }
            if let Some((arity, dst_ty, len_ty)) = intrinsic_shape(*kind) {
                if args.len() != arity {
                    errors.push(format!(
                        "{}: {:?} passes {} args, expected {}",
                        ctx,
                        kind,
                        args.len(),
                        arity
                    ));
                }
                for (i, &a) in args.iter().enumerate() {
                    if let Some(got) = type_of(func, a) {
                        if !is_word(got) {
                            errors.push(format!(
                                "{}: {:?} arg {} has type {:?}, expected a 64-bit word",
                                ctx, kind, i, got
                            ));
                        }
                    }
                }
                for (what, val, want) in [("dst", *dst, dst_ty), ("dst_len", *dst_len, len_ty)] {
                    if val.is_some() != want.is_some() {
                        errors.push(format!(
                            "{}: {:?} has {}={}, expected {}",
                            ctx,
                            kind,
                            what,
                            val.is_some(),
                            want.is_some()
                        ));
                    } else if let (Some(got), Some(want)) =
                        (val.and_then(|v| type_of(func, v)), want)
                    {
                        if got != want {
                            errors.push(format!(
                                "{}: {:?} {} has type {:?}, expected {:?}",
                                ctx, kind, what, got, want
                            ));
                        }
                    }
                }
            }
        }
    }
}

type IntrinsicShape = (usize, Option<IrType>, Option<IrType>);

fn intrinsic_shape(kind: IntrinsicKind) -> Option<IntrinsicShape> {
    let word = Some(IrType::I64);
    Some(match kind {
        IntrinsicKind::MemMove => (3, None, None),
        IntrinsicKind::Trap => (0, None, None),
        IntrinsicKind::AtomicLoad => (1, word, None),
        IntrinsicKind::AtomicStore => (2, None, None),
        IntrinsicKind::AtomicCas => (3, word, None),
        IntrinsicKind::AtomicFetchAdd => (2, word, None),
        IntrinsicKind::ThreadSpawn => (2, word, None),
        IntrinsicKind::ThreadJoin => (1, word, None),
        IntrinsicKind::OsExit => (1, None, None),
        IntrinsicKind::OsEnvLen => (2, word, None),
        IntrinsicKind::OsEnv => (2, Some(IrType::Ptr), word),
        IntrinsicKind::OsSyscall6 => (7, word, None),
        _ => return None,
    })
}

fn is_word(ty: IrType) -> bool {
    matches!(ty, IrType::I64 | IrType::U64 | IrType::Usize | IrType::Ptr)
}

fn type_of(func: &IrFunc, v: ValueId) -> Option<IrType> {
    func.value_types.get(v.0 as usize).copied()
}

/// Floats must match exactly; integer-class types share 64-bit registers.
fn compatible(got: IrType, want: IrType) -> bool {
    if got.is_float() || want.is_float() {
        got == want
    } else {
        true
    }
}

fn width_class_ok(width: MemWidth, ty: IrType) -> bool {
    match width {
        MemWidth::F32 => ty == IrType::F32,
        MemWidth::F64 => ty == IrType::F64,
        _ => !ty.is_float(),
    }
}

fn binop_error(op: IrBinOp, a: IrType, b: IrType, dst: IrType) -> Option<&'static str> {
    if op.is_float() {
        if !a.is_float() || a != b {
            return Some("float operands must share one float type");
        }
        let want = if op.is_float_compare() {
            IrType::Bool
        } else {
            a
        };
        return (dst != want).then_some("wrong float result type");
    }
    if a.is_float() || b.is_float() || dst.is_float() {
        return Some("integer operator on a float");
    }
    let shift = matches!(op, IrBinOp::Shl | IrBinOp::Shr);
    if !shift && a.is_unsigned64() != b.is_unsigned64() {
        return Some("mixed signed and unsigned 64-bit operands");
    }
    None
}

fn non_sret_param_count(func: &IrFunc) -> usize {
    func.params
        .iter()
        .map(|p| match p {
            IrParam::Slice { .. } => 2,
            IrParam::Scalar { .. } | IrParam::AggPtr { .. } => 1,
        })
        .sum()
}

fn verify_edge(
    func: &IrFunc,
    target: BlockId,
    args: &[ValueId],
    ctx: &str,
    succs: &mut Vec<usize>,
    errors: &mut Vec<String>,
) {
    let tid = target.0 as usize;
    if tid >= func.blocks.len() {
        errors.push(format!(
            "{}: target bb{} out of bounds (blocks.len() = {})",
            ctx,
            target.0,
            func.blocks.len()
        ));
        return;
    }
    succs.push(tid);

    let target_bb = &func.blocks[tid];
    if args.len() != target_bb.params.len() {
        errors.push(format!(
            "{}: edge to bb{} passes {} args, expected {}",
            ctx,
            tid,
            args.len(),
            target_bb.params.len()
        ));
        return;
    }

    for (i, (&arg, &(_, param_ty))) in args.iter().zip(target_bb.params.iter()).enumerate() {
        if let Some(&arg_ty) = func.value_types.get(arg.0 as usize) {
            if arg_ty != param_ty {
                errors.push(format!(
                    "{}: edge to bb{} arg {} (v{}) has type {:?}, expected {:?}",
                    ctx, tid, i, arg.0, arg_ty, param_ty
                ));
            }
        }
    }
}

fn compute_dominators(
    block_count: usize,
    succ_list: &[Vec<usize>],
) -> (Vec<usize>, Vec<Option<usize>>, Vec<Option<usize>>) {
    let mut visited = vec![false; block_count];
    let mut postorder = Vec::with_capacity(block_count);
    let mut stack: Vec<(usize, usize)> = vec![(0, 0)];
    visited[0] = true;

    while let Some((b, si)) = stack.last_mut() {
        let b_idx = *b;
        let succs = &succ_list[b_idx];
        if *si < succs.len() {
            let next = succs[*si];
            *si += 1;
            if !visited[next] {
                visited[next] = true;
                stack.push((next, 0));
            }
        } else {
            postorder.push(b_idx);
            stack.pop();
        }
    }

    postorder.reverse();
    let rpo = postorder;
    let reachable_count = rpo.len();
    let mut rpo_num = vec![None; block_count];
    for (rank, &b) in rpo.iter().enumerate() {
        rpo_num[b] = Some(rank);
    }

    let mut preds_rpo: Vec<Vec<usize>> = vec![Vec::new(); reachable_count];
    for (u_rpo, &u_bb) in rpo.iter().enumerate() {
        for &v_bb in &succ_list[u_bb] {
            if let Some(v_rpo) = rpo_num[v_bb] {
                preds_rpo[v_rpo].push(u_rpo);
            }
        }
    }

    let mut doms: Vec<Option<usize>> = vec![None; reachable_count];
    doms[0] = Some(0);

    let mut changed = true;
    while changed {
        changed = false;
        for b in 1..reachable_count {
            let mut new_idom: Option<usize> = None;
            for &p in &preds_rpo[b] {
                if doms[p].is_some() {
                    new_idom = Some(match new_idom {
                        None => p,
                        Some(cur) => intersect(p, cur, &doms),
                    });
                }
            }
            if new_idom != doms[b] {
                doms[b] = new_idom;
                changed = true;
            }
        }
    }

    (rpo, rpo_num, doms)
}

fn intersect(mut f1: usize, mut f2: usize, doms: &[Option<usize>]) -> usize {
    while f1 != f2 {
        while f1 > f2 {
            f1 = doms[f1].expect("processed predecessor must have idom");
        }
        while f2 > f1 {
            f2 = doms[f2].expect("processed predecessor must have idom");
        }
    }
    f1
}

fn dominates(dom_rpo: usize, mut cur: usize, doms: &[Option<usize>]) -> bool {
    loop {
        if cur == dom_rpo {
            return true;
        }
        if cur == 0 || cur < dom_rpo {
            return false;
        }
        match doms[cur] {
            Some(parent) => cur = parent,
            None => return false,
        }
    }
}

fn def_dominates_inst(
    site: DefSite,
    use_bb: usize,
    use_inst_idx: usize,
    use_rpo: usize,
    rpo_num: &[Option<usize>],
    doms: &[Option<usize>],
) -> bool {
    match site {
        DefSite::FuncParam => true,
        DefSite::BlockParam { block } => {
            rpo_num[block].is_some_and(|def_rpo| dominates(def_rpo, use_rpo, doms))
        }
        DefSite::Inst { block, inst_idx } => {
            if block == use_bb {
                inst_idx < use_inst_idx
            } else {
                rpo_num[block].is_some_and(|def_rpo| dominates(def_rpo, use_rpo, doms))
            }
        }
    }
}

fn def_dominates_term(
    site: DefSite,
    use_rpo: usize,
    rpo_num: &[Option<usize>],
    doms: &[Option<usize>],
) -> bool {
    match site {
        DefSite::FuncParam => true,
        DefSite::BlockParam { block } | DefSite::Inst { block, .. } => {
            rpo_num[block].is_some_and(|def_rpo| dominates(def_rpo, use_rpo, doms))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::{BasicBlock, IrBinOp, MemWidth, StackSlot, StrId};
    use crate::layout::{ConstEnv, TypeLayouts};
    use std::collections::{BTreeMap, BTreeSet};

    fn empty_module() -> IrModule {
        IrModule {
            functions: Vec::new(),
            fn_index: BTreeMap::new(),
            entry: None,
            strings: Vec::new(),
            externs: Vec::new(),
            layouts: TypeLayouts::default(),
            consts: ConstEnv::default(),
            used_intrinsics: BTreeSet::new(),
        }
    }

    fn base_func(id: u32, name: &str, ret_ty: IrRetTy) -> IrFunc {
        IrFunc {
            id: FuncId(id),
            name: name.to_string(),
            is_pub: true,
            crate_name: String::new(),
            params: Vec::new(),
            ret_ty,
            slots: Vec::new(),
            blocks: vec![BasicBlock {
                id: BlockId(0),
                params: Vec::new(),
                insts: Vec::new(),
                term: Terminator::Return {
                    val: None,
                    len: None,
                },
            }],
            value_types: Vec::new(),
            leaf_const_ret: None,
            is_extern_c: false,
            export_name: None,
        }
    }

    #[test]
    fn valid_loop_and_calls_pass() {
        let mut m = empty_module();
        m.strings.push("hi".to_string());

        let mut helper = base_func(0, "helper", IrRetTy::Slice);
        helper.params = vec![
            IrParam::Scalar {
                name: "n".to_string(),
                val: ValueId(0),
                ty: IrType::I64,
            },
            IrParam::Slice {
                name: "s".to_string(),
                ptr: ValueId(1),
                len: ValueId(2),
            },
        ];
        helper.value_types = vec![IrType::I64, IrType::Ptr, IrType::I64];
        helper.blocks[0].term = Terminator::Return {
            val: Some(ValueId(1)),
            len: Some(ValueId(2)),
        };

        let mut main_fn = base_func(1, "main", IrRetTy::Scalar(IrType::I64));
        main_fn.slots.push(StackSlot {
            id: SlotId(0),
            size: 16,
            align: 8,
        });
        main_fn.value_types = vec![
            IrType::I64,
            IrType::I64,
            IrType::I64,
            IrType::Bool,
            IrType::I64,
            IrType::Ptr,
            IrType::Ptr,
            IrType::I64,
            IrType::Ptr,
        ];
        main_fn.blocks = vec![
            BasicBlock {
                id: BlockId(0),
                params: Vec::new(),
                insts: vec![
                    Inst::ConstInt {
                        dst: ValueId(0),
                        val: 0,
                        ty: IrType::I64,
                    },
                    Inst::ConstInt {
                        dst: ValueId(1),
                        val: 10,
                        ty: IrType::I64,
                    },
                    Inst::StrPtr {
                        dst: ValueId(5),
                        str_id: StrId(0),
                    },
                    Inst::SlotAddr {
                        dst: ValueId(8),
                        slot: SlotId(0),
                    },
                    Inst::MemZero {
                        dst: ValueId(8),
                        size: 16,
                    },
                    Inst::Call {
                        dst: Some(ValueId(6)),
                        dst_len: Some(ValueId(7)),
                        callee: FuncId(0),
                        args: vec![ValueId(1), ValueId(5), ValueId(1)],
                        sret: None,
                    },
                ],
                term: Terminator::Jump {
                    target: BlockId(1),
                    args: vec![ValueId(0)],
                },
            },
            BasicBlock {
                id: BlockId(1),
                params: vec![(ValueId(2), IrType::I64)],
                insts: vec![Inst::BinOp {
                    dst: ValueId(3),
                    op: IrBinOp::Lt,
                    lhs: ValueId(2),
                    rhs: ValueId(7),
                }],
                term: Terminator::Branch {
                    cond: ValueId(3),
                    then_bb: BlockId(2),
                    then_args: Vec::new(),
                    else_bb: BlockId(3),
                    else_args: Vec::new(),
                },
            },
            BasicBlock {
                id: BlockId(2),
                params: Vec::new(),
                insts: vec![Inst::BinOp {
                    dst: ValueId(4),
                    op: IrBinOp::Add,
                    lhs: ValueId(2),
                    rhs: ValueId(1),
                }],
                term: Terminator::Jump {
                    target: BlockId(1),
                    args: vec![ValueId(4)],
                },
            },
            BasicBlock {
                id: BlockId(3),
                params: Vec::new(),
                insts: Vec::new(),
                term: Terminator::Return {
                    val: Some(ValueId(2)),
                    len: None,
                },
            },
        ];

        m.fn_index.insert("helper".to_string(), FuncId(0));
        m.fn_index.insert("main".to_string(), FuncId(1));
        m.entry = Some(FuncId(1));
        m.functions.push(helper);
        m.functions.push(main_fn);

        assert_eq!(verify_module(&m), Ok(()));
    }

    #[test]
    fn catches_dominance_violation_across_diamond() {
        let mut m = empty_module();
        let mut f = base_func(0, "diamond", IrRetTy::Scalar(IrType::I64));
        f.value_types = vec![IrType::Bool, IrType::I64];
        f.blocks = vec![
            BasicBlock {
                id: BlockId(0),
                params: Vec::new(),
                insts: vec![Inst::ConstInt {
                    dst: ValueId(0),
                    val: 1,
                    ty: IrType::Bool,
                }],
                term: Terminator::Branch {
                    cond: ValueId(0),
                    then_bb: BlockId(1),
                    then_args: Vec::new(),
                    else_bb: BlockId(2),
                    else_args: Vec::new(),
                },
            },
            BasicBlock {
                id: BlockId(1),
                params: Vec::new(),
                insts: vec![Inst::ConstInt {
                    dst: ValueId(1),
                    val: 42,
                    ty: IrType::I64,
                }],
                term: Terminator::Jump {
                    target: BlockId(3),
                    args: Vec::new(),
                },
            },
            BasicBlock {
                id: BlockId(2),
                params: Vec::new(),
                insts: Vec::new(),
                term: Terminator::Jump {
                    target: BlockId(3),
                    args: Vec::new(),
                },
            },
            BasicBlock {
                id: BlockId(3),
                params: Vec::new(),
                insts: Vec::new(),
                term: Terminator::Return {
                    val: Some(ValueId(1)),
                    len: None,
                },
            },
        ];
        m.functions.push(f);
        let errs = verify_module(&m).unwrap_err();
        assert!(errs.iter().any(|e| e.contains("not dominated")));
    }

    #[test]
    fn catches_duplicate_def_and_same_block_order() {
        let mut m = empty_module();
        let mut f = base_func(0, "bad_ssa", IrRetTy::Scalar(IrType::I64));
        f.value_types = vec![IrType::I64, IrType::I64];
        f.blocks[0].insts = vec![
            Inst::BinOp {
                dst: ValueId(0),
                op: IrBinOp::Add,
                lhs: ValueId(1),
                rhs: ValueId(1),
            },
            Inst::ConstInt {
                dst: ValueId(1),
                val: 5,
                ty: IrType::I64,
            },
            Inst::ConstInt {
                dst: ValueId(0),
                val: 6,
                ty: IrType::I64,
            },
        ];
        f.blocks[0].term = Terminator::Return {
            val: Some(ValueId(0)),
            len: None,
        };
        m.functions.push(f);
        let errs = verify_module(&m).unwrap_err();
        assert!(errs.iter().any(|e| e.contains("defined more than once")));
        assert!(errs.iter().any(|e| e.contains("not dominated")));
    }

    #[test]
    fn catches_structural_edge_and_inst_errors() {
        let mut m = empty_module();
        m.entry = Some(FuncId(9));
        m.fn_index.insert("wrong".to_string(), FuncId(0));

        let mut f = base_func(0, "f", IrRetTy::Unit);
        f.slots.push(StackSlot {
            id: SlotId(0),
            size: -1,
            align: 3,
        });
        f.value_types = vec![IrType::Ptr, IrType::I64, IrType::Bool];
        f.blocks = vec![
            BasicBlock {
                id: BlockId(0),
                params: Vec::new(),
                insts: vec![
                    Inst::StrPtr {
                        dst: ValueId(0),
                        str_id: StrId(0),
                    },
                    Inst::SRetAddr { dst: ValueId(1) },
                    Inst::MemCopy {
                        dst: ValueId(0),
                        src: ValueId(0),
                        size: -4,
                    },
                    Inst::Load {
                        dst: ValueId(2),
                        addr: ValueId(0),
                        offset: 0,
                        width: MemWidth::U8,
                    },
                ],
                term: Terminator::Jump {
                    target: BlockId(1),
                    args: vec![ValueId(2)],
                },
            },
            BasicBlock {
                id: BlockId(1),
                params: vec![(ValueId(99), IrType::I64)],
                insts: Vec::new(),
                term: Terminator::Return {
                    val: Some(ValueId(1)),
                    len: None,
                },
            },
        ];
        m.functions.push(f);

        let errs = verify_module(&m).unwrap_err();
        assert!(errs.iter().any(|e| e.contains("entry FuncId(9)")));
        assert!(errs.iter().any(|e| e.contains("mismatches function name")));
        assert!(errs.iter().any(|e| e.contains("negative size")));
        assert!(errs.iter().any(|e| e.contains("invalid align")));
        assert!(errs.iter().any(|e| e.contains("StrPtr")));
        assert!(errs.iter().any(|e| e.contains("SRetAddr")));
        assert!(errs.iter().any(|e| e.contains("MemCopy")));
        assert!(errs.iter().any(|e| e.contains("expected I64")));
        assert!(errs.iter().any(|e| e.contains("Return")));
    }

    #[test]
    fn catches_call_abi_mismatches() {
        let mut m = empty_module();
        let mut sret_fn = base_func(0, "make_agg", IrRetTy::SRet(16));
        sret_fn.params.push(IrParam::AggPtr {
            name: "a".to_string(),
            ptr: ValueId(0),
            size: 16,
        });
        sret_fn.value_types = vec![IrType::Ptr, IrType::Ptr];
        sret_fn.blocks[0].insts.push(Inst::SRetAddr { dst: ValueId(1) });

        let mut caller = base_func(1, "caller", IrRetTy::Unit);
        caller.slots.push(StackSlot {
            id: SlotId(0),
            size: 16,
            align: 8,
        });
        caller.value_types = vec![IrType::Ptr, IrType::I64];
        caller.blocks[0].insts = vec![
            Inst::SlotAddr {
                dst: ValueId(0),
                slot: SlotId(0),
            },
            Inst::Call {
                dst: None,
                dst_len: Some(ValueId(1)),
                callee: FuncId(0),
                args: Vec::new(),
                sret: None,
            },
        ];

        m.functions.push(sret_fn);
        m.functions.push(caller);

        let errs = verify_module(&m).unwrap_err();
        assert!(errs.iter().any(|e| e.contains("has sret=false")));
        assert!(errs.iter().any(|e| e.contains("has dst_len=true")));
        assert!(errs.iter().any(|e| e.contains("passes 0 args, expected 1")));
    }

    #[test]
    fn irreducible_cfg_and_unreachable_def_dominance() {
        let mut m = empty_module();
        let mut f = base_func(0, "irred", IrRetTy::Scalar(IrType::I64));
        f.value_types = vec![IrType::Bool, IrType::I64, IrType::I64, IrType::I64];
        f.blocks = vec![
            BasicBlock {
                id: BlockId(0),
                params: Vec::new(),
                insts: vec![Inst::ConstInt {
                    dst: ValueId(0),
                    val: 1,
                    ty: IrType::Bool,
                }],
                term: Terminator::Branch {
                    cond: ValueId(0),
                    then_bb: BlockId(1),
                    then_args: Vec::new(),
                    else_bb: BlockId(2),
                    else_args: Vec::new(),
                },
            },
            BasicBlock {
                id: BlockId(1),
                params: Vec::new(),
                insts: vec![Inst::ConstInt {
                    dst: ValueId(1),
                    val: 10,
                    ty: IrType::I64,
                }],
                term: Terminator::Branch {
                    cond: ValueId(0),
                    then_bb: BlockId(2),
                    then_args: Vec::new(),
                    else_bb: BlockId(3),
                    else_args: Vec::new(),
                },
            },
            BasicBlock {
                id: BlockId(2),
                params: Vec::new(),
                insts: vec![Inst::BinOp {
                    dst: ValueId(2),
                    op: IrBinOp::Add,
                    lhs: ValueId(1),
                    rhs: ValueId(3),
                }],
                term: Terminator::Branch {
                    cond: ValueId(0),
                    then_bb: BlockId(1),
                    then_args: Vec::new(),
                    else_bb: BlockId(3),
                    else_args: Vec::new(),
                },
            },
            BasicBlock {
                id: BlockId(3),
                params: Vec::new(),
                insts: Vec::new(),
                term: Terminator::Return {
                    val: Some(ValueId(2)),
                    len: None,
                },
            },
            BasicBlock {
                id: BlockId(4),
                params: Vec::new(),
                insts: vec![Inst::ConstInt {
                    dst: ValueId(3),
                    val: 99,
                    ty: IrType::I64,
                }],
                term: Terminator::Unreachable,
            },
        ];
        m.functions.push(f);

        let errs = verify_module(&m).unwrap_err();
        assert!(errs.iter().any(|e| e.contains("bb2 inst 0: use of v1 not dominated")));
        assert!(errs.iter().any(|e| e.contains("bb2 inst 0: use of v3 not dominated")));
        assert!(errs.iter().any(|e| e.contains("bb3 term: use of v2 not dominated")));
    }

    fn single_block(insts: Vec<Inst>, value_types: Vec<IrType>) -> IrModule {
        let mut m = empty_module();
        let mut main_fn = base_func(0, "main", IrRetTy::Unit);
        main_fn.blocks[0].insts = insts;
        main_fn.value_types = value_types;
        let mut thread = base_func(1, "thread$f", IrRetTy::Scalar(IrType::I64));
        thread.params = vec![IrParam::Scalar {
            name: "cell".to_string(),
            val: ValueId(0),
            ty: IrType::Ptr,
        }];
        thread.value_types = vec![IrType::Ptr, IrType::I64];
        thread.blocks[0].insts = vec![Inst::ConstInt {
            dst: ValueId(1),
            val: 0,
            ty: IrType::I64,
        }];
        thread.blocks[0].term = Terminator::Return {
            val: Some(ValueId(1)),
            len: None,
        };
        m.functions = vec![main_fn, thread];
        m
    }

    fn word_const(id: u32) -> Inst {
        Inst::ConstInt {
            dst: ValueId(id),
            val: 1,
            ty: IrType::I64,
        }
    }

    fn intrinsic_module(kind: IntrinsicKind, argc: u32, dst: Option<IrType>, len: bool) -> IrModule {
        let mut insts: Vec<Inst> = (0..argc).map(word_const).collect();
        let mut types = vec![IrType::I64; argc as usize];
        let dst_id = dst.map(|t| {
            types.push(t);
            ValueId(types.len() as u32 - 1)
        });
        let len_id = len.then(|| {
            types.push(IrType::I64);
            ValueId(types.len() as u32 - 1)
        });
        insts.push(Inst::Intrinsic {
            dst: dst_id,
            dst_len: len_id,
            kind,
            args: (0..argc).map(ValueId).collect(),
        });
        single_block(insts, types)
    }

    #[test]
    fn new_intrinsic_shapes_are_checked() {
        use IntrinsicKind as K;
        let w = Some(IrType::I64);
        let table = [
            (K::MemMove, 3, None, false),
            (K::Trap, 0, None, false),
            (K::AtomicLoad, 1, w, false),
            (K::AtomicStore, 2, None, false),
            (K::AtomicCas, 3, w, false),
            (K::AtomicFetchAdd, 2, w, false),
            (K::ThreadSpawn, 2, w, false),
            (K::ThreadJoin, 1, w, false),
            (K::OsExit, 1, None, false),
            (K::OsEnvLen, 2, w, false),
            (K::OsEnv, 2, Some(IrType::Ptr), true),
            (K::OsSyscall6, 7, w, false),
        ];
        for (kind, argc, dst, len) in table {
            assert_eq!(verify_module(&intrinsic_module(kind, argc, dst, len)), Ok(()));
            let rejects = |m: IrModule, what: &str| {
                let errs = verify_module(&m).unwrap_err();
                assert!(errs.iter().any(|e| e.contains(what)), "{:?}: {:?}", kind, errs);
            };
            rejects(intrinsic_module(kind, argc + 1, dst, len), "args, expected");
            let flipped = if dst.is_some() { None } else { w };
            rejects(intrinsic_module(kind, argc, flipped, len), "has dst=");
            rejects(intrinsic_module(kind, argc, dst, !len), "has dst_len=");
            if dst.is_some() {
                let bad = intrinsic_module(kind, argc, Some(IrType::I8), len);
                rejects(bad, "dst has type I8");
            }
            if argc > 0 {
                let mut bad = intrinsic_module(kind, argc, dst, len);
                bad.functions[0].value_types[0] = IrType::I8;
                bad.functions[0].blocks[0].insts[0] = Inst::ConstInt {
                    dst: ValueId(0),
                    val: 1,
                    ty: IrType::I8,
                };
                rejects(bad, "expected a 64-bit word");
            }
        }
    }

    #[test]
    fn func_addr_requires_thread_entry_signature() {
        let addr = |func: u32, ty: IrType| {
            single_block(
                vec![Inst::FuncAddr {
                    dst: ValueId(0),
                    func: FuncId(func),
                }],
                vec![ty],
            )
        };
        let ok = addr(1, IrType::Ptr);
        assert_eq!(verify_module(&ok), Ok(()));
        let inst = &ok.functions[0].blocks[0].insts[0];
        assert_eq!(inst.defs(), vec![ValueId(0)]);
        assert!(inst.uses().is_empty());
        assert!(inst.is_pure());
        assert!(crate::fmt::format_module(&ok).contains("v0: ptr = func_addr @thread$f"));

        let rejects = |m: &IrModule, what: &str| {
            let errs = verify_module(m).unwrap_err();
            assert!(errs.iter().any(|e| e.contains(what)), "{:?}", errs);
        };
        rejects(&addr(1, IrType::I64), "dst must be Ptr");
        rejects(&addr(7, IrType::Ptr), "out of bounds");
        rejects(&addr(0, IrType::Ptr), "signature (Ptr) -> I64");

        let mut wrong_param = addr(1, IrType::Ptr);
        wrong_param.functions[1].params[0] = IrParam::Scalar {
            name: "cell".to_string(),
            val: ValueId(0),
            ty: IrType::I64,
        };
        rejects(&wrong_param, "signature (Ptr) -> I64");

        let mut wrong_ret = addr(1, IrType::Ptr);
        wrong_ret.functions[1].ret_ty = IrRetTy::Scalar(IrType::Ptr);
        rejects(&wrong_ret, "signature (Ptr) -> I64");
    }
}
