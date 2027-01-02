use super::*;

#[cfg(test)]
#[test]
fn branches_on_a_single_use_mask_without_materializing_it() {
    for (mask, opcode, bits) in [
        ("28", 0xf27e_081f, 0xffff_fc1f),
        ("y", 0xea00_001f, 0xffe0_fc1f),
    ] {
        let source = format!(
            "pub fn masked(x: i64, y: i64) -> i64 {{ if (x & {mask}) == 0 {{ ret x; }} ret y; }}"
        );
        let tokens = word_parse::lexer::tokenize(&source).unwrap();
        let program = word_parse::parser::Parser::new(tokens)
            .parse_program()
            .unwrap();
        let artifact = compile_to_object_artifact(&program).unwrap();
        let words: Vec<_> = artifact
            .code
            .as_chunks::<4>()
            .0
            .iter()
            .map(|&bytes| u32::from_le_bytes(bytes))
            .collect();
        assert!(
            words
                .windows(2)
                .any(|p| p[0] & bits == opcode && p[1] >> 24 == 0x54),
            "{words:08x?}"
        );
    }
}

impl CodegenAArch64 {
    fn try_compile_leaf(&mut self, func: &IrFunc) -> bool {
        if let Some(val) = func.leaf_const_ret {
            let imm = if matches!(func.ret_ty, IrRetTy::Scalar(IrType::U8)) {
                (val & 0xFF) as u64
            } else {
                val as u64
            };
            self.emit_mov_imm64(X0, imm);
            self.emit_u32(enc_ret());
            return true;
        }

        if func.blocks.len() != 1
            || !func.blocks[0].params.is_empty()
            || func.params.len() > 8
            || matches!(func.ret_ty, IrRetTy::SRet(_) | IrRetTy::Slice)
            || matches!(func.ret_ty, IrRetTy::Scalar(ty) if ty.is_float())
            || func
                .params
                .iter()
                .any(|p| matches!(p, IrParam::Scalar { ty, .. } if ty.is_float()))
        {
            return false;
        }

        let mut param_regs: BTreeMap<ValueId, (u32, IrType)> = BTreeMap::new();
        for (i, p) in func.params.iter().enumerate() {
            match *p {
                IrParam::Scalar { val, ty, .. } => {
                    param_regs.insert(val, (i as u32, ty));
                }
                IrParam::AggPtr { ptr, .. } => {
                    param_regs.insert(ptr, (i as u32, IrType::Ptr));
                }
                IrParam::Slice { .. } => return false,
            }
        }

        let bb0 = &func.blocks[0];
        let Terminator::Return {
            val: ret_opt,
            len: None,
        } = bb0.term
        else {
            return false;
        };

        let mut consts: BTreeMap<ValueId, i64> = BTreeMap::new();
        let mut compute_inst: Option<&Inst> = None;
        for inst in &bb0.insts {
            match inst {
                Inst::ConstInt { dst, val, .. } => {
                    consts.insert(*dst, *val);
                }
                Inst::BinOp { .. } | Inst::UnOp { .. } | Inst::MaskU8 { .. } => {
                    if compute_inst.is_some() {
                        return false;
                    }
                    compute_inst = Some(inst);
                }
                _ => return false,
            }
        }

        let is_atom = |v: ValueId| param_regs.contains_key(&v) || consts.contains_key(&v);

        let Some(ret_val) = ret_opt else {
            if compute_inst.is_some() {
                return false;
            }
            self.emit_u32(enc_movz(X0, 0, 0));
            self.emit_u32(enc_ret());
            return true;
        };

        match compute_inst {
            None => {
                if !is_atom(ret_val) {
                    return false;
                }
                self.emit_leaf_atom(ret_val, X0, &param_regs, &consts);
            }
            Some(Inst::UnOp { dst, op, val })
                if *dst == ret_val
                    && is_atom(*val)
                    && !matches!(op, IrUnOp::FNeg | IrUnOp::SqrtF64) =>
            {
                let Ok(ty) = value_ty(func, *val) else {
                    return false;
                };
                if ty.is_float() {
                    return false;
                }
                self.emit_leaf_atom(*val, X0, &param_regs, &consts);
                if self.emit_unop(*op, ty, X0, X0).is_err() {
                    return false;
                }
            }
            Some(Inst::MaskU8 { dst, val }) if *dst == ret_val && is_atom(*val) => {
                self.emit_leaf_atom(*val, X0, &param_regs, &consts);
                self.emit_u32(enc_and_u8(X0, X0));
            }
            Some(Inst::BinOp { dst, op, lhs, rhs })
                if *dst == ret_val && is_atom(*lhs) && is_atom(*rhs) && !op.is_float() =>
            {
                let Ok(ty) = value_ty(func, *lhs) else {
                    return false;
                };
                if ty.is_float() {
                    return false;
                }
                let lr = match param_regs.get(lhs) {
                    Some(&(r, IrType::I64 | IrType::U64 | IrType::Usize | IrType::Ptr)) => r,
                    _ => {
                        self.emit_leaf_atom(*lhs, X9, &param_regs, &consts);
                        X9
                    }
                };
                let immediate = consts.get(rhs).copied().is_some_and(|n| {
                    regs::is_immediate(n)
                        && self.try_immediate(*op, ty, X0, lr, Location::Immediate(n))
                });
                if !immediate {
                    let rr = match param_regs.get(rhs) {
                        Some(&(r, IrType::I64 | IrType::U64 | IrType::Usize | IrType::Ptr)) => r,
                        _ => {
                            self.emit_leaf_atom(*rhs, X10, &param_regs, &consts);
                            X10
                        }
                    };
                    if self.emit_ir_binop(*op, ty, X0, lr, rr).is_err() {
                        return false;
                    }
                }
            }
            _ => return false,
        }

        if matches!(func.ret_ty, IrRetTy::Scalar(IrType::U8)) {
            self.emit_u32(enc_and_u8(X0, X0));
        }
        self.emit_u32(enc_ret());
        true
    }

    fn emit_leaf_atom(
        &mut self,
        v: ValueId,
        dst: u32,
        param_regs: &BTreeMap<ValueId, (u32, IrType)>,
        consts: &BTreeMap<ValueId, i64>,
    ) {
        if let Some(&c) = consts.get(&v) {
            self.emit_mov_imm64(dst, c as u64);
            return;
        }
        if let Some(&(r, ty)) = param_regs.get(&v) {
            if r != dst {
                self.emit_u32(enc_mov_reg(dst, r));
            }
            self.emit_canonical(dst, ty);
        }
    }

    pub(super) fn compile_fn(
        &mut self,
        func: &IrFunc,
        module: &IrModule,
        is_object: bool,
    ) -> Result<(), String> {
        self.fn_offsets.insert(func.name.clone(), self.code.len());

        let start = self.code.len();
        if self.try_compile_leaf(func) {
            return Ok(());
        }
        self.code.truncate(start);

        let layout = FnLayout::build(func, self.apple_abi)?;
        if self.frame_limit.is_some_and(|max| layout.frame_size > max) {
            return Err(format!(
                "codegen (aarch64): frame of '{}' ({} bytes) can skip the thread stack guard",
                func.name, layout.frame_size
            ));
        }

        if !layout.frameless {
            self.emit_u32(enc_stp_pre(FP, LR, SP, -2));
            self.emit_u32(enc_mov_sp(FP, SP));
            self.emit_sp_sub(layout.frame_size);
            self.emit_saved_regs(&layout, false);
        }

        if let Some(sret_disp) = layout.sret_disp {
            self.emit_store_fp(sret_disp, X0, MemWidth::I64);
        }

        for inc in &layout.incoming {
            match inc.loc {
                ArgLoc::Gpr(reg) => {
                    self.emit_canonical(reg, inc.ty);
                    self.emit_store_val(inc.val, reg, &layout)?;
                }
                ArgLoc::Fpr(reg) => {
                    self.emit_fp_result(inc.val, reg, inc.ty, &layout)?;
                }
                ArgLoc::Stack { off, width } => {
                    let disp = i32::try_from(off)
                        .ok()
                        .and_then(|o| o.checked_add(16))
                        .ok_or_else(|| "codegen (aarch64): argument area overflow".to_string())?;
                    if inc.ty.is_float() {
                        let reg = layout.output(inc.val, num::FT0)?;
                        self.emit_load_fp(reg, disp, width);
                        self.emit_result(inc.val, reg, inc.ty, &layout)?;
                    } else if inc.ty == IrType::Bool {
                        self.emit_load_fp(X9, disp, width);
                        self.emit_canonical(X9, inc.ty);
                        self.emit_store_val(inc.val, X9, &layout)?;
                    } else {
                        let reg = layout.output(inc.val, X9)?;
                        self.emit_load_fp(reg, disp, width);
                        self.emit_store_val(inc.val, reg, &layout)?;
                    }
                }
            }
        }

        let mut bb_offsets = vec![0usize; func.blocks.len()];
        let mut fixups: Vec<BranchFixup> = Vec::new();

        let vectors = word_ir::simd::schedules(func);
        let order = select::order(func, &layout.exits);
        for (position, &bb_idx) in order.iter().enumerate() {
            let bb = &func.blocks[bb_idx];
            let next = order
                .get(position + 1)
                .copied()
                .unwrap_or(func.blocks.len());
            bb_offsets[bb_idx] = self.code.len();
            if let Some(plan) = vectors[bb_idx] {
                self.emit_simd(&layout, plan)?;
            }
            let mut insts = bb.insts.iter();
            while let Some(inst) = insts.next() {
                if let Inst::BinOp { dst, lhs, rhs, .. } = *inst {
                    match layout.fused[dst.0 as usize] {
                        Some(Fusion::ZeroBranch { .. }) => continue,
                        Some(Fusion::EdgeAdd(param)) => {
                            let reg = layout.output(param, X9)?;
                            let Location::Immediate(n) = layout.loc(rhs)? else {
                                unreachable!()
                            };
                            self.emit_u32(enc_add_imm(reg, reg, n as u32, false));
                            continue;
                        }
                        Some(Fusion::Test) => {
                            let (input, mask) =
                                if matches!(layout.loc(lhs)?, Location::Immediate(_)) {
                                    (rhs, lhs)
                                } else {
                                    (lhs, rhs)
                                };
                            let left = self.gpr(input, X9, &layout)?;
                            match layout.loc(mask)? {
                                Location::Immediate(n)
                                    if n > 0
                                        && n.leading_zeros()
                                            + n.count_ones()
                                            + n.trailing_zeros()
                                            == 64 =>
                                {
                                    let rotation = (64 - n.trailing_zeros()) % 64;
                                    self.emit_u32(
                                        0xf240_001f
                                            | (rotation << 16)
                                            | ((n.count_ones() - 1) << 10)
                                            | (left << 5),
                                    );
                                }
                                _ => {
                                    let right = self.gpr(mask, X10, &layout)?;
                                    self.emit_u32(enc_and(XZR, left, right) | 0x6000_0000);
                                }
                            }
                            break;
                        }
                        Some(Fusion::Branch(_)) => {
                            let ty = value_ty(func, lhs)?;
                            if !ty.is_float()
                                && layout.loc(lhs)? == Location::Immediate(0)
                                && !matches!(layout.loc(rhs)?, Location::Immediate(_))
                            {
                                let right = self.gpr(rhs, X10, &layout)?;
                                self.emit_u32(enc_cmp_reg(XZR, right));
                                continue;
                            }
                            let left = self.left_operand(lhs, ty, &layout)?;
                            if let Location::Immediate(n) = layout.loc(rhs)? {
                                self.emit_u32(enc_cmp_imm(left, n as u32));
                            } else {
                                let right = self.right_operand(rhs, ty, &layout)?;
                                self.emit_compare(ty, left, right);
                            }
                            continue;
                        }
                        Some(Fusion::Madd { dst, addend }) => {
                            let a = self.gpr(lhs, X9, &layout)?;
                            let b = self.gpr(rhs, X10, &layout)?;
                            let c = self.gpr(addend, X11, &layout)?;
                            let reg = layout.output(dst, X9)?;
                            self.emit_u32(enc_madd(reg, a, b, c));
                            self.emit_store_val(dst, reg, &layout)?;
                            insts.next();
                            continue;
                        }
                        Some(Fusion::IndexedLoad { dst, width }) => {
                            let base = self.gpr(lhs, X9, &layout)?;
                            let reg = layout.output(dst, X10)?;
                            if let Location::Immediate(n) = layout.loc(rhs)? {
                                self.emit_load_reg_disp(reg, base, n as i32, width);
                            } else {
                                let index = self.gpr(rhs, X10, &layout)?;
                                self.emit_u32(num::enc_indexed_load(
                                    width, reg, base, index, false,
                                ));
                            }
                            insts.next();
                            self.emit_store_val(dst, reg, &layout)?;
                            continue;
                        }
                        Some(Fusion::Shifted {
                            dst,
                            base,
                            op,
                            right,
                            shift,
                            load,
                        }) => {
                            let offset = self.gpr(lhs, X9, &layout)?;
                            let address = self.gpr(base, X10, &layout)?;
                            let result = load.map_or(dst, |(value, _)| value);
                            let ty = value_ty(func, result)?;
                            let reg =
                                layout.output(result, if ty.is_float() { num::FT0 } else { X9 })?;
                            insts.next();
                            if let Some((_, width)) = load {
                                insts.next();
                                self.emit_u32(num::enc_indexed_load(
                                    width, reg, address, offset, true,
                                ));
                            } else {
                                let encode = match op {
                                    IrBinOp::BitAnd => enc_and,
                                    IrBinOp::BitOr => enc_orr,
                                    IrBinOp::BitXor => enc_eor,
                                    IrBinOp::Add | IrBinOp::WrappingAdd => enc_add_reg,
                                    _ => unreachable!(),
                                };
                                let mode = if !right {
                                    0
                                } else if value_ty(func, lhs)?.is_signed() {
                                    2
                                } else {
                                    1
                                };
                                self.emit_u32(
                                    encode(reg, address, offset) | (mode << 22) | (shift << 10),
                                );
                            }
                            self.emit_result(result, reg, ty, &layout)?;
                            continue;
                        }
                        None => {}
                    }
                }
                self.compile_inst(inst, func, &layout, module, is_object)?;
            }
            if let select::Exit::Select { target, choices } = &layout.exits[bb_idx] {
                self.emit_choices(choices, &layout)?;
                if target.0 as usize != next {
                    let pos = self.emit_b_placeholder();
                    fixups.push(BranchFixup(pos, Branch::Always, *target));
                }
            } else {
                self.compile_terminator(bb, next, func, &layout, &mut fixups)?;
            }
        }

        for BranchFixup(pos, kind, target) in fixups {
            self.patch_branch(pos, kind, bb_offsets[target.0 as usize])?;
        }
        Ok(())
    }

    fn patch_branch(&mut self, pos: usize, kind: Branch, target: usize) -> Result<(), String> {
        match kind {
            Branch::Always => self.patch_b(pos, target),
            Branch::Zero(r) => self.patch_cbz(pos, r, target),
            Branch::Nonzero(r) => self.patch_cbnz(pos, r, target),
            Branch::Flags(cond) => self.patch_b_cond(pos, cond, target),
        }
    }

    pub(super) fn emit_epilogue(&mut self) {
        self.emit_u32(enc_mov_sp(SP, FP));
        self.emit_u32(enc_ldp_post(FP, LR, SP, 2));
        self.emit_u32(enc_ret());
    }

    fn compile_terminator(
        &mut self,
        bb: &BasicBlock,
        next: usize,
        func: &IrFunc,
        layout: &FnLayout,
        fixups: &mut Vec<BranchFixup>,
    ) -> Result<(), String> {
        let copies = |target: BlockId, args: &[ValueId]| {
            layout
                .allocation
                .edge_copies(&func.blocks[target.0 as usize], args)
        };
        match &bb.term {
            Terminator::Jump { target, args } => {
                if !matches!(args.as_slice(), [v] if matches!(layout.fused[v.0 as usize], Some(Fusion::EdgeAdd(_))))
                {
                    self.emit_edge_copies(copies(*target, args)?, layout);
                }
                if target.0 as usize != next {
                    let pos = self.emit_b_placeholder();
                    fixups.push(BranchFixup(pos, Branch::Always, *target));
                }
            }
            Terminator::Branch {
                cond,
                then_bb,
                then_args,
                else_bb,
                else_args,
            } => {
                let (yes, no) = match layout.fused[cond.0 as usize] {
                    Some(Fusion::Branch(cc)) => (Branch::Flags(cc), Branch::Flags(cc ^ 1)),
                    Some(Fusion::ZeroBranch { value, equal }) => {
                        let reg = self.gpr(value, X9, layout)?;
                        if equal {
                            (Branch::Zero(reg), Branch::Nonzero(reg))
                        } else {
                            (Branch::Nonzero(reg), Branch::Zero(reg))
                        }
                    }
                    _ => {
                        let r = self.gpr(*cond, X9, layout)?;
                        (Branch::Nonzero(r), Branch::Zero(r))
                    }
                };
                let then_moves = copies(*then_bb, then_args)?;
                let else_moves = copies(*else_bb, else_args)?;
                let pos = self.emit_b_placeholder();
                let (fallthrough, moves) = if else_moves.is_empty()
                    && (!then_moves.is_empty() || then_bb.0 as usize == next)
                {
                    fixups.push(BranchFixup(pos, no, *else_bb));
                    (*then_bb, then_moves)
                } else {
                    if then_moves.is_empty() {
                        fixups.push(BranchFixup(pos, yes, *then_bb));
                    } else {
                        self.emit_edge_copies(then_moves, layout);
                        let jump = self.emit_b_placeholder();
                        fixups.push(BranchFixup(jump, Branch::Always, *then_bb));
                        self.patch_branch(pos, no, self.code.len())?;
                    }
                    (*else_bb, else_moves)
                };
                self.emit_edge_copies(moves, layout);
                if fallthrough.0 as usize != next {
                    let jump = self.emit_b_placeholder();
                    fixups.push(BranchFixup(jump, Branch::Always, fallthrough));
                }
            }
            Terminator::Return { val, len } => {
                match func.ret_ty {
                    IrRetTy::Unit => {
                        self.emit_u32(enc_movz(X0, 0, 0));
                    }
                    IrRetTy::Scalar(ty) if ty.is_float() => {
                        if let Some(v) = val {
                            self.emit_fp_arg(0, *v, ty, layout)?;
                        } else {
                            self.emit_u32(enc_fmov_from_gpr(0, XZR, ty));
                        }
                    }
                    IrRetTy::Scalar(ir_ty) => {
                        if let Some(v) = val {
                            self.emit_load_val(X0, *v, layout)?;
                            if ir_ty == IrType::U8 {
                                self.emit_u32(enc_and_u8(X0, X0));
                            }
                        } else {
                            self.emit_u32(enc_movz(X0, 0, 0));
                        }
                    }
                    IrRetTy::Slice => {
                        let p = val.ok_or_else(|| {
                            "codegen (aarch64): slice return missing ptr".to_string()
                        })?;
                        let l = len.ok_or_else(|| {
                            "codegen (aarch64): slice return missing len".to_string()
                        })?;
                        self.emit_load_val(X0, p, layout)?;
                        self.emit_load_val(X1, l, layout)?;
                    }
                    IrRetTy::SRet(_) => {
                        let sret_disp = layout.sret_disp.ok_or_else(|| {
                            "codegen (aarch64): missing sret slot on return".to_string()
                        })?;
                        self.emit_load_fp(X0, sret_disp, MemWidth::I64);
                    }
                }
                if self.libsystem_stdout == Some(func.id) {
                    self.emit_darwin_flush();
                }
                if layout.frameless {
                    self.emit_u32(enc_ret());
                } else {
                    self.emit_saved_regs(layout, true);
                    self.emit_epilogue();
                }
            }
            Terminator::Unreachable => {
                self.emit_u32(enc_brk(0));
            }
        }
        Ok(())
    }
}
