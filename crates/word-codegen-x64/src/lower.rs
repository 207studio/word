use super::*;

#[cfg(test)]
#[test]
fn single_use_integer_comparison_branches_directly() {
    let tokens =
        word_parse::lexer::tokenize("pub fn pick(x: i64) -> i64 { if x < 0 { ret 7; } ret x; }")
            .unwrap();
    let program = word_parse::parser::Parser::new(tokens)
        .parse_program()
        .unwrap();
    let module = compile_to_ir(
        &program,
        LowerOptions {
            keep_pub_exports: true,
        },
    )
    .unwrap();
    let mut cg = CodegenX64::new(&module, false);
    let func = &module.functions[module.fn_index["pick"].0 as usize];
    cg.emit_function_body(&module, func).unwrap();
    assert!(cg.code.windows(2).any(|w| matches!(w, [0x0f, 0x8c | 0x8d])));
    assert!(!cg.code.windows(2).any(|w| matches!(w, [0x0f, 0x9c | 0x9d])));
}

impl CodegenX64 {
    pub(super) fn compile_ir_fn(&mut self, module: &IrModule, func: &IrFunc) -> Result<(), String> {
        let start = self.code.len();
        self.fn_offsets.insert(func.name.clone(), start);
        self.emit_function_body(module, func)?;
        if let Some(plan) = &mut self.plan {
            let kind = if word_ir::stdio::is_helper(&func.name) {
                plan.planned.insert(func.name.clone());
                SpanKind::Helper
            } else {
                SpanKind::Function
            };
            plan.span(".text", start, self.code.len(), &func.name, kind);
        }
        Ok(())
    }

    pub(super) fn emit_function_body(
        &mut self,
        module: &IrModule,
        func: &IrFunc,
    ) -> Result<(), String> {
        if let Some(c) = func.leaf_const_ret {
            self.emit_mov_rax_imm64(c);
            if matches!(func.ret_ty, IrRetTy::Scalar(t) if t.is_float()) {
                self.emit_gpr_to_xmm(XMM0, RAX);
            }
            self.emit(&[0xc3]);
            return Ok(());
        }

        let frame = FrameLayout::build(func)?;

        self.emit(&[0x55, 0x48, 0x89, 0xe5]);
        for &id in &frame.allocation.used_gprs {
            self.emit_push_pop(Reg::new(id), 0x50);
        }
        self.emit_frame_alloc(frame.frame_size - frame.saved_bytes());
        self.emit_params(func, &frame)?;

        let mut block_offsets: Vec<Option<usize>> = vec![None; func.blocks.len()];
        let mut block_fixups: Vec<(usize, usize)> = Vec::new();

        let uses = func.use_counts();
        let exits = select::plan(func, &frame, &uses);
        let vectors = word_ir::simd::plans(func);
        for (bb_idx, bb) in func.blocks.iter().enumerate() {
            let mut insts = match &exits[bb_idx] {
                select::Exit::Omit => continue,
                select::Exit::Normal => bb.insts.as_slice(),
                select::Exit::Select(_) => &bb.insts[..bb.insts.len() - 1],
            };
            let mut branch = None;
            if let (
                select::Exit::Normal,
                Terminator::Branch { cond, .. },
                Some(Inst::BinOp { dst, op, lhs, rhs }),
            ) = (&exits[bb_idx], &bb.term, insts.last())
            {
                let ty = value_type(func, *lhs)?;
                if dst == cond && uses[dst.0 as usize] == 1 && !ty.is_float() {
                    if let Some(cc) = integer::condition(*op, ty.is_unsigned64()) {
                        branch = Some((cc, frame.value(*lhs)?, frame.value(*rhs)?));
                        insts = &insts[..insts.len() - 1];
                    }
                }
            }
            block_offsets[bb_idx] = Some(self.code.len());
            if let Some(plan) = vectors[bb_idx].as_ref().filter(|_| !self.is_baremetal) {
                sse2::emit(self, |v| frame.value(v), plan)?;
            }
            while let Some((inst, rest)) = insts.split_first() {
                if let Some((load, count)) = indexed::match_load(insts, func, &frame, &uses) {
                    self.emit_indexed_load(load);
                    insts = &insts[count..];
                } else {
                    self.emit_inst(module, func, &frame, inst)?;
                    insts = rest;
                }
            }
            if let select::Exit::Select(select) = &exits[bb_idx] {
                self.emit_select(select);
                if select.target <= bb_idx
                    || exits[bb_idx + 1..select.target]
                        .iter()
                        .any(|exit| !matches!(exit, select::Exit::Omit))
                {
                    block_fixups.push((self.emit_jmp_placeholder(), select.target));
                }
            } else {
                self.emit_terminator(func, &frame, bb, bb_idx, branch, &mut block_fixups)?;
            }
        }

        for (patch_pos, target_idx) in block_fixups {
            let target_off = block_offsets
                .get(target_idx)
                .and_then(|o| *o)
                .ok_or_else(|| {
                    format!(
                        "codegen (x64): unresolved block bb{} in '{}'",
                        target_idx, func.name
                    )
                })?;
            self.patch_rel32_unchecked(patch_pos, target_off);
        }

        Ok(())
    }

    pub(super) fn emit_epilogue(&mut self, frame: &FrameLayout) {
        if frame.saved_bytes() == 0 {
            self.emit(&[0xc9, 0xc3]);
            return;
        }
        if frame.frame_size != frame.saved_bytes() {
            self.emit_lea_rbp(RSP, -(frame.saved_bytes() as i32));
        }
        for &id in frame.allocation.used_gprs.iter().rev() {
            self.emit_push_pop(Reg::new(id), 0x58);
        }
        self.emit(&[0x5d, 0xc3]);
    }

    pub(super) fn copy_width(size: i32) -> Option<MemWidth> {
        match size {
            1 => Some(MemWidth::U8),
            2 => Some(MemWidth::U16),
            4 => Some(MemWidth::U32),
            8 | 16 => Some(MemWidth::U64),
            _ => None,
        }
    }

    fn emit_inst(
        &mut self,
        module: &IrModule,
        func: &IrFunc,
        frame: &FrameLayout,
        inst: &Inst,
    ) -> Result<(), String> {
        match inst {
            Inst::Debug(event) => self
                .lines
                .event(self.code.len(), event, 6, &frame.slot_disps)?,
            Inst::SourceLine(source) => self.lines.record(self.code.len(), *source),
            Inst::ConstInt { dst, val, .. } => {
                let dst = frame.value(*dst)?;
                if !matches!(dst, Operand::Imm(_)) {
                    self.emit_mov_reg_imm64(dst.output(), *val);
                    self.emit_write(dst, dst.output());
                }
            }
            Inst::StrPtr { dst, str_id } => {
                let str_off = *self
                    .str_rodata_offs
                    .get(str_id.0 as usize)
                    .ok_or_else(|| format!("codegen (x64): invalid StrId({})", str_id.0))?;
                let pos = self.emit_rip_address(frame.value(*dst)?);
                self.str_fixups.push((pos, str_off));
            }
            Inst::BinOp { dst, op, lhs, rhs } => {
                self.emit_binop(
                    *op,
                    value_type(func, *lhs)?,
                    frame.value(*dst)?,
                    frame.value(*lhs)?,
                    frame.value(*rhs)?,
                )?;
            }
            Inst::UnOp { dst, op, val } => {
                self.emit_unop(
                    *op,
                    value_type(func, *val)?,
                    frame.value(*dst)?,
                    frame.value(*val)?,
                )?;
            }
            Inst::MaskU8 { dst, val } => {
                self.emit_int_cast(frame.value(*dst)?, frame.value(*val)?, IrType::U8);
            }
            Inst::ConstFloat { dst, bits, .. } => {
                self.emit_mov_rax_imm64(*bits as i64);
                self.emit_write(frame.value(*dst)?, RAX);
            }
            Inst::Cast { dst, val, from, to } => {
                self.emit_cast(*from, *to, frame.value(*dst)?, frame.value(*val)?);
            }
            Inst::FuncAddr { dst, func } => {
                let target = module.functions.get(func.0 as usize).ok_or_else(|| {
                    format!("codegen (x64): invalid FuncId({}) in FuncAddr", func.0)
                })?;
                let pos = self.emit_rip_address(frame.value(*dst)?);
                self.call_fixups.push((pos, target.name.clone()));
            }
            Inst::SlotAddr { dst, slot } => {
                let disp = *frame
                    .slot_disps
                    .get(slot.0 as usize)
                    .ok_or_else(|| format!("codegen (x64): invalid SlotId({})", slot.0))?;
                let dst = frame.value(*dst)?;
                self.emit_lea_rbp(dst.output(), disp);
                self.emit_write(dst, dst.output());
            }
            Inst::SRetAddr { dst } => {
                let sret_disp = frame.sret_disp.ok_or_else(|| {
                    "codegen (x64): SRetAddr used in function without SRet".to_string()
                })?;
                self.emit_copy(frame.value(*dst)?, Operand::Stack(sret_disp));
            }
            Inst::Load {
                dst,
                addr,
                offset,
                width,
            } => {
                let base = self.input_reg(frame.value(*addr)?, R10);
                let dst = frame.value(*dst)?;
                self.emit_value_load(dst, base, None, *offset, *width);
            }
            Inst::Store {
                addr,
                offset,
                val,
                width,
            } => {
                let base = self.input_reg(frame.value(*addr)?, R10);
                let src = frame.value(*val)?;
                if let Operand::Xmm(reg) = src {
                    self.emit_xmm_store(base, *offset, reg, *width == MemWidth::F32);
                } else {
                    let reg = self.input_reg(src, R11);
                    self.emit_store_reg_disp(base, *offset, reg, *width);
                }
            }
            Inst::MemCopy { dst, src, size } => {
                if *size > 0 {
                    let to = self.input_reg(frame.value(*dst)?, R10);
                    let from = self.input_reg(frame.value(*src)?, R11);
                    memcopy::emit(self, to, from, *size, !self.is_baremetal);
                }
            }
            Inst::MemZero { dst, size } => {
                if *size <= 0 {
                    return Ok(());
                }
                self.emit_mov_reg_imm64(RAX, 0);
                if let Some(width) = Self::copy_width(*size) {
                    let dst = self.input_reg(frame.value(*dst)?, R10);
                    self.emit_store_reg_disp(dst, 0, RAX, width);
                    if *size == 16 {
                        self.emit_store_reg_disp(dst, 8, RAX, width);
                    }
                } else {
                    self.emit_read(RDI, frame.value(*dst)?);
                    self.emit_mov_reg_imm64(RCX, i64::from(*size));
                    self.emit(&[0xfc, 0xf3, 0xaa]);
                }
            }
            Inst::Call { .. } | Inst::CallTable { .. } | Inst::ExternCall { .. } => {
                self.emit_call(module, frame, inst)?;
            }
            Inst::Intrinsic {
                dst,
                dst_len,
                kind,
                args,
            } => {
                self.emit_intrinsic(frame, *kind, args, *dst, *dst_len)?;
            }
        }
        Ok(())
    }

    fn emit_edge_copies(&mut self, frame: &FrameLayout, copies: Vec<CopyOp>) {
        for op in copies {
            match op {
                CopyOp::Move { src, dst } => self.emit_copy(frame.operand(dst), frame.operand(src)),
                CopyOp::SaveToScratch { src } => self.emit_read(R10, frame.operand(src)),
                CopyOp::RestoreFromScratch { dst } => self.emit_write(frame.operand(dst), R10),
            }
        }
    }

    fn emit_terminator(
        &mut self,
        func: &IrFunc,
        frame: &FrameLayout,
        bb: &BasicBlock,
        bb_idx: usize,
        branch: Option<(u8, Operand, Operand)>,
        block_fixups: &mut Vec<(usize, usize)>,
    ) -> Result<(), String> {
        match &bb.term {
            Terminator::Jump { target, args } => {
                let target_idx = target.0 as usize;
                let target_bb = func.blocks.get(target_idx).ok_or_else(|| {
                    format!(
                        "codegen (x64): Jump target bb{} out of bounds in '{}'",
                        target.0, func.name
                    )
                })?;
                self.emit_edge_copies(frame, frame.allocation.edge_copies(target_bb, args)?);
                if target_idx != bb_idx + 1 {
                    let pos = self.emit_jmp_placeholder();
                    block_fixups.push((pos, target_idx));
                }
            }
            Terminator::Branch {
                cond,
                then_bb,
                then_args,
                else_bb,
                else_args,
            } => {
                let then_idx = then_bb.0 as usize;
                let else_idx = else_bb.0 as usize;
                let then_block = func.blocks.get(then_idx).ok_or_else(|| {
                    format!(
                        "codegen (x64): Branch then target bb{} out of bounds in '{}'",
                        then_bb.0, func.name
                    )
                })?;
                let else_block = func.blocks.get(else_idx).ok_or_else(|| {
                    format!(
                        "codegen (x64): Branch else target bb{} out of bounds in '{}'",
                        else_bb.0, func.name
                    )
                })?;

                let then_copies = frame.allocation.edge_copies(then_block, then_args)?;
                let else_copies = frame.allocation.edge_copies(else_block, else_args)?;
                let yes = if let Some((cc, lhs, rhs)) = branch {
                    if rhs == Operand::Imm(0) {
                        self.emit_test(lhs);
                    } else {
                        self.emit_cmp(lhs, rhs);
                    }
                    0x80 | cc
                } else {
                    self.emit_test(frame.value(*cond)?);
                    0x85
                };

                let (last_idx, last_copies) = if else_copies.is_empty()
                    && (then_idx == bb_idx + 1 || !then_copies.is_empty())
                {
                    block_fixups.push((self.emit_jcc_placeholder(yes ^ 1), else_idx));
                    (then_idx, then_copies)
                } else if then_copies.is_empty() {
                    block_fixups.push((self.emit_jcc_placeholder(yes), then_idx));
                    (else_idx, else_copies)
                } else {
                    let jz_else = self.emit_jcc_placeholder(yes ^ 1);
                    self.emit_edge_copies(frame, then_copies);
                    block_fixups.push((self.emit_jmp_placeholder(), then_idx));
                    self.patch_rel32_unchecked(jz_else, self.code.len());
                    (else_idx, else_copies)
                };
                self.emit_edge_copies(frame, last_copies);
                if last_idx != bb_idx + 1 {
                    block_fixups.push((self.emit_jmp_placeholder(), last_idx));
                }
            }
            Terminator::Return { val, len } => {
                if let Some(sret_disp) = frame.sret_disp {
                    self.emit_load_rbp(RAX, sret_disp);
                } else if matches!(func.ret_ty, IrRetTy::Scalar(t) if t.is_float()) {
                    let v = val.ok_or("codegen (x64): missing float return value")?;
                    self.emit_xmm_read(XMM0, frame.value(v)?.float()?);
                } else {
                    if let Some(v) = val {
                        self.emit_read(RAX, frame.value(*v)?);
                    } else {
                        self.emit(&[0x31, 0xc0]);
                    }
                    if let Some(l) = len {
                        self.emit_read(RDX, frame.value(*l)?);
                    }
                }
                self.emit_epilogue(frame);
            }
            Terminator::Unreachable => {
                self.emit(&[0x0f, 0x0b]);
            }
        }
        Ok(())
    }
}
