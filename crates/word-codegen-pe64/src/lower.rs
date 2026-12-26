use super::*;

impl CodegenPe64 {
    pub(super) fn compile_func(&mut self, func: &IrFunc) -> Result<(), String> {
        self.targets
            .insert(CallTarget::Func(func.id), self.code.len());

        if func.is_extern_c && matches!(func.ret_ty, IrRetTy::Slice | IrRetTy::SRet(_)) {
            return Err(format!(
                "codegen (pe64): exported function '{}' must return a scalar or unit",
                func.name
            ));
        }

        if let Some(c) = func.leaf_const_ret {
            self.emit_mov_rax_imm64(c);
            self.emit_export_float_return(func);
            self.emit(&[0xc3]);
            return Ok(());
        }

        let layout = FnLayout::build(func)?;

        self.emit_prologue(&layout.frame);

        let mut abi_slot: usize = 0;
        if let Some(sret_disp) = layout.sret_disp {
            self.emit_store_reg_disp(RSP, sret_disp, RCX, MemWidth::I64);
            abi_slot = 1;
        }
        for param in &func.params {
            match *param {
                IrParam::Scalar { val, ty, .. } => {
                    let c_ty = func.is_extern_c.then_some(ty);
                    self.emit_incoming(abi_slot, val, c_ty, &layout)?;
                    abi_slot += 1;
                }
                IrParam::AggPtr { ptr, .. } => {
                    self.emit_incoming(abi_slot, ptr, None, &layout)?;
                    abi_slot += 1;
                }
                IrParam::Slice { ptr, len, .. } => {
                    self.emit_incoming(abi_slot, ptr, None, &layout)?;
                    self.emit_incoming(abi_slot + 1, len, None, &layout)?;
                    abi_slot += 2;
                }
            }
        }

        let vectors = word_ir::simd::plans(func);
        let mut block_offsets = vec![0usize; func.blocks.len()];
        let mut jump_patches: Vec<(usize, usize)> = Vec::new();

        for (bb_idx, bb) in func.blocks.iter().enumerate() {
            block_offsets[bb_idx] = self.code.len();
            if let Some(plan) = &vectors[bb_idx] {
                sse2::emit(self, |v| layout.value(v), plan)?;
            }
            for inst in &bb.insts {
                self.compile_inst(func, inst, &layout)?;
            }
            let next_bb = if bb_idx + 1 < func.blocks.len() {
                Some(bb_idx + 1)
            } else {
                None
            };
            self.compile_terminator(func, &bb.term, next_bb, &layout, &mut jump_patches)?;
        }

        for (patch_pos, target_bb) in jump_patches {
            let target_off = *block_offsets
                .get(target_bb)
                .ok_or_else(|| format!("codegen (pe64): invalid target BlockId({})", target_bb))?;
            self.patch_rel32(patch_pos, target_off)?;
        }

        Ok(())
    }

    fn emit_incoming(
        &mut self,
        slot: usize,
        val: ValueId,
        c_ty: Option<IrType>,
        layout: &FnLayout,
    ) -> Result<(), String> {
        let dst = layout.output(val)?;
        let src = if let Some(&reg) = ABI_ARG_REGS.get(slot) {
            if c_ty.is_some_and(IrType::is_float) {
                self.emit_xmm_to_gpr(RAX, Reg::new(slot as u8), true);
                RAX
            } else {
                reg
            }
        } else {
            self.emit_load_reg_disp(dst, RSP, layout.incoming_disp(slot)?, MemWidth::I64);
            dst
        };
        if let Some(ty) = c_ty {
            self.emit_canonical(dst, src, ty);
            self.emit_store_val(val, dst, layout)
        } else {
            self.emit_store_val(val, src, layout)
        }
    }

    fn emit_export_float_return(&mut self, func: &IrFunc) {
        if !func.is_extern_c {
            return;
        }
        match func.ret_ty {
            IrRetTy::Scalar(ty) if ty.is_float() => {
                self.emit_mov_to_xmm(XMM0, RAX, ty == IrType::F64)
            }
            _ => {}
        }
    }

    fn value_type(func: &IrFunc, val: ValueId) -> Result<IrType, String> {
        func.value_types
            .get(val.0 as usize)
            .copied()
            .ok_or_else(|| format!("codegen (pe64): invalid ValueId({})", val.0))
    }

    fn emit_call_args(
        &mut self,
        func: &IrFunc,
        args: &[ValueId],
        sret: Option<ValueId>,
        layout: &FnLayout,
    ) -> Result<(), String> {
        for (idx, arg) in sret.into_iter().chain(args.iter().copied()).enumerate() {
            if let Some(&reg) = ABI_ARG_REGS.get(idx) {
                self.emit_load_val(reg, arg, layout)?;
                if Self::value_type(func, arg)?.is_float() {
                    self.emit_gpr_to_xmm(Reg::new(idx as u8), reg);
                }
            } else {
                let src = self.emit_input(arg, RAX, layout)?;
                self.emit_store_reg_disp(RSP, (idx * 8) as i32, src, MemWidth::I64);
            }
        }
        Ok(())
    }

    fn compile_inst(
        &mut self,
        func: &IrFunc,
        inst: &Inst,
        layout: &FnLayout,
    ) -> Result<(), String> {
        match inst {
            Inst::Debug(_) | Inst::SourceLine(_) => {}
            Inst::ConstInt { dst, val, .. } => {
                if !matches!(layout.location(*dst)?, Location::Immediate(_)) {
                    let out = layout.output(*dst)?;
                    self.emit_mov_reg_imm64(out, *val);
                    self.emit_store_val(*dst, out, layout)?;
                }
            }
            Inst::StrPtr { dst, str_id } => {
                let roff = *self
                    .str_offsets
                    .get(str_id.0 as usize)
                    .ok_or_else(|| format!("codegen (pe64): invalid StrId({})", str_id.0))?;
                let out = layout.output(*dst)?;
                self.emit_lea_str(out, roff);
                self.emit_store_val(*dst, out, layout)?;
            }
            Inst::BinOp { dst, op, lhs, rhs } => {
                let ty = Self::value_type(func, *lhs)?;
                if ty.is_float() != op.is_float() {
                    return Err(format!(
                        "codegen (pe64): BinOp {op:?} is invalid on operands of type {ty:?}"
                    ));
                }
                self.emit_binop(
                    *op,
                    ty,
                    layout.value(*dst)?,
                    layout.value(*lhs)?,
                    layout.value(*rhs)?,
                )?;
            }
            Inst::UnOp { dst, op, val } => {
                let ty = Self::value_type(func, *val)?;
                if ty.is_float() != matches!(op, word_ir::IrUnOp::FNeg) {
                    return Err(format!(
                        "codegen (pe64): UnOp {op:?} is invalid on operand of type {ty:?}"
                    ));
                }
                self.emit_unop(*op, ty, layout.value(*dst)?, layout.value(*val)?)?;
            }
            Inst::ConstFloat { dst, bits, .. } => {
                self.emit_mov_rax_imm64(*bits as i64);
                self.emit_store_val(*dst, RAX, layout)?;
            }
            Inst::Cast { dst, val, from, to } => {
                self.emit_cast(*from, *to, layout.value(*dst)?, layout.value(*val)?);
            }
            Inst::ExternCall {
                dst,
                name,
                args,
                arg_tys,
                ret_ty,
            } => {
                let declared = self.externs.get(name).ok_or_else(|| {
                    format!("codegen (pe64): unresolved extern symbol '{}'", name)
                })?;
                if declared.arg_tys != *arg_tys
                    || declared.ret_ty != *ret_ty
                    || args.len() != arg_tys.len()
                    || dst.is_some() == (*ret_ty == IrType::Unit)
                {
                    return Err(format!(
                        "codegen (pe64): extern call '{}' does not match its declaration",
                        name
                    ));
                }
                for (&arg, &ty) in args.iter().zip(arg_tys) {
                    if ty == IrType::Unit
                        || Self::value_type(func, arg)?.is_float() != ty.is_float()
                    {
                        return Err(format!(
                            "codegen (pe64): extern call '{}' has an argument of the wrong class",
                            name
                        ));
                    }
                }
                self.emit_call_args(func, args, None, layout)?;
                self.emit_import_call(MSVCRT, name);
                if let Some(d) = dst {
                    if ret_ty.is_float() {
                        self.emit_xmm_to_gpr(RAX, XMM0, *ret_ty == IrType::F64);
                    } else {
                        self.emit_canonical(RAX, RAX, *ret_ty);
                    }
                    self.emit_store_val(*d, RAX, layout)?;
                }
            }
            Inst::MaskU8 { dst, val } => {
                self.emit_int_cast(layout.value(*dst)?, layout.value(*val)?, IrType::U8);
            }
            Inst::FuncAddr { dst, func: target } => {
                let out = layout.output(*dst)?;
                self.emit_lea_code(out, CallTarget::Func(*target));
                self.emit_store_val(*dst, out, layout)?;
            }
            Inst::SlotAddr { dst, slot } => {
                let disp = layout.slot_disp(*slot)?;
                let out = layout.output(*dst)?;
                self.emit_lea_reg_disp(out, RSP, disp);
                let align = func.slots[slot.0 as usize].align;
                if align > 16 {
                    self.emit_alu(Alu::And, out, Operand::Imm(-align));
                }
                self.emit_store_val(*dst, out, layout)?;
            }
            Inst::SRetAddr { dst } => {
                let sret_disp = layout.sret_disp.ok_or_else(|| {
                    "codegen (pe64): SRetAddr in function without SRet return".to_string()
                })?;
                let out = layout.output(*dst)?;
                self.emit_load_reg_disp(out, RSP, sret_disp, MemWidth::I64);
                self.emit_store_val(*dst, out, layout)?;
            }
            Inst::Load {
                dst,
                addr,
                offset,
                width,
            } => {
                let base = self.emit_input(*addr, RCX, layout)?;
                let out = layout.output(*dst)?;
                self.emit_load_reg_disp(out, base, *offset, *width);
                self.emit_store_val(*dst, out, layout)?;
            }
            Inst::Store {
                addr,
                offset,
                val,
                width,
            } => {
                let base = self.emit_input(*addr, RCX, layout)?;
                let src = self.emit_input(*val, RAX, layout)?;
                self.emit_store_reg_disp(base, *offset, src, *width);
            }
            Inst::MemCopy { dst, src, size } => {
                if *size < 0 {
                    return Err(format!("codegen (pe64): negative MemCopy size {}", size));
                }
                if *size > 0 {
                    let to = self.emit_input(*dst, RCX, layout)?;
                    let from = self.emit_input(*src, RDX, layout)?;
                    self.emit_overlap_safe_memcpy(to, from, *size)?;
                }
            }
            Inst::MemZero { dst, size } => {
                if *size < 0 {
                    return Err(format!("codegen (pe64): negative MemZero size {}", size));
                }
                if *size > 0 {
                    let to = self.emit_input(*dst, RCX, layout)?;
                    self.emit_memzero(to, *size)?;
                }
            }
            Inst::Call {
                dst,
                dst_len,
                callee,
                args,
                sret,
            } => {
                self.emit_call_args(func, args, *sret, layout)?;
                self.emit_call_target(CallTarget::Func(*callee));

                if let Some(d) = dst {
                    self.emit_store_val(*d, RAX, layout)?;
                }
                if let Some(dl) = dst_len {
                    self.emit_store_val(*dl, RDX, layout)?;
                }
            }
            Inst::Intrinsic {
                dst,
                dst_len,
                kind,
                args,
            } => {
                self.compile_intrinsic(*kind, args, *dst, *dst_len, layout)?;
            }
        }
        Ok(())
    }

    fn compile_intrinsic(
        &mut self,
        kind: IntrinsicKind,
        args: &[ValueId],
        dst: Option<ValueId>,
        dst_len: Option<ValueId>,
        layout: &FnLayout,
    ) -> Result<(), String> {
        if let Some((cat, name)) = forbidden_pe64_intrinsic(kind) {
            return Err(format!(
                "codegen (pe64): {} '{}' is not supported on Windows PE32+ target",
                cat, name
            ));
        }
        match kind {
            IntrinsicKind::IoWriteStr | IntrinsicKind::IoWriteFloat => {
                if args.len() != 2 {
                    return Err(format!(
                        "codegen (pe64): IoWriteStr expects 2 args, got {}",
                        args.len()
                    ));
                }
                self.emit_mov_reg_imm64(RCX, 1);
                self.emit_load_val(RDX, args[0], layout)?;
                self.emit_load_val(R8, args[1], layout)?;
                self.emit_call_target(CallTarget::WinWrite);
            }
            IntrinsicKind::IoWrite => match args.len() {
                1 => {
                    self.emit_load_val(RCX, args[0], layout)?;
                    self.emit_mov_reg_imm64(RDX, 0);
                    self.emit_call_target(CallTarget::PrintI64);
                }
                2 => {
                    self.emit_mov_reg_imm64(RCX, 1);
                    self.emit_load_val(RDX, args[0], layout)?;
                    self.emit_load_val(R8, args[1], layout)?;
                    self.emit_call_target(CallTarget::WinWrite);
                }
                3 => {
                    self.emit_load_val(RCX, args[0], layout)?;
                    self.emit_load_val(RDX, args[1], layout)?;
                    self.emit_load_val(R8, args[2], layout)?;
                    self.emit_call_target(CallTarget::WinWrite);
                }
                n => {
                    return Err(format!(
                        "codegen (pe64): IoWrite expects 1, 2, or 3 args, got {}",
                        n
                    ));
                }
            },
            IntrinsicKind::IoPrintI64 => match args.len() {
                1 => {
                    self.emit_load_val(RCX, args[0], layout)?;
                    self.emit_mov_reg_imm64(RDX, 0);
                    self.emit_call_target(CallTarget::PrintI64);
                }
                2 => {
                    self.emit_load_val(RCX, args[0], layout)?;
                    self.emit_load_val(RDX, args[1], layout)?;
                    self.emit_call_target(CallTarget::PrintI64);
                }
                n => {
                    return Err(format!(
                        "codegen (pe64): IoPrintI64 expects 1 or 2 args, got {}",
                        n
                    ));
                }
            },
            IntrinsicKind::IoPrintln => match args.len() {
                1 => {
                    self.emit_load_val(RCX, args[0], layout)?;
                    self.emit_mov_reg_imm64(RDX, 1);
                    self.emit_call_target(CallTarget::PrintI64);
                }
                2 => {
                    self.emit_load_val(RCX, args[0], layout)?;
                    self.emit_load_val(RDX, args[1], layout)?;
                    self.emit_call_target(CallTarget::WinWriteln);
                }
                n => {
                    return Err(format!(
                        "codegen (pe64): IoPrintln expects 1 or 2 args, got {}",
                        n
                    ));
                }
            },
            IntrinsicKind::ClockNowNs => {
                if !args.is_empty() {
                    return Err(format!(
                        "codegen (pe64): ClockNowNs expects 0 args, got {}",
                        args.len()
                    ));
                }
                self.emit_call_target(CallTarget::WinQpc);
            }
            IntrinsicKind::MemAlloc => {
                if args.len() != 1 {
                    return Err(format!(
                        "codegen (pe64): MemAlloc expects 1 arg, got {}",
                        args.len()
                    ));
                }
                self.emit_load_val(RCX, args[0], layout)?;
                self.emit_call_target(CallTarget::WinAlloc);
            }
            IntrinsicKind::MemRealloc => {
                let [ptr, old, new] = args else {
                    return Err(format!(
                        "codegen (pe64): MemRealloc expects 3 args, got {}",
                        args.len()
                    ));
                };
                self.emit_load_val(RCX, *ptr, layout)?;
                self.emit_load_val(RDX, *old, layout)?;
                self.emit_load_val(R8, *new, layout)?;
                self.emit_call_target(CallTarget::WinRealloc);
            }
            IntrinsicKind::MemFree => {
                if args.len() != 2 {
                    return Err(format!(
                        "codegen (pe64): MemFree expects 2 args, got {}",
                        args.len()
                    ));
                }
                self.emit_load_val(RCX, args[0], layout)?;
                self.emit_call_target(CallTarget::WinFree);
            }
            _ => return self.compile_os_intrinsic(kind, args, dst, dst_len, layout),
        }
        if let Some(d) = dst {
            self.emit_store_val(d, RAX, layout)?;
        }
        Ok(())
    }

    fn emit_parallel_block_copies(
        &mut self,
        func: &IrFunc,
        target_bb: usize,
        args: &[ValueId],
        layout: &FnLayout,
    ) -> Result<(), String> {
        let target = func
            .blocks
            .get(target_bb)
            .ok_or_else(|| format!("codegen (pe64): invalid target BlockId({})", target_bb))?;
        for op in layout.allocation.edge_copies(target, args)? {
            match op {
                CopyOp::Move { src, dst } => {
                    self.emit_copy(layout.operand(dst), layout.operand(src))
                }
                CopyOp::SaveToScratch { src } => self.emit_read(R10, layout.operand(src)),
                CopyOp::RestoreFromScratch { dst } => self.emit_write(layout.operand(dst), R10),
            }
        }
        Ok(())
    }

    fn compile_terminator(
        &mut self,
        func: &IrFunc,
        term: &Terminator,
        next_bb: Option<usize>,
        layout: &FnLayout,
        jump_patches: &mut Vec<(usize, usize)>,
    ) -> Result<(), String> {
        match term {
            Terminator::Jump { target, args } => {
                let tid = target.0 as usize;
                self.emit_parallel_block_copies(func, tid, args, layout)?;
                if next_bb != Some(tid) {
                    let pos = self.emit_jmp_placeholder();
                    jump_patches.push((pos, tid));
                }
            }
            Terminator::Branch {
                cond,
                then_bb,
                then_args,
                else_bb,
                else_args,
            } => {
                let tid = then_bb.0 as usize;
                let eid = else_bb.0 as usize;
                self.emit_test(layout.value(*cond)?);
                if then_args.is_empty() && else_args.is_empty() {
                    if next_bb == Some(eid) {
                        let pos = self.emit_jnz_placeholder();
                        jump_patches.push((pos, tid));
                    } else if next_bb == Some(tid) {
                        let pos = self.emit_jz_placeholder();
                        jump_patches.push((pos, eid));
                    } else {
                        let pos_t = self.emit_jnz_placeholder();
                        jump_patches.push((pos_t, tid));
                        let pos_e = self.emit_jmp_placeholder();
                        jump_patches.push((pos_e, eid));
                    }
                } else {
                    let jz_else = self.emit_jz_placeholder();
                    self.emit_parallel_block_copies(func, tid, then_args, layout)?;
                    let pos_t = self.emit_jmp_placeholder();
                    jump_patches.push((pos_t, tid));
                    let else_off = self.code.len();
                    self.patch_rel32(jz_else, else_off)?;
                    self.emit_parallel_block_copies(func, eid, else_args, layout)?;
                    if next_bb != Some(eid) {
                        let pos_e = self.emit_jmp_placeholder();
                        jump_patches.push((pos_e, eid));
                    }
                }
            }
            Terminator::Return { val, len } => {
                match func.ret_ty {
                    IrRetTy::Unit => {
                        self.emit(&[0x31, 0xc0]);
                    }
                    IrRetTy::Scalar(_) => {
                        if let Some(v) = val {
                            self.emit_load_val(RAX, *v, layout)?;
                        } else {
                            self.emit(&[0x31, 0xc0]);
                        }
                    }
                    IrRetTy::Slice => {
                        let pv = val.ok_or_else(|| {
                            "codegen (pe64): Slice return missing ptr value".to_string()
                        })?;
                        let lv = len.ok_or_else(|| {
                            "codegen (pe64): Slice return missing len value".to_string()
                        })?;
                        self.emit_load_val(RAX, pv, layout)?;
                        self.emit_load_val(RDX, lv, layout)?;
                    }
                    IrRetTy::SRet(_) => {
                        let sret_disp = layout.sret_disp.ok_or_else(|| {
                            "codegen (pe64): missing sret slot in SRet return".to_string()
                        })?;
                        self.emit_load_reg_disp(RAX, RSP, sret_disp, MemWidth::I64);
                    }
                }
                self.emit_export_float_return(func);
                self.emit_epilogue(&layout.frame);
            }
            Terminator::Unreachable => {
                self.emit(&[0x0f, 0x0b]);
            }
        }
        Ok(())
    }

    fn emit_overlap_safe_memcpy(&mut self, to: Reg, from: Reg, size: i32) -> Result<(), String> {
        match size {
            1 => {
                self.emit_load_reg_disp(RAX, from, 0, MemWidth::U8);
                self.emit_store_reg_disp(to, 0, RAX, MemWidth::U8);
            }
            8 => {
                self.emit_load_reg_disp(RAX, from, 0, MemWidth::I64);
                self.emit_store_reg_disp(to, 0, RAX, MemWidth::I64);
            }
            16 => {
                self.emit_load_reg_disp(RAX, from, 0, MemWidth::I64);
                self.emit_load_reg_disp(R8, from, 8, MemWidth::I64);
                self.emit_store_reg_disp(to, 0, RAX, MemWidth::I64);
                self.emit_store_reg_disp(to, 8, R8, MemWidth::I64);
            }
            n => {
                self.emit_mov_reg_reg(RCX, to);
                self.emit_mov_reg_reg(RDX, from);
                self.emit(&[0x48, 0x39, 0xd1]);
                let je_done = self.emit_jz_placeholder();
                let jb_fwd = self.emit_jcc_placeholder(0x82);

                self.emit_mov_reg_imm64(R8, n as i64);
                let bwd_top = self.code.len();
                self.emit(&[0x49, 0xff, 0xc8]);
                self.emit(&[0x42, 0x8a, 0x04, 0x02]);
                self.emit(&[0x42, 0x88, 0x04, 0x01]);
                self.emit(&[0x4d, 0x85, 0xc0]);
                let jnz_bwd = self.emit_jnz_placeholder();
                self.patch_rel32(jnz_bwd, bwd_top)?;
                let jmp_done = self.emit_jmp_placeholder();

                let fwd_off = self.code.len();
                self.patch_rel32(jb_fwd, fwd_off)?;
                self.emit(&[0x45, 0x31, 0xc0]);
                self.emit_mov_reg_imm64(R9, n as i64);
                let fwd_top = self.code.len();
                self.emit(&[0x42, 0x8a, 0x04, 0x02]);
                self.emit(&[0x42, 0x88, 0x04, 0x01]);
                self.emit(&[0x49, 0xff, 0xc0]);
                self.emit(&[0x4d, 0x39, 0xc8]);
                let jb_loop = self.emit_jcc_placeholder(0x82);
                self.patch_rel32(jb_loop, fwd_top)?;

                let done_off = self.code.len();
                self.patch_rel32(je_done, done_off)?;
                self.patch_rel32(jmp_done, done_off)?;
            }
        }
        Ok(())
    }

    fn emit_memzero(&mut self, to: Reg, size: i32) -> Result<(), String> {
        self.emit(&[0x31, 0xc0]);
        match size {
            1 => self.emit_store_reg_disp(to, 0, RAX, MemWidth::U8),
            8 => self.emit_store_reg_disp(to, 0, RAX, MemWidth::I64),
            16 => {
                self.emit_store_reg_disp(to, 0, RAX, MemWidth::I64);
                self.emit_store_reg_disp(to, 8, RAX, MemWidth::I64);
            }
            n => {
                self.emit_mov_reg_reg(RCX, to);
                self.emit_mov_reg_imm64(R8, n as i64);
                let top = self.code.len();
                self.emit(&[0x49, 0xff, 0xc8]);
                self.emit(&[0x42, 0x88, 0x04, 0x01]);
                self.emit(&[0x4d, 0x85, 0xc0]);
                let jnz = self.emit_jnz_placeholder();
                self.patch_rel32(jnz, top)?;
            }
        }
        Ok(())
    }
}
