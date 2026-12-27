use super::*;

impl FnLowerCtx<'_> {
    pub(crate) fn bind_named(
        &mut self,
        name: String,
        binding: Binding,
        parameter: bool,
    ) -> Result<(), String> {
        if self.mod_ctx.track_lines && name != "_" {
            use word_ir::debug::{DebugEvent, DebugLocal, DebugType};
            let size = self.mod_ctx.layouts.type_size(&binding.ty)?;
            let indirect = matches!(binding.place, Place::Ptr(_));
            let slot = match binding.place {
                Place::Slot(slot) => slot,
                Place::Ptr(ptr) => {
                    let slot = self.alloc_slot(8, 8);
                    let addr = self.emit_slot_addr(slot);
                    self.emit_store(addr, 0, ptr, MemWidth::I64);
                    slot
                }
            };
            let ty = DebugType::new(
                &binding.ty,
                size as u32,
                self.mod_ctx.layouts.is_aggregate_type(&binding.ty),
            );
            self.emit(Inst::Debug(Box::new(DebugEvent::Local(DebugLocal {
                slot,
                name: name.clone(),
                ty,
                parameter,
                indirect,
            }))));
        }
        self.vars.insert(name, binding);
        Ok(())
    }

    pub(crate) fn place_addr(&mut self, place: Place) -> ValueId {
        match place {
            Place::Slot(slot) => self.emit_slot_addr(slot),
            Place::Ptr(ptr) => ptr,
        }
    }

    pub(crate) fn alloc_val(&mut self, ty: IrType) -> ValueId {
        let id = ValueId(self.value_types.len() as u32);
        self.value_types.push(ty);
        id
    }

    pub(crate) fn val_type(&self, v: ValueId) -> IrType {
        self.value_types[v.0 as usize]
    }

    pub(crate) fn alloc_slot(&mut self, size: i32, align: i32) -> SlotId {
        let id = SlotId(self.slots.len() as u32);
        self.slots.push(StackSlot {
            id,
            size: size.max(1),
            align: align.max(1),
        });
        id
    }

    pub(crate) fn alloc_slot_for_type(&mut self, ty: &Type) -> Result<SlotId, String> {
        self.check_supported(ty)?;
        if matches!(ty, Type::Slice(_)) {
            Ok(self.alloc_slot(16, 8))
        } else if self.mod_ctx.layouts.is_aggregate_type(ty) {
            let (sz, align) = type_size_align(&self.mod_ctx.layouts, ty)?;
            Ok(self.alloc_slot(sz, align))
        } else {
            Ok(self.alloc_slot(8, 8))
        }
    }

    pub(crate) fn new_block(&mut self) -> BlockId {
        let id = BlockId(self.blocks.len() as u32);
        self.blocks.push(BasicBlock {
            id,
            params: Vec::new(),
            insts: Vec::new(),
            term: Terminator::Unreachable,
        });
        id
    }

    pub(crate) fn new_block_with_params(
        &mut self,
        param_tys: &[IrType],
    ) -> (BlockId, Vec<ValueId>) {
        let id = BlockId(self.blocks.len() as u32);
        let mut params = Vec::with_capacity(param_tys.len());
        let mut vals = Vec::with_capacity(param_tys.len());
        for &ty in param_tys {
            let v = self.alloc_val(ty);
            params.push((v, ty));
            vals.push(v);
        }
        self.blocks.push(BasicBlock {
            id,
            params,
            insts: Vec::new(),
            term: Terminator::Unreachable,
        });
        (id, vals)
    }

    pub(crate) fn switch_to(&mut self, bb: BlockId) {
        self.cur_bb = bb;
        self.cur_terminated = false;
        self.emit_line();
    }

    pub(crate) fn set_exit_source(
        &mut self,
        declaration: &Span,
        body: &[Stmt],
    ) -> Result<(), String> {
        if self.mod_ctx.track_lines {
            let (id, span) = body
                .iter()
                .rev()
                .find(|s| !self.types.proof_stmt(s))
                .map_or(
                    (Origin::Declaration(self.types.owner), declaration),
                    |stmt| (Origin::Statement(self.types.owner, stmt.id), &stmt.span),
                );
            if span.line != 0 {
                self.source = Some(self.mod_ctx.origins.marker(id, span)?);
            }
        }
        Ok(())
    }

    pub(crate) fn emit_line(&mut self) {
        if let Some(loc) = self.source {
            self.emit(Inst::SourceLine(loc));
        }
    }

    pub(crate) fn emit(&mut self, inst: Inst) {
        if !self.cur_terminated {
            self.blocks[self.cur_bb.0 as usize].insts.push(inst);
        }
    }

    pub(crate) fn terminate(&mut self, term: Terminator) {
        if !self.cur_terminated {
            self.blocks[self.cur_bb.0 as usize].term = term;
            self.cur_terminated = true;
        }
    }

    pub(crate) fn set_block_term(&mut self, bb: BlockId, term: Terminator) {
        self.blocks[bb.0 as usize].term = term;
    }

    pub(crate) fn emit_const_int(&mut self, val: i64, ty: IrType) -> ValueId {
        let dst = self.alloc_val(ty);
        self.emit(Inst::ConstInt { dst, val, ty });
        dst
    }

    pub(crate) fn emit_str_ptr(&mut self, s: &str) -> ValueId {
        self.emit_literal_ptr(s.into())
    }

    pub(crate) fn emit_literal_ptr(&mut self, literal: IrLiteral) -> ValueId {
        let str_id = self.mod_ctx.intern_literal(literal);
        let dst = self.alloc_val(IrType::Ptr);
        self.emit(Inst::StrPtr { dst, str_id });
        dst
    }

    pub(crate) fn emit_slot_addr(&mut self, slot: SlotId) -> ValueId {
        let dst = self.alloc_val(IrType::Ptr);
        self.emit(Inst::SlotAddr { dst, slot });
        dst
    }

    pub(crate) fn emit_sret_addr(&mut self) -> ValueId {
        let dst = self.alloc_val(IrType::Ptr);
        self.emit(Inst::SRetAddr { dst });
        dst
    }

    pub(crate) fn emit_binop(
        &mut self,
        op: IrBinOp,
        lhs: ValueId,
        rhs: ValueId,
        ty: IrType,
    ) -> ValueId {
        let dst = self.alloc_val(ty);
        self.emit(Inst::BinOp { dst, op, lhs, rhs });
        dst
    }

    pub(crate) fn emit_unop(&mut self, op: IrUnOp, val: ValueId, ty: IrType) -> ValueId {
        let dst = self.alloc_val(ty);
        self.emit(Inst::UnOp { dst, op, val });
        dst
    }

    pub(crate) fn emit_mask_u8(&mut self, val: ValueId) -> ValueId {
        let dst = self.alloc_val(IrType::U8);
        self.emit(Inst::MaskU8 { dst, val });
        dst
    }

    pub(crate) fn emit_load(
        &mut self,
        addr: ValueId,
        offset: i32,
        width: MemWidth,
        ty: IrType,
    ) -> ValueId {
        let dst = self.alloc_val(ty);
        self.emit(Inst::Load {
            dst,
            addr,
            offset,
            width,
        });
        dst
    }

    pub(crate) fn emit_store(&mut self, addr: ValueId, offset: i32, val: ValueId, width: MemWidth) {
        self.emit(Inst::Store {
            addr,
            offset,
            val,
            width,
        });
    }

    pub(crate) fn emit_intrinsic(
        &mut self,
        kind: IntrinsicKind,
        args: Vec<ValueId>,
        dst_ty: Option<IrType>,
        dst_len_ty: Option<IrType>,
    ) -> (Option<ValueId>, Option<ValueId>) {
        let dst = dst_ty.map(|t| self.alloc_val(t));
        let dst_len = dst_len_ty.map(|t| self.alloc_val(t));
        self.emit(Inst::Intrinsic {
            dst,
            dst_len,
            kind,
            args,
        });
        (dst, dst_len)
    }

    pub(crate) fn add_const_offset(&mut self, base: ValueId, offset: i32) -> ValueId {
        if offset == 0 {
            base
        } else {
            let off_val = self.emit_const_int(offset as i64, IrType::I64);
            self.emit_binop(IrBinOp::Add, base, off_val, IrType::Ptr)
        }
    }

    pub(crate) fn offset_ptr_scaled(
        &mut self,
        base: ValueId,
        idx: ValueId,
        stride: i32,
    ) -> ValueId {
        let idx = if matches!(self.val_type(idx), IrType::I64 | IrType::U8 | IrType::Bool) {
            idx
        } else {
            self.emit_cast(idx, IrType::I64)
        };
        let byte_off = if stride == 1 {
            idx
        } else {
            let s = self.emit_const_int(stride as i64, IrType::I64);
            self.emit_binop(IrBinOp::Mul, idx, s, IrType::I64)
        };
        self.emit_binop(IrBinOp::Add, base, byte_off, IrType::Ptr)
    }

    pub(crate) fn reject_unit(&self, val: ValueId) -> Result<(), String> {
        if self.val_type(val) == IrType::Unit && !self.cur_terminated {
            return Err("lower: E_TYPE_MISMATCH: a `()` expression has no value".to_string());
        }
        Ok(())
    }

    pub(crate) fn ensure_bool(&mut self, val: ValueId) -> Result<ValueId, String> {
        self.reject_unit(val)?;
        Ok(if self.val_type(val) == IrType::Bool {
            val
        } else {
            let zero = self.emit_const_int(0, IrType::I64);
            self.emit_binop(IrBinOp::Ne, val, zero, IrType::Bool)
        })
    }
}
