use super::*;

impl FnLowerCtx<'_> {
    pub(crate) fn lower_init_at_addr(
        &mut self,
        dest_addr: ValueId,
        ty: &Type,
        value: &Expr,
    ) -> Result<(), String> {
        if self.mod_ctx.drops.needs_drop(ty) {
            if let Type::Array(_, _) = ty {
                return self.check_supported(ty);
            }
            match &value.kind {
                ExprKind::Var(name) if self.vars.contains_key(name) => {
                    let src = self.var_addr(name)?;
                    let size = self.mod_ctx.layouts.type_size(ty)?;
                    self.emit(Inst::MemCopy {
                        dst: dest_addr,
                        src,
                        size,
                    });
                    return self.consume(value);
                }
                ExprKind::FieldAccess(..) => return self.move_field_to(dest_addr, ty, value),
                ExprKind::Index(_, _) => return self.consume(value),
                ExprKind::Call { callee, .. } if callee == "slice.get" => {
                    return self.consume(value)
                }
                _ => {}
            }
        }
        match ty {
            Type::Slice(_) => {
                let (ptr, len) = self.lower_slice_expr(value)?;
                self.emit_store(dest_addr, 0, ptr, MemWidth::I64);
                self.emit_store(dest_addr, 8, len, MemWidth::I64);
                Ok(())
            }
            Type::Array(elem, len) => {
                self.check_array_value(value, ty)?;
                let esize = self.mod_ctx.layouts.type_size(elem)?;
                let provided = match &value.kind {
                    ExprKind::ArrayLit(elems) => elems.len(),
                    ExprKind::ArrayRepeat(_, count) => *count,
                    _ => *len,
                };
                if provided > *len {
                    return Err(format!(
                        "lower: E_TYPE_MISMATCH: array has {} elements, the type needs {}",
                        provided, len
                    ));
                }
                match &value.kind {
                    ExprKind::ArrayLit(elems) => {
                        for (i, el) in elems.iter().enumerate() {
                            let off = (i as i32)
                                .checked_mul(esize)
                                .ok_or_else(|| "lower: array offset overflow".to_string())?;
                            let el_addr = self.add_const_offset(dest_addr, off);
                            self.lower_init_at_addr(el_addr, elem, el)?;
                        }
                        if elems.len() < *len {
                            let start = (elems.len() as i32) * esize;
                            let rem = ((*len - elems.len()) as i32) * esize;
                            if rem > 0 {
                                let rem_addr = self.add_const_offset(dest_addr, start);
                                self.emit(Inst::MemZero {
                                    dst: rem_addr,
                                    size: rem,
                                });
                            }
                        }
                        Ok(())
                    }
                    ExprKind::ArrayRepeat(val_expr, count) => {
                        self.lower_array_repeat(dest_addr, elem, esize, val_expr, *count)
                    }
                    ExprKind::ArrayRepeatConst(_, name) => Err(format!(
                        "lower: unresolved ArrayRepeatConst length constant '{}'",
                        name
                    )),
                    ExprKind::Call { .. } if self.sret_type(value).is_some() => {
                        self.lower_user_call(value, Some(dest_addr))?;
                        Ok(())
                    }
                    _ => {
                        let total = esize
                            .checked_mul(*len as i32)
                            .ok_or_else(|| "lower: array byte size overflow".to_string())?;
                        let src_addr = self.lower_agg_addr(value)?;
                        if total > 0 {
                            self.emit(Inst::MemCopy {
                                dst: dest_addr,
                                src: src_addr,
                                size: total,
                            });
                        }
                        Ok(())
                    }
                }
            }
            Type::Struct(sname) => {
                let layout = self
                    .mod_ctx
                    .layouts
                    .structs
                    .get(sname)
                    .cloned()
                    .ok_or_else(|| format!("lower: unknown struct '{}'", sname))?;
                let decl = self
                    .types
                    .defaults(sname)
                    .ok_or_else(|| format!("lower: unknown struct '{}'", sname))?;
                match &value.kind {
                    ExprKind::StructLit { fields, .. } => {
                        if layout.fields.is_empty() && layout.size > 0 {
                            self.emit(Inst::MemZero {
                                dst: dest_addr,
                                size: layout.size,
                            });
                            return Ok(());
                        }
                        let mut remaining = layout.field_map;
                        for (fname, fval) in fields {
                            let (offset, field_ty) = remaining.remove(fname).ok_or_else(|| {
                                format!("lower: E_TYPE_MISMATCH: unknown or repeated field '{sname}.{fname}'")
                            })?;
                            let addr = self.add_const_offset(dest_addr, offset);
                            self.lower_init_at_addr(addr, &field_ty, fval)?;
                        }
                        for (idx, (fname, foff, fty)) in layout.fields.iter().enumerate() {
                            if !remaining.contains_key(fname) {
                                continue;
                            }
                            let faddr = self.add_const_offset(dest_addr, *foff);
                            if let Some(fval) = decl.get(idx).and_then(|d| d.as_ref()) {
                                self.lower_init_at_addr(faddr, fty, fval)?;
                            } else {
                                let fsize = self.mod_ctx.layouts.type_size(fty)?;
                                if fsize > 0 {
                                    self.emit(Inst::MemZero {
                                        dst: faddr,
                                        size: fsize,
                                    });
                                }
                            }
                        }
                        Ok(())
                    }
                    ExprKind::Call { .. } if self.sret_type(value).is_some() => {
                        self.lower_user_call(value, Some(dest_addr))?;
                        Ok(())
                    }
                    _ => {
                        let src_addr = self.lower_agg_addr(value)?;
                        if layout.size > 0 {
                            self.emit(Inst::MemCopy {
                                dst: dest_addr,
                                src: src_addr,
                                size: layout.size,
                            });
                        }
                        Ok(())
                    }
                }
            }
            Type::Enum(ename) if self.mod_ctx.layouts.is_payload_enum(ename) => {
                let elayout = self
                    .mod_ctx
                    .layouts
                    .enums
                    .get(ename)
                    .cloned()
                    .ok_or_else(|| format!("lower: unknown payload enum '{}'", ename))?;
                match &value.kind {
                    ExprKind::EnumVariant {
                        enum_name,
                        variant,
                        payload,
                        ..
                    } => {
                        let (disc, payload_ty_opt) =
                            elayout.variants.get(variant).cloned().ok_or_else(|| {
                                format!("lower: unknown variant {}::{}", enum_name, variant)
                            })?;
                        let payload_area = elayout.total_size - elayout.payload_offset;
                        if payload_area > 0 {
                            let paddr = self.add_const_offset(dest_addr, elayout.payload_offset);
                            self.emit(Inst::MemZero {
                                dst: paddr,
                                size: payload_area,
                            });
                        }
                        let tag = self.emit_const_int(disc, IrType::I64);
                        self.emit_store(dest_addr, 0, tag, MemWidth::I64);
                        if let (Some(p_expr), Some(p_ty)) = (payload, payload_ty_opt) {
                            let paddr = self.add_const_offset(dest_addr, elayout.payload_offset);
                            self.lower_init_at_addr(paddr, &p_ty, p_expr)?;
                        }
                        Ok(())
                    }
                    ExprKind::Call { callee, args, .. } if self.is_os_result_call(callee) => {
                        self.lower_os_result_call_into(dest_addr, callee, args)
                    }
                    ExprKind::Call { .. } if self.sret_type(value).is_some() => {
                        self.lower_user_call(value, Some(dest_addr))?;
                        Ok(())
                    }
                    _ => {
                        let src_addr = self.lower_agg_addr(value)?;
                        if elayout.total_size > 0 {
                            self.emit(Inst::MemCopy {
                                dst: dest_addr,
                                src: src_addr,
                                size: elayout.total_size,
                            });
                        }
                        Ok(())
                    }
                }
            }
            _ => {
                let v = self.lower_coerced(value, ty)?;
                self.emit_store(dest_addr, 0, v, mem_width_of(ty));
                Ok(())
            }
        }
    }

    fn lower_array_repeat(
        &mut self,
        dest_addr: ValueId,
        elem: &Type,
        esize: i32,
        val_expr: &Expr,
        count: usize,
    ) -> Result<(), String> {
        if count == 0 {
            return Ok(());
        }
        let total = esize
            .checked_mul(count as i32)
            .ok_or_else(|| "lower: array repeat byte size overflow".to_string())?;
        let scalar =
            !matches!(elem, Type::Slice(_)) && !self.mod_ctx.layouts.is_aggregate_type(elem);
        if scalar && self.try_const_i64(val_expr) == Some(0) {
            if total > 0 {
                self.emit(Inst::MemZero {
                    dst: dest_addr,
                    size: total,
                });
            }
            return Ok(());
        }

        const UNROLL_LIMIT: usize = 8;

        if scalar {
            let v = self.lower_coerced(val_expr, elem)?;
            let width = mem_width_of(elem);
            if count <= UNROLL_LIMIT {
                for i in 0..count {
                    self.emit_store(dest_addr, (i as i32) * esize, v, width);
                }
            } else {
                self.emit_repeat_loop(0, count, |ctx, idx| {
                    let el_addr = ctx.offset_ptr_scaled(dest_addr, idx, esize);
                    ctx.emit_store(el_addr, 0, v, width);
                });
            }
        } else if matches!(elem, Type::Slice(_)) {
            let (ptr, len) = self.lower_slice_expr(val_expr)?;
            if count <= UNROLL_LIMIT {
                for i in 0..count {
                    let off = (i as i32) * 16;
                    self.emit_store(dest_addr, off, ptr, MemWidth::I64);
                    self.emit_store(dest_addr, off + 8, len, MemWidth::I64);
                }
            } else {
                self.emit_repeat_loop(0, count, |ctx, idx| {
                    let el_addr = ctx.offset_ptr_scaled(dest_addr, idx, 16);
                    ctx.emit_store(el_addr, 0, ptr, MemWidth::I64);
                    ctx.emit_store(el_addr, 8, len, MemWidth::I64);
                });
            }
        } else {
            self.lower_init_at_addr(dest_addr, elem, val_expr)?;
            if count > 1 && esize > 0 {
                if count <= UNROLL_LIMIT {
                    for i in 1..count {
                        let el_addr = self.add_const_offset(dest_addr, (i as i32) * esize);
                        self.emit(Inst::MemCopy {
                            dst: el_addr,
                            src: dest_addr,
                            size: esize,
                        });
                    }
                } else {
                    self.emit_repeat_loop(1, count, |ctx, idx| {
                        let el_addr = ctx.offset_ptr_scaled(dest_addr, idx, esize);
                        ctx.emit(Inst::MemCopy {
                            dst: el_addr,
                            src: dest_addr,
                            size: esize,
                        });
                    });
                }
            }
        }
        Ok(())
    }

    fn emit_repeat_loop<F>(&mut self, start: usize, end: usize, mut body: F)
    where
        F: FnMut(&mut Self, ValueId),
    {
        let init_idx = self.emit_const_int(start as i64, IrType::I64);
        let (hdr_bb, hdr_params) = self.new_block_with_params(&[IrType::I64]);
        let idx_val = hdr_params[0];
        let body_bb = self.new_block();
        let exit_bb = self.new_block();

        self.terminate(Terminator::Jump {
            target: hdr_bb,
            args: vec![init_idx],
        });

        self.switch_to(hdr_bb);
        let limit = self.emit_const_int(end as i64, IrType::I64);
        let cond = self.emit_binop(IrBinOp::Lt, idx_val, limit, IrType::Bool);
        self.terminate(Terminator::Branch {
            cond,
            then_bb: body_bb,
            then_args: Vec::new(),
            else_bb: exit_bb,
            else_args: Vec::new(),
        });

        self.switch_to(body_bb);
        body(self, idx_val);
        let one = self.emit_const_int(1, IrType::I64);
        let next_idx = self.emit_binop(IrBinOp::Add, idx_val, one, IrType::I64);
        self.terminate(Terminator::Jump {
            target: hdr_bb,
            args: vec![next_idx],
        });

        self.switch_to(exit_bb);
    }

    pub(super) fn sret_type(&self, call: &Expr) -> Option<Type> {
        let f = self.types.callee(call)?;
        (f.ret_ownership == Ownership::Copy && self.mod_ctx.layouts.is_aggregate_type(&f.ret_ty))
            .then(|| f.ret_ty.clone())
    }

    pub(crate) fn is_os_result_call(&self, callee: &str) -> bool {
        matches!(
            callee,
            "fs.open" | "net.tcp_listen" | "net.tcp_accept" | "net.tcp_connect"
        )
    }

    pub(crate) fn lower_os_result_call_into(
        &mut self,
        dst_addr: ValueId,
        callee: &str,
        args: &[Expr],
    ) -> Result<(), String> {
        let (kind, ir_args) = match callee {
            "fs.open" => {
                if args.len() != 3 {
                    return Err(format!("lower: fs.open expects 3 args, got {}", args.len()));
                }
                let (path_ptr, path_len) = self.lower_slice_expr(&args[0])?;
                let flags = self.lower_i64(&args[1])?;
                let mode = self.lower_i64(&args[2])?;
                (IntrinsicKind::FsOpen, vec![path_ptr, path_len, flags, mode])
            }
            "net.tcp_listen" => {
                if args.len() != 1 {
                    return Err(format!(
                        "lower: net.tcp_listen expects 1 arg, got {}",
                        args.len()
                    ));
                }
                let port = self.lower_i64(&args[0])?;
                (IntrinsicKind::NetTcpListen, vec![port])
            }
            "net.tcp_accept" => {
                if args.len() != 1 {
                    return Err(format!(
                        "lower: net.tcp_accept expects 1 arg, got {}",
                        args.len()
                    ));
                }
                let lfd = self.lower_i64(&args[0])?;
                (IntrinsicKind::NetTcpAccept, vec![lfd])
            }
            "net.tcp_connect" => {
                if args.len() != 2 {
                    return Err(format!(
                        "lower: net.tcp_connect expects 2 args, got {}",
                        args.len()
                    ));
                }
                let ip = self.lower_i64(&args[0])?;
                let port = self.lower_i64(&args[1])?;
                (IntrinsicKind::NetTcpConnect, vec![ip, port])
            }
            _ => {
                return Err(format!("lower: unexpected OS result call '{}'", callee));
            }
        };

        let (raw_fd_opt, _) = self.emit_intrinsic(kind, ir_args, Some(IrType::I64), None);
        let raw_fd = raw_fd_opt.unwrap();

        let zero = self.emit_const_int(0, IrType::I64);
        let is_ok = self.emit_binop(IrBinOp::Ge, raw_fd, zero, IrType::Bool);

        let then_bb = self.new_block();
        let else_bb = self.new_block();
        let merge_bb = self.new_block();

        self.terminate(Terminator::Branch {
            cond: is_ok,
            then_bb,
            then_args: Vec::new(),
            else_bb,
            else_args: Vec::new(),
        });

        self.switch_to(then_bb);
        let ok_tag = self.emit_const_int(0, IrType::I64);
        self.emit_store(dst_addr, 0, ok_tag, MemWidth::I64);
        self.emit_store(dst_addr, 8, raw_fd, MemWidth::I64);
        self.terminate(Terminator::Jump {
            target: merge_bb,
            args: Vec::new(),
        });

        self.switch_to(else_bb);
        let err_tag = self.emit_const_int(1, IrType::I64);
        self.emit_store(dst_addr, 0, err_tag, MemWidth::I64);
        self.emit_store(dst_addr, 8, raw_fd, MemWidth::I64);
        self.terminate(Terminator::Jump {
            target: merge_bb,
            args: Vec::new(),
        });

        self.switch_to(merge_bb);
        Ok(())
    }

    pub(crate) fn index_address(
        &mut self,
        expr: &Expr,
        arr_ty: &Type,
        idx: &Expr,
        size: i32,
    ) -> Result<ValueId, String> {
        match arr_ty {
            Type::Slice(_) => self.slice_index_address(expr, idx, size),
            Type::Array(_, len) => {
                let ptr = self.lower_agg_addr(expr)?;
                let value = self.lower_i64(idx)?;
                self.guard_array_index(idx, value, *len);
                Ok(self.offset_ptr_scaled(ptr, value, size))
            }
            _ => Err("lower: expected a slice or an array".into()),
        }
    }

    pub(crate) fn slice_index_address(
        &mut self,
        expr: &Expr,
        idx: &Expr,
        size: i32,
    ) -> Result<ValueId, String> {
        let (ptr, len) = self.lower_slice_expr(expr)?;
        let value = self.lower_i64(idx)?;
        self.guard_index(idx, value, len);
        Ok(self.offset_ptr_scaled(ptr, value, size))
    }

    pub(crate) fn lower_agg_as(&mut self, expr: &Expr, ty: &Type) -> Result<ValueId, String> {
        if !matches!(
            expr.kind,
            ExprKind::ArrayLit(_)
                | ExprKind::ArrayRepeat(_, _)
                | ExprKind::StructLit { .. }
                | ExprKind::EnumVariant { .. }
        ) {
            self.check_array_value(expr, ty)?;
            return self.lower_agg_addr(expr);
        }
        let slot = self.alloc_slot_for_type(ty)?;
        let addr = self.emit_slot_addr(slot);
        self.lower_init_at_addr(addr, ty, expr)?;
        Ok(addr)
    }

    pub(crate) fn lower_agg_addr(&mut self, expr: &Expr) -> Result<ValueId, String> {
        match &expr.kind {
            ExprKind::Var(name) => self.var_addr(name),
            ExprKind::StructLit { name, .. } => {
                self.lower_agg_as(expr, &Type::Struct(name.clone()))
            }
            ExprKind::EnumVariant { enum_name, .. }
                if self.mod_ctx.layouts.is_payload_enum(enum_name) =>
            {
                self.lower_agg_as(expr, &Type::Enum(enum_name.clone()))
            }
            ExprKind::ArrayLit(_) | ExprKind::ArrayRepeat(_, _) => {
                let arr_ty = self
                    .require_type(expr, "lower: cannot infer array type for aggregate literal")?;
                self.lower_agg_as(expr, &arr_ty)
            }
            ExprKind::FieldAccess(_, _) => {
                let (root, fields) = flatten_field_access(expr);
                let root_ty = self.require_type(
                    root,
                    "lower: cannot infer base type of aggregate field access",
                )?;
                self.reject_droppable_temp(root, &root_ty)?;
                let (total_off, _) = self
                    .mod_ctx
                    .layouts
                    .resolve_field_chain(&root_ty, &fields)?;
                let root_addr = self.lower_agg_addr(root)?;
                Ok(self.add_const_offset(root_addr, total_off))
            }
            ExprKind::Index(arr, idx) => {
                let arr_ty = self.require_type(
                    arr,
                    "lower: cannot infer indexable type for aggregate index",
                )?;
                let elem_ty = match &arr_ty {
                    Type::Array(e, _) | Type::Slice(e) => (**e).clone(),
                    _ => {
                        return Err(format!(
                            "lower: cannot index non-indexable type '{}'",
                            arr_ty.display()
                        ));
                    }
                };
                let esize = self.mod_ctx.layouts.type_size(&elem_ty)?;
                self.index_address(arr, &arr_ty, idx, esize)
            }
            ExprKind::Call { callee, args, .. } if self.is_os_result_call(callee) => {
                let slot = self.alloc_slot(16, 8);
                let addr = self.emit_slot_addr(slot);
                self.lower_os_result_call_into(addr, callee, args)?;
                Ok(addr)
            }
            ExprKind::Call { callee, .. } if self.is_ext_call(expr, callee) => {
                self.lower_value(expr)
            }
            ExprKind::Call { callee, args, .. } if callee == "slice.get" && args.len() == 2 => {
                let elem_ty = match self.ty_of(&args[0]) {
                    Some(Type::Slice(e)) => *e,
                    _ => return Err("lower: slice.get expects a Slice".to_string()),
                };
                let esize = self.mod_ctx.layouts.type_size(&elem_ty)?;
                self.slice_index_address(&args[0], &args[1], esize)
            }
            ExprKind::Call { callee, .. } if self.types.extern_callee(expr).is_none() => {
                let ret_ty = self
                    .types
                    .callee(expr)
                    .map(|f| f.ret_ty.clone())
                    .ok_or_else(|| format!("lower: unknown aggregate callee '{}'", callee))?;
                let slot = self.alloc_slot_for_type(&ret_ty)?;
                let addr = self.emit_slot_addr(slot);
                self.lower_user_call(expr, Some(addr))?;
                Ok(addr)
            }
            _ => self.lower_value(expr),
        }
    }
}
