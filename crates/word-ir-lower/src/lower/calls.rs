use super::*;

impl FnLowerCtx<'_> {
    pub(crate) fn lower_slice_expr(&mut self, expr: &Expr) -> Result<(ValueId, ValueId), String> {
        if let Some(s) = self.resolve_str_literal(expr) {
            let ptr = self.emit_str_ptr(&s);
            let len = self.emit_const_int(s.len() as i64, IrType::I64);
            return Ok((ptr, len));
        }

        match &expr.kind {
            ExprKind::ArrayLit(elems) if elems.is_empty() => {
                let ptr = self.emit_const_int(0, IrType::Ptr);
                let len = self.emit_const_int(0, IrType::I64);
                Ok((ptr, len))
            }
            ExprKind::Var(name) => {
                if let Some(b) = self.vars.get(name) {
                    self.expect_slice_type(&b.ty, expr)?;
                }
                let addr = self.var_addr(name)?;
                let ptr = self.emit_load(addr, 0, MemWidth::I64, IrType::Ptr);
                let len = self.emit_load(addr, 8, MemWidth::I64, IrType::I64);
                Ok((ptr, len))
            }
            ExprKind::FieldAccess(_, _) => {
                let (root, fields) = flatten_field_access(expr);
                let root_ty =
                    self.require_type(root, "lower: cannot infer base type of slice field access")?;
                self.reject_droppable_temp(root, &root_ty)?;
                let (total_off, final_ty) = self
                    .mod_ctx
                    .layouts
                    .resolve_field_chain(&root_ty, &fields)?;
                if !matches!(final_ty, Type::Slice(_)) {
                    return Err(format!(
                        "lower: expected Slice field, found '{}'",
                        final_ty.display()
                    ));
                }
                let root_addr = self.lower_agg_addr(root)?;
                let field_addr = self.add_const_offset(root_addr, total_off);
                let ptr = self.emit_load(field_addr, 0, MemWidth::I64, IrType::Ptr);
                let len = self.emit_load(field_addr, 8, MemWidth::I64, IrType::I64);
                Ok((ptr, len))
            }
            ExprKind::Index(arr, idx) => {
                let arr_ty =
                    self.require_type(arr, "lower: cannot infer array type for slice index")?;
                let elem_ty = self.element_type(&arr_ty)?;
                self.expect_slice_type(&elem_ty, expr)?;
                let base_ptr = self.lower_indexable_base(arr, &arr_ty)?;
                let idx_val = self.lower_i64(idx)?;
                let elem_addr = self.offset_ptr_scaled(base_ptr, idx_val, 16);
                let ptr = self.emit_load(elem_addr, 0, MemWidth::I64, IrType::Ptr);
                let len = self.emit_load(elem_addr, 8, MemWidth::I64, IrType::I64);
                Ok((ptr, len))
            }
            ExprKind::Call { .. } if self.is_projection_expr(expr) => {
                let (addr, _) = self.lower_projection_call(expr)?;
                let ptr = self.emit_load(addr, 0, MemWidth::I64, IrType::Ptr);
                let len = self.emit_load(addr, 8, MemWidth::I64, IrType::I64);
                Ok((ptr, len))
            }
            ExprKind::Call {
                callee,
                args,
                type_args,
            } => match callee.as_str() {
                "mem.slice" if args.len() == 3 => {
                    self.lower_mem_slice(type_args, &args[0], &args[1], &args[2])
                }
                "os.env" if args.len() == 1 => self.lower_os_env(&args[0]),
                "slice.from_str" if args.len() == 1 => {
                    if let Some(s) = self.resolve_str_literal(&args[0]) {
                        let ptr = self.emit_str_ptr(&s);
                        let len = self.emit_const_int(s.len() as i64, IrType::I64);
                        Ok((ptr, len))
                    } else {
                        self.lower_slice_expr(&args[0])
                    }
                }
                "slice.from_buf" if args.len() == 3 => {
                    let buf_ptr = self.lower_i64(&args[0])?;
                    let off = self.lower_i64(&args[1])?;
                    let len = self.lower_i64(&args[2])?;
                    let ptr = self.emit_binop(IrBinOp::Add, buf_ptr, off, IrType::Ptr);
                    Ok((ptr, len))
                }
                "slice.from_array" if args.len() == 3 => {
                    let arr_ty = self
                        .require_type(&args[0], "lower: slice.from_array requires array/slice")?;
                    let esize = match &arr_ty {
                        Type::Array(elem, _) | Type::Slice(elem) => {
                            self.mod_ctx.layouts.type_size(elem)?
                        }
                        _ => {
                            return Err(format!(
                                "lower: slice.from_array expects array/slice, got '{}'",
                                arr_ty.display()
                            ));
                        }
                    };
                    let base_ptr = self.lower_indexable_base(&args[0], &arr_ty)?;
                    let start = self.lower_i64(&args[1])?;
                    let len = self.lower_i64(&args[2])?;
                    let ptr = self.offset_ptr_scaled(base_ptr, start, esize);
                    Ok((ptr, len))
                }
                "slice.sub" | "slice.subslice" if args.len() == 3 => {
                    let elem = self.slice_elem_of(&args[0], callee)?;
                    let esize = self.mod_ctx.layouts.type_size(&elem)?;
                    let (s_ptr, _s_len) = self.lower_slice_expr(&args[0])?;
                    let lo = self.lower_i64(&args[1])?;
                    let hi = self.lower_i64(&args[2])?;
                    let new_len = self.emit_binop(IrBinOp::Sub, hi, lo, IrType::I64);
                    let new_ptr = self.offset_ptr_scaled(s_ptr, lo, esize);
                    Ok((new_ptr, new_len))
                }
                "slice.get" if args.len() == 2 => {
                    let elem = self.slice_elem_of(&args[0], callee)?;
                    self.expect_slice_type(&elem, expr)?;
                    let (s_ptr, _) = self.lower_slice_expr(&args[0])?;
                    let idx_val = self.lower_i64(&args[1])?;
                    let elem_addr = self.offset_ptr_scaled(s_ptr, idx_val, 16);
                    let ptr = self.emit_load(elem_addr, 0, MemWidth::I64, IrType::Ptr);
                    let len = self.emit_load(elem_addr, 8, MemWidth::I64, IrType::I64);
                    Ok((ptr, len))
                }
                "os.argv" if args.len() == 1 => {
                    let idx = self.lower_i64(&args[0])?;
                    let (ptr_opt, len_opt) = self.emit_intrinsic(
                        IntrinsicKind::OsArgv,
                        vec![idx],
                        Some(IrType::Ptr),
                        Some(IrType::I64),
                    );
                    Ok((ptr_opt.unwrap(), len_opt.unwrap()))
                }
                _ => {
                    let (dst, dst_len) = self.lower_user_call(expr, None)?;
                    match (dst, dst_len) {
                        (Some(p), Some(l)) => Ok((p, l)),
                        _ => Err(format!("lower: call '{}' does not return a Slice", callee)),
                    }
                }
            },
            _ => Err(format!(
                "lower: unsupported slice expression '{}'",
                expr.to_source()
            )),
        }
    }

    pub(crate) fn lower_call_expr(
        &mut self,
        full_expr: &Expr,
        callee: &str,
        args: &[Expr],
    ) -> Result<ValueId, String> {
        if self.types.extern_callee(full_expr).is_some() {
            return self.lower_extern_call(full_expr);
        }
        if let Some(value) = self.lower_ext_call(full_expr, callee, args)? {
            return Ok(value);
        }
        match callee {
            "bits_i64_to_u64" | "bits_u64_to_i64"
                if matches!(self.types.target(full_expr),
                Some(word_hir::HirCallTarget::Intrinsic(word_hir::IntrinsicKind::Other, name, types)) if name == callee && types.is_empty()) =>
            {
                let [arg] = args else {
                    return Err(format!(
                        "lower: E_ARITY_MISMATCH: {callee} expects one argument"
                    ));
                };
                let (from, to) = if callee == "bits_i64_to_u64" {
                    (IrType::I64, IrType::U64)
                } else {
                    (IrType::U64, IrType::I64)
                };
                let value = if word_ir::is_numeric_literal(arg) {
                    self.lower_literal_operand(arg, from)?
                } else {
                    self.lower_scalar_expr(arg)?
                };
                if self.val_type(value) != from {
                    return Err(format!("lower: E_TYPE_MISMATCH: {callee} expects {from:?}"));
                }
                return Ok(self.emit_cast(value, to));
            }
            "min" | "max" | "sat_sub" | "wrapping_add" | "wrapping_sub" | "wrapping_mul"
                if args.len() == 2 =>
            {
                return self.lower_math_builtin(callee, args);
            }
            "slice.len" if args.len() == 1 => {
                if let Some(s) = self.resolve_str_literal(&args[0]) {
                    return Ok(self.emit_const_int(s.len() as i64, IrType::I64));
                }
                let (_, len) = self.lower_slice_expr(&args[0])?;
                return Ok(len);
            }
            "slice.ptr" if args.len() == 1 => {
                let (ptr, _) = self.lower_slice_expr(&args[0])?;
                return Ok(ptr);
            }
            "slice.load_u8" if args.len() == 2 => {
                let (ptr, _) = self.lower_slice_expr(&args[0])?;
                let idx = self.lower_i64(&args[1])?;
                let addr = self.offset_ptr_scaled(ptr, idx, 1);
                return Ok(self.emit_load(addr, 0, MemWidth::U8, IrType::U8));
            }
            "slice.load_i64" if args.len() == 2 => {
                let (ptr, _) = self.lower_slice_expr(&args[0])?;
                let idx = self.lower_i64(&args[1])?;
                let addr = self.offset_ptr_scaled(ptr, idx, 8);
                return Ok(self.emit_load(addr, 0, MemWidth::I64, IrType::I64));
            }
            "slice.get" if args.len() == 2 => {
                let elem_ty = self.slice_elem_of(&args[0], callee)?;
                let esize = self.mod_ctx.layouts.type_size(&elem_ty)?;
                let (ptr, _) = self.lower_slice_expr(&args[0])?;
                let idx = self.lower_i64(&args[1])?;
                let addr = self.offset_ptr_scaled(ptr, idx, esize);
                return Ok(self.load_element(addr, &elem_ty));
            }
            "slice.store_u8" if args.len() == 3 => {
                let (ptr, _) = self.lower_slice_expr(&args[0])?;
                let idx = self.lower_i64(&args[1])?;
                let val = self.lower_i64(&args[2])?;
                let masked = self.emit_mask_u8(val);
                let addr = self.offset_ptr_scaled(ptr, idx, 1);
                self.emit_store(addr, 0, masked, MemWidth::U8);
                return Ok(self.emit_const_int(0, IrType::I64));
            }
            "slice.store_i64" if args.len() == 3 => {
                let (ptr, _) = self.lower_slice_expr(&args[0])?;
                let idx = self.lower_i64(&args[1])?;
                let val = self.lower_i64(&args[2])?;
                let addr = self.offset_ptr_scaled(ptr, idx, 8);
                self.emit_store(addr, 0, val, MemWidth::I64);
                return Ok(self.emit_const_int(0, IrType::I64));
            }
            "slice.set" if args.len() == 3 => {
                let elem_ty = self.slice_elem_of(&args[0], callee)?;
                let esize = self.mod_ctx.layouts.type_size(&elem_ty)?;
                let (ptr, _) = self.lower_slice_expr(&args[0])?;
                let idx = self.lower_i64(&args[1])?;
                let addr = self.offset_ptr_scaled(ptr, idx, esize);
                if self.mod_ctx.drops.needs_drop(&elem_ty) {
                    self.check_supported(&Type::Slice(Box::new(elem_ty.clone())))?;
                }
                self.lower_init_at_addr(addr, &elem_ty, &args[2])?;
                return Ok(self.emit_const_int(0, IrType::I64));
            }
            "slice.from_str" | "slice.from_buf" | "slice.from_array" | "slice.sub"
            | "slice.subslice" => {
                let (ptr, _) = self.lower_slice_expr(full_expr)?;
                return Ok(ptr);
            }
            "str.ptr" if args.len() == 1 => {
                if let Some(s) = self.resolve_str_literal(&args[0]) {
                    return Ok(self.emit_str_ptr(&s));
                }
                if matches!(self.ty_of(&args[0]), Some(Type::Slice(_))) {
                    let (ptr, _) = self.lower_slice_expr(&args[0])?;
                    return Ok(ptr);
                }
                return self.lower_i64(&args[0]);
            }
            "str.len" if args.len() == 1 => {
                if let Some(s) = self.resolve_str_literal(&args[0]) {
                    return Ok(self.emit_const_int(s.len() as i64, IrType::I64));
                }
                if matches!(self.ty_of(&args[0]), Some(Type::Slice(_))) {
                    let (_, len) = self.lower_slice_expr(&args[0])?;
                    return Ok(len);
                }
                return Err(
                    "lower: str.len expects a string literal, const string, or slice".to_string(),
                );
            }
            "mem.alloc" if args.len() == 1 => {
                let size = self.lower_i64(&args[0])?;
                let (dst, _) = self.emit_intrinsic(
                    IntrinsicKind::MemAlloc,
                    vec![size],
                    Some(IrType::Ptr),
                    None,
                );
                return Ok(dst.unwrap());
            }
            "mem.realloc" if args.len() == 3 => {
                let ptr = self.lower_i64(&args[0])?;
                let old = self.lower_i64(&args[1])?;
                let new = self.lower_i64(&args[2])?;
                let (dst, _) = self.emit_intrinsic(
                    IntrinsicKind::MemRealloc,
                    vec![ptr, old, new],
                    Some(IrType::Ptr),
                    None,
                );
                return Ok(dst.unwrap());
            }
            "mem.free" if args.len() == 2 => {
                let ptr = self.lower_i64(&args[0])?;
                let size = self.lower_i64(&args[1])?;
                self.emit_intrinsic(IntrinsicKind::MemFree, vec![ptr, size], None, None);
                return Ok(self.emit_const_int(0, IrType::I64));
            }
            "mem.load_u8" if args.len() == 2 => {
                let base = self.lower_i64(&args[0])?;
                let off = self.lower_i64(&args[1])?;
                let addr = self.emit_binop(IrBinOp::Add, base, off, IrType::Ptr);
                return Ok(self.emit_load(addr, 0, MemWidth::U8, IrType::U8));
            }
            "mem.load_i64" | "mem.load_u64" if args.len() == 2 => {
                let base = self.lower_i64(&args[0])?;
                let off = self.lower_i64(&args[1])?;
                let addr = self.emit_binop(IrBinOp::Add, base, off, IrType::Ptr);
                return Ok(self.emit_load(addr, 0, MemWidth::I64, IrType::I64));
            }
            "mem.store_u8" if args.len() == 3 => {
                let base = self.lower_i64(&args[0])?;
                let off = self.lower_i64(&args[1])?;
                let val = self.lower_i64(&args[2])?;
                let masked = self.emit_mask_u8(val);
                let addr = self.emit_binop(IrBinOp::Add, base, off, IrType::Ptr);
                self.emit_store(addr, 0, masked, MemWidth::U8);
                return Ok(self.emit_const_int(0, IrType::I64));
            }
            "mem.store_i64" | "mem.store_u64" if args.len() == 3 => {
                let base = self.lower_i64(&args[0])?;
                let off = self.lower_i64(&args[1])?;
                let val = self.lower_i64(&args[2])?;
                let addr = self.emit_binop(IrBinOp::Add, base, off, IrType::Ptr);
                self.emit_store(addr, 0, val, MemWidth::I64);
                return Ok(self.emit_const_int(0, IrType::I64));
            }
            "io.write_str" if args.len() == 1 => {
                let (ptr, len) = self.lower_slice_expr(&args[0])?;
                let (dst, _) = self.emit_intrinsic(
                    IntrinsicKind::IoWriteStr,
                    vec![ptr, len],
                    Some(IrType::I64),
                    None,
                );
                return Ok(dst.unwrap());
            }
            "io.write_str" if args.len() == 2 => {
                let ptr = self.lower_i64(&args[0])?;
                let len = self.lower_i64(&args[1])?;
                let (dst, _) = self.emit_intrinsic(
                    IntrinsicKind::IoWriteStr,
                    vec![ptr, len],
                    Some(IrType::I64),
                    None,
                );
                return Ok(dst.unwrap());
            }
            "io.write_slice" if args.len() == 1 => {
                let (ptr, len) = self.lower_slice_expr(&args[0])?;
                let (dst, _) = self.emit_intrinsic(
                    IntrinsicKind::IoWriteStr,
                    vec![ptr, len],
                    Some(IrType::I64),
                    None,
                );
                return Ok(dst.unwrap());
            }
            "io.write_slice" if args.len() == 2 => {
                let fd_is_stdout = self.try_const_i64(&args[0]) == Some(1);
                if fd_is_stdout {
                    let (ptr, len) = self.lower_slice_expr(&args[1])?;
                    let (dst, _) = self.emit_intrinsic(
                        IntrinsicKind::IoWriteStr,
                        vec![ptr, len],
                        Some(IrType::I64),
                        None,
                    );
                    return Ok(dst.unwrap());
                }
                let fd = self.lower_i64(&args[0])?;
                let (ptr, len) = self.lower_slice_expr(&args[1])?;
                let (dst, _) = self.emit_intrinsic(
                    IntrinsicKind::FsWrite,
                    vec![fd, ptr, len],
                    Some(IrType::I64),
                    None,
                );
                return Ok(dst.unwrap());
            }
            "io.write" if args.len() == 1 => {
                let val = self.lower_i64(&args[0])?;
                let (dst, _) =
                    self.emit_intrinsic(IntrinsicKind::IoWrite, vec![val], Some(IrType::I64), None);
                return Ok(dst.unwrap());
            }
            "io.write" if args.len() == 2 => {
                let ptr = self.lower_i64(&args[0])?;
                let len = self.lower_i64(&args[1])?;
                let (dst, _) = self.emit_intrinsic(
                    IntrinsicKind::IoWriteStr,
                    vec![ptr, len],
                    Some(IrType::I64),
                    None,
                );
                return Ok(dst.unwrap());
            }
            "io.write" if args.len() == 3 => {
                let fd_is_stdout = self.try_const_i64(&args[0]) == Some(1);
                if fd_is_stdout {
                    let ptr = self.lower_i64(&args[1])?;
                    let len = self.lower_i64(&args[2])?;
                    let (dst, _) = self.emit_intrinsic(
                        IntrinsicKind::IoWriteStr,
                        vec![ptr, len],
                        Some(IrType::I64),
                        None,
                    );
                    return Ok(dst.unwrap());
                }
                let fd = self.lower_i64(&args[0])?;
                let ptr = self.lower_i64(&args[1])?;
                let len = self.lower_i64(&args[2])?;
                let (dst, _) = self.emit_intrinsic(
                    IntrinsicKind::FsWrite,
                    vec![fd, ptr, len],
                    Some(IrType::I64),
                    None,
                );
                return Ok(dst.unwrap());
            }
            "fmt.float_byte" if args.len() == 2 => {
                return self.lower_float_byte(&args[0], &args[1]);
            }
            "io.print_i64" | "io.print" | "io.println" if args.len() == 1 => {
                let newline = callee == "io.println";
                if callee != "io.print_i64" && self.is_string_or_slice_expr(&args[0]) {
                    let (ptr, len) = self.lower_slice_expr(&args[0])?;
                    let kind = if newline {
                        IntrinsicKind::IoPrintln
                    } else {
                        IntrinsicKind::IoWriteStr
                    };
                    let (dst, _) =
                        self.emit_intrinsic(kind, vec![ptr, len], Some(IrType::I64), None);
                    return Ok(dst.unwrap());
                }
                let value = self.lower_scalar_expr(&args[0])?;
                if callee != "io.print_i64" && self.val_type(value).is_float() {
                    return Ok(self.print_float(value, newline));
                }
                let val = self.printable_integer(value)?;
                let (dst, _) = self.emit_intrinsic(
                    IntrinsicKind::IoPrintI64,
                    vec![val],
                    Some(IrType::I64),
                    None,
                );
                if newline {
                    let nl = self.emit_str_ptr("\n");
                    let one = self.emit_const_int(1, IrType::I64);
                    self.emit_intrinsic(
                        IntrinsicKind::IoWriteStr,
                        vec![nl, one],
                        Some(IrType::I64),
                        None,
                    );
                }
                return Ok(dst.unwrap());
            }
            "io.println" if args.is_empty() => {
                let ptr = self.emit_str_ptr("");
                let len = self.emit_const_int(0, IrType::I64);
                let (dst, _) = self.emit_intrinsic(
                    IntrinsicKind::IoPrintln,
                    vec![ptr, len],
                    Some(IrType::I64),
                    None,
                );
                return Ok(dst.unwrap());
            }
            "clock.now_ns" if args.is_empty() => {
                let (dst, _) = self.emit_intrinsic(
                    IntrinsicKind::ClockNowNs,
                    Vec::new(),
                    Some(IrType::I64),
                    None,
                );
                return Ok(dst.unwrap());
            }
            "os.argc" if args.is_empty() => {
                let (dst, _) =
                    self.emit_intrinsic(IntrinsicKind::OsArgc, Vec::new(), Some(IrType::I64), None);
                return Ok(dst.unwrap());
            }
            "os.argv" if args.len() == 1 => {
                let idx = self.lower_i64(&args[0])?;
                let (ptr, _) = self.emit_intrinsic(
                    IntrinsicKind::OsArgv,
                    vec![idx],
                    Some(IrType::Ptr),
                    Some(IrType::I64),
                );
                return Ok(ptr.unwrap());
            }
            "os.exec_sh" if args.len() == 1 => {
                let (ptr, len) = self.lower_slice_expr(&args[0])?;
                let (dst, _) = self.emit_intrinsic(
                    IntrinsicKind::OsExecSh,
                    vec![ptr, len],
                    Some(IrType::I64),
                    None,
                );
                return Ok(dst.unwrap());
            }
            "fs.open" | "net.tcp_listen" | "net.tcp_accept" | "net.tcp_connect" => {
                let slot = self.alloc_slot(16, 8);
                let addr = self.emit_slot_addr(slot);
                self.lower_os_result_call_into(addr, callee, args)?;
                return Ok(addr);
            }
            "fs.read" if args.len() == 2 => {
                let fd = self.lower_i64(&args[0])?;
                let (ptr, len) = self.lower_slice_expr(&args[1])?;
                let (dst, _) = self.emit_intrinsic(
                    IntrinsicKind::FsRead,
                    vec![fd, ptr, len],
                    Some(IrType::I64),
                    None,
                );
                return Ok(dst.unwrap());
            }
            "fs.write" if args.len() == 2 => {
                let fd = self.lower_i64(&args[0])?;
                let (ptr, len) = self.lower_slice_expr(&args[1])?;
                let (dst, _) = self.emit_intrinsic(
                    IntrinsicKind::FsWrite,
                    vec![fd, ptr, len],
                    Some(IrType::I64),
                    None,
                );
                return Ok(dst.unwrap());
            }
            "fs.close" if args.len() == 1 => {
                let fd = self.lower_i64(&args[0])?;
                let (dst, _) =
                    self.emit_intrinsic(IntrinsicKind::FsClose, vec![fd], Some(IrType::I64), None);
                return Ok(dst.unwrap());
            }
            "net.send" if args.len() == 2 => {
                let fd = self.lower_i64(&args[0])?;
                let (ptr, len) = self.lower_slice_expr(&args[1])?;
                let (dst, _) = self.emit_intrinsic(
                    IntrinsicKind::NetSend,
                    vec![fd, ptr, len],
                    Some(IrType::I64),
                    None,
                );
                return Ok(dst.unwrap());
            }
            "net.recv" if args.len() == 2 => {
                let fd = self.lower_i64(&args[0])?;
                let (ptr, len) = self.lower_slice_expr(&args[1])?;
                let (dst, _) = self.emit_intrinsic(
                    IntrinsicKind::NetRecv,
                    vec![fd, ptr, len],
                    Some(IrType::I64),
                    None,
                );
                return Ok(dst.unwrap());
            }
            "net.close" if args.len() == 1 => {
                let fd = self.lower_i64(&args[0])?;
                let (dst, _) =
                    self.emit_intrinsic(IntrinsicKind::NetClose, vec![fd], Some(IrType::I64), None);
                return Ok(dst.unwrap());
            }
            "hw.out" if args.len() == 2 => {
                let port = self.lower_i64(&args[0])?;
                let val = self.lower_i64(&args[1])?;
                self.emit_intrinsic(IntrinsicKind::HwOut, vec![port, val], None, None);
                return Ok(self.emit_const_int(0, IrType::I64));
            }
            "hw.in" if args.len() == 1 => {
                let port = self.lower_i64(&args[0])?;
                let (dst, _) =
                    self.emit_intrinsic(IntrinsicKind::HwIn, vec![port], Some(IrType::I64), None);
                return Ok(dst.unwrap());
            }
            "hw.mmio_read64" if args.len() == 1 => {
                let addr = self.lower_i64(&args[0])?;
                return Ok(self.emit_load(addr, 0, MemWidth::I64, IrType::I64));
            }
            "hw.mmio_write64" if args.len() == 2 => {
                let addr = self.lower_i64(&args[0])?;
                let val = self.lower_i64(&args[1])?;
                self.emit_store(addr, 0, val, MemWidth::I64);
                return Ok(self.emit_const_int(0, IrType::I64));
            }
            "hw.rdtsc" if args.is_empty() => {
                let (dst, _) = self.emit_intrinsic(
                    IntrinsicKind::ClockNowNs,
                    Vec::new(),
                    Some(IrType::I64),
                    None,
                );
                return Ok(dst.unwrap());
            }
            _ => {}
        }

        if let Some(ret_ty) = self.sret_type(full_expr) {
            let slot = self.alloc_slot_for_type(&ret_ty)?;
            let addr = self.emit_slot_addr(slot);
            self.lower_user_call(full_expr, Some(addr))?;
            Ok(addr)
        } else {
            let (dst, _) = self.lower_user_call(full_expr, None)?;
            match dst {
                Some(v) => Ok(v),
                None => Ok(self.emit_const_int(0, IrType::Unit)),
            }
        }
    }

    fn is_string_or_slice_expr(&self, expr: &Expr) -> bool {
        self.resolve_str_literal(expr).is_some() || matches!(self.ty_of(expr), Some(Type::Slice(_)))
    }
}
