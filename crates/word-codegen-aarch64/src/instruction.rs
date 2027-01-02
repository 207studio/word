use super::*;

impl CodegenAArch64 {
    pub(super) fn compile_inst(
        &mut self,
        inst: &Inst,
        func: &IrFunc,
        layout: &FnLayout,
        module: &IrModule,
        is_object: bool,
    ) -> Result<(), String> {
        match inst {
            Inst::Debug(event) => {
                self.lines
                    .event(self.code.len(), event, 29, &layout.slot_disps)?
            }
            Inst::SourceLine(source) => self.lines.record(self.code.len(), *source),
            Inst::ConstInt { dst, val, .. } => {
                if !matches!(layout.loc(*dst)?, Location::Immediate(_)) {
                    let reg = layout.output(*dst, X9)?;
                    self.emit_mov_imm64(reg, *val as u64);
                    self.emit_store_val(*dst, reg, layout)?;
                }
            }
            Inst::StrPtr { dst, str_id } => {
                let roff = self.intern_str_id(str_id.0, module)?;
                let reg = layout.output(*dst, X9)?;
                self.emit_load_rodata_addr(reg, roff);
                self.emit_store_val(*dst, reg, layout)?;
            }
            Inst::BinOp { dst, op, lhs, rhs } => {
                let ty = value_ty(func, *lhs)?;
                let result_ty = value_ty(func, *dst)?;
                let reg = layout.output(*dst, if result_ty.is_float() { num::FT0 } else { X9 })?;
                let left = self.left_operand(*lhs, ty, layout)?;
                if !ty.is_float() && self.try_immediate(*op, ty, reg, left, layout.loc(*rhs)?) {
                    return self.emit_store_val(*dst, reg, layout);
                }
                let right = self.right_operand(*rhs, ty, layout)?;
                self.emit_ir_binop(*op, ty, reg, left, right)?;
                self.emit_result(*dst, reg, result_ty, layout)?;
            }
            Inst::UnOp { dst, op, val } => {
                let ty = value_ty(func, *val)?;
                let src = self.left_operand(*val, ty, layout)?;
                let reg = layout.output(*dst, if ty.is_float() { num::FT0 } else { X9 })?;
                self.emit_unop(*op, ty, reg, src)?;
                self.emit_result(*dst, reg, ty, layout)?;
            }
            Inst::ConstFloat { dst, bits, ty } => {
                let bits = match ty {
                    IrType::F32 => *bits & 0xFFFF_FFFF,
                    IrType::F64 => *bits,
                    other => {
                        return Err(format!(
                            "codegen (aarch64): float constant of type {:?}",
                            other
                        ))
                    }
                };
                self.emit_mov_imm64(X9, bits);
                self.emit_store_val(*dst, X9, layout)?;
            }
            Inst::Cast { dst, val, from, to } => {
                let src = self.left_operand(*val, *from, layout)?;
                let reg = layout.output(*dst, if to.is_float() { num::FT0 } else { X9 })?;
                self.emit_cast(reg, src, *from, *to)?;
                self.emit_result(*dst, reg, *to, layout)?;
            }
            Inst::ExternCall {
                dst,
                name,
                args,
                arg_tys,
                ret_ty,
            } => {
                if !is_object {
                    return Err(format!(
                        "codegen (elf-arm64): unresolved extern symbol(s): {}",
                        name
                    ));
                }
                if args.len() != arg_tys.len() {
                    return Err(format!(
                        "codegen (aarch64): extern '{}' argument/type count mismatch",
                        name
                    ));
                }
                let mut abi = AbiAssigner::new(self.apple_abi, false);
                let moves: Vec<AbiArg> = args
                    .iter()
                    .zip(arg_tys)
                    .map(|(&val, &ty)| AbiArg {
                        val,
                        ty,
                        loc: abi.scalar(ty),
                    })
                    .collect();
                let stack = abi.stack_bytes();
                self.emit_args(&moves, stack, layout)?;
                self.extern_relocs.push(Arm64ExternReloc {
                    code_offset: self.code.len(),
                    symbol: name.clone(),
                });
                self.emit_u32(enc_bl(0));
                self.emit_sp_add(stack);
                if let Some(d) = dst {
                    if ret_ty.is_float() {
                        self.emit_fp_result(*d, 0, *ret_ty, layout)?;
                    } else {
                        self.emit_canonical(X0, *ret_ty);
                        self.emit_store_val(*d, X0, layout)?;
                    }
                }
            }
            Inst::FuncAddr { dst, func: target } => {
                let name = &module
                    .functions
                    .get(target.0 as usize)
                    .ok_or_else(|| format!("codegen (aarch64): invalid FuncId({})", target.0))?
                    .name;
                let reg = layout.output(*dst, X9)?;
                self.emit_func_addr(reg, name);
                self.emit_store_val(*dst, reg, layout)?;
            }
            Inst::MaskU8 { dst, val } => {
                let src = self.gpr(*val, X9, layout)?;
                let reg = layout.output(*dst, X9)?;
                self.emit_u32(enc_and_u8(reg, src));
                self.emit_store_val(*dst, reg, layout)?;
            }
            Inst::SlotAddr { dst, slot } => {
                let disp = *layout
                    .slot_disps
                    .get(slot.0 as usize)
                    .ok_or_else(|| format!("codegen (aarch64): invalid SlotId({})", slot.0))?;
                let reg = layout.output(*dst, X9)?;
                self.emit_add_disp(reg, FP, disp);
                self.emit_store_val(*dst, reg, layout)?;
            }
            Inst::SRetAddr { dst } => {
                let disp = layout.sret_disp.ok_or_else(|| {
                    format!(
                        "codegen (aarch64): SRetAddr in non-SRet function '{}'",
                        func.name
                    )
                })?;
                let reg = layout.output(*dst, X9)?;
                self.emit_load_fp(reg, disp, MemWidth::I64);
                self.emit_store_val(*dst, reg, layout)?;
            }
            Inst::Load {
                dst,
                addr,
                offset,
                width,
            } => {
                let (base, disp) = self.memory_operand(*addr, *offset, layout)?;
                let ty = value_ty(func, *dst)?;
                let reg = layout.output(*dst, if ty.is_float() { num::FT0 } else { X10 })?;
                self.emit_load_reg_disp(reg, base, disp, *width);
                self.emit_result(*dst, reg, ty, layout)?;
            }
            Inst::Store {
                addr,
                offset,
                val,
                width,
            } => {
                let (base, disp) = self.memory_operand(*addr, *offset, layout)?;
                let src = if matches!(width, MemWidth::F32 | MemWidth::F64) {
                    self.fpr(*val, num::FT0, layout)?
                } else if layout.loc(*val)? == Location::Immediate(0) {
                    XZR
                } else {
                    self.gpr(*val, X10, layout)?
                };
                self.emit_store_reg_disp(base, disp, src, *width);
            }
            Inst::MemCopy { dst, src, size } => {
                if *size > 0 && dst != src {
                    let dest = self.gpr(*dst, X12, layout)?;
                    let source = self.gpr(*src, X11, layout)?;
                    self.emit_fixed_copy(dest, source, *size as u32)?;
                }
            }
            Inst::MemZero { dst, size } => {
                if *size > 0 {
                    let dest = self.gpr(*dst, X12, layout)?;
                    if *size <= 96 && *size % 8 == 0 {
                        for pair in 0..(*size as u32 / 16) {
                            self.emit_u32(
                                0xa900_0000 | ((pair * 2) << 15) | (XZR << 10) | (dest << 5) | XZR,
                            );
                        }
                        if *size % 16 != 0 {
                            self.emit_u32(enc_str_uimm(XZR, dest, *size as u32 / 8 - 1));
                        }
                    } else if *size == 1 {
                        self.emit_u32(enc_strb_uimm(XZR, dest, 0));
                    } else {
                        self.emit_mov_imm64(X13, *size as u64);
                        let loop_pos = self.code.len();
                        self.emit_u32(enc_sub_imm(X13, X13, 1, false));
                        self.emit_u32(enc_strb_reg(XZR, dest, X13));
                        let back = ((loop_pos as isize - self.code.len() as isize) / 4) as i32;
                        self.emit_u32(enc_cbnz(X13, back));
                    }
                }
            }
            Inst::Call {
                dst,
                dst_len,
                args,
                sret,
                ..
            }
            | Inst::CallTable {
                dst,
                dst_len,
                args,
                sret,
                ..
            } => {
                let call = CallOperands {
                    dst: *dst,
                    dst_len: *dst_len,
                    callees: inst.callees(),
                    index: if let Inst::CallTable { index, .. } = inst {
                        Some(*index)
                    } else {
                        None
                    },
                    args,
                    sret: *sret,
                };
                self.compile_call(call, layout, module)?;
            }
            Inst::Intrinsic {
                dst,
                dst_len,
                kind,
                args,
            } => {
                let (min, max) = rt::intrinsic_arity(*kind);
                if args.len() < min || args.len() > max {
                    return Err(format!(
                        "codegen (aarch64): intrinsic '{:?}' expects {}..={} args, got {}",
                        kind,
                        min,
                        max,
                        args.len()
                    ));
                }
                if self.compile_shared_intrinsic(*dst, *kind, args, layout)? {
                } else if is_object {
                    self.compile_darwin_intrinsic(*dst, *dst_len, *kind, args, layout)?;
                } else {
                    self.compile_intrinsic(*dst, *dst_len, *kind, args, layout)?;
                }
            }
        }
        Ok(())
    }

    fn emit_copy_accesses(&mut self, load: bool, base: u32, size: u32) {
        let operands = (u32::from(load) << 22) | (base << 5);
        for pair in 0..size / 32 {
            let first = 16 + pair * 2;
            self.emit_u32(
                0xad00_0000 | operands | ((pair * 2) << 15) | ((first + 1) << 10) | first,
            );
        }
        let mut offset = size & !31;
        for (width, opcode, reg) in [
            (16, 0x3d80_0000, 20),
            (8, 0xfd00_0000, 21),
            (4, 0xbd00_0000, 22),
            (2, 0x7d00_0000, 23),
            (1, 0x3d00_0000, 24),
        ] {
            if size & width != 0 {
                self.emit_u32(opcode | operands | ((offset / width) << 10) | reg);
                offset += width;
            }
        }
    }

    fn emit_copy_loop(&mut self, dst: u32, src: u32, backward: bool) {
        const PRE_DECREMENT_32: u32 = 0xadbf_0000;
        const POST_INCREMENT_32: u32 = 0xac81_0000;
        let mode = if backward {
            PRE_DECREMENT_32
        } else {
            POST_INCREMENT_32
        };
        let pair = mode | (17 << 10) | 16;
        let start = self.code.len();
        self.emit_u32(pair | (1 << 22) | (src << 5));
        self.emit_u32(pair | (dst << 5));
        self.emit_u32(enc_sub_imm(X15, X15, 1, false));
        let back = self.here_branch_back(start);
        self.emit_u32(enc_cbnz(X15, back));
    }

    fn emit_fixed_copy(&mut self, dst: u32, src: u32, size: u32) -> Result<(), String> {
        if size <= 64 || (size <= 96 && size % 8 == 0) {
            self.emit_copy_accesses(true, src, size);
            self.emit_copy_accesses(false, dst, size);
            return Ok(());
        }

        let tail = size % 32;
        self.emit_mov_imm64(X15, u64::from(size / 32));
        self.emit_u32(enc_add_reg(X13, src, X15) | (5 << 10));
        self.emit_u32(enc_add_reg(X14, dst, X15) | (5 << 10));
        self.emit_copy_accesses(true, X13, tail);
        self.emit_u32(enc_cmp_reg(dst, src));
        let backward = self.emit_b_cond_placeholder(COND_HI);
        self.emit_add_disp(X11, src, 0);
        self.emit_add_disp(X12, dst, 0);
        self.emit_copy_loop(X12, X11, false);
        let done = self.emit_b_placeholder();

        self.patch_b_cond(backward, COND_HI, self.code.len())?;
        let cursor = if tail == 0 {
            X14
        } else {
            self.emit_u32(enc_mov_reg(X12, X14));
            X12
        };
        self.emit_copy_loop(cursor, X13, true);
        self.patch_b(done, self.code.len())?;
        self.emit_copy_accesses(false, X14, tail);
        Ok(())
    }

    fn compile_call(
        &mut self,
        call: CallOperands<'_>,
        layout: &FnLayout,
        module: &IrModule,
    ) -> Result<(), String> {
        let CallOperands {
            dst,
            dst_len,
            callees,
            index,
            args,
            sret,
        } = call;
        let callee = callees
            .first()
            .ok_or("codegen (aarch64): empty call table")?;
        let callee_fn = module
            .functions
            .get(callee.0 as usize)
            .ok_or_else(|| format!("codegen (aarch64): invalid FuncId({})", callee.0))?;

        let mut abi = AbiAssigner::new(self.apple_abi, sret.is_some());
        let mut moves = abi.params(&callee_fn.params, callee_fn.is_extern_c);
        if moves.len() != args.len() {
            return Err(format!(
                "codegen (aarch64): call to '{}' has a mismatched argument count",
                callee_fn.name
            ));
        }
        for (slot, &arg) in moves.iter_mut().zip(args) {
            slot.val = arg;
        }
        if let Some(sv) = sret {
            moves.push(AbiArg {
                val: sv,
                ty: IrType::Ptr,
                loc: ArgLoc::Gpr(X0),
            });
        }

        let stack = abi.stack_bytes();
        self.emit_args(&moves, stack, layout)?;
        if let Some(index) = index {
            self.emit_load_val(X9, index, layout)?;
            self.emit_mov_imm64(X10, callees.len() as u64);
            self.emit_u32(enc_cmp_reg(X9, X10));
            self.emit_u32(enc_b_cond(COND_CC, 2));
            self.emit_u32(enc_brk(1));
            self.call_tables.reference(callees, self.code.len());
            self.code.extend_from_slice(&[0; 16]);
            self.emit_u32(enc_add_reg(X9, X11, X9) | (2 << 10));
            self.emit_u32(enc_ldr_w_uimm(X10, X9, 0));
            self.emit_u32(rt::enc_add_sxtw(X11, X11, X10));
            self.emit_u32(rt::enc_blr(X11));
        } else {
            self.emit_bl_placeholder(&callee_fn.name);
        }
        self.emit_sp_add(stack);

        if let Some(d) = dst {
            match callee_fn.ret_ty {
                IrRetTy::Scalar(ty) if ty.is_float() => self.emit_fp_result(d, 0, ty, layout)?,
                _ => self.emit_store_val(d, X0, layout)?,
            }
        }
        if let Some(dl) = dst_len {
            self.emit_store_val(dl, X1, layout)?;
        }

        Ok(())
    }

    fn emit_args(&mut self, moves: &[AbiArg], stack: u32, layout: &FnLayout) -> Result<(), String> {
        if self
            .frame_limit
            .is_some_and(|max| stack > max.saturating_sub(layout.frame_size))
        {
            return Err("codegen (aarch64): argument area can skip the thread stack guard".into());
        }
        self.emit_sp_sub(stack);
        for m in moves {
            match m.loc {
                ArgLoc::Gpr(reg) => self.emit_load_val(reg, m.val, layout)?,
                ArgLoc::Fpr(reg) => self.emit_fp_arg(reg, m.val, m.ty, layout)?,
                ArgLoc::Stack { off, width } => {
                    let off = i32::try_from(off)
                        .map_err(|_| "codegen (aarch64): argument area overflow".to_string())?;
                    let (reg, width) = if m.ty.is_float() {
                        (self.fpr(m.val, num::FT0, layout)?, width)
                    } else {
                        let width = if self.apple_abi { width } else { MemWidth::I64 };
                        (self.gpr(m.val, X9, layout)?, width)
                    };
                    self.emit_store_reg_disp(SP, off, reg, width);
                }
            }
        }
        Ok(())
    }

    fn compile_intrinsic(
        &mut self,
        dst: Option<ValueId>,
        dst_len: Option<ValueId>,
        kind: IntrinsicKind,
        args: &[ValueId],
        layout: &FnLayout,
    ) -> Result<(), String> {
        match kind {
            IntrinsicKind::IoRead => return Err("codegen (aarch64): unlowered stdin read".into()),
            IntrinsicKind::IoState => {
                self.emit_load_bss_addr(X0);
                self.emit_u32(enc_add_imm(X0, X0, 16, false));
            }
            IntrinsicKind::IoIsTty => {
                self.emit_load_val(X2, args[0], layout)?;
                self.emit_u32(enc_movz(X0, 1, 0));
                self.emit_u32(enc_movz(X1, 0x5401, 0));
                self.emit_u32(enc_movz(X8, 29, 0));
                self.emit_u32(enc_svc0());
                self.emit_u32(enc_cmp_imm(X0, 0));
                self.emit_u32(enc_cset(X0, COND_EQ));
            }
            IntrinsicKind::IoWriteStr | IntrinsicKind::IoWriteFloat => {
                self.emit_u32(enc_movz(X0, 1, 0));
                self.emit_load_val(X1, args[0], layout)?;
                self.emit_load_val(X2, args[1], layout)?;
                self.emit_u32(enc_movz(X8, SYS_WRITE as u16, 0));
                self.emit_u32(enc_svc0());
            }
            IntrinsicKind::IoWrite => match args.len() {
                1 => {
                    self.emit_load_val(X0, args[0], layout)?;
                    self.emit_u32(enc_movz(X1, 0, 0));
                    self.emit_runtime_call("$rt_print_i64");
                }
                2 => {
                    self.emit_u32(enc_movz(X0, 1, 0));
                    self.emit_load_val(X1, args[0], layout)?;
                    self.emit_load_val(X2, args[1], layout)?;
                    self.emit_u32(enc_movz(X8, SYS_WRITE as u16, 0));
                    self.emit_u32(enc_svc0());
                }
                3 => {
                    self.emit_load_val(X0, args[0], layout)?;
                    self.emit_load_val(X1, args[1], layout)?;
                    self.emit_load_val(X2, args[2], layout)?;
                    self.emit_u32(enc_movz(X8, SYS_WRITE as u16, 0));
                    self.emit_u32(enc_svc0());
                }
                n => {
                    return Err(format!(
                        "codegen (aarch64): IoWrite expects 1..=3 args, got {}",
                        n
                    ));
                }
            },
            IntrinsicKind::IoPrintI64 => {
                self.emit_load_val(X0, args[0], layout)?;
                if args.len() >= 2 {
                    self.emit_load_val(X1, args[1], layout)?;
                } else {
                    self.emit_u32(enc_movz(X1, 0, 0));
                }
                self.emit_runtime_call("$rt_print_i64");
            }
            IntrinsicKind::IoPrintln => {
                if args.len() == 1 {
                    self.emit_load_val(X0, args[0], layout)?;
                    self.emit_u32(enc_movz(X1, 1, 0));
                    self.emit_runtime_call("$rt_print_i64");
                } else {
                    self.emit_load_val(X0, args[0], layout)?;
                    self.emit_load_val(X1, args[1], layout)?;
                    self.emit_runtime_call("$rt_println_str");
                }
            }
            IntrinsicKind::ClockNowNs => {
                self.emit_u32(enc_sub_imm(SP, SP, 16, false));
                self.emit_u32(enc_movz(X0, 1, 0));
                self.emit_u32(enc_mov_sp(X1, SP));
                self.emit_u32(enc_movz(X8, SYS_CLOCK_GETTIME as u16, 0));
                self.emit_u32(enc_svc0());
                self.emit_u32(enc_ldr_uimm(X0, SP, 0));
                self.emit_u32(enc_ldr_uimm(X9, SP, 1));
                self.emit_mov_imm64(X10, 1_000_000_000);
                self.emit_u32(enc_mul(X0, X0, X10));
                self.emit_u32(enc_add_reg(X0, X0, X9));
                self.emit_u32(enc_add_imm(SP, SP, 16, false));
            }
            IntrinsicKind::MemAlloc => {
                self.emit_load_val(X1, args[0], layout)?;
                self.emit_linux_mmap();
                self.emit_u32(enc_adds_imm(XZR, X0, 4095, false));
                self.emit_u32(enc_b_cond(COND_CC, 2));
                self.emit_u32(enc_brk(1));
            }
            IntrinsicKind::MemRealloc => {
                for (reg, &arg) in [X0, X1, X2].into_iter().zip(args) {
                    self.emit_load_val(reg, arg, layout)?;
                    self.require_positive(reg);
                }
                self.emit_u32(enc_movz(X3, 1, 0));
                self.emit_u32(enc_movz(X8, SYS_MREMAP as u16, 0));
                self.emit_u32(enc_svc0());
                self.require_positive(X0);
                self.emit_u32(enc_subs_reg(X9, X2, X1));
                let no_growth = self.emit_b_cond_placeholder(COND_LE);
                self.emit_u32(enc_add_reg(X10, X0, X1));
                self.emit_u32(enc_movz(X11, 1, 1));
                self.emit_u32(enc_cmp_reg(X9, X11));
                self.emit_u32(enc_csel(X9, X9, X11, COND_LS));
                let start = self.code.len();
                self.emit_u32(enc_sub_imm(X9, X9, 1, false));
                self.emit_u32(enc_strb_reg(XZR, X10, X9));
                let back = self.here_branch_back(start);
                self.emit_u32(enc_cbnz(X9, back));
                self.patch_b_cond(no_growth, COND_LE, self.code.len())?;
            }
            IntrinsicKind::MemFree => {
                self.emit_load_val(X0, args[0], layout)?;
                self.emit_load_val(X1, args[1], layout)?;
                self.emit_u32(enc_movz(X8, SYS_MUNMAP as u16, 0));
                self.emit_u32(enc_svc0());
            }
            IntrinsicKind::OsArgc => {
                self.emit_load_bss_addr(X9);
                self.emit_u32(enc_ldr_uimm(X9, X9, 0));
                self.emit_u32(enc_ldr_uimm(X0, X9, 0));
            }
            IntrinsicKind::OsArgv => {
                self.emit_load_val(X0, args[0], layout)?;
                self.emit_runtime_call("$rt_os_argv");
            }
            IntrinsicKind::OsExecSh => {
                self.emit_load_val(X0, args[0], layout)?;
                self.emit_load_val(X1, args[1], layout)?;
                self.emit_runtime_call("$rt_os_exec_sh");
            }
            IntrinsicKind::FsOpen => {
                self.emit_load_val(X0, args[0], layout)?;
                self.emit_load_val(X1, args[1], layout)?;
                self.emit_load_val(X2, args[2], layout)?;
                self.emit_load_val(X3, args[3], layout)?;
                self.emit_runtime_call("$rt_fs_open");
            }
            IntrinsicKind::FsRead => {
                self.emit_load_val(X0, args[0], layout)?;
                self.emit_load_val(X1, args[1], layout)?;
                self.emit_load_val(X2, args[2], layout)?;
                self.emit_u32(enc_movz(X8, SYS_READ as u16, 0));
                self.emit_u32(enc_svc0());
            }
            IntrinsicKind::FsWrite => {
                self.emit_load_val(X0, args[0], layout)?;
                self.emit_load_val(X1, args[1], layout)?;
                self.emit_load_val(X2, args[2], layout)?;
                self.emit_u32(enc_movz(X8, SYS_WRITE as u16, 0));
                self.emit_u32(enc_svc0());
            }
            IntrinsicKind::FsClose | IntrinsicKind::NetClose => {
                self.emit_load_val(X0, args[0], layout)?;
                self.emit_u32(enc_movz(X8, SYS_CLOSE as u16, 0));
                self.emit_u32(enc_svc0());
            }
            IntrinsicKind::NetTcpListen => {
                self.emit_load_val(X0, args[0], layout)?;
                self.emit_runtime_call("$rt_net_tcp_listen");
            }
            IntrinsicKind::NetTcpAccept => {
                self.emit_load_val(X0, args[0], layout)?;
                self.emit_u32(enc_movz(X1, 0, 0));
                self.emit_u32(enc_movz(X2, 0, 0));
                self.emit_u32(enc_movz(X8, SYS_ACCEPT as u16, 0));
                self.emit_u32(enc_svc0());
            }
            IntrinsicKind::NetTcpConnect => {
                self.emit_load_val(X0, args[0], layout)?;
                self.emit_load_val(X1, args[1], layout)?;
                self.emit_runtime_call("$rt_net_tcp_connect");
            }
            IntrinsicKind::NetSend => {
                self.emit_load_val(X0, args[0], layout)?;
                self.emit_load_val(X1, args[1], layout)?;
                self.emit_load_val(X2, args[2], layout)?;
                self.emit_u32(enc_movz(X3, MSG_NOSIGNAL, 0));
                self.emit_u32(enc_movz(X4, 0, 0));
                self.emit_u32(enc_movz(X5, 0, 0));
                self.emit_u32(enc_movz(X8, SYS_SENDTO as u16, 0));
                self.emit_u32(enc_svc0());
            }
            IntrinsicKind::NetRecv => {
                self.emit_load_val(X0, args[0], layout)?;
                self.emit_load_val(X1, args[1], layout)?;
                self.emit_load_val(X2, args[2], layout)?;
                self.emit_u32(enc_movz(X3, 0, 0));
                self.emit_u32(enc_movz(X4, 0, 0));
                self.emit_u32(enc_movz(X5, 0, 0));
                self.emit_u32(enc_movz(X8, SYS_RECVFROM as u16, 0));
                self.emit_u32(enc_svc0());
            }
            IntrinsicKind::MemMove => {
                self.emit_load_val(X9, args[0], layout)?;
                self.emit_load_val(X10, args[1], layout)?;
                self.emit_load_val(X11, args[2], layout)?;
                self.emit_memmove_loop();
            }
            IntrinsicKind::OsExit => {
                self.emit_load_val(X0, args[0], layout)?;
                self.emit_u32(enc_movz(X8, SYS_EXIT_GROUP as u16, 0));
                self.emit_u32(enc_svc0());
            }
            IntrinsicKind::OsEnvLen | IntrinsicKind::OsEnv => {
                self.emit_load_val(X0, args[0], layout)?;
                self.emit_load_val(X1, args[1], layout)?;
                self.emit_runtime_call("$rt_env");
                if kind == IntrinsicKind::OsEnvLen {
                    self.emit_u32(enc_mov_reg(X0, X1));
                } else {
                    self.emit_u32(enc_cmp_imm(X1, 0));
                    self.emit_u32(enc_csel(X1, XZR, X1, COND_LT));
                }
            }
            IntrinsicKind::SyncWait => {
                self.emit_load_val(X0, args[0], layout)?;
                self.emit_load_val(X2, args[1], layout)?;
                self.emit_canonical(X2, IrType::U32);
                self.emit_linux_futex(FUTEX_WAIT_PRIVATE);
            }
            IntrinsicKind::SyncWakeOne => {
                self.emit_load_val(X0, args[0], layout)?;
                self.emit_u32(enc_movz(X2, 1, 0));
                self.emit_linux_futex(FUTEX_WAKE_PRIVATE);
            }
            IntrinsicKind::OsSyscall6 => {
                for (reg, &arg) in [X8, X0, X1, X2, X3, X4, X5].iter().zip(args) {
                    self.emit_load_val(*reg, arg, layout)?;
                }
                self.emit_u32(enc_svc0());
            }
            IntrinsicKind::TimeSleepMs
            | IntrinsicKind::OsCwd
            | IntrinsicKind::FsSeek
            | IntrinsicKind::FsRemoveFile
            | IntrinsicKind::FsStat
            | IntrinsicKind::FsReadDir
            | IntrinsicKind::NetSetReadTimeout
            | IntrinsicKind::NetSetWriteTimeout
            | IntrinsicKind::NetPollReadable
            | IntrinsicKind::MemTryAlloc => {
                for (reg, &arg) in args.iter().enumerate() {
                    self.emit_load_val(reg as u32, arg, layout)?;
                }
                self.emit_posix_call(kind);
            }
            IntrinsicKind::Trap
            | IntrinsicKind::AtomicLoad
            | IntrinsicKind::AtomicStore
            | IntrinsicKind::AtomicCas
            | IntrinsicKind::AtomicFetchAdd
            | IntrinsicKind::ThreadSpawn
            | IntrinsicKind::ThreadJoin => {
                return Err(format!(
                    "codegen (elf-arm64): intrinsic '{:?}' reached the syscall path",
                    kind
                ));
            }
            IntrinsicKind::HwOut | IntrinsicKind::HwIn => {
                return Err(format!(
                    "codegen (elf-arm64): bare-metal hardware intrinsic '{:?}' is forbidden in Linux ELF executables",
                    kind
                ));
            }
        }

        if let Some(d) = dst {
            self.emit_store_val(d, X0, layout)?;
        }
        if let Some(dl) = dst_len {
            self.emit_store_val(dl, X1, layout)?;
        }
        Ok(())
    }
}
