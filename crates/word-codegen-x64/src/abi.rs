use word_ir::{Inst, IrFunc, IrModule, IrParam, IrRetTy, IrType, ValueId};

use super::{CodegenX64, FrameLayout, Reg, ABI_ARG_REGS, RAX};

const XMM_ARG_COUNT: u8 = 8;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Loc {
    Gpr(Reg),
    Xmm(u8),
    Stack(usize),
}

fn assign_locs(tys: &[IrType]) -> (Vec<Loc>, usize) {
    let mut gpr = 0usize;
    let mut xmm = 0u8;
    let mut stack = 0usize;
    let locs = tys
        .iter()
        .map(|ty| {
            if ty.is_float() {
                if xmm < XMM_ARG_COUNT {
                    xmm += 1;
                    return Loc::Xmm(xmm - 1);
                }
            } else if gpr < ABI_ARG_REGS.len() {
                gpr += 1;
                return Loc::Gpr(ABI_ARG_REGS[gpr - 1]);
            }
            stack += 1;
            Loc::Stack(stack - 1)
        })
        .collect();
    (locs, stack)
}

fn is_narrow(ty: IrType) -> bool {
    !ty.is_float() && ty.bits() < 64
}

fn param_types(func: &IrFunc) -> Vec<IrType> {
    let mut tys = Vec::with_capacity(func.abi_param_count());
    if matches!(func.ret_ty, IrRetTy::SRet(_)) {
        tys.push(IrType::Ptr);
    }
    for param in &func.params {
        match param {
            IrParam::Scalar { ty, .. } => tys.push(*ty),
            IrParam::AggPtr { .. } => tys.push(IrType::Ptr),
            IrParam::Slice { .. } => tys.extend([IrType::Ptr, IrType::Usize]),
        }
    }
    tys
}

impl CodegenX64 {
    pub(super) fn emit_param_spills(
        &mut self,
        func: &IrFunc,
        frame: &FrameLayout,
    ) -> Result<(), String> {
        let tys = param_types(func);
        let mut disps = Vec::with_capacity(tys.len());
        disps.extend(frame.sret_disp);
        for param in &func.params {
            match param {
                IrParam::Scalar { val, .. } | IrParam::AggPtr { ptr: val, .. } => {
                    disps.push(frame.val_disp(*val)?);
                }
                IrParam::Slice { ptr, len, .. } => {
                    disps.push(frame.val_disp(*ptr)?);
                    disps.push(frame.val_disp(*len)?);
                }
            }
        }

        let (locs, _) = assign_locs(&tys);
        for ((ty, loc), dst) in tys.into_iter().zip(locs).zip(disps) {
            let canon = func.is_extern_c && is_narrow(ty);
            match loc {
                Loc::Gpr(reg) if !canon => self.emit_store_rbp(dst, reg, 8),
                Loc::Gpr(reg) => {
                    self.emit_mov_reg_reg(RAX, reg);
                    self.emit_canonicalize(ty);
                    self.emit_store_rbp(dst, RAX, 8);
                }
                Loc::Xmm(x) if ty == IrType::F32 => {
                    self.emit_movd_eax_xmm(x);
                    self.emit_store_rbp(dst, RAX, 8);
                }
                Loc::Xmm(x) => self.emit_movq_rbp_xmm(dst, x),
                Loc::Stack(i) => {
                    let src = 16 + (i as i32) * 8;
                    if ty == IrType::F32 {
                        self.emit_load32_rbp(src);
                    } else {
                        self.emit_load_rbp(RAX, src, 8);
                    }
                    if canon {
                        self.emit_canonicalize(ty);
                    }
                    self.emit_store_rbp(dst, RAX, 8);
                }
            }
        }
        Ok(())
    }

    fn emit_arg_setup(
        &mut self,
        frame: &FrameLayout,
        args: &[ValueId],
        tys: &[IrType],
    ) -> Result<u32, String> {
        let (locs, stack_count) = assign_locs(tys);
        let pad_bytes = (stack_count % 2) * 8;
        if pad_bytes > 0 {
            self.emit(&[0x48, 0x83, 0xec, pad_bytes as u8]);
        }
        for (&arg, loc) in args.iter().zip(&locs).rev() {
            if matches!(loc, Loc::Stack(_)) {
                self.emit_load_rbp(RAX, frame.val_disp(arg)?, 8);
                self.emit(&[0x50]);
            }
        }
        for (&arg, loc) in args.iter().zip(&locs) {
            match *loc {
                Loc::Gpr(reg) => self.emit_load_rbp(reg, frame.val_disp(arg)?, 8),
                Loc::Xmm(x) => self.emit_movq_xmm_rbp(x, frame.val_disp(arg)?),
                Loc::Stack(_) => {}
            }
        }
        u32::try_from(stack_count * 8 + pad_bytes)
            .map_err(|_| "codegen (x64): too many stack arguments".to_string())
    }

    fn emit_arg_cleanup(&mut self, bytes: u32) {
        if bytes == 0 {
            return;
        }
        if bytes <= 127 {
            self.emit(&[0x48, 0x83, 0xc4, bytes as u8]);
        } else {
            self.emit(&[0x48, 0x81, 0xc4]);
            self.emit_u32(bytes);
        }
    }

    fn emit_float_result_to_rax(&mut self, ty: IrType) {
        match ty {
            IrType::F32 => self.emit_movd_eax_xmm(0),
            IrType::F64 => self.emit_movq_rax_xmm(0),
            _ => {}
        }
    }

    pub(super) fn emit_call(
        &mut self,
        module: &IrModule,
        frame: &FrameLayout,
        inst: &Inst,
    ) -> Result<(), String> {
        match inst {
            Inst::Call {
                dst,
                dst_len,
                callee,
                args,
                sret,
            } => {
                let callee_fn = module
                    .functions
                    .get(callee.0 as usize)
                    .ok_or_else(|| format!("codegen (x64): invalid FuncId({})", callee.0))?;
                let mut abi_args: Vec<ValueId> = Vec::with_capacity(args.len() + 1);
                abi_args.extend(*sret);
                abi_args.extend_from_slice(args);
                let tys = param_types(callee_fn);
                if tys.len() != abi_args.len() {
                    return Err(format!(
                        "codegen (x64): call to '{}' passes {} ABI arguments, expected {}",
                        callee_fn.name,
                        abi_args.len(),
                        tys.len()
                    ));
                }
                let cleanup = self.emit_arg_setup(frame, &abi_args, &tys)?;
                self.emit_call_placeholder(&callee_fn.name);
                self.emit_arg_cleanup(cleanup);
                if let Some(d) = dst {
                    if let IrRetTy::Scalar(ty) = callee_fn.ret_ty {
                        self.emit_float_result_to_rax(ty);
                    }
                    self.emit_store_rbp(frame.val_disp(*d)?, RAX, 8);
                }
                if let Some(dl) = dst_len {
                    self.emit_store_rbp(frame.val_disp(*dl)?, super::RDX, 8);
                }
            }
            Inst::ExternCall {
                dst,
                name,
                args,
                arg_tys,
                ret_ty,
            } => {
                if args.len() != arg_tys.len() || dst.is_none() != (*ret_ty == IrType::Unit) {
                    return Err(format!(
                        "codegen (x64): malformed extern call to '{}'",
                        name
                    ));
                }
                let cleanup = self.emit_arg_setup(frame, args, arg_tys)?;
                self.emit(&[0xe8]);
                self.extern_fixups.push((self.code.len(), name.clone()));
                self.emit_i32(0);
                self.emit_arg_cleanup(cleanup);
                if let Some(d) = dst {
                    if ret_ty.is_float() {
                        self.emit_float_result_to_rax(*ret_ty);
                    } else if *ret_ty == IrType::Bool {
                        self.emit(&[0x84, 0xc0, 0x0f, 0x95, 0xc0, 0x0f, 0xb6, 0xc0]);
                    } else {
                        self.emit_canonicalize(*ret_ty);
                    }
                    self.emit_store_rbp(frame.val_disp(*d)?, RAX, 8);
                }
            }
            _ => return Err("codegen (x64): instruction is not a call".to_string()),
        }
        Ok(())
    }
}
