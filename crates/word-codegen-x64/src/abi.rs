use word_ir::{Inst, IrFunc, IrModule, IrParam, IrRetTy, IrType, ValueId};

use super::{
    Alu, CodegenX64, Encode, FrameLayout, Integer, Operand, Reg, Scalar, ABI_ARG_REGS, RAX, RSP,
    XMM0,
};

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
    pub(super) fn emit_params(&mut self, func: &IrFunc, frame: &FrameLayout) -> Result<(), String> {
        let tys = param_types(func);
        let mut destinations = Vec::with_capacity(tys.len());
        destinations.extend(frame.sret_disp.map(Operand::Stack));
        for param in &func.params {
            match param {
                IrParam::Scalar { val, .. } | IrParam::AggPtr { ptr: val, .. } => {
                    destinations.push(frame.value(*val)?);
                }
                IrParam::Slice { ptr, len, .. } => {
                    destinations.push(frame.value(*ptr)?);
                    destinations.push(frame.value(*len)?);
                }
            }
        }

        let (locs, _) = assign_locs(&tys);
        for ((ty, loc), dst) in tys.into_iter().zip(locs).zip(destinations) {
            let src = match loc {
                Loc::Gpr(reg) => Operand::Reg(reg),
                Loc::Stack(i) => Operand::Stack(16 + (i as i32) * 8),
                Loc::Xmm(x) => {
                    self.emit_float_result(dst.float()?, Reg::new(x), ty);
                    continue;
                }
            };
            if ty == IrType::F32 {
                self.emit_int_cast(dst, src, IrType::U32);
            } else if func.is_extern_c && is_narrow(ty) {
                self.emit_int_cast(dst, src, ty);
            } else {
                self.emit_copy(dst, src);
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
            self.emit_alu(Alu::Sub, RSP, Operand::Imm(pad_bytes as i32));
        }
        for (&arg, loc) in args.iter().zip(&locs).rev() {
            if matches!(loc, Loc::Stack(_)) {
                match frame.value(arg)? {
                    Operand::Reg(reg) => self.emit_push_pop(reg, 0x50),
                    Operand::Xmm(reg) => {
                        self.emit_xmm_to_gpr(RAX, reg, true);
                        self.emit_push_pop(RAX, 0x50);
                    }
                    Operand::Stack(disp) => {
                        self.emit(&[0xff]);
                        self.emit_address(6, super::RBP, None, disp);
                    }
                    Operand::Imm(v) if i8::try_from(v).is_ok() => self.emit(&[0x6a, v as u8]),
                    Operand::Imm(v) => {
                        self.emit(&[0x68]);
                        self.emit_i32(v);
                    }
                }
            }
        }
        for (&arg, loc) in args.iter().zip(&locs) {
            match *loc {
                Loc::Gpr(reg) => self.emit_read(reg, frame.value(arg)?),
                Loc::Xmm(x) => self.emit_xmm_read(Reg::new(x), frame.value(arg)?.float()?),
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
        self.emit_alu(Alu::Add, RSP, Operand::Imm(bytes as i32));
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
                let callee = inst
                    .callees()
                    .first()
                    .ok_or("codegen (x64): empty call table")?;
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
                if let Inst::CallTable { index, callees, .. } = inst {
                    let site = self.emit_call_table(frame.value(*index)?, callees.len())?;
                    self.call_tables.reference(callees, site);
                } else {
                    self.emit_call_placeholder(&callee_fn.name);
                }
                self.emit_arg_cleanup(cleanup);
                if let Some(d) = dst {
                    let dst = frame.value(*d)?;
                    match callee_fn.ret_ty {
                        IrRetTy::Scalar(ty) if ty.is_float() => {
                            self.emit_float_result(dst.float()?, XMM0, ty)
                        }
                        _ => self.emit_write(dst, RAX),
                    }
                }
                if let Some(dl) = dst_len {
                    self.emit_write(frame.value(*dl)?, super::RDX);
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
                let pos = self.emit_call_rel32();
                self.extern_fixups.push((pos, name.clone()));
                self.emit_arg_cleanup(cleanup);
                if let Some(d) = dst {
                    let dst = frame.value(*d)?;
                    if ret_ty.is_float() {
                        self.emit_float_result(dst.float()?, XMM0, *ret_ty);
                    } else if *ret_ty == IrType::Bool {
                        self.emit(&[0x84, 0xc0]);
                        self.emit_setcc(dst.output(), 0x95);
                        self.emit_write(dst, dst.output());
                    } else {
                        self.emit_int_cast(dst, Operand::Reg(RAX), *ret_ty);
                    }
                }
            }
            _ => return Err("codegen (x64): instruction is not a call".to_string()),
        }
        Ok(())
    }
}
