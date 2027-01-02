use crate::*;
use word_ir::regalloc::{
    allocate_with_call_scratch, allocate_with_temporaries, Allocation, CopyOp, Location::*,
};

const GPRS: &[u8] = &[19, 20, 21, 22, 23, 24, 25, 26, 27, 28];
const TEMP_GPRS: &[u8] = &[0, 1, 2, 3, 4, 5, 6, 7, 8, 16, 17];
const FPRS: &[u8] = &[8, 9, 10, 11, 12, 13, 14, 15];

pub(super) fn is_immediate(n: i64) -> bool {
    (0..=4095).contains(&n)
}

#[derive(Clone, Copy)]
pub(super) enum Fusion {
    Branch(u32),
    Test,
    EdgeAdd(ValueId),
    ZeroBranch {
        value: ValueId,
        equal: bool,
    },
    Madd {
        dst: ValueId,
        addend: ValueId,
    },
    IndexedLoad {
        dst: ValueId,
        width: MemWidth,
    },
    Shifted {
        dst: ValueId,
        base: ValueId,
        op: IrBinOp,
        right: bool,
        shift: u32,
        load: Option<(ValueId, MemWidth)>,
    },
}

fn emitted(inst: &Inst, allocation: &Allocation) -> bool {
    !matches!(inst, Inst::ConstInt { dst, .. } if matches!(allocation.location(*dst), Some(Immediate(_))))
}

fn last_emitted<'a>(bb: &'a BasicBlock, allocation: &Allocation) -> Option<&'a Inst> {
    bb.insts.iter().rfind(|i| emitted(i, allocation))
}

fn fusions(func: &IrFunc, allocation: &Allocation) -> Vec<Option<Fusion>> {
    use word_ir::IrBinOp::{Add, BitAnd, BitOr, BitXor, Mul, Shl, Shr, WrappingAdd, WrappingMul};
    let uses = func.use_counts();
    let mut fused = vec![None; uses.len()];
    for bb in &func.blocks {
        if let (Some(Inst::BinOp { dst, op, lhs, .. }), Terminator::Branch { cond, .. }) =
            (last_emitted(bb, allocation), &bb.term)
        {
            if dst == cond && uses[dst.0 as usize] == 1 {
                let ty = func.value_types[lhs.0 as usize];
                if op.is_float() == ty.is_float() {
                    fused[dst.0 as usize] = num::comparison(*op, ty).map(Fusion::Branch);
                }
            }
        }
        let mut next = 0;
        for (index, pair) in bb.insts.windows(2).enumerate() {
            if index < next {
                continue;
            }
            if let Inst::BinOp {
                dst: mask,
                op: BitAnd,
                ..
            } = &pair[0]
            {
                if let Some(Inst::BinOp {
                    dst,
                    op: IrBinOp::Eq | IrBinOp::Ne,
                    lhs,
                    rhs,
                }) = bb.insts[index + 1..]
                    .iter()
                    .find(|i| emitted(i, allocation))
                {
                    if matches!(fused[dst.0 as usize], Some(Fusion::Branch(_)))
                        && uses[mask.0 as usize] == 1
                        && ((lhs == mask && allocation.location(*rhs) == Some(Immediate(0)))
                            || (rhs == mask && allocation.location(*lhs) == Some(Immediate(0))))
                    {
                        fused[mask.0 as usize] = Some(Fusion::Test);
                        continue;
                    }
                }
            }
            if let [Inst::BinOp {
                dst: address,
                op: Add | WrappingAdd,
                ..
            }, Inst::Load {
                dst,
                addr,
                offset: 0,
                width,
            }] = pair
            {
                if address == addr
                    && uses[addr.0 as usize] == 1
                    && !func.value_types[dst.0 as usize].is_float()
                {
                    fused[addr.0 as usize] = Some(Fusion::IndexedLoad {
                        dst: *dst,
                        width: *width,
                    });
                }
                continue;
            }
            let [Inst::BinOp {
                dst: prod,
                op,
                lhs: a,
                rhs: b,
            }, Inst::BinOp {
                dst,
                op: combine @ (Add | WrappingAdd | BitAnd | BitOr | BitXor),
                lhs,
                rhs,
            }] = pair
            else {
                continue;
            };
            if uses[prod.0 as usize] != 1 || func.value_types[a.0 as usize].is_float() {
                continue;
            }
            let addend = if lhs == prod {
                *rhs
            } else if rhs == prod {
                *lhs
            } else {
                continue;
            };
            let shift = match (op, allocation.location(*b)) {
                (Mul | WrappingMul, Some(Immediate(n))) if (n as u64).is_power_of_two() => {
                    n.trailing_zeros()
                }
                (Shl | Shr, Some(Immediate(n @ 0..=63))) => n as u32,
                (Mul | WrappingMul, _) if matches!(combine, Add | WrappingAdd) => {
                    fused[prod.0 as usize] = Some(Fusion::Madd { dst: *dst, addend });
                    next = index + 2;
                    continue;
                }
                _ => continue,
            };
            let right = *op == Shr;
            let load = match bb.insts.get(index + 2) {
                Some(Inst::Load {
                    addr,
                    dst: result,
                    offset: 0,
                    width,
                }) if addr == dst
                    && matches!(combine, Add | WrappingAdd)
                    && !right
                    && shift == width.bytes().trailing_zeros()
                    && uses[dst.0 as usize] == 1 =>
                {
                    Some((*result, *width))
                }
                _ => None,
            };
            next = index + 2 + usize::from(load.is_some());
            fused[prod.0 as usize] = Some(Fusion::Shifted {
                dst: *dst,
                base: addend,
                op: *combine,
                right,
                shift,
                load,
            });
        }
        if let (
            Some(Inst::BinOp {
                dst,
                op: Add | WrappingAdd,
                lhs,
                rhs,
            }),
            Terminator::Jump { target, args },
        ) = (bb.insts.last(), &bb.term)
        {
            if next < bb.insts.len()
                && args.as_slice() == [*dst]
                && uses[dst.0 as usize] == 1
                && matches!(allocation.location(*rhs), Some(Immediate(_)))
                && matches!(allocation.location(*lhs), Some(Reg(_)))
                && matches!(func.blocks.get(target.0 as usize).map(|b| b.params.as_slice()), Some([(p, IrType::I64 | IrType::U64 | IrType::Usize)]) if p == lhs)
            {
                fused[dst.0 as usize] = Some(Fusion::EdgeAdd(*lhs));
            }
        }
    }
    fused
}

pub(super) struct FnLayout {
    pub(super) frameless: bool,
    pub(super) fused: Vec<Option<Fusion>>,
    pub(super) exits: Vec<select::Exit>,
    pub(super) allocation: Allocation,
    pub(super) sret_disp: Option<i32>,
    pub(super) slot_disps: Vec<i32>,
    pub(super) incoming: Vec<AbiArg>,
    pub(super) frame_size: u32,
    spilled_slots: BTreeMap<ValueId, i32>,
    spill_base: i32,
}

fn integer_leaf(func: &IrFunc, incoming: &[AbiArg]) -> Option<Allocation> {
    if !matches!(func.ret_ty, IrRetTy::Unit | IrRetTy::Scalar(_))
        || incoming.iter().any(|a| !matches!(a.loc, ArgLoc::Gpr(_)))
        || func.value_types.iter().any(|t| t.is_float())
        || func
            .blocks
            .iter()
            .flat_map(|b| &b.insts)
            .any(|inst| match inst {
                Inst::Call { .. }
                | Inst::CallTable { .. }
                | Inst::ExternCall { .. }
                | Inst::Debug(_) => true,
                Inst::Intrinsic { kind, .. } => *kind != IntrinsicKind::Trap,
                _ => false,
            })
    {
        return None;
    }
    let pool = [TEMP_GPRS, GPRS].concat();
    let mut allocation = allocate_with_temporaries(func, &pool, &[], &[], is_immediate);
    if allocation.spills != 0 || incoming.iter().any(|a| {
        !matches!((a.loc, allocation.location(a.val)), (ArgLoc::Gpr(src), Some(Reg(dst))) if src == u32::from(dst))
    }) {
        return None;
    }
    allocation.used_gprs.retain(|r| GPRS.contains(r));
    Some(allocation)
}

impl FnLayout {
    pub(super) fn build(func: &IrFunc, apple: bool) -> Result<Self, String> {
        let has_sret = matches!(func.ret_ty, IrRetTy::SRet(_));
        let incoming = AbiAssigner::new(apple, has_sret).params(&func.params, func.is_extern_c);
        let leaf = integer_leaf(func, &incoming);
        let frameless =
            leaf.as_ref().is_some_and(|a| a.used_gprs.is_empty()) && func.slots.is_empty();
        let mut allocation = leaf.unwrap_or_else(|| {
            allocate_with_call_scratch(func, GPRS, FPRS, TEMP_GPRS, &[], &[16, 17], is_immediate)
        });
        let mut fused = fusions(func, &allocation);
        let exits = select::plan(func, &allocation, &fused);
        for (bb, exit) in func.blocks.iter().zip(&exits) {
            if !matches!(exit, select::Exit::Normal) {
                continue;
            }
            let Some(&Inst::BinOp { dst, lhs, rhs, .. }) = last_emitted(bb, &allocation) else {
                continue;
            };
            if let Some(Fusion::Branch(cc @ (COND_EQ | COND_NE))) = fused[dst.0 as usize] {
                let value = match (allocation.location(lhs), allocation.location(rhs)) {
                    (Some(Reg(_) | Stack(_)), Some(Immediate(0))) => lhs,
                    (Some(Immediate(0)), Some(Reg(_) | Stack(_))) => rhs,
                    _ => continue,
                };
                if matches!(fused[value.0 as usize], Some(Fusion::Test)) {
                    continue;
                }
                fused[dst.0 as usize] = Some(Fusion::ZeroBranch {
                    value,
                    equal: cc == COND_EQ,
                });
            }
        }
        let mut materialized: Vec<_> = fused.iter().map(Option::is_none).collect();
        for fusion in fused.iter().flatten() {
            if let Fusion::Shifted {
                dst, load: Some(_), ..
            } = *fusion
            {
                materialized[dst.0 as usize] = false;
            }
        }
        for (bb, exit) in func.blocks.iter().zip(&exits) {
            if matches!(exit, select::Exit::Omit) {
                for value in bb.insts.iter().flat_map(Inst::defs) {
                    materialized[value.0 as usize] = false;
                }
            }
        }
        let mut used = [false; 32];
        for (i, needed) in materialized.into_iter().enumerate() {
            if needed {
                if let Some(Reg(reg)) = allocation.location(ValueId(i as u32)) {
                    used[reg as usize] = true;
                }
            }
        }
        allocation.used_gprs.retain(|&r| used[r as usize]);
        let saved = allocation.used_gprs.len() + allocation.used_fprs.len();
        let mut offset = -(saved as i32 * 8);
        let sret_disp = has_sret.then(|| {
            offset -= 8;
            offset
        });
        let spill_base = offset;
        let overflow = || "codegen (aarch64): stack frame overflow".to_string();
        offset = i32::try_from(allocation.spills)
            .ok()
            .and_then(|n| n.checked_mul(8))
            .and_then(|bytes| offset.checked_sub(bytes))
            .ok_or_else(overflow)?;
        let mut slot_disps = vec![0; func.slots.len()];
        for slot in &func.slots {
            offset = offset.checked_sub(slot.size.max(1)).ok_or_else(overflow)?;
            offset &= !(slot.align.max(1) - 1);
            slot_disps[slot.id.0 as usize] = offset;
        }
        let frame_size = offset.unsigned_abs().next_multiple_of(16);
        let mut spilled_slots = BTreeMap::new();
        if allocation.spills > 0 && !slot_disps.is_empty() {
            for inst in func.blocks.iter().flat_map(|b| &b.insts) {
                if let Inst::SlotAddr { dst, slot } = inst {
                    if matches!(allocation.location(*dst), Some(Stack(_))) {
                        if let Some(&disp) = slot_disps.get(slot.0 as usize) {
                            spilled_slots.insert(*dst, disp);
                        }
                    }
                }
            }
        }
        Ok(Self {
            frameless,
            fused,
            exits,
            allocation,
            sret_disp,
            slot_disps,
            incoming,
            frame_size,
            spilled_slots,
            spill_base,
        })
    }

    fn spill_disp(&self, index: usize) -> i32 {
        self.spill_base - 8 * (index as i32 + 1)
    }

    pub(super) fn loc(&self, v: ValueId) -> Result<Location, String> {
        self.allocation
            .location(v)
            .ok_or_else(|| format!("codegen (aarch64): missing allocation for v{}", v.0))
    }

    pub(super) fn output(&self, v: ValueId, scratch: u32) -> Result<u32, String> {
        match self.loc(v)? {
            Reg(r) | FReg(r) => Ok(r.into()),
            Stack(_) => Ok(scratch),
            Immediate(_) => Err(format!("codegen (aarch64): immediate destination v{}", v.0)),
        }
    }
}

impl CodegenAArch64 {
    pub(super) fn emit_saved_regs(&mut self, layout: &FnLayout, load: bool) {
        let a = &layout.allocation;
        let mut offset = 0;
        for (regs, width) in [(&a.used_gprs, MemWidth::I64), (&a.used_fprs, MemWidth::F64)] {
            for chunk in regs.chunks(2) {
                offset -= 8 * chunk.len() as i32;
                let r = u32::from(chunk[0]);
                if let [_, second] = chunk {
                    let pair = if width == MemWidth::F64 {
                        0x6D00_0000
                    } else {
                        0xA900_0000
                    };
                    self.emit_u32(
                        pair | (u32::from(load) << 22)
                            | (((offset / 8) as u32 & 127) << 15)
                            | (u32::from(*second) << 10)
                            | (FP << 5)
                            | r,
                    );
                } else {
                    self.emit_mem(load, r, FP, offset, width);
                }
            }
        }
    }

    fn transfer(&mut self, src: Location, dst: Location, layout: &FnLayout) {
        if src == dst {
            return;
        }
        match (src, dst) {
            (Reg(s), Reg(d)) => self.emit_u32(enc_mov_reg(d.into(), s.into())),
            (FReg(s), FReg(d)) => self.emit_u32(num::enc_fmov(d.into(), s.into(), IrType::F64)),
            (Reg(s), FReg(d)) => self.emit_u32(enc_fmov_from_gpr(d.into(), s.into(), IrType::F64)),
            (FReg(s), Reg(d)) => self.emit_u32(enc_fmov_to_gpr(d.into(), s.into(), IrType::F64)),
            (Stack(i), Reg(d)) => self.emit_load_fp(d.into(), layout.spill_disp(i), MemWidth::I64),
            (Stack(i), FReg(d)) => self.emit_load_fp(d.into(), layout.spill_disp(i), MemWidth::F64),
            (Reg(s), Stack(i)) => self.emit_store_fp(layout.spill_disp(i), s.into(), MemWidth::I64),
            (FReg(s), Stack(i)) => {
                self.emit_store_fp(layout.spill_disp(i), s.into(), MemWidth::F64)
            }
            (Immediate(n), Reg(d)) => self.emit_mov_imm64(d.into(), n as u64),
            (_, Immediate(_)) => unreachable!("immediate destination"),
            (Stack(_), Stack(_)) | (Immediate(_), _) => {
                self.transfer(src, Reg(X10 as u8), layout);
                self.transfer(Reg(X10 as u8), dst, layout);
            }
        }
    }

    pub(super) fn emit_edge_copies(&mut self, copies: Vec<CopyOp>, layout: &FnLayout) {
        let scratch = Reg(X9 as u8);
        for op in copies {
            let (src, dst) = match op {
                CopyOp::Move { src, dst } => (src, dst),
                CopyOp::SaveToScratch { src } => (src, scratch),
                CopyOp::RestoreFromScratch { dst } => (scratch, dst),
            };
            self.transfer(src, dst, layout);
        }
    }

    pub(super) fn right_operand(
        &mut self,
        v: ValueId,
        ty: IrType,
        layout: &FnLayout,
    ) -> Result<u32, String> {
        if ty.is_float() {
            self.fpr(v, num::FT1, layout)
        } else {
            self.gpr(v, X10, layout)
        }
    }

    pub(super) fn left_operand(
        &mut self,
        v: ValueId,
        ty: IrType,
        layout: &FnLayout,
    ) -> Result<u32, String> {
        if ty.is_float() {
            self.fpr(v, num::FT0, layout)
        } else {
            self.gpr(v, X9, layout)
        }
    }

    pub(super) fn memory_operand(
        &mut self,
        addr: ValueId,
        offset: i32,
        layout: &FnLayout,
    ) -> Result<(u32, i32), String> {
        if let Some(disp) = layout
            .spilled_slots
            .get(&addr)
            .and_then(|d| d.checked_add(offset))
        {
            return Ok((FP, disp));
        }
        Ok((self.gpr(addr, X9, layout)?, offset))
    }

    pub(super) fn gpr(
        &mut self,
        v: ValueId,
        scratch: u32,
        layout: &FnLayout,
    ) -> Result<u32, String> {
        let src = layout.loc(v)?;
        if let Reg(reg) = src {
            return Ok(reg.into());
        }
        self.transfer(src, Reg(scratch as u8), layout);
        Ok(scratch)
    }

    pub(super) fn fpr(
        &mut self,
        v: ValueId,
        scratch: u32,
        layout: &FnLayout,
    ) -> Result<u32, String> {
        let src = layout.loc(v)?;
        if let FReg(reg) = src {
            return Ok(reg.into());
        }
        self.transfer(src, FReg(scratch as u8), layout);
        Ok(scratch)
    }

    pub(super) fn emit_load_val(
        &mut self,
        rt: u32,
        v: ValueId,
        layout: &FnLayout,
    ) -> Result<(), String> {
        self.transfer(layout.loc(v)?, Reg(rt as u8), layout);
        Ok(())
    }

    pub(super) fn emit_store_val(
        &mut self,
        v: ValueId,
        rt: u32,
        layout: &FnLayout,
    ) -> Result<(), String> {
        self.transfer(Reg(rt as u8), layout.loc(v)?, layout);
        Ok(())
    }

    pub(super) fn emit_result(
        &mut self,
        v: ValueId,
        reg: u32,
        ty: IrType,
        layout: &FnLayout,
    ) -> Result<(), String> {
        let src = if ty.is_float() {
            FReg(reg as u8)
        } else {
            Reg(reg as u8)
        };
        self.transfer(src, layout.loc(v)?, layout);
        Ok(())
    }

    pub(super) fn emit_fp_arg(
        &mut self,
        reg: u32,
        v: ValueId,
        ty: IrType,
        layout: &FnLayout,
    ) -> Result<(), String> {
        match layout.loc(v)? {
            FReg(s) if u32::from(s) == reg => {}
            FReg(s) => self.emit_u32(num::enc_fmov(reg, s.into(), ty)),
            Stack(i) => self.emit_load_fp(
                reg,
                layout.spill_disp(i),
                if ty == IrType::F32 {
                    MemWidth::F32
                } else {
                    MemWidth::F64
                },
            ),
            _ => {
                return Err(format!(
                    "codegen (aarch64): expected float argument v{}",
                    v.0
                ))
            }
        }
        Ok(())
    }

    pub(super) fn emit_fp_result(
        &mut self,
        v: ValueId,
        reg: u32,
        ty: IrType,
        layout: &FnLayout,
    ) -> Result<(), String> {
        if ty == IrType::F64 {
            return self.emit_result(v, reg, ty, layout);
        }
        let dst = layout.output(v, num::FT0)?;
        self.emit_u32(num::enc_fmov(dst, reg, ty));
        self.emit_result(v, dst, ty, layout)
    }
}
