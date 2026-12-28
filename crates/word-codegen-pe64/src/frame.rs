use super::*;

const CALLEE_SAVED: &[u8] = &[3, 7, 6, 12, 13, 14, 15];
pub(super) struct StackFrame {
    pub(super) saved: Vec<Reg>,
    pub(super) size: u32,
}

impl StackFrame {
    fn new(saved: Vec<Reg>, locals: u32) -> Result<Self, String> {
        let header = 8 + saved.len() as u32 * 8;
        let size = if locals == 0 && saved.is_empty() {
            0
        } else {
            let total = locals.checked_add(header).ok_or_else(frame_overflow)?;
            align_up_u32(total, 16)? - 8
        };
        if size > i32::MAX as u32 {
            return Err(frame_overflow());
        }
        Ok(Self { saved, size })
    }

    fn local_bytes(&self) -> u32 {
        self.size - self.saved.len() as u32 * 8
    }
}

fn frame_overflow() -> String {
    "codegen (pe64): stack frame overflow".to_string()
}

fn stack_bytes(slots: usize) -> Result<u32, String> {
    u32::try_from(slots)
        .ok()
        .and_then(|count| count.checked_mul(8))
        .ok_or_else(frame_overflow)
}

fn call_slots(inst: &Inst) -> usize {
    match inst {
        Inst::Call { args, sret, .. } | Inst::CallTable { args, sret, .. } => {
            (args.len() + usize::from(sret.is_some())).max(4)
        }
        Inst::ExternCall { args, .. } => args.len().max(4),
        Inst::Intrinsic {
            kind: IntrinsicKind::SyncWait,
            ..
        } => WAIT_COMPARE_SLOT + 1,
        Inst::Intrinsic {
            kind:
                IntrinsicKind::Trap
                | IntrinsicKind::MemMove
                | IntrinsicKind::AtomicLoad
                | IntrinsicKind::AtomicStore
                | IntrinsicKind::AtomicCas
                | IntrinsicKind::AtomicFetchAdd,
            ..
        } => 0,
        Inst::Intrinsic { .. } => 4,
        _ => 0,
    }
}

pub(super) struct FnLayout {
    pub(super) allocation: Allocation,
    pub(super) spill_base: i32,
    slot_disps: Vec<i32>,
    pub(super) sret_disp: Option<i32>,
    pub(super) frame: StackFrame,
}

impl FnLayout {
    pub(super) fn build(func: &IrFunc) -> Result<Self, String> {
        let allocation =
            allocate_with_immediates(func, CALLEE_SAVED, &[], |v| i32::try_from(v).is_ok());
        let call_space = stack_bytes(
            func.blocks
                .iter()
                .flat_map(|bb| &bb.insts)
                .map(call_slots)
                .max()
                .unwrap_or(0),
        )?;
        let mut offset = call_space
            .checked_add(stack_bytes(allocation.spills)?)
            .ok_or_else(frame_overflow)?;
        let sret_disp = if matches!(func.ret_ty, IrRetTy::SRet(_)) {
            let disp = offset as i32;
            offset = offset.checked_add(8).ok_or_else(frame_overflow)?;
            Some(disp)
        } else {
            None
        };

        let mut slot_disps = Vec::with_capacity(func.slots.len());
        for slot in &func.slots {
            let align = slot.align.max(1) as u32;
            if !align.is_power_of_two() {
                return Err(format!("codegen (pe64): invalid slot alignment {align}"));
            }
            offset = align_up_u32(offset, align.min(16))?
                .checked_add(align.saturating_sub(16))
                .ok_or_else(frame_overflow)?;
            slot_disps.push(offset as i32);
            offset = offset
                .checked_add(slot.size.max(1) as u32)
                .ok_or_else(frame_overflow)?;
        }

        let saved = allocation.used_gprs.iter().copied().map(Reg::new).collect();
        Ok(Self {
            allocation,
            spill_base: call_space as i32,
            slot_disps,
            sret_disp,
            frame: StackFrame::new(saved, offset)?,
        })
    }

    pub(super) fn location(&self, v: ValueId) -> Result<Location, String> {
        self.allocation
            .location(v)
            .ok_or_else(|| format!("codegen (pe64): invalid ValueId({})", v.0))
    }

    pub(super) fn output(&self, v: ValueId) -> Result<Reg, String> {
        match self.location(v)? {
            Location::Reg(id) => Ok(Reg::new(id)),
            Location::Stack(_) => Ok(RAX),
            _ => Err(format!(
                "codegen (pe64): invalid result location for v{}",
                v.0
            )),
        }
    }

    pub(super) fn operand(&self, location: Location) -> Operand {
        match location {
            Location::Reg(id) => Operand::Reg(Reg::new(id)),
            Location::Stack(slot) => Operand::Stack(self.spill_disp(slot)),
            Location::Immediate(value) => Operand::Imm(value as i32),
            Location::FReg(_) => unreachable!("empty PE64 FPR pool"),
        }
    }

    pub(super) fn value(&self, val: ValueId) -> Result<Operand, String> {
        self.location(val).map(|loc| self.operand(loc))
    }

    fn spill_disp(&self, slot: usize) -> i32 {
        self.spill_base + slot as i32 * 8
    }

    pub(super) fn incoming_disp(&self, slot: usize) -> Result<i32, String> {
        let arg_offset = stack_bytes(slot)?;
        let disp = (self.frame.size + 8)
            .checked_add(arg_offset)
            .ok_or_else(frame_overflow)?;
        i32::try_from(disp).map_err(|_| frame_overflow())
    }

    pub(super) fn slot_disp(&self, s: word_ir::SlotId) -> Result<i32, String> {
        self.slot_disps
            .get(s.0 as usize)
            .copied()
            .ok_or_else(|| format!("codegen (pe64): invalid SlotId({})", s.0))
    }
}

impl CodegenPe64 {
    pub(super) fn emit_enter(
        &mut self,
        target: CallTarget,
        locals: u32,
        saved: &[Reg],
    ) -> StackFrame {
        self.targets.insert(target, self.code.len());
        let frame = StackFrame::new(saved.to_vec(), locals).expect("fixed runtime frame");
        self.emit_prologue(&frame);
        frame
    }

    pub(super) fn emit_prologue(&mut self, frame: &StackFrame) {
        for &reg in &frame.saved {
            self.emit_push_pop(reg, 0x50);
        }
        if frame.local_bytes() != 0 {
            self.emit_alloc_stack(frame.local_bytes());
        }
    }

    pub(super) fn emit_epilogue(&mut self, frame: &StackFrame) {
        if frame.local_bytes() != 0 {
            self.emit_alu(Alu::Add, RSP, Operand::Imm(frame.local_bytes() as i32));
        }
        for &reg in frame.saved.iter().rev() {
            self.emit_push_pop(reg, 0x58);
        }
        self.emit(&[0xc3]);
    }

    fn emit_alloc_stack(&mut self, bytes: u32) {
        if bytes <= PAGE_SIZE {
            self.emit_alu(Alu::Sub, RSP, Operand::Imm(bytes as i32));
            if bytes == PAGE_SIZE {
                self.emit(&[0x85, 0x04, 0x24]);
            }
            return;
        }
        self.emit(&[0xb8]);
        self.emit_u32(bytes);
        let top = self.code.len();
        self.emit_alu(Alu::Sub, RSP, Operand::Imm(PAGE_SIZE as i32));
        self.emit(&[0x85, 0x04, 0x24]);
        self.emit(&[0x2d]);
        self.emit_u32(PAGE_SIZE);
        self.emit(&[0x3d]);
        self.emit_u32(PAGE_SIZE);
        let back = (top as isize - (self.code.len() + 2) as isize) as i8;
        self.emit(&[0x77, back as u8]);
        self.emit(&[0x48, 0x29, 0xc4, 0x85, 0x04, 0x24]);
    }

    pub(super) fn emit_input(
        &mut self,
        val: ValueId,
        scratch: Reg,
        layout: &FnLayout,
    ) -> Result<Reg, String> {
        Ok(self.input_reg(layout.value(val)?, scratch))
    }

    pub(super) fn emit_load_val(
        &mut self,
        dst: Reg,
        val: ValueId,
        layout: &FnLayout,
    ) -> Result<(), String> {
        self.emit_read(dst, layout.value(val)?);
        Ok(())
    }

    pub(super) fn emit_store_val(
        &mut self,
        val: ValueId,
        src: Reg,
        layout: &FnLayout,
    ) -> Result<(), String> {
        self.emit_write(layout.value(val)?, src);
        Ok(())
    }

    pub(super) fn emit_canonical(&mut self, dst: Reg, src: Reg, ty: IrType) {
        let ty = if ty == IrType::F32 { IrType::U32 } else { ty };
        self.emit_int_cast(Operand::Reg(dst), Operand::Reg(src), ty);
    }
}
