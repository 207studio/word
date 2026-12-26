use super::*;
use word_ir::simd::{Element, Kernel, Plan, Reduction};
use word_ir::IrBinOp::*;

fn compare_into(element: Element, op: IrBinOp, input: u32, out: u32) -> u32 {
    let size = element.shift() << 22;
    let code = match (element, op) {
        (_, FEq | FNe) => 0x4e60_e400,
        (_, FLt | FGt) => 0x6ee0_e400,
        (_, FLe | FGe) => 0x6e60_e400,
        (_, Eq | Ne) => 0x6e20_8c00 | size,
        (Element::Byte, Lt | Gt) => 0x6e20_3400,
        (Element::Byte, Le | Ge) => 0x6e20_3c00,
        (_, Lt | Gt) => 0x4e20_3400 | size,
        (_, Le | Ge) => 0x4e20_3c00 | size,
        _ => unreachable!(),
    };
    let operands = if matches!(op, Lt | Le | FLt | FLe) {
        (input << 16) | (1 << 5)
    } else {
        (input << 5) | (1 << 16)
    };
    code | operands | out
}

fn transform(element: Element, op: IrBinOp) -> u32 {
    match op {
        WrappingAdd => 0x4e21_8400 | (element.shift() << 22),
        WrappingSub => 0x6e21_8400 | (element.shift() << 22),
        BitAnd => 0x4e21_1c00,
        BitOr => 0x4ea1_1c00,
        BitXor => 0x6e21_1c00,
        FAdd => 0x4e61_d400,
        FSub => 0x4ee1_d400,
        FMul => 0x6e61_dc00,
        FDiv => 0x6e61_fc00,
        _ => unreachable!(),
    }
}

impl CodegenAArch64 {
    fn count_i32_groups(&mut self, op: IrBinOp) -> Result<(), String> {
        self.emit_mov_imm64(X14, u32::MAX as u64);
        self.emit_u32(enc_cmp_reg(X10, X14));
        let wide = self.emit_b_cond_placeholder(COND_HI);
        self.emit_u32(enc_lsr_imm(X15, X10, 4));
        self.emit_u32(enc_cmp_imm(X15, 0));
        let short = self.emit_b_cond_placeholder(COND_EQ);
        self.emit_u32(enc_add_reg(X9, X9, X15) | (4 << 10));
        self.emit_u32(0x9240_0d4a);
        for reg in 5..=7 {
            self.emit_u32(0x6f00_e400 | reg);
        }
        let start = self.code.len();
        self.emit_u32(0x4cdf_2970);
        for input in 16..20 {
            self.emit_u32(compare_into(Element::Int, op, input, input));
            if op == Ne {
                self.emit_u32(0x6e20_5800 | (input << 5) | input);
            }
        }
        for lane in 0..4 {
            let sum = 4 + lane;
            self.emit_u32(0x6ea0_8400 | ((16 + lane) << 16) | (sum << 5) | sum);
        }
        self.emit_u32(0xf100_05ef);
        let back = self.emit_b_cond_placeholder(COND_NE);
        self.patch_b_cond(back, COND_NE, start)?;
        self.emit_u32(0x4ea5_8484);
        self.emit_u32(0x4ea7_84c6);
        self.emit_u32(0x4ea6_8484);
        self.emit_u32(0x4eb1_b884);
        self.emit_u32(0x1e26_008e);
        self.emit_u32(enc_add_reg(X13, X13, X14));
        self.emit_u32(0x6f00_e404);
        self.patch_b_cond(wide, COND_HI, self.code.len())?;
        self.patch_b_cond(short, COND_EQ, self.code.len())
    }

    fn vector_step(&mut self, plan: Plan) {
        self.emit_u32(0x3cc1_0560);
        let kind = match plan.kernel {
            Kernel::Map { transform: op, .. } => {
                if let Some((op, _)) = op {
                    self.emit_u32(transform(plan.element, op));
                }
                self.emit_u32(0x3c81_0580);
                return;
            }
            Kernel::Reduce { kind, .. } => kind,
        };
        if let Reduction::Count(p) | Reduction::Filter(p) = kind {
            self.emit_u32(compare_into(plan.element, p.op, 0, 2));
            if matches!(p.op, Ne | FNe) {
                self.emit_u32(0x6e20_5842);
            }
            if matches!(kind, Reduction::Filter(_)) {
                self.emit_u32(0x4e22_1c00);
            }
        }
        let count = matches!(kind, Reduction::Count(_));
        match plan.element {
            Element::Byte => {
                if count {
                    self.emit_u32(0x6e20_b840);
                }
                self.emit_u32(0x6e30_3803);
                self.emit_u32(0x5ee3_8484);
            }
            Element::Int => self.emit_u32(if count { 0x4ea0_6844 } else { 0x4ea0_6804 }),
            Element::Long | Element::Double if count => self.emit_u32(0x6ee2_8484),
            Element::Long => self.emit_u32(0x4ee0_8484),
            Element::Double => {
                self.emit_u32(0x1e60_2884);
                self.emit_u32(0x5e18_0403);
                self.emit_u32(0x1e63_2884);
            }
        }
    }

    pub(super) fn emit_simd(&mut self, layout: &FnLayout, plan: Plan) -> Result<(), String> {
        let mut exits = Vec::new();
        let mut reject = |cg: &mut Self, cc| exits.push((cg.emit_b_cond_placeholder(cc), cc));
        let lanes = plan.element.lanes();
        let shift = plan.element.shift();
        self.emit_load_val(X9, plan.index, layout)?;
        self.emit_load_val(X13, plan.limit, layout)?;
        self.emit_u32(enc_cmp_imm(X9, 0));
        reject(self, COND_MI);
        self.emit_mov_imm64(X14, plan.max_limit() as u64);
        self.emit_u32(enc_cmp_reg(X13, X14));
        reject(self, COND_HI);
        self.emit_u32(enc_sub_reg(X10, X13, X9));
        self.emit_u32(enc_cmp_imm(X10, lanes));
        reject(self, COND_LT);
        let mut pointer = |cg: &mut Self, reg, v| -> Result<(), String> {
            cg.emit_load_val(reg, v, layout)?;
            cg.emit_u32(enc_cmp_imm(reg, 0));
            reject(cg, COND_MI);
            cg.emit_u32(0xab00_001f | (X13 << 16) | (shift << 10) | (reg << 5));
            reject(cg, COND_VS);
            cg.emit_u32(enc_add_reg(reg, reg, X9) | (shift << 10));
            Ok(())
        };
        pointer(self, X11, plan.source)?;
        match plan.kernel {
            Kernel::Map { output, .. } => {
                if output == plan.source {
                    self.emit_u32(enc_mov_reg(X12, X11));
                } else {
                    pointer(self, X12, output)?;
                    self.emit_u32(enc_sub_reg(X14, X12, X11));
                    self.emit_u32(enc_sub_imm(X14, X14, 1, false));
                    self.emit_u32(enc_cmp_imm(X14, 15));
                    reject(self, COND_CC);
                }
            }
            Kernel::Reduce { acc, .. } => {
                self.emit_load_val(X13, acc, layout)?;
                if plan.checked {
                    self.emit_u32(enc_cmp_reg(X13, X14));
                    reject(self, COND_HI);
                }
                self.emit_u32(if plan.ordered() {
                    enc_fmov_from_gpr(4, X13, IrType::F64)
                } else {
                    0x6f00_e404
                });
            }
        }
        if let Some(v) = plan.splat() {
            self.emit_load_val(X14, v, layout)?;
            self.emit_u32(0x4e00_0dc1 | (1 << (16 + shift)));
        }
        let mut reduced = None;
        if let (
            Element::Int,
            Kernel::Reduce {
                kind: Reduction::Count(p),
                ..
            },
        ) = (plan.element, plan.kernel)
        {
            self.count_i32_groups(p.op)?;
            self.emit_u32(enc_cmp_imm(X10, lanes));
            reduced = Some(self.emit_b_cond_placeholder(COND_LT));
        }
        let start = self.code.len();
        self.vector_step(plan);
        self.emit_u32(enc_add_imm(X9, X9, lanes, false));
        self.emit_u32(enc_sub_imm(X10, X10, lanes, false));
        self.emit_u32(enc_cmp_imm(X10, lanes));
        let back = self.emit_b_cond_placeholder(COND_GE);
        self.patch_b_cond(back, COND_GE, start)?;
        if let Some(pos) = reduced {
            self.patch_b_cond(pos, COND_LT, self.code.len())?;
        }
        if let Kernel::Reduce { acc, kind } = plan.kernel {
            if !plan.ordered() && plan.element != Element::Byte {
                self.emit_u32(0x5ef1_b884);
            }
            self.emit_u32(enc_fmov_to_gpr(X14, 4, IrType::F64));
            if !plan.ordered() {
                let combine = if plan.element == Element::Int && matches!(kind, Reduction::Count(_))
                {
                    enc_sub_reg
                } else {
                    enc_add_reg
                };
                self.emit_u32(combine(X14, X13, X14));
            }
            self.emit_store_val(acc, X14, layout)?;
        }
        self.emit_store_val(plan.index, X9, layout)?;
        for (pos, cc) in exits {
            self.patch_b_cond(pos, cc, self.code.len())?;
        }
        Ok(())
    }
}

#[cfg(all(test, target_os = "macos", target_arch = "aarch64"))]
mod tests;
