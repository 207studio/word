use super::*;

impl CodegenAArch64 {
    #[inline]
    pub(super) fn emit_u32(&mut self, inst: u32) {
        self.code.extend_from_slice(&inst.to_le_bytes());
    }

    pub(super) fn emit_mov_imm64(&mut self, rd: u32, val: u64) {
        if val == 0 {
            self.emit_u32(enc_movz(rd, 0, 0));
            return;
        }
        if (!val) <= 0xFFFF {
            self.emit_u32(enc_movn(rd, (!val) as u16, 0));
            return;
        }
        let chunks = [
            (val & 0xFFFF) as u16,
            ((val >> 16) & 0xFFFF) as u16,
            ((val >> 32) & 0xFFFF) as u16,
            ((val >> 48) & 0xFFFF) as u16,
        ];
        let zero_cnt = chunks.iter().filter(|&&c| c == 0).count();
        let ones_cnt = chunks.iter().filter(|&&c| c == 0xFFFF).count();

        if ones_cnt > zero_cnt {
            let mut started = false;
            for (hw, &c) in chunks.iter().enumerate() {
                if c != 0xFFFF {
                    if !started {
                        self.emit_u32(enc_movn(rd, !c, hw as u32));
                        started = true;
                    } else {
                        self.emit_u32(enc_movk(rd, c, hw as u32));
                    }
                }
            }
        } else {
            let mut started = false;
            for (hw, &c) in chunks.iter().enumerate() {
                if c != 0 {
                    if !started {
                        self.emit_u32(enc_movz(rd, c, hw as u32));
                        started = true;
                    } else {
                        self.emit_u32(enc_movk(rd, c, hw as u32));
                    }
                }
            }
        }
    }

    pub(super) fn emit_sp_sub(&mut self, bytes: u32) {
        const PAGE_SIZE: u32 = 4096;
        if bytes == 0 {
            return;
        }
        if bytes < PAGE_SIZE {
            self.emit_u32(enc_sub_imm(SP, SP, bytes, false));
        } else if bytes == PAGE_SIZE {
            self.emit_u32(enc_sub_imm(SP, SP, 1, true));
        } else {
            self.emit_mov_imm64(X15, u64::from(bytes / PAGE_SIZE));
            self.emit_u32(enc_sub_imm(SP, SP, 1, true));
            self.emit_u32(enc_str_uimm(XZR, SP, 0));
            self.emit_u32(enc_subs_imm(X15, X15, 1, false));
            self.emit_u32(enc_b_cond(COND_NE, -3));
            let rem = bytes % PAGE_SIZE;
            if rem != 0 {
                self.emit_u32(enc_sub_imm(SP, SP, rem, false));
                self.emit_u32(enc_str_uimm(XZR, SP, 0));
            }
        }
    }

    pub(super) fn emit_sp_add(&mut self, bytes: u32) {
        if bytes == 0 {
            return;
        }
        if bytes <= 4095 {
            self.emit_u32(enc_add_imm(SP, SP, bytes, false));
        } else if (bytes & 0xFFF) == 0 && (bytes >> 12) <= 4095 {
            self.emit_u32(enc_add_imm(SP, SP, bytes >> 12, true));
        } else {
            self.emit_mov_imm64(X15, bytes as u64);
            self.emit_u32(enc_add_ext_uxtx(SP, SP, X15));
        }
    }

    pub(super) fn emit_add_disp(&mut self, dst: u32, base: u32, disp: i32) {
        if disp == 0 {
            if dst != base {
                self.emit_u32(enc_mov_reg(dst, base));
            }
            return;
        }
        if disp > 0 && disp <= 4095 {
            self.emit_u32(enc_add_imm(dst, base, disp as u32, false));
        } else if disp < 0 && -(disp as i64) <= 4095 {
            self.emit_u32(enc_sub_imm(dst, base, (-(disp as i64)) as u32, false));
        } else {
            let tmp = if dst != base { dst } else { X15 };
            if disp > 0 {
                self.emit_mov_imm64(tmp, disp as u64);
                if base == SP {
                    self.emit_u32(enc_add_ext_uxtx(dst, base, tmp));
                } else {
                    self.emit_u32(enc_add_reg(dst, base, tmp));
                }
            } else {
                self.emit_mov_imm64(tmp, (-(disp as i64)) as u64);
                self.emit_u32(enc_sub_reg(dst, base, tmp));
            }
        }
    }

    pub(super) fn emit_load_reg_disp(&mut self, rt: u32, base: u32, disp: i32, width: MemWidth) {
        self.emit_mem(true, rt, base, disp, width);
    }

    pub(super) fn emit_store_reg_disp(&mut self, base: u32, disp: i32, rt: u32, width: MemWidth) {
        self.emit_mem(false, rt, base, disp, width);
    }

    pub(super) fn emit_mem(&mut self, load: bool, rt: u32, base: u32, disp: i32, width: MemWidth) {
        if let Some(inst) = enc_mem(load, width, rt, base, disp) {
            self.emit_u32(inst);
            return;
        }
        self.emit_add_disp(X15, base, disp);
        if let Some(inst) = enc_mem(load, width, rt, X15, 0) {
            self.emit_u32(inst);
        }
    }

    pub(super) fn emit_load_fp(&mut self, rt: u32, disp: i32, width: MemWidth) {
        self.emit_load_reg_disp(rt, FP, disp, width);
    }

    pub(super) fn emit_store_fp(&mut self, disp: i32, rt: u32, width: MemWidth) {
        self.emit_store_reg_disp(FP, disp, rt, width);
    }

    pub(super) fn intern_str_id(
        &mut self,
        str_id: u32,
        module: &IrModule,
    ) -> Result<usize, String> {
        if let Some(&off) = self.string_offsets.get(&str_id) {
            return Ok(off);
        }
        let s = module
            .strings
            .get(str_id as usize)
            .ok_or_else(|| format!("codegen (aarch64): invalid StrId({})", str_id))?;
        let off = self.rodata.len();
        self.rodata.extend_from_slice(s.as_bytes());
        self.rodata.push(0);
        self.string_offsets.insert(str_id, off);
        Ok(off)
    }

    pub(super) fn emit_load_rodata_addr(&mut self, rd: u32, rodata_offset: usize) {
        let pos = self.code.len();
        self.emit_u32(enc_adrp(rd, 0));
        self.emit_u32(enc_add_imm(rd, rd, 0, false));
        self.rodata_relocs.push(Arm64Reloc {
            code_offset: pos,
            rodata_offset,
            reg: rd as u8,
        });
    }

    pub(super) fn emit_load_bss_addr(&mut self, rd: u32) {
        let pos = self.code.len();
        self.emit_u32(enc_adrp(rd, 0));
        self.emit_u32(enc_add_imm(rd, rd, 0, false));
        self.bss_relocs.push((pos, rd));
    }

    pub(super) fn emit_bl_placeholder(&mut self, target: &str) {
        let pos = self.code.len();
        self.emit_u32(enc_bl(0));
        self.call_fixups.push((pos, target.to_string()));
    }

    pub(super) fn emit_b_placeholder(&mut self) -> usize {
        let pos = self.code.len();
        self.emit_u32(enc_b(0));
        pos
    }

    pub(super) fn emit_b_cond_placeholder(&mut self, cond: u32) -> usize {
        let pos = self.code.len();
        self.emit_u32(enc_b_cond(cond, 0));
        pos
    }

    pub(super) fn emit_cbz_placeholder(&mut self, rt: u32) -> usize {
        let pos = self.code.len();
        self.emit_u32(enc_cbz(rt, 0));
        pos
    }

    pub(super) fn emit_cbnz_placeholder(&mut self, rt: u32) -> usize {
        let pos = self.code.len();
        self.emit_u32(enc_cbnz(rt, 0));
        pos
    }

    pub(super) fn patch_b(&mut self, pos: usize, target: usize) -> Result<(), String> {
        let words = (target as isize - pos as isize) / 4;
        if !(-(1 << 25)..(1 << 25)).contains(&words) {
            return Err("codegen (aarch64): branch target out of ±128MB B range".to_string());
        }
        let inst = enc_b(words as i32);
        self.code[pos..pos + 4].copy_from_slice(&inst.to_le_bytes());
        Ok(())
    }

    pub(super) fn patch_b_cond(
        &mut self,
        pos: usize,
        cond: u32,
        target: usize,
    ) -> Result<(), String> {
        let words = (target as isize - pos as isize) / 4;
        if !(-(1 << 18)..(1 << 18)).contains(&words) {
            return Err(
                "codegen (aarch64): conditional branch target out of ±1MB range".to_string(),
            );
        }
        let inst = enc_b_cond(cond, words as i32);
        self.code[pos..pos + 4].copy_from_slice(&inst.to_le_bytes());
        Ok(())
    }

    pub(super) fn patch_cbz(&mut self, pos: usize, rt: u32, target: usize) -> Result<(), String> {
        let words = (target as isize - pos as isize) / 4;
        if !(-(1 << 18)..(1 << 18)).contains(&words) {
            return Err("codegen (aarch64): CBZ target out of ±1MB range".to_string());
        }
        let inst = enc_cbz(rt, words as i32);
        self.code[pos..pos + 4].copy_from_slice(&inst.to_le_bytes());
        Ok(())
    }

    pub(super) fn patch_cbnz(&mut self, pos: usize, rt: u32, target: usize) -> Result<(), String> {
        let words = (target as isize - pos as isize) / 4;
        if !(-(1 << 18)..(1 << 18)).contains(&words) {
            return Err("codegen (aarch64): CBNZ target out of ±1MB range".to_string());
        }
        let inst = enc_cbnz(rt, words as i32);
        self.code[pos..pos + 4].copy_from_slice(&inst.to_le_bytes());
        Ok(())
    }

    pub(super) fn patch_calls(&mut self) -> Result<(), String> {
        for (pos, target) in &self.call_fixups {
            let target_off = *self
                .fn_offsets
                .get(target)
                .ok_or_else(|| format!("codegen (aarch64): unresolved function '{}'", target))?;
            let words = (target_off as isize - *pos as isize) / 4;
            if !(-(1 << 25)..(1 << 25)).contains(&words) {
                return Err(format!(
                    "codegen (aarch64): call to '{}' out of ±128MB BL range",
                    target
                ));
            }
            let inst = enc_bl(words as i32);
            self.code[*pos..*pos + 4].copy_from_slice(&inst.to_le_bytes());
        }
        Ok(())
    }

    fn patch_adrp_pair(
        &mut self,
        code_offset: usize,
        reg: u32,
        pc_vaddr: u64,
        target_vaddr: u64,
    ) -> Result<(), String> {
        let pc_page = pc_vaddr & !0xFFF;
        let target_page = target_vaddr & !0xFFF;
        let delta_pages = (target_page as i64 - pc_page as i64) >> 12;
        if !(-(1 << 20)..(1 << 20)).contains(&delta_pages) {
            return Err("codegen (aarch64): ADRP target exceeds ±4GB range".to_string());
        }
        let page_off = (target_vaddr & 0xFFF) as u32;
        let adrp = enc_adrp(reg, delta_pages as i32);
        let add = enc_add_imm(reg, reg, page_off, false);
        self.code[code_offset..code_offset + 4].copy_from_slice(&adrp.to_le_bytes());
        self.code[code_offset + 4..code_offset + 8].copy_from_slice(&add.to_le_bytes());
        Ok(())
    }

    pub(super) fn patch_rodata_adrp_elf(
        &mut self,
        code_vaddr: u64,
        code_len: usize,
    ) -> Result<(), String> {
        let relocs = self.rodata_relocs.clone();
        for r in relocs {
            let pc_vaddr = code_vaddr + r.code_offset as u64;
            let target_vaddr = code_vaddr + code_len as u64 + r.rodata_offset as u64;
            self.patch_adrp_pair(r.code_offset, r.reg as u32, pc_vaddr, target_vaddr)?;
        }
        Ok(())
    }

    pub(super) fn patch_bss_adrp_elf(
        &mut self,
        code_vaddr: u64,
        bss_vaddr: u64,
    ) -> Result<(), String> {
        let relocs = self.bss_relocs.clone();
        for (pos, reg) in relocs {
            let pc_vaddr = code_vaddr + pos as u64;
            self.patch_adrp_pair(pos, reg, pc_vaddr, bss_vaddr)?;
        }
        Ok(())
    }
}
