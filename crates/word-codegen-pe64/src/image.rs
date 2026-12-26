use super::*;

const DOS_HEADER_SIZE: u32 = 0x40;
const PE_OPT_HEADER_SIZE: u16 = 0x00F0;
const FILE_ALIGNMENT: u32 = 0x0200;
const SECTION_ALIGNMENT: u32 = 0x1000;
pub(super) const SIZE_OF_HEADERS: u32 = 0x0200;
const TEXT_RVA: u32 = 0x1000;
const IMAGE_BASE: u64 = 0x0000_0001_4000_0000;

const IMAGE_FILE_MACHINE_AMD64: u16 = 0x8664;
const IMAGE_FILE_CHARACTERISTICS: u16 = 0x0022;
const IMAGE_NT_OPTIONAL_HDR64_MAGIC: u16 = 0x020B;
const IMAGE_SUBSYSTEM_WINDOWS_CUI: u16 = 3;
const IMAGE_DLLCHARACTERISTICS_WX_ASLR: u16 = 0x8160;

const SCN_TEXT: u32 = 0x6000_0020;
const SCN_RDATA: u32 = 0x4000_0040;
const SCN_BSS: u32 = 0xC000_0080;
const EXPORT_MODULE_NAME: &str = "word.exe";

impl CodegenPe64 {
    pub(super) fn assemble_pe32_plus(
        &mut self,
        imports: &[DllImports],
        exports: &BTreeMap<String, usize>,
        plan: Option<RuntimePlan>,
    ) -> Result<Vec<u8>, String> {
        let text_vsize = u32::try_from(self.code.len())
            .map_err(|_| "codegen (pe64): .text section exceeds u32::MAX".to_string())?;
        let text_raw_size = align_up_u32(text_vsize.max(1), FILE_ALIGNMENT)?;
        let text_raw_ptr = SIZE_OF_HEADERS;

        let text_vsize_aligned = align_up_u32(text_vsize.max(1), SECTION_ALIGNMENT)?;
        let rdata_rva = TEXT_RVA
            .checked_add(text_vsize_aligned)
            .ok_or_else(|| "codegen (pe64): .rdata RVA overflow".to_string())?;

        let thunk_count: usize = imports.iter().map(|d| d.names.len() + 1).sum();
        let iat_size = u32::try_from(thunk_count * 8)
            .map_err(|_| "codegen (pe64): IAT size exceeds u32::MAX".to_string())?;
        let import_dir_off = iat_size
            .checked_mul(2)
            .ok_or_else(|| "codegen (pe64): Import Directory offset overflow".to_string())?;
        let import_dir_size = u32::try_from((imports.len() + 1) * 20)
            .map_err(|_| "codegen (pe64): Import Directory size overflow".to_string())?;
        let fixed_rdata_len = import_dir_off
            .checked_add(import_dir_size)
            .ok_or_else(|| "codegen (pe64): .rdata header overflow".to_string())?;

        let mut rdata_buf = vec![0u8; fixed_rdata_len as usize];
        let mut iat_slot_rvas: BTreeMap<(&'static str, &str), u32> = BTreeMap::new();
        let rva_at = |off: usize| {
            u32::try_from(off)
                .ok()
                .and_then(|o| rdata_rva.checked_add(o))
                .ok_or_else(|| "codegen (pe64): .rdata RVA overflow".to_string())
        };

        let mut thunk_base = 0usize;
        for (d, dll) in imports.iter().enumerate() {
            for (i, sym) in dll.names.iter().enumerate() {
                let hn_rva = rva_at(rdata_buf.len())?;
                rdata_buf.extend_from_slice(&0u16.to_le_bytes());
                rdata_buf.extend_from_slice(sym.as_bytes());
                rdata_buf.push(0);
                if rdata_buf.len() % 2 != 0 {
                    rdata_buf.push(0);
                }

                let slot_off = thunk_base + i * 8;
                let thunk_val = (hn_rva as u64).to_le_bytes();
                rdata_buf[slot_off..slot_off + 8].copy_from_slice(&thunk_val);
                let ilt_slot = iat_size as usize + slot_off;
                rdata_buf[ilt_slot..ilt_slot + 8].copy_from_slice(&thunk_val);
                iat_slot_rvas.insert((dll.dll, sym.as_str()), rva_at(slot_off)?);
            }

            let dll_name_rva = rva_at(rdata_buf.len())?;
            rdata_buf.extend_from_slice(dll.dll.as_bytes());
            rdata_buf.push(0);
            if rdata_buf.len() % 2 != 0 {
                rdata_buf.push(0);
            }

            let id = import_dir_off as usize + d * 20;
            let ilt_rva = rva_at(iat_size as usize + thunk_base)?;
            let iat_rva = rva_at(thunk_base)?;
            rdata_buf[id..id + 4].copy_from_slice(&ilt_rva.to_le_bytes());
            rdata_buf[id + 12..id + 16].copy_from_slice(&dll_name_rva.to_le_bytes());
            rdata_buf[id + 16..id + 20].copy_from_slice(&iat_rva.to_le_bytes());
            thunk_base += (dll.names.len() + 1) * 8;
        }
        let iat_rva = rdata_rva;

        let imports_end = rdata_buf.len();
        let export_dir = if exports.is_empty() {
            (0, 0)
        } else {
            while rdata_buf.len() % 4 != 0 {
                rdata_buf.push(0);
            }
            let dir_off = rdata_buf.len();
            let count = exports.len();
            if count > usize::from(u16::MAX) {
                return Err("codegen (pe64): too many exports".to_string());
            }
            let eat_off = dir_off + 40;
            let names_off = eat_off + count * 4;
            let ords_off = names_off + count * 4;
            let strings_off = ords_off + count * 2;
            rdata_buf.resize(strings_off, 0);
            let module_name_rva = rva_at(rdata_buf.len())?;
            rdata_buf.extend_from_slice(EXPORT_MODULE_NAME.as_bytes());
            rdata_buf.push(0);
            for (i, (name, &code_off)) in exports.iter().enumerate() {
                let name_rva = rva_at(rdata_buf.len())?;
                rdata_buf.extend_from_slice(name.as_bytes());
                rdata_buf.push(0);
                let code_rva = u32::try_from(code_off)
                    .ok()
                    .and_then(|o| TEXT_RVA.checked_add(o))
                    .ok_or_else(|| "codegen (pe64): export RVA overflow".to_string())?;
                let eat = eat_off + i * 4;
                rdata_buf[eat..eat + 4].copy_from_slice(&code_rva.to_le_bytes());
                let np = names_off + i * 4;
                rdata_buf[np..np + 4].copy_from_slice(&name_rva.to_le_bytes());
                let ord = ords_off + i * 2;
                rdata_buf[ord..ord + 2].copy_from_slice(&(i as u16).to_le_bytes());
            }
            let fields = [
                (12, module_name_rva),
                (16, 1),
                (20, count as u32),
                (24, count as u32),
                (28, rva_at(eat_off)?),
                (32, rva_at(names_off)?),
                (36, rva_at(ords_off)?),
            ];
            for (field, value) in fields {
                let at = dir_off + field;
                rdata_buf[at..at + 4].copy_from_slice(&value.to_le_bytes());
            }
            let size = u32::try_from(rdata_buf.len() - dir_off)
                .map_err(|_| "codegen (pe64): export directory too large".to_string())?;
            (rva_at(dir_off)?, size)
        };

        let rodata_base_off = u32::try_from(rdata_buf.len())
            .map_err(|_| "codegen (pe64): .rdata exceeds u32::MAX".to_string())?;
        rdata_buf.extend_from_slice(&self.rodata);

        let rdata_vsize = u32::try_from(rdata_buf.len())
            .map_err(|_| "codegen (pe64): .rdata exceeds u32::MAX".to_string())?;
        let rdata_raw_size = align_up_u32(rdata_vsize.max(1), FILE_ALIGNMENT)?;
        let rdata_raw_ptr = text_raw_ptr
            .checked_add(text_raw_size)
            .ok_or_else(|| "codegen (pe64): .rdata raw offset overflow".to_string())?;

        let rdata_vsize_aligned = align_up_u32(rdata_vsize.max(1), SECTION_ALIGNMENT)?;
        let bss_rva = rdata_rva
            .checked_add(rdata_vsize_aligned)
            .ok_or_else(|| "codegen (pe64): .bss RVA overflow".to_string())?;

        let has_bss = self.bss_size > 0;
        let num_sections: u16 = if has_bss { 3 } else { 2 };
        let size_of_image = if has_bss {
            let bss_aligned = align_up_u32(self.bss_size, SECTION_ALIGNMENT)?;
            bss_rva
                .checked_add(bss_aligned)
                .ok_or_else(|| "codegen (pe64): SizeOfImage overflow".to_string())?
        } else {
            bss_rva
        };

        for (patch_pos, dll, sym) in &self.iat_fixups {
            let patch_pos = *patch_pos;
            let target_rva = *iat_slot_rvas
                .get(&(*dll, sym.as_str()))
                .ok_or_else(|| format!("codegen (pe64): unresolved IAT symbol '{}'", sym))?;
            let next_rip = (TEXT_RVA as i64) + (patch_pos as i64) + 4;
            let disp = i32::try_from((target_rva as i64) - next_rip).map_err(|_| {
                "codegen (pe64): IAT RIP-relative displacement overflow".to_string()
            })?;
            self.code[patch_pos..patch_pos + 4].copy_from_slice(&disp.to_le_bytes());
        }

        for &(patch_pos, str_off) in &self.str_fixups {
            let target_rva = (rdata_rva as i64) + (rodata_base_off as i64) + (str_off as i64);
            let next_rip = (TEXT_RVA as i64) + (patch_pos as i64) + 4;
            let disp = i32::try_from(target_rva - next_rip).map_err(|_| {
                "codegen (pe64): rodata RIP-relative displacement overflow".to_string()
            })?;
            self.code[patch_pos..patch_pos + 4].copy_from_slice(&disp.to_le_bytes());
        }

        for &(patch_pos, bss_off) in &self.bss_fixups {
            let target_rva = (bss_rva as i64) + (bss_off as i64);
            let next_rip = (TEXT_RVA as i64) + (patch_pos as i64) + 4;
            let disp = i32::try_from(target_rva - next_rip).map_err(|_| {
                "codegen (pe64): .bss RIP-relative displacement overflow".to_string()
            })?;
            self.code[patch_pos..patch_pos + 4].copy_from_slice(&disp.to_le_bytes());
        }

        let total_file_size = rdata_raw_ptr
            .checked_add(rdata_raw_size)
            .ok_or_else(|| "codegen (pe64): total file size overflow".to_string())?;
        let mut out = Vec::with_capacity(total_file_size as usize);

        let mut dos = [0u8; DOS_HEADER_SIZE as usize];
        dos[0] = b'M';
        dos[1] = b'Z';
        dos[0x3C..0x40].copy_from_slice(&DOS_HEADER_SIZE.to_le_bytes());
        out.extend_from_slice(&dos);

        out.extend_from_slice(b"PE\0\0");

        out.extend_from_slice(&IMAGE_FILE_MACHINE_AMD64.to_le_bytes());
        out.extend_from_slice(&num_sections.to_le_bytes());
        out.extend_from_slice(&0u32.to_le_bytes());
        out.extend_from_slice(&0u32.to_le_bytes());
        out.extend_from_slice(&0u32.to_le_bytes());
        out.extend_from_slice(&PE_OPT_HEADER_SIZE.to_le_bytes());
        out.extend_from_slice(&IMAGE_FILE_CHARACTERISTICS.to_le_bytes());

        out.extend_from_slice(&IMAGE_NT_OPTIONAL_HDR64_MAGIC.to_le_bytes());
        out.push(2);
        out.push(0);
        out.extend_from_slice(&text_raw_size.to_le_bytes());
        out.extend_from_slice(&rdata_raw_size.to_le_bytes());
        out.extend_from_slice(&self.bss_size.to_le_bytes());
        out.extend_from_slice(&TEXT_RVA.to_le_bytes());
        out.extend_from_slice(&TEXT_RVA.to_le_bytes());

        out.extend_from_slice(&IMAGE_BASE.to_le_bytes());
        out.extend_from_slice(&SECTION_ALIGNMENT.to_le_bytes());
        out.extend_from_slice(&FILE_ALIGNMENT.to_le_bytes());
        out.extend_from_slice(&6u16.to_le_bytes());
        out.extend_from_slice(&0u16.to_le_bytes());
        out.extend_from_slice(&2u16.to_le_bytes());
        out.extend_from_slice(&0u16.to_le_bytes());
        out.extend_from_slice(&6u16.to_le_bytes());
        out.extend_from_slice(&0u16.to_le_bytes());
        out.extend_from_slice(&0u32.to_le_bytes());
        out.extend_from_slice(&size_of_image.to_le_bytes());
        out.extend_from_slice(&SIZE_OF_HEADERS.to_le_bytes());
        out.extend_from_slice(&0u32.to_le_bytes());
        out.extend_from_slice(&IMAGE_SUBSYSTEM_WINDOWS_CUI.to_le_bytes());
        out.extend_from_slice(&IMAGE_DLLCHARACTERISTICS_WX_ASLR.to_le_bytes());
        out.extend_from_slice(&0x0010_0000u64.to_le_bytes());
        out.extend_from_slice(&0x0000_1000u64.to_le_bytes());
        out.extend_from_slice(&0x0010_0000u64.to_le_bytes());
        out.extend_from_slice(&0x0000_1000u64.to_le_bytes());
        out.extend_from_slice(&0u32.to_le_bytes());
        out.extend_from_slice(&16u32.to_le_bytes());

        let import_dir_rva = rdata_rva
            .checked_add(import_dir_off)
            .ok_or_else(|| "codegen (pe64): Import Directory RVA overflow".to_string())?;
        for idx in 0..16u32 {
            match idx {
                0 => {
                    out.extend_from_slice(&export_dir.0.to_le_bytes());
                    out.extend_from_slice(&export_dir.1.to_le_bytes());
                }
                1 => {
                    out.extend_from_slice(&import_dir_rva.to_le_bytes());
                    out.extend_from_slice(&import_dir_size.to_le_bytes());
                }
                12 => {
                    out.extend_from_slice(&iat_rva.to_le_bytes());
                    out.extend_from_slice(&iat_size.to_le_bytes());
                }
                _ => {
                    out.extend_from_slice(&0u32.to_le_bytes());
                    out.extend_from_slice(&0u32.to_le_bytes());
                }
            }
        }

        emit_section_header(
            &mut out,
            *b".text\0\0\0",
            text_vsize,
            TEXT_RVA,
            text_raw_size,
            text_raw_ptr,
            SCN_TEXT,
        );
        emit_section_header(
            &mut out,
            *b".rdata\0\0",
            rdata_vsize,
            rdata_rva,
            rdata_raw_size,
            rdata_raw_ptr,
            SCN_RDATA,
        );
        if has_bss {
            emit_section_header(
                &mut out,
                *b".bss\0\0\0\0",
                self.bss_size,
                bss_rva,
                0,
                0,
                SCN_BSS,
            );
        }

        debug_assert!(out.len() <= SIZE_OF_HEADERS as usize);
        let headers_end = out.len();
        out.resize(SIZE_OF_HEADERS as usize, 0);

        out.extend_from_slice(&self.code);
        out.resize((text_raw_ptr + text_raw_size) as usize, 0);

        out.extend_from_slice(&rdata_buf);
        out.resize((rdata_raw_ptr + rdata_raw_size) as usize, 0);

        if let Some(mut plan) = plan {
            for dll in imports {
                for name in &dll.names {
                    plan.imports.insert(format!("{}!{name}", dll.dll));
                }
            }
            plan.exports.extend(exports.keys().cloned());
            let text = text_raw_ptr as usize;
            let rdata = rdata_raw_ptr as usize;
            let data = rdata + rodata_base_off as usize;
            plan.span(
                ".rdata",
                rdata,
                rdata + imports_end,
                "$imports",
                SpanKind::Import,
            );
            if !exports.is_empty() {
                plan.span(
                    ".rdata",
                    data - export_dir.1 as usize,
                    data,
                    "$exports",
                    SpanKind::Metadata,
                );
            }
            for (i, &off) in self.str_offsets.iter().enumerate() {
                let end = self
                    .str_offsets
                    .get(i + 1)
                    .copied()
                    .unwrap_or(self.rodata.len());
                plan.span(
                    ".rdata",
                    data + off,
                    data + end,
                    &format!("$str.{off}"),
                    SpanKind::Data,
                );
            }
            for (name, start, end) in [
                ("$headers.pad", headers_end, text),
                ("$text.pad", text + self.code.len(), rdata),
                (
                    "$imports.pad",
                    rdata + imports_end,
                    data - export_dir.1 as usize,
                ),
                ("$rdata.pad", rdata + rdata_buf.len(), out.len()),
            ] {
                if start < end {
                    plan.span("padding", start, end, name, SpanKind::Padding);
                }
            }
            live::publish(plan);
        }
        Ok(out)
    }
}

fn emit_section_header(
    out: &mut Vec<u8>,
    name: [u8; 8],
    virtual_size: u32,
    virtual_address: u32,
    size_of_raw_data: u32,
    pointer_to_raw_data: u32,
    characteristics: u32,
) {
    out.extend_from_slice(&name);
    out.extend_from_slice(&virtual_size.to_le_bytes());
    out.extend_from_slice(&virtual_address.to_le_bytes());
    out.extend_from_slice(&size_of_raw_data.to_le_bytes());
    out.extend_from_slice(&pointer_to_raw_data.to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes());
    out.extend_from_slice(&0u16.to_le_bytes());
    out.extend_from_slice(&0u16.to_le_bytes());
    out.extend_from_slice(&characteristics.to_le_bytes());
}
