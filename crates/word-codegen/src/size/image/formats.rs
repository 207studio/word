use super::{File, Image, Role};
use crate::pal::PalSchemaV1 as Pal;
use crate::size::{code, RuntimePlan, SpanKind};
use std::collections::BTreeMap;

impl Image {
    pub(super) fn macho(&mut self, f: File<'_>) -> Result<(), String> {
        self.format = "macho";
        self.linked = f.u32(12)? == 2;
        let mut cursor = 32;
        let mut symbols = None;
        let mut indirect = 0;
        let mut stubs = None;
        let mut text_va = 0;
        let mut text_relocs = 0..0;
        let mut linkedit = None;
        let mut signature = None;
        let header = 32 + f.u32(20)?;
        self.add("headers", 0, header, Role::Metadata)?;
        for _ in 0..f.u32(16)? {
            let command = f.u32(cursor)?;
            let len = f.u32(cursor + 4)?;
            if len < 8 || cursor + len > header {
                return Err("bad Mach-O load command".into());
            }
            match command {
                0x19 => {
                    if f.name(cursor + 8, 16)? == "__LINKEDIT" {
                        linkedit = Some((f.u64(cursor + 40)?, f.u64(cursor + 48)?));
                    }
                    for i in 0..f.u32(cursor + 64)? {
                        let h = cursor + 72 + 80 * i;
                        let name = f.name(h, 16)?;
                        let addr = f.u64(h + 32)?;
                        let size = f.u64(h + 40)?;
                        let start = f.u32(h + 48)?;
                        let reloc = f.u32(h + 56)?;
                        let nreloc = f.u32(h + 60)?;
                        if f.u32(h + 64)? & 255 == 1 {
                            self.virtual_bytes += size;
                            continue;
                        }
                        let role = match name {
                            "__text" => {
                                text_va = addr;
                                text_relocs = reloc..reloc + nreloc * 8;
                                Role::Code
                            }
                            "__const" => Role::Data,
                            "__stubs" => {
                                stubs = Some((start, size, f.u32(h + 68)?, f.u32(h + 72)?));
                                Role::External
                            }
                            _ if name.starts_with("__debug") => Role::Metadata,
                            _ => Role::External,
                        };
                        self.add(name, start, size, role)?;
                        self.add(
                            &format!("{name}.relocations"),
                            reloc,
                            nreloc * 8,
                            Role::Metadata,
                        )?;
                    }
                }
                2 => {
                    symbols = Some((
                        f.u32(cursor + 8)?,
                        f.u32(cursor + 12)?,
                        f.u32(cursor + 16)?,
                        f.u32(cursor + 20)?,
                    ))
                }
                0xb => indirect = f.u32(cursor + 56)?,
                0x8000_0028 => self.entry = Some(f.u64(cursor + 8)?),
                0x1d => signature = Some((f.u32(cursor + 8)?, f.u32(cursor + 12)?)),
                _ => {}
            }
            cursor += len;
        }
        let (symtab, count, strings, string_bytes) = symbols.ok_or("missing Mach-O symbols")?;
        if let Some((start, len)) = linkedit {
            let (sig, size) =
                signature.unwrap_or((start.checked_add(len).ok_or("bad linkedit size")?, 0));
            self.add(
                "__LINKEDIT",
                start,
                sig.checked_sub(start)
                    .ok_or("invalid code signature offset")?,
                Role::External,
            )?;
            self.add("code_signature", sig, size, Role::External)?;
        } else {
            self.add("symbols", symtab, count * 16, Role::Metadata)?;
            self.add("strings", strings, string_bytes, Role::Metadata)?;
        }
        let text = self.sections.iter().find(|s| s.role == Role::Code);
        let text_file = text.map_or(0, |s| s.start);
        let text_len = text.map_or(0, |s| s.end - s.start);
        let symbol = |i: usize| {
            if i >= count {
                return Err("out-of-range Mach-O symbol".to_string());
            }
            let name = f.string(strings + f.u32(symtab + i * 16)?)?;
            Ok(name.strip_prefix('_').unwrap_or(name).to_owned())
        };
        let mut stdio = None;
        for i in 0..count {
            let p = symtab + 16 * i;
            let tag = f.slice(p + 4, 1)?[0];
            let value = f.u64(p + 8)?;
            if !self.linked && tag == 1 && value != 0 && symbol(i)? == "word$stdio" {
                if value != word_ir::stdio::STATE_BYTES as usize
                    || f.u16(p + 6)? != 3 << 8
                    || stdio.replace(i).is_some()
                {
                    return Err("invalid stdio common symbol".into());
                }
                self.virtual_bytes += value;
            } else if tag & 0xf == 1 {
                self.imports.insert(symbol(i)?);
            } else if tag & 0xf == 0xf && value >= text_va && value - text_va < text_len {
                self.exports
                    .insert(symbol(i)?, text_file + (value - text_va));
            }
        }
        let mut pages = BTreeMap::new();
        let mut offsets = BTreeMap::new();
        for r in text_relocs.step_by(8) {
            let site = text_file + f.u32(r)?;
            let info = f.u32(r + 4)?;
            let index = info & 0xff_ffff;
            match info >> 28 {
                2 => {
                    self.import_sites.insert(site, symbol(index)?);
                }
                3 => {
                    if info >> 24 != 0x3d
                        || index >= count
                        || pages.insert(site + 4, index).is_some()
                        || f.u32(site)? & 0x9f00_0000 != 0x9000_0000
                    {
                        return Err("invalid Mach-O PAGE21 relocation".into());
                    }
                    if Some(index) == stdio {
                        if f.u32(site)? != 0x9000_0000
                            || f.u32(site + 4)? != 0x9100_0000
                            || !self.stdio_sites.insert(site)
                        {
                            return Err("invalid stdio common relocation".into());
                        }
                        continue;
                    }
                    let section = self.section("__const")?;
                    let address = f.u64(symtab + index * 16 + 8)?;
                    let data = section.start
                        + address
                            .checked_sub(text_len.next_multiple_of(8))
                            .ok_or("invalid constant address")?;
                    self.object_data.insert(site, data);
                }
                4 => {
                    if info >> 24 != 0x4c
                        || offsets.insert(site, index).is_some()
                        || f.u32(site)? & 0xffc0_0000 != 0x9100_0000
                    {
                        return Err("invalid Mach-O PAGEOFF12 relocation".into());
                    }
                }
                _ => return Err("unexpected Mach-O text relocation".into()),
            }
        }
        if pages != offsets {
            return Err("mismatched Mach-O PAGE21/PAGEOFF12 pair".into());
        }
        if let Some((start, len, first, step)) = stubs {
            if step == 0 || len % step != 0 {
                return Err("invalid Mach-O stub size".into());
            }
            for i in 0..len / step {
                self.import_slots.insert(
                    start + i * step,
                    symbol(f.u32(indirect + 4 * (first + i))?)?,
                );
            }
        }
        Ok(())
    }

    pub(super) fn pe(&mut self, f: File<'_>) -> Result<(), String> {
        self.format = "pe";
        let pe = f.u32(60)?;
        let optional = pe + 24;
        if f.slice(pe, 4)? != b"PE\0\0" || f.u16(optional)? != 0x20b {
            return Err("expected PE32+".into());
        }
        let table = optional + f.u16(pe + 20)?;
        self.add("headers", 0, table + 40 * f.u16(pe + 6)?, Role::Metadata)?;
        let mut rdata = None;
        for i in 0..f.u16(pe + 6)? {
            let p = table + i * 40;
            let name = f.name(p, 8)?;
            let mem = f.u32(p + 8)?;
            let addr = f.u32(p + 12)?;
            let size = f.u32(p + 16)?;
            let offset = f.u32(p + 20)?;
            if size == 0 {
                self.virtual_bytes += mem;
                continue;
            }
            if mem > size {
                return Err("truncated PE section".into());
            }
            let bias = addr.checked_sub(offset).ok_or("invalid section RVA")?;
            if name == ".text" {
                self.text_bias = bias;
                self.entry = Some(
                    f.u32(optional + 16)?
                        .checked_sub(bias)
                        .ok_or("bad PE entry")?,
                );
                self.add(name, offset, mem, Role::Code)?;
            } else if name == ".rdata" {
                self.data_bias = bias;
                rdata = Some(offset..offset + mem);
            }
            self.add("padding", offset + mem, size - mem, Role::Padding)?;
        }
        let range = rdata.ok_or("missing PE import data")?;
        let bias = self.data_bias;
        let file = |rva: usize| {
            rva.checked_sub(bias)
                .filter(|n| range.contains(n))
                .ok_or("bad PE data RVA")
        };
        let mut directory = file(f.u32(optional + 120)?)?;
        let mut end = directory + f.u32(optional + 124)?;
        while f.u32(directory + 16)? != 0 {
            let dll_offset = file(f.u32(directory + 12)?)?;
            let dll = f.string(dll_offset)?;
            end = end.max((dll_offset + dll.len() + 1).next_multiple_of(2));
            let mut slot = f.u32(directory + 16)?;
            let mut lookup = file(f.u32(directory)?)?;
            while f.u64(lookup)? != 0 {
                let name = f.string(file(f.u64(lookup)?)? + 2)?;
                let qualified = format!("{dll}!{name}");
                if f.u64(file(slot)?)? != f.u64(lookup)? {
                    return Err("inconsistent IAT".into());
                }
                self.import_slots.insert(slot, qualified.clone());
                self.imports.insert(qualified);
                slot += 8;
                lookup += 8;
            }
            directory += 20;
        }
        self.add(
            ".rdata",
            range.start,
            end.checked_sub(range.start)
                .ok_or("misplaced PE import data")?,
            Role::Metadata,
        )?;
        if f.u32(optional + 112)? != 0 {
            let exports = file(f.u32(optional + 112)?)?;
            let names = file(f.u32(exports + 32)?)?;
            let addresses = file(f.u32(exports + 28)?)?;
            let ordinals = file(f.u32(exports + 36)?)?;
            for i in 0..f.u32(exports + 24)? {
                let name = f.string(file(f.u32(names + i * 4)?)?)?;
                let value = f.u32(addresses + f.u16(ordinals + 2 * i)? * 4)?;
                self.exports.insert(
                    name.to_owned(),
                    value.checked_sub(self.text_bias).ok_or("bad export RVA")?,
                );
            }
            self.add(".rdata", exports, f.u32(optional + 116)?, Role::Metadata)?;
            end = exports + f.u32(optional + 116)?;
        }
        self.add(
            ".rdata",
            end,
            range.end.checked_sub(end).ok_or("truncated PE data")?,
            Role::Data,
        )
    }

    pub(super) fn wasm(&mut self, f: File<'_>, plan: &RuntimePlan) -> Result<(), String> {
        self.format = "wasm";
        self.add("headers", 0, 8, Role::Metadata)?;
        let mut pos = 8;
        let mut exports = BTreeMap::new();
        let mut memory = None;
        let mut pal_global = None;
        let mut data_end = crate::wasm::WASM_RODATA_BASE as usize;
        let mut defined = 0;
        let mut table_size = 0;
        let mut elements = 0;
        let names = [
            "custom",
            "type",
            "import",
            "function",
            "table",
            "memory",
            "global",
            "export",
            "start",
            "element",
            "code",
            "data",
            "data_count",
        ];
        while pos < f.0.len() {
            let start = pos;
            let id = f.0[pos] as usize;
            pos += 1;
            let length = f.uleb(&mut pos)?;
            f.slice(pos, length)?;
            let end = pos + length;
            let name = names.get(id).ok_or("unexpected WASM section")?;
            let role = if id == 10 { Role::Code } else { Role::Metadata };
            self.add(name, start, end - start, role)?;
            let count = f.uleb(&mut pos)?;
            match id {
                2 => {
                    for _ in 0..count {
                        let record = pos;
                        f.wasm_name(&mut pos)?;
                        let name = f.wasm_name(&mut pos)?;
                        if f.uleb(&mut pos)? != 0 {
                            return Err("unexpected WASM import".into());
                        }
                        f.uleb(&mut pos)?;
                        self.wasm_records.push((record..pos, SpanKind::Import));
                        self.imports.insert(name.clone());
                        self.wasm_indices.push(name);
                    }
                }
                3 => defined = count,
                4 => {
                    if count != 1 || f.slice(pos, 2)? != [0x70, 0] {
                        return Err("unexpected WASM function table".into());
                    }
                    pos += 2;
                    table_size = f.uleb(&mut pos)?;
                }
                5 => {
                    memory = Some(start);
                    for _ in 0..count {
                        let record = pos;
                        let flags = f.uleb(&mut pos)?;
                        self.virtual_bytes += f.uleb(&mut pos)? * 65536;
                        if flags & 1 != 0 {
                            f.uleb(&mut pos)?;
                        }
                        self.wasm_records.push((record..pos, SpanKind::Data));
                    }
                }
                6 => {
                    for _ in 0..count {
                        let record = pos;
                        self.wasm_globals.push(record);
                        let page = match f.slice(pos, 3)? {
                            [0x7f, 1, 0x41] | [0x7e, 1, 0x42] => false,
                            [0x7f, 0, 0x41] if pal_global.is_none() => true,
                            _ => return Err("unexpected WASM global initializer".into()),
                        };
                        pos += 3;
                        let value = f.sleb(&mut pos)?;
                        if page {
                            let base =
                                usize::try_from(value).map_err(|_| "invalid WASM PAL base")?;
                            if value % Pal::WORD_BYTES != 0
                                || base
                                    .checked_add(Pal::PAGE_BYTES as usize)
                                    .is_none_or(|end| end > self.virtual_bytes)
                            {
                                return Err("invalid WASM PAL page extent".into());
                            }
                            pal_global = Some((record, base));
                        }
                        if f.uleb(&mut pos)? != 0x0b {
                            return Err("unterminated WASM global".into());
                        }
                        self.wasm_records.push((record..pos, SpanKind::Data));
                    }
                }
                7 => {
                    for _ in 0..count {
                        let name = f.wasm_name(&mut pos)?;
                        let tag = f.uleb(&mut pos)?;
                        let index = f.uleb(&mut pos)?;
                        match tag {
                            0 if name != "memory" && name != Pal::PAGE_GLOBAL => {
                                exports.insert(name, index);
                            }
                            2 if index == 0 && name == "memory" => {
                                self.exports
                                    .insert(name, memory.ok_or("missing exported WASM memory")?);
                            }
                            3 if name == Pal::PAGE_GLOBAL => {
                                let record = *self
                                    .wasm_globals
                                    .get(index)
                                    .ok_or("missing exported WASM global")?;
                                if pal_global.map(|(offset, _)| offset) != Some(record) {
                                    return Err("invalid WASM PAL global index".into());
                                }
                                self.exports.insert(name, record);
                            }
                            _ => return Err("unexpected WASM export".into()),
                        }
                    }
                }
                9 => {
                    for _ in 0..count {
                        let record = pos;
                        if f.slice(pos, 2)? != [0, 0x41] {
                            return Err("unexpected WASM element segment".into());
                        }
                        pos += 2;
                        let base = f.sleb(&mut pos)? as u32;
                        if base as usize != elements || f.uleb(&mut pos)? != 0x0b {
                            return Err("invalid WASM element offset".into());
                        }
                        self.wasm_tables.insert(base, record);
                        let len = f.uleb(&mut pos)?;
                        for _ in 0..len {
                            self.wasm_elements.insert(pos, f.uleb(&mut pos)?);
                        }
                        elements += len;
                        self.wasm_records.push((record..pos, SpanKind::Data));
                    }
                }
                10 => {
                    if count != defined {
                        return Err("WASM body count mismatch".into());
                    }
                    for _ in 0..count {
                        let size = f.uleb(&mut pos)?;
                        self.wasm_bodies.push(pos..pos + size);
                        pos += size;
                    }
                    if pos != end {
                        return Err("invalid WASM code extent".into());
                    }
                }
                11 => {
                    if count != 1 || f.slice(pos, 2)? != [0, 0x41] {
                        return Err("unexpected WASM data segment".into());
                    }
                    pos += 2;
                    let addr = usize::try_from(f.sleb(&mut pos)?)
                        .map_err(|_| "invalid WASM data address")?;
                    if f.uleb(&mut pos)? != 0x0b {
                        return Err("unterminated WASM data offset".into());
                    }
                    let size = f.uleb(&mut pos)?;
                    data_end =
                        data_end.max(addr.checked_add(size).ok_or("invalid WASM data extent")?);
                    self.wasm_data = Some((pos, addr));
                    self.wasm_records.push((pos..pos + size, SpanKind::Data));
                    pos += size;
                }
                _ => {}
            }
            if pos > end || (matches!(id, 2 | 4 | 5 | 6 | 7 | 9 | 10 | 11) && pos != end) {
                return Err("truncated WASM section".into());
            }
            pos = end;
        }
        if elements != table_size {
            return Err("incomplete WASM function table".into());
        }
        if let Some((record, base)) = pal_global {
            if base < data_end || base - data_end >= Pal::WORD_BYTES as usize {
                return Err("invalid WASM PAL page placement".into());
            }
            if self.exports.get(Pal::PAGE_GLOBAL) != Some(&record)
                || !exports.contains_key(Pal::ENTRY)
                || !self.exports.contains_key("memory")
                || !self.imports.is_empty()
            {
                return Err("incomplete WASM PAL exports".into());
            }
        }
        let imports = self.wasm_indices.len();
        let mut spans: Vec<_> = plan.spans.iter().filter(|s| code(s.kind)).collect();
        spans.sort_unstable_by_key(|s| s.start);
        self.wasm_indices
            .extend(spans.iter().map(|s| s.owner.clone()));
        for (name, index) in exports {
            let body = index
                .checked_sub(imports)
                .and_then(|i| self.wasm_bodies.get(i))
                .ok_or("missing exported WASM body")?;
            self.exports.insert(name, body.start);
        }
        Ok(())
    }
}
