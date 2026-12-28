mod formats;
use super::{code, ByteSpan, RuntimePlan, SpanKind};
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub(super) enum Role {
    Code,
    Data,
    Metadata,
    Padding,
    External,
}

impl Role {
    pub fn name(self) -> &'static str {
        match self {
            Self::Code => "code",
            Self::Data => "data",
            Self::Metadata => "metadata",
            Self::Padding => "padding",
            Self::External => "external",
        }
    }
}

pub(super) struct Section {
    pub name: String,
    pub start: usize,
    pub end: usize,
    pub role: Role,
}

#[derive(Default)]
pub(super) struct Image {
    pub format: &'static str,
    pub sections: Vec<Section>,
    pub virtual_bytes: usize,
    pub entry: Option<usize>,
    pub arm: bool,
    pub imports: BTreeSet<String>,
    pub exports: BTreeMap<String, usize>,
    pub import_sites: BTreeMap<usize, String>,
    pub import_slots: BTreeMap<usize, String>,
    pub wasm_indices: Vec<String>,
    pub wasm_bodies: Vec<Range<usize>>,
    pub wasm_globals: Vec<usize>,
    pub wasm_tables: BTreeMap<u32, usize>,
    pub wasm_elements: BTreeMap<usize, usize>,
    pub wasm_data: Option<(usize, usize)>,
    wasm_records: Vec<(Range<usize>, SpanKind)>,
    pub object_data: BTreeMap<usize, usize>,
    stdio_sites: BTreeSet<usize>,
    pub text_bias: usize,
    pub data_bias: usize,
    pub linked: bool,
}

#[derive(Clone, Copy)]
pub(super) struct File<'a>(pub &'a [u8]);

impl<'a> File<'a> {
    pub fn slice(self, offset: usize, len: usize) -> Result<&'a [u8], String> {
        self.0
            .get(offset..offset.saturating_add(len))
            .ok_or_else(|| format!("truncated artifact at {offset}"))
    }

    fn int<const N: usize>(self, offset: usize) -> Result<[u8; N], String> {
        self.slice(offset, N)?
            .try_into()
            .map_err(|_| "bad integer width".into())
    }

    fn u16(self, at: usize) -> Result<usize, String> {
        Ok(u16::from_le_bytes(self.int(at)?) as usize)
    }

    pub fn u32(self, at: usize) -> Result<usize, String> {
        Ok(u32::from_le_bytes(self.int(at)?) as usize)
    }

    fn u64(self, at: usize) -> Result<usize, String> {
        usize::try_from(u64::from_le_bytes(self.int(at)?))
            .map_err(|_| "artifact offset too large".into())
    }

    fn name(self, start: usize, limit: usize) -> Result<&'a str, String> {
        let bytes = self.slice(start, limit)?;
        let n = bytes.iter().position(|b| *b == 0).unwrap_or(limit);
        std::str::from_utf8(&bytes[..n]).map_err(|e| e.to_string())
    }

    fn string(self, start: usize) -> Result<&'a str, String> {
        self.name(start, self.0.len().saturating_sub(start))
    }

    pub fn uleb(self, pos: &mut usize) -> Result<usize, String> {
        let mut result = 0;
        for shift in (0..32).step_by(7) {
            let byte = self.slice(*pos, 1)?[0];
            *pos += 1;
            result |= usize::from(byte & 127) << shift;
            if byte < 128 && result <= u32::MAX as usize {
                return Ok(result);
            }
        }
        Err("invalid WASM index".into())
    }

    pub fn sleb(self, pos: &mut usize) -> Result<i64, String> {
        let mut result = 0i64;
        for shift in (0..64).step_by(7) {
            let byte = self.slice(*pos, 1)?[0];
            *pos += 1;
            result |= i64::from(byte & 127) << shift;
            if byte < 128 {
                if byte & 64 != 0 && shift < 57 {
                    result |= -1i64 << (shift + 7);
                }
                return Ok(result);
            }
        }
        Err("invalid WASM constant".into())
    }

    fn wasm_name(self, pos: &mut usize) -> Result<String, String> {
        let size = self.uleb(pos)?;
        let s = self.slice(*pos, size)?;
        *pos += size;
        String::from_utf8(s.to_vec()).map_err(|e| e.to_string())
    }
}

impl Image {
    pub fn kind(&self) -> &'static str {
        match self.format {
            "wasm" => "wasm_module",
            "macho" if !self.linked => "object",
            "elf" if self.entry.is_none() => "object",
            _ => "executable",
        }
    }

    pub fn code_bytes(&self) -> usize {
        self.sections
            .iter()
            .filter(|section| section.role == Role::Code)
            .map(|section| section.end - section.start)
            .sum()
    }

    pub fn read(bytes: &[u8], target: &str, plan: &RuntimePlan) -> Result<Self, String> {
        let f = File(bytes);
        let mut image = Self {
            arm: target.ends_with("-arm64"),
            ..Self::default()
        };
        match target {
            "linux-x64" | "linux-arm64" | "android-arm64"
                if bytes.starts_with(b"\x7fELF\x02\x01") =>
            {
                image.elf(f, plan)?
            }
            "macos-arm64" | "ios-arm64" if bytes.starts_with(b"\xcf\xfa\xed\xfe") => {
                image.macho(f)?
            }
            "windows-x64" if bytes.starts_with(b"MZ") => image.pe(f)?,
            "wasm32" if bytes.starts_with(b"\0asm\x01\0\0\0") => image.wasm(f, plan)?,
            "baremetal-x64" if !bytes.is_empty() => {
                image.format = "baremetal";
                image.entry = Some(0);
                image.flat(0, bytes.len(), plan)?;
            }
            _ => return Err(format!("unrecognized artifact for '{target}'")),
        }
        image.sections.sort_unstable_by_key(|s| s.start);
        if image.kind() == "object" && image.stdio_sites != plan.stdio_sites {
            return Err("stdio object relocation mismatch".into());
        }
        let mut offset = 0;
        for s in std::mem::take(&mut image.sections) {
            if s.start < offset || s.end > bytes.len() {
                return Err(format!("invalid file extent for '{}'", s.name));
            }
            if bytes[offset..s.start].iter().any(|b| *b != 0) {
                return Err(format!("nonzero unaccounted bytes at offset {offset}"));
            }
            image.add("padding", offset, s.start - offset, Role::Padding)?;
            offset = s.end;
            image.sections.push(s);
        }
        if offset != bytes.len() {
            return Err(format!("unaccounted file tail at offset {offset}"));
        }
        if image.imports != plan.imports {
            return Err(format!(
                "import mismatch: file {:?}, emitted {:?}",
                image.imports, plan.imports
            ));
        }
        if image.exports.keys().ne(plan.exports.iter()) {
            return Err(format!(
                "export mismatch: file {:?}, emitted {:?}",
                image.exports.keys(),
                plan.exports
            ));
        }
        Ok(image)
    }

    fn add(&mut self, name: &str, start: usize, size: usize, role: Role) -> Result<(), String> {
        if size != 0 {
            self.sections.push(Section {
                name: name.into(),
                start,
                end: start.checked_add(size).ok_or("section size overflow")?,
                role,
            });
        }
        Ok(())
    }

    fn flat(&mut self, start: usize, end: usize, plan: &RuntimePlan) -> Result<(), String> {
        let data = plan
            .spans
            .iter()
            .filter(|s| s.kind == SpanKind::Data)
            .map(|s| s.start)
            .min()
            .unwrap_or(end);
        if !(start..=end).contains(&data) {
            return Err("invalid flat image".into());
        }
        self.add(".text", start, data - start, Role::Code)?;
        self.add(".rodata", data, end - data, Role::Data)
    }

    fn section(&self, name: &str) -> Result<&Section, String> {
        self.sections
            .iter()
            .find(|s| s.name == name)
            .ok_or_else(|| format!("missing section '{name}'"))
    }

    pub fn linked(&self, plan: &RuntimePlan, final_image: &Image) -> Result<RuntimePlan, String> {
        if self.format != "macho" || self.linked || !final_image.linked {
            return Err("expected a Mach-O object and linked executable".into());
        }
        let mut mapped = plan.clone();
        mapped.spans.retain(|s| s.kind != SpanKind::Padding);
        for span in &mut mapped.spans {
            let src = self.section(&span.section)?;
            let dest = final_image.section(&span.section)?;
            if src.end - src.start != dest.end - dest.start
                || span.start < src.start
                || span.end > src.end
            {
                return Err(format!("linker changed WORD section '{}'", src.name));
            }
            span.start = dest.start + (span.start - src.start);
            span.end = dest.start + (span.end - src.start);
            for r in &mut span.relocations {
                r.offset = dest.start + (r.offset - src.start);
            }
        }
        Ok(mapped)
    }

    pub fn unattributed(&self, spans: &[&ByteSpan]) -> Result<usize, String> {
        let mut previous = 0;
        let mut total = self
            .sections
            .iter()
            .filter(|s| s.role == Role::Data || (s.role == Role::Code && self.format != "wasm"))
            .map(|s| s.end - s.start)
            .sum::<usize>();
        let mut bodies = self.wasm_bodies.iter();
        let mut records = self.wasm_records.iter();
        let mut record = records.next().cloned();
        total += self.wasm_bodies.iter().map(Range::len).sum::<usize>();
        total += self
            .wasm_records
            .iter()
            .map(|(range, _)| range.len())
            .sum::<usize>();
        for span in spans {
            if span.start < previous || span.end <= span.start {
                return Err(format!("overlapping or empty span '{}'", span.owner));
            }
            previous = span.end;
            let index = self.sections.partition_point(|s| s.end <= span.start);
            let section = self
                .sections
                .get(index)
                .filter(|s| span.end <= s.end)
                .ok_or_else(|| format!("span '{}' crosses a file boundary", span.owner))?;
            let is_code = code(span.kind);
            if is_code != (section.role == Role::Code)
                || (section.role == Role::Data && span.kind != SpanKind::Data)
                || span.section != section.name
            {
                return Err(format!(
                    "misclassified span '{}' in '{}'",
                    span.owner, section.name
                ));
            }
            if is_code && self.format == "wasm" && bodies.next() != Some(&(span.start..span.end)) {
                return Err(format!("invalid WASM body extent for '{}'", span.owner));
            }
            if self.format == "wasm" && !is_code {
                let Some((range, expected)) = &mut record else {
                    return Err("unexpected WASM record".into());
                };
                if *expected != span.kind
                    || range.start != span.start
                    || span.end > range.end
                    || (span.section != "data" && range.end != span.end)
                {
                    return Err(format!("invalid WASM record '{}'", span.owner));
                }
                range.start = span.end;
                if range.start == range.end {
                    record = records.next().cloned();
                }
            }
            if is_code || section.role == Role::Data || self.format == "wasm" {
                total = total
                    .checked_sub(span.end - span.start)
                    .ok_or("WORD byte count overflow")?;
            }
        }
        Ok(total)
    }

    fn elf(&mut self, f: File<'_>, plan: &RuntimePlan) -> Result<(), String> {
        self.format = "elf";
        if f.u16(18)? != (if self.arm { 183 } else { 62 }) || !matches!(f.u16(16)?, 1 | 3) {
            return Err("unexpected ELF target or file type".into());
        }
        let executable = f.u16(16)? == 3;
        let ph = f.u64(32)?;
        let ph_count = f.u16(56)?;
        let header_size = 64 + ph_count * 56;
        self.add("headers", 0, header_size, Role::Metadata)?;
        if executable {
            self.entry = Some(f.u64(24)?);
            f.slice(ph, ph_count * 56)?;
            for i in 0..ph_count {
                let p = ph + i * 56;
                if f.u32(p)? == 1 {
                    self.virtual_bytes += f
                        .u64(p + 40)?
                        .checked_sub(f.u64(p + 32)?)
                        .ok_or("invalid load segment")?;
                }
            }
        }
        let sh = f.u64(40)?;
        let count = f.u16(60)?;
        if count == 0 {
            return self.flat(header_size, f.0.len(), plan);
        }
        f.slice(sh, count * 64)?;
        let strings = f.u64(sh + f.u16(62)? * 64 + 24)?;
        self.add("section_headers", sh, count * 64, Role::Metadata)?;
        for i in 1..count {
            let h = sh + i * 64;
            let name = f.string(strings + f.u32(h)?)?;
            let offset = f.u64(h + 24)?;
            let size = f.u64(h + 32)?;
            if f.u32(h + 4)? == 8 {
                if !executable {
                    self.virtual_bytes += size;
                }
                continue;
            }
            let role = match name {
                ".text" => Role::Code,
                ".rodata" => Role::Data,
                _ => Role::Metadata,
            };
            f.slice(offset, size)?;
            self.add(name, offset, size, role)?;
            if !executable && name == ".symtab" {
                let strtab = f.u64(sh + 64 * f.u32(h + 40)? + 24)?;
                for sym in (offset..offset + size).step_by(24) {
                    if f.slice(sym + 4, 1)?[0] >> 4 == 1 {
                        let name = f.string(strtab + f.u32(sym)?)?.to_owned();
                        if f.u16(sym + 6)? == 0 {
                            self.imports.insert(name);
                        } else {
                            self.exports
                                .insert(name, self.section(".text")?.start + f.u64(sym + 8)?);
                        }
                    }
                }
            }
            if name == ".rela.text" {
                let symbols = f.u64(sh + 64 * f.u32(h + 40)? + 24)?;
                let strtab = f.u64(sh + 64 * f.u32(sh + 64 * f.u32(h + 40)? + 40)? + 24)?;
                for r in (offset..offset + size).step_by(24) {
                    let at = self.section(".text")?.start + f.u64(r)?;
                    let symbol = symbols + 24 * f.u32(r + 12)?;
                    let section = f.u16(symbol + 6)?;
                    if section == 0 {
                        self.import_sites
                            .insert(at, f.string(strtab + f.u32(symbol)?)?.to_owned());
                    } else if section < count && f.u32(sh + 64 * section + 4)? == 8 {
                        let header = sh + 64 * section;
                        if f.string(strings + f.u32(header)?)? != ".bss"
                            || f.u64(header + 32)? != word_ir::stdio::STATE_BYTES as usize + 16
                            || f.u32(r + 8)? != 2
                            || f.u64(r + 16)? != (-4i64) as usize
                            || f.u64(symbol + 8)? != 0
                            || f.u32(at)? != 0
                            || f.slice(at - 2, 2)? != [0x8d, 0x05]
                            || !self.stdio_sites.insert(at)
                        {
                            return Err("invalid stdio BSS relocation".into());
                        }
                    } else {
                        let data = self.section(".rodata")?.start;
                        self.object_data
                            .insert(at, data.wrapping_add(f.u64(r + 16)?).wrapping_add(4));
                    }
                }
            }
        }
        Ok(())
    }
}
