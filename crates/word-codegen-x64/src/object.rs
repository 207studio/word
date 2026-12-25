use std::collections::BTreeMap;

pub(super) const R_X86_64_PC32: u32 = 2;
pub(super) const R_X86_64_PLT32: u32 = 4;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum RelocTarget<'a> {
    Rodata,
    Extern(&'a str),
}

pub(super) struct Reloc<'a> {
    pub offset: u64,
    pub target: RelocTarget<'a>,
    pub kind: u32,
    pub addend: i64,
}

pub(super) struct FuncSym<'a> {
    pub name: &'a str,
    pub offset: u64,
    pub size: u64,
    pub global: bool,
}

const SHT_PROGBITS: u32 = 1;
const SHT_SYMTAB: u32 = 2;
const SHT_STRTAB: u32 = 3;
const SHT_RELA: u32 = 4;
const SHF_ALLOC: u64 = 2;
const SHF_EXECINSTR: u64 = 4;
const SHF_INFO_LINK: u64 = 0x40;
const STB_LOCAL: u8 = 0;
const STB_GLOBAL: u8 = 1;
const STT_NOTYPE: u8 = 0;
const STT_FUNC: u8 = 2;
const STT_SECTION: u8 = 3;
const SYM_SIZE: u64 = 24;
const RELA_SIZE: u64 = 24;
const SHDR_SIZE: u16 = 64;

struct Section {
    name: &'static str,
    kind: u32,
    flags: u64,
    data: Vec<u8>,
    link: u32,
    info: u32,
    align: u64,
    entsize: u64,
}

fn section(name: &'static str, kind: u32, flags: u64, data: Vec<u8>, align: u64) -> Section {
    Section {
        name,
        kind,
        flags,
        data,
        link: 0,
        info: 0,
        align,
        entsize: 0,
    }
}

struct SymTab {
    syms: Vec<u8>,
    strs: Vec<u8>,
    count: u32,
}

impl SymTab {
    fn push(&mut self, name: &str, bind: u8, kind: u8, shndx: u16, value: u64, size: u64) -> u32 {
        let name_off = if name.is_empty() {
            0
        } else {
            let off = self.strs.len() as u32;
            self.strs.extend_from_slice(name.as_bytes());
            self.strs.push(0);
            off
        };
        self.syms.extend_from_slice(&name_off.to_le_bytes());
        self.syms.push((bind << 4) | kind);
        self.syms.push(0);
        self.syms.extend_from_slice(&shndx.to_le_bytes());
        self.syms.extend_from_slice(&value.to_le_bytes());
        self.syms.extend_from_slice(&size.to_le_bytes());
        self.count += 1;
        self.count - 1
    }
}

pub(super) fn write_elf_object(
    text: Vec<u8>,
    rodata: Vec<u8>,
    funcs: &[FuncSym<'_>],
    relocs: &[Reloc<'_>],
) -> Result<Vec<u8>, String> {
    let has_rodata = !rodata.is_empty();
    let text_index: u16 = 1;
    let rodata_index: u16 = 2;

    let mut symtab = SymTab {
        syms: Vec::new(),
        strs: vec![0],
        count: 0,
    };
    symtab.push("", STB_LOCAL, STT_NOTYPE, 0, 0, 0);
    symtab.push("", STB_LOCAL, STT_SECTION, text_index, 0, 0);
    let rodata_sym = has_rodata
        .then(|| symtab.push("", STB_LOCAL, STT_SECTION, rodata_index, 0, 0));
    for f in funcs.iter().filter(|f| !f.global) {
        symtab.push(f.name, STB_LOCAL, STT_FUNC, text_index, f.offset, f.size);
    }
    let first_global = symtab.count;
    let mut defined: BTreeMap<&str, ()> = BTreeMap::new();
    for f in funcs.iter().filter(|f| f.global) {
        if defined.insert(f.name, ()).is_some() {
            return Err(format!(
                "codegen (x64 object): duplicate global symbol '{}'",
                f.name
            ));
        }
        symtab.push(f.name, STB_GLOBAL, STT_FUNC, text_index, f.offset, f.size);
    }
    let mut externs: BTreeMap<&str, u32> = BTreeMap::new();
    for r in relocs {
        if let RelocTarget::Extern(name) = r.target {
            if defined.contains_key(name) {
                return Err(format!(
                    "codegen (x64 object): symbol '{}' is both imported and exported",
                    name
                ));
            }
            externs
                .entry(name)
                .or_insert_with(|| symtab.push(name, STB_GLOBAL, STT_NOTYPE, 0, 0, 0));
        }
    }

    let mut rela = Vec::with_capacity(relocs.len() * RELA_SIZE as usize);
    for r in relocs {
        let sym = match r.target {
            RelocTarget::Rodata => rodata_sym,
            RelocTarget::Extern(name) => externs.get(name).copied(),
        }
        .ok_or_else(|| "codegen (x64 object): relocation without a symbol".to_string())?;
        rela.extend_from_slice(&r.offset.to_le_bytes());
        rela.extend_from_slice(&((u64::from(sym) << 32) | u64::from(r.kind)).to_le_bytes());
        rela.extend_from_slice(&r.addend.to_le_bytes());
    }

    let mut sections = vec![
        section("", 0, 0, Vec::new(), 0),
        section(".text", SHT_PROGBITS, SHF_ALLOC | SHF_EXECINSTR, text, 16),
    ];
    if has_rodata {
        sections.push(section(".rodata", SHT_PROGBITS, SHF_ALLOC, rodata, 1));
    }
    let symtab_index = sections.len() as u32 + 1;
    let mut rela_sec = section(".rela.text", SHT_RELA, SHF_INFO_LINK, rela, 8);
    rela_sec.link = symtab_index;
    rela_sec.info = u32::from(text_index);
    rela_sec.entsize = RELA_SIZE;
    sections.push(rela_sec);
    let mut sym_sec = section(".symtab", SHT_SYMTAB, 0, symtab.syms, 8);
    sym_sec.link = symtab_index + 1;
    sym_sec.info = first_global;
    sym_sec.entsize = SYM_SIZE;
    sections.push(sym_sec);
    sections.push(section(".strtab", SHT_STRTAB, 0, symtab.strs, 1));
    sections.push(section(".note.GNU-stack", SHT_PROGBITS, 0, Vec::new(), 1));
    sections.push(section(".shstrtab", SHT_STRTAB, 0, Vec::new(), 1));

    let mut shstr = vec![0u8];
    let mut name_offs = Vec::with_capacity(sections.len());
    for s in &sections {
        if s.name.is_empty() {
            name_offs.push(0u32);
        } else {
            name_offs.push(shstr.len() as u32);
            shstr.extend_from_slice(s.name.as_bytes());
            shstr.push(0);
        }
    }
    let shstr_index = sections.len() - 1;
    sections[shstr_index].data = shstr;

    let mut out = vec![0u8; 64];
    let mut offsets = Vec::with_capacity(sections.len());
    for s in &sections {
        if s.kind == 0 {
            offsets.push(0u64);
            continue;
        }
        while !(out.len() as u64).is_multiple_of(s.align.max(1)) {
            out.push(0);
        }
        offsets.push(out.len() as u64);
        out.extend_from_slice(&s.data);
    }
    while out.len() % 8 != 0 {
        out.push(0);
    }
    let shoff = out.len() as u64;
    for (i, s) in sections.iter().enumerate() {
        out.extend_from_slice(&name_offs[i].to_le_bytes());
        out.extend_from_slice(&s.kind.to_le_bytes());
        out.extend_from_slice(&s.flags.to_le_bytes());
        out.extend_from_slice(&0u64.to_le_bytes());
        out.extend_from_slice(&offsets[i].to_le_bytes());
        out.extend_from_slice(&(s.data.len() as u64).to_le_bytes());
        out.extend_from_slice(&s.link.to_le_bytes());
        out.extend_from_slice(&s.info.to_le_bytes());
        out.extend_from_slice(&s.align.to_le_bytes());
        out.extend_from_slice(&s.entsize.to_le_bytes());
    }

    let mut header = Vec::with_capacity(64);
    header.extend_from_slice(&[0x7f, b'E', b'L', b'F', 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
    header.extend_from_slice(&1u16.to_le_bytes());
    header.extend_from_slice(&62u16.to_le_bytes());
    header.extend_from_slice(&1u32.to_le_bytes());
    header.extend_from_slice(&0u64.to_le_bytes());
    header.extend_from_slice(&0u64.to_le_bytes());
    header.extend_from_slice(&shoff.to_le_bytes());
    header.extend_from_slice(&0u32.to_le_bytes());
    header.extend_from_slice(&64u16.to_le_bytes());
    header.extend_from_slice(&0u16.to_le_bytes());
    header.extend_from_slice(&0u16.to_le_bytes());
    header.extend_from_slice(&SHDR_SIZE.to_le_bytes());
    header.extend_from_slice(&(sections.len() as u16).to_le_bytes());
    header.extend_from_slice(&(shstr_index as u16).to_le_bytes());
    out[..64].copy_from_slice(&header);
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn global(name: &str) -> FuncSym<'_> {
        FuncSym {
            name,
            offset: 0,
            size: 1,
            global: true,
        }
    }

    #[test]
    fn rejects_duplicate_and_import_export_clashing_symbols() {
        let dup = write_elf_object(vec![0xc3], Vec::new(), &[global("f"), global("f")], &[]);
        assert!(dup.unwrap_err().contains("duplicate global symbol 'f'"));
        let import = Reloc {
            offset: 0,
            target: RelocTarget::Extern("f"),
            kind: R_X86_64_PLT32,
            addend: -4,
        };
        let clash = write_elf_object(vec![0; 5], Vec::new(), &[global("f")], &[import]);
        assert!(clash.unwrap_err().contains("both imported and exported"));
    }
}
