use std::collections::{BTreeMap, BTreeSet};
use std::ops::Bound::{Excluded, Unbounded};
use word_ast::{Program, SourceMap};

pub struct DebugInfo<'a> {
    program: &'a Program,
    sources: &'a SourceMap,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SourceLocation {
    pub file_id: u32,
    pub line: u32,
}

#[derive(Default)]
pub struct LineTable(Vec<(usize, SourceLocation)>);

impl LineTable {
    pub fn record(&mut self, offset: usize, source: SourceLocation) {
        if let Some((prev, location)) = self.0.last_mut() {
            if *prev == offset {
                *location = source;
                return;
            }
        }
        self.0.push((offset, source));
    }

    fn range(&self, start: usize, end: usize) -> &[(usize, SourceLocation)] {
        let first = self.0.partition_point(|&(pc, _)| pc < start);
        let last = self.0.partition_point(|&(pc, _)| pc < end);
        &self.0[first..last]
    }
}

#[derive(Clone, Copy)]
pub struct DebugRow<'a> {
    pub offset: u64,
    pub file: &'a str,
    pub line: u32,
}

pub struct DebugFunction<'a> {
    pub name: &'a str,
    pub global: bool,
    pub file: &'a str,
    pub rows: Vec<DebugRow<'a>>,
    pub address: u64,
    pub size: u64,
}

impl<'a> DebugInfo<'a> {
    pub fn new(program: &'a Program, sources: &'a SourceMap) -> Self {
        Self { program, sources }
    }

    pub fn functions(
        &self,
        offsets: &BTreeMap<String, usize>,
        lines: &LineTable,
        entry: &str,
        text_address: u64,
        code_len: usize,
    ) -> Result<Vec<DebugFunction<'a>>, String> {
        let mut boundaries: BTreeSet<_> = offsets.values().copied().collect();
        boundaries.insert(code_len);
        let mut functions = Vec::new();
        for decl in &self.program.functions {
            let Some(&start) = offsets.get(&decl.name) else {
                continue;
            };
            let end = boundaries
                .range((Excluded(start), Unbounded))
                .next()
                .filter(|&&end| end <= code_len)
                .ok_or_else(|| format!("invalid code range for '{}'", decl.name))?;
            let (_, file) = self
                .sources
                .get(decl.span.file_id)
                .ok_or_else(|| format!("missing source file for '{}'", decl.name))?;
            let address = text_address
                .checked_add(start as u64)
                .ok_or("debug address overflow")?;
            let mut rows = vec![DebugRow {
                offset: 0,
                file,
                line: u32::try_from(decl.span.line).map_err(|_| "source line overflow")?,
            }];
            for &(pc, source) in lines.range(start, *end) {
                let (_, file) = self
                    .sources
                    .get(source.file_id)
                    .ok_or_else(|| format!("missing source file for line {}", source.line))?;
                if rows
                    .last()
                    .is_some_and(|r| r.line == source.line && r.file == file)
                {
                    continue;
                }
                rows.push(DebugRow {
                    offset: (pc - start) as u64,
                    file,
                    line: source.line,
                });
            }
            functions.push(DebugFunction {
                name: &decl.name,
                global: decl.is_pub || decl.is_extern_c || decl.name == entry,
                file,
                rows,
                address,
                size: (end - start) as u64,
            });
        }
        functions.sort_unstable_by_key(|f| f.address);
        Ok(functions)
    }
}

const DWARF_VERSION: u16 = 4;
const ADDRESS_SIZE: u8 = 8;
const DW_TAG_COMPILE_UNIT: u8 = 0x11;
const DW_AT_STMT_LIST: u8 = 0x10;
const DW_AT_NAME: u8 = 0x03;
const DW_AT_LOW_PC: u8 = 0x11;
const DW_AT_HIGH_PC: u8 = 0x12;
const DW_FORM_SEC_OFFSET: u8 = 0x17;
const DW_FORM_STRING: u8 = 0x08;
const DW_FORM_ADDR: u8 = 0x01;
const DW_FORM_DATA8: u8 = 0x07;
const DW_LNS_COPY: u8 = 1;
const DW_LNS_ADVANCE_PC: u8 = 2;
const DW_LNS_ADVANCE_LINE: u8 = 3;
const DW_LNS_SET_FILE: u8 = 4;
const DW_LNE_END_SEQUENCE: u8 = 1;
const DW_LNE_SET_ADDRESS: u8 = 2;
const STANDARD_LENGTHS: [u8; 12] = [0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1];

fn uleb128(out: &mut Vec<u8>, mut value: u64) {
    while value >= 128 {
        out.push(value as u8 | 0x80);
        value >>= 7;
    }
    out.push(value as u8);
}

fn sleb128(out: &mut Vec<u8>, mut value: i64) {
    while !(-64..=63).contains(&value) {
        out.push(value as u8 | 0x80);
        value >>= 7;
    }
    out.push(value as u8 & 0x7f);
}

fn dwarf_offset(n: usize) -> Result<u32, String> {
    u32::try_from(n).map_err(|_| "DWARF line table exceeds 32-bit size limit".to_string())
}

fn dwarf_initial_length(n: usize) -> Result<u32, String> {
    let len = dwarf_offset(n)?;
    if len >= 0xFFFF_FFF0 {
        return Err("DWARF32 initial length enters reserved range".to_string());
    }
    Ok(len)
}

pub struct DwarfSection {
    pub name: &'static str,
    pub bytes: Vec<u8>,
    pub address_offsets: Vec<u32>,
}

pub fn dwarf_sections(functions: &[DebugFunction<'_>]) -> Result<[DwarfSection; 3], String> {
    let (Some(first), Some(last)) = (functions.first(), functions.last()) else {
        return Err("no source functions to describe".into());
    };
    let unit = functions.iter().find(|f| f.name == "main").unwrap_or(first);
    let size = last
        .address
        .checked_add(last.size)
        .and_then(|end| end.checked_sub(first.address))
        .ok_or("invalid DWARF address range")?;
    let line = DwarfSection::line_program(functions)?;
    let abbrev = DwarfSection {
        name: "debug_abbrev",
        bytes: vec![
            1,
            DW_TAG_COMPILE_UNIT,
            0,
            DW_AT_STMT_LIST,
            DW_FORM_SEC_OFFSET,
            DW_AT_NAME,
            DW_FORM_STRING,
            DW_AT_LOW_PC,
            DW_FORM_ADDR,
            DW_AT_HIGH_PC,
            DW_FORM_DATA8,
            0,
            0,
            0,
        ],
        address_offsets: Vec::new(),
    };
    let mut bytes = vec![0; 4];
    bytes.extend_from_slice(&DWARF_VERSION.to_le_bytes());
    bytes.extend_from_slice(&0u32.to_le_bytes());
    bytes.extend_from_slice(&[ADDRESS_SIZE, 1]);
    bytes.extend_from_slice(&0u32.to_le_bytes());
    bytes.extend_from_slice(unit.file.as_bytes());
    bytes.push(0);
    let low_pc = dwarf_offset(bytes.len())?;
    bytes.extend_from_slice(&first.address.to_le_bytes());
    bytes.extend_from_slice(&size.to_le_bytes());
    let len = dwarf_initial_length(bytes.len() - 4)?;
    bytes[..4].copy_from_slice(&len.to_le_bytes());
    let info = DwarfSection {
        name: "debug_info",
        bytes,
        address_offsets: vec![low_pc],
    };
    Ok([line, info, abbrev])
}

impl DwarfSection {
    pub fn relocated_bytes(&self, base: u64) -> Result<Vec<u8>, String> {
        let mut bytes = self.bytes.clone();
        for &offset in &self.address_offsets {
            let start = offset as usize;
            let field = bytes
                .get_mut(start..start + 8)
                .ok_or("invalid DWARF relocation")?;
            let address = u64::from_le_bytes(field.try_into().unwrap())
                .checked_add(base)
                .ok_or("DWARF relocation overflow")?;
            field.copy_from_slice(&address.to_le_bytes());
        }
        Ok(bytes)
    }

    fn line_program(functions: &[DebugFunction<'_>]) -> Result<Self, String> {
        let mut bytes = vec![0; 10];
        bytes[4..6].copy_from_slice(&DWARF_VERSION.to_le_bytes());
        bytes.extend_from_slice(&[1, 1, 1, (-5i8) as u8, 14, 13]);
        bytes.extend_from_slice(&STANDARD_LENGTHS);
        bytes.push(0);
        let mut files = BTreeMap::new();
        for row in functions.iter().flat_map(|f| &f.rows) {
            let index = files.len() as u64 + 1;
            if let std::collections::btree_map::Entry::Vacant(entry) = files.entry(row.file) {
                if row.file.is_empty() || row.file.contains('\0') {
                    return Err("invalid DWARF source file name".into());
                }
                entry.insert(index);
                bytes.extend_from_slice(row.file.as_bytes());
                bytes.extend_from_slice(&[0, 0, 0, 0]);
            }
        }
        bytes.push(0);
        let header_len = dwarf_offset(bytes.len() - 10)?;
        bytes[6..10].copy_from_slice(&header_len.to_le_bytes());
        let mut address_offsets = Vec::with_capacity(functions.len());
        for f in functions {
            bytes.extend_from_slice(&[0, 1 + ADDRESS_SIZE, DW_LNE_SET_ADDRESS]);
            address_offsets.push(dwarf_offset(bytes.len())?);
            bytes.extend_from_slice(&f.address.to_le_bytes());
            let (mut pc, mut file, mut line) = (0, 1, 1);
            for row in &f.rows {
                if row.line == 0 || row.offset < pc || row.offset >= f.size {
                    return Err("invalid DWARF source row".into());
                }
                if pc != row.offset {
                    bytes.push(DW_LNS_ADVANCE_PC);
                    uleb128(&mut bytes, row.offset - pc);
                    pc = row.offset;
                }
                if file != files[row.file] {
                    file = files[row.file];
                    bytes.push(DW_LNS_SET_FILE);
                    uleb128(&mut bytes, file);
                }
                if line != row.line {
                    bytes.push(DW_LNS_ADVANCE_LINE);
                    sleb128(&mut bytes, i64::from(row.line) - i64::from(line));
                    line = row.line;
                }
                bytes.push(DW_LNS_COPY);
            }
            bytes.push(DW_LNS_ADVANCE_PC);
            uleb128(&mut bytes, f.size - pc);
            bytes.extend_from_slice(&[0, 1, DW_LNE_END_SEQUENCE]);
        }
        let len = dwarf_initial_length(bytes.len() - 4)?;
        bytes[..4].copy_from_slice(&len.to_le_bytes());
        Ok(Self {
            name: "debug_line",
            bytes,
            address_offsets,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn line_deltas_use_signed_leb128_in_both_directions() {
        for (delta, encoded) in [
            (-129, &[0xff, 0x7e][..]),
            (-65, &[0xbf, 0x7f]),
            (-64, &[0x40]),
            (-1, &[0x7f]),
            (0, &[0]),
            (63, &[0x3f]),
            (64, &[0xc0, 0]),
        ] {
            let mut out = Vec::new();
            sleb128(&mut out, delta);
            assert_eq!(out, encoded);
        }
    }

    #[test]
    fn relocating_multifile_dwarf_matches_direct_emission() {
        let functions = |base| {
            [
                DebugFunction {
                    name: "helper",
                    global: false,
                    file: "lib/helpers.word",
                    rows: vec![
                        DebugRow {
                            offset: 0,
                            file: "lib/helpers.word",
                            line: 65,
                        },
                        DebugRow {
                            offset: 4,
                            file: "inlined.word",
                            line: 256,
                        },
                        DebugRow {
                            offset: 252,
                            file: "lib/helpers.word",
                            line: 66,
                        },
                    ],
                    address: base,
                    size: 260,
                },
                DebugFunction {
                    name: "main",
                    global: true,
                    file: "main.word",
                    rows: vec![DebugRow {
                        offset: 0,
                        file: "main.word",
                        line: 7,
                    }],
                    address: base + 264,
                    size: 8,
                },
            ]
        };
        let base = 0x1_0000_0410;
        let relative = dwarf_sections(&functions(0)).unwrap();
        let absolute = dwarf_sections(&functions(base)).unwrap();
        for (object, linked) in relative.iter().zip(absolute) {
            assert_eq!(object.relocated_bytes(base).unwrap(), linked.bytes);
            assert_eq!(object.relocated_bytes(0).unwrap(), object.bytes);
        }
        let info = relative.iter().find(|s| s.name == "debug_info").unwrap();
        assert!(info.bytes.windows(10).any(|w| w == b"main.word\0"));
        let lines = relative.iter().find(|s| s.name == "debug_line").unwrap();
        assert!(lines.relocated_bytes(u64::MAX).is_err());
    }
}
