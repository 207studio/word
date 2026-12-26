use std::collections::{BTreeMap, BTreeSet};
use std::ops::Bound::{Excluded, Unbounded};
use word_ast::{Program, SourceMap};

pub struct DebugInfo<'a> {
    program: &'a Program,
    module: Option<&'a crate::IrModule>,
    drops: BTreeMap<String, word_ast::Span>,
    sources: &'a SourceMap,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub struct SourceLocation {
    pub file_id: u32,
    pub line: u32,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct DebugType {
    pub(crate) name: String,
    pub(crate) size: u32,
    pub(crate) encoding: Option<u8>,
}

impl DebugType {
    pub fn new(ty: &word_ast::ast::Type, size: u32, aggregate: bool) -> Self {
        use word_ast::ast::Type;
        let encoding = match ty {
            Type::Bool => Some(2),
            Type::F32 | Type::F64 => Some(4),
            Type::U8 | Type::U16 | Type::U32 | Type::U64 | Type::Usize => Some(7),
            Type::Slice(_) => None,
            _ if aggregate => None,
            _ => Some(5),
        };
        Self {
            name: ty.display(),
            size,
            encoding,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DebugLocal {
    pub name: String,
    pub slot: crate::SlotId,
    pub ty: DebugType,
    pub parameter: bool,
    pub indirect: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Ord, PartialOrd)]
pub struct InlineSite {
    pub name: String,
    pub call: SourceLocation,
    pub instance: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DebugEvent {
    Scope(Vec<InlineSite>),
    Local(DebugLocal),
}

struct FrameEvent {
    pc: usize,
    register: u8,
    event: DebugEvent,
    displacement: i32,
}

#[derive(Default)]
struct Scope<'a> {
    locals: Vec<(DebugLocal, i32)>,
    inlines: Vec<InlineRange<'a>>,
}

struct InlineRange<'a> {
    name: String,
    file: &'a str,
    line: u32,
    offset: u64,
    size: u64,
    scope: Scope<'a>,
}

impl<'a> Scope<'a> {
    fn at_depth(&mut self, depth: usize) -> &mut Self {
        let mut scope = self;
        for _ in 0..depth {
            scope = &mut scope.inlines.last_mut().unwrap().scope;
        }
        scope
    }

    fn collect(
        events: &[FrameEvent],
        start: usize,
        end: usize,
        sources: &'a SourceMap,
    ) -> Result<Self, String> {
        let mut locals = BTreeMap::<&[InlineSite], Vec<_>>::new();
        let mut stack: &[InlineSite] = &[];
        for event in events {
            match &event.event {
                DebugEvent::Scope(next) => stack = next,
                DebugEvent::Local(local) => locals
                    .entry(stack)
                    .or_default()
                    .push((local.clone(), event.displacement)),
            }
        }
        stack = &[];
        let mut root = Self {
            locals: locals.remove(stack).unwrap_or_default(),
            inlines: Vec::new(),
        };
        for event in events {
            match &event.event {
                DebugEvent::Scope(next) => {
                    let common = stack.iter().zip(next).take_while(|(a, b)| a == b).count();
                    let offset = (event.pc - start) as u64;
                    for depth in (common..stack.len()).rev() {
                        let children = &mut root.at_depth(depth).inlines;
                        let child = children.last_mut().unwrap();
                        child.size = offset - child.offset;
                        if child.size == 0 {
                            children.pop();
                        }
                    }
                    let mut scope = root.at_depth(common);
                    for (depth, site) in next.iter().enumerate().skip(common) {
                        let (_, file) = sources
                            .get(site.call.file_id)
                            .ok_or("missing inline call file")?;
                        scope.inlines.push(InlineRange {
                            name: site.name.clone(),
                            file,
                            line: site.call.line,
                            offset,
                            size: (end - event.pc) as u64,
                            scope: Self {
                                locals: locals.get(&next[..=depth]).cloned().unwrap_or_default(),
                                inlines: Vec::new(),
                            },
                        });
                        scope = &mut scope.inlines.last_mut().unwrap().scope;
                    }
                    stack = next;
                }
                DebugEvent::Local(_) => {}
            }
        }
        Ok(root)
    }
}

#[derive(Default)]
pub struct LineTable {
    rows: Vec<(usize, SourceLocation)>,
    events: Vec<FrameEvent>,
}

impl LineTable {
    pub fn event(
        &mut self,
        pc: usize,
        event: &DebugEvent,
        register: u8,
        disps: &[i32],
    ) -> Result<(), String> {
        let displacement = match event {
            DebugEvent::Local(local) => *disps
                .get(local.slot.0 as usize)
                .ok_or("invalid debug frame slot")?,
            DebugEvent::Scope(_) => 0,
        };
        self.events.push(FrameEvent {
            pc,
            register,
            event: event.clone(),
            displacement,
        });
        Ok(())
    }
    pub fn record(&mut self, offset: usize, source: SourceLocation) {
        if let Some((prev, location)) = self.rows.last_mut() {
            if *prev == offset {
                *location = source;
                return;
            }
        }
        self.rows.push((offset, source));
    }

    fn range(&self, start: usize, end: usize) -> &[(usize, SourceLocation)] {
        let first = self.rows.partition_point(|&(pc, _)| pc < start);
        let last = self.rows.partition_point(|&(pc, _)| pc < end);
        &self.rows[first..last]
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
    register: Option<u8>,
    scope: Scope<'a>,
}

impl<'a> DebugInfo<'a> {
    pub fn new(program: &'a Program, sources: &'a SourceMap) -> Self {
        let mut drops = BTreeMap::new();
        for decl in &program.drops {
            drops
                .entry(format!("drop${}", decl.type_name))
                .or_insert(decl.span);
            if !decl.crate_name.is_empty() && !decl.type_name.contains("::") {
                drops
                    .entry(format!("drop${}::{}", decl.crate_name, decl.type_name))
                    .or_insert(decl.span);
            }
        }
        Self {
            program,
            module: None,
            sources,
            drops,
        }
    }

    pub fn for_module(
        program: &'a Program,
        sources: &'a SourceMap,
        module: &'a crate::IrModule,
    ) -> Self {
        Self {
            module: Some(module),
            ..Self::new(program, sources)
        }
    }

    pub fn functions(
        &self,
        offsets: &BTreeMap<String, usize>,
        lines: &LineTable,
        entry: &str,
        text_address: u64,
        code_len: usize,
    ) -> Result<Vec<DebugFunction<'_>>, String> {
        let mut boundaries: BTreeSet<_> = offsets.values().copied().collect();
        boundaries.insert(code_len);
        let mut functions = Vec::new();
        let ordinary = self.program.functions.iter().map(|f| {
            (
                f.name.as_str(),
                f.span,
                f.is_pub || f.is_extern_c || f.name == entry,
            )
        });
        let drops = self
            .drops
            .iter()
            .map(|(name, span)| (name.as_str(), *span, false));
        for (name, span, global) in ordinary.chain(drops) {
            let global = if let Some(module) = self.module {
                let Some(&id) = module.fn_index.get(name) else {
                    continue;
                };
                let func = module
                    .functions
                    .get(id.0 as usize)
                    .filter(|f| f.id == id && f.name == name)
                    .ok_or_else(|| format!("invalid debug function index for '{name}'"))?;
                func.is_pub || func.is_extern_c || Some(id) == module.entry
            } else {
                global
            };
            let Some(&start) = offsets.get(name) else {
                continue;
            };
            let end = boundaries
                .range((Excluded(start), Unbounded))
                .next()
                .filter(|&&end| end <= code_len)
                .ok_or_else(|| format!("invalid code range for '{}'", name))?;
            let (_, file) = self
                .sources
                .get(span.file_id)
                .ok_or_else(|| format!("missing source file for '{}'", name))?;
            let address = text_address
                .checked_add(start as u64)
                .ok_or("debug address overflow")?;
            let mut rows = vec![DebugRow {
                offset: 0,
                file,
                line: u32::try_from(span.line).map_err(|_| "source line overflow")?,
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
            let events = &lines.events[lines.events.partition_point(|e| e.pc < start)
                ..lines.events.partition_point(|e| e.pc < *end)];
            functions.push(DebugFunction {
                register: events.first().map(|e| e.register),
                scope: Scope::collect(events, start, *end, self.sources)?,
                name,
                global,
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

const DW_TAG_SUBPROGRAM: u8 = 0x2e;
const DW_TAG_VARIABLE: u8 = 0x34;
const DW_TAG_FORMAL_PARAMETER: u8 = 5;
const DW_TAG_BASE_TYPE: u8 = 0x24;
const DW_TAG_STRUCTURE_TYPE: u8 = 0x13;
const DW_TAG_INLINED_SUBROUTINE: u8 = 0x1d;
const DW_AT_TYPE: u8 = 0x49;
const DW_AT_LOCATION: u8 = 2;
const DW_AT_FRAME_BASE: u8 = 0x40;
const DW_AT_ENCODING: u8 = 0x3e;
const DW_AT_BYTE_SIZE: u8 = 0x0b;
const DW_AT_ABSTRACT_ORIGIN: u8 = 0x31;
const DW_AT_INLINE: u8 = 0x20;
const DW_AT_CALL_FILE: u8 = 0x58;
const DW_AT_CALL_LINE: u8 = 0x59;
const DW_FORM_REF4: u8 = 0x13;
const DW_FORM_EXPRLOC: u8 = 0x18;
const DW_FORM_DATA1: u8 = 0x0b;
const DW_FORM_UDATA: u8 = 0x0f;
const DW_OP_REG0: u8 = 0x50;
const DW_OP_FBREG: u8 = 0x91;
const DW_OP_DEREF: u8 = 6;

const UNIT: u8 = 1;
const FUNCTION: u8 = 2;
const BASE_TYPE: u8 = 3;
const VARIABLE: u8 = 4;
const PARAMETER: u8 = 5;
const ORIGIN: u8 = 6;
const INLINE: u8 = 7;
const STRUCTURE: u8 = 8;
const UNFRAMED: u8 = 9;

fn abbreviations() -> DwarfSection {
    let mut bytes = Vec::new();
    let mut add = |id, tag, children, attrs: &[u8]| {
        bytes.extend_from_slice(&[id, tag, children]);
        bytes.extend_from_slice(attrs);
        bytes.extend_from_slice(&[0, 0]);
    };
    add(
        UNIT,
        DW_TAG_COMPILE_UNIT,
        1,
        &[
            DW_AT_STMT_LIST,
            DW_FORM_SEC_OFFSET,
            DW_AT_NAME,
            DW_FORM_STRING,
            DW_AT_LOW_PC,
            DW_FORM_ADDR,
            DW_AT_HIGH_PC,
            DW_FORM_DATA8,
        ],
    );
    add(
        FUNCTION,
        DW_TAG_SUBPROGRAM,
        1,
        &[
            DW_AT_NAME,
            DW_FORM_STRING,
            DW_AT_LOW_PC,
            DW_FORM_ADDR,
            DW_AT_HIGH_PC,
            DW_FORM_DATA8,
            DW_AT_FRAME_BASE,
            DW_FORM_EXPRLOC,
        ],
    );
    add(
        UNFRAMED,
        DW_TAG_SUBPROGRAM,
        0,
        &[
            DW_AT_NAME,
            DW_FORM_STRING,
            DW_AT_LOW_PC,
            DW_FORM_ADDR,
            DW_AT_HIGH_PC,
            DW_FORM_DATA8,
        ],
    );
    add(
        BASE_TYPE,
        DW_TAG_BASE_TYPE,
        0,
        &[
            DW_AT_NAME,
            DW_FORM_STRING,
            DW_AT_BYTE_SIZE,
            DW_FORM_UDATA,
            DW_AT_ENCODING,
            DW_FORM_DATA1,
        ],
    );
    for (id, tag) in [
        (VARIABLE, DW_TAG_VARIABLE),
        (PARAMETER, DW_TAG_FORMAL_PARAMETER),
    ] {
        add(
            id,
            tag,
            0,
            &[
                DW_AT_NAME,
                DW_FORM_STRING,
                DW_AT_TYPE,
                DW_FORM_REF4,
                DW_AT_LOCATION,
                DW_FORM_EXPRLOC,
            ],
        );
    }
    add(
        ORIGIN,
        DW_TAG_SUBPROGRAM,
        0,
        &[DW_AT_NAME, DW_FORM_STRING, DW_AT_INLINE, DW_FORM_DATA1],
    );
    add(
        INLINE,
        DW_TAG_INLINED_SUBROUTINE,
        1,
        &[
            DW_AT_ABSTRACT_ORIGIN,
            DW_FORM_REF4,
            DW_AT_LOW_PC,
            DW_FORM_ADDR,
            DW_AT_HIGH_PC,
            DW_FORM_DATA8,
            DW_AT_CALL_FILE,
            DW_FORM_UDATA,
            DW_AT_CALL_LINE,
            DW_FORM_UDATA,
        ],
    );
    add(
        STRUCTURE,
        DW_TAG_STRUCTURE_TYPE,
        0,
        &[DW_AT_NAME, DW_FORM_STRING, DW_AT_BYTE_SIZE, DW_FORM_UDATA],
    );
    bytes.push(0);
    DwarfSection {
        name: "debug_abbrev",
        bytes,
        address_offsets: Vec::new(),
    }
}

#[derive(Default)]
struct References<'a> {
    types: BTreeMap<&'a DebugType, u32>,
    origins: BTreeMap<&'a str, u32>,
    files: BTreeMap<&'a str, u64>,
}

impl<'a> References<'a> {
    fn collect(&mut self, scope: &'a Scope<'a>) {
        for (local, _) in &scope.locals {
            self.types.insert(&local.ty, 0);
        }
        for child in &scope.inlines {
            self.origins.insert(&child.name, 0);
            self.files.entry(child.file).or_default();
            self.collect(&child.scope);
        }
    }
    fn emit(&mut self, bytes: &mut Vec<u8>) -> Result<(), String> {
        for (ty, reference) in &mut self.types {
            *reference = dwarf_offset(bytes.len())?;
            bytes.push(if ty.encoding.is_some() {
                BASE_TYPE
            } else {
                STRUCTURE
            });
            bytes.extend_from_slice(ty.name.as_bytes());
            bytes.push(0);
            uleb128(bytes, ty.size.into());
            if let Some(encoding) = ty.encoding {
                bytes.push(encoding);
            }
        }
        for (name, reference) in &mut self.origins {
            *reference = dwarf_offset(bytes.len())?;
            bytes.push(ORIGIN);
            bytes.extend_from_slice(name.as_bytes());
            bytes.extend_from_slice(&[0, 1]);
        }
        Ok(())
    }
}

impl DwarfSection {
    fn range(&mut self, address: u64, size: u64) -> Result<(), String> {
        self.address_offsets.push(dwarf_offset(self.bytes.len())?);
        self.bytes.extend_from_slice(&address.to_le_bytes());
        self.bytes.extend_from_slice(&size.to_le_bytes());
        Ok(())
    }

    fn scope(&mut self, scope: &Scope<'_>, base: u64, refs: &References<'_>) -> Result<(), String> {
        for (local, disp) in &scope.locals {
            let bytes = &mut self.bytes;
            bytes.push(if local.parameter { PARAMETER } else { VARIABLE });
            bytes.extend_from_slice(local.name.as_bytes());
            bytes.push(0);
            bytes.extend_from_slice(&refs.types[&local.ty].to_le_bytes());
            let len = bytes.len();
            bytes.extend_from_slice(&[0, DW_OP_FBREG]);
            sleb128(bytes, i64::from(*disp));
            if local.indirect {
                bytes.push(DW_OP_DEREF);
            }
            bytes[len] = (bytes.len() - len - 1) as u8;
        }
        for child in &scope.inlines {
            self.bytes.push(INLINE);
            self.bytes
                .extend_from_slice(&refs.origins[child.name.as_str()].to_le_bytes());
            self.range(
                base.checked_add(child.offset)
                    .ok_or("inline address overflow")?,
                child.size,
            )?;
            uleb128(&mut self.bytes, refs.files[child.file]);
            uleb128(&mut self.bytes, child.line.into());
            self.scope(&child.scope, base, refs)?;
        }
        self.bytes.push(0);
        Ok(())
    }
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
    let mut refs = References::default();
    for f in functions {
        refs.collect(&f.scope);
    }
    let line = DwarfSection::line_program(functions, &mut refs.files)?;
    let abbrev = abbreviations();
    let mut bytes = vec![0; 4];
    bytes.extend_from_slice(&DWARF_VERSION.to_le_bytes());
    bytes.extend_from_slice(&0u32.to_le_bytes());
    bytes.extend_from_slice(&[ADDRESS_SIZE, 1]);
    bytes.extend_from_slice(&0u32.to_le_bytes());
    bytes.extend_from_slice(unit.file.as_bytes());
    bytes.push(0);
    let mut info = DwarfSection {
        name: "debug_info",
        bytes,
        address_offsets: Vec::new(),
    };
    info.range(first.address, size)?;
    refs.emit(&mut info.bytes)?;
    for f in functions {
        info.bytes.push(if f.register.is_some() {
            FUNCTION
        } else {
            UNFRAMED
        });
        info.bytes.extend_from_slice(f.name.as_bytes());
        info.bytes.push(0);
        info.range(f.address, f.size)?;
        if let Some(reg) = f.register {
            info.bytes.extend_from_slice(&[1, DW_OP_REG0 + reg]);
            info.scope(&f.scope, f.address, &refs)?;
        }
    }
    info.bytes.push(0);
    let len = dwarf_initial_length(info.bytes.len() - 4)?;
    info.bytes[..4].copy_from_slice(&len.to_le_bytes());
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

    fn line_program<'a>(
        functions: &[DebugFunction<'a>],
        files: &mut BTreeMap<&'a str, u64>,
    ) -> Result<Self, String> {
        let mut bytes = vec![0; 10];
        bytes[4..6].copy_from_slice(&DWARF_VERSION.to_le_bytes());
        bytes.extend_from_slice(&[1, 1, 1, (-5i8) as u8, 14, 13]);
        bytes.extend_from_slice(&STANDARD_LENGTHS);
        bytes.push(0);
        for row in functions.iter().flat_map(|f| &f.rows) {
            files.entry(row.file).or_default();
        }
        for (i, (file, index)) in files.iter_mut().enumerate() {
            if file.is_empty() || file.contains('\0') {
                return Err("invalid DWARF source file name".into());
            }
            *index = i as u64 + 1;
            bytes.extend_from_slice(file.as_bytes());
            bytes.extend_from_slice(&[0, 0, 0, 0]);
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
    fn last_position_at_the_same_pc_wins() {
        let mut lines = LineTable::default();
        let first = SourceLocation {
            file_id: 0,
            line: 5,
        };
        let moved = SourceLocation {
            file_id: 2,
            line: 42,
        };
        lines.record(3, first);
        lines.record(3, moved);
        lines.record(7, first);
        assert_eq!(lines.range(3, 8), &[(3, moved), (7, first)]);
    }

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
                    register: None,
                    scope: Scope::default(),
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
                    register: None,
                    scope: Scope::default(),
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
