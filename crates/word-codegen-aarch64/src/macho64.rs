//! Direct zero-dependency Apple Mach-O 64-bit ARM64 (`MH_OBJECT`) emitter
//! targeting `macos-arm64` (Apple Silicon) and `ios-arm64` (iPhone/iPad).
//!
//! Emits genuine Mach-O 64 relocatable object files (`.o`) exporting C-ABI
//! `_<fn_name>` symbols linkable directly into Xcode / SwiftUI / `ld64` / `lld`
//! projects alongside the header from `crate::c_header`.

use std::collections::{BTreeMap, BTreeSet};
#[cfg(test)]
use std::fs;
#[cfg(test)]
use word_ast::ast::Program;

#[cfg(test)]
use crate::apple_artifact;
use crate::{apple_codegen, finish_apple_artifact, Arm64Artifact, CodegenAArch64};
use word_ir::debug::{DebugFunction, DebugInfo, DwarfSection};
use word_ir::IrModule;
#[cfg(test)]
use word_ir_lower::{compile_to_ir, LowerOptions};

#[cfg(test)]
mod tests;

const MH_MAGIC_64: u32 = 0xFEED_FACF;
const CPU_TYPE_ARM64: u32 = 0x0100_000C;
const CPU_SUBTYPE_ARM64_ALL: u32 = 0;
const MH_OBJECT: u32 = 1;

const LC_SYMTAB: u32 = 0x0000_0002;
const LC_SEGMENT_64: u32 = 0x0000_0019;
const LC_BUILD_VERSION: u32 = 0x0000_0032;

const PLATFORM_MACOS: u32 = 1;
const PLATFORM_IOS: u32 = 2;

const VM_PROT_ALL: u32 = 7; // READ | WRITE | EXECUTE
const S_ATTR_PURE_INSTRUCTIONS: u32 = 0x8000_0000;
const S_ATTR_SOME_INSTRUCTIONS: u32 = 0x0000_0400;
const S_ATTR_DEBUG: u32 = 0x0200_0000;

const N_EXT: u8 = 0x01;
const N_SECT: u8 = 0x0E;
const N_UNDF: u8 = 0x00;

const ARM64_RELOC_UNSIGNED: u32 = 0;
const ARM64_RELOC_BRANCH26: u32 = 2;
const ARM64_RELOC_PAGE21: u32 = 3;
const ARM64_RELOC_PAGEOFF12: u32 = 4;

const MACH_HEADER_64_SIZE: usize = 32;
const SEGMENT_COMMAND_64_SIZE: usize = 72;
const SECTION_64_SIZE: usize = 80;
const BUILD_VERSION_COMMAND_SIZE: usize = 24;
const SYMTAB_COMMAND_SIZE: usize = 24;
const NLIST_64_SIZE: usize = 16;
const RELOC_INFO_SIZE: usize = 8;

/// Apple Mach-O target platform encoded in `LC_BUILD_VERSION`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ApplePlatform {
    /// macOS ARM64 (`PLATFORM_MACOS = 1`, minOS 14.0.0)
    MacOS,
    /// iOS ARM64 (`PLATFORM_IOS = 2`, minOS 17.0.0)
    IOS,
}

impl ApplePlatform {
    fn platform_id(self) -> u32 {
        match self {
            ApplePlatform::MacOS => PLATFORM_MACOS,
            ApplePlatform::IOS => PLATFORM_IOS,
        }
    }

    fn minos_version(self) -> u32 {
        match self {
            // Version encoding: (major << 16) | (minor << 8) | patch
            ApplePlatform::MacOS => 14 << 16, // 14.0.0
            ApplePlatform::IOS => 17 << 16,   // 17.0.0
        }
    }
}

/// Compiles a WORD v2.0 `Program` into a Mach-O 64-bit ARM64 relocatable object (`.o`) in memory.
///
/// OS intrinsics are lowered to undefined libSystem symbols. Fail-closed: rejects
/// `hw.*` and `os.syscall6`, and `os.exec_sh` on iOS.
#[cfg(test)]
pub fn compile_to_macho_arm64_bytes(
    prog: &Program,
    platform: ApplePlatform,
) -> Result<Vec<u8>, String> {
    let module = compile_to_ir(
        prog,
        LowerOptions {
            keep_pub_exports: true,
        },
    )?;
    compile_ir_to_macho_arm64_bytes(&module, platform)
}

pub fn compile_ir_to_macho_arm64_bytes(
    module: &IrModule,
    platform: ApplePlatform,
) -> Result<Vec<u8>, String> {
    let module = &word_ir::stdio::lower(module, word_ir::stdio::Backend::LibSystem)?;
    encode_module(module, apple_codegen(module, platform)?, platform, &[], &[])
        .map(|(bytes, _)| bytes)
}

pub struct MachODebugObject {
    pub bytes: Vec<u8>,
    pub sections: [DwarfSection; 3],
    pub entry_offset: usize,
}

pub fn compile_ir_to_macho_arm64_debug(
    module: &IrModule,
    platform: ApplePlatform,
    debug: &DebugInfo<'_>,
) -> Result<MachODebugObject, String> {
    let module = &word_ir::stdio::lower(module, word_ir::stdio::Backend::LibSystem)?;
    let cg = apple_codegen(module, platform)?;
    let functions = debug.functions(
        &cg.fn_offsets,
        &cg.lines,
        "main",
        0,
        cg.call_tables.text_end(cg.code.len()),
    )?;
    let sections = word_ir::debug::dwarf_sections(&functions)?;
    let (bytes, entry_offset) = encode_module(module, cg, platform, &functions, &sections)?;
    Ok(MachODebugObject {
        bytes,
        sections,
        entry_offset,
    })
}

/// Compiles a WORD v2.0 `Program` into a Mach-O 64-bit ARM64 relocatable object file at `path`.
#[cfg(test)]
pub fn compile_to_macho_arm64(
    prog: &Program,
    platform: ApplePlatform,
    path: &str,
) -> Result<(), String> {
    let bytes = compile_to_macho_arm64_bytes(prog, platform)?;
    fs::write(path, &bytes).map_err(|e| format!("failed to write {}: {}", path, e))
}

struct MachSym {
    strx: u32,
    n_type: u8,
    n_sect: u8,
    n_desc: u16,
    n_value: u64,
}

fn align_up(v: usize, align: usize) -> usize {
    debug_assert!(align.is_power_of_two());
    (v + align - 1) & !(align - 1)
}

fn fixed_name16(name: &str) -> [u8; 16] {
    let mut buf = [0u8; 16];
    let bytes = name.as_bytes();
    let n = bytes.len().min(16);
    buf[..n].copy_from_slice(&bytes[..n]);
    buf
}

const MAX_MACHO_RELOC_SYM_INDEX: usize = 0x00FF_FFFF;

fn macho_sym_index(len: usize) -> Result<u32, String> {
    if len > MAX_MACHO_RELOC_SYM_INDEX {
        return Err("macho64: symbol table index exceeds 24-bit relocation limit".to_string());
    }
    Ok(len as u32)
}

fn pack_arm64_reloc_word(
    symbolnum: u32,
    pcrel: bool,
    length: u32,
    is_extern: bool,
    reloc_type: u32,
) -> u32 {
    debug_assert!(symbolnum <= MAX_MACHO_RELOC_SYM_INDEX as u32);
    (symbolnum & 0x00FF_FFFF)
        | ((pcrel as u32) << 24)
        | ((length & 0x3) << 25)
        | ((is_extern as u32) << 27)
        | ((reloc_type & 0xF) << 28)
}

fn commands_size(nsects: usize) -> usize {
    SEGMENT_COMMAND_64_SIZE
        + SECTION_64_SIZE * nsects
        + BUILD_VERSION_COMMAND_SIZE
        + SYMTAB_COMMAND_SIZE
}

fn encode_module(
    module: &IrModule,
    cg: CodegenAArch64,
    platform: ApplePlatform,
    functions: &[DebugFunction<'_>],
    dwarf: &[DwarfSection],
) -> Result<(Vec<u8>, usize), String> {
    let nsects = 1 + usize::from(!cg.rodata.is_empty()) + dwarf.len();
    let plan = cg.runtime_plan(module, MACH_HEADER_64_SIZE + commands_size(nsects));
    let artifact = finish_apple_artifact(module, cg)?;
    let bytes = encode_object(&artifact, platform, functions, dwarf)?;
    if let Some(mut plan) = plan {
        plan.exports.extend(artifact.exports.into_keys());
        word_ir::live::publish(plan);
    }
    Ok((bytes, artifact.entry_offset))
}

#[cfg(test)]
pub(crate) fn wrap_macho64_arm64_object(
    artifact: &Arm64Artifact,
    platform: ApplePlatform,
) -> Result<Vec<u8>, String> {
    encode_object(artifact, platform, &[], &[])
}

fn encode_object(
    artifact: &Arm64Artifact,
    platform: ApplePlatform,
    functions: &[DebugFunction<'_>],
    dwarf: &[DwarfSection],
) -> Result<Vec<u8>, String> {
    let has_rodata = !artifact.rodata.is_empty();
    let nsects = 1 + usize::from(has_rodata) + dwarf.len();
    let seg_cmd_size = SEGMENT_COMMAND_64_SIZE + SECTION_64_SIZE * nsects;
    let sizeofcmds = commands_size(nsects);

    let text_fileoff = MACH_HEADER_64_SIZE + sizeofcmds;
    debug_assert!(text_fileoff % 8 == 0);

    let code_len = artifact.code.len();
    let const_vmaddr = align_up(code_len, 8);
    let const_fileoff = text_fileoff + const_vmaddr;
    let dwarf_start = if has_rodata {
        const_vmaddr
            .checked_add(artifact.rodata.len())
            .ok_or_else(|| "macho64: segment size overflow".to_string())?
    } else {
        code_len
    };

    let seg_size = dwarf.iter().try_fold(dwarf_start, |addr, section| {
        addr.checked_add(section.bytes.len())
            .ok_or("macho64: segment size overflow")
    })?;
    let mut strtab: Vec<u8> = vec![0]; // index 0 is empty string ""
    let mut syms: Vec<MachSym> = Vec::new();
    let mut rodata_sym_indices: BTreeMap<usize, u32> = BTreeMap::new();

    if has_rodata {
        let mut unique_rodata_offs: BTreeSet<usize> = BTreeSet::new();
        for r in &artifact.rodata_relocs {
            unique_rodata_offs.insert(r.rodata_offset);
        }
        for roff in unique_rodata_offs {
            let sym_idx = macho_sym_index(syms.len())?;
            let strx = u32::try_from(strtab.len())
                .map_err(|_| "macho64: string table offset overflow".to_string())?;
            let label = format!("L_.const.{}", roff);
            strtab.extend_from_slice(label.as_bytes());
            strtab.push(0);
            syms.push(MachSym {
                strx,
                n_type: N_SECT,
                n_sect: 2, // __TEXT,__const
                n_desc: 0,
                n_value: (const_vmaddr + roff) as u64,
            });
            rodata_sym_indices.insert(roff, sym_idx);
        }
    }

    let locals = functions
        .iter()
        .filter(|f| !f.global)
        .map(|f| (f.name, f.address, N_SECT));
    let exports = artifact
        .exports
        .iter()
        .map(|(name, &offset)| (name.as_str(), offset as u64, N_EXT | N_SECT));
    for (name, address, n_type) in locals.chain(exports) {
        let strx = u32::try_from(strtab.len())
            .map_err(|_| "macho64: string table offset overflow".to_string())?;
        // Apple Mach-O prefixes all C-ABI symbols with `_`.
        strtab.push(b'_');
        strtab.extend_from_slice(name.as_bytes());
        strtab.push(0);
        syms.push(MachSym {
            strx,
            n_type,
            n_sect: 1, // __TEXT,__text
            n_desc: 0,
            n_value: address,
        });
    }

    let mut extern_sym_indices: BTreeMap<&str, u32> = BTreeMap::new();
    let extern_names: BTreeSet<&str> = artifact
        .extern_relocs
        .iter()
        .map(|r| r.symbol.as_str())
        .collect();
    for name in extern_names {
        let sym_idx = u32::try_from(syms.len())
            .map_err(|_| "macho64: symbol table index overflow".to_string())?;
        let strx = u32::try_from(strtab.len())
            .map_err(|_| "macho64: string table offset overflow".to_string())?;
        strtab.push(b'_');
        strtab.extend_from_slice(name.as_bytes());
        strtab.push(0);
        syms.push(MachSym {
            strx,
            n_type: N_EXT | N_UNDF,
            n_sect: 0,
            n_desc: 0,
            n_value: 0,
        });
        extern_sym_indices.insert(name, sym_idx);
    }

    let stdio = macho_sym_index(syms.len())?;
    if !artifact.stdio_relocs.is_empty() {
        syms.push(MachSym {
            strx: u32::try_from(strtab.len())
                .map_err(|_| "macho64: string table offset overflow")?,
            n_type: N_EXT | N_UNDF,
            n_sect: 0,
            n_desc: 3 << 8,
            n_value: u64::from(word_ir::stdio::STATE_BYTES),
        });
        strtab.extend_from_slice(b"_word$stdio\0");
    }

    // Pad string table to 4-byte boundary.
    while strtab.len() % 4 != 0 {
        strtab.push(0);
    }

    // Build ARM64 relocation entries for __TEXT,__text (2 per ADRP+ADD pair).
    let mut relocs: Vec<(i32, u32)> = Vec::with_capacity(artifact.rodata_relocs.len() * 2);
    for r in &artifact.rodata_relocs {
        let &sym_idx = rodata_sym_indices.get(&r.rodata_offset).ok_or_else(|| {
            format!(
                "macho64: missing __const symbol for rodata offset {}",
                r.rodata_offset
            )
        })?;
        let adrp_addr = i32::try_from(r.code_offset)
            .map_err(|_| "macho64: relocation offset exceeds i32::MAX".to_string())?;
        let add_addr = adrp_addr
            .checked_add(4)
            .ok_or_else(|| "macho64: relocation offset overflow".to_string())?;
        // ADRP: ARM64_RELOC_PAGE21 (pcrel=1, len=2 (4B), extern=1, type=3)
        relocs.push((
            adrp_addr,
            pack_arm64_reloc_word(sym_idx, true, 2, true, ARM64_RELOC_PAGE21),
        ));
        // ADD: ARM64_RELOC_PAGEOFF12 (pcrel=0, len=2 (4B), extern=1, type=4)
        relocs.push((
            add_addr,
            pack_arm64_reloc_word(sym_idx, false, 2, true, ARM64_RELOC_PAGEOFF12),
        ));
    }

    for &(pos, _) in &artifact.stdio_relocs {
        let addr = i32::try_from(pos).map_err(|_| "macho64: stdio relocation overflow")?;
        relocs.push((
            addr,
            pack_arm64_reloc_word(stdio, true, 2, true, ARM64_RELOC_PAGE21),
        ));
        relocs.push((
            addr.checked_add(4)
                .ok_or("macho64: stdio relocation overflow")?,
            pack_arm64_reloc_word(stdio, false, 2, true, ARM64_RELOC_PAGEOFF12),
        ));
    }
    for r in &artifact.extern_relocs {
        let &sym_idx = extern_sym_indices
            .get(r.symbol.as_str())
            .ok_or_else(|| format!("macho64: missing symbol for extern '{}'", r.symbol))?;
        let addr = i32::try_from(r.code_offset)
            .map_err(|_| "macho64: relocation offset exceeds i32::MAX".to_string())?;
        relocs.push((
            addr,
            pack_arm64_reloc_word(sym_idx, true, 2, true, ARM64_RELOC_BRANCH26),
        ));
    }

    let text_relocs = relocs.len();
    let unsigned = pack_arm64_reloc_word(1, false, 3, false, ARM64_RELOC_UNSIGNED);
    for section in dwarf {
        for &offset in section.address_offsets.iter().rev() {
            let addr = i32::try_from(offset)
                .map_err(|_| "macho64: DWARF relocation offset exceeds i32::MAX")?;
            relocs.push((addr, unsigned));
        }
    }

    let reloff = align_up(text_fileoff + seg_size, 4);
    let after_relocs = reloff + relocs.len() * RELOC_INFO_SIZE;
    let symoff = align_up(after_relocs, 8);
    let stroff = symoff + syms.len() * NLIST_64_SIZE;
    let total_size = stroff + strtab.len();

    u32::try_from(total_size).map_err(|_| "macho64: object exceeds 32-bit file offsets")?;
    let mut out = Vec::with_capacity(total_size);

    // 1. mach_header_64 (32 bytes)
    out.extend_from_slice(&MH_MAGIC_64.to_le_bytes());
    out.extend_from_slice(&CPU_TYPE_ARM64.to_le_bytes());
    out.extend_from_slice(&CPU_SUBTYPE_ARM64_ALL.to_le_bytes());
    out.extend_from_slice(&MH_OBJECT.to_le_bytes());
    out.extend_from_slice(&3u32.to_le_bytes()); // ncmds: LC_SEGMENT_64, LC_BUILD_VERSION, LC_SYMTAB
    out.extend_from_slice(&(sizeofcmds as u32).to_le_bytes());
    // flags = 0: keep __TEXT,__text indivisible so intra-section PC-relative BL offsets
    // to private helpers stay intact even when linked with `-dead_strip`.
    out.extend_from_slice(&0u32.to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes()); // reserved

    // 2. LC_SEGMENT_64 (72 bytes + 80 * nsects)
    out.extend_from_slice(&LC_SEGMENT_64.to_le_bytes());
    out.extend_from_slice(&(seg_cmd_size as u32).to_le_bytes());
    out.extend_from_slice(&[0u8; 16]); // unnamed segment for MH_OBJECT
    out.extend_from_slice(&0u64.to_le_bytes()); // vmaddr
    out.extend_from_slice(&(seg_size as u64).to_le_bytes()); // vmsize
    out.extend_from_slice(&(text_fileoff as u64).to_le_bytes()); // fileoff
    out.extend_from_slice(&(seg_size as u64).to_le_bytes()); // filesize
    out.extend_from_slice(&VM_PROT_ALL.to_le_bytes()); // maxprot
    out.extend_from_slice(&VM_PROT_ALL.to_le_bytes()); // initprot
    out.extend_from_slice(&(nsects as u32).to_le_bytes()); // nsects
    out.extend_from_slice(&0u32.to_le_bytes()); // flags

    let mut next_reloc = reloff;
    let mut section = |segment: &str,
                       name: &str,
                       addr: usize,
                       size: usize,
                       align: u32,
                       count: usize,
                       flags: u32| {
        let offset = if count == 0 { 0 } else { next_reloc as u32 };
        out.extend_from_slice(&fixed_name16(name));
        out.extend_from_slice(&fixed_name16(segment));
        out.extend_from_slice(&(addr as u64).to_le_bytes());
        out.extend_from_slice(&(size as u64).to_le_bytes());
        out.extend_from_slice(&((text_fileoff + addr) as u32).to_le_bytes());
        out.extend_from_slice(&align.to_le_bytes());
        out.extend_from_slice(&offset.to_le_bytes());
        out.extend_from_slice(&(count as u32).to_le_bytes());
        out.extend_from_slice(&flags.to_le_bytes());
        out.extend_from_slice(&[0; 12]);
        next_reloc += count * RELOC_INFO_SIZE;
    };
    section(
        "__TEXT",
        "__text",
        0,
        code_len,
        2,
        text_relocs,
        S_ATTR_PURE_INSTRUCTIONS | S_ATTR_SOME_INSTRUCTIONS,
    );
    if has_rodata {
        section(
            "__TEXT",
            "__const",
            const_vmaddr,
            artifact.rodata.len(),
            3,
            0,
            0,
        );
    }
    let mut addr = dwarf_start;
    for data in dwarf {
        section(
            "__DWARF",
            &format!("__{}", data.name),
            addr,
            data.bytes.len(),
            0,
            data.address_offsets.len(),
            S_ATTR_DEBUG,
        );
        addr += data.bytes.len();
    }
    debug_assert_eq!(next_reloc, after_relocs);

    // 3. LC_BUILD_VERSION (24 bytes)
    let minos = platform.minos_version();
    out.extend_from_slice(&LC_BUILD_VERSION.to_le_bytes());
    out.extend_from_slice(&(BUILD_VERSION_COMMAND_SIZE as u32).to_le_bytes());
    out.extend_from_slice(&platform.platform_id().to_le_bytes());
    out.extend_from_slice(&minos.to_le_bytes()); // minos
    out.extend_from_slice(&minos.to_le_bytes()); // sdk
    out.extend_from_slice(&0u32.to_le_bytes()); // ntools

    // 4. LC_SYMTAB (24 bytes)
    out.extend_from_slice(&LC_SYMTAB.to_le_bytes());
    out.extend_from_slice(&(SYMTAB_COMMAND_SIZE as u32).to_le_bytes());
    out.extend_from_slice(&(symoff as u32).to_le_bytes());
    out.extend_from_slice(&(syms.len() as u32).to_le_bytes());
    out.extend_from_slice(&(stroff as u32).to_le_bytes());
    out.extend_from_slice(&(strtab.len() as u32).to_le_bytes());

    debug_assert_eq!(out.len(), text_fileoff);

    out.extend_from_slice(&artifact.code);
    if has_rodata {
        out.resize(const_fileoff, 0);
        out.extend_from_slice(&artifact.rodata);
    }
    for section in dwarf {
        out.extend_from_slice(&section.bytes);
    }

    out.resize(reloff, 0);
    for (addr, info) in &relocs {
        out.extend_from_slice(&addr.to_le_bytes());
        out.extend_from_slice(&info.to_le_bytes());
    }

    // 7. Symbol table (nlist_64 entries, 16 bytes each)
    while out.len() < symoff {
        out.push(0);
    }
    for sym in &syms {
        out.extend_from_slice(&sym.strx.to_le_bytes());
        out.push(sym.n_type);
        out.push(sym.n_sect);
        out.extend_from_slice(&sym.n_desc.to_le_bytes());
        out.extend_from_slice(&sym.n_value.to_le_bytes());
    }

    // 8. String table
    debug_assert_eq!(out.len(), stroff);
    out.extend_from_slice(&strtab);
    debug_assert_eq!(out.len(), total_size);

    Ok(out)
}
