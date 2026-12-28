use super::image::{File, Image};
use super::{code, ByteSpan, RuntimePlan, SpanKind};
use std::collections::{BTreeMap, BTreeSet};

pub(super) fn validate(
    bytes: &[u8],
    image: &Image,
    plan: &RuntimePlan,
    owners: &BTreeMap<&str, &ByteSpan>,
) -> Result<(), String> {
    let file = File(bytes);
    let mut sites = BTreeSet::new();
    let roots: BTreeSet<_> = plan
        .roots
        .iter()
        .map(|name| owners[name.as_str()].start)
        .collect();
    for (name, offset) in &image.exports {
        let wasm_data = image.format == "wasm"
            && (name == "memory"
                || owners
                    .get(name.as_str())
                    .is_some_and(|span| span.section == "global" && span.start == *offset));
        if !roots.contains(offset) && !wasm_data {
            return Err(format!("export '{name}' has no matching root"));
        }
    }
    for span in &plan.spans {
        if span.kind == SpanKind::CallTable && span.end - span.start != span.relocations.len() * 4 {
            return Err(format!("incomplete call table '{}'", span.owner));
        }
        for edge in &span.relocations {
            let at = edge.offset;
            if !(span.start..span.end).contains(&at) || !sites.insert(at) {
                return Err(format!("invalid relocation at {at} in '{}'", span.owner));
            }
            let name = edge.target.as_str();
            let target = owners.get(name).copied();
            if target.is_none() && !plan.imports.contains(name) {
                return Err(format!("missing relocation target '{name}'"));
            }
            let valid = if image.format == "wasm" {
                wasm(file, image, at, name, target)?
            } else if at + 4 > span.end {
                false
            } else if span.kind == SpanKind::CallTable {
                let address = span.start.checked_add_signed(file.u32(at)? as i32 as isize);
                (at - span.start).is_multiple_of(4)
                    && target.is_some_and(|s| {
                        matches!(s.kind, SpanKind::Function | SpanKind::Helper)
                            && Some(s.start) == address
                    })
            } else if let Some(symbol) = image.import_sites.get(&at) {
                symbol == name
            } else if let Some(address) = image.object_data.get(&at) {
                target.is_some_and(|s| *address == s.start)
            } else if image.arm {
                arm(file, image, at, name, target)?
            } else {
                x64(file, image, at, name, target)?
            };
            if !valid {
                return Err(format!(
                    "artifact does not reference '{name}' at {at} in '{}'",
                    span.owner
                ));
            }
        }
    }
    if !image
        .import_sites
        .keys()
        .chain(image.object_data.keys())
        .chain(image.wasm_elements.keys())
        .all(|at| sites.contains(at))
    {
        return Err("unrecorded object relocation".into());
    }
    if image.arm {
        for span in plan.spans.iter().filter(|s| code(s.kind)) {
            for at in (span.start..span.end).step_by(4) {
                if file.u32(at)? >> 26 == 0x25 && !sites.contains(&at) {
                    return Err(format!("unrecorded ARM64 call at {at}"));
                }
            }
        }
    }
    Ok(())
}

fn arm(
    file: File<'_>,
    image: &Image,
    at: usize,
    name: &str,
    target: Option<&ByteSpan>,
) -> Result<bool, String> {
    let insn = file.u32(at)? as u32;
    let address = if insn >> 26 == 0x25 {
        at.checked_add_signed((((insn << 6) as i32) >> 4) as isize)
    } else if insn & !31 == 0x1000_0000 {
        let lo = (file.u32(at + 4)? >> 5) & 65535;
        let hi = (file.u32(at + 8)? >> 5) & 65535;
        at.checked_add_signed(((hi << 16 | lo) as i32) as isize)
    } else if insn & 0x9f00_0000 == 0x9000_0000 {
        let delta = ((insn >> 29) & 3) | (((insn >> 5) & 0x7ffff) << 2);
        let page_delta = ((delta << 11) as i32 >> 11) as isize;
        let add = file.u32(at + 4)?;
        let low = if add & 0x7f00_0000 == 0x1100_0000 {
            (add >> 10) & 4095
        } else {
            0
        };
        (at & !4095)
            .checked_add_signed(page_delta * 4096)
            .map(|p| p + low)
    } else if image.linked && insn & 0x9f00_0000 == 0x1000_0000 {
        let imm = ((insn >> 29) & 3) | (((insn >> 5) & 0x7ffff) << 2);
        at.checked_add_signed(((imm << 11) as i32 >> 11) as isize)
    } else {
        None
    };
    Ok(address.is_some_and(|addr| match target {
        Some(span) => span.start == addr,
        None => image
            .import_slots
            .get(&addr)
            .is_some_and(|symbol| symbol == name),
    }))
}

fn x64(
    file: File<'_>,
    image: &Image,
    at: usize,
    name: &str,
    target: Option<&ByteSpan>,
) -> Result<bool, String> {
    let next = at + 4 + image.text_bias;
    let address = next.checked_add_signed(file.u32(at)? as i32 as isize);
    let Some(address) = address else {
        return Ok(false);
    };
    let op = at.checked_sub(2).and_then(|i| file.0.get(i..at));
    Ok(match target {
        None => {
            op == Some(&[0xff, 0x15]) && image.import_slots.get(&address).is_some_and(|s| s == name)
        }
        Some(span) => {
            let bias = if span.kind == SpanKind::Data {
                image.data_bias
            } else {
                image.text_bias
            };
            let valid = op.is_some_and(|b| (b[0] == 0x8d && b[1] & 0xc7 == 5) || b[1] == 0xe8);
            address == span.start + bias && valid
        }
    })
}

fn wasm(
    file: File<'_>,
    image: &Image,
    at: usize,
    name: &str,
    target: Option<&ByteSpan>,
) -> Result<bool, String> {
    if let Some(&index) = image.wasm_elements.get(&at) {
        return Ok(image.wasm_indices.get(index).is_some_and(|s| s == name));
    }
    let opcode = file.0[at];
    if opcode == 0x10 {
        let mut operand = at + 1;
        return Ok(image
            .wasm_indices
            .get(file.uleb(&mut operand)?)
            .is_some_and(|s| s == name));
    }
    let Some(span) = target.filter(|s| s.kind == SpanKind::Data) else {
        return Ok(false);
    };
    let mut operand = at + 1;
    Ok(match (span.section.as_str(), opcode) {
        ("memory", 0x28..=0x40 | 0xfc) => true,
        ("element", 0x41) => {
            let base = file.sleb(&mut operand)? as u32;
            image.wasm_tables.get(&base) == Some(&span.start)
                && file.slice(operand, 2)? == [0x6a, 0x11]
        }
        ("global", 0x23 | 0x24) => {
            image.wasm_globals.get(file.uleb(&mut operand)?) == Some(&span.start)
        }
        ("data", 0x41 | 0x42) => {
            let addr = usize::try_from(file.sleb(&mut operand)?).ok();
            image.wasm_data.is_some_and(|(start, base)| {
                span.start
                    .checked_sub(start)
                    .and_then(|n| base.checked_add(n))
                    == addr
            })
        }
        _ => false,
    })
}
