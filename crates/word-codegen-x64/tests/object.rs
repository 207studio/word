use std::process::Command;
use word_ast::{Program, SourceMap};
use word_codegen_x64::CodegenX64;
use word_ir::debug::DebugInfo;
use word_ir::live::{capture, RuntimePlan, SpanKind};
use word_ir::{Inst, IntrinsicKind};
use word_ir_lower::{compile_to_ir, LowerOptions};
use word_parse::lexer::tokenize;
use word_parse::parser::Parser;

fn compile_to_elf_bytes(program: &Program) -> Result<Vec<u8>, String> {
    let module = compile_to_ir(program, LowerOptions::default())?;
    CodegenX64::compile_ir_to_elf_bytes(&module)
}

fn compile_to_elf_object_bytes(program: &Program) -> Result<Vec<u8>, String> {
    let module = compile_to_ir(
        program,
        LowerOptions {
            keep_pub_exports: true,
        },
    )?;
    CodegenX64::compile_ir_to_elf_object_bytes(&module)
}

fn compile_to_baremetal_bytes(program: &Program) -> Result<Vec<u8>, String> {
    let module = compile_to_ir(program, LowerOptions::default())?;
    CodegenX64::compile_ir_to_baremetal_bytes_for_program(&module, program)
}

fn parse(src: &str) -> Program {
    Parser::new(tokenize(src).expect("tokenize"))
        .parse_program()
        .expect("parse")
}

fn u16_at(b: &[u8], at: usize) -> u16 {
    u16::from_le_bytes(b[at..at + 2].try_into().unwrap())
}

fn u32_at(b: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(b[at..at + 4].try_into().unwrap())
}

fn u64_at(b: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(b[at..at + 8].try_into().unwrap())
}

fn name_at(table: &[u8], at: u32) -> String {
    let rest = &table[at as usize..];
    let end = rest.iter().position(|&c| c == 0).unwrap();
    String::from_utf8(rest[..end].to_vec()).unwrap()
}

struct Sec {
    name: String,
    kind: u32,
    flags: u64,
    address: u64,
    offset: u64,
    size: u64,
    entsize: u64,
    link: u32,
    info: u32,
    data: Vec<u8>,
}

#[derive(Debug)]
struct Sym {
    name: String,
    bind: u8,
    kind: u8,
    shndx: u16,
    value: u64,
    size: u64,
}

fn sections(obj: &[u8], kind: u16) -> Vec<Sec> {
    assert_eq!(&obj[..6], b"\x7fELF\x02\x01");
    assert_eq!((u16_at(obj, 16), u16_at(obj, 18)), (kind, 62));
    let shoff = u64_at(obj, 40) as usize;
    let count = u16_at(obj, 60) as usize;
    assert_eq!(u16_at(obj, 58), 64);
    assert_eq!(shoff % 8, 0);
    assert_eq!(shoff + count * 64, obj.len());
    let header = |i: usize| &obj[shoff + i * 64..shoff + (i + 1) * 64];
    let data = |h: &[u8]| {
        if u32_at(h, 4) == 8 {
            return Vec::new();
        }
        let off = u64_at(h, 24) as usize;
        obj[off..off + u64_at(h, 32) as usize].to_vec()
    };
    assert_eq!(header(0), &[0; 64]);
    let names_header = header(u16_at(obj, 62) as usize);
    let names = data(names_header);
    assert_eq!(name_at(&names, u32_at(names_header, 0)), ".shstrtab");
    (0..count)
        .map(|i| {
            let h = header(i);
            if i > 0 {
                let align = u64_at(h, 48);
                assert!(align.is_power_of_two());
                assert_eq!(u64_at(h, 16) % align, 0);
                assert_eq!(u64_at(h, 24) % align, 0);
            }
            Sec {
                name: name_at(&names, u32_at(h, 0)),
                kind: u32_at(h, 4),
                flags: u64_at(h, 8),
                address: u64_at(h, 16),
                offset: u64_at(h, 24),
                size: u64_at(h, 32),
                entsize: u64_at(h, 56),
                link: u32_at(h, 40),
                info: u32_at(h, 44),
                data: data(h),
            }
        })
        .collect()
}

fn find<'a>(secs: &'a [Sec], name: &str) -> &'a Sec {
    secs.iter()
        .find(|s| s.name == name)
        .unwrap_or_else(|| panic!("missing section {}", name))
}

fn symbols(secs: &[Sec]) -> Vec<Sym> {
    let symtab = find(secs, ".symtab");
    assert_eq!((symtab.kind, symtab.entsize, symtab.size % 24), (2, 24, 0));
    assert_eq!(secs[symtab.link as usize].name, ".strtab");
    let strs = &secs[symtab.link as usize].data;
    symtab
        .data
        .chunks(24)
        .map(|s| Sym {
            name: name_at(strs, u32_at(s, 0)),
            bind: s[4] >> 4,
            kind: s[4] & 0xf,
            shndx: u16_at(s, 6),
            value: u64_at(s, 8),
            size: u64_at(s, 16),
        })
        .collect()
}

const FFI: &str = r#"
    extern "C" fn host_log(x: i64);
    extern "C" fn alpha(x: f64) -> f64;
    pub extern "C" fn exported(x: f64) -> f64 eff { ffi, io } {
        host_log(1);
        io.println("hello");
        ret alpha(x);
    }
    fn private_helper(x: i64) -> i64 { if x > 0 { ret private_helper(x - 1); } ret 0; }
    pub fn visible(x: i64) -> i64 { ret private_helper(x); }
"#;

#[test]
fn object_has_the_required_sections_symbols_and_relocations() {
    let (obj, plan) = capture(true, || {
        compile_to_elf_object_bytes(&parse(FFI)).expect("object")
    });
    let plan = plan.unwrap();
    assert_eq!(plan.imports, ["alpha".into(), "host_log".into()].into());
    assert_eq!(plan.exports, ["exported".into(), "visible".into()].into());
    let secs = sections(&obj, 1);
    for name in [
        ".text",
        ".rodata",
        ".symtab",
        ".strtab",
        ".shstrtab",
        ".rela.text",
        ".note.GNU-stack",
    ] {
        find(&secs, name);
    }
    let syms = symbols(&secs);
    let sym = |n: &str| {
        syms.iter()
            .find(|s| s.name == n)
            .unwrap_or_else(|| panic!("missing symbol {}: {:?}", n, syms))
    };
    for name in ["exported", "visible"] {
        assert_eq!((sym(name).bind, sym(name).kind, sym(name).shndx), (1, 2, 1));
    }
    assert_eq!(sym("private_helper").bind, 0);
    for name in ["host_log", "alpha"] {
        assert_eq!((sym(name).bind, sym(name).shndx), (1, 0));
    }
    let first_global = find(&secs, ".symtab").info as usize;
    assert!(syms[..first_global].iter().all(|s| s.bind == 0));
    assert!(syms[first_global..].iter().all(|s| s.bind == 1));

    let text = &find(&secs, ".text").data;
    let rela = find(&secs, ".rela.text");
    assert_eq!(rela.kind, 4);
    assert_eq!(secs[rela.info as usize].name, ".text");
    let mut plt = Vec::new();
    let mut pc32 = 0;
    let mut bss = 0;
    for r in rela.data.chunks(24) {
        let at = u64_at(r, 0) as usize;
        let info = u64_at(r, 8);
        let addend = u64_at(r, 16) as i64;
        let target = &syms[(info >> 32) as usize];
        assert_eq!(u32_at(text, at), 0);
        let offset = find(&secs, ".text").offset as usize + at;
        if plan.stdio_sites.contains(&offset) {
            assert_eq!((info as u32, target.kind, addend), (2, 3, -4));
            let section = &secs[target.shndx as usize];
            assert_eq!(
                (section.name.as_str(), section.kind, section.flags),
                (".bss", 8, 3)
            );
            assert_eq!(section.size, u64::from(word_ir::stdio::STATE_BYTES) + 16);
            bss += 1;
            continue;
        }
        let edge = plan
            .spans
            .iter()
            .flat_map(|s| &s.relocations)
            .find(|e| e.offset == offset)
            .unwrap();
        match info as u32 {
            4 => {
                assert_eq!(addend, -4);
                assert_eq!(text[at - 1], 0xe8);
                assert_eq!(edge.target, target.name);
                plt.push(target.name.clone());
            }
            2 => {
                assert_eq!((target.kind, addend), (3, -4));
                assert_eq!(secs[target.shndx as usize].name, ".rodata");
                let literal = plan.spans.iter().find(|s| s.owner == edge.target).unwrap();
                assert_eq!(literal.start, find(&secs, ".rodata").offset as usize);
                pc32 += 1;
            }
            other => panic!("unexpected relocation type {}", other),
        }
    }
    plt.sort();
    assert_eq!(plt, ["alpha", "host_log"]);
    assert_eq!((pc32, bss), (1, 1));
}

#[test]
fn static_and_baremetal_targets_name_every_unresolved_extern() {
    let prog = parse(
        r#"extern "C" fn beta(); extern "C" fn alpha();
           fn main() -> i64 eff { ffi } { alpha(); beta(); ret 0; }"#,
    );
    for err in [
        compile_to_elf_bytes(&prog).unwrap_err(),
        compile_to_baremetal_bytes(&prog).unwrap_err(),
    ] {
        assert!(err.contains("alpha, beta"), "{}", err);
    }
}

#[test]
fn object_rejects_intrinsics_that_need_the_entry_stub() {
    let argc = parse("pub fn f() -> i64 eff { os } { ret os.argc(); }");
    let err = compile_to_elf_object_bytes(&argc).unwrap_err();
    assert!(err.contains("os.argc"), "{}", err);
}

#[test]
fn baremetal_enables_sse_only_for_programs_using_floats() {
    let enable_osfxsr = [0x66, 0x0d, 0x00, 0x06, 0x0f, 0x22, 0xe0];
    let contains = |bytes: &[u8]| {
        bytes
            .windows(enable_osfxsr.len())
            .any(|w| w == enable_osfxsr)
    };
    let floats = parse("fn main() -> i64 { let a: f64 = 1.5; ret (a * 2.0) as i64; }");
    let ints = parse("fn main() -> i64 { ret 7; }");
    assert!(contains(
        &compile_to_baremetal_bytes(&floats).expect("floats")
    ));
    assert!(!contains(&compile_to_baremetal_bytes(&ints).expect("ints")));
}

fn program_with_helper() -> String {
    format!(
        "fn main() -> i64 eff {{ io, os, diverge }} {{ io.println(\"hello\"); ret helper(os.argc()); }}{}fn helper(x: i64) -> i64 eff {{ diverge }} {{ if x < 0 {{ ret helper(0); }} ret wrapping_add(x, 7); }}",
        "\n".repeat(70000)
    )
}

fn debug_elf(src: &str) -> Vec<u8> {
    let program = parse(src);
    let module = compile_to_ir(&program, Default::default()).unwrap();
    let mut sources = SourceMap::new();
    sources.add_file("test", "fixture.word");
    let debug = DebugInfo::new(&program, &sources);
    let plain = CodegenX64::compile_ir_to_elf_bytes(&module).unwrap();
    let emit = || CodegenX64::compile_ir_to_elf_bytes_with_debug(&module, &debug).unwrap();
    let (elf, plan) = capture(true, emit);
    assert_eq!(elf, emit());
    check_payload(&elf, &plan.unwrap(), u64_at(&elf, 24) as usize, plain.len());
    assert_eq!(plain, CodegenX64::compile_ir_to_elf_bytes(&module).unwrap());
    assert_eq!(u64_at(&plain, 40), 0);
    assert_eq!(&plain[58..64], &[0; 6]);
    assert_eq!(u64_at(&plain, 96), plain.len() as u64);
    assert_eq!(&elf[..40], &plain[..40]);
    assert_eq!(&elf[48..58], &plain[48..58]);
    assert_eq!(&elf[64..plain.len()], &plain[64..]);
    elf
}

fn read_leb(input: &mut &[u8]) -> u64 {
    let mut n = 0;
    for shift in (0..64).step_by(7) {
        let byte = input[0];
        *input = &input[1..];
        n |= u64::from(byte & 0x7f) << shift;
        if byte < 128 {
            return n;
        }
    }
    panic!("invalid LEB128");
}

fn check_rows(secs: &[Sec], expected: &[(&Sym, u64)]) {
    for name in [".debug_line", ".debug_info", ".debug_abbrev"] {
        let section = find(secs, name);
        assert_eq!((section.kind, section.flags), (1, 0));
        assert!(!section.data.is_empty());
    }
    let lines = &find(secs, ".debug_line").data;
    assert_eq!(u32_at(lines, 0) as usize + 4, lines.len());
    let mut input = &lines[10 + u32_at(lines, 6) as usize..];
    for &(sym, line) in expected {
        assert_eq!((sym.kind, sym.shndx), (2, 1));
        assert_eq!(&input[..3], &[0, 9, 2]);
        assert_eq!(u64_at(input, 3), sym.value);
        input = &input[11..];
        if line > 1 {
            assert_eq!(input[0], 3);
            input = &input[1..];
            assert_eq!(1 + read_leb(&mut input), line);
        }
        assert_eq!(&input[..2], &[1, 2]);
        input = &input[2..];
        assert_eq!(read_leb(&mut input), sym.size);
        assert_eq!(&input[..3], &[0, 1, 1]);
        input = &input[3..];
    }
    assert!(input.is_empty());
}

#[test]
fn debug_leaf_covers_the_minimal_exit_sequence() {
    let elf = debug_elf("fn main() -> i64 { ret 42; }");
    let secs = sections(&elf, 3);
    let text = &secs[1];
    assert_eq!(text.name, ".text");
    assert_eq!((text.address, text.offset, text.size), (176, 176, 12));
    assert_eq!(u64_at(&elf, 24), text.address);
    assert_eq!(u64_at(&elf, 96), text.address + text.size);
    let syms = symbols(&secs);
    assert_eq!(syms.len(), 2);
    let main = &syms[1];
    assert_eq!((main.name.as_str(), main.bind), ("main", 1));
    assert_eq!((main.value, main.size), (text.address, text.size));
    assert_eq!(find(&secs, ".symtab").info, 1);
    check_rows(&secs, &[(main, 1)]);
}

#[test]
fn debug_symbols_omit_inlined_private_functions() {
    let elf = debug_elf("fn main() -> i64 eff { os } { ret helper(os.argc()); } fn helper(x: i64) -> i64 { ret x + 7; }");
    let syms = symbols(&sections(&elf, 3));
    assert!(syms.iter().any(|s| s.name == "main"));
    assert!(!syms.iter().any(|s| s.name == "helper"));
}

#[test]
fn debug_pie_maps_private_code_and_preserves_load_segments() {
    let elf = debug_elf(&program_with_helper());
    let secs = sections(&elf, 3);
    let text = &secs[1];
    assert_eq!(text.name, ".text");
    assert_eq!((text.address, text.offset, text.flags), (232, 232, 6));
    let strings = find(&secs, ".rodata");
    assert_eq!(strings.data, b"hello\0");
    assert_eq!(strings.address, text.address + text.size);
    assert_eq!(strings.offset + strings.size, u64_at(&elf, 96));
    let bss = find(&secs, ".bss");
    assert_eq!((bss.kind, bss.flags), (8, 3));
    assert_eq!(
        (bss.address, bss.size),
        (u64_at(&elf, 136), u64_at(&elf, 160))
    );
    assert_eq!(u64_at(&elf, 152), 0);
    let syms = symbols(&secs);
    assert_eq!(syms.len(), 3);
    let helper = &syms[1];
    let main = &syms[2];
    assert_eq!(find(&secs, ".symtab").info, 2);
    assert_eq!((helper.name.as_str(), helper.bind), ("helper", 0));
    assert_eq!((main.name.as_str(), main.bind), ("main", 1));
    assert_eq!(text.data[14], 0xe8);
    assert_eq!(
        main.value,
        text.address + 19 + u64::from(u32_at(&text.data, 15))
    );
    assert_eq!(main.value + main.size, helper.value);
    assert_eq!(helper.value + helper.size, strings.address);
    for sym in [main, helper] {
        let start = sym.value as usize;
        assert_eq!(&elf[start..start + 4], &[0x55, 0x48, 0x89, 0xe5]);
        assert_eq!(elf[start + sym.size as usize - 1], 0xc3);
    }
    check_rows(&secs, &[(main, 1), (helper, 70001)]);
    check_tools(&elf);
}

fn check_tools(elf: &[u8]) {
    let temp = Command::new("mktemp").arg("-d").output().unwrap();
    assert!(temp.status.success());
    let dir = std::path::PathBuf::from(String::from_utf8(temp.stdout).unwrap().trim());
    let path = dir.join("fixture");
    std::fs::write(&path, elf).unwrap();
    let run = |tool: &str, flags: &str| {
        let llvm = format!("llvm-{tool}");
        let mut names = vec![llvm.as_str()];
        if cfg!(target_os = "linux") {
            names.insert(0, tool);
        }
        names.into_iter().find_map(
            |name| match Command::new(name).arg(flags).arg(&path).output() {
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
                result => Some(result.unwrap()),
            },
        )
    };
    let nm = run("nm", "-S");
    let readelf = run("readelf", "-WSs");
    let disasm = run("objdump", "-dl");
    std::fs::remove_file(path).unwrap();
    std::fs::remove_dir(dir).unwrap();
    for (output, expected) in [
        (nm, [" t helper", " T main"]),
        (readelf, [".debug_line", ".symtab"]),
        (disasm, ["<helper>:", "fixture.word:70001"]),
    ] {
        if let Some(output) = output {
            assert!(output.status.success(), "{output:?}");
            let text = String::from_utf8(output.stdout).unwrap();
            for needle in expected {
                assert!(text.contains(needle), "{text}");
            }
        }
    }
}

fn emitted_text(src: &str) -> Vec<u8> {
    let obj = compile_to_elf_object_bytes(&parse(src)).unwrap();
    find(&sections(&obj, 1), ".text").data.clone()
}

#[test]
fn pure_diamonds_select_signed_and_unsigned_values_without_jcc() {
    let bounds = emitted_text(
        r#"
        pub extern "C" fn bounds(a: i64, b: i64, x: i64, y: i64) -> i64 {
            let lo = x; let hi = y;
            if a < b { lo = b + 1; } else { hi = a; }
            ret lo - hi;
        }"#,
    );
    let direct = emitted_text(
        r#"
        pub extern "C" fn direct(a: u64, b: u64, x: i64) -> i64 {
            let z = x;
            if a < b { z = 0; }
            ret z;
        }"#,
    );
    for (code, cc, count) in [(&bounds, 0x4c, 2), (&direct, 0x42, 1)] {
        assert_eq!(
            code.windows(2)
                .filter(|w| w[0] == 0x0f && w[1] & !1 == cc)
                .count(),
            count
        );
        assert!(!code.windows(2).any(|w| matches!(w, [0x0f, 0x80..=0x8f])));
    }
}

#[test]
fn division_and_stores_remain_conditional() {
    for stmt in ["x = a / b;", "out = a; x = b;"] {
        let code = emitted_text(&format!(
            r#"
            pub extern "C" fn guarded(a: i64, b: i64, inout out: i64) -> i64 {{
                let x = a;
                if a < b {{ {stmt} }}
                ret x;
            }}"#
        ));
        assert!(code.windows(2).any(|w| matches!(w, [0x0f, 0x8c | 0x8d])));
        assert!(!code.windows(2).any(|w| matches!(w, [0x0f, 0x40..=0x4f])));
    }
}

#[test]
fn slice_loads_fold_only_integer_scales_and_keep_extension() {
    for (ty, shift, opcode, wide) in [
        ("i8", 0, &[0x0f, 0xbe][..], true),
        ("u8", 0, &[0x0f, 0xb6], true),
        ("i16", 1, &[0x0f, 0xbf], true),
        ("u16", 1, &[0x0f, 0xb7], true),
        ("i32", 2, &[0x63], true),
        ("u32", 2, &[0x8b], false),
        ("i64", 3, &[0x8b], true),
        ("u64", 3, &[0x8b], true),
    ] {
        let code = emitted_text(&format!(
            r#"
            pub extern "C" fn read(view s: Slice<{ty}>, i: i64) -> {ty} {{ ret s[i]; }}"#
        ));
        assert!(
            code.windows(opcode.len() + 3).any(|w| {
                let sib = w.len() - 1;
                w[0] & 0xf8 == if wide { 0x48 } else { 0x40 }
                    && w[1..].starts_with(opcode)
                    && w[sib - 1] & 0xc7 == 4
                    && w[sib] >> 6 == shift
                    && (w[sib] & 0x38 != 0x20 || w[0] & 2 != 0)
            }),
            "{ty}: {code:02x?}"
        );
    }
}

#[test]
fn shared_scaled_index_stays_available_after_the_load() {
    let code = emitted_text(
        r#"
        pub extern "C" fn shared(view s: Slice<i64>, i: i64) -> i64 {
            ret s[i] ^ (i * 8);
        }"#,
    );
    assert!(code.windows(3).any(|w| matches!(w, [0x6b, _, 8])));
}

#[test]
fn leaf_float_math_uses_extended_xmm_registers_without_spills() {
    for (ty, prefix) in [("f32", 0xf3), ("f64", 0xf2)] {
        let code = emitted_text(&format!(
            r#"pub extern "C" fn blend(a: {ty}, b: {ty}) -> {ty} {{ ret (a + b) * a; }}"#
        ));
        assert!(code.starts_with(&[0x55, 0x48, 0x89, 0xe5]));
        assert!(code.ends_with(&[0xc9, 0xc3]));
        assert!(!code.windows(3).any(|w| w == [0x48, 0x83, 0xec]));
        for opcode in [0x58, 0x59] {
            assert!(
                code.windows(5)
                    .any(|w| w[..4] == [prefix, 0x45, 0x0f, opcode] && w[4] >= 0xc0),
                "{ty}: {code:02x?}"
            );
        }
    }
}

#[test]
fn float_indexed_load_and_comparison_keep_their_scalar_width() {
    for (ty, prefix, shift) in [("f32", 0xf3, 2), ("f64", 0xf2, 3)] {
        let code = emitted_text(&format!(
            r#"pub extern "C" fn below(view s: Slice<{ty}>, i: i64, limit: {ty}) -> bool {{
                ret s[i] < limit;
            }}"#
        ));
        assert!(
            code.windows(6).any(|w| w[0] == prefix
                && w[1] & 0xfc == 0x44
                && w[2..4] == [0x0f, 0x10]
                && w[4] & 0xc7 == 4
                && w[5] >> 6 == shift),
            "{ty}: {code:02x?}"
        );
        let cmp = code
            .windows(4)
            .position(|w| w[..3] == [0x45, 0x0f, 0x2e] && w[3] >= 0xc0)
            .unwrap_or_else(|| panic!("{ty}: {code:02x?}"));
        assert_eq!(code[cmp - 1] == 0x66, ty == "f64");
    }
}

#[test]
fn println_string_object_starts_with_its_only_call_target() {
    let program = parse(include_str!("../../../bench/word3/reach/println.word"));
    let bytes = compile_to_elf_object_bytes(&program).unwrap();
    let secs = sections(&bytes, 1);
    let main = symbols(&secs)
        .into_iter()
        .find(|s| s.name == "main")
        .unwrap();
    let text = &find(&secs, ".text").data;
    let start = main.value as usize;
    let call = start + text[start..].iter().position(|&b| b == 0xe8).unwrap();
    let displacement = u32_at(text, call + 1) as i32;
    assert_eq!((call + 5).wrapping_add_signed(displacement as isize), 0);
}

fn check_payload(bytes: &[u8], plan: &RuntimePlan, mut cursor: usize, end: usize) {
    for span in &plan.spans {
        assert_eq!(span.start, cursor);
        assert!(span.start < span.end);
        cursor = span.end;
        for edge in &span.relocations {
            assert!(span.start <= edge.offset && edge.offset + 4 <= span.end);
            let displacement = u32_at(bytes, edge.offset) as i32;
            let target = plan.spans.iter().find(|s| s.owner == edge.target).unwrap();
            assert_eq!(
                (edge.offset + 4).wrapping_add_signed(displacement as isize),
                target.start
            );
        }
    }
    assert_eq!(cursor, end);
}

#[test]
fn runtime_selection_follows_ir_operand_count() {
    use IntrinsicKind::{IoPrintI64, IoPrintln, IoWrite};
    let program = parse("fn main() -> i64 eff { io, fs } { ret io.write(2, 42, 1); }");
    let base = compile_to_ir(&program, Default::default()).unwrap();
    for (op, n, helper) in [
        (IoWrite, 1, Some("$stdio_integer")),
        (IoWrite, 2, Some("$stdio_write")),
        (IoWrite, 3, None),
        (IoPrintI64, 2, Some("$stdio_integer")),
        (IoPrintln, 1, Some("$stdio_integer")),
        (IoPrintln, 2, Some("$stdio_write")),
    ] {
        let mut module = base.clone();
        module.used_intrinsics = [op].into();
        for inst in &mut module.functions[0].blocks[0].insts {
            if let Inst::Intrinsic { kind, args, .. } = inst {
                *kind = op;
                args.truncate(n);
            }
        }
        let (elf, plan) = capture(true, || {
            CodegenX64::compile_ir_to_elf_bytes(&module).unwrap()
        });
        let plan = plan.unwrap();
        check_payload(&elf, &plan, u64_at(&elf, 24) as usize, elf.len());
        let calls = helper
            .map(|name| vec![name, "$stdio_write"])
            .unwrap_or_default();
        assert_eq!(
            plan.planned,
            calls.iter().copied().map(String::from).collect()
        );
        assert_eq!(
            plan.spans
                .iter()
                .filter(|s| s.kind == SpanKind::Helper)
                .map(|s| s.owner.clone())
                .collect::<std::collections::BTreeSet<_>>(),
            plan.planned
        );
        let main = plan.spans.iter().find(|s| s.owner == "main").unwrap();
        assert_eq!(
            main.relocations
                .iter()
                .map(|e| e.target.as_str())
                .collect::<Vec<_>>(),
            calls
        );
    }
}

#[test]
fn flat_capture_accounts_for_literals_startup_and_stack() {
    for (src, bare, phdrs) in [
        ("fn main() -> i64 { ret 42; }", false, 2),
        ("fn main() -> i64 eff { os } { ret os.argc(); }", false, 3),
        (
            r#"fn main() -> i64 eff { os } { ret os.env_len("KEY"); }"#,
            false,
            3,
        ),
        (r#"fn main() -> i64 { ret str.ptr("bare"); }"#, true, 0),
    ] {
        let program = parse(src);
        let emit = || {
            if bare {
                compile_to_baremetal_bytes(&program).unwrap()
            } else {
                compile_to_elf_bytes(&program).unwrap()
            }
        };
        let (bytes, plan) = capture(true, emit);
        assert_eq!(bytes, emit());
        let plan = plan.unwrap();
        let start = if bare {
            0
        } else {
            assert_eq!(u16_at(&bytes, 56), phdrs);
            u64_at(&bytes, 24) as usize
        };
        check_payload(&bytes, &plan, start, bytes.len());
        assert_eq!(
            plan.planned.contains("__word_env"),
            src.contains("os.env_len")
        );
        assert_eq!(
            plan.spans.iter().any(|s| s.kind == SpanKind::Data),
            src.contains('"')
        );
    }
}

#[test]
fn thread_address_and_calls_are_distinct_references() {
    let program = parse(
        r#"
        fn worker(x: i64) -> i64 eff { diverge } { if x < 0 { ret worker(0); } ret x; }
        fn main() -> i64 eff { thread, mem, diverge } {
            let h = thread.spawn(worker, 42);
            ret thread.join(h);
        }
    "#,
    );
    let (elf, plan) = capture(true, || compile_to_elf_bytes(&program).unwrap());
    let plan = plan.unwrap();
    check_payload(&elf, &plan, u64_at(&elf, 24) as usize, elf.len());
    assert_eq!(
        plan.planned,
        ["__word_thread_spawn".into(), "__word_thread_join".into()].into()
    );
    assert_eq!(plan.roots, ["$start".into()].into());
    let main = plan.spans.iter().find(|s| s.owner == "main").unwrap();
    let trampoline = plan
        .spans
        .iter()
        .find(|s| s.owner == "thread$worker")
        .unwrap();
    assert!(trampoline
        .relocations
        .iter()
        .any(|e| e.target == "worker" && elf[e.offset - 1] == 0xe8));
    for name in ["thread$worker", "__word_thread_spawn", "__word_thread_join"] {
        let edge = main.relocations.iter().find(|e| e.target == name).unwrap();
        if name == "thread$worker" {
            assert_eq!(elf[edge.offset - 2], 0x8d);
        } else {
            assert_eq!(elf[edge.offset - 1], 0xe8);
        }
    }
}
