use word_ast::ast::Program;
use word_parse::lexer::tokenize;
use word_parse::parser::Parser;
use word_codegen_x64::CodegenX64;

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
}

fn sections(obj: &[u8]) -> Vec<Sec> {
    assert_eq!(&obj[..6], b"\x7fELF\x02\x01");
    assert_eq!((u16_at(obj, 16), u16_at(obj, 18)), (1, 62));
    let shoff = u64_at(obj, 40) as usize;
    let count = u16_at(obj, 60) as usize;
    let header = |i: usize| &obj[shoff + i * 64..shoff + (i + 1) * 64];
    let data = |h: &[u8]| {
        let off = u64_at(h, 24) as usize;
        obj[off..off + u64_at(h, 32) as usize].to_vec()
    };
    let names = data(header(u16_at(obj, 62) as usize));
    (0..count)
        .map(|i| {
            let h = header(i);
            Sec {
                name: name_at(&names, u32_at(h, 0)),
                kind: u32_at(h, 4),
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
    let strs = &secs[symtab.link as usize].data;
    symtab
        .data
        .chunks(24)
        .map(|s| Sym {
            name: name_at(strs, u32_at(s, 0)),
            bind: s[4] >> 4,
            kind: s[4] & 0xf,
            shndx: u16_at(s, 6),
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
    let obj = CodegenX64::compile_to_elf_object_bytes(&parse(FFI)).expect("object");
    let secs = sections(&obj);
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
    for r in rela.data.chunks(24) {
        let at = u64_at(r, 0) as usize;
        let info = u64_at(r, 8);
        let addend = u64_at(r, 16) as i64;
        let target = &syms[(info >> 32) as usize];
        assert_eq!(u32_at(text, at), 0);
        match info as u32 {
            4 => {
                assert_eq!(addend, -4);
                assert_eq!(text[at - 1], 0xe8);
                plt.push(target.name.clone());
            }
            2 => {
                assert_eq!((target.kind, addend), (3, -4));
                assert_eq!(secs[target.shndx as usize].name, ".rodata");
                pc32 += 1;
            }
            other => panic!("unexpected relocation type {}", other),
        }
    }
    plt.sort();
    assert_eq!(plt, ["alpha", "host_log"]);
    assert_eq!(pc32, 1);
}

#[test]
fn static_and_baremetal_targets_name_every_unresolved_extern() {
    let prog = parse(
        r#"extern "C" fn beta(); extern "C" fn alpha();
           fn main() -> i64 eff { ffi } { alpha(); beta(); ret 0; }"#,
    );
    for err in [
        CodegenX64::compile_to_elf_bytes(&prog).unwrap_err(),
        CodegenX64::compile_to_baremetal_bytes(&prog, 0x100000).unwrap_err(),
    ] {
        assert!(err.contains("alpha, beta"), "{}", err);
    }
}

#[test]
fn object_rejects_intrinsics_that_need_the_entry_stub() {
    let argc = parse("pub fn f() -> i64 eff { os } { ret os.argc(); }");
    let err = CodegenX64::compile_to_elf_object_bytes(&argc).unwrap_err();
    assert!(err.contains("os.argc"), "{}", err);
}

#[test]
fn baremetal_enables_sse_only_for_programs_using_floats() {
    let enable_osfxsr = [0x66, 0x0d, 0x00, 0x06, 0x0f, 0x22, 0xe0];
    let contains = |bytes: &[u8]| bytes.windows(enable_osfxsr.len()).any(|w| w == enable_osfxsr);
    let floats = parse("fn main() -> i64 { let a: f64 = 1.5; ret (a * 2.0) as i64; }");
    let ints = parse("fn main() -> i64 { ret 7; }");
    assert!(contains(
        &CodegenX64::compile_to_baremetal_bytes(&floats, 0x100000).expect("floats")
    ));
    assert!(!contains(
        &CodegenX64::compile_to_baremetal_bytes(&ints, 0x100000).expect("ints")
    ));
}
