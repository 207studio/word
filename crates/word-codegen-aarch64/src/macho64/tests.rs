use super::*;
use word_ast::SourceMap;
use word_ir_lower::{compile_to_ir_with_opt, OptLevel};
use word_parse::{lexer::tokenize, parser::Parser};

fn fixture(platform: ApplePlatform) -> (MachODebugObject, Vec<u8>, [u64; 3]) {
    let src = r#"extern "C" fn labs(x: i64) -> i64;
pub fn api(x: i64) -> i64 { ret x + 1; }

fn helper() -> i64 { ret api(6); }

fn main() -> i64 eff { io, ffi } { io.println("word"); ret labs(helper()) - 7; }"#;
    let prog = Parser::new(tokenize(src).unwrap()).parse_program().unwrap();
    let mut sources = SourceMap::new();
    sources.add_file("test", "sample.word");
    let debug = DebugInfo::new(&prog, &sources);
    let mut module = compile_to_ir_with_opt(
        &prog,
        LowerOptions {
            keep_pub_exports: true,
        },
        OptLevel::Fast,
    )
    .unwrap();
    let plain = compile_ir_to_macho_arm64_bytes(&module, platform).unwrap();
    let object = compile_ir_to_macho_arm64_debug(&module, platform, &debug).unwrap();
    let again = compile_ir_to_macho_arm64_debug(&module, platform, &debug).unwrap();
    assert_eq!(object.bytes, again.bytes);
    for function in &mut module.functions {
        function.is_pub = true;
    }
    let reference = apple_artifact(&module, platform).unwrap();
    let addresses = ["api", "helper", "main"].map(|name| reference.exports[name] as u64);
    assert!(addresses[0] < addresses[1] && addresses[1] < addresses[2]);
    (object, plain, addresses)
}

fn read32(bytes: &[u8], offset: usize) -> usize {
    u32::from_le_bytes(bytes[offset..offset + 4].try_into().unwrap()) as usize
}

fn read64(bytes: &[u8], offset: usize) -> u64 {
    u64::from_le_bytes(bytes[offset..offset + 8].try_into().unwrap())
}

fn symbols(bytes: &[u8]) -> Vec<(&str, u8, u8, u64)> {
    let cmd = 32 + read32(bytes, 36) + 24;
    assert_eq!(read32(bytes, cmd), 2);
    let symoff = read32(bytes, cmd + 8);
    let stroff = read32(bytes, cmd + 16);
    (0..read32(bytes, cmd + 12))
        .map(|i| {
            let s = symoff + 16 * i;
            let name =
                std::ffi::CStr::from_bytes_until_nul(&bytes[stroff + read32(bytes, s)..]).unwrap();
            (
                name.to_str().unwrap(),
                bytes[s + 4],
                bytes[s + 5],
                read64(bytes, s + 8),
            )
        })
        .collect()
}

#[test]
fn debug_symbols_and_section_relocations() {
    for platform in [ApplePlatform::MacOS, ApplePlatform::IOS] {
        let (obj, plain, [api, helper, main]) = fixture(platform);
        let bytes = &obj.bytes;
        assert_eq!(obj.entry_offset as u64, main);
        let syms = symbols(bytes);
        let mut expected = symbols(&plain);
        assert!(expected.contains(&("_api", 0x0f, 1, api)));
        assert!(expected.contains(&("_main", 0x0f, 1, main)));
        assert!(expected.contains(&("_labs", 1, 0, 0)));
        assert!(!expected.iter().any(|s| s.0 == "_helper"));
        expected.insert(1, ("_helper", 0x0e, 1, helper));
        assert_eq!(syms, expected);
        assert_eq!(read32(bytes, 96), 5);
        let text = 104;
        let mut targets = BTreeSet::new();
        for i in 0..read32(bytes, text + 60) {
            let info = read32(bytes, read32(bytes, text + 56) + i * 8 + 4);
            targets.insert((info >> 28, syms[info & 0xffffff].0));
        }
        for target in [
            (3, "L_.const.0"),
            (4, "L_.const.0"),
            (2, "_labs"),
            (2, "_write"),
            (2, "_isatty"),
            (3, "_word$stdio"),
            (4, "_word$stdio"),
        ] {
            assert!(targets.contains(&target), "{targets:?}");
        }
        for (i, section) in obj.sections.iter().enumerate() {
            let h = text + (2 + i) * 80;
            assert_eq!(
                bytes[h..h + 16],
                fixed_name16(&format!("__{}", section.name))
            );
            assert_eq!(bytes[h + 16..h + 32], fixed_name16("__DWARF"));
            assert_eq!(read32(bytes, h + 64), 0x0200_0000);
            let start = read32(bytes, h + 48);
            let end = start + read64(bytes, h + 40) as usize;
            assert_eq!(&bytes[start..end], section.bytes);
            let n = read32(bytes, h + 60);
            let rel = read32(bytes, h + 56);
            assert_eq!(n, section.address_offsets.len());
            assert_eq!(rel == 0, n == 0);
            let mut fields = Vec::new();
            for (j, &off) in section.address_offsets.iter().rev().enumerate() {
                assert_eq!(read32(bytes, rel + j * 8), off as usize);
                assert_eq!(read32(bytes, rel + j * 8 + 4), 0x0600_0001);
                fields.push(read64(bytes, start + off as usize));
            }
            match section.name {
                "debug_line" => assert_eq!(fields, [main, helper, api]),
                "debug_info" => assert_eq!(fields, [main, helper, api, api]),
                "debug_abbrev" => assert!(fields.is_empty()),
                name => panic!("{name}"),
            }
        }
    }
}

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
#[test]
fn apple_tools_read_and_link_debug_object() {
    use std::process::Command;

    fn run(cmd: &mut Command) -> String {
        let output = cmd.output().unwrap();
        assert!(
            output.status.success(),
            "{cmd:?}: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        String::from_utf8(output.stdout).unwrap()
    }

    let (obj, _, addresses) = fixture(ApplePlatform::MacOS);
    let tmp = run(Command::new("mktemp").args(["-d", "-t", "word-macho"]));
    let dir = std::path::Path::new(tmp.trim_end());
    let path = dir.join("sample.o");
    let exe = dir.join("sample");
    fs::write(&path, obj.bytes).unwrap();
    let nm = run(Command::new("nm").arg(&path));
    let lines = run(Command::new("dwarfdump").arg("--debug-line").arg(&path));
    run(Command::new("cc").arg(&path).arg("-o").arg(&exe));
    let result = run(&mut Command::new(exe));
    fs::remove_dir_all(dir).unwrap();
    assert_eq!(result, "word\n");
    assert!(lines.contains("sample.word"), "{lines}");
    for ((symbol, line), address) in [("T _api", "2"), ("t _helper", "4"), ("T _main", "6")]
        .into_iter()
        .zip(addresses)
    {
        assert!(
            nm.lines().any(|s| s == format!("{address:016x} {symbol}")),
            "{nm}"
        );
        let pc = format!("0x{address:016x}");
        assert!(
            lines.lines().any(|row| {
                let mut fields = row.split_whitespace();
                fields.next() == Some(&pc)
                    && fields.next() == Some(line)
                    && fields.nth(1) == Some("1")
                    && !row.contains("end_sequence")
            }),
            "{lines}"
        );
    }
}
