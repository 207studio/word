use std::collections::BTreeMap;
use std::fs;
use std::process::Command;

fn build(target: &str, debug: bool) -> Vec<u8> {
    let app = "import \"math.word\";\nfn main() -> i64 eff { os } {\n    let input = os.argc()\n    let result = bump(input)\n    ret result\n}\n";
    let math = "\n\npub fn bump(value: i64) -> i64 {\n    let scaled = wrapping_mul(value, 37)\n    ret wrapping_add(scaled, 4)\n}\n";
    compile_fixture("basic", target, debug, true, app, math)
}

fn compile_fixture(
    label: &str,
    target: &str,
    debug: bool,
    release: bool,
    app: &str,
    math: &str,
) -> Vec<u8> {
    let dir = std::env::temp_dir().join(format!(
        "word-locals-{}-{target}-{label}",
        std::process::id()
    ));
    fs::create_dir_all(&dir).unwrap();
    fs::write(dir.join("app.word"), app).unwrap();
    fs::write(dir.join("math.word"), math).unwrap();
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_wordc"));
    cmd.current_dir(&dir)
        .env_remove("WORD_STD")
        .args(["build", "app.word", "--no-cache", "-o", "app"])
        .arg(format!("--target={target}"));
    if release {
        cmd.arg("--release");
    }
    if debug {
        cmd.arg("-g");
    }
    let output = cmd.output().unwrap();
    assert!(output.status.success(), "{output:?}");
    let path = dir.join("app");
    if debug && cfg!(target_os = "macos") {
        for flag in ["--verify", "--debug-info"] {
            let output = Command::new("dwarfdump")
                .arg(flag)
                .arg(&path)
                .output()
                .unwrap();
            assert!(output.status.success(), "{output:?}");
            if flag == "--debug-info" {
                let dump = String::from_utf8(output.stdout).unwrap();
                let reg = if target == "macos-arm64" {
                    "DW_OP_reg29"
                } else {
                    "DW_OP_reg6"
                };
                for field in [
                    "DW_TAG_subprogram",
                    "DW_TAG_variable",
                    "DW_TAG_formal_parameter",
                    "DW_AT_location",
                    "DW_OP_fbreg -",
                    reg,
                ] {
                    assert!(dump.contains(field), "{field}: {dump}");
                }
                for field in [
                    "DW_TAG_inlined_subroutine",
                    "DW_AT_abstract_origin",
                    "DW_AT_call_file",
                    "DW_AT_call_line",
                ] {
                    assert_eq!(dump.contains(field), release, "{field}: {dump}");
                }
                if label == "basic" {
                    assert!(
                        dump.contains("\"scaled\"") && dump.contains("\"bump\""),
                        "{dump}"
                    );
                }
            }
        }
    }
    let bytes = fs::read(path).unwrap();
    if cfg!(target_os = "macos") && debug && label == "basic" && target == "linux-x64" {
        let entries = dies(&bytes);
        let inline = entries.values().find(|d| d.tag == 0x1d).unwrap();
        let end = number(inline.attrs[&0x11]) + number(inline.attrs[&0x12]);
        let result = entries
            .values()
            .find(|d| d.tag == 0x34 && d.attrs[&3] == b"result\0")
            .unwrap();
        let disp = result.attrs[&2][1] | 0x80;
        let store = end
            + bytes[end..]
                .windows(7)
                .position(|op| {
                    op[1] == 0x8d && op[2] & 0xc7 == 0x45 && op[3] == disp && op[5] == 0x89
                })
                .unwrap()
            + 4;
        let lookup = Command::new("dwarfdump")
            .arg("--lookup")
            .arg(format!("{store:#x}"))
            .arg(dir.join("app"))
            .output()
            .unwrap();
        let dump = String::from_utf8(lookup.stdout).unwrap();
        assert!(
            lookup.status.success() && dump.contains("app.word', line 4,"),
            "{dump}"
        );
    }
    fs::remove_dir_all(dir).unwrap();
    bytes
}

fn number(bytes: &[u8]) -> usize {
    bytes.iter().rev().fold(0, |n, b| (n << 8) | *b as usize)
}

fn section<'a>(elf: &'a [u8], name: &str) -> &'a [u8] {
    let start = number(&elf[40..48]);
    let headers = &elf[start..start + 64 * number(&elf[60..62])];
    let data = |h: &[u8]| {
        let start = number(&h[24..32]);
        &elf[start..start + number(&h[32..40])]
    };
    let names = data(&headers[number(&elf[62..64]) * 64..]);
    data(
        headers
            .as_chunks::<64>()
            .0
            .iter()
            .find(|h| names[number(&h[..4])..].split(|b| *b == 0).next() == Some(name.as_bytes()))
            .unwrap(),
    )
}

struct Die<'a> {
    tag: u8,
    parent: usize,
    attrs: BTreeMap<u8, &'a [u8]>,
}

fn dies(elf: &[u8]) -> BTreeMap<usize, Die<'_>> {
    let mut abbrev = section(elf, ".debug_abbrev");
    let mut forms = BTreeMap::new();
    while abbrev[0] != 0 {
        let mut fields = Vec::new();
        let (code, tag, children) = (abbrev[0], abbrev[1], abbrev[2]);
        abbrev = &abbrev[3..];
        while abbrev[..2] != [0, 0] {
            fields.push((abbrev[0], abbrev[1]));
            abbrev = &abbrev[2..];
        }
        forms.insert(code, (tag, children, fields));
        abbrev = &abbrev[2..];
    }
    let info = section(elf, ".debug_info");
    assert_eq!(number(&info[..4]) + 4, info.len());
    assert_eq!(&info[4..11], &[4, 0, 0, 0, 0, 0, 8]);
    let mut offset = 11;
    let mut stack = vec![];
    let mut result = BTreeMap::new();
    while offset < info.len() {
        let id = offset;
        let code = info[offset];
        offset += 1;
        if code == 0 {
            stack.pop().unwrap();
            continue;
        }
        let (tag, children, fields) = &forms[&code];
        let mut attrs = BTreeMap::new();
        for &(attr, form) in fields {
            let len = match form {
                1 | 7 => 8,
                8 => info[offset..].iter().position(|b| *b == 0).unwrap() + 1,
                0xb => 1,
                0xf => info[offset..].iter().position(|b| b & 0x80 == 0).unwrap() + 1,
                0x13 | 0x17 => 4,
                0x18 => {
                    offset += 1;
                    info[offset - 1] as usize
                }
                _ => panic!("unexpected form {form}"),
            };
            attrs.insert(attr, &info[offset..offset + len]);
            offset += len;
        }
        result.insert(
            id,
            Die {
                tag: *tag,
                parent: *stack.last().unwrap_or(&0),
                attrs,
            },
        );
        if *children != 0 {
            stack.push(id);
        }
    }
    assert!(stack.is_empty());
    result
}

#[test]
fn fast_debug_preserves_indirect_parameters_and_narrow_types() {
    let app = "import \"math.word\"\nfn main() -> i64 { let p = Point { x: 12 } let byte: u8 = 10 ret first(p, byte) }";
    let math = "struct Point { x: i64 } fn first(view p: Point, value: u8) -> i64 { let total = wrapping_add(p.x, value as i64) ret total }";
    let bytes = compile_fixture("indirect", "linux-x64", true, false, app, math);
    let entries = dies(&bytes);
    assert!(entries.values().all(|d| d.tag != 0x1d));
    let parameter = entries
        .values()
        .find(|d| d.tag == 5 && d.attrs[&3] == b"p\0")
        .unwrap();
    assert_eq!(parameter.attrs[&2].first(), Some(&0x91));
    assert_eq!(parameter.attrs[&2].last(), Some(&0x06));
    let ty = &entries[&number(parameter.attrs[&0x49])];
    assert_eq!((ty.tag, ty.attrs[&3]), (0x13, b"Point\0".as_slice()));
    let local = entries
        .values()
        .find(|d| d.tag == 0x34 && d.attrs[&3] == b"byte\0")
        .unwrap();
    let byte = &entries[&number(local.attrs[&0x49])];
    assert_eq!(byte.attrs[&3], b"u8\0");
    assert_eq!(byte.attrs[&0xb], [1]);
    assert_eq!(byte.attrs[&0x3e], [7]);
}

#[test]
fn repeated_nested_inlines_have_distinct_ranges_and_call_sites() {
    let app = format!("import \"math.word\"\n{}fn main() -> i64 eff {{ os }} {{\nlet a = outer(os.argc())\nlet b = outer(a)\nret b\n}}", "\n".repeat(125));
    let math = "fn inner(x: i64) -> i64 { let scaled = wrapping_mul(x, 37) ret wrapping_add(scaled, 4) }\nfn outer(arg: i64) -> i64 {\n let y = inner(arg)\n ret wrapping_add(y, arg)\n}";
    let bytes = compile_fixture("nested", "linux-x64", true, true, &app, math);
    let entries = dies(&bytes);
    let main = entries
        .iter()
        .find(|(_, d)| d.tag == 0x2e && d.attrs[&3] == b"main\0")
        .unwrap()
        .0;
    let callers: Vec<_> = entries
        .iter()
        .filter(|(_, d)| d.parent == *main && d.tag == 0x1d)
        .collect();
    assert_eq!(callers.len(), 2);
    let mut end = 0;
    for (i, (id, frame)) in callers.into_iter().enumerate() {
        let start = number(frame.attrs[&0x11]);
        assert!(start >= end);
        end = start + number(frame.attrs[&0x12]);
        assert_eq!(frame.attrs[&0x59], [128 + i as u8, 1]);
        assert_eq!(frame.attrs[&0x58], [1]);
        let inner = entries
            .values()
            .find(|d| d.parent == *id && d.tag == 0x1d)
            .unwrap();
        assert_eq!(entries[&number(inner.attrs[&0x31])].attrs[&3], b"inner\0");
        assert_eq!(inner.attrs[&0x59], [3]);
        assert_eq!(inner.attrs[&0x58], [2]);
        let pc = number(inner.attrs[&0x11]);
        assert!(pc >= start && pc + number(inner.attrs[&0x12]) <= end);
    }
}

#[test]
fn elf_frame_slots_and_inline_origin_resolve_inside_the_caller() {
    let bytes = build("linux-x64", true);
    let entries = dies(&bytes);
    let (id, inline) = entries.iter().find(|(_, die)| die.tag == 0x1d).unwrap();
    let caller = &entries[&inline.parent];
    assert_eq!(caller.tag, 0x2e);
    assert_eq!(caller.attrs[&3], b"main\0");
    assert_eq!(caller.attrs[&0x40], [0x56]);
    let origin = &entries[&number(inline.attrs[&0x31])];
    assert_eq!(origin.tag, 0x2e);
    assert_eq!(origin.attrs[&3], b"bump\0");
    assert_eq!(inline.attrs[&0x59], [4]);
    assert_eq!(inline.attrs[&0x58], [1]);
    let low = number(inline.attrs[&0x11]);
    let size = number(inline.attrs[&0x12]);
    let start = number(caller.attrs[&0x11]);
    assert!(size > 0 && low >= start && low + size <= start + number(caller.attrs[&0x12]));
    let mut offsets = std::collections::BTreeSet::new();
    for (parent, tag, name) in [
        (*id, 5, "value"),
        (*id, 0x34, "scaled"),
        (inline.parent, 0x34, "input"),
        (inline.parent, 0x34, "result"),
    ] {
        let local = entries
            .values()
            .find(|d| {
                d.parent == parent && d.tag == tag && d.attrs[&3] == format!("{name}\0").as_bytes()
            })
            .unwrap();
        let ty = &entries[&number(local.attrs[&0x49])];
        assert_eq!(ty.tag, 0x24);
        assert_eq!(ty.attrs[&3], b"i64\0");
        assert_eq!(ty.attrs[&0xb], [8]);
        assert_eq!(ty.attrs[&0x3e], [5]);
        let expr = local.attrs[&2];
        assert_eq!(expr[0], 0x91);
        assert!((64..128).contains(&expr[1]));
        assert!(offsets.insert(expr[1]));
        let code = if parent == *id {
            &bytes[low..low + size]
        } else {
            &bytes[start..start + number(caller.attrs[&0x12])]
        };
        let displacement = expr[1] | 0x80;
        assert!(
            code.windows(3)
                .any(|op| op[0] == 0x8d && op[1] & 0xc7 == 0x45 && op[2] == displacement),
            "missing RBP-relative LEA for {name}"
        );
    }
    let plain = build("linux-x64", false);
    assert!(!plain.windows(11).any(|w| w == b".debug_info"));
}

#[cfg(target_os = "macos")]
#[test]
fn linked_macho_has_relocated_inline_frames() {
    build("macos-arm64", true);
    assert!(!build("macos-arm64", false)
        .windows(12)
        .any(|w| w == b"__debug_info"));
}

#[test]
fn split_inline_ranges_share_parameter_and_local_locations() {
    let app = "fn choose(x: i64) -> i64 { let z = wrapping_add(x, 3) if x == 0 { ret 1 } ret z }
fn main() -> i64 eff { os } { let y = choose(os.argc()) if y == 1 { ret 2 } ret y }";
    let bytes = compile_fixture("split", "linux-x64", true, true, app, "");
    let entries = dies(&bytes);
    let frames: Vec<_> = entries.iter().filter(|(_, d)| d.tag == 0x1d).collect();
    assert!(frames.len() >= 2);
    for (tag, name) in [(5, b"x\0"), (0x34, b"z\0")] {
        let locations: std::collections::BTreeSet<_> = frames
            .iter()
            .map(|(id, _)| {
                entries
                    .values()
                    .find(|d| d.parent == **id && d.tag == tag && d.attrs[&3] == name)
                    .unwrap()
                    .attrs[&2]
            })
            .collect();
        assert_eq!(locations.len(), 1);
    }
}

#[test]
fn explicit_drop_owns_self_and_locals() {
    let app = "struct T { id: i64 }
drop T(self) eff { io } { let n = self.id; io.println(n); }
fn main() -> i64 eff { io } { let t = T { id: 5 };
ret t.id; }";
    let fallthrough = app
        .replace(" -> i64", "")
        .replace("let t", "\nlet t")
        .replace("ret t.id;", "");
    for (release, source) in [(false, app), (true, app), (true, fallthrough.as_str())] {
        let bytes = compile_fixture("drop", "linux-x64", true, release, source, "");
        let entries = dies(&bytes);
        let (id, frame) = entries
            .iter()
            .find(|(_, d)| {
                if release {
                    d.tag == 0x1d && entries[&number(d.attrs[&0x31])].attrs[&3] == b"drop$T\0"
                } else {
                    d.tag == 0x2e && d.attrs[&3] == b"drop$T\0"
                }
            })
            .unwrap();
        if release {
            assert_eq!(frame.attrs[&0x59], [4]);
        }
        let receiver = entries
            .values()
            .find(|d| d.parent == *id && d.tag == 5 && d.attrs[&3] == b"self\0")
            .unwrap();
        assert_eq!(receiver.attrs[&2].last(), Some(&6));
        assert!(entries
            .values()
            .any(|d| d.parent == *id && d.tag == 0x34 && d.attrs[&3] == b"n\0"));
        assert!(!entries.values().any(|d| d.tag == 0x34
            && d.attrs[&3] == b"n\0"
            && entries[&d.parent].attrs.get(&3) == Some(&b"main\0".as_slice())));
    }
}
