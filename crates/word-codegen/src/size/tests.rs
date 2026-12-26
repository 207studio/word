use super::*;
use crate::{aarch64, macho64, pe64, wasm::CodegenWasm, x64::CodegenX64};
use word_ir::live::capture;
use word_ir_lower::{compile_to_ir, LowerOptions};
use word_parse::{lexer::tokenize, parser::Parser};

const MINIMAL: &str = "fn main() -> i64 { ret 42 }";
const PRINT: &str = r#"fn main() -> i64 eff { io } { io.println("abc") ret 0 }"#;
const ALLOC: &str = "fn main() -> i64 eff { mem } { let p = mem.alloc(16); let q = mem.realloc(p, 16, 32); mem.free(q, 32); ret 0; }";

fn artifact(src: &str, target: &str, kind: &str) -> (Vec<u8>, RuntimePlan) {
    let program = Parser::new(tokenize(src).unwrap()).parse_program().unwrap();
    let ir = compile_to_ir(
        &program,
        LowerOptions {
            keep_pub_exports: kind != "executable",
        },
    )
    .unwrap();
    let emit = || match target {
        "linux-x64" if kind == "object" => CodegenX64::compile_ir_to_elf_object_bytes(&ir),
        "linux-x64" => CodegenX64::compile_ir_to_elf_bytes(&ir),
        "baremetal-x64" => CodegenX64::compile_ir_to_baremetal_bytes(&ir),
        "macos-arm64" => {
            macho64::compile_ir_to_macho_arm64_bytes(&ir, macho64::ApplePlatform::MacOS)
        }
        "ios-arm64" => macho64::compile_ir_to_macho_arm64_bytes(&ir, macho64::ApplePlatform::IOS),
        "linux-arm64" | "android-arm64" => aarch64::compile_ir_to_elf_arm64_bytes(&ir),
        "windows-x64" => pe64::compile_ir_to_pe64_bytes(&ir),
        "wasm32" => CodegenWasm::compile_ir_to_wasm_bytes(&ir),
        _ => unreachable!(),
    };
    let (bytes, plan) = capture(true, emit);
    let bytes = bytes.unwrap();
    assert_eq!(bytes, emit().unwrap());
    let plan = plan.unwrap();
    let json = report(&plan, target, kind, &bytes, None)
        .unwrap_or_else(|error| panic!("{target} {kind} {src}: {error}"));
    assert!(
        json.contains(r#""unattributed_word_bytes":0"#)
            && json.contains(r#""dead_runtime_bytes":0"#)
    );
    if plan.planned.is_empty() {
        assert!(json.contains(r#""dead_runtime_ratio":null"#));
    }
    (bytes, plan)
}

#[test]
fn byte_ledger_tracks_each_file_format_without_altering_output() {
    for (target, kind) in [
        ("linux-x64", "object"),
        ("linux-x64", "executable"),
        ("windows-x64", "executable"),
        ("macos-arm64", "object"),
        ("ios-arm64", "object"),
        ("linux-arm64", "executable"),
        ("android-arm64", "executable"),
    ] {
        for src in [MINIMAL, PRINT, ALLOC] {
            artifact(src, target, kind);
        }
    }
    artifact(MINIMAL, "baremetal-x64", "executable");
    artifact(
        r#"pub extern "C" fn named(n:i64) -> i64 { ret n; } fn main() -> i64 eff { io } { io.println("abc"); ret 0; }"#,
        "windows-x64",
        "executable",
    );
    for src in [
        MINIMAL,
        ALLOC,
        r#"extern "C" fn host(x: i64) -> i64; pub extern "C" fn adapter(x: i64) -> i64 eff { ffi } { ret host(x); }"#,
    ] {
        artifact(src, "wasm32", "wasm_module");
    }
}

#[test]
fn validates_pal_page_global_and_its_export_index() {
    let src = r#"pub extern "C" fn word_pal_v1_step(inout page: [i64; 8192]) -> i64 {
        let s = slice.from_str("hello");
        page[8191] = s[0];
        ret 0;
    }"#;
    let (bytes, plan) = artifact(src, "wasm32", "wasm_module");
    let name = crate::pal::PalSchemaV1::PAGE_GLOBAL;
    let global = plan.spans.iter().find(|span| span.owner == name).unwrap();
    let memory_tag = bytes
        .windows(6)
        .position(|value| value == b"memory")
        .unwrap()
        + 6;
    let export = bytes
        .windows(name.len())
        .position(|value| value == name.as_bytes())
        .unwrap()
        + name.len();
    for (site, mask) in [
        (global.start + 1, 1),
        (global.start + 3, 1),
        (global.start + 3, 8),
        (global.start + 3, 16),
        (export, 1),
        (export + 1, 1),
        (memory_tag, 2),
    ] {
        let mut corrupt = bytes.clone();
        corrupt[site] ^= mask;
        assert!(
            report(&plan, "wasm32", "wasm_module", &corrupt, None).is_err(),
            "site {site}"
        );
    }
}

#[test]
fn validates_wasm_memory_ownership_and_global_indices() {
    let (mut bytes, plan) = artifact(ALLOC, "wasm32", "wasm_module");
    let mut missing = plan.clone();
    missing.spans.retain(|s| s.section != "memory");
    assert!(report(&missing, "wasm32", "wasm_module", &bytes, None).is_err());
    let site = plan
        .spans
        .iter()
        .flat_map(|s| &s.relocations)
        .find(|r| r.target == "$heap_top")
        .unwrap()
        .offset;
    bytes[site + 1] ^= 1;
    assert!(report(&plan, "wasm32", "wasm_module", &bytes, None).is_err());
}

#[test]
fn unreachable_extra_helper_cannot_validate_even_if_planned() {
    let (mut bytes, mut plan) = artifact(MINIMAL, "baremetal-x64", "executable");
    let start = bytes.len();
    bytes.push(0xc3);
    plan.span(".text", start, start + 1, "$extra", SpanKind::Helper);
    plan.planned.insert("$extra".into());
    let error = report(&plan, "baremetal-x64", "executable", &bytes, None).unwrap_err();
    assert!(error.contains("1 dead runtime bytes"), "{error}");
}

#[test]
fn rejects_missing_bytes_imports_and_incorrect_final_fixups() {
    for (target, kind) in [
        ("linux-x64", "object"),
        ("windows-x64", "executable"),
        ("macos-arm64", "object"),
        ("wasm32", "wasm_module"),
    ] {
        let (bytes, plan) = artifact(if target == "wasm32" { ALLOC } else { PRINT }, target, kind);
        let mut missing = plan.clone();
        missing.spans.retain(|s| s.kind != SpanKind::Helper);
        assert!(report(&missing, target, kind, &bytes, None).is_err());
        let mut missing = plan.clone();
        missing.imports.insert("$phantom".into());
        assert!(report(&missing, target, kind, &bytes, None).is_err());
        let mut damaged = bytes.clone();
        let at = plan
            .spans
            .iter()
            .flat_map(|s| &s.relocations)
            .find(|r| plan.planned.contains(&r.target))
            .unwrap()
            .offset;
        damaged[at] ^= 1;
        assert!(report(&plan, target, kind, &damaged, None).is_err());
    }
}

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
#[test]
fn linked_text_and_imports_match_the_object_after_relocation() {
    let (object, plan) = artifact(PRINT, "macos-arm64", "object");
    let dir = std::env::temp_dir().join(format!("word-link-ledger-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let source = dir.join("print.o");
    let output = dir.join("print");
    std::fs::write(&source, &object).unwrap();
    let status = std::process::Command::new("cc")
        .arg(&source)
        .arg("-o")
        .arg(&output)
        .status()
        .unwrap();
    assert!(status.success());
    let bytes = std::fs::read(&output).unwrap();
    std::fs::remove_file(&output).unwrap();
    std::fs::remove_file(&source).unwrap();
    std::fs::remove_dir(dir).unwrap();
    let json = report(&plan, "macos-arm64", "executable", &bytes, Some(&object)).unwrap();
    assert!(json.contains(r#""object":{"format":"macho""#));
    assert!(json.contains(r#""linker_removed_bytes":0"#));
}

#[test]
fn macho_constant_relocations_must_reference_the_same_symbol() {
    let (mut bytes, plan) = artifact(
        r#"fn main() -> i64 eff { io } { io.println("abc") io.println("xyz") ret 0 }"#,
        "macos-arm64",
        "object",
    );
    let image = Image::read(&bytes, "macos-arm64", &plan).unwrap();
    let relocs = image
        .sections
        .iter()
        .find(|s| s.name == "__text.relocations")
        .unwrap();
    let pageoff = (relocs.start + 4..relocs.end)
        .step_by(8)
        .find(|i| bytes[i + 3] == 0x4c)
        .unwrap();
    bytes[pageoff] ^= 1;
    assert!(report(&plan, "macos-arm64", "object", &bytes, None)
        .unwrap_err()
        .contains("PAGE21/PAGEOFF12"));
}
