use word_ast::ast::{ExprKind, StmtKind, Type};

use crate::dce::eliminate_dead_code;
use crate::resolve::ResolvedWorkspace;
use crate::test_support::TempDir;
use crate::PkgErrorCode;

#[test]
fn single_source_uses_one_overlay_for_std_selection_and_diagnostic_ranges() {
    let dir = TempDir::new("std_overlay");
    let original = "fn original() {}\n";
    let broken = "\u{feff}use std_core::*;\r\nfn f() -> i64 { ret (1 }\r\n";
    dir.write("entry.word", original);
    let entry = dir.path().join("entry.word");
    let std = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../std/word-std");
    let resolve = |text: &str| ResolvedWorkspace::from_single_source(&entry, "wasm32", &std, text);
    let error = resolve(broken).unwrap_err();
    assert_eq!(error.code, PkgErrorCode::ParseError);
    assert_eq!(error.file.as_deref(), entry.to_str());
    assert_eq!((error.line, error.col), (Some(2), Some(24)));
    assert_eq!(error.edits.len(), 1);
    let edit = &error.edits[0];
    let at = broken.find("1 }").unwrap() + 1;
    assert_eq!((edit.start_byte, edit.end_byte), (at, at));
    assert_eq!((edit.start_line, edit.start_col), (2, 23));
    assert_eq!(edit.source_sha256, word_hash::sha256_hex(broken.as_bytes()));
    assert_eq!(edit.file, entry.to_str().unwrap());
    assert_eq!(edit.applicability, word_ast::Applicability::Certain);
    let mut fixed = broken.to_owned();
    fixed.insert_str(at, &edit.replacement);
    let ws = resolve(&fixed).unwrap();
    assert_eq!(ws.graph.target, "wasm32");
    assert!(ws.crates.contains_key("std-core"));
    let files = &ws.crates["root"].source_files;
    assert_eq!(files.len(), 1);
    assert_eq!(files[0].1, entry);
    let snapshot = ws.source_map.snapshot(files[0].0).unwrap();
    assert_eq!(snapshot.text().as_ref(), fixed);
    assert_eq!(std::fs::read_to_string(&entry).unwrap(), original);
    assert_eq!(std::fs::read_dir(dir.path()).unwrap().count(), 1);
}

#[test]
fn workspace_overlay_resolves_callers_and_rejects_unselected_sources() {
    let dir = TempDir::new("caller_overlay");
    let original = "pub fn value() -> i64 { ret (1 }\n";
    crate::test_support::two_crate_ws(&dir, original, "fn main() -> i64 { ret dep::value() }\n");
    let entry = dir.path().join("dep/src/lib.word");
    let resolve = |file: &std::path::Path, text: &str| {
        ResolvedWorkspace::load_with_source(dir.path(), "macos-arm64", None, file, text)
    };
    let fixed = "pub fn value() -> i64 { ret (1) }\n";
    let ws = resolve(&entry, fixed).unwrap();
    let file_id = ws.crates["dep"].source_files[0].0;
    assert_eq!(
        ws.source_map.snapshot(file_id).unwrap().text().as_ref(),
        fixed
    );
    assert_eq!(
        resolve(&entry, "pub fn renamed() -> i64 { ret 1 }")
            .unwrap_err()
            .code,
        PkgErrorCode::UnresolvedSymbol
    );
    dir.write("dep/src/lib.word", fixed);
    dir.write("ignored.word", original);
    assert_eq!(
        resolve(&dir.path().join("ignored.word"), fixed)
            .unwrap_err()
            .code,
        PkgErrorCode::InvalidEntry
    );
    assert_eq!(
        std::fs::read_to_string(dir.path().join("ignored.word")).unwrap(),
        original
    );
}

#[test]
fn manifest_errors_keep_their_location_without_proposing_source_edits() {
    let dir = TempDir::new("unmapped_manifest");
    dir.write("Word.toml", "[workspace]\nmembers = [true]\n");
    let error = ResolvedWorkspace::load(dir.path()).unwrap_err();
    assert_eq!(error.code, PkgErrorCode::ManifestParse);
    assert!(error.edits.is_empty());
    assert_eq!(error.file.as_deref(), dir.path().join("Word.toml").to_str());
}

#[test]
fn test_dce_strips_100_unused_functions_and_types() {
    let td = TempDir::new("dce_100");
    td.write("Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    td.write("crates/big-lib/Word.toml", "[crate]\nname = \"big-lib\"\n");

    let mut lib_src = String::new();
    lib_src.push_str("pub const USED_C: i64 = 7;\n");
    lib_src.push_str("pub const DEAD_C: i64 = 999;\n");
    lib_src.push_str("pub struct UsedStruct { v: i64 }\n");
    lib_src.push_str("pub struct DeadStruct { v: i64 }\n");
    lib_src.push_str("pub enum UsedEnum { Ok = 1 }\n");
    lib_src.push_str("pub enum DeadEnum { Never = 2 }\n");
    lib_src.push_str("fn used_leaf(u: UsedStruct) -> i64 { ret u.v + USED_C }\n");
    lib_src.push_str(
        "pub fn used_entry() -> i64 { let e: UsedEnum = UsedEnum::Ok; let s: UsedStruct = UsedStruct { v: 3 }; match e { UsedEnum::Ok => { ret used_leaf(s) } _ => { ret 0 } } }\n",
    );
    for i in 0..100 {
        lib_src.push_str(&format!(
            "pub fn unused_fn_{i}(x: i64) -> i64 {{ let d: DeadStruct = DeadStruct {{ v: x + DEAD_C }}; let de: DeadEnum = DeadEnum::Never; match de {{ DeadEnum::Never => {{ ret d.v }} _ => {{ ret 0 }} }} }}\n",
            i = i
        ));
    }
    td.write("crates/big-lib/src/lib.word", &lib_src);

    td.write(
        "crates/tiny-bin/Word.toml",
        "[package]\nname = \"tiny-bin\"\nkind = \"bin\"\ndeps = [\"big-lib\"]\n",
    );
    td.write(
        "crates/tiny-bin/src/main.word",
        "fn main() -> i64 { ret big_lib::used_entry() }\n",
    );

    let ws = ResolvedWorkspace::load(td.path()).unwrap();
    let mut linked = ws.linked_program("tiny-bin", "linux-x64").unwrap();
    assert_eq!(linked.functions.len(), 103); // main + used_entry + used_leaf + 100 unused

    let stats = eliminate_dead_code(&mut linked, &["main"]);
    assert_eq!(stats.functions_before, 103);
    assert_eq!(stats.functions_after, 3);
    assert_eq!(stats.functions_removed, 100);
    assert_eq!(stats.structs_after, 1);
    assert_eq!(stats.structs_removed, 1);
    assert_eq!(stats.enums_after, 1);
    assert_eq!(stats.enums_removed, 1);
    assert_eq!(stats.consts_after, 1);
    assert_eq!(stats.consts_removed, 1);

    let surviving_fns: Vec<&str> = linked.functions.iter().map(|f| f.name.as_str()).collect();
    assert_eq!(
        surviving_fns,
        vec!["big_lib__used_leaf", "big_lib__used_entry", "main"]
    );
}

#[test]
fn float_const_casts_with_std_core_preserve_full_u64_range() {
    let dir = TempDir::new("float_std");
    let source = r#"
use std_core::*;
const U: u64 = 9223372036854775808.0 as u64;
const U2: u64 = 18446744073709549568.0 as u64;
const U3: u64 = (9223372036854775808.0 as f32) as u64;
const X: i64 = 42.0 as i64;
const Y: u64 = 42.0 as u64;
const N: i8 = (-5.0) as i8;
const DELTA: u64 = U2 - U;
fn main() -> i64 { ret X }
"#;
    dir.write("entry.word", source);
    let std = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../std/word-std");
    let ws = ResolvedWorkspace::from_single_source(
        &dir.path().join("entry.word"),
        "wasm32",
        &std,
        source,
    )
    .unwrap();
    let hir = word_hir::build_hir(&ws.crates["root"].verify_program);
    assert!(hir.errors.is_empty(), "{:?}", hir.errors);
    for (name, expected) in [
        ("U", 1_i128 << 63),
        ("U2", (1_i128 << 64) - 2048),
        ("U3", 1_i128 << 63),
        ("X", 42),
        ("Y", 42),
        ("N", -5),
        ("DELTA", (1_i128 << 63) - 2048),
    ] {
        assert_eq!(hir.consts.get_i128("root", name), Some(expected), "{name}");
    }
}

#[test]
fn float_consts_round_at_declarations_casts_and_operations_across_crates() {
    let dir = TempDir::new("float_workspace");
    crate::test_support::two_crate_ws(
        &dir,
        "pub const F: f64 = 10.0; pub const SINGLE: f32 = 16777217.0;",
        r#"
use dep::F;
const I: i64 = F as i64;
const N: i64 = LOCAL as i64;
const LOCAL: f64 = 2.9;
const ARITH: i64 = ((F + 1.0) * 2.0 / 4.0 - 6.75) as i64;
const SINGLE: i64 = dep::SINGLE as i64;
const STEP: i64 = ((dep::SINGLE + 1.0) - 16777216.0) as i64;
const DOUBLE: i64 = ((dep::SINGLE as f64) + 1.0) as i64;
const ROUNDED: i64 = (16777219 as f32) as i64;
const ZERO: u8 = (-0.9) as u8;
const MIN: i8 = (-128.9) as i8;
const MAX: u8 = 255.9 as u8;
fn main() -> i64 { let a: [i64; N] = [0; 2]; ret I }
"#,
    );
    let ws = ResolvedWorkspace::load(dir.path()).unwrap();
    let app = &ws.crates["app"].own_program;
    for (name, expected) in [
        ("I", 10),
        ("N", 2),
        ("ARITH", -1),
        ("SINGLE", 16777216),
        ("STEP", 0),
        ("DOUBLE", 16777217),
        ("ROUNDED", 16777220),
        ("ZERO", 0),
        ("MIN", -128),
        ("MAX", 255),
    ] {
        let decl = app
            .consts
            .iter()
            .find(|c| c.name == format!("app__{name}"))
            .unwrap();
        assert!(
            matches!(decl.value.kind, ExprKind::Int(n) if n == expected),
            "{decl:?}"
        );
    }
    let StmtKind::Let { ty, .. } = &app.functions[0].body[0].kind else {
        panic!()
    };
    assert_eq!(*ty, Type::Array(Box::new(Type::I64), 2));
}

#[test]
fn invalid_float_casts_reach_verification_without_substituting_a_value() {
    let dir = TempDir::new("float_deferred");
    crate::test_support::two_crate_ws(
        &dir,
        "pub const BAD: u8 = 300.5 as u8;",
        r#"
const NAN_I: i64 = (0.0 / 0.0) as i64;
const INF: i64 = (1.0 / 0.0) as i64;
const BIG: i64 = 9223372036854775808.0 as i64;
const BIG_U: u64 = 18446744073709551616.0 as u64;
const NEG: u8 = (-1.0) as u8;
const NEXT: i64 = dep::BAD as i64;
fn main() -> i64 { ret 0 }
"#,
    );
    let ws = ResolvedWorkspace::load(dir.path()).unwrap();
    let decls = &ws.crates["app"].verify_program.consts;
    assert_eq!(decls.len(), 7);
    for c in decls {
        assert!(matches!(c.value.kind, ExprKind::Cast(..)), "{c:?}");
    }
}

#[test]
fn invalid_float_cast_cannot_supply_an_array_length_or_range_bound() {
    let dir = TempDir::new("float_length");
    for usage in [
        "fn main() -> i64 { let a: [u8; BAD] = [0; 127]; ret 0 }",
        "fn main() -> i64 { let a: [u8; 127] = [0; BAD]; ret 0 }",
        "type Limit = i64{0..=BAD} fn main() -> i64 { ret 0 }",
        "fn main() -> i64 { let a: [u8; dep::BAD] = [0; 127]; ret 0 }",
        "const NEG: i8 = (-1000.0) as i8; fn main() -> i64 { let a: [u8; NEG] = [0; 1]; ret 0 }",
        "const COUNT: i64 = BAD as i64; fn main() -> i64 { let a: [u8; COUNT] = [0; 127]; ret 0 }",
    ] {
        crate::test_support::two_crate_ws(
            &dir,
            "pub const BAD: i8 = 1000.0 as i8;",
            &format!("const BAD: i8 = 1000.0 as i8;\n{usage}"),
        );
        let err = ResolvedWorkspace::load(dir.path()).unwrap_err();
        assert_eq!(err.code, PkgErrorCode::ConstEval, "{usage}: {err:?}");
    }
}

#[test]
fn test_checked_const_eval_rejects_overflow_and_cycles() {
    let td = TempDir::new("const_overflow");
    td.write("Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    td.write("crates/c/Word.toml", "[crate]\nname = \"c\"\n");
    td.write(
        "crates/c/src/lib.word",
        "pub const BOOM: i64 = 9223372036854775807 + 1;\npub fn f() -> i64 { ret 0 }\n",
    );
    let err = ResolvedWorkspace::load(td.path()).unwrap_err();
    assert_eq!(err.code, PkgErrorCode::ConstEval);

    td.write(
        "crates/c/src/lib.word",
        "const A: i64 = B + 1;\nconst B: i64 = A + 1;\npub fn f() -> i64 { ret 0 }\n",
    );
    let err2 = ResolvedWorkspace::load(td.path()).unwrap_err();
    assert_eq!(err2.code, PkgErrorCode::ConstEval);

    // Negative cross-crate array length constant must fail closed with E_CONST_EVAL.
    let td2 = TempDir::new("const_neg_cross");
    td2.write("Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    td2.write("crates/a/Word.toml", "[crate]\nname = \"a\"\n");
    td2.write("crates/a/src/lib.word", "pub const NEG: i64 = -4;\n");
    td2.write(
        "crates/b/Word.toml",
        "[crate]\nname = \"b\"\ndeps = [\"a\"]\n",
    );
    td2.write(
        "crates/b/src/lib.word",
        "use a::NEG;\npub fn f() -> i64 { let x: [u8; NEG] = [0; NEG]; ret 0 }\n",
    );
    let err3 = ResolvedWorkspace::load(td2.path()).unwrap_err();
    assert_eq!(err3.code, PkgErrorCode::ConstEval);
}

#[test]
fn test_lexer_and_parser_errors_populate_line_col_and_fix_hint() {
    // 1. Parser error on line 3, col 18 (`let y: i64 = ;`)
    let td = TempDir::new("parse_err_loc");
    td.write("Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    td.write("crates/bad/Word.toml", "[crate]\nname = \"bad\"\n");
    td.write(
        "crates/bad/src/lib.word",
        "pub fn ok() -> i64 {\n    let x: i64 = 1;\n    let y: i64 = ;\n    ret x\n}\n",
    );
    let err = ResolvedWorkspace::load(td.path()).unwrap_err();
    assert_eq!(err.code, PkgErrorCode::ParseError);
    assert!(err.file.is_some());
    assert_eq!(err.line, Some(3));
    assert_eq!(err.col, Some(18));
    assert!(
        err.fix_hint
            .as_deref()
            .map(|s| !s.is_empty())
            .unwrap_or(false),
        "parser error must populate actionable fix_hint"
    );

    // 2. Lexer error on line 2, col 5 (unexpected character `$`)
    td.write(
        "crates/bad/src/lib.word",
        "pub fn ok() -> i64 {\n    $bad\n}\n",
    );
    let lex_err = ResolvedWorkspace::load(td.path()).unwrap_err();
    assert_eq!(lex_err.code, PkgErrorCode::ParseError);
    assert_eq!(lex_err.line, Some(2));
    assert_eq!(lex_err.col, Some(5));
    assert!(
        lex_err
            .fix_hint
            .as_deref()
            .map(|s| !s.is_empty())
            .unwrap_or(false),
        "lexer error must populate actionable fix_hint"
    );
}

#[test]
fn test_let_match_resolution_and_dce() {
    let td = TempDir::new("let_match_dce");
    td.write("Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    td.write("crates/lib-m/Word.toml", "[crate]\nname = \"lib-m\"\n");
    td.write(
        "crates/lib-m/src/lib.word",
        r#"
pub enum Kind { A = 1, B = 2 }
pub enum DeadEnum { X = 9 }
pub const BONUS: i64 = 10;
pub const UNUSED_C: i64 = 99;
pub fn live_arm(v: i64) -> i64 { ret v + BONUS }
pub fn dead_fn(v: i64) -> i64 { ret v + UNUSED_C }
"#,
    );
    td.write(
        "crates/app-m/Word.toml",
        "[package]\nname = \"app-m\"\nkind = \"bin\"\ndeps = [\"lib-m\"]\n",
    );
    td.write(
        "crates/app-m/src/main.word",
        r#"
use lib_m::Kind;
fn main() -> i64 {
    let k: Kind = Kind::A;
    let out: i64 = match k {
        Kind::A => lib_m::live_arm(5),
        _ => 0,
    };
    ret out
}
"#,
    );

    let ws = ResolvedWorkspace::load(td.path()).expect("LetMatch workspace should resolve");
    let main_fn = ws.crates["app-m"]
        .own_program
        .functions
        .iter()
        .find(|f| f.name == "main")
        .unwrap();
    assert!(
        matches!(main_fn.body[1].kind, StmtKind::LetMatch { .. }),
        "expected StmtKind::LetMatch in main body"
    );

    let (linked, stats) = ws
        .linked_program_with_dce("app-m", "linux-x64")
        .expect("linked_program_with_dce should succeed");

    // DCE MUST retain `lib_m__live_arm`, `lib_m__Kind`, `lib_m__BONUS` referenced inside LetMatch,
    // and strip `lib_m__dead_fn`, `lib_m__DeadEnum`, `lib_m__UNUSED_C`!
    assert_eq!(stats.functions_after, 2);
    assert_eq!(stats.functions_removed, 1);
    assert!(linked.functions.iter().any(|f| f.name == "lib_m__live_arm"));
    assert!(!linked.functions.iter().any(|f| f.name == "lib_m__dead_fn"));
    assert!(linked.enums.iter().any(|e| e.name == "lib_m__Kind"));
    assert!(!linked.enums.iter().any(|e| e.name == "lib_m__DeadEnum"));
    assert!(linked.consts.iter().any(|c| c.name == "lib_m__BONUS"));
    assert!(!linked.consts.iter().any(|c| c.name == "lib_m__UNUSED_C"));
}

#[test]
fn test_cross_crate_payload_enum_resolution_match_binding_and_fs_net_builtins() {
    let td = TempDir::new("cross_crate_payload_enum");
    td.write("Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    td.write("crates/dep/Word.toml", "[crate]\nname = \"dep\"\n");
    td.write(
        "crates/dep/src/lib.word",
        r#"
pub struct Payload { dx: i64, dy: i64 }
pub enum Event {
    Tick = 0,
    Delta(Payload) = 1,
    Code(i64) = 2,
}
pub fn make_code(n: i64) -> Event {
    ret Event::Code(n)
}
"#,
    );
    td.write(
        "crates/app/Word.toml",
        "[package]\nname = \"app\"\nkind = \"bin\"\ndeps = [\"dep\"]\n",
    );
    // Test 3-segment `dep::Event::Delta(expr)`, 2-segment `Event::Code(expr)` via `use`,
    // MatchArm.binding shadowing a crate-local const `SHADOW`, and `fs.`/`net.` builtins!
    td.write(
        "crates/app/src/main.word",
        r#"
use dep::Event;
const SHADOW: i64 = 999;
fn main() -> i64 {
    let p: dep::Payload = dep::Payload { dx: 10, dy: 32 };
    let e1: dep::Event = dep::Event::Delta(p);
    let e2: Event = Event::Code(7);
    let fd: i64 = fs.open(0);
    let sock: i64 = net.socket(2);
    let a: i64 = match e1 {
        dep::Event::Delta(SHADOW) => SHADOW.dx + SHADOW.dy,
        dep::Event::Code(v) => v,
        dep::Event::Tick => 0,
    };
    match e2 {
        Event::Code(c) => { ret a + c + fd + sock }
        _ => { ret 0 }
    }
}
"#,
    );

    let ws = ResolvedWorkspace::load(td.path())
        .expect("cross-crate payload enum and fs/net builtins should resolve");

    // Verify `dep::Event` variant payload type was mangled to `dep__Payload`.
    let dep_enum = ws.crates["dep"]
        .own_program
        .enums
        .iter()
        .find(|e| e.name == "dep__Event")
        .expect("dep__Event");
    assert_eq!(dep_enum.variants[0].payload, None);
    assert_eq!(
        dep_enum.variants[1].payload,
        Some(Type::Struct("dep__Payload".to_string()))
    );
    assert_eq!(dep_enum.variants[2].payload, Some(Type::I64));

    // Verify 3-segment `dep::Event::Delta(p)` resolved `enum_name` to `dep__Event` with `payload: Some(Var("p"))`.
    let main_fn = ws.crates["app"]
        .own_program
        .functions
        .iter()
        .find(|f| f.name == "main")
        .expect("main fn");
    match &main_fn.body[1].kind {
        StmtKind::Let { ty, value, .. } => {
            assert_eq!(*ty, Type::Enum("dep__Event".to_string()));
            match &value.kind {
                ExprKind::EnumVariant {
                    enum_name,
                    variant,
                    payload,
                    ..
                } => {
                    assert_eq!(enum_name, "dep__Event");
                    assert_eq!(variant, "Delta");
                    assert!(payload.is_some());
                }
                other => panic!("expected EnumVariant, got {:?}", other),
            }
        }
        other => panic!("expected Let, got {:?}", other),
    }

    // Verify MatchArm.binding `SHADOW` was NOT mangled into `app__SHADOW`!
    match &main_fn.body[5].kind {
        StmtKind::LetMatch { arms, .. } => {
            assert_eq!(arms[0].binding.as_deref(), Some("SHADOW"));
            // Body should reference local `SHADOW.dx + SHADOW.dy`, NOT `app__SHADOW`.
            let body_src = match &arms[0].body[0].kind {
                StmtKind::Expr(e) => e.to_source(),
                other => panic!("expected Expr stmt in LetMatch arm, got {:?}", other),
            };
            assert!(
                !body_src.contains("app__SHADOW"),
                "MatchArm binding SHADOW must NOT be rewritten to global const: {}",
                body_src
            );
            assert!(body_src.contains("SHADOW.dx"));
        }
        other => panic!("expected LetMatch, got {:?}", other),
    }

    // Verify DCE does NOT falsely retain dead `app__SHADOW` const (since SHADOW was shadowed by MatchArm.binding)
    // and succeeds cleanly with `fs.open` / `net.socket` builtins!
    let (linked, _stats) = ws
        .linked_program_with_dce("app", "linux-x64")
        .expect("linked_program_with_dce should succeed");
    assert!(
        !linked.consts.iter().any(|c| c.name == "app__SHADOW"),
        "dead const shadowed by MatchArm.binding must be stripped by DCE"
    );
}

#[test]
fn test_payload_enum_abi_hash_sensitivity_and_dce_preservation() {
    let make_ws = |td: &TempDir, payload_ty: &str| {
        td.write("Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
        td.write("crates/ev/Word.toml", "[crate]\nname = \"ev\"\n");
        td.write(
            "crates/ev/src/lib.word",
            &format!(
                r#"
pub struct PayloadStruct {{ v: {payload_ty} }}
pub struct DeadStruct {{ unused: i64 }}
pub enum LiveEnum {{
    Empty = 0,
    Data(PayloadStruct) = 1,
}}
pub enum DeadEnum {{
    Unused(DeadStruct) = 0,
}}
pub const PAYLOAD_SEED: i64 = 42;
pub const DEAD_SEED: i64 = 99;
pub fn seed_val() -> i64 {{ ret PAYLOAD_SEED }}
pub fn make_empty() -> LiveEnum {{ ret LiveEnum::Empty }}
pub fn make_tagged() -> LiveEnum {{
    let p: PayloadStruct = PayloadStruct {{ v: 1 }};
    ret LiveEnum::Data(p)
}}
"#,
                payload_ty = payload_ty
            ),
        );
        td.write(
            "crates/bin-app/Word.toml",
            "[package]\nname = \"bin-app\"\nkind = \"bin\"\ndeps = [\"ev\"]\n",
        );
        // Note: `main` NEVER mentions `PayloadStruct` directly — ONLY `ev::LiveEnum` via `ev::make_empty()`!
        td.write(
            "crates/bin-app/src/main.word",
            r#"
fn main() -> i64 {
    let e: ev::LiveEnum = ev::make_empty();
    match e {
        ev::LiveEnum::Empty => { ret 0 }
        ev::LiveEnum::Data(p) => { ret p.v }
    }
}
"#,
        );
    };

    let td1 = TempDir::new("payload_abi_1");
    make_ws(&td1, "i64");
    let ws1 = ResolvedWorkspace::load(td1.path()).expect("ws1 load");

    // 1. Changing PayloadStruct field type (transitively inside `pub enum LiveEnum`) MUST change
    // BOTH `ev`'s AND `bin-app`'s `crate_abi_hash`!
    let td2 = TempDir::new("payload_abi_2");
    make_ws(&td2, "u8");
    let ws2 = ResolvedWorkspace::load(td2.path()).expect("ws2 load");
    assert_ne!(
        ws1.crates["ev"].crate_abi_hash, ws2.crates["ev"].crate_abi_hash,
        "changing struct type inside pub enum payload must change crate_abi_hash"
    );
    assert_ne!(
        ws1.crates["bin-app"].crate_abi_hash, ws2.crates["bin-app"].crate_abi_hash,
        "downstream crate_abi_hash must reflect upstream payload enum ABI change"
    );

    // 2. DCE MUST preserve `ev__PayloadStruct` ONLY because `ev__LiveEnum` references it in a variant payload,
    // while stripping `ev__DeadStruct`, `ev__DeadEnum`, `ev__DEAD_SEED`, and `ev__make_tagged`!
    let (linked, stats) = ws1
        .linked_program_with_dce("bin-app", "linux-x64")
        .expect("dce should succeed");
    assert!(
        linked.enums.iter().any(|e| e.name == "ev__LiveEnum"),
        "LiveEnum must survive DCE"
    );
    assert!(
        linked.structs.iter().any(|s| s.name == "ev__PayloadStruct"),
        "PayloadStruct referenced via LiveEnum variant payload must survive DCE"
    );
    assert!(
        !linked.structs.iter().any(|s| s.name == "ev__DeadStruct"),
        "DeadStruct must be stripped by DCE"
    );
    assert!(
        !linked.enums.iter().any(|e| e.name == "ev__DeadEnum"),
        "DeadEnum must be stripped by DCE"
    );
    assert_eq!(stats.structs_after, 1);
    assert_eq!(stats.structs_removed, 1);
    assert_eq!(stats.enums_after, 1);
    assert_eq!(stats.enums_removed, 1);

    // 3. Also verify DCE visits `ExprKind::EnumVariant.payload` expressions (retaining callees/consts inside payload).
    td1.write(
        "crates/bin-app/src/main.word",
        r#"
fn main() -> i64 {
    let e: ev::LiveEnum = ev::LiveEnum::Data(ev::PayloadStruct { v: ev::seed_val() });
    match e {
        ev::LiveEnum::Data(p) => { ret p.v }
        _ => { ret 0 }
    }
}
"#,
    );
    let ws3 = ResolvedWorkspace::load(td1.path()).expect("ws3 load");
    let (linked3, _) = ws3
        .linked_program_with_dce("bin-app", "linux-x64")
        .expect("dce ws3 should succeed");
    assert!(
        linked3.functions.iter().any(|f| f.name == "ev__seed_val"),
        "callee inside EnumVariant.payload must be preserved by DCE"
    );
    assert!(
        linked3.consts.iter().any(|c| c.name == "ev__PAYLOAD_SEED"),
        "const transitively used by callee inside EnumVariant.payload must be preserved by DCE"
    );
    assert!(!linked3.consts.iter().any(|c| c.name == "ev__DEAD_SEED"));
}

#[test]
fn test_recursive_u8_const_range_bypass_rejected() {
    let td = TempDir::new("recursive_u8_const");
    td.write("Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    td.write("crates/c/Word.toml", "[package]\nname = \"c\"\n");
    td.write(
        "crates/c/src/lib.word",
        r#"
const A: i64 = B + 1;
const B: u8 = 300;
pub fn f() -> i64 { ret A }
"#,
    );
    let err = ResolvedWorkspace::load(td.path()).unwrap_err();
    assert_eq!(err.code, PkgErrorCode::ConstEval);
    assert!(
        err.message.contains("0..=255"),
        "expected u8 range error, got: {}",
        err.message
    );
}

#[test]
fn test_multi_file_reverse_order_type_aliases() {
    let td = TempDir::new("reverse_type_aliases");
    td.write("Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    td.write("crates/t/Word.toml", "[package]\nname = \"t\"\n");
    td.write(
        "crates/t/src/a.word",
        "pub type B = A;\npub fn id(x: B) -> B { ret x }\n",
    );
    td.write("crates/t/src/b.word", "pub type A = i64;\n");

    let ws =
        ResolvedWorkspace::load(td.path()).expect("reverse-order multi-file aliases must resolve");
    let own = &ws.crates["t"].own_program;
    assert!(own.functions.iter().any(|f| f.name == "t__id"));
}

#[test]
fn test_duplicate_wildcard_use_and_local_type_shadowing() {
    let td = TempDir::new("dup_wildcard_and_shadow");
    td.write("Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    td.write("crates/dep/Word.toml", "[package]\nname = \"dep\"\n");
    td.write(
        "crates/dep/src/lib.word",
        r#"
pub struct Item { x: i64 }
pub type Val = bool;
pub fn helper() -> i64 { ret 42 }
"#,
    );
    td.write(
        "crates/app/Word.toml",
        "[package]\nname = \"app\"\ndeps = [\"dep\"]\n",
    );
    td.write(
        "crates/app/src/main.word",
        r#"
use dep::*;
use dep::*;
use dep::Val;

type Val = i64;

fn main() -> Val {
    let v: Val = helper();
    ret v
}
"#,
    );

    let ws = ResolvedWorkspace::load(td.path())
        .expect("duplicate wildcard use and local type shadowing must succeed");
    let main_fn = ws.crates["app"]
        .own_program
        .functions
        .iter()
        .find(|f| f.name == "main")
        .expect("main fn");
    // Local `type Val = i64` must NOT be overwritten by `use dep::Val` (`bool`).
    assert_eq!(main_fn.ret_ty, word_ast::ast::Type::I64);
}

#[test]
fn test_phase1_builtin_os_handles_and_fn_dec_resolution() {
    let td = TempDir::new("phase1_handles_and_dec");
    td.write("Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    td.write(
        "crates/sys-lib/Word.toml",
        "[package]\nname = \"sys-lib\"\n",
    );
    td.write(
        "crates/sys-lib/src/lib.word",
        r#"
pub const DEC_BASE: i64 = 10;
pub const DEAD_CONST: i64 = 999;

pub fn countdown(n: i64) -> i64
    req n >= 0
    dec n + DEC_BASE
{
    if n == 0 {
        ret 0;
    }
    ret countdown(n - 1);
}

pub fn inspect_file(view f: File@Open) -> i64 {
    ret 1;
}

pub fn inspect_listener(view l: TcpListener@Open) -> i64 {
    ret 2;
}

pub fn inspect_stream(view s: TcpStream@Open) -> i64 {
    ret 3;
}

pub fn open_file_res() -> FileResult
    eff { fs }
{
    ret fs.open("/tmp/word_phase1_test", 0, 0);
}

pub fn listen_res(port: i64) -> TcpListenerResult
    eff { net }
{
    ret net.tcp_listen(port);
}

pub fn connect_res(port: i64) -> TcpStreamResult
    eff { net }
{
    ret net.tcp_connect(2130706433, port);
}
"#,
    );

    td.write(
        "crates/app-bin/Word.toml",
        "[package]\nname = \"app-bin\"\nkind = \"bin\"\ndeps = [\"sys-lib\"]\n",
    );
    td.write(
        "crates/app-bin/src/main.word",
        r#"
fn inspect_all(view f: File@Open, view l: TcpListener@Open, view s: TcpStream@Open) -> i64 {
    ret sys_lib::inspect_file(f) + sys_lib::inspect_listener(l) + sys_lib::inspect_stream(s);
}

fn main() -> i64
    eff { fs, net }
{
    let c: i64 = sys_lib::countdown(3);
    let direct_fs: i64 = match fs.open("/tmp/word_phase1_direct", 0, 0) {
        FileResult::Ok(f) => {
            let v: i64 = sys_lib::inspect_file(f);
            let _ = fs.close(f);
            v
        },
        FileResult::Err(_) => 0
    };
    let cross_res: i64 = match sys_lib::open_file_res() {
        FileResult::Ok(f) => {
            let r1: i64 = match sys_lib::listen_res(19990) {
                TcpListenerResult::Ok(l) => {
                    let r2: i64 = match sys_lib::connect_res(19990) {
                        TcpStreamResult::Ok(s) => {
                            let total: i64 = inspect_all(f, l, s);
                            let _ = net.close(s);
                            total
                        },
                        TcpStreamResult::Err(_) => 0
                    };
                    let _ = net.close(l);
                    r2
                },
                TcpListenerResult::Err(_) => 0
            };
            let _ = fs.close(f);
            r1
        },
        FileResult::Err(_) => 0
    };
    ret c + direct_fs + cross_res;
}
"#,
    );

    let ws = ResolvedWorkspace::load(td.path())
        .expect("workspace with fn dec and built-in OS handles should resolve");
    let mut linked = ws
        .linked_program("app-bin", "linux-x64")
        .expect("linked_program should succeed");

    let countdown = linked
        .functions
        .iter()
        .find(|f| f.name == "sys_lib__countdown")
        .expect("sys_lib__countdown");
    match countdown.decreases.as_ref().expect("decreases clause") {
        word_ast::ast::Expr {
            kind: ExprKind::BinOp(word_ast::ast::BinOp::Add, lhs, rhs),
            ..
        } => {
            assert!(matches!(&lhs.kind, ExprKind::Var(v) if v == "n"));
            assert!(matches!(&rhs.kind, ExprKind::Var(v) if v == "sys_lib__DEC_BASE"));
        }
        other => panic!("unexpected resolved decreases expr: {:?}", other),
    }

    let open_fn = linked
        .functions
        .iter()
        .find(|f| f.name == "sys_lib__open_file_res")
        .expect("sys_lib__open_file_res");
    assert_eq!(open_fn.ret_ty, Type::Enum("FileResult".to_string()));

    let listen_fn = linked
        .functions
        .iter()
        .find(|f| f.name == "sys_lib__listen_res")
        .expect("sys_lib__listen_res");
    assert_eq!(
        listen_fn.ret_ty,
        Type::Enum("TcpListenerResult".to_string())
    );

    let connect_fn = linked
        .functions
        .iter()
        .find(|f| f.name == "sys_lib__connect_res")
        .expect("sys_lib__connect_res");
    assert_eq!(connect_fn.ret_ty, Type::Enum("TcpStreamResult".to_string()));

    let inspect_all = linked
        .functions
        .iter()
        .find(|f| f.name == "app_bin__inspect_all")
        .expect("app_bin__inspect_all");
    assert_eq!(
        inspect_all.params[0].ty,
        Type::Resource {
            name: "File".to_string(),
            state: "Open".to_string(),
        }
    );
    assert_eq!(
        inspect_all.params[1].ty,
        Type::Resource {
            name: "TcpListener".to_string(),
            state: "Open".to_string(),
        }
    );
    assert_eq!(
        inspect_all.params[2].ty,
        Type::Resource {
            name: "TcpStream".to_string(),
            state: "Open".to_string(),
        }
    );

    let main_fn = linked
        .functions
        .iter()
        .find(|f| f.name == "main")
        .expect("main");
    match &main_fn.body[1].kind {
        StmtKind::LetMatch {
            scrutinee, arms, ..
        } => {
            assert!(matches!(
                &scrutinee.kind,
                ExprKind::Call { callee, .. } if callee == "fs.open"
            ));
            assert!(matches!(
                &arms[0].pattern.as_ref().expect("Ok pattern").kind,
                ExprKind::EnumVariant { enum_name, variant, .. }
                    if enum_name == "FileResult" && variant == "Ok"
            ));
            assert!(matches!(
                &arms[1].pattern.as_ref().expect("Err pattern").kind,
                ExprKind::EnumVariant { enum_name, variant, .. }
                    if enum_name == "FileResult" && variant == "Err"
            ));
        }
        other => panic!("expected LetMatch on fs.open, got {:?}", other),
    }

    let stats = eliminate_dead_code(&mut linked, &["main"]);
    assert_eq!(stats.consts_after, 1);
    assert_eq!(stats.consts_removed, 1);
    assert!(linked.consts.iter().any(|c| c.name == "sys_lib__DEC_BASE"));
    assert!(!linked
        .consts
        .iter()
        .any(|c| c.name == "sys_lib__DEAD_CONST"));

    let td_bad = TempDir::new("phase1_bad_os_handle");
    td_bad.write("Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    td_bad.write("crates/bad/Word.toml", "[package]\nname = \"bad\"\n");
    td_bad.write(
        "crates/bad/src/lib.word",
        "pub fn bad_state(view f: File@Closed) -> i64 { ret 0; }\n",
    );
    let err_state = ResolvedWorkspace::load(td_bad.path()).unwrap_err();
    assert_eq!(err_state.code, PkgErrorCode::UnresolvedSymbol);
}

#[test]
fn lemma_arguments_resolve_proof_reads_before_runtime_homonyms() {
    let td = TempDir::new("lemma_reads");
    crate::test_support::two_crate_ws(
        &td,
        "pub lemma fn witness(x:i64) {}
         pub fn vec_at(x:i64, i:i64) -> i64 { ret x; }",
        "use dep::{vec_at, witness};
         struct Rows { ghost items:Seq<i64> = seq_empty() }
         lemma fn local(x:i64) {}
         fn check(view v:Rows) -> i64 {
             local(vec_at(v,0));
             witness(vec_at(v,0));
             dep::witness(seq_get(v.items,0));
             ret vec_at(1,0);
         }
         fn main() -> i64 { ret 0; }",
    );
    let ws = ResolvedWorkspace::load(td.path()).unwrap();
    let program = ws.linked_program("app", "linux-x64").unwrap();
    let hir = word_hir::build_hir(&program);
    assert!(hir.errors.is_empty(), "{:?}", hir.errors);
    hir.validate_complete().unwrap();
}

#[test]
fn closure_resolution_preserves_local_calls_and_package_dependencies() {
    let td = TempDir::new("closure_dependencies");
    crate::test_support::two_crate_ws(
        &td,
        r#"
        pub struct Point { value: i64 }
        pub const MASK: i64 = 7;
        pub fn read(p: Point) -> i64 {ret p.value}
        pub fn apply<F: Fn(Point) -> i64>(f: F) -> i64 {ret f(Point { value: 5 })}
        "#,
        r#"
        fn f(v: i64) -> i64 {ret v}
        fn main() -> i64 {
            let f = |v: i64| v & dep::MASK;
            let m = f(4);
            ret dep::apply(|p: dep::Point| { ret dep::read(p) & m })
        }
        "#,
    );
    let workspace = ResolvedWorkspace::load(td.path()).unwrap();
    let mut linked = workspace.linked_program("app", "linux-x64").unwrap();
    eliminate_dead_code(&mut linked, &["main"]);
    let names = crate::test_support::fn_names(&linked);
    assert!(
        names.contains(&"dep__apply") && names.contains(&"dep__read"),
        "{names:?}"
    );
    assert_eq!(names.len(), 3);
    assert_eq!(linked.consts[0].name, "dep__MASK");
    let plans = word_hir::plan_closures(&linked).unwrap();
    let callback = plans.closures.values().last().unwrap();
    assert_eq!(
        callback.signature.inputs[0].ty,
        Type::Struct("dep__Point".into())
    );
    assert_eq!(callback.captures.len(), 1);
    assert_eq!(callback.captures[0].name, "m");
    assert_eq!(plans.applies.len(), 1);
}

#[test]
fn private_types_in_public_callable_signatures_are_rejected() {
    for bound in ["Fn(Hidden) -> i64", "Fn(i64) -> Hidden"] {
        let td = TempDir::new("closure_private_type");
        crate::test_support::two_crate_ws(
            &td,
            &format!("struct Hidden {{v: i64}} pub fn apply<F: {bound}>(f: F) -> i64 {{ret 0}}"),
            "fn main() -> i64 {ret 0}",
        );
        let err = ResolvedWorkspace::load(td.path()).unwrap_err();
        assert_eq!(err.code, PkgErrorCode::PrivateInPublic, "{err:?}");
    }
}
