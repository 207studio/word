mod support;

use std::fs;
use support::Scratch;

fn check(source: &str, command: &str, status: i32) -> (Vec<u8>, String) {
    let dir = Scratch::new();
    fs::write(dir.0.join("input.word"), source).unwrap();
    let run = dir
        .wordc(&[command, "input.word", "--jobs=2"])
        .arg(concat!(
            "--std=",
            env!("CARGO_MANIFEST_DIR"),
            "/../../std/word-std"
        ))
        .output()
        .unwrap();
    let errors = String::from_utf8(run.stderr).unwrap();
    assert_eq!(run.status.code(), Some(status), "{errors}");
    (run.stdout, errors)
}

#[test]
fn owned_strings_and_borrowed_iteration() {
    check(include_str!("../../../examples/syntax_test.word"), "run", 0);
}

#[test]
fn right_associative_fallback_and_indexed_update_evaluate_once() {
    let source = r#"
enum Option<T> { Some(T), None }
fn get(n: i64) -> Option<i64> eff { io } {
    io.println(n);
    if n == 0 { ret Option::None; }
    ret Option::Some(n);
}
fn mark(n: i64) -> i64 ens ret == 0 eff { io } {
    io.println(n);
    ret 0;
}
fn main() -> i64 eff { io } {
    let xs: [i64; 1] = [9223372036854775807];
    xs[mark(7)] +%= 1 +% mark(8);
    if xs[0] != -9223372036854775808 { ret 1; }
    let n = get(0) ?? get(2) ?? mark(99);
    if n != 2 { ret 2; }
    let m = get(0) ?? mark(3);
    if m != 0 { ret 3; }
    if (Option::None ?? 1) != 1 { ret 4; }
    ret 0;
}
"#;
    assert_eq!(check(source, "run", 0).0, b"7\n8\n0\n2\n0\n3\n");
}

#[test]
fn ordinary_methods_choose_at_before_key_at() {
    let source = r#"
struct Keys { k: i64 }
impl Keys {
    fn len(view self) -> i64 ens ret == 1 { ret 1; }
    fn key_at(view self, i: i64) -> view i64 { ret self.k; }
}
struct Both { k: i64, v: i64 }
impl Both {
    fn len(view self) -> i64 ens ret == 1 { ret 1; }
    fn key_at(view self, i: i64) -> view i64 { ret self.k; }
    fn at(view self, i: i64) -> view i64 { ret self.v; }
}
fn main() -> i64 {
    let a = Keys { k: 3 };
    let b = Both { k: 4, v: 5 };
    let total = 0;
    for x in a { total +%= x; }
    for y in b { total +=% y; }
    if total != 8 { ret 1; }
    ret 0;
}
"#;
    check(source, "run", 0);
}

#[test]
fn strict_checks_apply_to_both_branches_and_operands() {
    for (source, error) in [
        (
            "fn bad() -> i64 { ret 9223372036854775807 + 1; }",
            "E_INT_OVERFLOW",
        ),
        ("fn bad() -> i64 { ret 1.0 *% 2.0; }", "E_TYPE_MISMATCH"),
        ("fn bad() -> i64 { ret true +% 2; }", "E_TYPE_MISMATCH"),
        ("fn bad() -> i64 { ret 1 -% false; }", "E_TYPE_MISMATCH"),
        ("fn bad() -> i64 { ret -9223372036854775808 - 1; }", "E_INT_OVERFLOW"),
        ("fn bad() -> i64 { ret 9223372036854775807 * 2; }", "E_INT_OVERFLOW"),
        (
            "enum Option<T> { Some(T), None } fn bad(x: Option<i64>) -> i64 { ret x ?? false; }",
            "E_TYPE_MISMATCH",
        ),
        (
            "enum Option<T> { Some(T), None } fn side() -> i64 eff { io } { io.println(1); ret 1; } fn bad(x: Option<i64>) -> i64 { ret x ?? side(); }",
            "E_EFFECT_DENIED",
        ),
        (
            "enum Option<T> { Some(T), None } struct Item { n: i64 } drop Item(self) {} fn bad(own x: Option<Item>) -> Item { let first = x ?? Item { n: 1 }; ret x ?? Item { n: 2 }; }",
            "E_USE_AFTER_MOVE",
        ),
        (
            "struct Item { n: i64 } drop Item(self) {} struct Keys { k: Item } impl Keys { fn len(view self) -> i64 ens ret == 1 { ret 1; } fn key_at(view self, i: i64) -> view Item { ret self.k; } } fn bad(view xs: Keys) -> Item { for x in xs { ret x; } ret Item { n: 0 }; }",
            "E_STACK_ESCAPE",
        ),
    ] {
        let errors = check(source, "verify", 1).1;
        assert!(errors.contains(error), "{errors}");
    }
}

#[test]
fn unsupported_format_capture_is_rejected() {
    let source = r#"use std_collections::*;
struct Boxed { n: i64 }
fn bad(x: Boxed) -> String eff { mem } { ret f"{x}"; }"#;
    let errors = check(source, "verify", 1).1;
    assert!(
        errors.contains("cannot format") && errors.contains("Boxed"),
        "{errors}"
    );
}

#[test]
fn formatting_keeps_tokens_and_escapes() {
    let dir = Scratch::new();
    let file = dir.0.join("input.word");
    let input = "fn f(x: Option<i64>) {\nlet  n = x ?? 1 +% 2 *% 3 -% 4;\nn +%= 1;\nlet s = f\"{{{n}}}\\n\";\n}\n";
    fs::write(&file, input).unwrap();
    let run = dir.wordc(&["fmt", "input.word"]).output().unwrap();
    assert!(run.status.success(), "{run:?}");
    let formatted = fs::read_to_string(&file).unwrap();
    assert!(formatted.contains("    let n = x ?? 1 +% 2 *% 3 -% 4;"));
    assert!(formatted.contains("    n +%= 1;"));
    assert!(formatted.contains(r#"    let s = f"{{{n}}}\n";"#));
    let check = dir
        .wordc(&["fmt", "--check", "input.word"])
        .output()
        .unwrap();
    assert!(check.status.success(), "{check:?}");
}
