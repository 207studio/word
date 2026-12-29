mod support;

use std::fs;
use support::Scratch;

fn verify(source: &str, exit: i32) -> String {
    let dir = Scratch::new();
    fs::write(dir.0.join("main.word"), source).unwrap();
    let mut command = dir.wordc(&["verify", "main.word", "--format=agent"]);
    if source.starts_with("use std_") {
        command.arg(concat!(
            "--std=",
            env!("CARGO_MANIFEST_DIR"),
            "/../../std/word-std"
        ));
    }
    let output = command
        .env_remove("WORD_STD")
        .env("WORD_CACHE_DIR", dir.0.join("cache"))
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(exit), "{source}: {output:?}");
    String::from_utf8(output.stdout).unwrap()
}

#[test]
fn rust_syntax_points_to_word_equivalents() {
    let borrow =
        "use `inout T` (mutable borrow) or `view T` (read-only borrow) instead of `&mut`/`&`";
    let contracts = "use `req` and `ens` instead of `requires`/`ensures` in WORD contracts";
    for (source, hint) in [
        (
            "fn f(x: i64) -> i64 { return x; }",
            "use `ret` instead of `return` in WORD",
        ),
        (
            "fn f() { return; }",
            "use `ret` instead of `return` in WORD",
        ),
        (
            "fn f() { let mut x = 1; }",
            "WORD bindings are reassignable by default; write `let name = ...;` without `mut`",
        ),
        ("fn f(x: &i64) {}", borrow),
        ("fn f(x: &mut i64) {}", borrow),
        ("fn f() -> &i64 {}", borrow),
        ("struct S {} impl S { fn f(&mut self) {} }", borrow),
        ("fn f(x: i64) requires x > 0 {}", contracts),
        ("fn f(x: i64) ensures x > 0 {}", contracts),
        (
            r#"fn f() { println!("hi"); }"#,
            "WORD does not use Rust macros; use `io.println(...)` with `eff { io }`",
        ),
        (
            "/* block */ fn f() {}",
            "WORD uses `//` line comments; `/* ... */` block comments are not supported",
        ),
    ] {
        let json = verify(source, 2);
        assert!(
            json.contains(r#""code": "E_PARSE""#) && json.contains(hint),
            "{json}"
        );
    }
}

#[test]
fn contextual_names_and_declared_constructors_remain_valid() {
    verify(
        "struct Vec { x: i64 }
         impl Vec { fn new() -> Vec { ret Vec { x: 42 }; } }
         fn f(return: i64, requires: i64) -> i64 {
             let mut = return & requires;
             let ensures = Vec::new();
             ret ensures.x & mut;
         }",
        0,
    );
}

#[test]
fn unresolved_collection_constructors_suggest_factories() {
    for (source, exit) in [
        ("fn f() { let v = Vec::new(); }", 1),
        ("fn f() { let m = HashMap::new(); }", 1),
        ("fn f() { let s = String::new(); }", 1),
        ("use std_core::*; fn main() { let v = Vec::new(); }", 2),
    ] {
        let json = verify(source, exit);
        assert!(json.contains("use `vec_new::<T>()`, `map_new::<K, V>()`, or `string_new()` to construct standard collections"), "{json}");
    }
}

#[test]
fn missing_methods_suggest_visible_receiver_methods() {
    for (body, suggestion) in [
        ("let v = vec_new::<i64>(); v.psuh(1);", "push"),
        (r#"let s = string_new(); s.push_string("x");"#, "push_str"),
    ] {
        let source = format!("use std_collections::*; fn main() eff {{ mem }} {{ {body} }}");
        let json = verify(&source, 2);
        assert!(
            json.contains(&format!("did you mean `{suggestion}`?")),
            "{json}"
        );
    }
    let json = verify(
        "struct S { x: i64 } impl S { fn grow(inout self) { self.x = 1; } }
         struct Other {} impl Other { fn gor(inout self) {} }
         fn main() { let s = S { x: 0 }; s.gorw(); }",
        1,
    );
    assert!(json.contains("did you mean `grow`?"), "{json}");
}

#[test]
fn guarded_match_promotes_the_parse_code() {
    let source = "fn f(b: bool) -> i64 { ret match b { true if b => 1, false => 0 }; }";
    for prefix in ["", "use std_core::*; "] {
        let json = verify(&format!("{prefix}{source}"), 2);
        assert!(
            json.contains(r#""code": "E_NON_EXHAUSTIVE_MATCH""#),
            "{json}"
        );
    }
}

#[test]
fn sort_by_reports_both_result_types() {
    let json = verify(
        "use std_core::*; use std_collections::*;
         fn main() eff { mem } { let xs = vec_new::<i64>(); xs.sort_by(|a, b| b -% a); }",
        1,
    );
    assert!(json.contains(r#""code": "E_CLOSURE_INFER""#), "{json}");
    assert!(json.contains("expected `Ordering`, found `i64`"), "{json}");
}
