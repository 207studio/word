mod support;

use std::path::Path;
use support::Scratch;

fn check(source: &str, error: Option<&str>) -> Vec<u8> {
    let dir = Scratch::new();
    std::fs::write(dir.0.join("input.word"), source).unwrap();
    let args: &[&str] = if error.is_some() {
        &["verify"]
    } else {
        &["run", "--interp", "--leak-check"]
    };
    let out = dir
        .wordc(args)
        .args(["input.word", "--jobs=1", "--no-cache", "--std"])
        .arg(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../std/word-std"))
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&out.stderr);
    if let Some(code) = error {
        assert_eq!(out.status.code(), Some(1), "{source}\n{out:?}");
        assert!(
            stderr
                .lines()
                .any(|line| line.contains("input.word") && line.contains(code)),
            "{source}\n{stderr}"
        );
    } else {
        assert!(out.status.success(), "{source}\n{out:?}");
        assert!(
            stderr.lines().any(|line| line == "live_heap_blocks=0"),
            "{stderr}"
        );
    }
    out.stdout
}

const CONFLICT: Option<&str> = Some("[E_ALIAS_CONFLICT]");

const VECTOR: &str = r#"use std_core::*;
use std_collections::*;
fn main() -> i64 eff { mem, io } {
    let xs = vec_new::<String>();
    xs.push(string_from_str(slice.from_str("alpha")));
    xs.push(string_from_str(slice.from_str("beta")));
    let first = xs.at(0);
    io.println(first);
    xs.clear();
    ret xs.len();
}"#;

#[test]
fn vector_projection_ends_after_print() {
    assert_eq!(check(VECTOR, None), b"alpha\n");
}

#[test]
fn vector_projection_still_used_after_clear_is_rejected() {
    check(
        &VECTOR.replace("ret xs.len();", "io.println(first); ret xs.len();"),
        CONFLICT,
    );
}

#[test]
fn writes_through_reborrows_reach_the_owner() {
    let source = r#"fn main() -> i64 {
    let n = 1;
    let inout x = n;
    let inout y = x;
    y = 9;
    if n != 9 { ret 1; }
    let view z = n;
    let saved = z;
    n = 4;
    if saved != 9 || n != 4 { ret 2; }
    ret 0;
}"#;
    check(source, None);
    check(&source.replace("y = 9;", "n = 4; y = 9;"), CONFLICT);
    check(&source.replace("n = 4;", "n = 4; x = 3;"), CONFLICT);
}

#[test]
fn a_slice_stored_in_another_binding_retains_the_loan() {
    check(
        r#"fn main() -> i64 eff { mem } {
    let a = [1, 2];
    let inout b = a;
    let s = slice.from_array(b, 0, 2);
    let t: Slice<i64> = [];
    t = s;
    a[0] = 2;
    ret t[0];
}"#,
        CONFLICT,
    );
}

#[test]
fn loop_back_edges_keep_outer_borrows_live() {
    let source = r#"fn main() -> i64 {
    let n = 1;
    let view x = n;
    for i in 0..3 {
        if x != 1 { ret 1; }
        if i == 1 { continue; }
    }
    n = 0;
    ret n;
}"#;
    check(source, None);
    check(&source.replace("continue;", "n = 0; continue;"), CONFLICT);
}

#[test]
fn value_patterns_keep_their_borrow_until_comparison() {
    for pattern in [
        "match 7 { q => { ret 7; } _ => { ret 0; } }",
        "let result = match 7 { q => 7, _ => 0 }; ret result;",
        "if let q = 7 { ret 7; } ret 0;",
    ] {
        for mode in ["view", "inout"] {
            let source = format!(
                "struct P {{ n: i64 }}
                 fn main() -> i64 ens ret == 0 {{
                     let p = P {{ n: 1 }};
                     let {mode} q = p.n;
                     p.n = 7;
                     {pattern}
                 }}"
            );
            check(&source, CONFLICT);
            check(&source.replace("p.n = 7;", ""), None);
        }
    }
}

#[test]
fn conditional_use_keeps_the_loan_until_the_join() {
    let source = r#"fn f(c: bool) -> i64 {
    let n = 1;
    let inout x = n;
    if c { x = 2; } else { x = 3; }
    ret n;
}
fn main() -> i64 {
    if f(true) != 2 || f(false) != 3 { ret 1; }
    ret 0;
}"#;
    check(source, None);
    check(&source.replace("ret n;", "n = 4; ret x;"), CONFLICT);
}

#[test]
fn a_captured_loan_ends_after_the_last_call() {
    let source = r#"fn main() -> i64 {
    let p = 1;
    let inout x = p;
    let f = || { x = wrapping_add(x, 1); ret x; };
    if f() != 2 { ret 1; }
    if f() != 3 { ret 2; }
    if p != 3 { ret 3; }
    p = 0;
    ret p;
}"#;
    check(source, None);
    check(
        &source.replace("if f() != 3", "p = 5; if f() != 3"),
        CONFLICT,
    );
}

#[test]
fn loop_local_borrows_end_within_each_iteration() {
    let source = r#"fn main() -> i64 {
    let n = 0;
    for i in 0..3 {
        let inout x = n;
        x = i;
        if n != i { ret 1; }
    }
    ret 0;
}"#;
    check(source, None);
    check(&source.replace("x = i;", "n = 0; x = i;"), CONFLICT);
}

#[test]
fn a_derived_slice_extends_a_view_but_its_length_does_not() {
    let source = r#"struct Row { data: Slice<u8> }
fn bytes(view row: Row) -> Slice<u8> { ret row.data; }
fn main() -> i64 eff { mem } {
    let row = Row { data: slice.from_str("abc") };
    let view r = row;
    let b = bytes(r);
    let alias = slice.sub(b, 0, 0);
    let n = slice.len(alias);
    row.data = slice.from_str("q");
    ret n;
}"#;
    check(source, None);
    check(&source.replace("ret n;", "ret slice.len(alias);"), CONFLICT);
}

#[test]
fn escaped_slice_survives_the_branch_that_stored_it() {
    check(
        r#"fn main() -> i64 eff { mem } {
    let a = [1, 2];
    let t: Slice<i64> = [];
    if true {
        let inout b = a;
        let s = slice.from_array(b, 0, 2);
        t = s;
    }
    a[0] = 2;
    ret t[0];
}"#,
        CONFLICT,
    );
}

#[test]
fn projection_remains_live_across_an_owner_write() {
    let source = r#"struct Pair { a: i64, b: i64 }
fn first(view p: Pair) -> view i64 { ret p.a; }
fn main() -> i64 {
    let p = Pair { a: 1, b: 2 };
    let v = first(p);
    if v != 1 { ret 1; }
    p.a = 0;
    ret p.a;
}"#;
    check(source, None);
    check(&source.replace("ret p.a;\n}", "ret v;\n}"), CONFLICT);
}
