mod support;

use std::fs;
use support::Scratch;

fn check(source: &str, args: &[&str], error: Option<&str>) {
    let dir = Scratch::new();
    fs::write(dir.0.join("input.word"), source).unwrap();
    let out = dir
        .wordc(args)
        .args(["input.word", "--no-cache"])
        .env_remove("WORD_STD")
        .output()
        .unwrap();
    assert_eq!(
        out.status.code(),
        Some(i32::from(error.is_some())),
        "{args:?}\n{source}\n{out:?}"
    );
    if let Some(code) = error {
        assert!(
            String::from_utf8_lossy(&out.stderr).contains(code),
            "{source}\n{out:?}"
        );
    }
}

fn run(source: &str) {
    check(source, &["run", "--interp"], None);
    check(source, &["run"], None);
}

#[test]
fn nested_fields_and_operands_evaluated_once() {
    run(r#"
struct Leaf { flag: bool, value: i64 }
struct Pair { left: Leaf, right: Leaf }
struct Counter { count: i64 }
fn next(inout c: Counter) -> Leaf {
    c.count = wrapping_add(c.count, 1);
    ret Leaf { flag: true, value: c.count };
}
fn main() -> i64 {
    let a = Leaf { flag: true, value: 7 };
    let b = Leaf { flag: false, value: 7 };
    let x = Pair { left: a, right: b };
    let y = Pair { right: b, left: a };
    if x != y || !(x == y) { ret 1; }
    if x.left == x.right { ret 2; }
    y.right.value = 8;
    if x == y || !(x != y) { ret 3; }
    let c = Counter { count: 0 };
    let d = Counter { count: 0 };
    let ok = next(c) == next(d);
    if !ok || c.count != 1 || d.count != 1 { ret 4; }
    let other = next(c) != a;
    if !other || c.count != 2 { ret 5; }
    ret 0;
}
"#);
}

#[test]
fn signed_zero_and_nan() {
    run(r#"
struct Sample { a: f32, b: f64 }
fn same(x: Sample, y: Sample) -> bool { ret x == y; }
fn main() -> i64 {
    let x = Sample { a: 0.0, b: -0.0 };
    let y = Sample { a: -0.0, b: 0.0 };
    if !same(x, y) || x != y { ret 1; }
    let n = Sample { a: 0.0, b: 0.0 / 0.0 };
    if same(n, n) || !(n != n) { ret 2; }
    ret 0;
}
"#);
}

#[test]
fn nested_postconditions() {
    run(r#"
struct P { a: i64, b: bool }
struct N { p: P }
fn copy(x: N) -> N ens ret == x { ret N { p: x.p }; }
fn change(x: N) -> N ens ret != x { ret N { p: P { a: x.p.a, b: !x.p.b } }; }
fn equal(x: N, y: N) -> bool ens ret == (x == y) { ret x == y; }
fn use_copy(x: N) -> bool ens ret { let y = copy(x); ret equal(y, x); }
fn main() -> i64 { ret 0; }
"#);
}

#[test]
fn literal_postcondition() {
    run(r#"
struct P { a: i64, b: bool }
fn create() -> P ens ret == (P { a: 2, b: true }) { ret P { a: 2, b: true }; }
fn main() -> i64 { ret 0; }
"#);
}

#[test]
fn unsupported_operands() {
    for source in [
        "struct A { x: i64 } struct B { x: i64 } fn f(a: A, b: B) -> bool { ret a == b; }",
        "struct A { x: i64 } fn f(a: A) -> bool { ret a != 0; }",
        "struct A { x: i64 } fn f(a: A) -> bool { ret a < a; }",
        "opaque struct A { x: i64 } fn f(a: A) -> bool { ret a == a; }",
        "opaque struct A { x: i64 } struct B { a: A } fn f(b: B) -> bool { ret b != b; }",
        "struct A { x: i64 } drop A(self) {} fn f(view a: A, view b: A) -> bool { ret a == b; }",
        "struct A { x: [i64; 2] } fn f(a: A) -> bool { ret a != a; }",
        "struct A { x: Slice<u8> } fn f(a: A) -> bool { ret a == a; }",
        "opaque struct A { x: i64 } fn f(a: A) -> i64 req a == a { ret 0; }",
    ] {
        check(source, &["verify"], Some("[E_TYPE_MISMATCH]"));
    }
    check(
        "struct A { x: i64 } struct B { x: i64 } fn f(a: A, b: B) -> i64 ens a != b { ret 0; }",
        &["verify"],
        Some("[E_PROOF_TYPE]"),
    );
}

#[test]
fn false_postconditions() {
    for source in [
        "struct P { x: i64 } fn f(a: P) -> P ens ret != a { ret a; }",
        "struct P { x: i64 } fn f(a: P) -> P ens ret == a { ret P { x: 3 }; }",
        "struct P { x: i64 } fn f() -> P ens ret == (P { x: 5 }) { ret P { x: 3 }; }",
    ] {
        check(source, &["verify"], Some("[E_POSTCOND_FAIL]"));
    }
}

#[test]
fn possible_nan_prevents_reflexivity_proofs() {
    for source in [
        "struct P { x: f64 } fn f(a: P) -> bool ens ret { ret a == a; }",
        "struct P { x: f64 } fn f(a: P) -> i64 ens a == a { ret 0; }",
    ] {
        check(source, &["verify"], Some("[E_PROOF_UNKNOWN]"));
    }
}

#[test]
fn wrong_nested_literal_type_is_not_proved() {
    check(
        "struct P { x: i64 } struct Q { x: i64 } struct N { p: P }
         fn invalid() -> N ens ret == (N { p: Q { x: 1 } }) { ret N { p: P { x: 1 } }; }",
        &["verify"],
        Some("[E_PROOF_TYPE]"),
    );
}

#[test]
fn temporary_and_copied_fields() {
    run(r#"
struct P { a: i64, b: bool }
struct F { x: f64 }
fn copy(x: P) -> P ens ret == x { ret x; }
fn same(x: P, y: P) -> bool ens ret == (x == y) { ret x == y; }
fn test(x: P) -> bool ens ret { ret same(copy(x), x); }
fn changed(x: P) -> bool ens ret { let y = P { a: x.a, b: !x.b }; let z = y; ret x != z; }
fn ordered(x: F) -> bool req x.x == x.x ens ret { ret x == x; }
fn signed() -> F ens ret == (F { x: -0.0 }) { ret F { x: 0.0 }; }
fn main() -> i64 {
    let x = P { a: 3, b: true };
    if !test(x) || !changed(x) || !ordered(signed()) { ret 1; }
    ret 0;
}
"#);
}

#[test]
fn generic_and_unit_enum_fields() {
    run(r#"
struct Part<T> { x: T }
enum Side { Left, Right }
struct Token { tag: Side, part: Part<i64> }
fn same(x: Token, y: Token) -> bool ens ret == (x == y) { ret x == y; }
fn main() -> i64 {
    let a = Token { tag: Side::Left, part: Part { x: 8 } };
    let b = Token { tag: Side::Right, part: Part { x: 8 } };
    if same(a, b) || !same(a, a) { ret 1; }
    ret 0;
}
"#);
}

#[test]
fn field_facts_from_comparisons() {
    run(r#"
struct P { a: i64, b: bool }
fn field(x: P, y: P) -> i64 req x == y ens ret == y.a { ret x.a; }
fn branch(x: P, y: P) -> bool ens ret == (x.b == y.b) || x.a != y.a { if x == y { ret true; } ret false; }
fn check() -> bool ens ret { let x = P { a: 2, b: true }; let y = P { a: 2, b: true }; ret x == y; }
fn main() -> i64 { ret 0; }
"#);
}

#[test]
fn unequal_arguments_fail_the_precondition() {
    check(
        "struct P { a: i64 }
        fn need(x: P, y: P) req x == y {}
        fn bad(x: P) { need(x, P { a: 1 }); }",
        &["verify"],
        Some("[E_PRECOND_FAIL]"),
    );
}

#[test]
fn return_fields_do_not_shadow_the_parameter_named_v() {
    let source = "struct P { x: i64 }
        fn change(v: P) -> P req v.x == 1 ens ret != v { ret P { x: 2 }; }
        fn caller(v: P) -> i64 req v.x == 1 ens ret != 1 { let y = change(v); ret y.x; }";
    check(source, &["verify"], None);
    check(
        &source.replace("ens ret != 1", "ens ret == 1"),
        &["verify"],
        Some("[E_POSTCOND_FAIL]"),
    );
}
