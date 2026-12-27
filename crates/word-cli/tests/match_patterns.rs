use std::fs;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

fn wordc(source: &str, args: &[&str]) -> Output {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let id = NEXT.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("word_patterns_{}_{id}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    fs::write(dir.join("input.word"), source).unwrap();
    let invoke = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_wordc"))
            .current_dir(&dir)
            .args(args)
            .arg("input.word")
            .output()
            .unwrap()
    };
    if args[0] == "run" {
        for flags in [&["fmt"][..], &["fmt", "--check"]] {
            let formatted = invoke(flags);
            assert!(formatted.status.success(), "{formatted:?}");
        }
    }
    let out = invoke(&[args, &["--no-cache", "--jobs=1"]].concat());
    fs::remove_dir_all(dir).unwrap();
    out
}

fn rejects(source: &str, message: &str) {
    let out = wordc(source, &["verify"]);
    assert!(!out.status.success(), "{source}");
    assert!(
        String::from_utf8_lossy(&out.stderr).contains(message),
        "{source}\n{out:?}"
    );
}

#[test]
fn formatted_matches_evaluate_once_and_leave_bitwise_expressions_intact() {
    let source = r#"
fn mark(n: i64) -> i64 eff { io } { io.println(n); ret n; }
fn pick(n: i64) -> i64 eff { io } {
    let value: i64 = match mark(n) { 1|2 => 8 | 2, 3 => 20, _ => 0 };
    match mark(n) { 1|2|3 => { io.println(value); } _ => { io.println(99); } }
    ret 0;
}
fn main() -> i64 eff { io } {
    pick(1); pick(2); pick(1 | 2); pick(4);
    io.println(match 2 { 1 | 2 | 3 => 42, _ => 0 });
    ret 0;
}"#;
    let out = wordc(source, &["run"]);
    assert!(out.status.success(), "{out:?}");
    assert_eq!(
        String::from_utf8(out.stdout).unwrap(),
        "1\n1\n10\n2\n2\n10\n3\n3\n20\n4\n4\n99\n42\n"
    );
}

#[test]
fn wildcard_evaluates_an_aggregate_scrutinee_once() {
    let out = wordc(
        r#"
fn bytes() -> Slice<u8> eff { io } { io.print("x"); ret "abc"; }
fn main() -> i64 eff { io } {
    let values = [1,2,3];
    match values { _ => { io.print("a"); } }
    ret match bytes() { _ => 0 };
}"#,
        &["run", "--release"],
    );
    assert!(out.status.success(), "{out:?}");
    assert_eq!(out.stdout, b"ax");
}

#[test]
fn pattern_comparisons_use_the_scrutinee_representation() {
    let source = r#"
const FIRST: i64 = 1;
fn number(x: i64) -> i64 { ret match x { FIRST | 2 => 10, (4 | 8) => 20, _ => 0 }; }
fn wide(x: u64) -> i64 { ret match x { 9223372036854775808 | 18446744073709551615 => 30, _ => 0 }; }
fn point(x: f32) -> i64 { ret match x { 1 | 2.5 => 40, _ => 0 }; }
fn main() -> i64 eff { io } {
    io.println(number(1)); io.println(number(12));
    io.println(wide(18446744073709551615));
    io.println(point(1.0)); io.println(point(2.5)); io.println(point(3.0));
    ret 0;
}"#;
    for args in [&["run", "--interp"][..], &["run", "--release"]] {
        let out = wordc(source, args);
        assert!(out.status.success(), "{out:?}");
        assert_eq!(out.stdout, b"10\n20\n30\n40\n40\n0\n");
    }
    for program in [
        "fn f(x: i64) { match x { 1 + 1 => {} 2 => {} } }",
        "const C: i64 = 1; fn f(x: i64) -> i64 { ret match x { C | 2 => 3, 1 => 5, _ => 0 }; }",
        "fn f(x: f32) { match x { 16777216.0 => {} 16777217.0 => {} } }",
        "fn f(x: f64) { match x { 0.0 => {} -0.0 => {} } }",
        "fn f(x: i64, y: i64) { match x { y => {} y => {} } }",
    ] {
        rejects(program, "E_DUPLICATE_PATTERN");
    }
}

#[test]
fn exhaustive_variants_and_boolean_alternatives() {
    let source = r#"
enum E { A, B, C(i64) }
fn f(e: E) -> i64 { ret match e { E::A | .B => 7, .C(v) => v }; }
fn g(b: bool) -> i64 { let x = match b { true | false => 2 }; ret x; }
fn main() -> i64 eff { io } {
    io.println(f(E::B)); io.println(f(E::C(9))); io.println(g(false)); ret 0;
}"#;
    let out = wordc(source, &["run"]);
    assert!(out.status.success(), "{out:?}");
    assert_eq!(out.stdout, b"7\n9\n2\n");
}

#[test]
fn discarded_alternative_payloads_drop_exactly_once() {
    let source = r#"
struct U { id: i64 }
drop U(self) eff { io } { io.println(self.id); }
enum E { A(U), B(U), C }
fn f(own e: E) -> i64 eff { io } {
    ret match e { E::A(_) | E::B(_) => 7, E::C => 5 };
}
fn main() -> i64 eff { io } {
    io.println(f(E::A(U { id: 11 })));
    io.println(f(E::B(U { id: 22 })));
    ret 0;
}"#;
    let out = wordc(source, &["run"]);
    assert!(out.status.success(), "{out:?}");
    assert_eq!(out.stdout, b"11\n7\n22\n7\n");
}

#[test]
fn tuple_alternatives_can_discard_every_field() {
    let source = r#"
struct U { id: i64 }
drop U(self) eff { io } { io.println(self.id); }
enum E { A(U, i64), B(i64, U) }
fn apply(own e: E) eff { io } {
    match e { .A(_, _) | .B(_, _) => { io.print("stmt"); } }
}
fn value(own e: E) -> i64 eff { io } {
    ret match e { E::A(_, _) | E::B(_, _) => 7 };
}
fn main() -> i64 eff { io } {
    apply(E::A(U { id: 1 }, 8)); apply(E::B(8, U { id: 2 }));
    io.println(value(E::A(U { id: 3 }, 8)));
    io.println(value(E::B(8, U { id: 4 })));
    ret 0;
}"#;
    for args in [&["run", "--interp"][..], &["run", "--release"]] {
        let out = wordc(source, args);
        assert!(out.status.success(), "{out:?}");
        assert_eq!(out.stdout, b"stmt1\nstmt2\n3\n7\n4\n7\n");
    }
    rejects(
        &source.replace(".A(_, _)", ".A(_, named)"),
        "payload binding",
    );
}

#[test]
fn proof_checks_every_alternative_and_excludes_all_on_fallthrough() {
    let source = r#"
fn f(n: i64) {
    match n {
        1 | 2 | 3 => { assert(n >= 1 && n <= 3); }
        _ => { assert(n != 1 && n != 2 && n != 3); }
    }
}"#;
    let out = wordc(source, &["verify"]);
    assert!(out.status.success(), "{out:?}");
    rejects(&source.replace("n <= 3", "n <= 2"), "E_ASSERT_FAIL");
    rejects(
        "fn f(n: i64) { let x = match n { 1 | 2 => { assert(n == 1); 0 }, _ => 1 }; }",
        "E_ASSERT_FAIL",
    );
}

#[test]
fn overlap_and_wildcard_diagnostics_point_at_the_later_pattern() {
    rejects(
        "fn f(n: i64) { match n { 1 | 2 => {}\n  3 | 2 => {} } }",
        "2:7: duplicate match pattern",
    );
    rejects(
        "fn f(n: i64) -> i64 { ret match n { 0 => 1, 0 => 2, _ => 4, 9 => 5 }; }",
        "duplicate match pattern",
    );
    rejects(
        "fn f(n: i64) { match n { _ => {}\n  9 => {} } }",
        "2:3: unreachable match pattern",
    );
    rejects(
        "enum E { A, B } fn f(e: E) { match e { E::A | .B => {} .A => {} } }",
        "E_DUPLICATE_PATTERN",
    );
    rejects(
        "enum E { A(i64), B(i64) } fn f(e: E) { match e { .A(x) | .B(x) => {} } }",
        "payload binding",
    );
}

#[test]
fn patterns_preserve_type_exhaustiveness_and_move_checks() {
    for input in [
        "fn f(n: u8) { match n { 1 | 256 => {} _ => {} } }",
        "fn f(n: u8) -> i64 { ret match n { 1 | 2 | 256 => 7, _ => 0 }; }",
        "fn f(n: bool) { match n { true | 1 => {} _ => {} } }",
        "enum E { A, B } fn f(n: E) { match n { E::A | 1 => {} _ => {} } }",
        "fn f(n: i64) -> i64 { ret match n { 1 | 2 => false, _ => 0 }; }",
        "fn f(n: i64) { match n { 1.0 => {} _ => {} } }",
        r#"fn f(n: i64) -> i64 { ret match n { "test" => 5, _ => 0 }; }"#,
        "fn f(n: u8) { match n { 255 + 1 => {} _ => {} } }",
    ] {
        rejects(input, "E_TYPE_MISMATCH");
    }
    rejects(
        "fn f(n: i64) -> i64 { let x = match n { 1 | 2 => 3 }; ret x; }",
        "E_NON_EXHAUSTIVE_MATCH",
    );
    rejects(
        r#"
struct Buf { ptr: i64 }
drop Buf(self) eff { mem } {}
fn take(own b: Buf) eff { mem } {}
fn f(n: i64) eff { mem } {
    let b = Buf { ptr: 0 };
    match n { 1 | 2 => { take(b); } _ => {} }
    take(b);
}"#,
        "E_USE_AFTER_MOVE",
    );
}
