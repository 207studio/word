use std::fs;
use std::path::Path;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

fn wordc(source: &str, args: &[&str]) -> Output {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let id = NEXT.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("word_daily_{}_{id}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let path = dir.join("input.word");
    fs::write(&path, source).unwrap();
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
            let out = invoke(flags);
            assert!(out.status.success(), "{out:?}");
        }
        let formatted = fs::read_to_string(&path).unwrap();
        for token in [
            "+=",
            "-=",
            "*=",
            "/=",
            "%=",
            "if let",
            "while let",
            " if ",
            "=>",
        ] {
            assert_eq!(
                source.matches(token).count(),
                formatted.matches(token).count(),
                "{formatted}"
            );
        }
    }
    let std = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../std/word-std");
    let out = invoke(
        &[
            args,
            &[
                "--no-cache",
                "--jobs=1",
                &format!("--std={}", std.display()),
            ],
        ]
        .concat(),
    );
    fs::remove_dir_all(dir).unwrap();
    out
}

fn runs(source: &str, expected: &str) {
    let out = wordc(source, &["run"]);
    assert!(out.status.success(), "{out:?}");
    assert_eq!(String::from_utf8(out.stdout).unwrap(), expected);
}

fn rejects(source: &str, code: &str) {
    let out = wordc(source, &["verify"]);
    assert!(
        !out.status.success() && String::from_utf8_lossy(&out.stderr).contains(code),
        "{source}\n{out:?}"
    );
}

#[test]
fn compound_writes_capture_indices_once_before_the_rhs() {
    let source = r#"
fn index(n: i64) -> i64 eff { io } ens ret == 0 { io.println(n); ret 0; }
fn rhs() -> i64 eff { io } ens ret == 2 { io.println(3); ret 2; }
fn main() -> i64 eff { io } {
    let x: i64{0..=7} = 5;
    x += 2;
    x -= 1;
    io.println(x);
    let a = [[4]];
    a[index(1)][index(2)] += rhs();
    io.println(a[0][0]);
    ret 0;
}"#;
    rejects(source, "E_INT_OVERFLOW");
    let out = wordc(source, &["run", "--runtime-checks"]);
    assert!(out.status.success(), "{out:?}");
    assert_eq!(out.stdout, b"6\n1\n2\n3\n6\n");
    runs(
        &source
            .replace("let a = [[4]]", "let a: [[f64; 1]; 1] = [[4.0]]")
            .replace("+= rhs()", "+= (rhs() as f64)")
            .replace("io.println(a[0][0]);", "if a[0][0] != 6.0 { ret 1; }"),
        "6\n1\n2\n3\n",
    );
}

#[test]
fn compound_writes_keep_range_overflow_and_borrow_checks() {
    rejects("fn f() { let n: i64{0..=3} = 3; n += 1; }", "E_RANGE_WRITE");
    rejects("fn f() { let n: u8 = 0; n -= 1; }", "E_INT_OVERFLOW");
    rejects("fn f(x: i64) { x += 1; }", "E_INT_OVERFLOW");
    rejects("fn f(x: i64) { x *= 2; }", "E_INT_OVERFLOW");
    rejects("fn f() { let v: u8 = 129; v *= 2; }", "E_INT_OVERFLOW");
    rejects("fn f() { let n: i64{0..=7} = 4; n *= 2; }", "E_RANGE_WRITE");
    for operator in ["/=", "%="] {
        for divisor in ["0", "-1"] {
            rejects(
                &format!("fn f(x: i64) {{ x {operator} {divisor}; }}"),
                "E_DIV_BY_ZERO",
            );
        }
    }
    rejects(
        "struct S { n: i64 } fn f(view s: S) { s.n -= 0; }",
        "E_VIEW_MUTATE",
    );
}

#[test]
fn while_let_preserves_iteration_scope_and_control_flow() {
    runs(
        r#"
enum Item { Some(i64), None }
fn next(inout n: i64) -> Item eff { io } {
    io.print(n);
    if n <= 0 { ret .None; }
    n -= 1;
    ret .Some(n);
}
fn main() -> i64 eff { io, diverge } {
    let n = 4;
    while let .Some(i) = next(n) {
        if i == 3 { continue; }
        if i == 1 { break; }
        io.print("b");
    }
    while let Item::Some(i) = next(n) { io.print("a"); }
    while let .Some(i) = next(n) { ret 1; }
    io.println(n);
    ret 0;
}"#,
        "43b21a000\n",
    );
    let decl = "enum Item { Some(i64), None }";
    for pattern in ["Item::None(x)", "Other::Some(x)"] {
        rejects(
            &format!("{decl} enum Other {{ Some(i64), None }} fn f(v: Item) {{ while let {pattern} = v {{ break; }} }}"),
            "E_TYPE_MISMATCH",
        );
    }
    rejects(
        &format!("{decl} fn f(v: i64) {{ while let Item::Some(x) = v {{ break; }} }}"),
        "E_TYPE_MISMATCH",
    );
    rejects(
        &format!("{decl} fn f(v: Item) -> i64 {{ while let .Some(x) = v {{ break; }} ret x; }}"),
        "E_UNDEFINED_VAR",
    );
    rejects(
        &format!("{decl} fn f(v: Item) {{ while let .Some(x) = v dec 4 {{ continue; }} }}"),
        "E_LOOP_NO_PROGRESS",
    );
    rejects(
        &format!("{decl} fn f(v: Item) {{ let n = 0; while let .Some(x) = v inv n == 0 dec 1 {{ n = 1; continue; }} }}"),
        "E_LOOP_INV_PRESERVE",
    );
}

#[test]
fn only_loops_without_a_back_edge_are_trivially_total() {
    runs(
        r#"
enum Item { Some(i64), None }
fn read(view v: Item) -> i64 {
    while let .Some(n) = v { if n > 0 { ret n; } break; }
    ret 0;
}
fn finish(n: u8, b: bool, v: Item) {
    while let 0..=255 = n { break; }
    while true { match b { true => { break; } false => { break; } } }
    while true { match v { .Some(x) => { break; } .None => { break; } } }
}
fn main() -> i64 eff { io } {
    let v = Item::Some(8);
    finish(255, true, v);
    io.println(read(v));
    ret 0;
}
"#,
        "8\n",
    );
    rejects(
        "fn f(n: i64) { while true { match n { 1 => { break; } } } }",
        "E_LOOP_NON_TOTAL",
    );
    rejects(
        "fn f(ok: bool) { while true { if ok { continue; } break; } }",
        "E_LOOP_NON_TOTAL",
    );
    rejects(
        "fn f(ok: bool) { while true { match ok { false => { break; } true => { continue; } } } }",
        "E_LOOP_NON_TOTAL",
    );
}

#[test]
fn if_let_and_guarded_matches_are_lazy_and_scoped() {
    runs(
        r#"
enum E { A(i64), B }
fn mark(n: i64) -> E eff { io } { io.print("m"); ret E::A(n); }
fn test(n: i64) -> bool eff { io } { io.print("g"); ret n > 0; }
fn pick(n: i64) -> i64 eff { io } {
    let x = 8;
    let a = match mark(n) { .B if test(2) => 0, .A(x) if test(x) => x, E::A(y) if y == 0 => 4, _ => x };
    match mark(a) { .A(v) if v > 5 => { io.print("h"); } .A(w) => { io.println(w); } .B => {} }
    if let .A(v) = mark(a) { io.println(v); } else { io.print("bad"); }
    ret if let .B = mark(n) { 1 } else { a };
}
fn main() -> i64 eff { io } {
    io.println(pick(3)); io.println(pick(0)); io.println(pick(-1));
    io.println(match 2 { 1 | 2 if false => 5, _ if true => 7, _ => 0 });
    ret 0;
}"#,
        "mgm3\nm3\nm3\nmgm4\nm4\nm4\nmgmhm8\nm8\n7\n",
    );
}

#[test]
fn matching_two_value_alternatives_evaluates_the_arm_guard_once() {
    let source = r#"
fn mark() -> bool eff { io } { io.print("g"); ret false; }
fn classify(n: i64, a: i64, b: i64) -> i64 eff { io } {
    ret match n { a | b if mark() => 5, _ => 7 };
}
fn main() -> i64 eff { io } {
    io.println(classify(1, 1, 1));
    io.println(classify(2, 1, 2));
    io.println(classify(3, 1, 2));
    ret 0;
}
"#;
    for code in [
        source.to_string(),
        source.replace("_ => 7", "10..20 => 9, _ => 7"),
    ] {
        for mode in ["--interp", "--release"] {
            let out = wordc(&code, &["run", mode]);
            assert!(out.status.success(), "{out:?}");
            assert_eq!(out.stdout, b"g7\ng7\n7\n");
        }
    }
}

#[test]
fn false_guards_keep_the_original_value_for_later_patterns() {
    runs(
        r#"
fn change(inout x: i64) -> bool { x = 1; ret false; }
fn main() -> i64 eff { io } {
    let n = 0;
    let result = match n { _ if change(n) => 1, 0..=0 => 2, _ => 3 };
    io.println(result);
    io.println(n);
    ret 0;
}
"#,
        "2\n1\n",
    );
}

#[test]
fn borrowed_nested_patterns_reborrow_each_projection() {
    let source = r#"
struct Node { key: i64 }
drop Node(self) eff { io } { io.println(self.key); }
enum Leaf { Data(Node), End }
enum Route { Via(Leaf), Skip }
struct Record { arm: Route }
fn key(view r: Record) -> i64 {
    ret match r.arm {
        .Via(.Data(node)) if node.key > 2 => node.key,
        .Via(other) => match other { .Data(node) => node.key, _ => -1 },
        .Skip => -2
    };
}
fn inspect(view r: Record) -> i64 {
    let view item = r.arm;
    while let .Via(.Data(x)) = item { ret x.key; }
    ret 0;
}
fn main() -> i64 eff { io } {
    let r = Record { arm: .Via(.Data(Node { key: 42 })) };
    let s = Record { arm: .Via(.Data(Node { key: 2 })) };
    io.println(key(r));
    io.println(key(s));
    io.println(inspect(r));
    ret 0;
}
"#;
    for mode in [
        &["run", "--interp", "--leak-check"][..],
        &["run", "--release"],
    ] {
        let result = wordc(source, mode);
        assert!(result.status.success(), "{result:?}");
        assert_eq!(result.stdout, b"42\n2\n42\n2\n42\n");
    }
    for (param, code) in [("own", "E_STACK_ESCAPE"), ("inout", "E_VIEW_MUTATE")] {
        rejects(
            &format!(
                "{source}
fn use_node({param} n: Node) eff {{ io }} {{}}
fn change(view r: Record) eff {{ io }} {{
    if let .Via(.Data(x)) = r.arm {{ use_node(x); }}
}}"
            ),
            code,
        );
    }
}

#[test]
fn failed_guard_preserves_owned_payload_for_fallback() {
    let source = r#"
struct U { id: i64 }
drop U(self) eff { io } { io.println(self.id); }
enum E { A(U), B }
fn positive(view u: U) -> bool { ret u.id > 0; }
fn take(own u: U) -> i64 eff { io } { ret u.id; }
fn pick(own e: E) -> i64 eff { io } {
    ret match e { .A(u) if positive(u) => take(u), .A(v) => take(v), .B => 0 };
}
fn main() -> i64 eff { io } {
    io.println(pick(E::A(U { id: -4 })));
    io.println(pick(E::A(U { id: 7 })));
    ret 0;
}"#;
    runs(source, "-4\n-4\n7\n7\n");
    rejects(
        &source
            .replace("positive(view", "positive(own")
            .replace("-> bool {", "-> bool eff { io } {"),
        "E_STACK_ESCAPE",
    );
}

#[test]
fn guards_do_not_establish_coverage_or_leak_bindings() {
    rejects(
        "enum E { A(i64), B } fn f(e: E) { match e { .A(v) if v > 0 => {} .B => {} } }",
        "E_NON_EXHAUSTIVE_MATCH",
    );
    rejects(
        "fn f(b: bool) -> i64 { ret match b { true if b => 1, false => 0 }; }",
        "E_NON_EXHAUSTIVE_MATCH",
    );
    rejects(
        "fn f(x: i64) -> i64 { let y = match x { _ if true => 0 }; ret y; }",
        "E_NON_EXHAUSTIVE_MATCH",
    );
    rejects(
        "enum E { A(i64), B } fn f(e: E) -> i64 { ret match e { .A(v) if v > 0 => v, _ => v }; }",
        "E_UNDEFINED_VAR",
    );
    rejects(
        "enum E { A(i64), B } fn f(e: E) { if let .A(v) = e {} else { let n = v; } }",
        "E_UNDEFINED_VAR",
    );
    rejects(
        "fn f(n: i64) { match n { 1 if n => {} _ => {} } }",
        "E_TYPE_MISMATCH",
    );
}

#[test]
fn overlapping_scalar_patterns_fall_through_in_order() {
    runs(
        r#"
fn mark(n: i64) -> i64 eff { io } { io.print("m"); ret n; }
fn pick(n: i64, y: i64) -> i64 eff { io } {
    ret match mark(n) { y if false => 1, 1 => 2, _ => 3 };
}
fn main() -> i64 eff { io } { io.println(pick(1, 1)); io.println(pick(0, 0)); ret 0; }
"#,
        "m2\nm3\n",
    );
}

#[test]
fn guard_facts_apply_only_to_the_selected_payload() {
    let source = r#"
enum E { A(i64), B(i64, i64) }
fn f(e: E) -> i64 {
    ret match e { .A(x) if x > 0 => x - 1, .A(y) => y, .B(x,y) if x > y => x, .B(a,b) => b };
}
fn nested(e: E, n: i64) -> i64 {
    ret match e { .A(v) if v > 0 => match n { v => 1, _ => 2 }, _ => 0 };
}
fn main() -> i64 eff { io } {
    io.println(nested(.A(3), 3));
    io.println(f(.A(2))); io.println(f(.B(4, 3))); io.println(f(.B(1, 3)));
    ret 0;
}"#;
    runs(source, "1\n1\n4\n3\n");
    rejects(&source.replace("x > 0", "x < 0"), "E_INT_OVERFLOW");
}

#[test]
fn wildcard_guards_precede_exhaustive_mutable_arms() {
    runs(
        r#"
enum E { A(i64), B }
fn update(inout e: E, skip: bool) {
    match inout e {
        _ if skip => {}
        .A(x) if x > 0 => { x -= 1; }
        .A(y) => { y += 1; }
        .B => {}
    }
}
fn main() -> i64 eff { io } {
    let e = E::A(2);
    update(e, true);
    update(e, false);
    if let .A(x) = e { io.println(x); } else { ret 1; }
    ret 0;
}"#,
        "1\n",
    );
    rejects(
        "enum E { A(i64), B } fn f(e: E) { match e { _ if true => {} .A(x) => {} } }",
        "E_NON_EXHAUSTIVE_MATCH",
    );
    rejects(
        "fn f(n: i64) -> i64 { ret match n { 1 if false => 3, _ => { assert(n != 1); 2 } }; }",
        "E_ASSERT_FAIL",
    );
}
