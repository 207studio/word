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
            .env(
                "WORD_STD",
                concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/word-std"),
            )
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
fn wildcard_keeps_the_owner_until_the_selected_arm_moves_it() {
    let source = r#"
use std_core::*;
use std_alloc::*;
enum E { A(Box<i64>), B(Box<i64>), C(i64) }
fn convert(own e: E) -> E eff { mem } {
    match e {
        .A(p) => { ret E::C(box_into(p)); }
        _ => { ret e; }
    }
}
fn forward(own e: E) -> E eff { mem } {
    ret match e { .A(p) => E::C(box_into(p)), _ => e };
}
fn value(own e: E) -> i64 eff { mem } {
    ret match e { .A(a) => box_into(a), .B(b) => box_into(b), .C(n) => n };
}
fn main() -> i64 eff { io, mem } {
    io.println(value(convert(.A(box_new(11)))));
    io.println(value(forward(convert(.B(box_new(22))))));
    io.println(value(forward(.A(box_new(33)))));
    ret 0;
}"#;
    runs_without_leaks(source, b"11\n22\n33\n");
    for body in [
        "match e { .A(p) => { box_into(p); ret e; } _ => { ret e; } }",
        "match e { .A(p) => { box_into(p); } _ => {} } ret e;",
        "match e { _ => { let moved = e; ret e; } }",
    ] {
        rejects(
            &format!("{source}\nfn bad(own e: E) -> E eff {{ mem }} {{ {body} }}"),
            "E_USE_AFTER_MOVE",
        );
    }
}

fn runs_without_leaks(source: &str, expected: &[u8]) {
    for args in [&["run"][..], &["run", "--interp", "--leak-check"]] {
        let out = wordc(source, args);
        assert!(out.status.success(), "{out:?}");
        assert_eq!(out.stdout, expected);
        if args.contains(&"--leak-check") {
            assert!(
                String::from_utf8_lossy(&out.stderr).contains("live_heap_blocks=0"),
                "{out:?}"
            );
        }
    }
}

#[test]
fn joined_arms_drop_only_the_remaining_owner() {
    let source = r#"
struct Tracked { id: i64 }
drop Tracked(self) eff { io } { io.println(self.id); }
enum E { A(Tracked), B(Tracked) }
struct Holder { item: E, tail: Tracked }
fn finish(own h: Holder) eff { io } {
    match h.item {
        .A(a) => { io.print("a"); }
        _ => { io.print("b"); }
    }
    io.print("end");
}
fn keep(own h: Holder) -> E eff { io } {
    match h.item {
        .A(a) => { ret E::B(a); }
        _ => {}
    }
    ret h.item;
}
fn main() -> i64 eff { io } {
    finish(Holder { item: E::A(Tracked { id: 1 }), tail: Tracked { id: 2 } });
    finish(Holder { item: E::B(Tracked { id: 3 }), tail: Tracked { id: 4 } });
    let kept = keep(Holder { item: E::B(Tracked { id: 5 }), tail: Tracked { id: 6 } });
    io.print("kept");
    ret 0;
}"#;
    runs_without_leaks(source, b"a1\nend2\nbend3\n4\n6\nkept5\n");
}

#[test]
fn borrowed_payload_write_suggests_a_mutable_match() {
    let source = r#"
use std_core::*;
use std_alloc::*;
struct Entry { code: i64 }
fn update(inout current: Option<Box<Entry>>) -> i64 eff { mem } {
    match current {
        .Some(cell) => {
            let inout q = box_at_mut(cell);
            let old = q.code;
            q.code = 1;
            ret old;
        }
        .None => { ret 0; }
    }
}
fn main() -> i64 eff { mem, io } {
    let item: Option<Box<Entry>> = Option::Some(box_new(Entry { code: 33 }));
    io.println(update(item));
    io.println(update(item));
    ret 0;
}"#;
    let out = wordc(source, &["verify"]);
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(
        !out.status.success() && err.contains("E_STACK_ESCAPE"),
        "{out:?}"
    );
    assert!(
        err.contains("`match inout current`") && !err.contains("`own`"),
        "{err}"
    );
    runs_without_leaks(
        &source.replace("match current", "match inout current"),
        b"33\n1\n",
    );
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

#[test]
fn rich_patterns_project_once_in_source_order() {
    let source = r#"
struct Pair { a: i64, b: i64 }
enum Leaf { Value(Pair), Empty }
enum Boxed { Item(Leaf), Empty }
fn make() -> (Pair, i64) eff { io } {
    io.print("m"); ret (Pair { a: 4, b: 2 }, 8);
}
fn positive(n: i64) -> bool eff { io } { io.print("g"); ret n > 0; }
fn choose(b: Boxed) -> i64 eff { io } {
    ret match b {
        .Item(.Value(Pair { a, b: 0..10 })) if positive(a) => a,
        Boxed::Item(Leaf::Value(Pair { b: n, .. })) => n,
        .Item(.Empty) => -1,
        _ => -2
    };
}
fn main() -> i64 eff { io } {
    let (Pair { a: x, b: _ }, y) = make();
    io.println(x); io.println(y);
    match make() {
        (Pair { b: n, .. }, 8) => { io.println(n); }
        _ => { io.print("bad"); }
    }
    io.println(choose(.Item(.Value(Pair { a: 5, b: 3 }))));
    io.println(choose(.Item(.Value(Pair { a: -1, b: 7 }))));
    io.println(choose(.Item(.Empty)));
    io.println(choose(.Empty));
    ret 0;
}"#;
    for args in [&["run"][..], &["run", "--interp"]] {
        let out = wordc(source, args);
        assert!(out.status.success(), "{out:?}");
        assert_eq!(out.stdout, b"m4\n8\nm2\ng5\ng7\n-1\n-2\n");
    }
}

#[test]
fn range_partitions_preserve_width_bounds_and_fallthrough() {
    let source = r#"
fn unsigned(n: u8) -> i64 {
    ret match n { 0..48 => 0, 48..=57 => 1, 58..=255 => 2 };
}
fn signed(n: i64) -> i64 {
    match n { -5..=-1 => { ret 1; } 0..10 => { ret 2; } }
    ret 3;
}
fn main() -> i64 eff { io } {
    io.println(unsigned(47)); io.println(unsigned(48)); io.println(unsigned(57));
    io.println(unsigned(58)); io.println(unsigned(255));
    io.println(signed(-5)); io.println(signed(-1)); io.println(signed(0));
    io.println(signed(9)); io.println(signed(10));
    ret 0;
}"#;
    for args in [&["run"][..], &["run", "--interp"]] {
        let out = wordc(source, args);
        assert!(out.status.success(), "{out:?}");
        assert_eq!(out.stdout, b"0\n1\n1\n2\n2\n1\n1\n2\n2\n3\n");
    }
}

#[test]
fn invalid_and_unreachable_rich_patterns_are_rejected() {
    let decl = "struct P { a:i64, b:i64 } struct Q { a:i64, b:i64 }";
    for (pattern, message) in [
        ("P { a }", "incomplete struct pattern"),
        ("P { a, a }", "duplicate field"),
        ("P { a, b:a }", "duplicate binding"),
        ("P { a, c:_ }", "unknown field"),
        ("P { .., b }", "expected"),
        ("P { a:1, .. }", "refutable"),
        ("Q { .. }", "E_TYPE_MISMATCH"),
        ("P { a:(x,y), .. }", "E_TYPE_MISMATCH"),
    ] {
        rejects(
            &format!("{decl} fn f(p:P) {{ let {pattern} = p; }}"),
            message,
        );
    }
    for (pattern, message) in [
        ("1..1", "empty range"),
        ("4..=2", "empty range"),
        ("-1..2", "E_TYPE_MISMATCH"),
        ("8..=256", "E_TYPE_MISMATCH"),
        ("1.0..2.0", "E_TYPE_MISMATCH"),
        ("0..10 => 1, 9", "unreachable"),
        ("1..5 => 1, 5..10 => 2, 3..9", "unreachable"),
    ] {
        rejects(
            &format!("fn f(x:u8) -> i64 {{ ret match x {{ {pattern} => 3, _ => 4 }}; }}"),
            message,
        );
    }
    let head = "enum E { A(i64), B } enum F { C(E), D } fn f(x:F) -> i64";
    for (arms, code) in [
        (
            ".C(.A(1..4)) => 1, .C(.B) => 2, .D => 3",
            "E_NON_EXHAUSTIVE_MATCH",
        ),
        (".C(.A(_)) => 1, .C(.A(5..7)) => 2, _ => 3", "unreachable"),
        (".C(.A(true)) => 1, _ => 3", "E_TYPE_MISMATCH"),
        (".C(.B(x)) => 1, _ => 3", "E_TYPE_MISMATCH"),
        (".C(.Missing) => 1, _ => 3", "E_UNKNOWN_VARIANT"),
        (
            ".C(.A(x)) if x > 0 => 1, .C(.B) => 2, .D => 3",
            "E_NON_EXHAUSTIVE_MATCH",
        ),
    ] {
        rejects(&format!("{head} {{ ret match x {{ {arms} }}; }}"), code);
    }
}

#[test]
fn whole_payload_fallback_and_scoped_bindings() {
    let source = r#"
struct U { n: i64 }
drop U(self) eff { io } { io.println(self.n); }
enum Leaf { One(U), Empty }
enum Outer { Wrap(Leaf), Empty }
enum Number { N(i64), Empty }
fn pick(own source: Outer) -> i64 eff { io } {
    ret match source {
        .Wrap(.Empty) => -1,
        .Wrap(other) => match other { .One(v) => v.n, _ => 0 },
        _ => -2
    };
}
fn scoped(p: (Number, i64)) -> i64 {
    ret match p { (.N(p), x) if p > 0 => x, _ => 0 };
}
fn main() -> i64 eff { io } {
    io.println(pick(.Wrap(.One(U { n: 7 }))));
    io.println(pick(.Wrap(.Empty)));
    io.println(scoped((.N(2), 9)));
    ret 0;
}"#;
    for args in [&["run"][..], &["run", "--interp"]] {
        let out = wordc(source, args);
        assert!(out.status.success(), "{out:?}");
        assert_eq!(out.stdout, b"7\n7\n-1\n9\n");
    }
}

#[test]
fn nested_tuple_patterns_move_elements_once_after_guard_selection() {
    let source = r#"
struct T { id: i64 }
drop T(self) eff { io } { io.println(self.id); }
struct Boxed { pair: (T, T), more: T }
enum Cell { Present(T), Absent }
enum Outer { Both((Cell, T)), Empty }
struct Packet { items: (Cell, T), n: T }
fn token(n: i64) -> T { ret T { id: n }; }
fn discard(own t: T) eff { io } {}
fn large(view t: T) -> bool { ret t.id > 100; }
fn inspect(view rest: (Cell, T)) -> bool eff { io } {
    io.println(12);
    ret rest.1.id == 100;
}
fn main() -> i64 eff { io } {
    let container = Boxed { pair: (token(1), token(2)), more: token(3) };
    let Boxed { pair: (a, _), .. } = container;
    discard(a);
    discard(container.more);
    let ((b, c), d) = ((token(4), token(5)), token(6));
    discard(b);
    discard(c);
    discard(d);
    let payload = Outer::Both((Cell::Present(token(7)), token(8)));
    match payload {
        .Both((.Present(v), w)) if large(v) => { ret 1; }
        .Both(rest) if inspect(rest) => { ret 2; }
        .Both((.Present(t), last)) => {
            if t.id != 7 || last.id != 8 { ret 6; }
            discard(t);
            discard(last);
        }
        .Both((.Absent, _)) => { ret 7; }
        .Empty => { ret 3; }
    }
    let more = Boxed { pair: (token(9), token(10)), more: token(11) };
    match more {
        Boxed { pair: (a, b), .. } if large(b) => { ret 4; }
        Boxed { pair: (x, y), more: z } => {
            if x.id != 9 || y.id != 10 || z.id != 11 { ret 8; }
            discard(z); discard(y); discard(x);
        }
    }
    let packet = Packet { items: (Cell::Present(token(13)), token(14)), n: token(15) };
    match packet {
        Packet { items: (.Present(t), _), .. } if large(t) => { ret 9; }
        Packet { items: pair, .. } => {
            let (first, second) = pair;
            if second.id != 14 { ret 10; }
            match first { .Present(a) => { if a.id != 13 { ret 11; } } .Absent => { ret 12; } }
        }
    }
    ret 0;
}
"#;
    let mut traces = Vec::new();
    for args in [
        &["run", "--release"][..],
        &["run", "--interp", "--leak-check"],
    ] {
        let out = wordc(source, args);
        assert!(out.status.success(), "{out:?}");
        if args.contains(&"--leak-check") {
            assert!(
                String::from_utf8_lossy(&out.stderr).contains("live_heap_blocks=0"),
                "{out:?}"
            );
        }
        let mut ids = std::str::from_utf8(&out.stdout)
            .unwrap()
            .lines()
            .map(|line| line.parse::<i64>().unwrap())
            .collect::<Vec<_>>();
        ids.sort_unstable();
        assert_eq!(ids, (1..=15).collect::<Vec<_>>());
        traces.push(out.stdout);
    }
    assert_eq!(traces[0], traces[1]);
    let moved = source.replace("discard(a);", "discard(a); let again = container.pair;");
    rejects(&moved, "E_USE_AFTER_MOVE");
}

#[test]
fn range_and_guard_facts_are_checked_in_the_selected_arm() {
    let source = r#"
enum E { A(i64), B }
enum F { C(E), D }
fn f(p: F) -> i64 {
    ret match p { .C(.A(n)) if n > 0 => n - 1, _ => 0 };
}
fn digit(n: i64) -> i64 {
    ret match n {
        48..=57 => { assert(n >= 48 && n <= 57); n - 48 },
        _ => -1
    };
}"#;
    let out = wordc(source, &["verify"]);
    assert!(out.status.success(), "{out:?}");
    rejects(&source.replace("n <= 57", "n < 57"), "E_ASSERT_FAIL");
    rejects(&source.replace("n > 0", "n < 0"), "E_INT_OVERFLOW");
    rejects(
        "fn f(n:i64) { match n { 1..5 | 4..8 if false => {} _ => {} } }",
        "overlapping alternatives",
    );
}
