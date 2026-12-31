#[path = "support/formatted.rs"]
mod formatted;

mod support;

use std::fs;
use support::Scratch;

struct Case {
    scratch: Scratch,
}

impl Case {
    fn new(baseline: &str, candidate: &str) -> Self {
        let scratch = Scratch::new();
        fs::write(scratch.0.join("baseline.word"), baseline).unwrap();
        fs::write(scratch.0.join("candidate.word"), candidate).unwrap();
        Self { scratch }
    }

    fn text(&self) -> String {
        fs::read_to_string(self.scratch.0.join("candidate.word")).unwrap()
    }

    fn run(&self, args: &[&str], exit: i32) -> String {
        let output = self
            .scratch
            .wordc(args)
            .env_remove("WORD_STD")
            .arg("--format=agent")
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(exit), "{args:?}: {output:?}");
        String::from_utf8(output.stdout).unwrap()
    }

    fn locked(&self, exit: i32) -> String {
        self.run(
            &["fix", "candidate.word", "--spec-lock=baseline.word"],
            exit,
        )
    }
}

#[test]
fn weakened_contracts_are_rejected_before_any_write() {
    let signature = "fn f(x: i64) -> i64 ens ret == x { ret x }";
    let loop_spec = "fn f() { let i = 5; while i > 0 inv i >= 0 dec i { i = i - 1; } }";
    for (old, new) in [
        (signature, "fn g() {}"),
        (signature, "fn f() -> i64 { ret 1 }"),
        (signature, "fn f(x: bool) -> i64 { ret 1 }"),
        (signature, "fn f(view x: i64) -> i64 ens ret == x { ret x }"),
        (signature, "fn f(x: i64) -> bool { ret true }"),
        (signature, "fn f(x: i64) -> i64 { ret x }"),
        (signature, "fn f(x: i64) -> i64 ens ret >= x { ret x }"),
        (
            signature,
            "fn f(x: i64) -> i64 req x > 0 ens ret == x { ret x }",
        ),
        ("fn f(x:i64) req x>=0 {}", "fn f(x:i64) req x>0 {}"),
        ("fn f(x:i64) dec x {}", "fn f(x:i64) {}"),
        (
            loop_spec,
            "fn f() { let i = 5; while i > 0 inv i >= 0 { i = i - 1; } }",
        ),
        ("fn f() {}", "fn f() eff { raw_mem } {}"),
        ("fn f() {}", "fn f() eff { ffi } {}"),
        ("fn f() {}", "fn f() eff { diverge } {}"),
        ("fn f() {}", "fn f() { if true { rt.trap() } }"),
        ("fn f() {}", "fn f() {} fn g() eff { raw_mem } {}"),
        ("fn f() {}", "fn f() {} extern \"C\" fn external() -> i64;"),
        (
            "fn f() -> bool { ret true }",
            "fn f() -> bool ens trusted_model(ret) { ret true }",
        ),
        (
            "opaque struct A { n:i64 }",
            "opaque struct A { n:i64 } model data: Seq<i64> = trusted_model(n)",
        ),
        (signature, "fn f(x: i64) -> i64 { io.println(x); ret x }"),
    ] {
        let case = Case::new(old, new);
        let json = case.locked(1);
        for value in [
            "E_SPEC_WEAKENED",
            "word.diagnostic.v3",
            "candidate.word",
            "rejected",
        ] {
            assert!(json.contains(value), "{new}: {json}");
        }
        assert_eq!(case.text(), new);
    }
}

#[test]
fn strengthening_and_refactoring_are_clean() {
    let loop_spec = "fn f() { let i = 5; while i > 0 inv i >= 0 dec i { i = i - 1; } }";
    for (baseline, candidate) in [
        (
            loop_spec,
            "fn f() { let i = 5; while i > 0 dec i { i = i - 1; } }",
        ),
        (
            loop_spec,
            "fn f() { let i = 5; while i > 0 inv i >= -1 dec i { i = i - 1; } }",
        ),
        (loop_spec, "fn f() {}"),
        (
            "fn f(x:i64) -> i64 req x >= 0 ens ret==x { ret x }",
            "fn f(x:i64) -> i64 ens ret == x ens ret <= x { let y = x; ret y }",
        ),
        (
            "fn f() { let i = 5; while i > 0 { i = i - 1 } }",
            "fn f() { let i = 5; while i > 0 inv i >= 0 dec i { i = i - 1 } }",
        ),
        ("fn f() {}", "fn f() dec 1 {}"),
        (
            "fn f() -> i64 ens ret == 1 { ret 1 }",
            "fn f() -> i64 ens ret == 1 { let x = 1; ret x }",
        ),
    ] {
        let case = Case::new(baseline, candidate);
        let json = case.run(
            &["fix", "--spec-lock", "baseline.word", "candidate.word"],
            0,
        );
        assert!(json.contains("clean"), "{json}");
        assert_eq!(case.text(), candidate);
    }
}

fn repair(baseline: &str, original: &str, code: &str, expected: &str) {
    let case = Case::new(baseline, original);
    let mut args = vec!["fix", "candidate.word", "--spec-lock=baseline.word"];
    if code == "E_EFFECT_DENIED" {
        assert!(case.locked(1).contains("E_SPEC_WEAKENED"));
        args.push("--check");
        assert!(case.run(&args, 1).contains("E_SPEC_WEAKENED"));
        assert_eq!(case.text(), original);
        args.pop();
        args.push("--allow-safe-effects");
    }
    args.push("--check");
    let plan = case.run(&args, 1);
    args.pop();
    for value in ["planned", "certain", code] {
        assert!(plan.contains(value), "{original}: {plan}");
    }
    assert_eq!(case.text(), original);
    assert!(case.run(&args, 0).contains("fixed"));
    assert_eq!(case.text(), formatted::expected(&case.scratch.0, expected));
    assert!(case.run(&args, 0).contains("clean"));
    case.run(&["verify", "candidate.word", "--no-cache"], 0);
}

#[test]
fn replay_safe_insertions_with_locked_contracts() {
    let count = "fn f() { let i = 5; while !(i <= 0) { i = i - 1 } }";
    repair(
        count,
        count,
        "E_LOOP_NON_TOTAL",
        &count.replace("{ i =", "dec i { i ="),
    );
    let clean = "fn f() -> i64 ens ret == 1 { ret (1) }";
    repair(clean, &clean.replace("1)", "1"), "E_PARSE", clean);
    for (src, before, after) in [
        (
            "fn effect() { io.println(1); let p = mem.alloc(8); mem.free(p, 8) }",
            "effect() {",
            "effect() eff { io, mem } {",
        ),
        ("fn effect() eff {} { io.println(1) }", "eff {}", "eff {io}"),
        (
            "fn f()->i64 ens ret == 1{ io.println(1); ret 1 }",
            "1{",
            "1 eff { io } {",
        ),
        (
            "fn f() { io.println(1); io.println(2) }",
            "{ io.println(1)",
            "eff { io } { io.println(1)",
        ),
        (
            "fn f() { let p = mem.alloc(8); mem.free(p, 8) }",
            "{ let",
            "eff { mem } { let",
        ),
        (
            "pub fn f() eff { mem } { io.println(1) }",
            "mem }",
            "mem, io }",
        ),
        (
            "fn g() eff { io } { io.println(1) } fn f() { g() }",
            "f() {",
            "f() eff { io } {",
        ),
    ] {
        repair(src, src, "E_EFFECT_DENIED", &src.replace(before, after));
    }
}

#[test]
fn counted_loop_gets_a_replayed_invariant() {
    let body: String = (0..8)
        .map(|k| format!("let d{k} = 0; while d{k} < i dec i - d{k} {{ d{k} += 1; }} "))
        .collect();
    let src = format!("fn count(n: i64) -> i64 req n >= 0 req n <= 100 ens ret == n {{ let i = 0; while i < n dec n - i {{ {body} i = i + 1; }} ret i; }}");
    let expected = src.replace("dec n - i {", "dec n - i inv 0 <= i && i <= n {");
    repair(&src, &src, "E_POSTCOND_FAIL", &expected);
}

#[test]
fn never_adds_trust_effects() {
    for effect in ["raw_mem", "ffi", "diverge"] {
        let src = format!("fn g() eff {{ {effect} }} {{}} fn f() {{ g() }}");
        let case = Case::new(&src, &src);
        let json = case.locked(1);
        assert!(
            json.contains("E_EFFECT_DENIED") && !json.contains("certain"),
            "{json}"
        );
        assert_eq!(case.text(), src);
    }
}

#[test]
fn delimiter_repair_cannot_bypass_lock() {
    let src = "fn f() -> i64 { ret (1 }";
    let case = Case::new("fn f() -> i64 ens ret == 1 { ret 1 }", src);
    assert!(case.locked(1).contains("E_SPEC_WEAKENED"));
    assert_eq!(case.text(), src);
}

#[test]
fn semantic_strengthening_is_accepted_by_spec_lock() {
    let base = "fn f(n: i64) -> i64 req n >= 0 && n <= 100 ens ret >= -1 { ret n; }";
    for stronger in [
        "fn f(n: i64) -> i64 req n >= 0 && n <= 100 ens ret >= 0 { ret n; }",
        "fn f(n: i64) -> i64 req n >= 0 && n <= 100 ens ret >= 0 && ret == n { ret n; }",
        "fn f(n: i64) -> i64 req n >= 0 && n <= 100 ens ret == n { ret n; }",
    ] {
        let case = Case::new(base, stronger);
        assert!(case.locked(0).contains(r#""status": "clean""#));
    }
    let weaker = "fn f(n: i64) -> i64 req n >= 0 && n <= 100 ens ret >= -2 { ret n; }";
    let case = Case::new(base, weaker);
    assert!(case.locked(1).contains("E_SPEC_WEAKENED"));
}

#[test]
fn negated_counted_loop_repairs_measure_and_invariant() {
    let need_dec = "fn count(n: i64) -> i64 req n >= 0 && n <= 100 ens ret == n { let i = 0; while !(i >= n) inv 0 <= i && i <= n { i += 1; } ret i; }";
    repair(
        need_dec,
        need_dec,
        "E_LOOP_NON_TOTAL",
        &need_dec.replace("i <= n {", "i <= n dec n - i {"),
    );
    let need_inv = "fn count(n: i64) -> i64 req n >= 0 && n <= 100 ens ret == n { let i = 0; while !(i >= n) dec n - i { i += 1; } ret i; }";
    repair(
        need_inv,
        need_inv,
        "E_POSTCOND_FAIL",
        &need_inv.replace("dec n - i {", "dec n - i inv 0 <= i && i <= n {"),
    );
}
