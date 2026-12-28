mod support;

use std::fs;
use support::Scratch;

fn verify(case: &Scratch, source: &str, errors: &[(&str, &str)]) {
    fs::write(case.0.join("input.word"), source).unwrap();
    let output = case
        .wordc(&["verify", "input.word"])
        .arg(concat!(
            "--std=",
            env!("CARGO_MANIFEST_DIR"),
            "/../../std/word-std"
        ))
        .env("WORD_CACHE_DIR", case.0.join("cache"))
        .output()
        .unwrap();
    let err = String::from_utf8(output.stderr).unwrap();
    assert_eq!(
        output.status.code(),
        Some(i32::from(!errors.is_empty())),
        "{err}"
    );
    for (name, code) in errors {
        assert!(
            err.lines()
                .any(|line| line.contains(code) && line.contains(&format!("{name}`"))),
            "{err}"
        );
    }
}

#[test]
fn sequential_vector_loops_preserve_each_progress_measure() {
    let case = Scratch::new();
    let mut source = String::from(
        "use std_core::*; use std_collections::*;
         fn main() -> i64 eff { mem, io } {",
    );
    for i in 0..6 {
        source.push_str(&format!(
            "let v{i}: Vec<i64> = vec_new();
             for i in 0..3 inv v{i}.len() == i {{ v{i}.push(i); }}
             while let .Some(x) = v{i}.pop() dec v{i}.len {{ io.println(x); }}
             "
        ));
    }
    source.push_str("ret 0; }");
    verify(&case, &source, &[]);
    verify(
        &case,
        &source.replace("dec v0.len", "dec 1"),
        &[("main", "E_LOOP_NO_PROGRESS")],
    );
    verify(
        &case,
        &source.replace("dec v5.len", "dec 1"),
        &[("main", "termination measure `1` does not strictly decrease")],
    );
}

#[test]
fn written_properties_preserve_counter_inference() {
    let mut source = String::new();
    for start in [0, 1] {
        for mask in 0..32 {
            let clause = |bit, text| if mask & bit != 0 { text } else { "" };
            let lower_bound = format!("inv i >= {start}");
            let lower = clause(1, &lower_bound);
            let upper = clause(2, "inv i <= n");
            let dec = clause(4, "dec n - i");
            let effect = clause(8, "eff { diverge }");
            let counter = format!("inv c == i - {start}");
            let count = clause(4, &counter);
            let assertion = format!("assert(c == i - {start} && i < n);");
            let check = clause(16, &assertion);
            source.push_str(&format!(
                r#"
fn count_while_{start}_{mask}(n: i64) -> i64 req n >= {start} ens ret == n - {start} {effect} {{
    let i = {start}; let c = 0;
    while i < n {lower} {upper} {dec} {{ {check} c += 1; i += 1; }}
    ret c;
}}
fn count_for_{start}_{mask}(n: i64) -> i64 req n >= {start} ens ret == n - {start} {effect} {{
    let c = 0;
    for i in {start}..n {lower} {upper} {count} {{ {check} c += 1; }}
    ret c;
}}
"#
            ));
        }
    }
    source.push_str(
        r#"
fn count_for(n: i64) -> i64 req n >= 0 ens ret == n {
    let c = 0;
    for i in 0..n { c += 1; }
    ret c;
}
fn partial(b: bool) -> i64 ens ret == 5 eff { diverge } {
    let i = 0;
    while i < 5 { if b { i += 1; } }
    ret i;
}
fn skipped(n: i64) -> i64 req n >= 0 ens ret == 9 {
    let i = 9;
    for i in 0..n inv n > 0 { assert(i < n); }
    for i in 4..1 inv false { assert(false); }
    ret i;
}
fn narrow(n: u8) -> u8 ens ret == n {
    let c: u8 = 0; let i: u8 = 0;
    while i < n inv i <= n dec n - i { c += 1; i += 1; }
    ret c;
}
fn single() -> i64 ens ret == 1 {
    let i = 0;
    while i < 1 inv 0 <= i && i <= 2 dec 1 - i { i += 1; }
    ret i;
}
"#,
    );
    verify(&Scratch::new(), &source, &[]);
}

#[test]
fn written_obligations_still_fail() {
    verify(
        &Scratch::new(),
        r#"
fn entry() { let i = 0; while i < 5 inv i > 0 dec 5 - i { i += 1; } }
fn preserve() { let i = 0; while i < 5 inv i < 5 dec 5 - i { i += 1; } }
fn measure() eff { diverge } { let i = 0; while i < 5 inv i >= 0 dec i { i += 1; } }
fn wrong() { let i = 0; while i < 5 inv i >= 0 dec 5 - i { assert(i < 4); i += 1; } }
fn early() -> i64 ens ret == 5 { let c = 0; for i in 0..5 { if i == 2 { break; } c += 1; } ret c; }
fn empty(n: i64) req n >= 0 ens n > 0 { for i in 0..n inv n > 0 {} }
fn overflow(n: u8) -> u8 {
    let c: u8 = 1; let i: u8 = 0;
    while i < n inv i <= n dec n - i { c += 1; i += 1; }
    ret c;
}
fn overshoot() -> i64 ens ret == 1 {
    let i = 0;
    while i < 1 inv 0 <= i && i <= 2 dec 2 - i { i += 2; }
    ret i;
}
fn bad_fill(inout s: Slice<i64>) req s.len >= 1 eff { mem } {
    for i in 0..s.len inv forall k in 0..i => s[k] == k { s[i] = 9; }
}
fn bad_perm(inout xs: Slice<i64>) eff { mem } {
    ghost let before: Seq<i64> = seq_view(xs);
    for i in 0..xs.len inv perm(xs, before) { xs[i] = 2; }
}
"#,
        &[
            ("entry", "E_LOOP_INV_ENTRY"),
            ("preserve", "E_LOOP_INV_PRESERVE"),
            ("measure", "E_LOOP_NO_PROGRESS"),
            ("wrong", "E_ASSERT_FAIL"),
            ("early", "E_POSTCOND_FAIL"),
            ("empty", "E_POSTCOND_FAIL"),
            ("overflow", "E_INT_OVERFLOW"),
            ("overshoot", "E_POSTCOND_FAIL"),
            ("bad_fill", "not preserved"),
            ("bad_perm", "not preserved"),
        ],
    );
}

#[test]
fn vector_bounds_follow_only_proved_length_changes() {
    let case = Scratch::new();
    verify(
        &case,
        r#"
use std_core::*;
use std_collections::*;
fn next(x: i64) -> i64 { ret wrapping_add(x, 1); }
fn inc(inout v: Vec<i64>) ens v.len == old(v.len) eff { mem } {
    for i in 0..v.len() { v[i] = next(v[i]); }
}
fn append() -> i64 eff { mem } {
    let v: Vec<i64> = vec_new();
    for i in 0..10 { v.push(i); }
    let third = v[3];
    inc(v);
    ret wrapping_add(third, v[3]);
}
fn indexed(inout v: Vec<i64>) ens v.len == old(v.len) eff { mem } {
    let n = v.len();
    for i in 0..n { v[i] = i; }
}
fn push(n: i64) -> i64 req n >= 0 && n <= 10 ens ret == n eff { mem } {
    let v: Vec<i64> = vec_new();
    for i in 0..n { v.push(i); let x = v[i]; }
    ret v.len();
}
fn fill() -> i64 ens ret == 12 eff { mem } {
    let v: Vec<i64> = vec_new();
    for i in 0..5 inv v.len() == i inv forall k in 0..i => vec_at(v, k) == k * 3 { v.push(i * 3); }
    ret v[4];
}
fn append_first(inout v: Vec<i64>, n: i64) req n >= 0 ens n > 0 || v.len == old(v.len) eff { mem } {
    for i in 0..n { v.push(i); break; }
}
fn fill_maybe(n: i64) req 0 <= n && n <= 24 eff { mem } {
    let v: Vec<i64> = vec_new();
    for i in 0..n inv n > 0 inv forall j in 0..i => vec_at(v, j) == j { v.push(i); }
    assert(v.len() == n);
    if n > 0 { assert(v[n-1] == n-1); }
}
"#,
        &[],
    );
    verify(
        &case,
        r#"
use std_core::*;
use std_collections::*;
fn resized(inout v: Vec<i64>) ens v.len == old(v.len) eff { mem } {
    let n = v.len();
    for i in 0..n { v[i] = i; v.push(i); }
}
fn skip_push() eff { mem } {
    let v: Vec<i64> = vec_new();
    for i in 0..5 { if i > 0 { v.push(i); } let x = v[i]; }
}
fn broken() eff { mem } {
    let v: Vec<i64> = vec_new();
    for i in 0..5 inv v.len() == i { v.push(i); v.push(i); }
}
"#,
        &[
            ("resized", "E_POSTCOND_FAIL"),
            ("skip_push", "E_PRECOND_FAIL"),
            ("broken", "E_LOOP_INV_PRESERVE"),
        ],
    );
}

#[test]
fn quantified_and_permutation_invariants_reach_for_exit() {
    verify(
        &Scratch::new(),
        r#"
fn fill(inout s: Slice<i64>) -> i64 req s.len >= 1 ens ret == (s.len - 1) * 3 eff { mem } {
    for i in 0..s.len inv forall k in 0..i => s[k] == k * 3 { s[i] = i * 3; }
    ret s[s.len - 1];
}
fn reverse(inout xs: Slice<i64>) ens perm(xs, old(xs)) eff { mem } {
    ghost let before: Seq<i64> = seq_view(xs);
    let n = slice.len(xs);
    for i in 0..n inv perm(xs, before) {
        let j = n - 1 - i;
        let t = xs[i];
        xs[i] = xs[j];
        xs[j] = t;
    }
}
"#,
        &[],
    );
}

#[test]
fn replay_reports_only_the_accepted_plan() {
    let case = Scratch::new();
    fs::write(
        case.0.join("input.word"),
        "fn counter(n: i64) -> i64 req n >= 0 ens ret == n {
    let i = 0; let c = 0;
    while i < n inv i >= 0 dec n - i { c += 1; i += 1; }
    ret c;
}",
    )
    .unwrap();
    fs::write(
        case.0.join("old.tsv"),
        "input.word\t3\t5\t1\tinv\tc == i\ninput.word\t3\t5\t2\tdec\tn - i\n",
    )
    .unwrap();
    for written_only in [false, true] {
        let output = case
            .wordc(&["verify", "input.word", "--no-cache"])
            .env("WORD_LOOP_REPLAY", "old.tsv")
            .env(
                "WORD_LOOP_WRITTEN_ONLY",
                if written_only { "1" } else { "0" },
            )
            .output()
            .unwrap();
        let err = String::from_utf8(output.stderr).unwrap();
        assert_eq!(output.status.code(), Some(i32::from(written_only)), "{err}");
        assert_eq!(err.matches("word3-loop\t").count(), 1, "{err}");
        assert_eq!(
            err.matches("word3-replay\t").count(),
            if written_only { 0 } else { 2 },
            "{err}"
        );
        assert_eq!(err.contains("E_SHADOW_REPLAY"), written_only, "{err}");
    }
}
