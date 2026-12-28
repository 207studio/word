use crate::Verifier;
use word_parse::{lexer::tokenize, parser::Parser};

fn check(source: &str, expected: Option<&str>) {
    let ast = Parser::new(tokenize(source).unwrap())
        .parse_program()
        .unwrap();
    let program = word_mono::monomorphize_program(&ast).unwrap();
    let errors = Verifier::new(&program).verify_uncached().diagnostics;
    let codes: Vec<_> = errors.iter().map(|d| (d.code, &d.message)).collect();
    assert!(
        expected.map_or(errors.is_empty(), |code| errors
            .iter()
            .any(|d| d.code == code)),
        "{source}\n{codes:?}"
    );
}

fn exact(prefix: &str, expr: &str, result: i64) {
    for (value, error) in [(result, None), (result + 1, Some("E_ASSERT_FAIL"))] {
        check(&format!("{prefix} assert({expr} == {value}); }}"), error);
    }
}

#[test]
fn a_single_continuing_arm_preserves_its_guard_after_independent_disjunctions() {
    let params = (0..12).map(|i| format!("p{i}:i64")).collect::<Vec<_>>();
    let facts: String = (0..12)
        .map(|i| format!("req p{i} == 0 || p{i} == 1\n"))
        .collect();
    let source = format!(
        "enum Step {{ Full(i64), End }}
         fn step(inout x:i64) -> Step req x >= 0 ens x >= 0
             ens ret == Step::End || x == old(x) - 1 {{
             if x == 0 {{ ret Step::End; }}
             x -= 1;
             ret Step::Full(x);
         }}
         fn drain({}) {facts} {{
             let x = 3;
             while let Step::Full(v) = step(x) inv x >= 0 dec x {{ let a = v; }}
         }}",
        params.join(", ")
    );
    check(&source, None);
    check(
        &source.replace("let a = v;", "x += 1;"),
        Some("E_LOOP_NO_PROGRESS"),
    );
}

#[test]
fn decreasing_state_on_the_continuing_match_arms() {
    let source = "enum Step { Yield(i64), End }
        struct Stream { remaining: i64 }
        fn advance(inout s: Stream) -> Step
            req s.remaining >= 0
            ens s.remaining >= 0
            ens ret == Step::End || s.remaining == old(s.remaining) - 1
        {
            if s.remaining == 0 { ret Step::End; }
            s.remaining -= 1;
            ret Step::Yield(s.remaining);
        }
        fn drain() {
            let s = Stream { remaining: 8 };
            while let Step::Yield(item) = advance(s) inv s.remaining >= 0 {
                if item > 2 { continue; }
            }
        }";
    check(source, None);
    check(
        &source.replace("if item > 2", "s.remaining = 8; if item > 2"),
        Some("E_LOOP_NON_TOTAL"),
    );
}

#[test]
fn multiple_affine_translations() {
    let source = "fn f(a: bool, b: bool) { let i = 0; let x = 0; while i < 8 {
        if a { i += 1; x += 2; } else { if b { i += 2; x += 4; } else { i += 3; x += 6; } }
    } assert(x == 2 * i); }";
    check(source, None);
    check(&source.replace("x += 6", "x += 5"), Some("E_ASSERT_FAIL"));
}

#[test]
fn reflected_interval() {
    let source = "fn f() { let i = 0; let x = 1; while i < 6 { x = -x; i += 1; } assert(x >= -1 && x <= 1); }";
    check(source, None);
    check(&source.replace("x <= 1", "x <= 0"), Some("E_ASSERT_FAIL"));
}

#[test]
fn constant_back_edge() {
    exact(
        "fn f() { let i = 0; let x = 0; while i < 5 { x = 2; i += 1; }",
        "x",
        2,
    );
}

#[test]
fn break_after_update() {
    exact(
        "fn f() { let i = 0; while i < 10 { i += 1; if i >= 5 { break; } }",
        "i",
        5,
    );
}

#[test]
fn stride_exit() {
    exact("fn f() { let i = 0; while i < 7 { i += 2; }", "i", 8);
}

#[test]
fn reset_requires_progress_on_every_path() {
    for source in [
        "fn f(i: i64) { let x = 0; while i < 5 { x = 2; i += 1; } assert(x == 2); }",
        "fn f(b: bool) { let i = 0; let x = 0; while i < 5 { i += 1; if b { continue; } x = 2; } assert(x == 2); }",
    ] {
        check(source, Some("E_ASSERT_FAIL"));
    }
}

#[test]
fn break_does_not_inherit_the_repeating_bound() {
    check(
        "fn f() { let i = 8; while i > 0 { i -= 1; if i <= 3 { break; } } assert(i > 3); }",
        Some("E_ASSERT_FAIL"),
    );
}

#[test]
fn stride_preserves_nonzero_residue_across_zero() {
    exact("fn f() { let i = 7; while i > -4 { i -= 3; }", "i", -5);
    check(
        "fn f(b: bool) { let i = 0; while i < 7 { if b { i += 1; continue; } i += 2; } assert(i == 8); }",
        Some("E_ASSERT_FAIL"),
    );
}

#[test]
fn nested_stride_exit() {
    exact(
        "fn f() { let x = 0; for i in 0..4 { let j = 0; while j < 7 { j += 2; x += 3; } }",
        "x",
        48,
    );
}

#[test]
fn local_constants_and_loop_forms() {
    for (before, inside) in [("let inc = 1;", ""), ("", "let inc = 1;")] {
        for body in [
            format!("for i in 0..10 {{ {inside} c += inc; }}"),
            format!("let i = 0; while i < 10 {{ {inside} c += inc; i += 1; }}"),
            format!("let i = 0; while i < 10 inv i >= 0 dec 10 - i {{ {inside} assert(i < 10); c += inc; i += 1; }}"),
        ] {
            exact(&format!("fn f() {{ let c = 0; {before} {body}"), "c", 10);
        }
    }
}

#[test]
fn nested_loop_translation() {
    exact(
        "fn f() { let c = 0; for i in 0..10 { for j in 0..10 { c += 1; } }",
        "c",
        100,
    );
}

#[test]
fn loop_join_and_continue() {
    exact("fn f(b: bool) { let i = 0; let c = 0; while i < 12 { i += 1; if b { c += 2; continue; } c += 1; c += 1; }", "c", 24);
    check("fn f(b: bool) { let i = 0; let c = 0; while i < 12 { i += 1; if b { continue; } c += 2; } assert(c == 24); }", Some("E_ASSERT_FAIL"));
}

#[test]
fn loop_break_guard() {
    check("fn f(view v: Slice<i64>) { let i = 0; while true { if i >= v.len { break; } let x = v[i]; i += 1; } assert(i == v.len); }", None);
    check("fn f(view v: Slice<i64>, b: bool) { let i = 0; while true { if i >= v.len { break; } if b { continue; } i += 1; } }", Some("E_LOOP_NO_PROGRESS"));
    check("fn f(view v: Slice<i64>, b: bool) { let i = 0; while true { if i >= v.len { break; } if b { break; } i += 1; } assert(i == v.len); }", Some("E_ASSERT_FAIL"));
}

#[test]
fn loop_adjacent_reads() {
    let source = "fn f(view v: Slice<i64>) { let i = 0; while i + 1 < v.len { let x = v[i]; let y = v[i + 1]; i += 1; } }";
    check(source, None);
    check(
        &source.replace("v[i + 1]", "v[i + 2]"),
        Some("E_SLICE_BOUNDS"),
    );
}

#[test]
fn loop_composes_mutable_model_updates() {
    let start = "opaque struct Buffer { used: i64 }
        model size: i64 = used
        fn grow(inout b: Buffer) req b.size < 900 ens b.size == old(b.size) + 1 { b.used += 1; }
        fn read(view b: Buffer, at: i64) req at >= 0 && at < b.size {}
        fn f() { let b = Buffer { used: 0 }; let i = 0;
        while i < 10 { grow(b); grow(b); i += 1; }";
    exact(start, "b.size", 20);
    check(&format!("{start} read(b, 19); }}"), None);
    check(&format!("{start} read(b, 20); }}"), Some("E_PRECOND_FAIL"));
}

#[test]
fn loop_sequence_suffix() {
    let decl = "struct Log { used: i64, ghost data: Seq<i64> = seq_empty() }
        model size: i64 = used
        inv used >= 0 && seq_len(data) <= used
        fn record(inout b: Log, own x: i64) req b.size < 900
            ens b.size == old(b.size) + 1
            ens b.data == seq_push(old(b.data), old(x))
        { b.used += 1; ghost b.data = seq_push(b.data, x); }";
    let start = format!("{decl} fn f(flag: bool) {{ let b = Log {{ used: 0 }};");
    exact(
        &format!("{start} for i in 0..10 {{ record(b, i); record(b, i); }} assert(b.size == 20);"),
        "seq_get(b.data, 19)",
        9,
    );
    for extra in [
        "assert(seq_len(b.data) == i * 2);",
        "assert(i == 0 || seq_get(b.data, 2 * i - 1) == i - 1);",
    ] {
        let annotated = format!(
            "{start} for i in 0..10 {{ {extra} record(b, i); record(b, i); }} assert(b.size == 20);"
        );
        exact(&annotated, "seq_get(b.data, 19)", 9);
    }
    check(
        &format!(
            "{start} for i in 0..10 {{ assert(i == 0 || seq_get(b.data, 2 * i - 1) == i);
                record(b, i); record(b, i); }} }}"
        ),
        Some("E_ASSERT_FAIL"),
    );
    let more = format!(
        "{start} let i = 1;
        while i < 9 inv i >= 1 dec 9 - i {{
            let next = 2 * i + 3;
            record(b, i); record(b, next);
            assert(i < 9);
            i += 2; record(b, i);
        }}
        assert(b.size == 12);
        assert(seq_get(b.data, 9) == 7);
        assert(seq_get(b.data, 11) == 9);"
    );
    exact(&more, "seq_get(b.data, 10)", 17);
    let nested = format!(
        "{decl}
        opaque struct Journal {{ inner: Log }}
        model count: i64 = inner.size
        model events: Seq<i64> = inner.data
        fn log(inout a: Journal, n: i64) req a.count < 900
            ens a.count == 1 + old(a.count)
            ens seq_push(old(a.events), n) == a.events
        {{ record(a.inner, n); }}
        fn f() {{
        let b = Journal {{ inner: Log {{ used: 0 }} }};
        let i = 0;
        while true {{
            if i >= 4 {{ break; }}
            let j = 0;
            while true {{ if j >= 1 {{ break; }} j += 1; }}
            log(b, i);
            i += 1;
        }}
        assert(b.count == 4);"
    );
    exact(&nested, "seq_get(b.events, 3)", 3);
    let split = format!(
        "{start} let i = 0;
        while i < 6 {{
            i += 1;
            if flag {{ record(b, i); continue; }}
            record(b, i + 1);
        }}
        assert(b.size == 6);"
    );
    check(
        &format!("{split} assert(seq_get(b.data, 5) == 6); }}"),
        Some("E_ASSERT_FAIL"),
    );
    check(
        &format!("{split} assert(seq_get(b.data, 5) == 7); }}"),
        Some("E_ASSERT_FAIL"),
    );
}

#[test]
fn loop_inference_does_not_discharge_incorrect_written_obligations() {
    for (extra, code) in [
        ("inv c == 0", "E_LOOP_INV_PRESERVE"),
        ("dec i", "E_LOOP_NO_PROGRESS"),
    ] {
        check(&format!("fn f() {{ let i = 0; let c = 0; while i < 10 {extra} {{ let k = 1; c += k; i += 1; }} }}"), Some(code));
    }
}

#[test]
fn loop_join_retains_correlated_affine_updates() {
    let source = "fn f(b: bool) { let i = 0; let c = 0; while i < 10 {
        if b { i += 1; c += 2; } else { i += 2; c += 4; }
    } assert(c == i * 2); }";
    check(source, None);
    check(&source.replace("c += 4", "c += 5"), Some("E_ASSERT_FAIL"));
}

#[test]
fn loop_variable_progress_respects_remaining_distance() {
    for (guard, clauses, assertion) in [
        ("i < end", "", ""),
        ("end > i", "inv i >= 0 dec end - i", "assert(i < end);"),
    ] {
        let source = format!(
            "fn advance(room: i64, k: i64) -> i64 req room > 0 ens ret > 0 && ret <= room {{
                if k > 0 && k < room {{ ret k; }}
                ret room;
            }}
            fn f(end: i64, k: i64) req end >= 0 {{
                let i = 0;
                while {guard} {clauses} {{
                    {assertion}
                    let step = advance(end - i, k);
                    let delta = step;
                    i += delta;
                }}
                assert(end != 0 || i == 0);
                assert(i == end);
            }}"
        );
        check(&source, None);
        check(
            &source.replace("i == end", "i > end"),
            Some("E_ASSERT_FAIL"),
        );
    }
}

#[test]
fn loop_stride_preserves_skipped_entry_and_allows_overshoot() {
    let source = "fn f(limit: i64, step: i64) req limit < 50 && step >= 1 && step <= 4 {
        let i = 0;
        while i < limit { let alias = step; i += alias; }
        assert(limit > 0 || i == 0);
        assert(limit <= 0 || i < limit + step);
    }";
    check(source, None);
    check(
        &source.replace("i < limit + step", "i <= limit"),
        Some("E_ASSERT_FAIL"),
    );
}

#[test]
fn loop_step_bounds_are_checked_on_each_edge() {
    for (edge, check_step) in [
        ("break;", ""),
        ("continue;", ""),
        ("", ""),
        ("", "assert(i > 0);"),
    ] {
        let source = format!(
            "fn f(n: i64, b: bool, s: i64) req n >= 0 && n < 20 && s >= 1 && s <= 5 {{
                let i = 0;
                while i < n inv i >= 0 dec n - i {{
                    let step = s;
                    if b {{ i += step; {edge} }} else {{ i += 1; }}
                    {check_step}
                }}
                assert(n > 0 || i == 0);
                assert(i < n + s);
            }}"
        );
        check(&source, None);
        check(
            &source.replace("i < n + s", "i <= n"),
            Some("E_ASSERT_FAIL"),
        );
    }
}

#[test]
fn stride_narrows_break_bound() {
    let source = "fn probe() -> i64 ens ret <= 13 { let i = 0; while i < 12 { if i >= 6 { i += 7; break; } i += 2; } ret i; }";
    check(source, None);
    check(
        &source.replace("ret <= 13", "ret <= 6"),
        Some("E_POSTCOND_FAIL"),
    );
}

#[test]
fn continue_joins_unchanged_and_reset_ranges() {
    let source = "fn probe() -> i64 ens ret >= 5 && ret <= 9 { let i = 0; let x = 5; while i < 4 { i += 1; if i < 4 { continue; } x = 9; } ret x; }";
    check(source, None);
    check(
        &source.replace("ret >= 5 && ret <= 9", "ret == 5"),
        Some("E_POSTCOND_FAIL"),
    );
}

#[test]
fn nested_break_bounds_partial_progress() {
    let source = "fn probe(flag: bool) -> i64 ens ret >= 0 { let i = 0; let x = 0; while i < 3 { let j = 8; while j > -5 { if flag { break; } j -= 3; x += 1; } i += 1; } ret x; }";
    check(source, None);
    check(
        &source.replace("ret >= 0", "ret == 15"),
        Some("E_POSTCOND_FAIL"),
    );
}
