use crate::{DiagCause, Diagnostic, Verifier};
use word_parse::{lexer::tokenize, parser::Parser};

fn diagnostics(source: &str) -> Vec<Diagnostic> {
    let program = Parser::new(tokenize(source).unwrap())
        .parse_program()
        .unwrap();
    let program = word_mono::monomorphize_program(&program).unwrap();
    Verifier::new(&program).verify_uncached().diagnostics
}

fn proves(source: &str) {
    let errors = diagnostics(source);
    assert!(errors.is_empty(), "{errors:#?}");
}

fn increments(count: usize, upper: usize, use_match: bool) -> String {
    let params = (0..count)
        .map(|i| format!("c{i}: bool"))
        .collect::<Vec<_>>()
        .join(", ");
    let mut source =
        format!("fn count({params}) -> i64 ens 0 <= ret && ret <= {upper} {{ let n: i64 = 0;");
    for i in 0..count {
        if use_match {
            source.push_str(&format!(
                "match c{i} {{ true => {{ n = n + 1; }}, false => {{}} }}"
            ));
        } else {
            source.push_str(&format!("if c{i} {{ n = n + 1; }}"));
        }
    }
    source.push_str("ret n; }");
    source
}

#[test]
fn independent_if_bounds() {
    for count in [7, 20, 50] {
        proves(&increments(count, count, false));
    }
}

#[test]
fn independent_match_bounds() {
    proves(&increments(50, 50, true));
}

#[test]
fn tight_bound_has_a_replayable_counterexample() {
    for use_match in [false, true] {
        let upper = increments(50, 49, use_match);
        let lower = increments(50, 50, use_match).replace("0 <= ret", "1 <= ret");
        for (source, bit) in [(upper, 1), (lower, 0)] {
            let errors = diagnostics(&source);
            assert_eq!(errors.len(), 1, "{errors:#?}");
            let failure = &errors[0];
            assert_eq!(failure.code, "E_POSTCOND_FAIL", "{failure:?}");
            assert_eq!(failure.cause, DiagCause::RealCounterexample, "{failure:?}");
            let model = failure.counterexample.as_ref().unwrap();
            for i in 0..50 {
                assert_eq!(model[&format!("c{i}")], bit);
            }
        }
    }
}

#[test]
fn signed_branch_offsets_replay_both_extrema() {
    let source = "fn count(a:bool,b:bool,c:bool,d:bool,e:bool,f:bool,g:bool,h:bool) -> i64
        ens 4 <= ret && ret <= 54 {
        let n = 14;
        if !a { n = n + 9; } else { n = n - 5; }
        if b { n = n + 3; } else { n = n + 9; }
        match c { true => { n = n - 2; }, false => { n = n - 5; } }
        if !d { n = n + 8; } else { n = n + 9; }
        match e { true => { n = n - 5; }, false => { n = n - 2; } }
        if !f { n = n - 1; } else { n = n + 8; }
        match g { true => { n = n - 1; }, false => { n = n + 1; } }
        if h { n = n - 4; } else { n = n + 8; }
        ret n;
    }";
    proves(source);
    for (wrong, result) in [
        (source.replace("4 <= ret", "5 <= ret"), 4),
        (source.replace("ret <= 54", "ret <= 53"), 54),
    ] {
        let errors = diagnostics(&wrong);
        assert_eq!(errors.len(), 1, "{errors:?}");
        assert_eq!(errors[0].code, "E_POSTCOND_FAIL");
        assert_eq!(errors[0].cause, DiagCause::RealCounterexample);
        assert_eq!(errors[0].counterexample.as_ref().unwrap()["n"], result);
    }
}

#[test]
fn overwriting_a_phi_does_not_reuse_its_bounds() {
    let errors = diagnostics(
        "fn reset(b: bool, x: i64) -> i64 ens 0 <= ret && ret <= 1 {
            let n = 0; if b { n = 1; } n = x; ret n;
        }",
    );
    assert_eq!(errors.len(), 1, "{errors:#?}");
    let failure = &errors[0];
    assert_eq!(failure.code, "E_POSTCOND_FAIL");
    assert_eq!(failure.cause, DiagCause::RealCounterexample);
    assert!(!(0..=1).contains(&failure.counterexample.as_ref().unwrap()["x"]));
}

#[test]
fn qualified_branches_preserve_correlations() {
    proves(
        "fn adjust(b: bool, x: i64) -> i64 req -100 <= x && x <= 100
            ens (b && ret == 5) || (!b && ret == -4) {
            let a = x; let y = x;
            if !b { a = a - 2; y = y + 2; }
            else { a = a + 3; y = y - 2; }
            ret a - y;
        }",
    );
    proves(
        "fn choose(k: i64, x: i64, y: i64) -> i64
            ens (k != 3 || ret == x) && (k == 3 || ret == y) {
            let r = y;
            match k { 3 => { r = x; }, _ => { r = y; } }
            ret r;
        }",
    );
}

#[test]
fn interval_hull_includes_every_live_match_arm() {
    let cases: String = (1..=10)
        .map(|i| format!("{i} => {{ n = {i}; }},"))
        .collect();
    let source = format!(
        "fn choose(k: i64) -> i64 ens -1 <= ret && ret <= 10 {{
            let n = -1; match k {{ {cases} }} ret n;
        }}"
    );
    proves(&source);
    for wrong in [
        source.replace("-1 <=", "0 <="),
        source.replace("<= 10", "<= 9"),
    ] {
        let errors = diagnostics(&wrong);
        assert_eq!(errors.len(), 1, "{errors:?}");
        assert_eq!(errors[0].code, "E_POSTCOND_FAIL", "{errors:?}");
    }
}

#[test]
fn wide_match_keeps_the_common_symbolic_offset() {
    let cases: String = (1..=10)
        .map(|i| format!("{i} => {{ n = x + {i}; }},"))
        .collect();
    let source = format!(
        "fn shift(k: i64, x: i64) -> i64 req 0 <= x && x <= 100
            ens x <= ret && ret <= x + 10 {{
            let n = x; match k {{ {cases} _ => {{ n = x; }} }} ret n;
        }}"
    );
    let implicit = source.replace("_ => { n = x; }", "");
    for program in [&source, &implicit] {
        proves(program);
        let wrong = program.replace("ret <= x + 10", "ret <= x + 9");
        let errors = diagnostics(&wrong);
        assert_eq!(errors.len(), 1, "{errors:?}");
        assert_eq!(errors[0].code, "E_POSTCOND_FAIL", "{errors:?}");
    }
    let wrong = implicit.replace("let n = x;", "let n = x - 1;");
    assert!(!diagnostics(&wrong).is_empty());
}

#[test]
fn conflicting_and_missing_arms_do_not_strengthen_a_bound() {
    for body in [
        "if b { n = 3; }",
        "match b { true => { n = 3; }, false => {} }",
        "if b { n = 3; } else { n = x; }",
        "match b { true => { n = 3; }, _ => { n = x; } }",
    ] {
        let source = format!(
            "fn choose(b: bool, x: i64) -> i64 ens ret == 3 {{
                let n = 0; {body} ret n;
            }}"
        );
        let errors = diagnostics(&source);
        assert_eq!(errors.len(), 1, "{body}: {errors:?}");
        let failure = &errors[0];
        assert_eq!(failure.code, "E_POSTCOND_FAIL", "{failure:?}");
        assert_eq!(failure.cause, DiagCause::RealCounterexample, "{failure:?}");
        assert_eq!(failure.counterexample.as_ref().unwrap()["b"], 0);
    }
}

#[test]
fn derived_bounds_do_not_displace_a_parent_guard() {
    let locals: String = (0..16).map(|i| format!("let x{i} = 0;")).collect();
    let writes: String = (0..16).map(|i| format!("x{i} = 1;")).collect();
    proves(&format!(
        "fn count(b: bool, c: bool) -> i64 ens b || ret == 0 {{
        {locals} if b {{ if c {{ {writes} }} }} ret x0; }}"
    ));
}

#[test]
fn negated_increments_retain_the_zero_witness() {
    let src = increments(50, 49, false).replace("if c", "if !c");
    let errors = diagnostics(&src);
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert_eq!(errors[0].code, "E_POSTCOND_FAIL");
    assert_eq!(errors[0].cause, DiagCause::RealCounterexample);
}

#[test]
fn wide_match_preserves_only_common_differences() {
    let arms: String = (1..=8)
        .map(|i| format!("{i} => {{ x = {i}; y = {i}; }},"))
        .collect();
    let source = format!(
        "fn f(k:i64) -> i64 ens ret == 0 {{
        let x=0; let y=0; match k {{ {arms} }} ret x-y; }}"
    );
    proves(&source);
    assert!(!diagnostics(&source.replace("y = 8;", "y = 7;")).is_empty());
    assert!(!diagnostics(&source.replace("let y=0;", "let y=1;")).is_empty());
}
