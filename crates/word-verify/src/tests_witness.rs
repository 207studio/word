use std::collections::BTreeMap;

use word_hash::ProofCache;
use word_parse::lexer::tokenize;
use word_parse::parser::Parser;

use crate::{DiagCause, Diagnostic, Verifier};

type Witness = BTreeMap<String, i128>;

fn verify(src: &str) -> Vec<Diagnostic> {
    let tokens = tokenize(src).expect("tokenize");
    let prog = Parser::new(tokens).parse_program().expect("parse");
    let mut cache = ProofCache::load("/tmp/word_witness_unused_cache");
    Verifier::new(&prog).verify_program(&mut cache, false).diagnostics
}

fn assert_unconfirmed(src: &str, code: &str) {
    let diags = verify(src);
    assert!(diags.iter().any(|d| d.code == code), "expected {code}: {diags:?}");
    for d in &diags {
        assert_eq!(d.cause, DiagCause::UnconfirmedCounterexample, "{d:?}");
        assert_eq!(d.counterexample, None, "{d:?}");
    }
}

fn assert_real(src: &str, code: &str, falsifies: impl Fn(&Witness) -> bool) {
    let diags = verify(src);
    let d = diags.iter().find(|d| d.code == code).unwrap_or_else(|| panic!("expected {code}: {diags:?}"));
    assert_eq!(d.cause, DiagCause::RealCounterexample, "{d:?}");
    let witness = d.counterexample.as_ref().expect("counterexample");
    assert!(falsifies(witness), "witness does not falsify: {witness:?}");
}

#[test]
fn square_is_never_reported_with_an_impossible_model() {
    let src = r#"
        fn sq_nonneg(x: i64) -> i64
            req x >= -1000 && x <= 1000
            ens ret >= x
        {
            ret x * x;
        }
    "#;
    let diags = verify(src);
    assert_eq!(diags.len(), 1, "{diags:?}");
    assert_eq!(diags[0].code, "E_POSTCOND_FAIL");
    assert_eq!(diags[0].cause, DiagCause::UnconfirmedCounterexample);
    assert_eq!(diags[0].counterexample, None);
    let json = diags[0].to_json();
    assert!(json.contains("\"cause\": \"unconfirmed_counterexample\""), "{json}");
    assert!(json.contains("\"counterexample\": null"), "{json}");
    assert!(diags[0].message.contains("could not be confirmed as a violation"), "{}", diags[0].message);
}

#[test]
fn sign_restricted_product_is_unconfirmed() {
    assert_unconfirmed(
        r#"
        fn prod_pos(x: i64, y: i64) -> i64
            req x >= 1 && x <= 1000 && y >= 1 && y <= 1000
            ens ret >= x + y - 1
        {
            ret x * y;
        }
    "#,
        "E_POSTCOND_FAIL",
    );
}

#[test]
fn modulo_range_is_unconfirmed() {
    assert_unconfirmed(
        r#"
        fn mod_range(x: i64, m: i64) -> i64
            req x >= 0 && x <= 1000 && m >= 1 && m <= 100
            ens ret <= x && ret < m && ret * 2 <= 200
        {
            ret x % m;
        }
    "#,
        "E_POSTCOND_FAIL",
    );
}

#[test]
fn bit_operation_bounds_are_unconfirmed() {
    assert_unconfirmed(
        r#"
        fn band_bound(x: i64) -> i64
            req x >= 0 && x <= 100
            ens ret >= 0
        {
            ret (x & 12) - (x & 8);
        }

        fn xor_self(x: i64) -> i64
            req x >= 0 && x <= 100
            ens ret == 0
        {
            ret x ^ x;
        }

        fn shr_bound(x: i64) -> i64
            req x >= 4 && x <= 100
            ens ret >= 1
        {
            ret x >> 2;
        }
    "#,
        "E_POSTCOND_FAIL",
    );
}

#[test]
fn one_array_element_cannot_hold_two_values() {
    assert_unconfirmed(
        r#"
        fn same_element(view s: Slice<i64>) -> i64
            req s.len > 0
            ens ret == 0
        {
            let a: i64 = s[0];
            let b: i64 = s[0];
            ret a - b;
        }
    "#,
        "E_POSTCOND_FAIL",
    );
}

#[test]
fn overwritten_array_element_is_not_a_free_input() {
    let src = r#"
        fn stored(arr: [i64; 2]) -> i64
            ens ret == 5
        {
            arr[0] = 5;
            ret arr[0];
        }
    "#;
    for d in verify(src) {
        assert_ne!(d.cause, DiagCause::RealCounterexample, "{d:?}");
    }
}

#[test]
fn genuine_linear_bugs_keep_falsifying_witnesses() {
    assert_real(
        "fn bad_abs(x: i64) -> i64 ens ret >= 0 { ret x; }",
        "E_POSTCOND_FAIL",
        |w| w["x"] < 0,
    );
    assert_real(
        "fn bad_index(arr: [i64; 4], idx: i64) -> i64 req idx >= 0 && idx <= 4 { ret arr[idx]; }",
        "E_BOUNDS_UNPROVEN",
        |w| w["idx"] == 4,
    );
    assert_real(
        "fn bad_div(a: i64, d: i64) -> i64 req d >= 0 { ret a / d; }",
        "E_DIV_BY_ZERO",
        |w| w["d"] == 0,
    );
    assert_real("fn bad_inc(x: i64) -> i64 { ret x + 1; }", "E_INT_OVERFLOW", |w| w["x"] == i64::MAX as i128);
}

#[test]
fn genuine_nonlinear_bugs_are_confirmed_by_recomputation() {
    assert_real(
        "fn bad_sq(x: i64) -> i64 req x >= -1000 && x <= 1000 ens ret > 0 { ret x * x; }",
        "E_POSTCOND_FAIL",
        |w| w["x"] * w["x"] <= 0,
    );
    assert_real(
        r#"
        fn bad_product(x: i64, y: i64) -> i64
            req x >= 5 && x <= 1000 && y >= 7 && y <= 1000
            ens ret < 35
        {
            ret x * y;
        }
    "#,
        "E_POSTCOND_FAIL",
        |w| w["x"] * w["y"] >= 35,
    );
    assert_real(
        "fn bad_mod(x: i64) -> i64 req x >= 0 && x <= 1000 ens ret < 3 { ret x % 7; }",
        "E_POSTCOND_FAIL",
        |w| w["x"] % 7 >= 3,
    );
    assert_real(
        "fn bad_quotient(x: i64) -> i64 req x >= 0 && x <= 1000 ens ret < 3 { ret x / 7; }",
        "E_POSTCOND_FAIL",
        |w| w["x"] / 7 >= 3,
    );
}

#[test]
fn unrepaired_nonlinear_bug_never_carries_a_wrong_model() {
    let src = r#"
        fn bad_product(x: i64, y: i64) -> i64
            req x >= 1 && x <= 1000 && y >= 1 && y <= 1000
            ens ret <= 1000
        {
            ret x * y;
        }
    "#;
    let diags = verify(src);
    assert_eq!(diags.len(), 1, "{diags:?}");
    match &diags[0].counterexample {
        Some(w) => assert!(w["x"] * w["y"] > 1000, "{w:?}"),
        None => assert_eq!(diags[0].cause, DiagCause::UnconfirmedCounterexample),
    }
}

#[test]
fn merged_branches_and_matches_are_confirmed() {
    assert_real(
        r#"
        fn bad_branch(x: i64) -> i64
            req x >= -10 && x <= 10
            ens ret >= 0
        {
            let r: i64 = 0;
            if x < 0 {
                r = x;
            }
            ret r;
        }
    "#,
        "E_POSTCOND_FAIL",
        |w| w["x"] < 0,
    );
    assert_real(
        r#"
        fn bad_match(k: i64) -> i64 {
            let d: i64 = 1;
            match k {
                0 => { d = 0 },
                _ => { d = 1 },
            }
            ret 10 / d;
        }
    "#,
        "E_DIV_BY_ZERO",
        |w| w["k"] == 0,
    );
}

#[test]
fn callee_results_effects_and_elements_are_legitimate_witnesses() {
    assert_real(
        r#"
        fn pick() -> i64
            ens ret >= 0
        {
            ret 1;
        }

        fn needs_positive() -> i64
            ens ret > 0
        {
            let r: i64 = pick();
            ret r;
        }
    "#,
        "E_POSTCOND_FAIL",
        |w| w["r"] == 0,
    );
    assert_real(
        r#"
        fn now() -> i64
            eff { clock }
            ens ret > 0
        {
            let t: i64 = clock.now_ns();
            ret t;
        }
    "#,
        "E_POSTCOND_FAIL",
        |w| w["t"] == 0,
    );
    assert_real(
        "fn first(view s: Slice<i64>) -> i64 req s.len > 0 ens ret > 0 { ret s[0]; }",
        "E_POSTCOND_FAIL",
        |w| w["s.len"] > 0,
    );
    assert_real(
        r#"
        struct Cell { val: i64 }

        fn clear(c: Cell) -> i64
            ens c.val == 0
        {
            c.val = 0;
            ret 0;
        }

        fn divide_after_clear() -> i64 {
            let s = Cell { val: 5 };
            clear(s);
            ret 100 / s.val;
        }
    "#,
        "E_DIV_BY_ZERO",
        |w| w["s.val"] == 0,
    );
}

#[test]
fn loop_model_that_satisfies_the_condition_is_dropped() {
    let src = r#"
        fn in_loop(n: i64, x: i64) -> i64
            req n >= 0 && n <= 10 && x >= -100 && x <= 100
        {
            let i: i64 = 0;
            while i < n
                inv i >= 0 && i <= n
                dec n - i
            {
                let p: i64 = x * x;
                let q: i64 = 10 / (p - x + 1);
                i = i + 1;
            }
            ret i;
        }
    "#;
    let diags = verify(src);
    let d = diags.iter().find(|d| d.code == "E_DIV_BY_ZERO").unwrap_or_else(|| panic!("{diags:?}"));
    assert_eq!(d.cause, DiagCause::InsufficientInvariant, "{d:?}");
    assert_eq!(d.counterexample, None, "{d:?}");
}
