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
    Verifier::new(&prog)
        .verify_program(&mut cache, false)
        .diagnostics
}

fn assert_unconfirmed(src: &str, code: &str, nonlinear: bool) {
    let diags = verify(src);
    assert!(
        diags.iter().any(|d| d.code == code),
        "expected {code}: {diags:?}"
    );
    for d in &diags {
        assert_eq!(d.cause, DiagCause::UnconfirmedCounterexample, "{d:?}");
        assert_eq!(d.counterexample, None, "{d:?}");
        assert_eq!(d.hint().contains("--solver=z3"), nonlinear, "{d:?}");
    }
}

fn assert_real(src: &str, code: &str, falsifies: impl Fn(&Witness) -> bool) {
    let diags = verify(src);
    let d = diags
        .iter()
        .find(|d| d.code == code)
        .unwrap_or_else(|| panic!("expected {code}: {diags:?}"));
    assert_eq!(d.cause, DiagCause::RealCounterexample, "{d:?}");
    assert_eq!(d.classification(), "counterexample");
    assert!(!d.hint().contains("--solver=z3"));
    let witness = d.counterexample.as_ref().expect("counterexample");
    assert!(falsifies(witness), "witness does not falsify: {witness:?}");
}

#[test]
fn undefined_postcondition_name_is_a_semantic_error() {
    let errors = verify("fn f() -> i64 ens ret == unknown { ret 0; }");
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert_eq!(errors[0].classification(), "semantic", "{errors:?}");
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
    assert!(
        diags[0]
            .hint()
            .ends_with("; retry with `--solver=z3` for nonlinear arithmetic"),
        "{diags:?}"
    );
    let mut options = crate::ProofOptions::default();
    options.enable_z3();
    let program = Parser::new(tokenize(src).unwrap()).parse_program().unwrap();
    let with_solver = Verifier::new(&program)
        .with_options(&options)
        .verify_uncached();
    assert!(with_solver
        .diagnostics
        .iter()
        .all(|d| !d.hint().contains("--solver=z3")));
    let json = diags[0].to_json();
    assert!(
        json.contains("\"cause\": \"unconfirmed_counterexample\""),
        "{json}"
    );
    assert!(json.contains("\"counterexample\": null"), "{json}");
    assert!(json.contains(r#""classification": "solver_incomplete""#));
    assert!(
        diags[0]
            .message
            .contains("could not be confirmed as a violation"),
        "{}",
        diags[0].message
    );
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
        true,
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
        true,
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
        false,
    );
}

#[test]
fn one_array_element_cannot_hold_two_values() {
    let diags = verify(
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
    );
    assert!(diags.is_empty(), "{diags:?}");
    assert_real(
        "fn f(view s: Slice<i64>) -> i64 req s.len > 0 ens ret != 0 { ret s[0] - s[0]; }",
        "E_POSTCOND_FAIL",
        |w| w["s.len"] > 0,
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
    assert_real(
        "fn bad_inc(x: i64) -> i64 { ret x + 1; }",
        "E_INT_OVERFLOW",
        |w| w["x"] == i64::MAX as i128,
    );
}

#[test]
fn fixed_operands_prove_exact_quotients_and_wrapping_results() {
    let diags = verify(
        "fn div(x:i64) -> i64 req x == 7 ens ret == 7 / -2 {
            assert(7 / -2 == -3);
            assert(x % -2 == 1);
            ret x / -2;
        }
        fn wrap() -> i64 ens ret == wrapping_add(9223372036854775807, 1) {
            let x = 9223372036854775807;
            assert(wrapping_add(x, 1) == -9223372036854775808);
            ret wrapping_add(x, 1);
        }",
    );
    assert!(diags.is_empty(), "{diags:?}");
    assert_real(
        "fn div(x:i64) -> i64 req x == 7 ens ret == -4 { ret x / -2; }",
        "E_POSTCOND_FAIL",
        |w| w["x"] == 7,
    );
    assert_real(
        "fn wrap(x:i64) -> i64 req x == 9223372036854775807 ens ret > 0 {
            ret wrapping_add(x, 1);
        }",
        "E_POSTCOND_FAIL",
        |w| w["x"] == i128::from(i64::MAX),
    );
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

fn assert_contract(src: &str, code: &str, falsifies: impl Fn(&Witness) -> bool) {
    let diags = verify(src);
    assert_eq!(diags.len(), 1, "{diags:?}");
    let d = &diags[0];
    assert_eq!(d.code, code, "{d:?}");
    assert_eq!(d.cause, DiagCause::ContractCounterexample, "{d:?}");
    assert_eq!(d.classification(), "counterexample");
    assert!(!d.hint().contains("--solver=z3"));
    assert_eq!(d.cause.as_str(), "contract_counterexample");
    assert!(
        falsifies(d.counterexample.as_ref().expect("counterexample")),
        "{d:?}"
    );
}

#[test]
fn weak_postcondition_permits_a_contract_witness() {
    assert_contract(
        "fn pick() -> i64 ens ret >= 0 { ret 1; }
         fn needs_positive() -> i64 ens ret > 0 { let r: i64 = pick(); ret r; }",
        "E_POSTCOND_FAIL",
        |w| w["r"] == 0,
    );
    assert_contract(
        "fn pick() -> i64 ens ret >= 0 { ret 1; }
         fn direct() -> i64 ens ret > 0 { ret pick(); }",
        "E_POSTCOND_FAIL",
        |w| w.values().any(|v| *v == 0),
    );
}

#[test]
fn unrelated_calls_and_temporary_lookalikes_leave_real_witnesses() {
    assert_real(
        "fn pick(x: i64) -> i64 ens ret >= x { ret x; }
         fn bad(ret_pick: i64) -> i64 ens ret >= 0 {
             let ignored: i64 = pick(ret_pick);
             let ret_other: i64 = ret_pick;
             ret ret_other;
         }",
        "E_POSTCOND_FAIL",
        |w| w["ret_pick"] < 0 && w["ret_other"] == w["ret_pick"],
    );
    assert_real(
        "fn pick() -> i64 ens ret >= 0 { ret 1; }
         fn bad(x: i64) -> i64 ens ret >= 0 { let r: i64 = pick(); r = x; ret r; }",
        "E_POSTCOND_FAIL",
        |w| w["x"] < 0 && w["r"] == w["x"],
    );
}

#[test]
fn long_alias_chains_do_not_turn_unrelated_calls_into_dependencies() {
    let mut src = String::from(
        "fn pick(x: i64) -> i64 ens ret >= x { ret x; }
         fn bad(x: i64) -> i64 ens ret >= 0 { let ignored = pick(x); let y = x;",
    );
    for _ in 0..130 {
        src.push_str(" y = y;");
    }
    src.push_str(" ret y; }");
    assert_real(&src, "E_POSTCOND_FAIL", |w| w["x"] < 0);
}

#[test]
fn contract_witnesses_follow_indices_fields_and_computations() {
    assert_contract(
        "fn index() -> i64 ens ret >= 0 && ret <= 4 { ret 1; }
         fn read(a: [i64; 4]) -> i64 { let i: i64 = index(); ret a[i]; }",
        "E_BOUNDS_UNPROVEN",
        |w| w["i"] == 4,
    );
    assert_contract(
        "struct Cell { val: i64 }
         fn pick() -> Cell ens ret.val >= 0 { ret Cell { val: 1 }; }
         fn bad() -> i64 ens ret > 0 { let c = pick(); let x: i64 = c.val; ret x; }",
        "E_POSTCOND_FAIL",
        |w| w["c.val"] == 0 && w["x"] == 0,
    );
    assert_contract(
        "fn pick() -> i64 ens ret >= 0 && ret <= 4 { ret 1; }
         fn positive(n: i64) req n > 0 {}
         fn bad() { let x: i64 = pick(); let y: i64 = x * x; positive(y); }",
        "E_PRECOND_FAIL",
        |w| w["x"] == 0 && w["y"] == 0,
    );
}

#[test]
fn slice_lengths_and_interface_results_come_from_contracts() {
    assert_contract(
        r#"fn text() -> Slice<u8> { ret slice.from_str("a"); }
           fn first() -> u8 { let s = text(); ret s[0]; }"#,
        "E_SLICE_BOUNDS",
        |w| w["s.len"] == 0,
    );
    assert_contract(
        "pub iface Positive { fn read(view self) -> i64 ens ret > 0; }
         impl Positive for i64 { fn read(view self) -> i64 ens ret >= 0 { ret 1; } }",
        "E_IFACE_LISKOV_ENS",
        |w| w["ret"] == 0,
    );
}

#[test]
fn control_dependencies_need_the_callee_result() {
    assert_contract(
        "fn pick() -> i64 ens ret >= 0 { ret 1; }
         fn bad() -> i64 ens ret > 0 {
             let x: i64 = pick();
             if x > 0 { ret 1; }
             ret 0;
         }",
        "E_POSTCOND_FAIL",
        |w| w["x"] == 0,
    );
    assert_contract(
        "fn pick() -> i64 ens ret >= 0 { ret 1; }
         fn bad() -> i64 ens ret > 0 {
             let x: i64 = pick();
             let yes: bool = x > 0;
             let y: i64 = 0;
             if yes { y = 1; }
             ret y;
         }",
        "E_POSTCOND_FAIL",
        |w| w["x"] == 0 && w["y"] == 0,
    );
}

#[test]
fn nested_exits_retain_the_contract_of_a_branch_local() {
    for control in [
        "if x == 0 { let n = one(); if n == 1 { ret 1; } }",
        "match x { 0 => { let n = one(); if n == 1 { ret 1; } }, _ => {} }",
    ] {
        let src = format!(
            "fn one() -> i64 ens ret == 1 {{ ret 1; }}
             fn test(x: i64) -> i64 ens ret == 1 {{
                 {control}
                 if x != 0 {{ ret 1; }}
                 ret 0;
             }}"
        );
        let strong = verify(&src);
        assert!(strong.is_empty(), "{strong:?}");
        let weak = src.replacen("ens ret == 1", "ens ret >= 0", 1);
        assert_contract(&weak, "E_POSTCOND_FAIL", |w| w["x"] == 0);
    }
}

#[test]
fn match_distinguishes_control_from_incidental_facts() {
    assert_contract(
        "fn pick() -> i64 ens ret >= 0 { ret 1; }
         fn bad() -> i64 ens ret > 0 {
             let x: i64 = pick();
             match x { 0 => {}, _ => { ret 1; } }
             ret 0;
         }",
        "E_POSTCOND_FAIL",
        |w| w["x"] == 0,
    );
    assert_real(
        "fn pick() -> i64 ens ret >= 0 { ret 1; }
         fn bad(x: i64) -> i64 ens ret > 0 {
             let y = match x { 0 => { let ignored = pick(); x }, _ => 1 };
             ret y;
         }",
        "E_POSTCOND_FAIL",
        |w| w["x"] == 0,
    );
}

#[test]
fn opaque_computation_after_a_call_stays_unconfirmed() {
    assert_unconfirmed(
        "fn pick() -> i64 ens ret >= 0 { ret 1; }
         fn bad(x: i64) -> i64 ens ret > 0 { ret min(x, pick()); }",
        "E_POSTCOND_FAIL",
        false,
    );
}

#[test]
fn effects_and_elements_are_legitimate_witnesses() {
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
}

#[test]
fn copied_field_postcondition_witness_reports_the_entry_value() {
    assert_real(
        "struct Cell { val: i64 } fn clear(c: Cell) ens c.val == 0 { c.val = 0; }",
        "E_POSTCOND_FAIL",
        |w| w["c.val"] != 0,
    );
}

#[test]
fn callee_post_state_is_a_contract_witness() {
    assert_contract(
        r#"
        struct Cell { val: i64 }

        fn clear(inout c: Cell) -> i64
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
    let d = diags
        .iter()
        .find(|d| d.code == "E_DIV_BY_ZERO")
        .unwrap_or_else(|| panic!("{diags:?}"));
    assert_eq!(d.cause, DiagCause::InsufficientInvariant, "{d:?}");
    assert_eq!(d.counterexample, None, "{d:?}");
    assert!(d.message.contains("unconfirmed"), "{d:?}");
}

#[test]
fn preservation_witness_replays_the_first_failing_edge() {
    for (invariant, update) in [
        ("acc == i", "acc = acc + 2;"),
        ("2 * acc == i * (i - 1)", "acc = acc + i + 1;"),
    ] {
        let errors = verify(&format!(
            "fn bad(n:i64) -> i64 req 1 <= n && n <= 100 {{
                let i = 0;
                let acc = 0;
                while i < n inv 0 <= i && i <= n inv {invariant} dec n-i {{
                    {update}
                    i = i + 1;
                }}
                ret acc;
            }}"
        ));
        let error = errors
            .iter()
            .find(|d| d.code == "E_LOOP_INV_PRESERVE")
            .unwrap();
        assert_eq!(error.cause, DiagCause::RealCounterexample, "{error:?}");
        let model = error.counterexample.as_ref().unwrap();
        assert!((1..=100).contains(&model["n"]));
        assert_eq!((model["i"], model["acc"]), (0, 0));
    }
}

#[test]
fn mutated_parameter_has_distinct_entry_and_loop_header_values() {
    let errors = verify(
        "fn bad(i: i64) req i == 41 {
            i = 0;
            while i < 1 inv i == 0 dec 1 - i { i = i + 1; }
        }",
    );
    assert_eq!(errors.len(), 1, "{errors:?}");
    let d = &errors[0];
    assert_eq!(d.code, "E_LOOP_INV_PRESERVE");
    assert_eq!(d.cause, DiagCause::RealCounterexample);
    let w = d.counterexample.as_ref().unwrap();
    assert_eq!(d.classification(), "counterexample");
    assert_eq!((w["old(i)"], w["i"]), (41, 0));
}

#[test]
fn loop_exit_models_do_not_blame_callee_contracts() {
    let counted = "fn count() -> i64 ens ret == 1 {
        let i = 0;
        while i < 1 inv 0 <= i && i <= 2 dec 1 - i { i = i + 1; }
        ret i;
    }";
    assert!(verify(counted).is_empty());
    let assigned = "fn count() -> i64 ens ret == 1 {
        let i = 0;
        let j = 0;
        while j < 1 inv 0 <= j && j <= 1 && j <= i inv 0 <= i && i <= 2 dec 1 - j {
            i = 1;
            j = j + 1;
        }
        ret i;
    }";
    assert!(verify(assigned).is_empty());
    let weak = assigned.replace("i = 1;", "i = 1 + j % 2;");
    let errors = verify(&weak);
    assert_eq!(errors.len(), 1, "{errors:?}");
    let d = &errors[0];
    assert_eq!(d.code, "E_POSTCOND_FAIL");
    assert_eq!(d.cause, DiagCause::InsufficientInvariant);
    assert!(d.message.contains("loop-exit") && d.message.contains("unconfirmed"));
    assert_eq!(d.counterexample.as_ref().unwrap()["i"], 2);
    assert!(verify(&weak.replace("i <= 2", "i <= 1")).is_empty());
    let pick = "fn pick() -> i64 ens ret >= 0 { ret 1; }";
    for body in ["let x = pick(); ret x;", "ret 0;"] {
        let after = weak.replace("ret i;", &format!("if i == 2 {{ {body} }} ret 1;"));
        let src = format!("{pick} {after}");
        let errors = verify(&src);
        assert_eq!(errors.len(), 1, "{errors:?}");
        let d = &errors[0];
        assert_eq!(d.cause, DiagCause::InsufficientInvariant, "{d:?}");
        assert_eq!(d.counterexample.as_ref().unwrap()["i"], 2);
        assert!(d.message.contains("unconfirmed"));
        assert!(verify(&src.replace("i <= 2", "i <= 1")).is_empty());
    }
    let independent = |body: &str| {
        format!(
            "{pick}
        fn count(c: bool) -> i64 ens ret == 1 {{
            if c {{
                let i = 0;
                while i < 1 inv 0 <= i && i <= 2 dec 1 - i {{ i = i + 1; }}
                ret 1;
            }}
            {body}
        }}"
        )
    };
    assert_contract(
        &independent("let x = pick(); ret x;"),
        "E_POSTCOND_FAIL",
        |w| w["c"] == 0 && w["x"] != 1,
    );
    assert_real(&independent("ret 0;"), "E_POSTCOND_FAIL", |w| w["c"] == 0);
}

#[test]
fn witness_preserves_a_reassigned_input_precondition() {
    assert_real(
        "fn f(x:i64) -> i64 req x == 41 ens ret == 0 { x = x + 1; ret x; }",
        "E_POSTCOND_FAIL",
        |w| w["x"] == 41,
    );
}

#[test]
fn quantified_frame_counterexample_reports_the_entry_array() {
    assert_real(
        "fn overwrite(inout a: [i64; 3], x: i64) req x > 0 req forall i in 0..3 => a[i] == 0 ens forall j in 0..3 => j == 2 || a[j] == 0 { a[1] = x; }",
        "E_POSTCOND_FAIL",
        |w| w["x"] > 0 && w["a[0]"] == 0 && w["a[1]"] == 0 && w["a[2]"] == 0,
    );
}

#[test]
fn precondition_arguments_survive_projection() {
    assert_real(
        r#"extern "C" fn get_ver() -> i32 ens ret == 3000000 eff { ffi };
           extern "C" fn busy(ms: i32) -> i32 req 0 <= ms && ms <= 10 eff { ffi };
           fn bad() -> i32 eff { ffi } { let v = get_ver(); ret busy(50); }"#,
        "E_PRECOND_FAIL",
        |w| w.get("ms") == Some(&50),
    );
    assert_real(
        "fn busy(ms:i64) req ms <= 10 {}
         fn bad(x:i64) req x == 10 { busy(x + 1); }",
        "E_PRECOND_FAIL",
        |w| w.get("ms") == Some(&11) && w["x"] == 10,
    );
    assert_real(
        "fn busy(ms:i64) req ms <= 10 {}
         fn bad(ms:i64) req ms == 10 { busy(ms + 1); }",
        "E_PRECOND_FAIL",
        |w| w["ms"] == 10 && w["busy::ms"] == 11,
    );
}

#[test]
fn signed_cast_witness() {
    assert_real(
        "fn bad() -> u64 { let x: i64 = -1; ret x as u64; }",
        "E_CAST_RANGE",
        |w| w["x"] == -1,
    );
}

#[test]
fn literal_cast_witness() {
    assert_real(
        "fn bad() -> u64 { ret (-1) as u64; }",
        "E_CAST_RANGE",
        |w| w.values().any(|&v| v == -1),
    );
}

#[test]
fn empty_slice_witness() {
    assert_real(
        "fn bad() -> i64 { let items: Slice<i64> = []; ret items[0]; }",
        "E_SLICE_BOUNDS",
        |w| w["items.len"] == 0,
    );
}

#[test]
fn empty_sequence_witness() {
    for signature in [
        "idx: i64) req idx >= 0 && idx < b.len",
        "idx: i64{0..b.len})",
    ] {
        let source = format!("opaque struct Buffer {{ size: i64 }} model len: i64 = size
            fn read(view b: Buffer, {signature} {{}}
            fn bad() {{ let b = Buffer {{ size: 0 }}; b.size = b.size + 1; b.size = b.size - 1; read(b, 0); }}");
        assert_real(&source, "E_PRECOND_FAIL", |w| {
            w["b.size"] == 0 && w.get("idx") == Some(&0)
        });
    }
}

#[test]
fn immediate_break_witness() {
    let source = "fn bad(n: i64) -> i64 req n >= 1 ens ret == n {
        let i = 0;
        while i < n inv 0 <= i && i <= n dec n - i { if i == 0 { break; } i += 1; }
        ret i;
    }";
    assert_real(source, "E_POSTCOND_FAIL", |w| w["i"] == 0 && w["n"] >= 1);
    let unreachable = source.replace("i == 0", "i < 0");
    for d in verify(&unreachable) {
        assert_ne!(d.cause, DiagCause::RealCounterexample, "{d:?}");
    }
}

#[test]
fn diagnostic_suggestions_follow_scope() {
    for (src, name) in [
        ("fn pool_open() {} fn f() { hashpool_open(); }", "pool_open"),
        (
            r#"extern "C" fn busy(); fn f() eff { ffi } { busi(); }"#,
            "busy",
        ),
        ("fn f(count:i64) -> i64 { ret coutn; }", "count"),
        (
            "struct Cell { count:i64 } fn f(c:Cell) -> i64 { ret c.coutn; }",
            "count",
        ),
        (
            "struct Cell { count:i64 } fn f(c:Cell) { c.coutn = 1; }",
            "count",
        ),
        (
            "enum Mode { Ready, End } fn f() -> Mode { ret Mode::Raedy; }",
            "Ready",
        ),
        (
            "struct Record { x:i64 } fn f() { let a = Recrod { x:1 }; }",
            "Record",
        ),
    ] {
        let program = Parser::new(tokenize(src).unwrap())
            .parse_program_syntax()
            .unwrap();
        let errors = Verifier::new(&program).verify_uncached().diagnostics;
        assert!(
            errors
                .iter()
                .any(|d| d.hint().contains(&format!("did you mean `{name}`?"))),
            "{src} {errors:?}"
        );
    }
}

#[test]
fn multi_statement_predicate_suggests_ghost_helper() {
    let errors =
        verify("fn valid(x:i64) -> bool { let ok = x >= 0; ret ok; } fn f(x:i64) req valid(x) {}");
    assert!(
        errors
            .iter()
            .any(|d| d.code == "E_PROOF_PURITY" && d.hint().contains("mark helper as `ghost fn`")),
        "{errors:?}"
    );
}

#[test]
fn suggestions_exclude_expired_bindings_and_other_types() {
    for src in [
        "fn f() -> i64 { if true { let count = 1; } ret coutn; }",
        "struct Other { count:i64 } struct Row { data:i64 } fn f(r:Row) -> i64 { ret r.coutn; }",
    ] {
        let errors = verify(src);
        assert!(
            !errors.is_empty()
                && errors
                    .iter()
                    .all(|d| !d.hint().contains("did you mean `count`?")),
            "{errors:?}"
        );
    }
}

#[test]
fn inline_contract_helpers() {
    let src = r#"
        fn even(x: i64) -> bool { ret x % 2 == 0; }
        fn inside(x: i64, n: i64) -> bool { ret 0 <= x && x < n; }
        fn pick(x: i64, n: i64) -> i64
            req inside(x, n) && even(x)
            ens inside(ret, n) && even(ret)
        {
            assert(x % 2 == 0);
            assert(inside(x, n));
            ret x;
        }
    "#;
    let errors = verify(src);
    assert!(errors.is_empty(), "{errors:#?}");
    let errors = verify(
        "fn within(x:i64, n:i64) -> bool { ret x >= 0 && x <= n; }
        fn walk(n:i64) req n >= 0 {
            let i = 0;
            while i < n inv within(i,n) dec n - i { i += 1; }
            assert(i == n);
        }",
    );
    assert!(errors.is_empty(), "{errors:#?}");
    let bad = verify(&src.replace("ret x;", "ret n;"));
    assert!(bad.iter().any(|d| d.code == "E_POSTCOND_FAIL"), "{bad:#?}");
}

#[test]
fn wave34_integer_gap() {
    let src = r#"extern "C" fn choose(n:i64) -> i64 req 0 <= n && n <= 10 ens ret + ret == n eff { ffi };"#;
    assert_real(src, "E_EXTERN_ENS_UNSAT", |w| {
        (0..=10).contains(&w["n"]) && w["n"] % 2 == 1 && w.len() == 1
    });
    assert_real(
        &src.replace("ret + ret == n", "3 * ret >= n && 2 * ret <= n"),
        "E_EXTERN_ENS_UNSAT",
        |w| w["n"] == 1,
    );
}

#[test]
fn wave34_even_input() {
    let errors = verify(
        r#"extern "C" fn choose(n:i64) -> i64 req 0 <= n && n <= 10 && n % 2 == 0 ens ret + ret == n eff { ffi };"#,
    );
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn wave34_functional_ens() {
    for rhs in ["n / 2", "n % 2", "n * n"] {
        let src = format!(
            r#"extern "C" fn choose(n:i64) -> i64 req 0 <= n && n <= 10 ens ret == {rhs} eff {{ ffi }};"#
        );
        let errors = verify(&src);
        assert!(errors.is_empty(), "{rhs}: {errors:?}");
    }
}

#[test]
fn wave34_partial_ens() {
    for rhs in ["n / d", "n * n"] {
        let src =
            format!(r#"extern "C" fn choose(n:i64,d:i64) -> i64 ens ret == {rhs} eff {{ ffi }};"#);
        let errors = verify(&src);
        assert!(
            errors.iter().any(|d| d.code == "E_EXTERN_ENS_UNSAT"),
            "{rhs}: {errors:?}"
        );
    }
}

#[test]
fn wave34_extern_range() {
    assert_real(
        r#"extern "C" fn inc(n:i64) -> i64 ens ret == n + 1 eff { ffi };"#,
        "E_EXTERN_ENS_UNSAT",
        |w| w["n"] == i128::from(i64::MAX),
    );
    let errors = verify(
        r#"extern "C" fn inc(n:i64) -> i64 req n < 9223372036854775807 ens ret == n + 1 eff { ffi };"#,
    );
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn wave34_empty_loop() {
    assert_real(
        "fn count(n:i64) -> i64 req 0 <= n && n <= 100 ens ret == n + 1 {
        let i = 0; let acc = 0; while i < n { i += 1; acc += 2; } ret acc;
    }",
        "E_POSTCOND_FAIL",
        |w| w["n"] == 0,
    );
    assert_real(
        "fn count(n:i64) -> i64 req 0 <= n && n <= 100 ens ret == n + 2 {
        let i = 0; let acc = 0; while i < n { i += 1; acc += 2; } acc += 1; ret acc;
    }",
        "E_POSTCOND_FAIL",
        |w| w["n"] == 0 && w["acc"] == 1,
    );
}

#[test]
fn wave34_field_precondition() {
    assert_real(
        r#"struct Db { ptr:i64 }
        extern "C" fn run(db:i64) req db != 0 eff { ffi };
        fn f(x:i64) eff { ffi } { let ignored = min(x,0); let db = Db { ptr: 0 }; run(db.ptr); }"#,
        "E_PRECOND_FAIL",
        |w| w["db"] == 0,
    );
}

#[test]
fn wave34_product_overflow() {
    assert_real(
        "fn f() -> i64 { ret 3037000500 * 3037000500; }",
        "E_INT_OVERFLOW",
        |_| true,
    );
    assert_real(
        "fn f(x:i64) -> i64 req 0 <= x && x <= 3037000500 { ret x * x; }",
        "E_INT_OVERFLOW",
        |w| w["x"] == 3037000500,
    );
}

#[test]
fn precision_extern_inputs() {
    for contract in [
        "req 0 <= x && x <= 5 ens ret >= x && ret <= 3",
        "req 0 <= x && x <= 5 ens ret == x && ret <= 3",
        "req x >= 0 ens ret == 0 && x == 0",
        "ens x == 5 ==> ret > ret",
        "ens x == 5 ==> (ret >= x && ret < 5)",
        "ens ret == x && ret == 1",
    ] {
        let src = format!(r#"extern "C" fn native(x:i64) -> i64 {contract} eff {{ ffi }};"#);
        let errors = verify(&src);
        assert!(
            errors.iter().any(|d| d.code == "E_EXTERN_ENS_UNSAT"),
            "{src}: {errors:?}"
        );
    }
    let errors = verify(r#"extern "C" fn native(x:i64) -> i32 ens ret >= x eff { ffi };"#);
    assert!(
        errors.iter().any(|d| d.code == "E_EXTERN_ENS_UNSAT"),
        "{errors:?}"
    );
    let errors = verify(
        r#"extern "C" fn edit(inout x:i64) req x >= 0 ens x >= old(x) && x <= 3 eff { ffi };"#,
    );
    assert!(
        errors.iter().any(|d| d.code == "E_EXTERN_ENS_UNSAT"),
        "{errors:?}"
    );
    let errors = verify(
        r#"extern "C" fn native(inout x:i64) -> i64 ens x == old(x) && ret >= x eff { ffi };
        extern "C" fn version() -> i32 ens ret >= 3000000 eff { ffi };
        extern "C" fn status(x:i64) -> i64 ens ret != 0 || x != 0 eff { ffi };"#,
    );
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn precision_extern_call() {
    let errors = verify(
        r#"extern "C" fn native(x:i64) -> i64 ens ret == 0 || ret == x ens ret != 0 eff { ffi };
        fn bad() -> i64 eff { ffi } { let v = native(0); assert(false); ret v; }"#,
    );
    assert!(
        errors.iter().any(|d| d.code == "E_ASSERT_FAIL"),
        "{errors:?}"
    );
    assert!(
        errors
            .iter()
            .any(|d| d.code == "E_EXTERN_ENS_UNSAT" && d.message.contains("call site")),
        "{errors:?}"
    );
}

#[test]
fn precision_helper() {
    let errors = verify(
        "fn is_digit(c:u8) -> bool { ret c >= 48 && c <= 57; }
        fn valid(x:i64) -> bool { ret x > 0; }
        fn add(a:i64,b:i64) -> i64 req 0 <= a && a <= 10 && 0 <= b && b <= 10 { ret a+b; }
        fn add1(x:i64) -> i64 req x < 100 { ret x + 1; }
        fn check(c:u8,x:i64) {
            if x < 100 { let next = add1(x); assert(next == x + 1); }
            if is_digit(c) { assert(c >= 48 && c <= 57); }
            if valid(x) { assert(x > 0); }
            assert(add(1,2) == 3);
            let d = add(1,2) - 3;
            assert(d == 0);
        }",
    );
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn precision_wrapping() {
    let errors =
        verify("fn bounded(a:i64) -> i64 req 0 <= a && a <= 99 ens ret == a+1 { ret a +% 1; }");
    assert!(errors.is_empty(), "{errors:?}");
    assert_real(
        "fn bad(a:i64) -> i64 ens ret > a { ret a +% 1; }",
        "E_POSTCOND_FAIL",
        |w| w["a"] == i128::from(i64::MAX),
    );
}

#[test]
fn precision_shift() {
    assert_real(
        "fn bad(x:i64) -> i64 req x > 0 ens ret > 0 { ret x << 1; }",
        "E_POSTCOND_FAIL",
        |w| (w["x"] as i64) << 1 <= 0,
    );
}

#[test]
fn precision_early_return() {
    assert_real(
        "fn bad(n:i64) -> i64 req n >= 0 ens ret < 10 {
        let i = 0;
        while i < n inv 0 <= i && i <= n dec n-i { if i == 3 { ret 99; } i += 1; }
        ret 0;
    }",
        "E_POSTCOND_FAIL",
        |w| w["n"] > 3,
    );
    assert_real(
        "fn bad(n:i64) -> i64 req n >= 0 ens ret < 10 {
        let i = 0;
        while i < n inv 0 <= i && i <= n dec n-i { if i == 0 { ret 99; } i += 1; }
        ret 0;
    }",
        "E_POSTCOND_FAIL",
        |w| w["n"] > 0,
    );
}

#[test]
fn precision_method_and_assignment_hints() {
    let src = "struct Bag { n:i64 } impl Bag { fn append(inout self, x:i64) { self.n = x; } }
        fn test(inout b:Bag) { b.appned(1); }";
    let program = Parser::new(tokenize(src).unwrap())
        .parse_program_syntax()
        .unwrap();
    let errors = Verifier::new(&program).verify_uncached().diagnostics;
    assert!(
        errors
            .iter()
            .any(|d| d.hint().contains("did you mean `append`")),
        "{errors:?}"
    );
    let errors = verify(r#"struct Bag { n:i64 } fn test() { let b: Bag = "abc"; }"#);
    assert!(
        !errors.is_empty() && errors.iter().all(|d| !d.hint().contains("`as`")),
        "{errors:?}"
    );
}

#[test]
fn precision_constant_precondition() {
    assert_real(
        r#"extern "C" fn native(db:i64) -> i64 req db != 0 eff { ffi };
        fn bad(x:i64) -> i64 eff { ffi } { let ignored = min(x,0); ret native(0); }"#,
        "E_PRECOND_FAIL",
        |w| w.get("db") == Some(&0),
    );
}

#[test]
fn precision_wrapping_products_and_differences() {
    let errors = verify(
        "fn bounded(a:i64,b:i64) req 0 <= a && a <= 99 && 1 <= b && b <= 4 {
        let x = a -% b; assert(x == a - b);
        let y = a *% b; assert(y == a * b);
    }",
    );
    assert!(errors.is_empty(), "{errors:?}");
    assert_real(
        "fn bad(a:i64) -> i64 ens ret < a { ret a -% 1; }",
        "E_POSTCOND_FAIL",
        |w| w["a"] == i128::from(i64::MIN),
    );
    assert_real(
        "fn bad(a:i64) -> i64 req a > 0 ens ret >= a { ret a *% 2; }",
        "E_POSTCOND_FAIL",
        |w| (w["a"] as i64).wrapping_mul(2) < w["a"] as i64,
    );
}

#[test]
fn wave35_functional_extern() {
    let square = r#"extern "C" fn sq_lt(n:i64) -> i64 req 0 <= n && n <= 100 ens ret == n * n && ret < 10000 eff { ffi };"#;
    let half = r#"extern "C" fn half_exact(n:i64) -> i64 req 0 <= n && n <= 100 && n % 2 == 0 ens ret == n / 2 && ret + ret == n eff { ffi };"#;
    for enabled in [false, true] {
        let mut options = crate::ProofOptions::default();
        if enabled {
            options.enable_z3();
        }
        let check = |src| {
            let program = Parser::new(tokenize(src).unwrap()).parse_program().unwrap();
            Verifier::new(&program)
                .with_options(&options)
                .verify_uncached()
                .diagnostics
        };
        let errors = check(square);
        assert_eq!(errors.len(), 1, "{errors:?}");
        assert_eq!(errors[0].code, "E_EXTERN_ENS_UNSAT");
        assert_eq!(
            errors[0].counterexample,
            Some(Witness::from([("n".into(), 100)]))
        );
        for src in [half, &square.replace("< 10000", "<= 10000")] {
            let errors = check(src);
            assert!(errors.is_empty(), "{errors:?}");
        }
    }
}

#[test]
fn wave35_concrete_loop() {
    assert_real(
        "fn f(n:i64) -> i64 req 0 <= n && n <= 10 ens ret == n {
        let i = 0; let r = 0; while i < n { i += 1; r += 2; } ret r;
    }",
        "E_POSTCOND_FAIL",
        |w| w["n"] == 1 && w["i"] == 1 && w["r"] == 2,
    );
}

#[test]
fn wave35_constant_after_ffi() {
    assert_real(
        r#"extern "C" fn acquire() -> i64 eff { ffi };
        extern "C" fn changes(db:i64) -> i64 req db != 0 eff { ffi };
        fn main() -> i64 eff { ffi } { let h = acquire(); ret changes(0); }"#,
        "E_PRECOND_FAIL",
        |w| w == &Witness::from([("db".into(), 0)]),
    );
}

#[test]
fn wave35_bounded_replay() {
    let src = "fn f(n:i64)->i64 req n==0 ens ret==n {
        let i=0; let t=0; while i<=4 { t=i; i+=1; } ret t;
    }";
    for last in [4, 7] {
        assert_real(
            &src.replace("<=4", &format!("<={last}")),
            "E_POSTCOND_FAIL",
            |w| w["i"] == last + 1 && w["t"] == last,
        );
    }
    let errors = verify(&src.replace("<=4", "<=8"));
    assert!(
        errors
            .iter()
            .any(|d| d.code == "E_POSTCOND_FAIL" && d.cause == DiagCause::InsufficientInvariant),
        "{errors:?}"
    );
}

#[test]
fn wave35_array_witness_omits_abstract_locals() {
    let src = "fn f(n:i64) req 0<=n && n<=5 {
        let a:[i64;4]=[0;4]; let t=0; for i in 0..n { let k=a[i]; t=i; }
    }";
    let program = Parser::new(tokenize(src).unwrap()).parse_program().unwrap();
    let lowered = word_mono::elaborate_program(&program).unwrap();
    let errors = Verifier::new(&lowered).verify_uncached().diagnostics;
    let error = errors
        .iter()
        .find(|d| d.code == "E_BOUNDS_UNPROVEN")
        .unwrap();
    assert_eq!(error.cause, DiagCause::RealCounterexample, "{error:?}");
    let witness = error.counterexample.as_ref().unwrap();
    assert_eq!((witness["n"], witness["i"]), (5, 4));
    assert!(!witness.contains_key("t"), "{witness:?}");
}

#[test]
fn wave36_ffi_after_early_return() {
    let src = r#"extern "C" fn open(view text:[u8;4])->i32 eff {ffi};
        extern "C" fn close(db:i64)->i64 req db != 0 eff {ffi};
        fn make()->[u8;4] {ret [0;4];}
        fn main()->i64 eff {ffi} {let a=make(); let rc=open(a); if rc!=0 {ret 1;} ret close(0);}"#;
    for arg in ["0", "2 - 2", "z"] {
        let case = src.replace("ret close(0)", &format!("let z=0; ret close({arg})"));
        assert_real(&case, "E_PRECOND_FAIL", |w| {
            w == &Witness::from([("db".into(), 0)])
        });
    }
    for guard in ["false", "x > 0 && x < 0"] {
        let case =
            format!("fn check(db:i64) req db != 0 {{}} fn f(x:i64) {{if {guard} {{check(0);}}}}");
        let errors = verify(&case);
        assert!(errors.is_empty(), "{errors:?}");
    }
}

#[test]
fn wave36_bounds_replay() {
    for header in ["for i in 0..=5", "let i=0; while i<=5"] {
        let step = if header.starts_with("for") {
            ""
        } else {
            "i=i+1;"
        };
        for (init, read, code) in [
            ("", "a[i]", "E_BOUNDS_UNPROVEN"),
            ("let s=slice.from_array(a,0,5);", "s[i]", "E_SLICE_BOUNDS"),
        ] {
            let src = format!("fn f()->i64 {{let a:[i64;5]=[1,2,3,4,5]; {init} let acc=0; {header} {{acc=acc +% {read}; {step}}} ret acc;}}");
            assert_real(&src, code, |w| w == &Witness::from([("i".into(), 5)]));
            let early = src.replace("acc=acc", "if acc==15 {break;} acc=acc");
            let errors = verify(&early);
            assert!(
                !errors
                    .iter()
                    .any(|d| d.code == code && d.cause == DiagCause::RealCounterexample),
                "{errors:?}"
            );
        }
    }
}

#[test]
fn wave36_source_witness() {
    let values = [
        "i",
        "ret_x#1",
        "__for_hi_0",
        "__word_v",
        "__try_tmp",
        "x.buf.cap",
        "x.buf.ptr",
        "x.table.key",
    ]
    .into_iter()
    .map(|key| (key.to_owned(), 5))
    .collect();
    assert_eq!(
        crate::names::in_source_witness(values),
        Witness::from([("i".into(), 5)])
    );
}

#[test]
fn wave36_tail_and_wrapping_hints() {
    for tail in ["if x>0 {1} else {0}", "match x {0 => 1, _ => 2}"] {
        let errors = verify(&format!("fn f(x:i64)->i64 {{ {tail} }}"));
        assert!(
            errors.iter().any(|d| d.code == "E_MISSING_RETURN"
                && d.hint()
                    .contains("prefix with `ret match ...` or `ret if ...`")),
            "{errors:?}"
        );
    }
    let errors = verify("fn f(x:i64)->i64 {ret x+1;}");
    assert!(
        errors
            .iter()
            .any(|d| d.code == "E_INT_OVERFLOW" && d.hint().contains("`+%`/`-%`/`*%`")),
        "{errors:?}"
    );
}

#[test]
fn wave36_nonlinear_fact_hint() {
    let errors = verify(
        "fn f(n:i64,y:i64)->i64 req -100 <= n && n <= 100 req y == n*n ens ret >= n {ret y;}",
    );
    assert!(
        errors
            .iter()
            .any(|d| d.classification() == "solver_incomplete" && d.hint().contains("--solver=z3")),
        "{errors:?}"
    );
}

#[test]
fn wave37_loop_bounds() {
    for src in [
        "fn f() {let a=[0;5]; for i in 0..=5 {a[i]=i;}}",
        "fn f() {let a=[0;5]; let i=0; while i<=5 {a[i]=i; i=i+1;}}",
        "fn f(view a:[i64;5])->i64 {let s=0; for i in 0..=5 {s=s+%a[i];} ret s;}",
        "fn f(view a:[i64;5])->i64 {let s=0; let i=0; while i<=5 {s=s+%a[i]; i=i+1;} ret s;}",
    ] {
        assert_real(src, "E_BOUNDS_UNPROVEN", |w| {
            w == &Witness::from([("i".into(), 5)])
        });
        let safe = verify(&src.replace("=5 {", "=4 {"));
        assert!(
            safe.iter().all(|d| d.code != "E_BOUNDS_UNPROVEN"),
            "{safe:?}"
        );
    }
}

#[test]
fn wave37_fatal_diagnostics() {
    for (body, code) in [
        ("let x=1; g(x,x); ret 1;", "E_ALIAS_CONFLICT"),
        ("if b {ret 1;}", "E_MISSING_RETURN"),
    ] {
        let src=format!("fn g(inout a:i64,inout b:i64) {{}} fn bad(b:bool)->i64 ens ret==0 {{ {body} }} fn other()->i64 ens ret==0 {{ret 1;}}");
        let errors = verify(&src);
        assert!(
            errors.iter().any(|d| d.code == code && d.function == "bad"),
            "{errors:?}"
        );
        assert!(
            !errors
                .iter()
                .any(|d| d.code == "E_POSTCOND_FAIL" && d.function == "bad"),
            "{errors:?}"
        );
        assert!(
            errors
                .iter()
                .any(|d| d.code == "E_POSTCOND_FAIL" && d.function == "other"),
            "{errors:?}"
        );
    }
}

#[test]
fn wave37_extern_warnings() {
    for (ens, expected) in [
        (
            "(ret & 1) == 1 && ret % 2 == 0",
            Some("W_EXTERN_ENS_UNKNOWN"),
        ),
        (
            "7 % ret == 0 && 1 < ret && ret < 7",
            Some("W_EXTERN_ENS_UNKNOWN"),
        ),
        ("ret==1 && ret==2", Some("E_EXTERN_ENS_UNSAT")),
        ("ret==1", None),
    ] {
        let src = format!(r#"extern "C" fn native()->i64 ens {ens} eff {{ffi}};"#);
        let program = Parser::new(tokenize(&src).unwrap())
            .parse_program()
            .unwrap();
        let report = Verifier::new(&program).verify_uncached();
        let codes = report
            .diagnostics
            .iter()
            .chain(&report.warnings)
            .map(|d| d.code)
            .collect::<Vec<_>>();
        assert_eq!(
            codes,
            expected.into_iter().collect::<Vec<_>>(),
            "{ens}: {report:?}"
        );
        assert!(report.warnings.iter().all(|d| d.function == "native"
            && d.code.starts_with("W_")
            && d.counterexample.is_none()));
        assert!(report.diagnostics.iter().all(|d| d.code.starts_with("E_")));
    }
}

#[test]
fn wave37_division_hints() {
    for op in ["/", "%"] {
        let src = format!(
            "fn f(x:i64)->i64 req 0<=x && x<=100 ens ret>=0 {{
            let k=x {op} 7; ret (k & 12) - (k & 8);
        }}"
        );
        assert_unconfirmed(&src, "E_POSTCOND_FAIL", true);
    }
}
