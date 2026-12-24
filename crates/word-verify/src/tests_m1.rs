use word_ast::lexer::tokenize;
use word_ast::parser::Parser;
use word_hash::ProofCache;

use crate::{DiagCause, Diagnostic, Verifier};

fn verify(src: &str) -> Vec<Diagnostic> {
    let tokens = tokenize(src).expect("tokenize");
    let prog = Parser::new(tokens).parse_program().expect("parse");
    let mut cache = ProofCache::load("/tmp/word_m1_unused_cache");
    Verifier::new(&prog).verify_program(&mut cache, false).diagnostics
}

#[test]
fn m1b_signed_modulo_closes_string_push_and_map_home() {
    let src = r#"
        fn neg_mod_ten(rest: i64) -> i64
            req rest <= 0
            ens ret >= -9 && ret <= 0
        {
            ret rest % 10;
        }

        fn map_home(h: i64, size: i64) -> i64
            req size > 0
            ens ret >= 0 && ret < size
        {
            let p: i64 = h % size;
            if p < 0 {
                p = p + size;
            }
            ret p;
        }
    "#;
    let diags = verify(src);
    assert!(diags.is_empty(), "unexpected diagnostics: {:?}", diags);
}

#[test]
fn m1b_bitwise_or_xor_and_const_shl_bounds() {
    let src = r#"
        fn utf8_two_byte(a: i64, b: i64) -> i64
            req a >= 0 && a <= 31 && b >= 0 && b <= 63
            ens ret >= 0 && ret <= 2047
        {
            let hi: i64 = a << 6;
            ret hi | b;
        }

        fn xor_bound(a: i64, b: i64) -> i64
            req a >= 0 && a <= 255 && b >= 0 && b <= 255
            ens ret >= 0 && ret <= 510
        {
            ret a ^ b;
        }

        fn lhs_mask(x: i64) -> i64
            ens ret >= 0 && ret <= 15
        {
            ret 15 & x;
        }
    "#;
    let diags = verify(src);
    assert!(diags.is_empty(), "unexpected diagnostics: {:?}", diags);
}

#[test]
fn m1b_product_monotonicity_proves_2d_index() {
    let src = r#"
        fn index_2d(w: i64, h: i64, x: i64, y: i64) -> i64
            req w >= 1 && w <= 1000 && h >= 1 && h <= 1000
            req x >= 0 && x < w && y >= 0 && y < h
            ens ret >= 0 && ret < w * h
        {
            let area: i64 = w * h;
            let row: i64 = y * w;
            let idx: i64 = row + x;
            if idx >= area {
                ret 0 / 0;
            }
            ret idx;
        }
    "#;
    let diags = verify(src);
    assert!(diags.is_empty(), "unexpected diagnostics: {:?}", diags);
}

#[test]
fn m1b_vacuity_guard_rejects_contradictory_req() {
    let src = r#"
        fn vacuous(x: i64) -> i64
            req x > 10 && x < 5
            ens ret == 999
        {
            ret 0;
        }
    "#;
    let diags = verify(src);
    assert!(
        diags.iter().any(|d| d.code == "E_REQ_UNSAT"),
        "expected E_REQ_UNSAT, got {:?}",
        diags
    );
}

#[test]
fn m1b_structured_diag_includes_cause_known_and_missing() {
    let src = r#"
        fn bad_idx(view s: Slice<i64>, i: i64) -> i64
            req i >= 0 && i <= 10
        {
            ret s[i];
        }
    "#;
    let diags = verify(src);
    assert_eq!(diags.len(), 1, "got {:?}", diags);
    assert_eq!(diags[0].code, "E_SLICE_BOUNDS");
    assert_eq!(diags[0].cause, DiagCause::RealCounterexample);
    assert!(diags[0].missing.is_some());
    assert!(!diags[0].known.is_empty());
    let json = diags[0].to_json();
    assert!(json.contains("\"cause\": \"real_counterexample\""), "json: {json}");
    assert!(json.contains("\"known\": ["), "json: {json}");
    assert!(json.contains("\"missing\": \""), "json: {json}");
}
