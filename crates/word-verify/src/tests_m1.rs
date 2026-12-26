use word_hash::ProofCache;
use word_parse::lexer::tokenize;
use word_parse::parser::Parser;

use crate::{DiagCause, Diagnostic, Verifier};

fn verify(src: &str) -> Vec<Diagnostic> {
    let tokens = tokenize(src).expect("tokenize");
    let prog = Parser::new(tokens).parse_program().expect("parse");
    let mut cache = ProofCache::load("/tmp/word_m1_unused_cache");
    Verifier::new(&prog)
        .verify_program(&mut cache, false)
        .diagnostics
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
    assert!(
        json.contains("\"cause\": \"real_counterexample\""),
        "json: {json}"
    );
    assert!(json.contains("\"known\": ["), "json: {json}");
    assert!(json.contains("\"missing\": \""), "json: {json}");
}

#[test]
fn m1c_positive_nominal_rejects_cross_crate_homonym_and_slice_mismatch() {
    use std::collections::{HashMap, HashSet};

    let mut p_a = Parser::new(tokenize("pub struct Token { id: i64 }").unwrap())
        .parse_program()
        .unwrap();
    for s in &mut p_a.structs {
        s.crate_name = "crate_a".to_string();
    }
    let mut p_b = Parser::new(tokenize("pub struct Token { id: i64 }").unwrap())
        .parse_program()
        .unwrap();
    for s in &mut p_b.structs {
        s.crate_name = "crate_b".to_string();
    }
    let known_structs = HashSet::from([
        "Token".to_string(),
        "crate_a::Token".to_string(),
        "crate_b::Token".to_string(),
    ]);
    let mut p_app = Parser::with_known_types(
        tokenize(
            r#"
            fn mix(a: crate_a::Token) -> crate_b::Token {
                ret a;
            }
            fn bad_slice(view xs: Slice<u8>) -> Slice<i64> {
                ret xs;
            }
        "#,
        )
        .unwrap(),
        HashMap::new(),
        known_structs,
        HashSet::new(),
    )
    .parse_program()
    .unwrap();
    for f in &mut p_app.functions {
        f.crate_name = "app".to_string();
    }
    p_app.structs.extend(p_a.structs);
    p_app.structs.extend(p_b.structs);
    let mut cache = ProofCache::load("/tmp/word_m1c_unused_cache");
    let diags = Verifier::new(&p_app)
        .verify_program(&mut cache, false)
        .diagnostics;
    assert!(
        diags
            .iter()
            .any(|d| d.function == "mix" && d.code == "E_TYPE_MISMATCH"),
        "expected cross-crate nominal mismatch, got {:?}",
        diags
    );
    assert!(
        diags
            .iter()
            .any(|d| d.function == "bad_slice" && d.code == "E_TYPE_MISMATCH"),
        "expected slice mismatch, got {:?}",
        diags
    );
}

#[test]
fn m1c_diverge_cannot_be_sealed_across_crates() {
    use crate::CrateCapPolicy;
    use std::collections::{BTreeMap, BTreeSet};

    let mut lib =
        Parser::new(tokenize("pub fn spin() eff { diverge } { while true inv true {} }").unwrap())
            .parse_program()
            .unwrap();
    for f in &mut lib.functions {
        f.crate_name = "alloc".to_string();
    }
    let mut app = Parser::new(tokenize("pub fn caller() { spin(); }").unwrap())
        .parse_program()
        .unwrap();
    for f in &mut app.functions {
        f.crate_name = "app".to_string();
    }
    app.functions.extend(lib.functions);
    let mut policy = CrateCapPolicy::default();
    policy.sealed.insert(
        "alloc".to_string(),
        BTreeSet::from(["raw_mem".to_string(), "diverge".to_string()]),
    );
    let mut cache = ProofCache::load("/tmp/word_m1c_div_cache");
    let diags = Verifier::new(&app)
        .with_cap_policy(policy)
        .verify_program(&mut cache, false)
        .diagnostics;
    assert!(
        diags
            .iter()
            .any(|d| d.function == "caller" && d.code == "E_EFFECT_DENIED"),
        "expected diverge to leak out of seal, got {:?}",
        diags
    );
    let _ = BTreeMap::<String, String>::new();
}

#[test]
fn m1d_opaque_model_fields_verify_and_hide_private_fields_across_crates() {
    use std::collections::{HashMap, HashSet};

    let mut lib = Parser::new(
        tokenize(
            r#"
            pub opaque struct Counter {
                raw: i64
            }
            model count: i64 = raw
            inv count >= 0

            pub fn counter_new() -> Counter
                ens ret.count == 0
            {
                ret Counter { raw: 0 };
            }

            pub fn counter_inc(inout c: Counter)
                req c.count < 100
                ens c.count == old(c.count) + 1
            {
                c.raw = c.raw + 1;
            }
        "#,
        )
        .unwrap(),
    )
    .parse_program()
    .unwrap();
    for s in &mut lib.structs {
        s.crate_name = "lib".to_string();
    }
    for f in &mut lib.functions {
        f.crate_name = "lib".to_string();
    }

    let known = HashSet::from(["Counter".to_string()]);
    let mut app_ok = Parser::with_known_types(
        tokenize(
            r#"
            pub fn use_model(inout c: Counter)
                req c.count < 10
                ens c.count == old(c.count) + 1
            {
                counter_inc(c);
            }

            pub fn use_ctor() -> Counter
                ens ret.count == 1
            {
                let c = counter_new();
                counter_inc(c);
                ret c;
            }
        "#,
        )
        .unwrap(),
        HashMap::new(),
        known.clone(),
        HashSet::new(),
    )
    .parse_program()
    .unwrap();
    for f in &mut app_ok.functions {
        f.crate_name = "app".to_string();
    }
    app_ok.structs.extend(lib.structs.clone());
    app_ok.functions.extend(lib.functions.clone());

    let mut cache = ProofCache::load("/tmp/word_m1d_ok_cache");
    let diags_ok = Verifier::new(&app_ok)
        .verify_program(&mut cache, false)
        .diagnostics;
    assert!(
        diags_ok.is_empty(),
        "expected model contract to pass, got {:?}",
        diags_ok
    );

    let mut app_bad = Parser::with_known_types(
        tokenize(
            r#"
            pub fn leak_private(view c: Counter) -> i64
                req c.raw >= 0
                ens ret >= 0
            {
                ret 0;
            }
        "#,
        )
        .unwrap(),
        HashMap::new(),
        known,
        HashSet::new(),
    )
    .parse_program()
    .unwrap();
    for f in &mut app_bad.functions {
        f.crate_name = "app".to_string();
    }
    app_bad.structs.extend(lib.structs);
    app_bad.functions.extend(lib.functions);

    let mut cache2 = ProofCache::load("/tmp/word_m1d_bad_cache");
    let diags_bad = Verifier::new(&app_bad)
        .verify_program(&mut cache2, false)
        .diagnostics;
    assert!(
        diags_bad
            .iter()
            .any(|d| d.function == "leak_private" && d.code == "E_OPAQUE_FIELD_IN_CONTRACT"),
        "expected E_OPAQUE_FIELD_IN_CONTRACT, got {:?}",
        diags_bad
    );
}
