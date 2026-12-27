use crate::Verifier;
use word_parse::{lexer::tokenize, parser::Parser};

fn check(src: &str, expected: Option<&str>) {
    let ast = Parser::new(tokenize(src).unwrap()).parse_program().unwrap();
    let program = word_mono::monomorphize_program(&ast).unwrap();
    let diagnostics = Verifier::new(&program).verify_uncached().diagnostics;
    assert_eq!(
        diagnostics.first().map(|d| d.code),
        expected,
        "{src}\n{diagnostics:#?}"
    );
}

#[test]
fn storage_round_trips() {
    for width in ["f32", "f64"] {
        let src = format!(
            "fn f(x:{width}, y:{width}) {{
            ghost let s: Seq<{width}> = seq_push(seq_empty(), x);
            ghost let m: Map<i64,{width}> = map_put(map_empty(), 1, seq_get(s, 0));
            assert(same_value(map_get(m, 1), x));
        }}"
        );
        check(&src, None);
        check(&src.replace(", x));", ", y));"), Some("E_ASSERT_FAIL"));
    }
}

#[test]
fn storage_does_not_imply_ordered() {
    check(
        "fn f() {
        let n:f64 = 0.0 / 0.0;
        assert(n != n);
        ghost let s:Seq<f64> = seq_push(seq_empty(), n);
        assert(same_value(seq_get(s,0), n));
    }",
        None,
    );
    let src = "fn f(x:f64) {
        ghost let s: Seq<f64> = seq_push(seq_empty(), x);
        assert(same_value(seq_get(s, 0), x));
        assert(seq_get(s, 0) == seq_get(s, 0));
    }";
    check(src, Some("E_PROOF_UNKNOWN"));
    check(
        "fn f(x:f32) -> f32 req x != x ens same_value(ret,x) {ret x}",
        None,
    );
    check(
        "fn f(x:f32) -> f32 req x != x ens ret == x {ret x}",
        Some("E_PROOF_UNKNOWN"),
    );
}

#[test]
fn storage_distinguishes_zero_signs() {
    check(
        "fn f() -> f64 ens !same_value(ret, 0.0) && ret == 0.0 {ret -0.0}",
        None,
    );
    check(
        "fn f() -> f64 ens same_value(ret, 0.0) {ret -0.0}",
        Some("E_POSTCOND_FAIL"),
    );
}

#[test]
fn call_bindings_are_snapshots() {
    let src = "fn copy<T>(x:T) -> T ens same_value(ret,old(x)) {ret x}
        fn f(x:f64, y:f64) {
            let a = copy(x);
            x = y;
            let b = copy(x);
            assert(same_value(b,y));
        }";
    check(src, None);
    check(
        &src.replace("same_value(b,y)", "same_value(a,b)"),
        Some("E_ASSERT_FAIL"),
    );
}

#[test]
fn identity_is_typed_and_erased() {
    check(
        "fn f(x:f64, y:f32) {assert(same_value(x,y));}",
        Some("E_PROOF_TYPE"),
    );
    check(
        "fn f(x:f64) -> bool {ret same_value(x,x)}",
        Some("E_PROOF_ESCAPE"),
    );
}

#[test]
fn nested_reads_keep_the_element_type() {
    let src = "fn f(x:f64) {
        ghost let s: Seq<f64> = seq_push(seq_empty(), x);
        assert(seq_get(seq_push(s, seq_get(s, 0)), 0) == seq_get(seq_push(s, seq_get(s, 0)), 0));
    }";
    check(src, Some("E_PROOF_UNKNOWN"));
}

#[test]
fn stored_literals_use_the_element_width() {
    let src = "fn f() {
        ghost let s:Seq<f32> = seq_push(seq_empty(), 0.1);
        ghost let m:Map<i64,f32> = map_put(map_empty(), 1, 0.1);
        assert(same_value(seq_get(s,0), 0.1));
        assert(same_value(map_get(m,1), 0.1));
        assert(same_value(seq_get(seq_set(s,0,1),0), 1.0));
    }";
    check(src, None);
    check(
        &src.replace(
            "assert(same_value(seq_get(s,0)",
            "assert(!same_value(seq_get(s,0)",
        ),
        Some("E_ASSERT_FAIL"),
    );
}

#[test]
fn typed_payloads_preserve_identity() {
    let src = "enum Slot<T> { Full(T), Empty }
        fn wrap<T>(x:T) -> Slot<T> ens same_value(ret,Slot::Full(x)) {ret Slot::Full(x)}
        fn f(x:f32, y:f32) {
            let slot = wrap(x);
            assert(same_value(slot,Slot::Full(x)));
            match slot { Slot::Full(z) => { assert(same_value(z,x)); }, _ => {} }
        }";
    check(src, None);
    check(
        &src.replace("same_value(z,x)", "same_value(z,y)"),
        Some("E_ASSERT_FAIL"),
    );
}

#[test]
fn nan_record_identity_is_separate_from_equality() {
    let src = "struct Cell { value:f64 }
        fn f(x:Cell) req x.value != x.value {
            ghost let s:Seq<Cell> = seq_push(seq_empty(), x);
            ghost let m:Map<i64,Cell> = map_put(map_empty(), 1, seq_get(s,0));
            assert(same_value(map_get(m,1),x));
            assert(same_value(map_get(m,1).value,x.value));
        }";
    check(src, None);
    check(
        &src.replace("same_value(map_get(m,1),x)", "map_get(m,1) == x"),
        Some("E_PROOF_UNKNOWN"),
    );
}

#[test]
fn stored_nan_remains_unordered() {
    let src = "fn f() {
        let n:f64 = 0.0 / 0.0;
        ghost let s:Seq<f64> = seq_push(seq_empty(), n);
        ghost let m:Map<i64,f64> = map_put(map_empty(), 1, seq_get(s,0));
        assert(same_value(map_get(m,1),n));
        assert(map_get(m,1) != map_get(m,1));
    }";
    check(src, None);
    check(&src.replace(" != ", " == "), Some("E_PROOF_UNKNOWN"));
}
