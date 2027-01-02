use super::*;
use crate::float_order::ordinal;
use word_parse::lexer::tokenize;
use word_parse::parser::Parser;

fn parse(src: &str) -> Program {
    let tokens = tokenize(src).expect("tokenize");
    Parser::new(tokens).parse_program().expect("parse")
}

fn diags(program: &Program) -> Vec<Diagnostic> {
    let dir = std::env::temp_dir().join(format!(
        "word_verify_p4_float_unused_{}",
        std::process::id()
    ));
    let mut cache = ProofCache::load(&dir.to_string_lossy());
    Verifier::new(program)
        .verify_program(&mut cache, false)
        .diagnostics
}

fn codes(src: &str) -> Vec<&'static str> {
    diags(&parse(src)).iter().map(|d| d.code).collect()
}

fn ok(src: &str) {
    let d = diags(&parse(src));
    assert!(d.is_empty(), "expected a proof for:\n{}\ngot {:#?}", src, d);
}

fn rejects(src: &str, code: &str) {
    let found = codes(src);
    assert!(
        found.contains(&code),
        "expected {} for:\n{}\ngot {:?}",
        code,
        src,
        found
    );
}

fn unproven(src: &str) {
    assert_eq!(codes(src), ["E_PROOF_UNKNOWN"], "for:\n{}", src);
}

const LT1: &str = "fn lt1(a: f64) req a < 1.0 {} ";
const LT1F: &str = "fn lt1f(a: f32) req a < 1.0 {} ";

fn with(prelude: &str, body: &str) -> String {
    format!("{prelude}{body}")
}

#[test]
fn a_tighter_bound_implies_a_looser_call_requirement() {
    ok("fn g(x: f64) req x < 1.0 {} fn f(y: f64) req y < 0.5 { g(y) }");
    ok("fn g(x: f32) req x < 1.0 {} fn f(y: f32) req y < 0.5 { g(y) }");
    unproven("fn g(x: f64) req x < 0.5 {} fn f(y: f64) req y < 1.0 { g(y) }");
}

#[test]
fn a_bound_implies_a_looser_postcondition() {
    ok("fn f(x: f64) -> i64 req x < 2.0 ens x < 3.0 { ret 0 }");
    ok("fn f(x: f32) -> i64 req x < 2.0 ens x < 3.0 { ret 0 }");
    ok("fn f(y: f64) -> i64 req y <= 0.5 ens y < 1.0 { ret 0 }");
    unproven("fn f(y: f64) -> i64 req y < 1.0 ens y < 0.5 { ret 0 }");
    unproven("fn f(y: f64) -> i64 req y <= 0.5 ens y < 0.5 { ret 0 }");
}

#[test]
fn ordering_is_transitive() {
    ok("fn f(a: f64, b: f64, c: f64) -> i64 req a < b && b < c ens a < c { ret 0 }");
    ok("fn f(a: f64, b: f64, c: f64) -> i64 req a <= b && b <= c ens a <= c { ret 0 }");
    ok("fn f(a: f64, b: f64, c: f64) -> i64 req a < b && b <= c ens a < c { ret 0 }");
    ok("fn f(x: f64, y: f64) -> i64 req x <= y && y <= 2.0 ens x <= 2.0 { ret 0 }");
    ok("fn f(a: f32, b: f32, c: f32) -> i64 req a < b && b < c ens a < c { ret 0 }");
    ok("fn f(a: f32, b: f32, c: f32) -> i64 req a <= b && b <= c ens a <= c { ret 0 }");
    ok("fn f(a: f32, b: f32, c: f32) -> i64 req a < b && b <= c ens a < c { ret 0 }");
    ok("fn f(x: f32, y: f32) -> i64 req x <= y && y <= 2.0 ens x <= 2.0 { ret 0 }");
    ok("fn f(y: f32) -> i64 req y <= 0.5 ens y < 1.0 { ret 0 }");
    unproven("fn f(a: f32, b: f32, c: f32) -> i64 req a <= b && b <= c ens a < c { ret 0 }");
    unproven("fn f(a: f64, b: f64, c: f64) -> i64 req a < b && c < b ens a < c { ret 0 }");
    unproven("fn f(a: f64, b: f64, c: f64) -> i64 req a <= b && b <= c ens a < c { ret 0 }");
}

#[test]
fn reflexivity_needs_a_non_nan_value() {
    unproven("fn f(x: f64) -> i64 ens x == x { ret 0 }");
    unproven("fn f(x: f64) -> i64 ens x <= x { ret 0 }");
    unproven("fn f(x: f64) -> i64 ens x >= x { ret 0 }");
    unproven("fn f(x: f64) -> i64 ens !(x != x) { ret 0 }");
    unproven("fn f(x: f32) -> i64 ens x == x { ret 0 }");
    unproven("fn bad_nan(x: f64) -> f64 ens ret == x { ret x }");
    ok("fn f(x: f64) -> f64 req x == x ens ret == x { ret x }");
    ok("fn f(x: f64) -> f64 req x < 2.0 ens ret == x { ret x }");
    ok("fn f(x: f64) -> f64 req x >= 0.0 ens ret == x && ret >= 0.0 { ret x }");
    ok("fn f(x: f32) -> f32 req x == x ens ret == x { let y = x; ret y }");
    ok("fn f(x: f32) -> f32 req x >= 0.0 ens ret == x && ret >= 0.0 { ret x }");
    unproven("fn f(x: f32) -> f32 ens ret == x { let y = x; ret y }");
}

#[test]
fn a_true_comparison_proves_both_sides_are_not_nan() {
    ok("fn f(x: f64, y: f64) -> i64 req x < y ens x == x && y == y && x != y && x <= y { ret 0 }");
    ok("fn f(x: f32, y: f32) -> i64 req x > y ens x == x && y == y && x != y && x >= y { ret 0 }");
    unproven("fn f(x: f64, y: f64) -> i64 req x != y ens x == x { ret 0 }");
}

#[test]
fn antisymmetry_yields_equality() {
    ok("fn f(x: f64, y: f64) -> i64 req x <= y && y <= x ens x == y { ret 0 }");
    unproven("fn f(x: f64, y: f64) -> i64 req x <= y ens x == y { ret 0 }");
}

#[test]
fn totality_holds_only_on_ordered_values() {
    ok("fn f(x: f64, y: f64) -> i64 req x == x && y == y ens x < y || x == y || x > y { ret 0 }");
    unproven("fn f(x: f64, y: f64) -> i64 ens x < y || x == y || x > y { ret 0 }");
    unproven("fn f(x: f64, y: f64) -> i64 req x == x ens x < y || x == y || x > y { ret 0 }");
    unproven("fn f(x: f64, y: f64) -> i64 req x != y ens x < y || x > y { ret 0 }");
}

#[test]
fn negated_comparisons_include_the_unordered_case() {
    unproven("fn f(x: f64, y: f64) -> i64 req !(x < y) ens x >= y { ret 0 }");
    ok("fn f(x: f64, y: f64) -> i64 req !(x < y) && x == x && y == y ens x >= y { ret 0 }");
    ok("fn f(x: f64, y: f64) -> i64 req x >= y ens !(x < y) { ret 0 }");
}

#[test]
fn else_branches_need_a_guard_against_nan() {
    const GE2: &str = "fn ge2(a: f64) req a >= 2.0 {} ";
    ok(&with(
        GE2,
        "fn f(x: f64) req x == x { if x < 2.0 {} else { ge2(x) } }",
    ));
    unproven(&with(GE2, "fn f(x: f64) { if x < 2.0 {} else { ge2(x) } }"));
    unproven("fn g(x: f64) req x < 2.0 {} fn f(x: f64) { if x > 2.0 {} else { g(x) } }");
    unproven("fn g(x: f64) req x < 2.0 {} fn f(x: f64) req x == x { if x > 2.0 {} else { g(x) } }");
    ok("fn g(x: f64) req x <= 2.0 {} fn f(x: f64) req x == x { if x > 2.0 {} else { g(x) } }");
}

#[test]
fn early_returns_carry_the_negated_condition() {
    ok(&with(
        LT1,
        "fn f(x: f64) req x == x { if x >= 1.0 { ret } lt1(x) }",
    ));
    unproven(&with(LT1, "fn f(x: f64) { if x >= 1.0 { ret } lt1(x) }"));
}

#[test]
fn a_stored_boolean_keeps_its_float_meaning() {
    ok(&with(
        LT1,
        "fn f(x: f64) { let b = x < 0.5; if b { lt1(x) } }",
    ));
    unproven(&with(
        LT1,
        "fn f(x: f64) { let b = x < 2.0; if b { lt1(x) } }",
    ));
}

#[test]
fn literal_only_comparisons_are_decided() {
    ok("fn f() -> i64 ens 0.5 < 1.0 { ret 0 }");
    ok("fn f() -> i64 ens -0.0 == 0.0 && 0.0 <= -0.0 && -1.0 < 0.0 { ret 0 }");
    ok("fn f() -> i64 ens -2.0 < -1.0 { ret 0 }");
    rejects("fn f() -> i64 ens 1.0 < 0.5 { ret 0 }", "E_POSTCOND_FAIL");
    rejects("fn f() -> i64 ens -0.0 < 0.0 { ret 0 }", "E_POSTCOND_FAIL");
}

#[test]
fn signed_zeros_are_equal() {
    ok("fn f(x: f64) -> i64 req x == 0.0 ens x == -0.0 { ret 0 }");
    ok("fn f(x: f64) -> i64 req x == -0.0 ens x >= 0.0 { ret 0 }");
    unproven("fn f(x: f64) -> i64 req x == -0.0 ens x > -0.0 { ret 0 }");
}

#[test]
fn integer_literals_in_float_position_use_the_float_value() {
    ok("fn f(x: f64) -> i64 req x < 2 ens x < 2.5 { ret 0 }");
    unproven("fn f(x: f64) -> i64 req x < 2 ens x < 1.5 { ret 0 }");
    ok("fn f(x: f32) -> i64 req x < 16777217 ens x < 16777216.0 { ret 0 }");
}

#[test]
fn f32_literals_round_like_the_runtime() {
    ok("fn f(x: f32) -> i64 req x < 16777217.0 ens x < 16777216.0 { ret 0 }");
    unproven("fn f(x: f64) -> i64 req x < 16777217.0 ens x < 16777216.0 { ret 0 }");
    ok("fn f(x: f32) -> i64 req x >= 0.1 ens x > 0.09999999 { ret 0 }");
    unproven("fn f(x: f32) -> i64 req x >= 0.1 ens x > 0.10000001 { ret 0 }");
}

#[test]
fn literal_arithmetic_folds_in_f64_before_rounding() {
    let sum = "16777216.0 + 1.0 + 1.0";
    ok(&format!(
        "fn f(x: f32) -> i64 req x < {sum} ens x < 16777218.0 {{ ret 0 }}"
    ));
    ok(&format!(
        "fn f(x: f32) -> i64 req x < 16777218.0 ens x < {sum} {{ ret 0 }}"
    ));
    unproven(&format!(
        "fn f(x: f32) -> i64 req x < {sum} ens x < 16777216.0 {{ ret 0 }}"
    ));
}

#[test]
fn an_f32_value_passed_as_f64_is_compared_in_f64() {
    unproven("fn g(y: f64) req y <= 0.1 {} fn f(x: f32) req x <= 0.1 { g(x) }");
    ok("fn g(y: f64) req y > 0.1 {} fn f(x: f32) req x >= 0.1 { g(x) }");
    ok("fn g(y: f64) req y <= 0.5 {} fn f(x: f32) req x <= 0.5 { g(x) }");
    ok("fn g(y: f64) req y <= 0.2 {} fn f(x: f32) req x <= 0.1 { g(x) }");
}

#[test]
fn f32_arithmetic_is_not_f64_arithmetic() {
    const G: &str = "fn g(a: f64, b: f64) req a + b < 1.0 {} ";
    unproven(&with(G, "fn f(x: f32, y: f32) req x + y < 1.0 { g(x, y) }"));
    ok("fn g(a: f32, b: f32) req a + b < 1.0 {} fn f(x: f32, y: f32) req x + y < 1.0 { g(x, y) }");
}

#[test]
fn identical_arithmetic_still_matches_across_calls_and_copies() {
    const G: &str = "fn g(a: f64) req a + 1.0 < 2.0 {} ";
    ok(&with(G, "fn f(x: f64) req x + 1.0 < 2.0 { g(x) }"));
    ok(&with(
        G,
        "fn f(x: f64) req x + 1.0 < 2.0 { let y = x; g(y) }",
    ));
    ok(&with(G, "fn f(x: f64) req x + 1.0 < 1.5 { g(x) }"));
    unproven(&with(G, "fn f(x: f64, z: f64) req x + 1.0 < 2.0 { g(z) }"));
    unproven(&with(G, "fn f(x: f64) req x + 2.0 < 2.0 { g(x) }"));
}

#[test]
fn float_arithmetic_requires_sufficient_bounds() {
    unproven("fn f(x: f64) -> f64 req x == x ens ret == x { ret x + 0.0 }");
    ok("fn f(x: f64) -> f64 req x >= 0.0 ens ret >= 0.0 { ret x * 2.0 }");
    unproven("fn f(x: f64, y: f64) -> f64 ens ret == ret { ret x / y }");
    unproven("fn f(x: f64) -> f64 req x == x ens ret == x { ret -x }");
}

#[test]
fn casts_are_opaque() {
    unproven("fn f(x: f64) -> i64 req x < 2.0 ens (x as f32) < 3.0 { ret 0 }");
    unproven("fn f(x: f64) -> f64 req x == x ens ret == x { let y = x as f32; ret y as f64 }");
    unproven("fn f(x: f64) -> i64 req x == x ens (x as f32) == (x as f32) { ret 0 }");
    ok("fn f(x: f64) -> i64 req (x as f32) < 2.0 ens (x as f32) < 3.0 { ret 0 }");
    unproven("fn f(x: f32) -> i64 req x <= 0.5 ens (x as f64) <= 0.5 { ret 0 }");
}

#[test]
fn copies_keep_the_value_of_the_source() {
    ok("fn f(x: f64) -> f64 req x == x ens ret == x { let y = x; ret y }");
    ok("fn f(x: f64) -> f64 req x < 2.0 ens ret == x { let y = x; ret y }");
    ok("fn f(x: f32) -> f32 req x < 2.0 ens ret == x { let y = x; ret y }");
    ok("fn f(x: f32) -> f64 req x == x ens ret == x { ret x }");
    ok(&with(
        LT1,
        "fn f(x: f64) req x < 0.5 { let y = 7.0; y = x; lt1(y) }",
    ));
    unproven(&with(
        LT1,
        "fn f(x: f64, z: f64) req x < 0.5 { let y = x; y = z; lt1(y) }",
    ));
    unproven("fn f(x: f64) -> f64 ens ret == x { let y = x; ret y }");
}

#[test]
fn a_copy_of_a_literal_has_the_literal_value() {
    ok(&with(LT1, "fn f() { let y = 0.5; lt1(y) }"));
    ok(&with(LT1F, "fn f() { let y: f32 = 0.5; lt1f(y) }"));
    rejects(
        &with(LT1, "fn f() { let y = 1.5; lt1(y) }"),
        "E_PRECOND_FAIL",
    );
    ok("fn f() -> f64 ens ret < 1.0 { ret 0.5 }");
    rejects("fn f() -> f64 ens ret < 1.0 { ret 1.0 }", "E_POSTCOND_FAIL");
}

#[test]
fn a_reassigned_variable_loses_its_old_facts() {
    unproven("fn f(x: f64) -> f64 req x == x ens ret == x { let y = x; y = y + 1.0; ret y }");
    unproven(&with(
        LT1,
        "fn f(x: f64) req x < 0.5 { x = x + 1.0; lt1(x) }",
    ));
    ok(&with(
        LT1,
        "fn f(x: f64) req x < 0.5 { let y = x; x = x + 1.0; lt1(y) }",
    ));
}

#[test]
fn merged_branches_do_not_inherit_one_sides_facts() {
    let body = "fn f(x: f64, z: f64, c: bool) req x < 0.5 { let y = z; if c { y = x } lt1(y) }";
    unproven(&with(LT1, body));
    let locals = "fn f(x: f64, w: f64, c: bool) req x < 0.5 { if c { let v = x; lt1(v) } else { let v = w; lt1(v) } }";
    unproven(&with(LT1, locals));
    ok(&with(
        LT1,
        "fn f(x: f64, c: bool) req x < 0.5 { let n = 0; if c { n = 1 } lt1(x) }",
    ));
}

#[test]
fn a_loop_modified_float_needs_an_invariant() {
    let lost = "fn f() { let y = 0.5; let i = 0; while i < 3 inv i <= 3 dec 3 - i { y = y + 1.0; i = i + 1 } lt1(y) }";
    unproven(&with(LT1, lost));
    let kept = "fn f(x: f64) req x < 0.5 { let y = x; let i = 0; while i < 3 inv i <= 3 dec 3 - i { i = i + 1 } lt1(y) }";
    ok(&with(LT1, kept));
    let restated = "fn f() { let y = 0.5; let i = 0; while i < 3 inv i <= 3 && y < 1.0 dec 3 - i { y = 0.25; i = i + 1 } lt1(y) }";
    ok(&with(LT1, restated));
}

#[test]
fn an_inout_float_is_unknown_except_for_the_callee_ens() {
    const RESET: &str = "fn reset(inout a: f64) ens a == 0.5 { a = 0.5 } ";
    ok(&with(
        RESET,
        "fn lt1(a: f64) req a < 1.0 {} fn f(x: f64) req x > 5.0 { reset(x); lt1(x) }",
    ));
    unproven(&with(
        RESET,
        "fn gt5(a: f64) req a > 5.0 {} fn f(x: f64) req x > 5.0 { reset(x); gt5(x) }",
    ));
    let opaque = "fn touch(inout a: f64) {} fn gt5(a: f64) req a > 5.0 {} fn f(x: f64) req x > 5.0 { touch(x); gt5(x) }";
    unproven(opaque);
}

#[test]
fn an_argument_keeps_the_value_it_had_when_it_was_evaluated() {
    let src = "fn g(a: f64, b: i64) req a < 0.0 {} \
               fn f(x: f64) req x > 5.0 { g(x, if x > 0.0 { x = -1.0; 0 } else { 0 }) }";
    rejects(src, "E_PROOF_UNKNOWN");
    let field = "struct P { a: f64, b: i64 } fn g(a: f64) req a < 0.0 {} \
                 fn f(x: f64) req x > 5.0 { let p = P { a: x, b: if x > 0.0 { x = -1.0; 0 } else { 0 } }; g(p.a) }";
    rejects(field, "E_PROOF_UNKNOWN");
}

#[test]
fn call_results_are_opaque_to_the_caller() {
    unproven(&with(
        LT1,
        "fn h() -> f64 { ret 0.5 } fn f() { let y = h(); lt1(y) }",
    ));
    rejects(
        "fn h() -> f64 { ret 0.5 } fn f() -> i64 ens h() == h() { ret 0 }",
        "E_CONTRACT_UNDECIDABLE",
    );
}

#[test]
fn array_elements_stay_opaque() {
    unproven(&with(
        LT1,
        "fn f(x: f64) req x < 0.5 { let a = [x, x]; lt1(a[0]) }",
    ));
    rejects(
        "fn f(a: [f64; 2]) -> i64 ens a[0] == a[0] { ret 0 }",
        "E_CONTRACT_UNDECIDABLE",
    );
}

#[test]
fn struct_literal_fields_copy_floats() {
    const P: &str = "struct P { x: f64 } fn lt1(a: f64) req a < 1.0 {} ";
    ok(&with(
        P,
        "fn f(y: f64) req y < 0.5 { let p = P { x: y }; lt1(p.x) }",
    ));
    ok(&with(P, "fn f() { let p = P { x: 0.5 }; lt1(p.x) }"));
    unproven(&with(
        P,
        "fn f(y: f64, z: f64) req y < 0.5 { let p = P { x: z }; lt1(p.x) }",
    ));
    rejects(
        &with(P, "fn f() { let p = P { x: 1.5 }; lt1(p.x) }"),
        "E_PRECOND_FAIL",
    );
}

#[test]
fn struct_field_reads_assigns_and_copies_keep_floats() {
    const P: &str = "struct P { x: f64 } fn lt1(a: f64) req a < 1.0 {} ";
    ok(&with(P, "fn f(s: P) req s.x < 0.5 { lt1(s.x) }"));
    ok(&with(P, "fn f(s: P) req s.x < 0.5 { let v = s.x; lt1(v) }"));
    ok(&with(P, "fn f(s: P) req s.x < 0.5 { let t = s; lt1(t.x) }"));
    ok(&with(
        P,
        "fn f(y: f64) req y < 0.5 { let p = P { x: 2.0 }; p.x = y; lt1(p.x) }",
    ));
    unproven(&with(
        P,
        "fn f(s: P, y: f64) req s.x < 0.5 { s.x = y; lt1(s.x) }",
    ));
}

#[test]
fn struct_fields_pass_floats_through_calls_and_returns() {
    const P: &str =
        "struct P { x: f64 } fn lt1(a: f64) req a < 1.0 {} fn take(p: P) req p.x < 1.0 {} ";
    ok(&with(P, "fn f(y: f64) req y < 0.5 { take(P { x: y }) }"));
    unproven(&with(P, "fn f(y: f64) req y < 1.5 { take(P { x: y }) }"));
    ok(&with(P, "fn mk(y: f64) -> P req y == y ens ret.x == y { ret P { x: y } } fn f() { let p = mk(0.5); lt1(p.x) }"));
    rejects(
        &with(P, "fn mk(y: f64) -> P ens ret.x == y { ret P { x: y } }"),
        "E_PROOF_UNKNOWN",
    );
}

#[test]
fn parameter_refinements_order_floats() {
    const SMALL: &str =
        "type Small = f64 { v < 1.0 } fn g(a: f64) req a < 2.0 {} fn take(x: Small) { g(x) } ";
    ok(&with(SMALL, "fn f(y: f64) req y < 0.5 { take(y) }"));
    unproven(&with(SMALL, "fn f(y: f64) req y < 1.5 { take(y) }"));
}

#[test]
fn float_constants_have_their_declared_value() {
    ok("const M: f32 = 0.1; fn f(x: f32) -> i64 req x <= M ens x <= 0.1 { ret 0 }");
    ok("const M: f64 = 0.1; fn f(x: f64) -> i64 req x <= M ens x <= 0.1 { ret 0 }");
    unproven("const M: f64 = 0.1; fn f(x: f32) -> i64 req x <= 0.1 ens x <= M { ret 0 }");
    ok("const LIM: f64 = 2.0; fn f(x: f64) -> i64 req x < LIM ens x < 3.0 { ret 0 }");
    unproven("const LIM: f64 = 2.0; fn f(x: f64) -> i64 req x < LIM ens x < 1.0 { ret 0 }");
}

#[test]
fn a_nan_constant_is_unordered() {
    const NAN: &str = "const NN: f64 = 0.0 / 0.0; ";
    ok(&with(
        NAN,
        "fn f() -> i64 ens NN != NN && !(NN < 1.0) && !(NN >= 1.0) { ret 0 }",
    ));
    rejects(
        &with(NAN, "fn f() -> i64 ens NN == NN { ret 0 }"),
        "E_POSTCOND_FAIL",
    );
}

#[test]
fn large_integer_casts_to_u64_do_not_collide_through_f64_rounding() {
    let src = "fn f() -> i64 {\n\
        let x: f64 = ((9007199254740992 as u64) & 1) as f64;\n\
        let y: f64 = ((9007199254740993 as u64) & 1) as f64;\n\
        if x == y { ret 1; }\n\
        ret 0;\n\
    }\n\
    fn g() -> i64 ens ret == 1 {\n\
        let x: f64 = ((9007199254740992 as u64) & 1) as f64;\n\
        let y: f64 = ((9007199254740993 as u64) & 1) as f64;\n\
        if x == y { ret 1; }\n\
        ret 0;\n\
    }";
    rejects(src, "E_POSTCOND_FAIL");
}

#[test]
fn float_facts_reach_integer_goals_through_infeasible_paths() {
    let twice = "fn f(x: f64) -> i64 ens ret == 0 || ret == 2 { let n = 0; if x < 1.0 { n = 1 } if x < 1.0 { n = n + 1 } ret n }";
    ok(twice);
    let differing = "fn f(x: f64) -> i64 ens ret == 0 || ret == 2 { let n = 0; if x < 1.0 { n = 1 } if x < 2.0 { n = n + 1 } ret n }";
    rejects(differing, "E_POSTCOND_FAIL");
    const NEVER: &str = "fn never(a: i64) req a == 1 {} ";
    ok(&with(
        NEVER,
        "fn f(x: f64) { if x < 1.0 { if x > 2.0 { never(0) } } }",
    ));
    rejects(
        &with(
            NEVER,
            "fn f(x: f64) { if x < 1.0 { if x > 0.5 { never(0) } } }",
        ),
        "E_PRECOND_FAIL",
    );
}

#[test]
fn float_guarded_counters_stay_within_the_solver_budget() {
    let steps: String = (1..=6)
        .map(|i| format!("if x < {i}.0 {{ r = r + 1 }} "))
        .collect();
    ok(&format!(
        "fn f(x: f64) -> i64 ens ret >= 0 {{ let r = 0; {steps}ret r }}"
    ));
    rejects(
        &format!("fn f(x: f64) -> i64 ens ret >= 1 {{ let r = 0; {steps}ret r }}"),
        "E_POSTCOND_FAIL",
    );
}

#[test]
fn long_guard_chains_do_not_exhaust_the_split_depth() {
    let guards: String = (1..=40)
        .map(|i| format!("if x >= {i}.0 {{ ret }} "))
        .collect();
    const BELOW: &str = "fn below(a: f64) req !(a >= 5.0) {} ";
    ok(&format!("{BELOW}fn f(x: f64) {{ {guards}below(x) }}"));
    const UNDER: &str = "fn under(a: f64) req a < 1.0 {} ";
    ok(&format!(
        "{UNDER}fn f(x: f64) req x == x {{ {guards}under(x) }}"
    ));
    rejects(
        &format!("{UNDER}fn f(x: f64) {{ {guards}under(x) }}"),
        "E_PROOF_UNKNOWN",
    );
}

#[test]
fn contradictory_float_assumptions_are_reported_as_vacuous() {
    rejects("fn f(x: f64) req x < 1.0 && x > 2.0 {}", "E_REQ_UNSAT");
    rejects("fn f(x: f64) req x < x {}", "E_REQ_UNSAT");
    ok("fn f(x: f64) req x != x ens !(x == x) {}");
    unproven("fn f(x: f64) -> i64 req x != x ens x < 1.0 { ret 0 }");
}

#[test]
fn a_loop_exit_negates_its_condition() {
    const GE10: &str = "fn ge10(a: f64) req a >= 10.0 {} ";
    let guarded = "fn f(x: f64, z: f64) req x == x && z == z { let y = x; while y < 10.0 inv y == y dec 1 { y = z } ge10(y) }";
    let found = codes(&with(GE10, guarded));
    assert!(
        !found.contains(&"E_PROOF_UNKNOWN"),
        "only termination may fail, got {found:?}"
    );
    let open = "fn f(x: f64, z: f64) { let y = x; while y < 10.0 dec 1 { y = z } ge10(y) }";
    rejects(&with(GE10, open), "E_PROOF_UNKNOWN");
}

#[test]
fn a_by_value_parameter_in_ens_is_its_entry_value() {
    unproven("fn f(x: f64) -> f64 req x == x ens ret == x { x = 0.0; ret x }");
    ok("fn f(x: f64) -> f64 req x == x ens ret == 0.0 { x = 0.0; ret x }");
    unproven("fn f(x: f64) req x > 5.0 ens x < 1.0 { x = 0.0 }");
}

#[test]
fn a_generic_instance_over_floats_gets_no_reflexivity() {
    let source = parse("fn id<T>(x: T) -> T ens ret == x { ret x } fn f(y: f64) { let z = id(y) }");
    let found = diags(&word_mono::monomorphize_program(&source).expect("mono"));
    assert_eq!(
        found
            .iter()
            .map(|d| (d.code, d.function.as_str()))
            .collect::<Vec<_>>(),
        [("E_PROOF_UNKNOWN", "id__f64")]
    );
}

#[test]
fn float_enum_payloads_are_opaque() {
    let src = "enum E { A(f64), B } fn lt1(a: f64) req a < 1.0 {} \
               fn f(x: f64) req x < 0.5 { let e = E::A(x); match e { E::A(v) => { lt1(v) } E::B => {} } }";
    rejects(src, "E_PROOF_UNKNOWN");
    let reflexive = "enum E { A(f64), B } fn same(a: f64) req a == a {} \
                     fn f(e: E) { match e { E::A(v) => { same(v) } E::B => {} } }";
    rejects(reflexive, "E_PROOF_UNKNOWN");
}

#[test]
fn a_cast_literal_has_the_value_of_its_target_width() {
    ok("fn f(x: f64) -> i64 req x <= 0.1 ens x <= (0.1 as f32) as f64 { ret 0 }");
    unproven("fn f(x: f64) -> i64 req x <= (0.1 as f32) as f64 ens x <= 0.1 { ret 0 }");
}

fn float_samples() -> Vec<f64> {
    let mut bits: Vec<u64> = Vec::new();
    let mut anchors = vec![
        0.0,
        f64::INFINITY,
        f64::MIN_POSITIVE,
        f64::MAX,
        f64::EPSILON,
        f64::from_bits(1),
    ];
    anchors.push(f64::from_bits(f64::MIN_POSITIVE.to_bits() - 1));
    anchors.extend([
        f64::from(f32::MAX),
        f64::from(f32::MIN_POSITIVE),
        f64::from(f32::from_bits(1)),
    ]);
    for exponent in (-1074..=1023).step_by(7) {
        anchors.push(2f64.powi(exponent));
    }
    for anchor in anchors {
        for near in [
            anchor.to_bits().wrapping_sub(1),
            anchor.to_bits(),
            anchor.to_bits() + 1,
        ] {
            bits.extend([near, near ^ (1 << 63)]);
        }
    }
    let mut state = 0x2545_F491_4F6C_DD1Du64;
    while bits.len() < 24_000 {
        state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        bits.push(state);
        bits.push(state ^ (1 << 63));
        bits.push(state.wrapping_add(1));
    }
    bits.into_iter()
        .map(f64::from_bits)
        .filter(|v| !v.is_nan())
        .collect()
}

fn assert_order_agrees(a: f64, b: f64) {
    let (x, y) = (ordinal(a), ordinal(b));
    assert_eq!(
        (a < b, a <= b, a == b, a > b, a >= b),
        (x < y, x <= y, x == y, x > y, x >= y),
        "{a:e} ({:#x}) against {b:e} ({:#x})",
        a.to_bits(),
        b.to_bits()
    );
}

#[test]
fn ordinals_agree_with_ieee_comparisons() {
    let wide = float_samples();
    let narrow: Vec<f64> = wide
        .iter()
        .flat_map(|v| {
            [
                f64::from(*v as f32),
                f64::from(f32::from_bits((v.to_bits() >> 32) as u32)),
            ]
        })
        .filter(|v| !v.is_nan())
        .collect();
    for samples in [wide, narrow] {
        assert!(samples.len() >= 20_000, "only {} samples", samples.len());
        for pair in samples.windows(2) {
            assert_order_agrees(pair[0], pair[1]);
            assert_order_agrees(pair[1], pair[0]);
            assert_order_agrees(pair[0], pair[0]);
        }
        let mut sorted = samples;
        sorted.sort_by(f64::total_cmp);
        for pair in sorted.windows(2) {
            assert_order_agrees(pair[0], pair[1]);
        }
    }
}

#[test]
fn ordered_intervals_include_infinities_and_subnormals() {
    for ty in ["f32", "f64"] {
        ok(&format!("
            fn upper(x:{ty})->{ty} req x<=3.0 ens ret<=4.0 {{ret x+1.0;}}
            fn lower(x:{ty})->{ty} req x>= -3.0 ens ret>= -4.0 {{ret x-1.0;}}
            fn square(x:{ty})->{ty} req x==x ens ret>=0.0 {{ret x*x;}}
            fn cancel(x:{ty})->{ty} req -10.0<=x && x<=10.0 ens ret==0.0 {{ret x-x;}}
            fn positive(x:{ty},y:{ty})->{ty} req 0.0<=y && y<x && x<=1.0 ens ret>0.0 {{ret x-y;}}
            fn negative(x:{ty},y:{ty})->{ty} req 0.0<=y && y<x && x<=1.0 ens ret<0.0 {{ret y-x;}}
            fn magnitude(x:{ty})->{ty} req -10.0<=x && x<=10.0 ens 0.0<=ret && ret<=10.0 {{if x<0.0 {{ret -x;}} ret x;}}
        "));
        for (guard, body, claim) in [
            ("", "x*x", "ret>=0.0"),
            ("req x==x", "x-x", "ret==0.0"),
            ("req x>=0.0", "x*0.0", "ret==0.0"),
            ("req x==x && y==y", "x*y", "ret>=0.0"),
            ("req x>=0.0 && y<=0.0", "x+y", "ret==ret"),
            ("req x>=0.0 && y>=0.0", "x-y", "ret==ret"),
            ("req x>=1.0 && y>=1.0", "x/y", "ret==ret"),
            ("req x>=1.0 && -1.0<=y && y<=1.0", "x*y", "ret==ret"),
            ("req x>0.0", "x*x", "ret>0.0"),
            ("req x==x", "(x*x)-(x*x)", "ret==0.0"),
        ] {
            unproven(&format!(
                "fn f(x:{ty},y:{ty})->{ty} {guard} ens {claim} {{ret {body};}}"
            ));
        }
    }
}

#[test]
fn integer_rounding_and_overflow() {
    ok("fn f() {assert((9007199254740993 as f64) as i64 == 9007199254740992);}");
    ok("fn f(x:f64)->f64 req -1e100<=x && x<=1e100 ens ret==0.0 {ret x-x;}");
    ok("fn f()->i64 ens ret==9007199254740992 {ret (9007199254740993 as f64) as i64;}");
    ok("fn f()->i64 ens ret==16777216 {let n=16777217;ret (n as f32) as i64;}");
    ok("fn f()->u64 ens ret==9223372036854775808 {let n:u64=9223372036854775809;ret (n as f64) as u64;}");
    rejects(
        "fn f()->i64 {ret (9223372036854775807 as f64) as i64;}",
        "E_CAST_RANGE",
    );
}

#[test]
fn decoded_bit_witnesses_retain_raw_payloads() {
    for (value, single, expected) in [
        (f64::NAN, false, "NaN"),
        (f64::INFINITY, true, "+Inf"),
        (f64::NEG_INFINITY, false, "-Inf"),
        (-0.0, true, "-0.0"),
        (0.125, false, "0.125"),
    ] {
        let mut w = crate::diag::FloatWitness::default();
        w.float("x".into(), value, single);
        let width = if single { "f32" } else { "f64" };
        let bits = w.values[&format!("x.{width}_bits")];
        assert!(w
            .message(String::new())
            .contains(&format!("x = {expected} ({width}_bits={bits})")));
    }
}

#[test]
fn mutable_float_joins_preserve_ordered_hulls() {
    let j = "fn j(c:bool,x:f64)->f64 req 0.0<=x && x<=1.0 ens 0.0<=ret && ret<=2.0 {
        let y=x; if c {y=2.0;} else {y=1.0;} ret y;}";
    let abs = "fn fabs_local(x:f64)->f64 req -10.0<=x && x<=10.0 ens 0.0<=ret && ret<=10.0 {
        let r=x; if x<0.0 {r=-x;} ret r;}";
    for ty in ["f64", "f32"] {
        ok(&j.replace("f64", ty));
        ok(&j.replace("f64", ty).replace(" else {y=1.0;}", ""));
        ok(&abs.replace("f64", ty));
        for invalid in [
            j.replace("ret<=2.0", "ret<=1.0"),
            abs.replace("req -10.0<=x && x<=10.0 ", "")
                .replace(" && ret<=10.0", ""),
            j.replace("req 0.0<=x && x<=1.0 ", "")
                .replace("y=1.0;", "y=x;"),
        ] {
            assert!(!codes(&invalid.replace("f64", ty)).is_empty(), "{invalid}");
        }
    }
}
