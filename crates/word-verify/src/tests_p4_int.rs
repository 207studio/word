use super::*;
use crate::bitwise::{
    all_ones, bit_bounds, bit_identity, cancel_xor, is_low_mask, shr_bounds, BitRewrite,
};
use crate::nonlinear::{product_facts, Sign};
use word_ast::ast::{BinOp, Type};
use word_parse::lexer::tokenize;
use word_parse::parser::Parser;
use word_smt::{Formula, LinExpr};

fn parse(src: &str) -> Program {
    let tokens = tokenize(src).expect("tokenize");
    Parser::new(tokens).parse_program().expect("parse")
}

fn diags(program: &Program) -> Vec<Diagnostic> {
    let dir =
        std::env::temp_dir().join(format!("word_verify_p4_int_unused_{}", std::process::id()));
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

#[test]
fn wrapping_calls_require_numeric_operands() {
    for op in ["wrapping_add", "wrapping_sub", "wrapping_mul"] {
        for args in ["true, 2", "1, false", "true, false", "1, 2.0", "[1, 2], 3"] {
            rejects(
                &format!("fn bad() -> i64 {{ ret {op}({args}); }}"),
                "E_TYPE_MISMATCH",
            );
        }
    }
}

const ACCEPTED: [&str; 26] = [
    "fn pp(a: i64, b: i64) -> i64 req a >= 0 && a <= 1000 && b >= 0 && b <= 1000 ens ret >= 0 { ret a * b }",
    "fn f(a: i64, b: i64) -> i64 req a >= 0 && b >= 0 ens ret >= 0 && ret <= a && ret <= b { ret a & b }",
    "fn f(x: i64, k: i64) -> i64 req x >= 0 && k >= 0 && k < 64 ens ret >= 0 && ret <= x { ret x >> k }",
    "fn f(a: i64) -> i64 ens ret == 0 { ret a & 0 }",
    "fn f(w: i64, h: i64) -> i64 req w > 0 && w <= 1000 && h > 0 && h <= 1000 ens ret == w * h { ret w * h }",
    "fn sq(x: i64) -> i64 req x >= -1000 && x <= 1000 ens ret >= 0 { ret x * x }",
    "fn sq(x: i64) -> i64 req x >= -3037000499 && x <= 3037000499 ens ret >= 0 { ret x * x }",
    "fn idx(x: i64, y: i64, w: i64, h: i64) -> i64 req w > 0 && w <= 10000 && h > 0 && h <= 10000 && x >= 0 && x < w && y >= 0 && y < h ens ret >= 0 && ret < w * h { ret y * w + x }",
    "fn f(a: i64, b: i64) -> i64 ens ret == b { ret (a ^ b) ^ a }",
    "fn f(a: i64, b: i64) -> i64 ens ret == a { ret (a ^ b) ^ b }",
    "fn f(a: i64, b: i64) -> i64 ens ret == b { ret a ^ (a ^ b) }",
    "fn f(a: i64, b: i64) -> i64 ens ret == b { ret a ^ (b ^ a) }",
    "fn f(a: i64, b: i64, c: i64) -> i64 ens ret == c { ret ((a ^ b) ^ c) ^ (b ^ a) }",
    "fn f(a: i64) -> i64 ens ret == 0 { ret a ^ a }",
    "fn f(a: i64) -> i64 ens ret == a { ret a ^ 0 }",
    "fn f(a: i64) -> i64 ens ret == a { ret a & a }",
    "fn f(a: i64) -> i64 ens ret == a { ret a | a }",
    "fn f(a: i64) -> i64 ens ret == a { ret a | 0 }",
    "fn f(a: i64) -> i64 ens ret == a { ret a & -1 }",
    "fn f(a: i64) -> i64 ens ret == -1 { ret a | -1 }",
    "fn f(x: i64, mask: i64) -> i64 req mask >= 0 ens ret >= 0 && ret <= mask { ret x & mask }",
    "fn f(x: i64) -> i64 req x >= 0 ens ret == x / 8 { ret x >> 3 }",
    "fn need(a: i64, b: i64) req a == b {} fn f(x: i64) req x >= 0 { need(x >> 3, x / 8) }",
    "fn f(a: u32, b: u32) -> u32 ens ret == b { ret (a ^ b) ^ a }",
    "fn f(a: u8) -> u8 ens ret == a { ret a & 255 }",
    "fn f(a: i64, b: i64) -> i64 req a <= 0 && a >= -1000 && b <= 0 && b >= -1000 ens ret >= 0 { ret a * b }",
];

#[test]
fn every_program_named_by_the_task_is_proven() {
    for src in ACCEPTED {
        ok(src);
    }
}

const SIGNS: [(&str, &str, &str); 3] = [
    (
        "a >= 0 && a <= 1000 && b >= 0 && b <= 1000",
        "ret >= 0",
        "ret > 0",
    ),
    (
        "a <= 0 && a >= -1000 && b <= 0 && b >= -1000",
        "ret >= 0",
        "ret <= 0",
    ),
    (
        "a >= 0 && a <= 1000 && b <= 0 && b >= -1000",
        "ret <= 0",
        "ret >= 0",
    ),
];

#[test]
fn product_signs_follow_operand_signs() {
    for (req, holds, fails) in SIGNS {
        ok(&format!(
            "fn pp(a: i64, b: i64) -> i64 req {req} ens {holds} {{ ret a * b }}"
        ));
        rejects(
            &format!("fn pp(a: i64, b: i64) -> i64 req {req} ens {fails} {{ ret a * b }}"),
            "E_POSTCOND_FAIL",
        );
    }
}

#[test]
fn square_of_a_bounded_value_of_unknown_sign_is_nonnegative() {
    ok("fn sq(x: i64) -> i64 req x >= -1000 && x <= 1000 ens ret >= 0 { ret x * x }");
    ok("fn sq(x: i64) -> i64 req x >= -3037000499 && x <= 3037000499 ens ret >= 0 { ret x * x }");
    rejects(
        "fn sq(x: i64) -> i64 req x >= -1000 && x <= 1000 ens ret > 0 { ret x * x }",
        "E_POSTCOND_FAIL",
    );
    rejects(
        "fn sq(x: i64) -> i64 ens ret >= 0 { ret x * x }",
        "E_INT_OVERFLOW",
    );
    rejects(
        "fn sq(x: i64) -> i64 req x >= -3037000500 && x <= 3037000500 ens ret >= 0 { ret x * x }",
        "E_INT_OVERFLOW",
    );
}

#[test]
fn distinct_factors_of_unknown_sign_have_no_sign() {
    rejects(
        "fn f(x: i64, y: i64) -> i64 req x >= -1000 && x <= 1000 && y >= -1000 && y <= 1000 ens ret >= 0 { ret x * y }",
        "E_POSTCOND_FAIL",
    );
}

#[test]
fn negated_square_is_nonpositive() {
    ok("fn f(x: i64) -> i64 req x >= -1000 && x <= 1000 ens ret <= 0 { ret x * (0 - x) }");
    rejects(
        "fn f(x: i64) -> i64 req x >= -1000 && x <= 1000 ens ret < 0 { ret x * (0 - x) }",
        "E_POSTCOND_FAIL",
    );
}

#[test]
fn product_of_nonzero_factors_is_at_least_as_large_as_each() {
    let f = |req: &str, ens: &str| {
        format!("fn f(a: i64, b: i64) -> i64 req {req} && a <= 1000 && b <= 1000 ens {ens} {{ ret a * b }}")
    };
    ok(&f("a >= 1 && b >= 1", "ret >= a && ret >= b"));
    rejects(&f("a >= 0 && b >= 1", "ret >= b"), "E_POSTCOND_FAIL");
    ok("fn f(a: i64, b: i64) -> i64 req a <= -1 && b <= -1 && a >= -1000 && b >= -1000 ens ret >= -a && ret >= -b { ret a * b }");
    ok("fn f(a: i64, b: i64) -> i64 req a >= 1 && a <= 1000 && b <= -1 && b >= -1000 ens ret <= -a && ret <= b { ret a * b }");
}

const IDX: &str = "fn idx(x: i64, y: i64, w: i64, h: i64) -> i64";

fn idx(req: &str) -> String {
    format!("{IDX} req w > 0 && h > 0 && x >= 0 && y >= 0 && {req} ens ret >= 0 && ret < w * h {{ ret y * w + x }}")
}

#[test]
fn row_major_index_is_below_the_product_named_only_in_the_contract() {
    ok(&idx("w <= 10000 && h <= 10000 && x < w && y < h"));
    rejects(
        &idx("w <= 10000 && h <= 10000 && x <= w && y < h"),
        "E_POSTCOND_FAIL",
    );
    rejects(
        &idx("w <= 10000 && h <= 10000 && x < w && y <= h"),
        "E_POSTCOND_FAIL",
    );
}

#[test]
fn unbounded_dimensions_never_prove_the_index() {
    let found = codes(&idx("x < w && y < h"));
    assert!(found.contains(&"E_INT_OVERFLOW"), "{:?}", found);
    assert!(found.contains(&"E_CONTRACT_UNDECIDABLE"), "{:?}", found);
}

#[test]
fn row_major_index_is_below_a_product_the_body_computed_first() {
    let src = |x: &str| {
        format!(
            "fn need(i: i64, n: i64) req i < n {{}}
             fn f(x: i64, y: i64, w: i64, h: i64)
             req w > 0 && w <= 10000 && h > 0 && h <= 10000 && x >= 0 && {x} && y >= 0 && y < h
             {{ let n = w * h; let i = y * w + x; need(i, n) }}"
        )
    };
    ok(&src("x < w"));
    rejects(&src("x <= w"), "E_PRECOND_FAIL");
}

#[test]
fn named_integer_factors_preserve_affine_slice_bounds() {
    ok("const STRIDE: i64 = 8;
        fn write(buf: Slice<i64>, count: i64{0..=1000000}) -> i64
        req (count + 1) * STRIDE <= buf.len
        eff { mem }
        {
            slice.store_i64(buf, STRIDE * count + 7, count)
            ret count + 1
        }");
}

#[test]
fn signed_contract_factors_preserve_mathematical_products() {
    let head = "const K:i8 = 2; fn f(x:i8,k:i8) req k == 2";
    for factor in ["2", "K", "k"] {
        ok(&format!(
            "{head} ens x*{factor} == x+x && {factor}*x == x+x {{}}"
        ));
        ok(&format!("{head} req x == 100 ens x*{factor} > 0 {{}}"));
        rejects(
            &format!("{head} req x == 100 ens x*{factor} < 0 {{}}"),
            "E_POSTCOND_FAIL",
        );
        rejects(
            &format!("{head} req x == 100 ens (x*{factor}) / 2 == x {{}}"),
            "E_CONTRACT_UNDECIDABLE",
        );
        rejects(
            &format!("const K:i8 = 2; lemma fn f(x:i8,k:i8) req k == 2 && x == 100 ens x*{factor} > 0 {{}}"),
            "E_CONTRACT_UNDECIDABLE",
        );
        rejects(
            &format!(
                "const K:i8 = 2; fn f(x:i8,k:i8) -> i8 req k == 2 && x == 100 {{ ret x*{factor} }}"
            ),
            "E_INT_OVERFLOW",
        );
    }
}

#[test]
fn signed_array_contract_factors_use_the_element_type() {
    ok("fn f(a:[i32;1],k:i32) req k == 1 ens a[0]*k == a[0] {}");
    rejects(
        "fn f(a:[i32;1],k:i32) req k == 1 ens a[0]*k == 0 {}",
        "E_POSTCOND_FAIL",
    );
    rejects(
        "fn f(a:[i8;1]) ens (a[0]*2) / 2 == a[0] {}",
        "E_CONTRACT_UNDECIDABLE",
    );
}

#[test]
fn a_contract_only_product_that_may_not_fit_stays_undecidable_without_overflow_reports() {
    let unbounded = "fn f(a: i64, b: i64) -> i64 ens ret <= a * b { ret 0 }";
    assert_eq!(codes(unbounded), ["E_CONTRACT_UNDECIDABLE"]);
    let narrow = "fn f(a: i32, b: i32) -> i64 req a >= 0 && a <= 100000 && b >= 0 && b <= 100000 ens ret <= a * b { ret 0 }";
    assert_eq!(codes(narrow), ["E_CONTRACT_UNDECIDABLE"]);
    ok("fn f(a: i32, b: i32) -> i64 req a >= 0 && a <= 1000 && b >= 0 && b <= 1000 ens ret <= a * b { ret 0 }");
}

#[test]
fn a_product_first_seen_in_a_precondition_is_the_one_the_body_returns() {
    let src = |lo: &str| {
        format!(
            "fn f(x: i64, y: i64) -> i64 req x >= -10 && x <= 10 && y >= -10 && y <= 10 req x * y >= {lo}
             ens ret >= 0 {{ ret x * y }}"
        )
    };
    ok(&src("0"));
    rejects(&src("-1"), "E_POSTCOND_FAIL");
}

#[test]
fn nested_contract_products_materialise_inside_out() {
    let src = |bound: &str| {
        format!(
            "fn f(a: i64, b: i64, c: i64) -> i64 req a >= 0 && a <= 100 && b >= 0 && b <= 100 && c >= 0 && c <= 100
             ens a * b * c <= {bound} && ret == 0 {{ ret 0 }}"
        )
    };
    ok(&src("1000000"));
    rejects(&src("999999"), "E_POSTCOND_FAIL");
}

#[test]
fn call_site_preconditions_translate_products() {
    let src = |bound: &str| {
        format!(
            "fn need(w: i64, h: i64) req w >= 0 && w <= 100 && h >= 0 && h <= 100 req w * h <= 100 {{}}
             fn f(w: i64, h: i64) req w >= 0 && w <= {bound} && h >= 0 && h <= 10 {{ need(w, h) }}"
        )
    };
    ok(&src("10"));
    rejects(&src("11"), "E_PRECOND_FAIL");
}

#[test]
fn call_postconditions_with_products_are_assumed_over_the_arguments() {
    let src = |ens: &str| {
        format!(
            "fn area(w: i64, h: i64) -> i64 req w >= 0 && w <= 100 && h >= 0 && h <= 100 ens ret == w * h {{ ret w * h }}
             fn f(a: i64) -> i64 req a >= 0 && a <= 100 ens {ens} {{ ret area(a, a) }}"
        )
    };
    ok(&src("ret == a * a"));
    ok(&src("ret >= 0"));
    rejects(&src("ret > 0"), "E_POSTCOND_FAIL");
}

#[test]
fn loop_invariants_translate_products() {
    let src = |inv: &str| {
        format!(
            "fn f(n: i64, w: i64) req n >= 0 && n <= 100 && w >= 0 && w <= 100 {{
                 let i = 0;
                 while i < n inv i >= 0 && i <= n inv {inv} dec n - i {{ i = i + 1; }}
             }}"
        )
    };
    ok(&src("i * w <= n * w"));
    rejects(&src("i * w < n * w"), "E_LOOP_INV_PRESERVE");
}

#[test]
fn xor_cancels_through_nested_and_aliased_operands() {
    let f = |ens: &str, body: &str| {
        format!("fn f(a: i64, b: i64, c: i64) -> i64 ens ret == ({ens}) {{ {body} }}")
    };
    ok(&f("b", "ret (a ^ b) ^ a"));
    ok(&f("a", "ret (a ^ b) ^ b"));
    ok(&f("b", "ret a ^ (a ^ b)"));
    ok(&f("b", "ret a ^ (b ^ a)"));
    ok(&f("c", "ret ((a ^ b) ^ c) ^ (b ^ a)"));
    ok(&f("b", "let t = a ^ b; ret t ^ a"));
    ok(&f("(a ^ b) ^ c", "ret a ^ (b ^ c)"));
    ok(&f("(c ^ a) ^ b", "let t = b ^ c; ret a ^ t"));
    rejects(&f("a", "ret (a ^ b) ^ a"), "E_POSTCOND_FAIL");
    rejects(&f("0", "ret a ^ b"), "E_POSTCOND_FAIL");
    rejects(&f("(a ^ b) ^ b", "ret a ^ (b ^ c)"), "E_POSTCOND_FAIL");
}

#[test]
fn xor_folds_constant_leaves() {
    ok("fn f(a: i64) -> i64 ens ret == a { ret (a ^ 5) ^ 5 }");
    ok("fn f(a: i64) -> i64 ens ret == (a ^ 6) { ret (a ^ 5) ^ 3 }");
    rejects(
        "fn f(a: i64) -> i64 ens ret == (a ^ 7) { ret (a ^ 5) ^ 3 }",
        "E_POSTCOND_FAIL",
    );
    rejects(
        "fn f(a: i64) -> i64 ens ret == a { ret a ^ 1 }",
        "E_POSTCOND_FAIL",
    );
}

#[test]
fn identity_and_annihilator_operands_reduce() {
    for (ens, body) in [
        ("0", "a ^ a"),
        ("a", "a ^ 0"),
        ("a", "a & a"),
        ("a", "a | a"),
        ("a", "a | 0"),
        ("a", "a & -1"),
        ("-1", "a | -1"),
        ("0", "a & 0"),
        ("a", "a & (a | b)"),
        ("a", "a | (b & a)"),
    ] {
        ok(&format!(
            "fn f(a: i64, b: i64) -> i64 ens ret == {ens} {{ ret {body} }}"
        ));
    }
}

#[test]
fn near_identities_do_not_reduce() {
    for body in [
        "a & b",
        "a | b",
        "a & 1",
        "a | 1",
        "a & (b | c)",
        "a | (b & c)",
        "a & (a ^ b)",
    ] {
        rejects(
            &format!("fn f(a: i64, b: i64, c: i64) -> i64 ens ret == a {{ ret {body} }}"),
            "E_POSTCOND_FAIL",
        );
    }
}

#[test]
fn identities_hold_at_other_widths() {
    for ty in ["i8", "i16", "i32", "u16", "u32", "u64", "usize", "u8"] {
        ok(&format!(
            "fn f(a: {ty}, b: {ty}) -> {ty} ens ret == b {{ ret (a ^ b) ^ a }}"
        ));
        rejects(
            &format!("fn f(a: {ty}, b: {ty}) -> {ty} ens ret == a {{ ret (a ^ b) ^ a }}"),
            "E_POSTCOND_FAIL",
        );
    }
    ok("fn f(a: u32) -> u32 ens ret == a { ret a & 4294967295 }");
    ok("fn f(a: u32) -> u32 ens ret == 4294967295 { ret a | 4294967295 }");
}

#[test]
fn low_masks_that_cover_the_type_are_identities() {
    ok("fn f(a: u8) -> u8 ens ret == a { ret a & 255 }");
    rejects(
        "fn f(a: u8) -> u8 ens ret == a { ret a & 127 }",
        "E_POSTCOND_FAIL",
    );
    ok("fn f(a: i64) -> i64 req a >= 0 && a <= 7 ens ret == a { ret a & 7 }");
    rejects(
        "fn f(a: i64) -> i64 req a >= 0 && a <= 8 ens ret == a { ret a & 7 }",
        "E_POSTCOND_FAIL",
    );
    rejects(
        "fn f(a: i64) -> i64 req a >= -1 && a <= 7 ens ret == a { ret a & 7 }",
        "E_POSTCOND_FAIL",
    );
}

#[test]
fn a_nonnegative_mask_bounds_the_result_for_any_other_operand() {
    for body in ["x & mask", "mask & x"] {
        ok(&format!(
            "fn f(x: i64, mask: i64) -> i64 req mask >= 0 ens ret >= 0 && ret <= mask {{ ret {body} }}"
        ));
        rejects(
            &format!("fn f(x: i64, mask: i64) -> i64 ens ret <= mask {{ ret {body} }}"),
            "E_POSTCOND_FAIL",
        );
        rejects(
            &format!("fn f(x: i64, mask: i64) -> i64 req mask >= 0 ens ret <= x {{ ret {body} }}"),
            "E_POSTCOND_FAIL",
        );
    }
}

#[test]
fn constant_shifts_preserve_the_typed_left_operand() {
    for width in [8, 16, 32, 64] {
        for (prefix, value, expected) in [("i", -9, -5), ("u", 255, 127)] {
            let ty = format!("{prefix}{width}");
            ok(&format!(
                "const A: {ty} = {value}; const B: {ty} = A >> 1;
                fn f() -> {ty} ens ret == {expected} {{ ret B }}"
            ));
            rejects(
                &format!("const A: {ty} = {value}; const B: {ty} = A >> {width};"),
                "E_SHIFT_OVERFLOW",
            );
        }
        let x = 1i128 << (width - 2);
        ok(&format!(
            "const A: i{width} = {x}; const B: i{width} = (A << 1) >> 1;
            fn f() -> i{width} ens ret == -{x} {{ ret B }}"
        ));
    }
}

#[test]
fn shifted_byte_constants_feed_typed_wrapping_arithmetic() {
    ok("const C: u8 = 2;
        fn f() -> i64 ens ret == 0 {
            ret (wrapping_add(C >> 1, 65535 as u16) >> 1) as i64;
        }
        fn g() -> i64 ens ret == -16384 {
            ret (wrapping_add(C >> 1, 32767 as i16) >> 1) as i64;
        }");
    rejects(
        "const C: u8 = 2;
        fn g() -> i64 ens ret == 16384 {
            ret (wrapping_add(C >> 1, 32767 as i16) >> 1) as i64;
        }",
        "E_POSTCOND_FAIL",
    );
}

#[test]
fn right_shift_preserves_sign_and_obeys_the_operand_width() {
    for width in [8, 16, 32, 64] {
        let k = width - 1;
        let min = -(1i128 << (width - 2));
        let max = (1i128 << (width - 2)) - 1;
        ok(&format!(
            "fn f(x: i{width}) -> i{width} ens ret >= {min} && ret <= {max} {{ ret x >> 1 }}"
        ));
        ok(&format!(
            "fn f(x: i{width}) -> i{width} req x < 0 ens ret == -1 {{ ret x >> {k} }}"
        ));
        ok(&format!("fn f(x: i{width}, k: i64) -> i{width} req x < 0 && k >= 0 && k < {width} ens ret < 0 && ret >= x {{ ret x >> k }}"));
        ok(&format!(
            "fn f(x: u{width}) -> u{width} ens ret <= 1 {{ ret x >> {k} }}"
        ));
        for sign in ["i", "u"] {
            rejects(
                &format!("fn f(x: {sign}{width}) -> {sign}{width} {{ ret x >> {width} }}"),
                "E_SHIFT_OVERFLOW",
            );
        }
        for (x, expected) in [(-8, -4), (-1, -1), (-9, -5)] {
            ok(&format!(
                "fn f(x: i{width}) -> i{width} req x == {x} ens ret == {expected} {{ ret x >> 1 }}"
            ));
            ok(&format!("const A: i{width} = {x} >> 1; fn f() -> i{width} ens ret == {expected} {{ ret A }}"));
        }
    }
}

#[test]
fn a_right_shift_of_a_nonnegative_value_is_a_quotient() {
    ok("fn f(x: i64) -> i64 req x >= 0 ens ret == x / 8 { ret x >> 3 }");
    ok("fn f(x: i64) -> i64 req x >= 0 ens ret == x { ret x >> 0 }");
    ok("fn need(a: i64, b: i64) req a == b {} fn f(x: i64) req x >= 0 { need(x >> 3, x / 8) }");
    ok("fn f(x: u32) -> u32 ens ret == x / 16 { ret x >> 4 }");
    rejects(
        "fn f(x: i64) -> i64 ens ret == x / 8 { ret x >> 3 }",
        "E_POSTCOND_FAIL",
    );
    rejects(
        "fn f(x: i8) -> i8 ens ret == x / 2 { ret x >> 1 }",
        "E_POSTCOND_FAIL",
    );
    rejects(
        "fn f(x: i64) -> i64 req x >= 0 ens ret == x / 4 { ret x >> 3 }",
        "E_POSTCOND_FAIL",
    );
    rejects(
        "fn f(x: i64) -> i64 req x >= 0 ens ret >= x { ret x >> 1 }",
        "E_POSTCOND_FAIL",
    );
    rejects(
        "fn need(a: i64, b: i64) req a == b {} fn f(x: i64) { need(x >> 3, x / 8) }",
        "E_PRECOND_FAIL",
    );
}

#[test]
fn contract_division_and_remainder_agree_with_the_body() {
    ok("fn f(x: i64) -> i64 ens ret == x / 8 { ret x / 8 }");
    ok("fn f(x: i64) -> i64 ens ret == x % 8 { ret x % 8 }");
    ok("fn f(x: i64) -> i64 req x >= 0 ens ret >= 0 && ret < 10 && x % 10 == ret { ret x % 10 }");
    rejects(
        "fn f(x: i64) -> i64 ens ret == x / 8 { ret x / 4 }",
        "E_POSTCOND_FAIL",
    );
    rejects(
        "fn f(x: i64) -> i64 ens x % 8 >= 0 && ret == 0 { ret 0 }",
        "E_POSTCOND_FAIL",
    );
    rejects(
        "fn f(x: i64) -> i64 ens ret == x / 0 { ret 0 }",
        "E_CONTRACT_UNDECIDABLE",
    );
    rejects(
        "fn f(x: i64) -> i64 ens ret == x / -1 { ret 0 }",
        "E_CONTRACT_UNDECIDABLE",
    );
}

#[test]
fn signed_remainder_bounds_follow_the_dividend() {
    for d in ["2", "-2"] {
        let q = format!("(x % {d} + 1) / 2");
        ok(&format!(
            "fn f(x:i64) req x >= 0 ens {q} >= 0 && {q} <= 1 {{}}"
        ));
        ok(&format!(
            "fn f(x:i64) req x <= 0 ens x % {d} <= 0 && x % {d} >= -1 {{}}"
        ));
        rejects(
            &format!("fn f(x:i64) req x == -3 ens x % {d} >= 0 {{}}"),
            "E_POSTCOND_FAIL",
        );
    }
    rejects("fn f(x:i64) ens x % -1 == 0 {}", "E_CONTRACT_UNDECIDABLE");
}

#[test]
fn signed_division_can_recheck_a_symbolic_operand_range() {
    if !std::process::Command::new("z3")
        .arg("--version")
        .output()
        .is_ok_and(|out| out.status.success())
    {
        return;
    }
    let verify = |src: &str, expected: &[&str]| {
        let mut options = ProofOptions::default();
        options.enable_z3();
        let report = Verifier::new(&parse(src))
            .with_options(&options)
            .verify_uncached();
        let found: Vec<_> = report.diagnostics.iter().map(|d| d.code).collect();
        assert_eq!(found, expected, "{src}");
        options.solver_stats().unwrap()
    };
    let src = "fn f(x:i64,d:i64) req x>=0 && d>=-3 && d<=-2 ens (x % d + 1) / 2 >= 0 {}";
    rejects(src, "E_CONTRACT_UNDECIDABLE");
    assert!(verify(src, &[]).unsat > 0);
    assert_eq!(
        verify("fn f(x:i64) req x>=0 ens (x % -2 + 1) / 2 >= 0 {}", &[]),
        SolverStats::default()
    );
    for op in ["/", "%"] {
        let expr = format!("x {op} d == x {op} d");
        verify(
            &format!("fn f(x:i64,d:i64) req x > -100 && (d == 0 || {expr}) ens {expr} {{}}"),
            &["E_CONTRACT_UNDECIDABLE"],
        );
    }
}

#[test]
fn contract_bit_operations_translate() {
    ok("fn f(a: i64) -> i64 ens ret == (a & 255) { ret a & 255 }");
    ok("fn f(a: i64) -> i64 ens ret >= 0 && ret <= 255 && ret == (a & 255) { let m = 255; ret a & m }");
    ok("fn f(a: i64) -> i64 ens (a & 15) <= 15 && ret == 0 { ret 0 }");
    ok("fn f(a: i64) -> i64 ens ret == (a | 3) { ret a | 3 }");
    rejects(
        "fn f(a: i64) -> i64 ens ret == (a & 254) { ret a & 255 }",
        "E_POSTCOND_FAIL",
    );
    rejects(
        "fn f(a: i64) -> i64 ens (a & 15) < 15 && ret == 0 { ret 0 }",
        "E_POSTCOND_FAIL",
    );
    let narrow = "fn f(a: u8) -> i64 ens ((a + 250) & 255) == a + 250 && ret == 0 { ret 0 }";
    rejects(narrow, "E_POSTCOND_FAIL");
}

#[test]
fn a_contract_left_shift_is_exact_only_when_it_fits() {
    ok("fn f(x: i64) -> i64 req x >= 0 && x <= 100 ens ret == x << 3 { ret x * 8 }");
    rejects(
        "fn f(x: i64) -> i64 req x >= 0 ens ret == x << 3 { ret x }",
        "E_CONTRACT_UNDECIDABLE",
    );
    ok("fn f(x: i64) -> i64 ens ret == x << 3 { ret x << 3 }");
    rejects(
        "fn f(x: i64) -> i64 req x >= 0 && x <= 100 ens ret == x << 3 { ret x << 2 }",
        "E_POSTCOND_FAIL",
    );
    rejects(
        "fn f(x: i64) -> i64 ens ret == x << 3 { ret x << 2 }",
        "E_CONTRACT_UNDECIDABLE",
    );
}

#[test]
fn signed_contract_right_shift_rounds_down_instead_of_towards_zero() {
    ok("fn f(x: i64) -> i64 ens ret == x >> 3 { ret x >> 3 }");
    ok("fn f(x: i64) -> i64 req x >= 0 ens ret == x >> 3 { ret x / 8 }");
    rejects(
        "fn f(x: i64) -> i64 ens ret == x >> 3 { ret x / 8 }",
        "E_POSTCOND_FAIL",
    );
}

#[test]
fn xor_does_not_cancel_across_a_reassignment() {
    rejects(
        "fn f(a: i64, b: i64) -> i64 ens ret == b { let t = a ^ b; a = wrapping_add(a, 1); ret t ^ a }",
        "E_POSTCOND_FAIL",
    );
    rejects(
        "fn f(a: i64, b: i64) -> i64 ens ret == b {
             let v = a; let t = v ^ b; let i = 0;
             while i < 3 inv i >= 0 && i <= 3 dec 3 - i { v = wrapping_add(v, 1); i = i + 1; }
             ret t ^ v
         }",
        "E_POSTCOND_FAIL",
    );
    rejects(
        "fn f(a: i64, b: i64, c: bool) -> i64 ens ret == b { let v = a; let t = v ^ b; if c { v = b; } ret t ^ v }",
        "E_POSTCOND_FAIL",
    );
}

#[test]
fn shift_amounts_are_still_checked_after_simplification() {
    rejects(
        "fn f(a: i64) -> i64 { ret (a ^ a) >> 64 }",
        "E_SHIFT_OVERFLOW",
    );
    rejects(
        "fn f(a: i64, k: i64) -> i64 { ret a >> (k ^ 0) }",
        "E_SHIFT_OVERFLOW",
    );
    ok("fn f(a: i64, k: i64) -> i64 req k >= 0 && k < 64 ens ret == a >> k { ret a >> (k ^ 0) }");
}

const PICK: &str = "fn pick() -> i64 ens ret >= 0 && ret <= 3 { ret 3 }\n";

fn product_invariant_loop(body: &str) -> String {
    format!(
        "{PICK}fn f() {{
             let i = pick(); let k = pick(); let p = i * k; let c = 0;
             while c < 3 inv c >= 0 && c <= 3 inv i >= 0 && i <= 3 inv k >= 0 && k <= 3 inv i * k <= 0 || c == 0 dec 3 - c {{
                 {body}
             }}
         }}"
    )
}

#[test]
fn a_product_invariant_is_checked_after_the_body_changes_a_factor() {
    assert_eq!(
        codes(&product_invariant_loop("i = pick(); c = c + 1;")),
        ["E_LOOP_INV_PRESERVE"]
    );
    assert_eq!(
        codes(&product_invariant_loop("c = c + 1; i = pick(); break;")),
        ["E_LOOP_INV_BREAK"]
    );
}

#[test]
fn an_invariant_that_stops_translating_inside_the_loop_is_reported_not_assumed() {
    let src = |exit: &str| {
        format!(
            "fn wild() -> i64 {{ let n=5; ret n; }}
             fn f() {{
                 let i = wild(); let s = i << 1; let c = 0;
                 while c < 3 inv c >= 0 && c <= 3 inv (i << 1) == s || c == 0 dec 3 - c {{ i = wild(); c = c + 1; {exit} }}
             }}"
        )
    };
    assert_eq!(codes(&src("")), ["E_CONTRACT_UNDECIDABLE"]);
    assert_eq!(codes(&src("break;")), ["E_CONTRACT_UNDECIDABLE"]);
}

#[test]
fn a_signed_right_shift_measure_must_strictly_decrease() {
    let src = "fn wild() -> i64 { ret 5 }
               fn f() { let n = wild(); while (n >> 1) > 0 dec n >> 1 { n = wild(); } }";
    assert_eq!(codes(src), ["E_LOOP_NO_PROGRESS"]);
}

#[test]
fn a_product_termination_measure_must_strictly_decrease() {
    let src = |k: &str| {
        format!(
            "fn f(n: i64, k: i64) req n >= 0 && n <= 100 && k >= {k} && k <= 10 {{
                 let i = 0;
                 while i < n inv i >= 0 && i <= n dec n * k - i * k {{ i = i + 1; }}
             }}"
        )
    };
    ok(&src("1"));
    rejects(&src("0"), "E_LOOP_NO_PROGRESS");
    rejects(
        "fn f(n: i64, k: i64) req n >= 1 && n <= 10 && k >= 0 && k <= 10 {
             let i = 0;
             while n - i * k > 0 inv i >= 0 && i <= 5 dec n - i * k { i = min(i, 5); }
         }",
        "E_LOOP_NO_PROGRESS",
    );
}

#[test]
fn refinements_translate_products_and_bit_operations() {
    ok("fn f(a: i64) -> i64 { v >= 0 } req a >= -100 && a <= 100 { ret a * a }");
    rejects(
        "fn f(a: i64) -> i64 { v > 0 } req a >= -100 && a <= 100 { ret a * a }",
        "E_POSTCOND_FAIL",
    );
    ok("fn need(x: i64 { v >= 0 && v <= 15 }) {} fn f(a: i64) { need(a & 15) }");
    rejects(
        "fn need(x: i64 { v >= 0 && v <= 14 }) {} fn f(a: i64) { need(a & 15) }",
        "E_PRECOND_FAIL",
    );
    ok("fn f(a: i64) req a >= 0 && a <= 10 { let p: i64 { v == a * a } = a * a; }");
    rejects(
        "fn f(a: i64) req a >= 0 && a <= 10 { let p: i64 { v == a * a } = a * 2; }",
        "E_REFINEMENT_FAIL",
    );
}

#[test]
fn interface_postconditions_translate_products() {
    let src = |ens: &str| {
        format!(
            "pub iface Sq {{ fn sq(view self) -> i64 req self >= -100 && self <= 100 ens {ens}; }}
             impl Sq for i64 {{
                 fn sq(view self) -> i64 req self >= -100 && self <= 100 ens ret == self * self {{ ret self * self }}
             }}"
        )
    };
    ok(&src("ret >= 0"));
    rejects(&src("ret > 0"), "E_IFACE_LISKOV_ENS");
}

#[test]
fn a_reused_product_still_gets_its_own_overflow_check() {
    let src = "fn f(a: i32, b: i32) -> i32 req a >= 0 && a <= 100000 && b >= 0 && b <= 100000 {
                   let p: i64 = (a as i64) * (b as i64);
                   ret a * b
               }";
    assert_eq!(codes(src), ["E_INT_OVERFLOW"]);
}

#[test]
fn repeating_an_operation_names_the_same_value() {
    ok("fn f(a: i64, b: i64) -> i64 ens ret == (a & b) { let p = a & b; let q = a & b; ret q }");
    ok("fn need(a: i64, b: i64) req a == b {} fn f(x: i64, y: i64) req x >= -9 && x <= 9 && y >= -9 && y <= 9 { need(x * y, y * x) }");
    ok("fn need(a: i64, b: i64) req a <= b {}
        fn f(x: i64, m: i64) { let t = x & m; if m >= 0 { let u = x & m; need(u, m); } }");
    rejects(
        "fn need(a: i64, b: i64) req a == b {} fn f(a: i64, b: i64) { need(a & b, a | b) }",
        "E_PRECOND_FAIL",
    );
}

#[test]
fn facts_from_a_branch_product_do_not_leak_to_the_other_path() {
    rejects(
        "fn f(x: i64, y: i64, c: bool) -> i64 req x >= -10 && x <= 10 && y >= -10 && y <= 10 ens ret >= 0 {
             if c { let p = x * y; if p < 0 { ret 0; } }
             ret x * y
         }",
        "E_POSTCOND_FAIL",
    );
}

#[test]
fn xor_does_not_cancel_across_mutation_through_inout_fields_or_arrays() {
    for src in [
        "fn bump(inout a: i64) { a = 7; } fn f(a: i64, b: i64) -> i64 ens ret == b { let t = a ^ b; bump(a); ret t ^ a }",
        "struct P { a: i64 }
         fn f(x: i64, b: i64) -> i64 ens ret == b { let p = P { a: x }; let t = p.a ^ b; p.a = b; ret t ^ p.a }",
        "fn f(b: i64) -> i64 ens ret == b { let xs: [i64; 2] = [5, 6]; let t = xs[0] ^ b; xs[0] = 1; ret t ^ xs[0] }",
    ] {
        rejects(src, "E_POSTCOND_FAIL");
    }
}

#[test]
fn a_truncating_left_shift_is_not_assumed_exact_by_the_caller() {
    rejects(
        "fn g(x: i8) -> i8 ens ret == x << 1 { ret x << 1 }
         fn need(v: i8, w: i8) req v == w {}
         fn f() { let a: i8 = 100; need(g(a), 100) }",
        "E_PRECOND_FAIL",
    );
}

#[test]
fn product_lemmas_do_not_make_a_satisfiable_precondition_contradictory() {
    ok("fn f(x: i64) -> i64 req x >= -10 && x <= 10 req x * x == 4 ens ret == 0 { ret 0 }");
    rejects(
        "fn f(x: i64) -> i64 req x >= -10 && x <= 10 req x * x < 0 ens ret == 1 { ret 0 }",
        "E_REQ_UNSAT",
    );
}

#[test]
fn named_constants_and_unsigned_quotients_translate() {
    ok("const MASK: i64 = 255; fn f(x: i64) -> i64 ens ret >= 0 && ret <= MASK { ret x & MASK }");
    rejects(
        "const MASK: i64 = 255; fn f(x: i64) -> i64 ens ret < MASK { ret x & MASK }",
        "E_POSTCOND_FAIL",
    );
    ok("fn f(x: u64) -> u64 ens ret == x / 2 { ret x >> 1 }");
    rejects(
        "fn f(x: u64) -> u64 ens ret == x / 2 { ret x >> 2 }",
        "E_POSTCOND_FAIL",
    );
}

const SIGNED: std::ops::RangeInclusive<i128> = -128..=127;
const UNSIGNED: std::ops::RangeInclusive<i128> = 0..=255;

fn holds(formula: &Formula) -> bool {
    match formula {
        Formula::True => true,
        Formula::False => false,
        Formula::Le(e) => {
            assert!(e.coeffs.is_empty(), "open formula {:?}", e);
            e.constant <= 0
        }
        Formula::And(parts) => parts.iter().all(holds),
        Formula::Or(parts) => parts.iter().any(holds),
        Formula::Not(inner) => !holds(inner),
        Formula::Unknown(reason) => panic!("unknown formula: {reason}"),
    }
}

fn lit(value: i128) -> LinExpr {
    LinExpr::constant(value)
}

fn at_width(signed: bool, value: i128) -> i128 {
    if signed {
        i128::from(value as i8)
    } else {
        i128::from(value as u8)
    }
}

fn truth(op: BinOp, a: i128, b: i128) -> i128 {
    match op {
        BinOp::BitAnd => a & b,
        BinOp::BitOr => a | b,
        BinOp::BitXor => a ^ b,
        _ => unreachable!(),
    }
}

#[test]
fn every_identity_rewrite_matches_eight_bit_arithmetic() {
    for (signed, ty, range) in [(true, Type::I8, SIGNED), (false, Type::U8, UNSIGNED)] {
        let ones = all_ones(&ty);
        assert_eq!(ones, at_width(signed, -1));
        let mut applied = 0usize;
        for a in range.clone() {
            for b in range.clone() {
                for op in [BinOp::BitAnd, BinOp::BitOr] {
                    let expected = at_width(signed, truth(op, a, b));
                    for (left, right) in [
                        (None, None),
                        (Some(a), None),
                        (None, Some(b)),
                        (Some(a), Some(b)),
                    ] {
                        let Some(rewrite) = bit_identity(op, a == b, left, right, ones) else {
                            continue;
                        };
                        let claimed = match rewrite {
                            BitRewrite::Left => a,
                            BitRewrite::Right => b,
                            BitRewrite::Constant(c) => c,
                        };
                        assert_eq!(claimed, expected, "{op:?} {a} {b} {left:?} {right:?}");
                        applied += 1;
                    }
                }
                if is_low_mask(b) && a >= 0 && a <= b {
                    assert_eq!(at_width(signed, a & b), a, "mask {b} value {a}");
                }
            }
        }
        assert!(applied > 2000, "{applied}");
    }
    assert_eq!(
        (0..=255).filter(|m| is_low_mask(*m)).collect::<Vec<_>>(),
        [0, 1, 3, 7, 15, 31, 63, 127, 255]
    );
    assert!(!is_low_mask(-1));
}

#[test]
fn xor_cancellation_preserves_the_value_for_every_eight_bit_pair() {
    let (x, y) = (LinExpr::var("x"), LinExpr::var("y"));
    let patterns = [
        vec![x.clone(), y.clone(), x.clone()],
        vec![x.clone(), x.clone()],
        vec![x.clone(), y.clone(), y.clone(), x.clone(), y.clone()],
        vec![x.clone(), lit(5), y.clone(), lit(3), x.clone()],
        vec![lit(-1), x.clone(), lit(-1)],
        vec![y.clone(), x.clone()],
    ];
    for leaves in patterns {
        let (kept, constant) = cancel_xor(leaves.clone());
        assert!(kept.windows(2).all(|w| w[0] != w[1]), "{kept:?}");
        for range in [SIGNED, UNSIGNED] {
            for a in range.clone() {
                for b in range.clone() {
                    let value = |leaf: &LinExpr| match leaf.as_const() {
                        Some(c) => c,
                        None if *leaf == x => a,
                        None => b,
                    };
                    let expected = leaves.iter().fold(0, |acc, leaf| acc ^ value(leaf));
                    let got = kept.iter().fold(constant, |acc, leaf| acc ^ value(leaf));
                    assert_eq!(got, expected, "{leaves:?} a={a} b={b}");
                }
            }
        }
    }
}

#[test]
fn every_bit_bound_holds_for_every_eight_bit_pair() {
    for (signed, range) in [(true, SIGNED), (false, UNSIGNED)] {
        for a in range.clone() {
            for b in range.clone() {
                for op in [BinOp::BitAnd, BinOp::BitOr, BinOp::BitXor] {
                    let t = at_width(signed, truth(op, a, b));
                    let (la, lb) = (lit(a), lit(b));
                    let found = bit_bounds(op, &lit(t), (Some(&la), a >= 0), (Some(&lb), b >= 0));
                    let expected = if op == BinOp::BitAnd {
                        a >= 0 || b >= 0
                    } else {
                        a >= 0 && b >= 0
                    };
                    assert_eq!(found.is_some(), expected, "{op:?} {a} {b}");
                    if let Some(bounds) = found {
                        assert!(t >= 0, "{op:?} {a} {b} -> {t}");
                        assert!(
                            bounds.iter().all(holds),
                            "{op:?} {a} {b} -> {t}: {bounds:?}"
                        );
                    }
                }
            }
        }
    }
}

#[test]
fn every_shift_bound_holds_for_every_signed_and_unsigned_eight_bit_value() {
    for x in -128i128..=255 {
        for k in 0..8u32 {
            let t = x.div_euclid(1 << k);
            let bounds = shr_bounds(&lit(t), &lit(x), Some(k));
            assert_eq!(bounds.len(), 2);
            assert!(bounds.iter().all(holds), "{x} >> {k}");
            let off = shr_bounds(&lit(t + 1), &lit(x), Some(k));
            assert!(!off.iter().all(holds), "{x} >> {k} admits {}", t + 1);
        }
    }
}

#[test]
fn every_product_fact_holds_for_every_eight_bit_pair() {
    let signs = |v: i128| {
        let mut out = vec![None];
        if v >= 0 {
            out.push(Some(Sign {
                direction: 1,
                strict: false,
            }));
        }
        if v >= 1 {
            out.push(Some(Sign {
                direction: 1,
                strict: true,
            }));
        }
        if v <= 0 {
            out.push(Some(Sign {
                direction: -1,
                strict: false,
            }));
        }
        if v <= -1 {
            out.push(Some(Sign {
                direction: -1,
                strict: true,
            }));
        }
        out
    };
    for a in SIGNED {
        for b in SIGNED {
            let t = a * b;
            for sa in signs(a) {
                for sb in signs(b) {
                    let found = product_facts(&lit(t), (&lit(a), sa), (&lit(b), sb));
                    assert!(!found.nonneg || t >= 0, "{a}*{b} {sa:?} {sb:?}");
                    assert!(
                        found.facts.iter().all(holds),
                        "{a}*{b} {sa:?} {sb:?}: {:?}",
                        found.facts
                    );
                }
            }
        }
    }
}
