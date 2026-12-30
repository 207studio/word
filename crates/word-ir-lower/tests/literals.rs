use word_ast::ast::Program;
use word_ir::{format_module, verify_module};
use word_ir_interp::{interpret_entry, InterpVal};
use word_ir_lower::{compile_to_ir, lower_program, LowerOptions};
use word_parse::lexer::tokenize;
use word_parse::parser::Parser;

const LIT1_VECTORS: &[(&str, &str, i64)] = &[
    ("i8", "(2 << 7) % 3", 1),
    ("i8", "(1 << 10) >> 4", 64),
    ("i8", "(1000 / 10) - 200", -100),
    ("i8", "-(64 * 4) / 2", -128),
    ("i8", "min(2 << 7, 1)", 1),
    ("i8", "max(0 - 300, 0 - 7)", -7),
    ("i8", "sat_sub(300, 200)", 100),
    ("i8", "wrapping_add(200, 0 - 100)", 100),
    ("i8", "wrapping_sub(500, 400)", 100),
    ("i8", "wrapping_mul(1 << 8, 0)", 0),
    ("u8", "(1 << 9) % 7", 1),
    ("u8", "65535 >> 8", 255),
    ("u8", "(0 - 510) / (0 - 2)", 255),
    ("u8", "-(0 - 9)", 9),
    ("u8", "max(0 - 4, 1)", 1),
    ("u8", "min(1 << 8, 200)", 200),
    ("u8", "sat_sub(0, 5)", 0),
    ("u8", "wrapping_add(300, 0 - 50)", 250),
    ("u8", "wrapping_sub(0 - 1, 0 - 3)", 2),
    ("u8", "wrapping_mul(0 - 5, 0 - 5)", 25),
    ("i16", "(1 << 16) % 7", 2),
    ("i16", "(1 << 20) >> 6", 16384),
    ("i16", "-(1 << 16) / 2", -32768),
    ("i16", "max(0 - 70000, 0 - 5)", -5),
    ("i16", "sat_sub(70000, 60000)", 10000),
    ("i16", "wrapping_sub(65536, 65537)", -1),
    ("u16", "(65536 << 0) % 3", 1),
    ("u16", "(1 << 20) / 32", 32768),
    ("u16", "min(1 << 16, 65535)", 65535),
    ("u16", "max(0 - 1, 0)", 0),
    ("u16", "wrapping_mul(0 - 256, 0 - 4)", 1024),
    ("i32", "(1 << 32) % 7", 4),
    ("i32", "(1 << 40) >> 20", 1048576),
    ("i32", "-(1 << 32) / 2", -2147483648),
    ("i32", "min(1 << 33, 7)", 7),
    ("i32", "wrapping_add(1 << 32, 0 - 4294967290)", 6),
    ("u32", "(1 << 33) / 4", 2147483648),
    ("u32", "(0 - 7) % 4 + 3", 0),
    ("u32", "max(0 - 4, 1)", 1),
    ("u32", "sat_sub(1 << 33, 1 << 32) - 1", 4294967295),
    ("u64", "max(0 - 4, 1)", 1),
    ("u64", "(0 - 9) / (0 - 2)", 4),
    ("u64", "(0 - 7) % 4 + 3", 0),
    ("u64", "-(0 - 12)", 12),
    ("u64", "sat_sub(0, 5)", 0),
    ("u64", "min(0 - 1, 3) + 1", 0),
    ("u64", "wrapping_sub(0 - 1, 0 - 2)", 1),
    ("i64", "(2 << 7) % 3", 1),
    ("i64", "(0 - 8) >> 62", -1),
    ("i64", "(0 - 7) % 4", -3),
    ("i64", "max(0 - 4, 0 - 9)", -4),
    ("i64", "sat_sub(3, 5)", 0),
    (
        "i64",
        "wrapping_add(9223372036854775807, 1) + 1",
        -9223372036854775807,
    ),
];

fn parse(src: &str) -> Program {
    Parser::new(tokenize(src).unwrap_or_else(|e| panic!("tokenize: {e:?}\n{src}")))
        .parse_program()
        .unwrap_or_else(|e| panic!("parse: {e:?}\n{src}"))
}

fn run(src: &str) -> i64 {
    let program = parse(src);
    let plain = lower_program(&program, LowerOptions::default())
        .unwrap_or_else(|e| panic!("lower: {e}\n{src}"));
    verify_module(&plain).unwrap_or_else(|e| panic!("verify: {e:?}\n{}", format_module(&plain)));
    let optimized = compile_to_ir(&program, LowerOptions::default())
        .unwrap_or_else(|e| panic!("compile: {e}\n{src}"));
    let [before, after] = [&plain, &optimized].map(|m| {
        interpret_entry(m)
            .unwrap_or_else(|e| panic!("interp: {e}\n{src}\n{}", format_module(m)))
            .ret
    });
    assert_eq!(before, after, "{src}");
    match after {
        InterpVal::Scalar(v) => v,
        other => panic!("non-scalar result {other:?}\n{src}"),
    }
}

fn main_i64(body: &str) -> i64 {
    run(&format!("fn main() -> i64 {{ {body} }}"))
}

fn lower_err(src: &str) -> String {
    match lower_program(&parse(src), LowerOptions::default()) {
        Ok(m) => panic!("expected lowering to fail:\n{}", format_module(&m)),
        Err(e) => e,
    }
}

fn check_vectors(position: &str, program: impl Fn(&str, &str) -> String) {
    for (ty, source, expected) in LIT1_VECTORS {
        assert_eq!(
            run(&program(ty, source)),
            *expected,
            "{position}: {ty} = {source}"
        );
    }
}

#[test]
fn literal_vectors_in_let_position() {
    check_vectors("let", |ty, e| {
        format!("fn main() -> i64 {{ let v: {ty} = {e}; ret v as i64; }}")
    });
}

#[test]
fn literal_vectors_in_argument_position() {
    check_vectors("argument", |ty, e| {
        format!("fn f(v: {ty}) -> i64 {{ ret v as i64; }} fn main() -> i64 {{ ret f({e}); }}")
    });
}

#[test]
fn literal_vectors_in_struct_field_position() {
    check_vectors("field", |ty, e| {
        format!(
            "struct S {{ a: {ty}, v: {ty} }} \
             fn main() -> i64 {{ let s = S {{ a: 0, v: {e} }}; ret s.v as i64; }}"
        )
    });
}

#[test]
fn literal_vectors_in_return_position() {
    check_vectors("ret", |ty, e| {
        format!("fn f() -> {ty} {{ ret {e}; }} fn main() -> i64 {{ ret f() as i64; }}")
    });
}

#[test]
fn literal_vectors_in_unlisted_positions() {
    check_vectors("assignment", |ty, e| {
        format!("fn main() -> i64 {{ let v: {ty} = 0; v = {e}; ret v as i64; }}")
    });
    check_vectors("array element", |ty, e| {
        format!("fn main() -> i64 {{ let a: [{ty}; 2] = [0, {e}]; ret a[1] as i64; }}")
    });
    check_vectors("array repeat", |ty, e| {
        format!("fn main() -> i64 {{ let a: [{ty}; 9] = [{e}; 9]; ret a[8] as i64; }}")
    });
    check_vectors("enum payload", |ty, e| {
        format!(
            "enum E {{ None, Some({ty}) }} fn main() -> i64 {{ \
             let e: E = E::Some({e}); match e {{ E::Some(v) => {{ ret v as i64; }} _ => {{ ret 99; }} }} }}"
        )
    });
    check_vectors("field assignment", |ty, e| {
        format!(
            "struct S {{ a: {ty}, v: {ty} }} \
             fn main() -> i64 {{ let s = S {{ a: 0, v: 0 }}; s.v = {e}; ret s.v as i64; }}"
        )
    });
}

#[test]
fn literal_operand_is_finished_before_it_meets_a_typed_operand() {
    for (ty, op, expected) in [
        ("i8", "x + (2 << 7) % 3", 11),
        ("i8", "(2 << 7) % 3 + x", 11),
        ("u64", "x + (0 - 9) / (0 - 3)", 13),
        ("u16", "x * ((65536 << 0) % 3)", 10),
        ("i8", "min(x, (1 << 10) / 100)", 10),
        ("u64", "max((0 - 40) / (0 - 2), x)", 20),
        ("i8", "wrapping_mul(x, (1 << 9) % 5)", 20),
        ("i32", "x << (256 % 9)", 160),
    ] {
        assert_eq!(
            main_i64(&format!("let x: {ty} = 10; let r = {op}; ret r as i64;")),
            expected,
            "{ty}: {op}"
        );
    }
    assert_eq!(
        main_i64("let x: i8 = 1; if x == (2 << 7) % 3 { ret 1; } ret 0;"),
        1
    );
}

#[test]
fn u8_operands_meet_literals_in_i64() {
    assert_eq!(main_i64("let x: u8 = 200; ret x + (1 << 9) % 300;"), 412);
    assert_eq!(main_i64("let x: u8 = 44; if x == 300 { ret 1; } ret 0;"), 0);
}

#[test]
fn shifted_byte_constants_and_parameters_keep_the_same_type() {
    assert_eq!(
        run("const C: u8 = 2;
             fn f(x: u8) -> i64 { ret (wrapping_add(x >> 1, 32767 as i16) >> 1) as i64; }
             fn main() -> i64 {
                 let y: u64 = 1;
                 if (C >> 1) != y || f(C) != -16384 { ret 0; }
                 ret (wrapping_add(C >> 1, 32767 as i16) >> 1) as i64;
             }"),
        -16384
    );
}

#[test]
fn literal_patterns_are_not_truncated_to_the_scrutinee() {
    let f = "fn f(b: u8) -> i64 { match b { 300 => { ret 1; } 44 => { ret 2; } _ => { ret 0; } } }";
    assert_eq!(run(&format!("{f} fn main() -> i64 {{ ret f(44); }}")), 2);
}

#[test]
fn typed_shift_amount_does_not_import_the_context_type() {
    assert_eq!(
        main_i64("let n: i64 = 9; let v: i8 = (1 << n) % 5; ret v as i64;"),
        2
    );
}

#[test]
fn literals_known_not_to_fit_fail_closed() {
    for (ty, source) in [
        ("i8", "2 << 7"),
        ("i8", "0 - 129"),
        ("u16", "1 << 16"),
        ("u32", "0 - 1"),
        ("u64", "3 - 4"),
        ("usize", "-1"),
    ] {
        let e = lower_err(&format!(
            "fn main() -> i64 {{ let v: {ty} = {source}; ret 0; }}"
        ));
        assert!(e.contains("does not fit"), "{ty} = {source}: {e}");
    }
    let e = lower_err("fn main() -> i64 { let x: i8 = 1; let y = x + 100 * 2; ret 0; }");
    assert!(e.contains("does not fit"), "{e}");
}

#[test]
fn trapping_literal_still_traps_only_when_evaluated() {
    assert_eq!(main_i64("if 0 == 0 || (1 / 0) == 0 { ret 7; } ret 0;"), 7);
    let m = lower_program(
        &parse("fn main() -> i64 { let v: i8 = 1 / 0; ret 0; }"),
        LowerOptions::default(),
    )
    .expect("lower");
    assert!(interpret_entry(&m).is_err());
}

#[test]
fn f32_literal_expressions_round_once() {
    let step = |v: f64| v as f32;
    for (source, once, stepwise) in [
        (
            "0.1 * 0.1 + 0.2",
            0.1 * 0.1 + 0.2,
            step(0.1) * step(0.1) + step(0.2),
        ),
        (
            "0.1 * 0.2 + 0.7",
            0.1 * 0.2 + 0.7,
            step(0.1) * step(0.2) + step(0.7),
        ),
        ("0.1 / 0.3", 0.1 / 0.3, step(0.1) / step(0.3)),
        ("-(0.1 - 0.3)", -(0.1 - 0.3), -(step(0.1) - step(0.3))),
    ] {
        let once = step(once);
        assert_ne!(once.to_bits(), stepwise.to_bits(), "{source}");
        let exact = f64::from(once);
        for body in [
            format!("let v: f32 = {source}; if v as f64 == {exact:?} {{ ret 1; }} ret 0;"),
            format!("let one: f32 = 1.0; let v = one * ({source}); if v as f64 == {exact:?} {{ ret 1; }} ret 0;"),
        ] {
            assert_eq!(main_i64(&body), 1, "{body}");
        }
    }
}

#[test]
fn byte_wrapping_preserves_width_until_explicit_widening() {
    for (expr, want) in [
        ("a +% b", 4),
        ("a +% 10", 4),
        ("wrapping_add(10, a)", 4),
        ("(3 as u8) -% (10 as u8)", 249),
        ("(20 as u8) *% (20 as u8)", 144),
        ("wrapping_sub(a +% b, b)", 250),
        ("a +% (b as i64)", 260),
        ("a +% 300", 550),
        ("a + b", 260),
    ] {
        let body = format!("let a: u8 = 250; let b: u8 = 10; ret ({expr}) as i64;");
        assert_eq!(main_i64(&body), want, "{expr}");
    }
}

#[test]
fn folded_and_runtime_shifts_discard_the_same_high_bits() {
    let want = 436870397225_i64.wrapping_shl(27);
    for lhs in ["436870397225", "x"] {
        let body = format!("let x: i64 = 436870397225; let a: i64 = -1; ret ({lhs} << 27) & a;");
        assert_eq!(main_i64(&body), want);
    }
}

#[test]
fn signed_byte_and_word_wrapping_boundaries() {
    assert_eq!(main_i64("let x: i8 = 120; ret (x +% 20) as i64;"), -116);
    assert_eq!(main_i64("let x: i8 = -120; ret (x -% 20) as i64;"), 116);
    for ty in ["i64", "u64"] {
        let prefix = format!("let x: {ty} = 9223372036854775807; let y: {ty} = 1;");
        for (expr, want) in [
            ("x +% y", i64::MIN),
            ("wrapping_sub(y, x)", i64::MIN + 2),
            ("x *% 2", -2),
        ] {
            let body = format!("{prefix} ret ({expr}) as i64;");
            assert_eq!(main_i64(&body), want, "{body}");
        }
    }
}
