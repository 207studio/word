use word_ast::ast::Program;
use word_ir::{format_module, verify_module};
use word_ir_interp::{interpret_entry, InterpVal};
use word_ir_lower::{compile_to_ir, lower_program, LowerOptions};
use word_parse::lexer::tokenize;
use word_parse::parser::Parser;

fn parse(src: &str) -> Program {
    Parser::new(tokenize(src).expect("tokenize"))
        .parse_program()
        .expect("parse")
}

fn run(src: &str) -> i64 {
    let prog = parse(src);
    let plain = lower_program(&prog, LowerOptions::default()).expect("lower");
    verify_module(&plain).unwrap_or_else(|e| panic!("verify: {:?}\n{}", e, format_module(&plain)));
    let before = interpret_entry(&plain).expect("interp");
    let opt = compile_to_ir(&prog, LowerOptions::default()).expect("compile");
    let after = interpret_entry(&opt).expect("interp opt");
    assert_eq!(before.ret, after.ret, "{}", format_module(&opt));
    let InterpVal::Scalar(v) = after.ret else {
        panic!("non-scalar result {:?}", after.ret)
    };
    v
}

fn rejects(src: &str, want: &str) {
    match compile_to_ir(&parse(src), LowerOptions::default()) {
        Ok(m) => panic!("expected '{}', lowered:\n{}", want, format_module(&m)),
        Err(e) => assert!(e.contains(want), "expected '{}', got: {}", want, e),
    }
}

fn arm(body: &str) -> String {
    format!(
        "fn main() -> i64 {{ let c: bool = true; let x: i64 = 1; \
         let r: i64 = match x {{ 1 => {{ {body} }}, _ => 0 }}; ret r; }}"
    )
}

#[test]
fn value_match_arm_without_a_value_is_rejected() {
    for body in [
        "if c { 5 }",
        "if c { 5 } else { }",
        "if c { 5 } else { let y: i64 = 6; }",
        "match x { 1 => { }, _ => 6 }",
        "while x < 0 { break; }",
        "let y: i64 = 3;",
        "",
        "if c { ret 1; }",
    ] {
        rejects(&arm(body), "E_TYPE_MISMATCH");
    }
    assert_eq!(run(&arm("match x { 1 => 5, _ => 6 }")), 5);
    assert_eq!(
        run(
            "enum P { A, B } fn main() -> i64 { let c: bool = true; let p: P = P::A; \
             let r: i64 = match p { P::A => { if c { 5 } else { 6 } }, P::B => 0 }; ret r; }"
        ),
        5
    );
}

#[test]
fn value_if_in_a_match_arm_yields_the_taken_branch() {
    let src = r#"
        enum P { A, B }
        fn pick(p: P, c: bool, d: bool) -> i64 {
            let r: i64 = match p {
                P::A => { let k: i64 = 10; if c { k + 5 } else { if d { 6 } else { ret 99; } } },
                P::B => { if c { 7 } else { 8 } }
            };
            ret r;
        }
        fn main() -> i64 {
            ret pick(P::A, true, false) * 1000000 + pick(P::A, false, true) * 10000
                + pick(P::A, false, false) * 100 + pick(P::B, true, false) * 10
                + pick(P::B, false, false);
        }
    "#;
    assert_eq!(run(src), 15_069_978);
}

#[test]
fn value_if_drops_each_branch_local_once() {
    let src = r#"
        struct T { id: i64 }
        drop T(self) eff { io } { io.println(self.id); }
        fn main() -> i64 eff { io } {
            let c: bool = false;
            let r: i64 = match 1 {
                1 => { if c { let a: T = T { id: 1 }; a.id } else { let b: T = T { id: 2 }; b.id } },
                _ => 0
            };
            ret r;
        }
    "#;
    let m = compile_to_ir(&parse(src), LowerOptions::default()).expect("compile");
    let out = interpret_entry(&m).expect("interp");
    assert_eq!(out.ret, InterpVal::Scalar(2));
    assert_eq!(out.stdout, b"2\n");
}

#[test]
fn value_match_arms_that_yield_or_diverge_still_run() {
    assert_eq!(run(&arm("let y: i64 = 3; if c { y = 5; } y")), 5);
    assert_eq!(run(&arm("if c { ret 7; } else { ret 8; }")), 7);
    assert_eq!(run(&arm("ret 9;")), 9);
    assert_eq!(
        run("enum P { A, B } fn main() -> i64 { let p: P = P::B; \
             let r: i64 = match p { P::A => 1, P::B => 2 }; ret r; }"),
        2
    );
}

#[test]
fn value_match_must_cover_the_scrutinee() {
    rejects(
        "fn main() -> i64 { let x: i64 = 2; let r: i64 = match x { 1 => 5 }; ret r; }",
        "E_NON_EXHAUSTIVE_MATCH",
    );
    rejects(
        "enum P { A, B } fn main() -> i64 { let p: P = P::B; \
         let r: i64 = match p { P::A => 1 }; ret r; }",
        "E_NON_EXHAUSTIVE_MATCH",
    );
}

#[test]
fn falling_off_a_value_function_is_rejected() {
    for body in [
        "",
        "let x: i64 = 1;",
        "if c { ret 1; }",
        "match x { 1 => { ret 1; } }",
        "while c { ret 1; }",
        "ret match x { 1 => { if c { 5 } }, _ => 0 };",
    ] {
        let src = format!(
            "fn f(c: bool, x: i64) -> i64 {{ {body} }} fn main() -> i64 {{ ret f(true, 1); }}"
        );
        rejects(&src, "E_MISSING_RETURN");
    }
    assert_eq!(
        run("fn f(c: bool, x: i64) -> i64 { ret match x { 1 => { if c { 5 } else { 6 } }, _ => 0 }; } fn main() -> i64 { ret f(true, 1); }"),
        5
    );
}

#[test]
fn exhaustive_returns_need_no_trailing_ret() {
    let src = r#"
        enum P { A, B(i64) }
        fn f(p: P) -> i64 {
            match p { P::A => { ret 1; }, P::B(n) => { ret n; } }
        }
        fn g(c: bool) -> i64 { if c { ret 10; } else { ret 20; } }
        fn h(c: bool) -> i64 eff { diverge } { if c { ret 100; } rt.trap(); }
        fn main() -> i64 eff { diverge } {
            ret f(P::A) + f(P::B(2)) + g(false) + h(true);
        }
    "#;
    assert_eq!(run(src), 123);
}

#[test]
fn unit_is_never_a_value() {
    let prelude = "fn u() { }";
    for body in [
        "let r: i64 = u(); ret r;",
        "ret u();",
        "ret;",
        "ret u() + 1;",
        "if u() { ret 1; } ret 0;",
        "let x = u(); ret x;",
        "ret u() as i64;",
        "ret -u();",
        "let r: i64 = match 1 { 1 => u(), _ => 0 }; ret r;",
        "let r: i64 = (); ret r;",
    ] {
        rejects(
            &format!("{prelude} fn main() -> i64 {{ {body} }}"),
            "E_TYPE_MISMATCH",
        );
    }
}

#[test]
fn unbindable_or_non_slice_operands_are_rejected() {
    rejects(
        "enum P { A, B(i64) } fn main() -> i64 { let n: i64 = 4; let p: P = P::A; \
         match p { P::A(n) => { ret n; }, _ => { ret 0; } } }",
        "has no payload",
    );
    rejects(
        "enum C { A, B } fn main() -> i64 { let c: C = C::A; \
         match c { C::A(n) => { ret n; }, _ => { ret 0; } } }",
        "has no payload",
    );
    rejects(
        "fn f(s: Slice<i64>) -> i64 { ret s[0]; } \
         fn main() -> i64 { let n: i64 = 4; ret f(n); }",
        "not a Slice",
    );
    rejects(
        "fn main() -> i64 { let n: i64 = 4; ret n[0]; }",
        "cannot index",
    );
    rejects(
        "fn main() -> i64 { let n: i64 = 4; n[0] = 1; ret n; }",
        "cannot index",
    );
    rejects(
        "fn main() -> i64 { let n: i64 = 4; ret slice.get(n, 0); }",
        "expects a Slice",
    );
}

const BIG: &str = r#"
    const HALF: u64 = 9223372036854775807 + 1;
    const MAX: u64 = 9223372036854775807 * 2 + 1;
    const UMAX: usize = 9223372036854775807 * 2 + 1;
    struct W { v: u64 = MAX }
    fn id(x: u64) -> u64 { ret x; }
"#;

fn holds(cond: &str) {
    let src = format!(
        "{BIG} fn main() -> i64 {{ let h: u64 = id(HALF); let m: u64 = id(MAX); \
         if {cond} {{ ret 1; }} ret 0; }}"
    );
    assert_eq!(run(&src), 1, "{cond}");
}

#[test]
fn u64_constants_above_i64_max_compare_and_compute_unsigned() {
    for cond in [
        "HALF > 1",
        "MAX > HALF",
        "h == HALF",
        "m == MAX",
        "h > 9223372036854775807",
        "1 < m",
        "MAX >= m && HALF <= h && HALF != MAX",
        "MAX / 2 == 9223372036854775807",
        "m % 10 == 5",
        "h >> 63 == 1",
        "MAX - HALF == 9223372036854775807",
        "min(HALF, 1) == 1",
        "max(HALF, 1) == HALF",
        "sat_sub(1, MAX) == 0",
        "wrapping_add(MAX, 2) == 1",
        "id(MAX) > id(5)",
        "MAX as i64 == -1",
    ] {
        holds(cond);
    }
}

#[test]
fn u64_and_usize_constants_keep_their_type_through_storage() {
    let src = format!(
        "{BIG} fn main() -> i64 {{ let a = MAX; let w: W = W {{ }}; let arr: [u64; 3] = [HALF; 3]; \
         let n: usize = UMAX; let r: u64 = match 1 {{ 1 => MAX, _ => 0 }}; let score: i64 = 0; \
         if a > 1 {{ score = score + 1; }} \
         if w.v == MAX && w.v > HALF {{ score = score + 10; }} \
         if arr[2] > 1 {{ score = score + 100; }} \
         if n > 1 && n == UMAX {{ score = score + 1000; }} \
         if r > HALF {{ score = score + 10000; }} \
         ret score; }}"
    );
    assert_eq!(run(&src), 11111);
}

#[test]
fn u64_constant_does_not_narrow_implicitly() {
    rejects(
        &format!("{BIG} fn main() -> i64 {{ let x: i64 = 0; ret x + MAX; }}"),
        "E_TYPE_MISMATCH",
    );
}

#[test]
fn builtin_status_calls_stay_usable_as_i64() {
    let src = r#"
        fn main() -> i64 eff { mem, raw_mem } {
            let p = mem.alloc(64);
            let a: i64 = mem.store_u8(p, 0, 7);
            let b: i64 = mem.store_i64(p, 8, 9);
            let c: i64 = mem.put::<i64>(p, 16, 5);
            let d: i64 = mem.copy::<i64>(p, 16);
            let e: i64 = mem.free(p, 64);
            ret a + b + c + d * 100 + e + 3;
        }
    "#;
    assert_eq!(run(src), 503);
}
