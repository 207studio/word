use word_ir::{format_module, verify_module};
use word_ir_interp::{interpret_entry, InterpVal};
use word_ir_lower::{lower_program, LowerOptions};
use word_ir_opt::optimize_module;
use word_parse::lexer::tokenize;
use word_parse::parser::Parser;

fn lower(src: &str) -> Result<word_ir::IrModule, String> {
    let program = Parser::new(tokenize(src).expect("tokenize"))
        .parse_program()
        .expect("parse");
    lower_program(&program, LowerOptions::default())
}

fn run(src: &str) -> (i64, Vec<i64>) {
    let mut module = lower(src).expect("lower");
    verify_module(&module).unwrap_or_else(|e| panic!("{:?}\n{}", e, format_module(&module)));
    let before = interpret_entry(&module).expect("interp");
    optimize_module(&mut module);
    verify_module(&module).unwrap_or_else(|e| panic!("{:?}\n{}", e, format_module(&module)));
    let after = interpret_entry(&module).expect("interp optimized");
    assert_eq!(before.ret, after.ret);
    assert_eq!(before.stdout, after.stdout);
    let InterpVal::Scalar(v) = after.ret else {
        panic!("non-scalar result {:?}", after.ret)
    };
    let lines = String::from_utf8(after.stdout).expect("utf8");
    (
        v,
        lines.lines().map(|l| l.parse().expect("number")).collect(),
    )
}

fn rejects(src: &str, want: &str) {
    match lower(src) {
        Ok(m) => panic!("expected '{}', lowered:\n{}", want, format_module(&m)),
        Err(e) => assert!(e.contains(want), "expected '{}', got: {}", want, e),
    }
}

#[test]
fn unit_and_payload_variants_compare_by_value() {
    let (_, out) = run(r#"
        enum M { A(i64), B }
        fn mk(n: i64) -> M { if n > 0 { ret M::A(n); } ret M::B; }
        fn main() -> i64 eff { io } {
            let x = mk(5);
            let y = mk(0);
            io.println(x == M::A(5));
            io.println(M::A(5) == x);
            io.println(y == M::B);
            io.println(x != M::B);
            io.println(x == M::A(6));
            io.println(x != M::A(5));
            io.println(y == M::A(0));
            io.println(M::B != y);
            io.println(mk(3) == M::A(3));
            io.println(M::A(1) == M::A(1));
            io.println(M::A(1) == M::B);
            io.println(M::B == M::B);
            ret 0;
        }
    "#);
    assert_eq!(out, [1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1]);
}

#[test]
fn generic_option_and_nested_places() {
    let (_, out) = run(r#"
        enum Option<T> { Some(T), None }
        fn pick(n: i64) -> Option<i64> { if n > 0 { ret Option::Some(n); } ret Option::None; }
        struct H { o: Option<i64> }
        fn main() -> i64 eff { io } {
            let o = pick(3);
            let h = H { o: pick(0) };
            let a = [pick(1), pick(0)];
            io.println(o == Option::Some(3));
            io.println(o != Option::None);
            io.println(h.o == Option::None);
            io.println(a[0] == Option::Some(1));
            io.println(a[1] != Option::None);
            ret 0;
        }
    "#);
    assert_eq!(out, [1, 1, 1, 1, 0]);
}

#[test]
fn integer_bool_and_unit_enum_payloads() {
    let (_, out) = run(r#"
        enum Color { Red, Blue }
        enum P { C(Color), F(bool), N(u8), S(i16), Z }
        fn main() -> i64 eff { io } {
            let s = P::S(-12);
            io.println(P::C(Color::Blue) == P::C(Color::Blue));
            io.println(P::C(Color::Red) == P::C(Color::Blue));
            io.println(P::F(true) != P::F(false));
            io.println(P::N(200) == P::N(200));
            io.println(s == P::S(-12));
            io.println(s == P::S(12));
            io.println(P::Z == P::N(0));
            ret 0;
        }
    "#);
    assert_eq!(out, [1, 0, 1, 1, 1, 0, 0]);
}

#[test]
fn operands_evaluate_left_to_right_exactly_once() {
    let (_, out) = run(r#"
        enum M { A(i64), B }
        fn mk(n: i64) -> M eff { io } { io.println(n); ret M::A(n); }
        fn note(n: i64) -> i64 eff { io } { io.println(n); ret n; }
        fn bump(inout x: M) -> i64 eff { io } { io.println(11); x = M::A(2); ret 1; }
        fn main() -> i64 eff { io } {
            io.println(mk(7) == M::A(note(7)));
            io.println(M::A(note(8)) == mk(9));
            let x = M::A(1);
            let y = M::A(0);
            io.println(x == M::A(bump(y)));
            io.println(y == M::A(2));
            ret 0;
        }
    "#);
    assert_eq!(out, [7, 7, 1, 8, 9, 0, 11, 1, 1]);
    rejects(
        r#"
        enum M { A(i64), B }
        fn bump(inout x: M) -> i64 { x = M::A(2); ret 1; }
        fn main() -> i64 eff { io } {
            let x = M::A(1);
            io.println(x == M::A(bump(x)));
            ret 0;
        }
    "#,
        "E_ALIAS_CONFLICT",
    );
}

#[test]
fn droppable_operands_are_dropped_exactly_once() {
    let (_, out) = run(r#"
        struct T { id: i64 }
        drop T(self) eff { io } { io.println(self.id); }
        enum E { Held(T), Empty }
        fn mk(n: i64) -> E { ret E::Held(T { id: n }); }
        fn main() -> i64 eff { io } {
            io.println(mk(41) != E::Empty);
            io.println(100);
            let e = mk(42);
            io.println(e == E::Empty);
            io.println(101);
            ret 0;
        }
    "#);
    assert_eq!(out, [41, 1, 100, 0, 101, 42]);
}

const DECLS: &str = r#"
    enum M { A(i64), B }
    enum F { V(f64), U }
    struct S { a: i64 }
    enum G { W(S), N(M), U }
    fn mk() -> M { ret M::B; }
"#;

fn rejects_body(body: &str, want: &str) {
    rejects(
        &format!("{}\nfn main() -> i64 {{ {} ret 0; }}", DECLS, body),
        want,
    );
}

#[test]
fn ordering_on_payload_enums_is_rejected() {
    for op in ["<", "<=", ">", ">="] {
        rejects_body(
            &format!("let x = mk(); if x {} M::B {{ }}", op),
            "is not defined on enum 'M'",
        );
        rejects_body(
            &format!("let x = mk(); if x {} x {{ }}", op),
            "is not defined on enum 'M'",
        );
    }
}

#[test]
fn unsupported_payload_comparisons_are_rejected() {
    rejects_body(
        "let x = F::U; if x == F::V(1.0) { }",
        "the `f64` payload of F::V",
    );
    rejects_body(
        "let x = G::U; if x == G::W(S { a: 1 }) { }",
        "payload of G::W",
    );
    rejects_body("let x = G::U; if x != G::N(M::B) { }", "payload of G::N");
    let (ret, _) = run(&format!(
        "{}\nfn main() -> i64 {{ let x = F::U; let y = G::U; if x == F::U && y == G::U {{ ret 1; }} ret 0; }}",
        DECLS
    ));
    assert_eq!(ret, 1);
}

#[test]
fn comparing_two_non_constructors_is_rejected() {
    rejects_body("let x = mk(); let y = mk(); if x == y { }", "use `match`");
    rejects_body("let x = mk(); if x != mk() { }", "use `match`");
    rejects_body("let x = 1; if x == M::B { }", "both sides of '=='");
}

#[test]
fn plain_structs_compare_fields_at_distinct_addresses() {
    let (result, _) = run(&format!(
        "{DECLS}
        fn main() -> i64 {{
            let a = S {{ a: 1 }};
            let b = S {{ a: 1 }};
            let c = S {{ a: 2 }};
            if a == b && a != c {{ ret 1; }}
            ret 0;
        }}"
    ));
    assert_eq!(result, 1);
    rejects_body(
        "let a = S { a: 1 }; let b = S { a: 1 }; if a < b { }",
        "structs have no ordering",
    );
}

#[test]
fn aggregates_never_reach_scalar_operations_as_addresses() {
    let cases = [
        "let a = [1, 2]; let b = [1, 2]; if a != b { }",
        "let s = \"x\"; if s == \"x\" { }",
        "let x = mk(); let n = x + 1;",
        "let x = mk(); let n: i64 = x;",
        "let x = mk(); let n = x as i64;",
        "let x = mk(); if x { }",
        "let x = S { a: 1 }; let a = [1, 2]; let n = a[x];",
        "let x = S { a: 1 }; match x { 0 => { } _ => { } }",
    ];
    for body in cases {
        rejects_body(body, "has no scalar value");
    }
}
