use word_ast::ast::Program;
use word_ir::{format_module, verify_module};
use word_ir_interp::{interpret_entry, InterpVal};
use word_ir_lower::{compile_to_ir, lower_program, LowerOptions};
use word_parse::lexer::tokenize;
use word_parse::parser::Parser;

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

#[test]
fn array_arguments_use_the_parameter_layout() {
    for (elem, arg) in [
        ("i64", "[4, x]"),
        ("i64", "[x, 3]"),
        ("i32", "[4, 3]"),
        ("u8", "[4, 3]"),
        ("u16", "[4, 1 + 2]"),
        ("i32", "[4, x]"),
    ] {
        for ownership in ["", "view "] {
            assert_eq!(
                run(&format!(
                    "fn f({ownership}a: [{elem}; 2]) -> i64 {{ ret a[1] as i64; }} \
                     fn main() -> i64 {{ let x: i32 = 3; ret f({arg}); }}"
                )),
                3,
                "{ownership}{elem} {arg}"
            );
        }
    }
    assert_eq!(
        run("fn f(a: [i32; 9]) -> i64 { ret a[8] as i64; } fn main() -> i64 { ret f([5; 9]); }"),
        5
    );
}

#[test]
fn generic_calls_receive_the_instantiated_layout() {
    assert_eq!(
        run("fn id<T>(a: T) -> T { ret a; } \
             fn main() -> i64 { let r = id::<[i32; 2]>([4, 5]); ret r[1] as i64; }"),
        5
    );
}

#[test]
fn nested_array_arguments_use_the_parameter_layout() {
    assert_eq!(
        run(
            "fn f(a: [[i32; 2]; 2]) -> i64 { ret (a[0][1] * 10 + a[1][1]) as i64; } \
             fn main() -> i64 { ret f([[1, 2], [3, 4]]); }"
        ),
        24
    );
    assert_eq!(
        run(
            "fn f(a: [[i64; 2]; 2]) -> i64 { ret a[1][0] * 10 + a[1][1]; } \
             fn main() -> i64 { let x: i16 = 7; ret f([[x, x], [x, 4]]); }"
        ),
        74
    );
}

#[test]
fn literals_inside_structs_arrays_and_payloads_use_the_declared_layout() {
    let decls = "struct P { a: u8, xs: [i16; 3], b: i32 } enum E { None, Many([u16; 3]) }";
    assert_eq!(
        run(&format!(
            "{decls} fn f(p: P) -> i64 {{ ret p.xs[2] as i64 * 100 + p.b as i64; }} \
             fn main() -> i64 {{ let x: i8 = 5; ret f(P {{ a: 1, xs: [1, 2, x], b: 7 }}); }}"
        )),
        507
    );
    assert_eq!(
        run(&format!(
            "{decls} fn f(ps: [P; 2]) -> i64 {{ ret ps[1].xs[1] as i64 + ps[1].b as i64; }} \
             fn main() -> i64 {{ \
                 ret f([P {{ a: 1, xs: [1; 3], b: 2 }}, P {{ a: 3, xs: [4, 50, 6], b: 7 }}]); }}"
        )),
        57
    );
    assert_eq!(
        run(&format!(
            "{decls} fn f(e: E) -> i64 {{ match e {{ E::Many(xs) => {{ ret xs[2] as i64; }} _ => {{ ret 0; }} }} }} \
             fn main() -> i64 {{ let x: u8 = 9; ret f(E::Many([1, 2, x])); }}"
        )),
        9
    );
}

#[test]
fn assignment_field_and_return_sites_use_the_declared_layout() {
    assert_eq!(
        run("struct H { xs: [i32; 2] } \
             fn g() -> [i32; 2] { let x: u8 = 6; ret [x, 5]; } \
             fn main() -> i64 { \
                 let x: i16 = 3; let a: [i64; 2] = [0, 0]; a = [1, x]; \
                 let h = H { xs: [0, 0] }; h.xs = [1, x]; \
                 let m: [[i64; 2]; 2] = [[0; 2]; 2]; m[1] = [1, x]; \
                 let r = g(); \
                 ret a[1] * 1000 + (h.xs[1] as i64) * 100 + m[1][1] * 10 + r[1] as i64; }"),
        3335
    );
}

#[test]
fn untyped_array_element_type_is_the_join_of_typed_elements() {
    for elems in ["[x, y]", "[y, x]", "[1, x, y]", "[x, 1, y]"] {
        let last = elems.contains("y]");
        let index = if last { elems.matches(',').count() } else { 0 };
        assert_eq!(
            run(&format!(
                "fn main() -> i64 {{ let x: i32 = 3; let y: i64 = 5000000000; \
                 let r = {elems}; if r[{index}] == 5000000000 {{ ret 1; }} ret 0; }}"
            )),
            1,
            "{elems}"
        );
    }
    assert_eq!(
        run("fn f(a: [i32; 2]) -> i64 { ret a[1] as i64; } \
             fn main() -> i64 { let x: i32 = 3; let r = [1, x]; ret f(r); }"),
        3
    );
    assert_eq!(
        run("fn f(a: [i64; 2]) -> i64 { ret a[1]; } \
             fn main() -> i64 { let r = [1, 3]; ret f(r); }"),
        3
    );
}

#[test]
fn array_literal_longer_than_its_type_fails_closed() {
    for arg in ["[1, 2, 3]", "[1; 3]"] {
        let src = format!(
            "fn f(a: [i64; 2]) -> i64 {{ ret a[1]; }} fn main() -> i64 {{ ret f({arg}); }}"
        );
        let e = match lower_program(&parse(&src), LowerOptions::default()) {
            Ok(m) => panic!("expected lowering to fail:\n{}", format_module(&m)),
            Err(e) => e,
        };
        assert!(e.contains("E_TYPE_MISMATCH"), "{e}");
    }
}
