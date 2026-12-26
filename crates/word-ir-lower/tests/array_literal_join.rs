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

fn rejected(src: &str) {
    match lower_program(&parse(src), LowerOptions::default()) {
        Ok(m) => panic!("expected lowering to fail:\n{src}\n{}", format_module(&m)),
        Err(e) => assert!(e.contains("E_TYPE_MISMATCH"), "{e}\n{src}"),
    }
}

fn permutations(items: &[&str]) -> Vec<Vec<String>> {
    if items.is_empty() {
        return vec![Vec::new()];
    }
    (0..items.len())
        .flat_map(|i| {
            let mut rest = items.to_vec();
            let head = rest.remove(i).to_string();
            permutations(&rest).into_iter().map(move |mut tail| {
                tail.insert(0, head.clone());
                tail
            })
        })
        .collect()
}

const TYPED: [&str; 9] = [
    "i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "usize",
];

#[test]
fn mixed_integer_widths_join_in_every_order() {
    let value = |e: &str| match e {
        "a" => 3,
        "d" => 11,
        "e" => 12,
        "b" => -7,
        "c" => 5_000_000_000,
        literal => literal.parse::<i64>().unwrap(),
    };
    for (elems, joined) in [
        (["a", "b", "1", "2"], "i32"),
        (["a", "b", "c", "9"], "i64"),
        (["a", "1", "2", "4"], "u8"),
        (["d", "e", "a", "1"], "u64"),
    ] {
        for order in permutations(&elems) {
            for (i, elem) in order.iter().enumerate() {
                let got = run(&format!(
                    "fn f(r: [{joined}; 4]) -> i64 {{ \
                         if (r[{i}] as i64) == {} {{ ret 1; }} ret 0; }} \
                     fn main() -> i64 {{ \
                         let a: u8 = 3; let b: i32 = 0 - 7; let c: i64 = 5000000000; \
                         let d: u64 = 11; let e: usize = 12; let r = [{}]; ret f(r); }}",
                    value(elem),
                    order.join(", ")
                ));
                assert_eq!(got, 1, "{order:?}[{i}]");
            }
        }
    }
}

#[test]
fn two_level_rows_take_the_typed_element_wherever_it_is() {
    for ty in TYPED {
        for typed in 0..3 {
            for row in ["[7, x]", "[x, x]", "[x; 2]"] {
                let mut rows = ["[1, 2]", "[3, 4]", "[5, 6]"];
                rows[typed] = row;
                for (i, plain) in [2, 4, 6].into_iter().enumerate() {
                    let expected = if i == typed { 9 } else { plain };
                    let literal = format!("[{}]", rows.join(", "));
                    assert_eq!(
                        run(&format!(
                            "fn f(r: [[{ty}; 2]; 3]) -> i64 {{ ret r[{i}][1] as i64; }} \
                             fn main() -> i64 {{ let x: {ty} = 9; let r = {literal}; \
                                 if (r[{i}][1] as i64) == f(r) {{ ret f(r); }} ret 0 - 1; }}"
                        )),
                        expected,
                        "{ty} {literal}[{i}][1]"
                    );
                }
            }
        }
    }
}

#[test]
fn three_level_planes_take_the_typed_element_wherever_it_is() {
    for ty in ["i16", "i32", "u64"] {
        for typed in 0..6 {
            let row = |i: usize| {
                if i == typed {
                    "[7, x]".to_string()
                } else {
                    format!("[{}, {}]", 10 * i, 10 * i + 1)
                }
            };
            let plane = |p: usize| format!("[{}, {}]", row(2 * p), row(2 * p + 1));
            let literal = format!("[{}, {}, {}]", plane(0), plane(1), plane(2));
            for i in 0..6 {
                let expected = if i == typed { 99 } else { 10 * i as i64 + 1 };
                assert_eq!(
                    run(&format!(
                        "fn f(r: [[[{ty}; 2]; 2]; 3]) -> i64 {{ ret r[{}][{}][1] as i64; }} \
                         fn main() -> i64 {{ let x: {ty} = 99; let r = {literal}; ret f(r); }}",
                        i / 2,
                        i % 2
                    )),
                    expected,
                    "{ty} {literal} row {i}"
                );
            }
        }
    }
}

#[test]
fn rows_with_different_typed_elements_join_across_rows() {
    for (rows, i) in [("[[a, 1], [2, c]]", 1), ("[[2, c], [a, 1]]", 0)] {
        assert_eq!(
            run(&format!(
                "fn f(r: [[i64; 2]; 2]) -> i64 {{ \
                     if r[{i}][1] == 5000000000 {{ ret r[{}][0]; }} ret 0; }} \
                 fn main() -> i64 {{ let a: i16 = 3; let c: i64 = 5000000000; \
                     let r = {rows}; ret f(r); }}",
                1 - i
            )),
            3,
            "{rows}"
        );
    }
}

#[test]
fn literal_only_arrays_are_i64_or_f64() {
    assert_eq!(
        run("fn f(r: [[i64; 2]; 2]) -> i64 { ret r[1][0] - r[0][1]; } \
             fn main() -> i64 { let r = [[1, 2], [5000000000, 2 + 2]]; ret f(r) / 1000000000; }"),
        4
    );
    assert_eq!(
        run(
            "fn f(r: [f64; 3]) -> i64 { ret (r[0] + r[1] + r[2]) as i64; } \
             fn main() -> i64 { let r = [1.5, 2.0, 3.5]; ret f(r); }"
        ),
        7
    );
    for rows in ["[[1.5, 2.5], [x, 0.5]]", "[[x, 0.5], [1.5, 2.5]]"] {
        assert_eq!(
            run(&format!(
                "fn f(r: [[f32; 2]; 2]) -> i64 {{ \
                     ret (r[0][0] + r[0][1] + r[1][0] + r[1][1]) as i64; }} \
                 fn main() -> i64 {{ let x: f32 = 4.5; let r = {rows}; ret f(r); }}"
            )),
            9,
            "{rows}"
        );
    }
}

#[test]
fn repeat_forms_join_like_written_out_arrays() {
    for (literal, ty, read, expected) in [
        ("[x; 3]", "[i32; 3]", "r[2]", 7),
        ("[4; 3]", "[i64; 3]", "r[2]", 4),
        ("[[1, x]; 3]", "[[i32; 2]; 3]", "r[2][1]", 7),
        ("[[0; 2], [x; 2]]", "[[i32; 2]; 2]", "r[1][1]", 7),
        ("[[x; 2], [3; 2]]", "[[i32; 2]; 2]", "r[1][1]", 3),
        (
            "[[[1; 2], [2, x]]; 2]",
            "[[[i32; 2]; 2]; 2]",
            "r[1][1][1]",
            7,
        ),
    ] {
        assert_eq!(
            run(&format!(
                "fn f(r: {ty}) -> i64 {{ ret {read} as i64; }} \
                 fn main() -> i64 {{ let x: i32 = 7; let r = {literal}; ret f(r); }}"
            )),
            expected,
            "{literal}"
        );
    }
}

#[test]
fn every_kind_of_typed_element_decides_the_layout() {
    for elem in ["g()", "N", "p.b", "a[1]", "c as i32", "x + 1", "min(x, 40)"] {
        for literal in [
            format!("[[1, 2], [{elem}, 3]]"),
            format!("[[{elem}, 3], [1, 2]]"),
        ] {
            let i = usize::from(literal.starts_with("[[1"));
            assert_eq!(
                run(&format!(
                    "struct P {{ a: u8, b: i32 }} const N: i32 = 30; \
                     fn g() -> i32 {{ ret 30; }} \
                     fn f(r: [[i32; 2]; 2]) -> i64 {{ \
                         ret (r[{i}][0] as i64) * 100 + (r[{}][1] as i64) * 10 + r[{i}][1] as i64; }} \
                     fn main() -> i64 {{ \
                         let x: i32 = 29; let c: i64 = 30; let a: [i32; 2] = [1, 30]; \
                         let p = P {{ a: 1, b: 30 }}; let r = {literal}; ret f(r); }}",
                    1 - i
                )) / 10,
                if elem.starts_with("min") { 292 } else { 302 },
                "{literal}"
            );
        }
    }
}

#[test]
fn literals_used_without_a_binding_use_the_joined_layout() {
    assert_eq!(
        run("fn main() -> i64 { let x: i32 = 7; ret [[1, 2], [4, x]][1][1] as i64; }"),
        7
    );
    for (literal, i, expected) in [("[1, 2, x]", 2, 7), ("[x, 2, 1]", 1, 2)] {
        assert_eq!(
            run(&format!(
                "fn f(view s: Slice<i32>) -> i64 {{ ret slice.get(s, {i}) as i64; }} \
                 fn main() -> i64 {{ let x: i32 = 7; ret f(slice.from_array({literal}, 0, 3)); }}"
            )),
            expected,
            "{literal}"
        );
    }
    assert_eq!(
        run("struct H { xs: [[i32; 2]; 2] } \
             fn main() -> i64 { let x: i32 = 7; let r = [[1, 2], [4, x]]; \
                 let h = H { xs: r }; ret h.xs[1][1] as i64; }"),
        7
    );
}

#[test]
fn aggregate_elements_keep_their_own_type() {
    assert_eq!(
        run("struct P { a: i32, xs: [u16; 2] } \
             fn main() -> i64 { let p = P { a: 5, xs: [6, 7] }; \
                 let r = [P { a: 1, xs: [2, 3] }, p]; ret r[1].xs[1] as i64; }"),
        7
    );
    assert_eq!(
        run("fn main() -> i64 { let r = [\"a\", \"bcd\"]; ret slice.len(r[1]); }"),
        3
    );
    assert_eq!(
        run(
            "fn main() -> i64 { let x: i64 = 2; let r = [false, x == 2]; \
             if r[1] { ret 5; } ret 0; }"
        ),
        5
    );
}

#[test]
fn match_arms_type_their_array_literals_with_the_join() {
    for (k, expected) in [(1, 7), (2, 8)] {
        for arm in ["[[1, 2], [4, x]]", "[[4, x], [4, x]]", "[[0; 2], [x; 2]]"] {
            assert_eq!(
                run(&format!(
                    "fn f(r: [[i32; 2]; 2]) -> i64 {{ ret r[1][1] as i64; }} \
                     fn main() -> i64 {{ let k: i64 = {k}; let x: i32 = 7; \
                         let r = match k {{ 1 => {{ {arm} }} _ => {{ [[5, 6], [7, 8]] }} }}; \
                         ret f(r); }}"
                )),
                expected,
                "{arm}"
            );
        }
    }
}

#[test]
fn elements_without_a_common_type_fail_closed() {
    let decls = "struct P { a: i64 }";
    let vars = "let x: i8 = 1; let y: u8 = 2; let u: u64 = 3; let d: f32 = 4.0; \
                let n: [i32; 2] = [1, 2]; let w: [i64; 2] = [1, 2]; let k: i64 = 1;";
    for literal in [
        "[x, y]",
        "[y, x]",
        "[1, x, y]",
        "[[1, x], [y, 2]]",
        "[[x, 1], [1, 2], [2, y]]",
        "[[x; 2], [y; 2]]",
        "[[x, y]; 2]",
        "[u, x]",
        "[d, x]",
        "[1.5, x]",
        "[n, w]",
        "[[1, 2], [1, 2, x]]",
        "[P { a: 1 }, 1]",
        "[true, 1]",
    ] {
        for body in [
            format!("let r = {literal}; ret 0;"),
            format!("let r = {literal}[0]; ret 0;"),
            format!("let r = match k {{ 1 => {{ {literal} }} _ => {{ {literal} }} }}; ret 0;"),
            format!("let r = slice.from_array({literal}, 0, 1); ret 0;"),
        ] {
            rejected(&format!("{decls} fn main() -> i64 {{ {vars} {body} }}"));
        }
    }
}

#[test]
fn an_array_value_is_never_read_with_another_element_type() {
    let vars = "let k: i64 = 2; let n: [i32; 2] = [8, 9]; let o: [i64; 1] = [8];";
    for body in [
        "let r: [i64; 2] = n; ret r[1];",
        "let r: [i64; 2] = [0, 0]; r = n; ret r[1];",
        "let r: [[i64; 2]; 2] = [[1, 2], n]; ret r[1][1];",
        "let r = match k { 1 => { [1, 2] } _ => { n } }; ret r[1];",
        "let h = H { xs: n }; ret h.xs[1];",
        "ret f(n);",
        "ret v(n);",
        "ret w(o);",
        "ret f(g());",
        "let r: [i64; 2] = g(); ret r[1];",
    ] {
        rejected(&format!(
            "struct H {{ xs: [i64; 2] }} fn g() -> [i32; 2] {{ ret [1, 2]; }} \
             fn f(a: [i64; 2]) -> i64 {{ ret a[1]; }} \
             fn v(view a: [i64; 2]) -> i64 {{ ret a[1]; }} \
             fn w(view a: [i32; 2]) -> i64 {{ ret a[1] as i64; }} \
             fn main() -> i64 {{ {vars} {body} }}"
        ));
    }
}
