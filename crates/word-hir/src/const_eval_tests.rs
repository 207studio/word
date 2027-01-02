use crate::{eval_program_consts, ConstTable, ConstVal, DefTable, HirTy};
use word_ast::ast::{Program, Type};
use word_parse::lexer::tokenize;
use word_parse::parser::Parser;

const DECLS: &str = "type Real = f32\n\
    type Wide = f64\n\
    const A: f32 = 0.7;\n\
    const B: f32 = 10.0;\n\
    const C: f32 = 0.1;\n\
    const D: Real = 3.0;\n\
    const E: f32 = 16777216.0;\n\
    const K: i64 = 16777217;\n\
    const W: Wide = 0.7;\n";
const A: f32 = 0.7;
const B: f32 = 10.0;
const C: f32 = 0.1;
const D: f32 = 3.0;
const E: f32 = 16777216.0;
const K: i64 = 16777217;
const W: f64 = 0.7;

fn parse(src: &str) -> Program {
    Parser::new(tokenize(src).unwrap()).parse_program().unwrap()
}

fn table(body: &str) -> ConstTable {
    eval_program_consts(&parse(&format!("{DECLS}{body}")))
}

fn fold(ty: &str, expr: &str) -> Option<ConstVal> {
    table(&format!("const X: {ty} = {expr};\n"))
        .values
        .get("X")
        .copied()
}

fn float(v: f64) -> Option<ConstVal> {
    Some(ConstVal::Float(v.to_bits()))
}

fn int(v: i64) -> Option<ConstVal> {
    Some(ConstVal::Int(i128::from(v)))
}

macro_rules! assert_f32_folds {
    ($($word:literal => $rust:expr;)*) => {$(
        let expected: f32 = $rust;
        let widened = format!("({}) as f64", $word);
        assert_eq!(fold("f32", $word), float(f64::from(expected)), "{}", $word);
        assert_eq!(fold("f64", &widened), float(f64::from(expected)), "{widened}");
    )*};
}

#[test]
fn f32_expressions_fold_bit_for_bit_like_f32_arithmetic() {
    assert_f32_folds! {
        "A * B" => A * B;
        "A + C" => A + C;
        "A - C" => A - C;
        "A / D" => A / D;
        "-A * B" => -A * B;
        "-(A + C)" => -(A + C);
        "(A + C) * (B - D) / C" => (A + C) * (B - D) / C;
        "E + 1.0" => E + 1.0;
        "E + 1.0 + 1.0" => E + 1.0 + 1.0;
        "0.3 * A" => 0.3 * A;
        "A * (0.1 + 0.2)" => A * ((0.1f64 + 0.2f64) as f32);
        "0.1 as f32 + 0.2" => 0.1f32 + 0.2;
        "(W as f32) * B" => (W as f32) * B;
        "(K as f32) * A" => (K as f32) * A;
        "((A as f64) * (B as f64)) as f32" => (f64::from(A) * f64::from(B)) as f32;
        "A / 0.0" => A / 0.0;
    }
}

#[test]
fn every_nested_operator_pair_folds_in_f32() {
    type Op = (&'static str, fn(f32, f32) -> f32);
    let ops: [Op; 4] = [
        ("+", |a, b| a + b),
        ("-", |a, b| a - b),
        ("*", |a, b| a * b),
        ("/", |a, b| a / b),
    ];
    let operands = [("A", A), ("C", C), ("D", D), ("E", E)];
    let mut body = String::new();
    let mut expected = Vec::new();
    for (s1, f1) in ops {
        for (s2, f2) in ops {
            for (na, a) in operands {
                for (nb, b) in operands {
                    for (nc, c) in operands {
                        let i = expected.len();
                        let left = format!("({na} {s1} {nb}) {s2} {nc}");
                        let right = format!("{na} {s2} ({nb} {s1} {nc})");
                        body.push_str(&format!("const L{i}: f64 = ({left}) as f64;\n"));
                        body.push_str(&format!("const R{i}: f64 = ({right}) as f64;\n"));
                        expected.push((left, f2(f1(a, b), c), right, f2(a, f1(b, c))));
                    }
                }
            }
        }
    }
    let folded = table(&body);
    for (i, (left, l, right, r)) in expected.into_iter().enumerate() {
        for (name, src, want) in [("L", left, l), ("R", right, r)] {
            let Some(ConstVal::Float(bits)) = folded.values.get(&format!("{name}{i}")) else {
                panic!("{src} did not fold");
            };
            let got = f64::from_bits(*bits);
            let same =
                got.to_bits() == f64::from(want).to_bits() || (got.is_nan() && want.is_nan());
            assert!(same, "{src}: {got} != {want}");
        }
    }
}

#[test]
fn shifts_use_the_named_operand_width_at_each_step() {
    let folded = eval_program_consts(&parse("const A: i8 = 64; const B: i8 = (A << 1) >> 1;"));
    assert_eq!(folded.get_i64("", "B"), Some(-64));
    assert_eq!(fold("i8", "(64 << 1) >> 1"), int(64));
}

#[test]
fn byte_shifts_use_the_local_operand_width_in_both_directions() {
    let mut program = parse(
        "const A: u8 = 200; const B: u8 = A >> 8; const C: i64 = A << 8;
         const D: i64 = A << 1; const E: i64 = (A << 1) << 1;",
    );
    for decl in &mut program.consts {
        decl.crate_name = "bytes".into();
    }
    program.consts.extend(parse("const A: i64 = 1;").consts);
    let folded = eval_program_consts(&program);
    assert_eq!(folded.get_i64("", "bytes::B"), None);
    assert_eq!(folded.get_i64("", "bytes::C"), None);
    assert_eq!(folded.get_i64("", "bytes::D"), Some(144));
    assert_eq!(folded.get_i64("", "bytes::E"), Some(32));
}

#[test]
fn integer_casts_see_the_f32_value() {
    assert_eq!(fold("i64", "(A * B) as i64"), int(7));
    assert_eq!(fold("i64", "-(A * B) as i64"), int(-7));
    assert_eq!(fold("i64", "((0.7 as f32) * 10.0) as i64"), int(7));
    assert_eq!(fold("u8", "(A * B) as u8"), int(7));
    assert_eq!(fold("i64", "(W * 10.0) as i64"), int((W * 10.0) as i64));
    assert_eq!(
        fold("i64", "((A as f64) * 10.0) as i64"),
        int((f64::from(A) * 10.0) as i64)
    );
    assert_eq!(fold("i64", "(E + 1.0) as i64"), int((E + 1.0) as i64));
}

#[test]
fn integer_to_f32_casts_round_once() {
    let n = (1i64 << 60) + (1 << 36) + 1;
    assert_ne!(f64::from(n as f32), f64::from((n as f64) as f32));
    assert_eq!(
        fold("f32", &format!("{n} as f32")),
        float(f64::from(n as f32))
    );
}

#[test]
fn comparisons_adapt_literals_to_the_typed_operand() {
    for (expr, expected) in [
        ("A == 0.7", A == 0.7),
        ("0.7 != A", 0.7 != A),
        ("A * B >= 7.0", A * B >= 7.0),
        ("A * B < 7.0", A * B < 7.0),
        ("A * B <= 6.99999999", A * B <= 6.99999999),
        ("E + 1.0 > E", E + 1.0 > E),
        ("W == 0.7", W == 0.7),
        ("0.1 + 0.2 == 0.3", 0.1f64 + 0.2 == 0.3),
        ("!(A == 0.7)", A != 0.7),
    ] {
        assert_eq!(fold("bool", expr), Some(ConstVal::Bool(expected)), "{expr}");
    }
}

#[test]
fn literal_only_expressions_fold_in_f64_and_convert_once() {
    let once = (16777216.0f64 + 1.0 + 1.0e-8) as f32;
    assert_ne!(once, 16777216.0f32 + 1.0 + 1.0e-8);
    assert_eq!(
        fold("f32", "16777216.0 + 1.0 + 0.00000001"),
        float(f64::from(once))
    );
    assert_eq!(
        fold("f32", "(16777216.0 + 1.0 + 0.00000001) as f32"),
        float(f64::from(once))
    );
    assert_eq!(fold("f64", "0.1 + 0.2"), float(0.1 + 0.2));
    assert_eq!(
        fold("i64", "(0.7 * 10.0) as i64"),
        int((0.7f64 * 10.0) as i64)
    );
}

#[test]
fn chains_and_aliases_of_f32_constants_stay_f32() {
    let folded = table(
        "const N: i64 = (Q * B) as i64;\n\
         const Q: Real = P;\n\
         const P: f32 = A;\n\
         const S: f64 = (T / D) as f64;\n\
         const T: Real = Q + C;\n",
    );
    assert_eq!(folded.get_i64("", "N"), Some(7));
    assert_eq!(
        folded.values.get("S").copied(),
        float(f64::from((A + C) / D))
    );
}

#[test]
fn array_lengths_use_the_f32_value_in_every_crate() {
    let mut program = parse(&format!(
        "{DECLS}const N: usize = (A * B) as usize;\nfn f(view a: [i64; N]) -> i64 {{ ret 0; }}\n"
    ));
    let parsed = program.functions[0].params[0].ty.clone();
    for c in &mut program.consts {
        c.crate_name = "geo".to_string();
    }
    let folded = eval_program_consts(&program);
    let defs = DefTable::default();
    let named = Type::NamedArray(Box::new(Type::I64), "N".to_string());
    let expected = HirTy::Array(Box::new(HirTy::I64), 7);
    assert_eq!(
        HirTy::from_ast(&named, "geo", &defs, &folded),
        Ok(expected.clone())
    );
    assert_eq!(
        HirTy::from_ast(&parsed, "geo", &defs, &folded),
        Ok(expected)
    );
}
