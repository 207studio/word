use word_ast::ast::{ExprKind, Program, StmtKind};
use word_hir::{build_hir, HirProgram, HirTy};

const INTS: [&str; 9] = [
    "i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "usize",
];

fn parse(src: &str) -> Program {
    let tokens = word_parse::lexer::tokenize(src).unwrap();
    word_parse::parser::Parser::new(tokens)
        .parse_program_raw()
        .unwrap_or_else(|e| panic!("{src}: {e}"))
}

fn int(name: &str) -> HirTy {
    match name {
        "i8" => HirTy::I8,
        "i16" => HirTy::I16,
        "i32" => HirTy::I32,
        "i64" => HirTy::I64,
        "u8" => HirTy::U8,
        "u16" => HirTy::U16,
        "u32" => HirTy::U32,
        "u64" => HirTy::U64,
        "usize" => HirTy::Usize,
        other => panic!("{other}"),
    }
}

fn arr(elem: HirTy, len: usize) -> HirTy {
    HirTy::Array(Box::new(elem), len)
}

fn unknown(ty: &HirTy) -> bool {
    match ty {
        HirTy::Unknown(_) => true,
        HirTy::Array(e, _) | HirTy::Slice(e) => unknown(e),
        _ => false,
    }
}

fn widens(from: &str, to: &str) -> bool {
    let ty = |n: &str| int(n).to_ast(&Default::default());
    ty(from).can_widen_to(&ty(to))
}

fn local(decls: &str, params: &str, value: &str) -> HirTy {
    let src = format!("{decls} fn f({params}) {{ let j = {value}; }}");
    let hir: HirProgram = build_hir(&parse(&src));
    let f = hir.fn_by_name("", "f").unwrap();
    f.locals
        .iter()
        .find(|l| l.name == "j")
        .unwrap_or_else(|| panic!("{src}"))
        .ty
        .clone()
}

fn every_order(params: &str, elems: &[&str]) -> Option<HirTy> {
    let typed = |elems: &[&str]| {
        let ty = local("", params, &format!("[{}]", elems.join(", ")));
        (!unknown(&ty)).then_some(ty)
    };
    let first = typed(elems);
    for turn in 0..elems.len() {
        let mut turned = elems.to_vec();
        turned.rotate_left(turn);
        assert_eq!(typed(&turned), first, "{params} {turned:?}");
        turned.reverse();
        assert_eq!(typed(&turned), first, "{params} {turned:?}");
    }
    first
}

#[test]
fn every_integer_pair_joins_the_same_way_in_any_order() {
    for a in INTS {
        for b in INTS {
            let params = format!("x: {a}, y: {b}");
            let join = if a == b || widens(b, a) && !widens(a, b) {
                Some(int(a))
            } else if widens(a, b) && !widens(b, a) {
                Some(int(b))
            } else if widens(a, b) {
                Some(HirTy::U64)
            } else {
                None
            };
            for elems in [
                vec!["x", "y"],
                vec!["1", "x", "y"],
                vec!["x", "-1", "y", "2"],
            ] {
                let want = join.clone().map(|t| arr(t, elems.len()));
                assert_eq!(every_order(&params, &elems), want, "{a} {b}");
            }
            let rows = ["[1, x]", "[y, 2]", "[0; 2]"];
            let want = join.map(|t| arr(arr(t, 2), 3));
            assert_eq!(every_order(&params, &rows), want, "{a} {b}");
        }
    }
}

#[test]
fn the_join_is_the_widest_of_all_elements() {
    let params = "a: i8, b: u8, c: i16";
    assert_eq!(
        every_order(params, &["a", "b", "c"]),
        Some(arr(HirTy::I16, 3))
    );
    assert_eq!(
        every_order(params, &["[a, 1]", "[b, 1]", "[c, 1]"]),
        Some(arr(arr(HirTy::I16, 2), 3))
    );
}

#[test]
fn literal_only_arrays_default_to_i64_or_f64() {
    let lit = |value: &str| local("", "", value);
    assert_eq!(lit("[]"), arr(HirTy::I64, 0));
    assert_eq!(lit("[1, 2 + 3]"), arr(HirTy::I64, 2));
    assert_eq!(lit("[[1, 2], [-4; 2]]"), arr(arr(HirTy::I64, 2), 2));
    assert_eq!(lit("[1.5, 2.5]"), arr(HirTy::F64, 2));
    assert_eq!(lit("[[1, 2], [1.5, 2.5]]"), arr(arr(HirTy::F64, 2), 2));
    assert_eq!(every_order("", &["1", "2.5"]), Some(arr(HirTy::F64, 2)));
}

#[test]
fn nested_literal_rows_take_the_type_of_the_typed_element() {
    let typed = INTS.iter().map(|n| (*n, int(n)));
    for (name, ty) in typed.chain([("f32", HirTy::F32), ("f64", HirTy::F64)]) {
        let params = format!("x: {name}");
        for row in ["[4, x]", "[x, 4]", "[x; 2]"] {
            for at in 0..3 {
                let mut rows = ["[1, 2]", "[0; 2]", "[1, 2]"];
                rows[at] = row;
                let two = format!("[{}]", rows.join(", "));
                let want = arr(arr(ty.clone(), 2), 3);
                assert_eq!(local("", &params, &two), want, "{name} {two}");
                let flat = "[[1, 2], [1, 2], [1, 2]]";
                for outer in 0..3 {
                    let mut planes = [flat, "[[1, 2]; 3]", flat];
                    planes[outer] = &two;
                    let three = format!("[{}]", planes.join(", "));
                    assert_eq!(
                        local("", &params, &three),
                        arr(want.clone(), 3),
                        "{name} {three}"
                    );
                }
            }
        }
    }
}

#[test]
fn float_literals_adapt_to_typed_float_elements() {
    let params = "x: f32, y: f64, n: i32";
    assert_eq!(
        every_order(params, &["2.5", "x", "-1.0"]),
        Some(arr(HirTy::F32, 3))
    );
    assert_eq!(
        every_order(params, &["2.5", "x", "y"]),
        Some(arr(HirTy::F64, 3))
    );
    assert_eq!(every_order(params, &["2.5", "n"]), None);
    assert_eq!(every_order(params, &["x", "n"]), None);
}

#[test]
fn aggregate_elements_need_equal_types() {
    let params = "s: S, narrow: [i32; 2], wide: [i64; 2], sizes: [usize; 2], x: i32, y: i64, \
                  u: u64, bytes: Slice<u8>, words: Slice<i64>";
    let joined = |elems: &[&str]| {
        let ty = local(
            "struct S {} struct T {}",
            params,
            &format!("[{}]", elems.join(", ")),
        );
        (!unknown(&ty)).then_some(ty)
    };
    assert!(
        matches!(joined(&["S {}", "s"]), Some(HirTy::Array(e, 2)) if matches!(*e, HirTy::Struct(..)))
    );
    for elems in [
        ["S {}", "T {}"],
        ["S {}", "1"],
        ["narrow", "wide"],
        ["bytes", "words"],
        ["narrow", "[y, 1]"],
        ["[narrow]", "[[y, 1]]"],
    ] {
        assert_eq!(joined(&elems), None, "{elems:?}");
        assert_eq!(joined(&[elems[1], elems[0]]), None, "{elems:?}");
    }
    let rows = |t: HirTy| Some(arr(arr(t, 2), 2));
    assert_eq!(joined(&["narrow", "[x, 1]"]), rows(HirTy::I32));
    assert_eq!(joined(&["wide", "[x, 1]"]), rows(HirTy::I64));
    assert_eq!(joined(&["sizes", "[u, 1]"]), rows(HirTy::Usize));
}

#[test]
fn rows_of_different_shape_have_no_join() {
    for [a, b] in [
        ["[1, 2]", "[3]"],
        ["[x, 2]", "[3]"],
        ["[x]", "[0; 2]"],
        ["1", "[2]"],
        ["x", "[2]"],
    ] {
        assert_eq!(every_order("x: i32", &[a, b]), None, "{a} {b}");
    }
}

#[test]
fn the_verifier_join_matches_the_hir_join() {
    let params = "x: i32, y: i64, u: u32, z: usize, f: f32";
    let names = ["x", "y", "u", "z", "f", "1", "-1", "2.5"];
    let mut joined = 0;
    for a in names {
        for b in names {
            let src = format!("fn f({params}) {{ let j = [{a}, {b}]; }}");
            let program = parse(&src);
            let StmtKind::Let { value, .. } = &program.functions[0].body[0].kind else {
                panic!("{src}");
            };
            let ExprKind::ArrayLit(elems) = &value.kind else {
                panic!("{src}");
            };
            let hir = build_hir(&program);
            let f = &hir.fns[0];
            let ty = |name: &str, e: &word_ast::ast::Expr| {
                let own = f.locals.iter().find(|l| l.name == name);
                Some(match own {
                    Some(l) => l.ty.to_ast(&hir.defs),
                    None if e.to_source().contains('.') => word_ast::ast::Type::F64,
                    None => word_ast::ast::Type::I64,
                })
            };
            let verifier = word_ir::layout::join_element_types(
                elems.iter().zip([a, b]).map(|(e, n)| (e, ty(n, e))),
            );
            let lowered = local("", params, &format!("[{a}, {b}]"));
            match verifier {
                Some(t) => {
                    joined += 1;
                    assert_eq!(
                        lowered.to_ast(&hir.defs),
                        word_ast::ast::Type::Array(Box::new(t), 2),
                        "{src}"
                    );
                }
                None => assert!(unknown(&lowered), "{src}: {lowered:?}"),
            }
        }
    }
    assert!(joined > 30, "{joined}");
}

#[test]
fn builtin_results_follow_the_operand_and_type_arguments() {
    let of = |value: &str| local("", "s: Slice<u32>, n: i64", value);
    let bytes = HirTy::Slice(Box::new(HirTy::U8));
    assert_eq!(of("os.argv(n)"), bytes);
    assert_eq!(of("os.env(n)"), bytes);
    assert_eq!(of("slice.get(s, 0)"), HirTy::U32);
    assert_eq!(of("mem.take::<u16>(n)"), HirTy::U16);
    assert_eq!(
        of("mem.slice::<u16>(n, n)"),
        HirTy::Slice(Box::new(HirTy::U16))
    );
    for value in [
        "os.nope()",
        "slice.get(q, 0)",
        "[os.nope()]",
        "-os.nope()",
        "os.nope() + 1",
    ] {
        assert!(unknown(&of(value)), "{value}");
    }
}
