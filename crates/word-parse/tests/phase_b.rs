use word_ast::*;
use word_parse::Parser;
use word_surface::{program_has_control_exprs, resolve_surface};

fn parse(source: &str) -> Result<Program, String> {
    Parser::from_snapshot(&SourceSnapshot::new(23, source))?.parse_program_raw()
}

fn resolved(source: &str) -> Program {
    let mut program = parse(source).unwrap();
    resolve_surface(&mut program).unwrap();
    program
}

#[test]
fn borrowed_bindings_and_nested_writes_preserve_places() {
    let p = parse(
        "struct Lexer { src: view Slice<u8>, pos: i64 }
        fn update(inout a: Lexer, i: i64) {
            let view r = a.src
            let inout slot = a.src[i]
            slot = 1
            a.pos = 1
            r[i].x = 1
            a.src[i] = 2
            xs[i].children[j][k].key = 3
        }",
    )
    .unwrap();
    assert_eq!(p.structs[0].view_fields, ["src"]);
    assert_eq!(p.structs[0].fields[0].1, Type::Slice(Box::new(Type::U8)));
    let body = &p.functions[0].body;
    assert!(matches!(
        body[0].kind,
        StmtKind::Let {
            ownership: Ownership::View,
            ..
        }
    ));
    assert!(matches!(
        body[1].kind,
        StmtKind::Let {
            ownership: Ownership::Inout,
            ..
        }
    ));
    assert!(matches!(body[2].kind, StmtKind::Assign { .. }));
    assert!(matches!(body[3].kind, StmtKind::FieldAssign { .. }));
    assert!(matches!(body[4].kind, StmtKind::IndexAssign { .. }));
    for (stmt, path) in body[5..]
        .iter()
        .zip(["a.src[i]", "xs[i].children[j][k].key"])
    {
        let StmtKind::PlaceAssign { target, .. } = &stmt.kind else {
            panic!()
        };
        assert_eq!(target.to_source(), path);
    }
    for invalid in ["make()[i]", "a[i].take().x", "a[i] + b"] {
        assert!(parse(&format!("fn f() {{ {invalid} = 1 }}")).is_err());
    }
}

#[test]
fn inout_arms_and_tuple_projections_round_trip() {
    let src = "|| { match inout x { .Pair(a, b) => { a.data[i] = b }, _ => {} }; let z = match inout y { .Some(v) => { v }, _ => { 0 } } }";
    let e = Parser::from_snapshot(&SourceSnapshot::new(1, src))
        .unwrap()
        .parse_complete_expr()
        .unwrap();
    assert_eq!(e.to_source(), src);
    let ExprKind::Closure(c) = e.kind else {
        panic!()
    };
    let ClosureBody::Block(body) = c.body else {
        panic!()
    };
    let StmtKind::Match { arms, .. } = &body[0].kind else {
        panic!()
    };
    assert!(arms.iter().all(|arm| arm.inout));
    assert!(arms[0].body[..2].iter().all(|s| matches!(
        s.kind,
        StmtKind::Let {
            ownership: Ownership::Inout,
            ..
        }
    )));
    let StmtKind::LetMatch { arms, .. } = &body[1].kind else {
        panic!()
    };
    assert!(arms.iter().all(|arm| arm.inout));
    let p = parse("fn f(inout: i64) { let inout = 1; match inout { _ => {} } }").unwrap();
    assert!(matches!(&p.functions[0].body[1].kind, StmtKind::Match {arms,..} if !arms[0].inout));
}

#[test]
fn unsigned_extrema_do_not_wrap() {
    let p = parse(
        "const HI: u64 = 0xffff_ffff_ffff_ffff
        const TABLE: [u64; 2] = [9223372036854775808, HI]
        fn high() -> u64 {
            let n: u64 = 18_446_744_073_709_551_615
            let signed = bits_u64_to_i64(n)
            ret bits_i64_to_u64(signed)
        }
        fn mid() -> u64 { ret 9223372036854775808 }
        fn min() -> i64 { ret -9223372036854775808 }",
    )
    .unwrap();
    assert!(matches!(
        p.consts[0].value.kind,
        ExprKind::SpecInt(BoundLit(18446744073709551615))
    ));
    let ExprKind::ArrayLit(es) = &p.consts[1].value.kind else {
        panic!()
    };
    assert_eq!(es[0].to_source(), "9223372036854775808");
    assert!(
        matches!(&p.functions[0].body[2].kind, StmtKind::Return(Expr {kind: ExprKind::Call {callee,..},..}) if callee == "bits_i64_to_u64")
    );
    assert!(matches!(
        p.functions[1].body[0].kind,
        StmtKind::Return(Expr {
            kind: ExprKind::SpecInt(BoundLit(9223372036854775808)),
            ..
        })
    ));
    assert!(matches!(
        p.functions[2].body[0].kind,
        StmtKind::Return(Expr {
            kind: ExprKind::Int(i64::MIN),
            ..
        })
    ));
    for bad in [
        "fn f() -> i64 { ret 9223372036854775808 }",
        "const N: i64 = 9223372036854775808",
        "fn f() { let n: i64 = 0xffffffffffffffff }",
        "fn f() -> i64 { ret -9223372036854775809 }",
        "const N: u64 = 18446744073709551616",
        "const N: u64 = 0x10000000000000000",
    ] {
        assert!(parse(bad).is_err(), "{bad}");
    }
}

#[test]
fn string_additions_and_printing_lower_only_for_strings() {
    let mut p = resolved(
        r#"struct String { n: i64 }
        fn string_as_slice(view a: String) -> Slice<u8> { ret "" }
        fn string_concat(view a: String, view b: String) -> String { ret String { n: 0 } }
        fn string_concat_bytes(view a: String, view b: Slice<u8>) -> String { ret String { n: 0 } }
        fn f(view a: String, view b: String, bytes: Slice<u8>) {
            let s = a + b + "!"
            io.println(s)
            io.println(a + bytes)
            io.println(bytes)
            let n = a.n + b.n
        }"#,
    );
    resolve_surface(&mut p).unwrap();
    let body = &p.functions[3].body;
    let StmtKind::Let { value, .. } = &body[0].kind else {
        panic!()
    };
    assert_eq!(
        value.to_source(),
        r#"string_concat_bytes(string_concat(a, b), "!")"#
    );
    for (s, expected) in body[1..4].iter().zip([
        "io.println(string_as_slice(s))",
        "io.println(string_as_slice(string_concat_bytes(a, bytes)))",
        "io.println(bytes)",
    ]) {
        let StmtKind::Expr(value) = &s.kind else {
            panic!()
        };
        assert_eq!(value.to_source(), expected);
    }
    assert!(matches!(
        body[4].kind,
        StmtKind::Let {
            value: Expr {
                kind: ExprKind::BinOp(BinOp::Add, ..),
                ..
            },
            ..
        }
    ));
}

#[test]
fn collection_loop_evaluates_chains_once_and_bounds_the_index() {
    let p = resolved(
        "struct Vec<T> { items: Slice<T> }
        impl<T> Vec<T> {
            fn map<U, F: Fn(view T) -> U eff { mem }>(view self, f: F) -> Vec<U> {}
            fn filter<F: Fn(view T) -> bool eff { mem }>(view self, f: F) -> Vec<T> {}
            fn as_slice(view self) -> Slice<T> { ret self.items }
        }
        fn run(view xs: Vec<i64>, ys: Slice<i64>, zs: [i64; 3]) {
            for x in xs.map(|n| wrapping_sub(n, 1)).filter(|n| n > 0) { if x == 2 { continue } }
            for y in ys { visit(y) }
            for z in zs { visit(z) }
        }",
    );
    let loops = &p.functions.last().unwrap().body;
    assert_eq!(loops.len(), 3);
    for (i, stmt) in loops.iter().enumerate() {
        let StmtKind::If {
            then_body: scope, ..
        } = &stmt.kind
        else {
            panic!()
        };
        let StmtKind::Let { value, .. } = &scope[0].kind else {
            panic!()
        };
        let source = value.to_source();
        if i == 0 {
            assert_eq!(source.matches("Vec__m_map(").count(), 1);
            assert_eq!(source.matches("Vec__m_filter(").count(), 1);
        } else {
            assert_eq!(
                source,
                if i == 1 {
                    "ys"
                } else {
                    "slice.from_array(zs, 0, 3)"
                }
            );
        }
        let StmtKind::If { then_body, .. } = &scope.last().unwrap().kind else {
            panic!()
        };
        let StmtKind::While {
            cond,
            decreases: Some(dec),
            body,
            ..
        } = &then_body.last().unwrap().kind
        else {
            panic!()
        };
        assert!(matches!(cond.kind, ExprKind::BinOp(BinOp::Lt, ..)));
        assert!(matches!(dec.kind, ExprKind::BinOp(BinOp::Sub, ..)));
        assert!(body.iter().any(|s| matches!(&s.kind,StmtKind::Let {name, value: Expr {kind: ExprKind::Index(..),..},..} if name == ["x","y","z"][i])));
    }
}

#[test]
fn nested_place_control_flow_preserves_index_order() {
    let p = resolved(
        "fn f(inout xs: [[i64; 3]; 3], b: bool) {
        xs[first()][if b { 1 } else { 2 }] = if b { 7 } else { 8 }
    }",
    );
    assert!(!program_has_control_exprs(&p));
    let body = &p.functions[0].body;
    assert!(matches!(&body[0].kind,StmtKind::Let {value, ..} if value.to_source() == "first()"));
    assert!(
        matches!(&body.last().unwrap().kind, StmtKind::PlaceAssign {target, ..} if target.to_source().starts_with("xs["))
    );
}
