use word_ast::{BinOp, BoundLit, Expr, ExprKind, Program, SourceSnapshot, StmtKind, Subject};
use word_parse::lexer::{tokenize, tokenize_with_ranges, TokenKind};
use word_parse::Parser;

fn parse(text: &str) -> Result<Program, String> {
    Parser::new(tokenize(text)?).parse_program_raw()
}

fn refinement(expr: &Option<Expr>) -> &Expr {
    expr.as_ref().unwrap()
}

#[test]
fn subjects_keep_written_bounds_in_each_position() {
    let program = parse(
        "fn read(v: i64, view xs: Slice<i64>, i: i64{v..xs.len}) -> i64{0..=v}
         req v >= 0 {
             let x: i64{-1..v} = 0
             let y: i64{0..=x} = match i { 0 => 0, _ => x }
             ret y
         }",
    )
    .unwrap();
    let f = &program.functions[0];
    let param = refinement(&f.params[2].refinement);
    let range = param.range_spec().unwrap();
    assert_eq!(range.subject, Subject::Param(()));
    assert!(!range.upper_closed);
    assert!(matches!(&range.lower.kind, ExprKind::Var(name) if name == "v"));
    assert_eq!(range.upper.to_source(), "xs.len");
    let ret = refinement(&f.ret_refinement).range_spec().unwrap();
    assert_eq!(ret.subject, Subject::Return(()));
    assert!(ret.upper_closed);
    assert_eq!(ret.upper.to_source(), "v");
    assert_ne!(range.origin, ret.origin);
    assert_eq!(f.requires.len(), 1);
    for (stmt, text) in f.body.iter().zip(["-1..v", "0..=x"]) {
        let (StmtKind::Let {
            refinement: Some(pred),
            ..
        }
        | StmtKind::LetMatch {
            refinement: Some(pred),
            ..
        }) = &stmt.kind
        else {
            panic!()
        };
        assert_eq!(pred.range_spec().unwrap().subject, Subject::Binding(()));
        assert_eq!(pred.to_source(), text);
    }
}

#[test]
fn aliases_are_closed_at_definition_without_capturing_v() {
    let source = "fn early(v: i64, x: Count{0..v}) -> Small { ret x }
                  type Small = Count{v >= 0}
                  type Count = u8{v..=conf::LIMIT}
                  const v: i64 = 1";
    let mut parser = Parser::new(tokenize(source).unwrap());
    parser.bind_module_consts([("conf::LIMIT".into(), ExprKind::Int(10))]);
    let program = parser.parse_program_raw().unwrap();
    let f = &program.functions[0];
    let combined = refinement(&f.params[1].refinement);
    assert!(combined.has_range());
    assert_eq!(combined.to_source(), "(1..=10 && 0..v)");
    let ExprKind::BinOp(BinOp::And, alias, written) = &combined.kind else {
        panic!()
    };
    assert_eq!(alias.range_spec().unwrap().subject, Subject::AliasParam);
    assert_eq!(written.range_spec().unwrap().subject, Subject::Param(()));
    assert_eq!(
        refinement(&f.ret_refinement).to_source(),
        "(1..=10 && (v >= 0))"
    );
    for bound in ["v", "n", "conf::UNKNOWN", "xs.len"] {
        let src = format!("type T = i64{{0..{bound}}} fn f(n: i64, x: T) {{}}");
        assert!(parse(&src).is_err(), "{src}");
    }
    let f = parse("fn f(a: i64{pkg::LOW..pkg::HIGH}, b: i64{0..cfg.data.count}) {}").unwrap();
    let params = &f.functions[0].params;
    assert_eq!(
        refinement(&params[0].refinement).to_source(),
        "pkg::LOW..pkg::HIGH"
    );
    assert_eq!(
        refinement(&params[1].refinement).to_source(),
        "0..cfg.data.count"
    );
}

#[test]
fn full_fixed_width_domains_and_singletons_are_exact() {
    for (ty, lo, hi) in [
        ("i8", "-128", "127"),
        ("u8", "0", "255"),
        ("i16", "-32768", "32767"),
        ("u16", "0", "65535"),
        ("i32", "-2147483648", "2147483647"),
        ("u32", "0", "4294967295"),
        ("i64", "-9223372036854775808", "9223372036854775807"),
        ("u64", "0", "18446744073709551615"),
    ] {
        for start in [lo, hi] {
            let text = format!("{start}..={hi}");
            let p = parse(&format!("type A = {ty}{{{text}}}")).unwrap();
            let pred = refinement(&p.type_aliases[0].refinement);
            assert_eq!(pred.to_source(), text);
        }
    }
    for upper in ["18_446_744_073_709_551_615", "0xffffffffffffffff"] {
        let source = format!("fn f(x: u64{{9223372036854775808..={upper}}}) {{}}");
        let (tokens, ranges) = tokenize_with_ranges(&source, 7).unwrap();
        let at = tokens
            .iter()
            .position(|t| t.kind == TokenKind::WideMagnitude(u64::MAX))
            .unwrap();
        assert_eq!(&source[ranges[at].start..ranges[at].end], upper);
        let p = parse(&source).unwrap();
        let spec = refinement(&p.functions[0].params[0].refinement)
            .range_spec()
            .unwrap();
        assert!(matches!(
            spec.lower.kind,
            ExprKind::SpecInt(BoundLit(9223372036854775808))
        ));
        assert!(matches!(
            spec.upper.kind,
            ExprKind::SpecInt(BoundLit(18446744073709551615))
        ));
        for prefix in ["", "-"] {
            assert!(parse(&format!("fn f() {{ let n = {prefix}{upper} }}")).is_err());
        }
    }
}

#[test]
fn invalid_ranges_fail_at_the_source() {
    for ty in [
        "u8{0..0}",
        "i16{3..=2}",
        "u8{-1..2}",
        "i8{-129..0}",
        "u8{0..256}",
        "i64{-9223372036854775809..1}",
        "i64{0..9223372036854775808}",
        "u64{0..=18446744073709551616}",
        "usize{0..1}",
        "bool{0..1}",
        "f64{0..1}",
        "i64{..1}",
        "i64{0..}",
        "i64{0..1..2}",
        "i64{1.0..2}",
        "i64{0..1.0}",
        "i64{0..f()}",
        "i64{get()..1}",
        "i64{0..a[1]}",
        "i64{0..a.len()}",
        "i64{n+1..m}",
        "i64{0..n-1}",
        "i64{0..-n}",
        "i64{0..(n)}",
        "[i64{0..1}; 2]",
        "Slice<i64{0..1}>",
    ] {
        let error = parse(&format!("fn f(\nx: {ty}) {{}}")).unwrap_err();
        assert!(error.starts_with("line 2:"), "{ty}: {error}");
    }
    for src in [
        "struct S { a: i64{1..1} }",
        "enum S { A(i64{0..1}) }",
        "struct G<T> { a: T } fn f(a: G<i64{0..1}>) {}",
        "type Small = i64{0..1} fn f(a: [Small; 1]) {}",
        "const N: u8 = 2 type Small = i64{2..N}",
        "const N: bool = true type Small = i64{0..N}",
        "const N: usize = 3 type Small = i64{0..N}",
        "const N: u64 = 3 type Small = u64{0..N.len}",
        "fn f(x: u64{v <= 18446744073709551615}) {}",
    ] {
        assert!(parse(src).is_err(), "{src}");
    }
}

#[test]
fn tracked_bounds_survive_forward_alias_expansion() {
    let source = SourceSnapshot::new(
        7,
        "fn f(view a: Slice<i64>, x: N{0..a.len}) -> i64{-2..=4} {
            let n: u64{0..=18_446_744_073_709_551_615} = 1
            ret x
        }
        type N = i64{-2..4}",
    );
    let mut parser = Parser::from_snapshot(&source).unwrap();
    let p = parser.parse_program_raw().unwrap();
    let table = parser.origins().unwrap();
    let f = &p.functions[0];
    let ExprKind::BinOp(BinOp::And, alias, param) = &refinement(&f.params[1].refinement).kind
    else {
        panic!()
    };
    let StmtKind::Let {
        refinement: Some(local),
        ..
    } = &f.body[0].kind
    else {
        panic!()
    };
    assert_eq!(param.range_spec().unwrap().origin.source_item, (7, 0));
    assert_eq!(
        alias.range_spec().unwrap().origin,
        refinement(&p.type_aliases[0].refinement)
            .range_spec()
            .unwrap()
            .origin,
    );
    for (pred, text, lo, hi) in [
        (alias.as_ref(), "{-2..4}", "-2", "4"),
        (param.as_ref(), "{0..a.len}", "0", "a.len"),
        (refinement(&f.ret_refinement), "{-2..=4}", "-2", "4"),
        (
            local,
            "{0..=18_446_744_073_709_551_615}",
            "0",
            "18_446_744_073_709_551_615",
        ),
    ] {
        let origin = pred.range_spec().unwrap().origin;
        assert_eq!(source.slice(table.range(&origin).unwrap()), Some(text));
        for (i, bound) in [(0, lo), (1, hi)] {
            let mut key = origin.clone();
            key.lexical_child_path.push(i);
            assert_eq!(source.slice(table.range(&key).unwrap()), Some(bound));
        }
    }
}

#[test]
fn return_braces_predicates_loops_and_floats_remain_distinct() {
    let p = parse(
        "fn f(x: i64{v >= 0}) -> i64 {ret >= 0} {
           for i in 0..=x { let k: i64{0..=i} = i }
           ret 0
        }
        fn g() -> f64 { for i in 0..3 {} ret 1.2e-3 }",
    )
    .unwrap();
    let f = &p.functions[0];
    assert_eq!(refinement(&f.params[0].refinement).to_source(), "(v >= 0)");
    assert_eq!(refinement(&f.ret_refinement).to_source(), "(ret >= 0)");
    assert!(p.functions[1].ret_refinement.is_none());
}

#[test]
fn grouping_a_control_expression_keeps_nested_range_locations() {
    let source = SourceSnapshot::new(
        9,
        "fn f() -> i64 { ret (if true { let n: i64{0..3} = 1; n } else { 0 }) + 1 }",
    );
    let mut parser = Parser::from_snapshot(&source).unwrap();
    let p = parser.parse_program_raw().unwrap();
    let StmtKind::Return(value) = &p.functions[0].body[0].kind else {
        panic!()
    };
    let ExprKind::BinOp(BinOp::Add, left, _) = &value.kind else {
        panic!()
    };
    let ExprKind::IfExpr { then_body, .. } = &left.kind else {
        panic!()
    };
    let StmtKind::Let {
        refinement: Some(pred),
        ..
    } = &then_body[0].kind
    else {
        panic!()
    };
    let site = pred.range_spec().unwrap().origin;
    assert_eq!(
        parser
            .origins()
            .unwrap()
            .range(&site)
            .and_then(|r| source.slice(r)),
        Some("{0..3}")
    );
}

#[test]
fn interface_return_ranges_allow_omitted_semicolons() {
    let p = parse(
        "iface I {
        fn read(x: i64{0..5}) -> i64{0..4}
        fn count() -> u8{0..=255}
    }",
    )
    .unwrap();
    for method in &p.ifaces[0].methods {
        assert_eq!(
            refinement(&method.ret_refinement)
                .range_spec()
                .unwrap()
                .subject,
            Subject::Return(())
        );
    }
}

#[test]
fn nested_braces_do_not_turn_a_predicate_into_a_range() {
    let p =
        parse("fn f(x: i64{if true { let j: i64{0..1} = 0; j == v } else { v == 1 }}) {}").unwrap();
    assert!(matches!(
        refinement(&p.functions[0].params[0].refinement).kind,
        ExprKind::IfExpr { .. }
    ));
}

#[test]
fn unresolved_alias_constants_remain_in_definition_scope() {
    for (ty, expr) in [
        ("u64", "9223372036854775807 * 2 + 1"),
        ("u64", "1 << 63"),
        ("i64", "max(1,3)"),
    ] {
        let p = parse(&format!(
            "fn f(limit: i64, x: A) -> A {{ ret x }}
            type A = {ty}{{0..=limit}} const limit: {ty} = {expr}"
        ))
        .unwrap();
        let range = refinement(&p.functions[0].params[1].refinement)
            .range_spec()
            .unwrap();
        assert_eq!(range.subject, Subject::AliasParam);
        assert!(matches!(&range.upper.kind, ExprKind::Var(n) if n == "limit"));
    }
    let mut module = Parser::new(tokenize("type Large = u64{M..=pkg::MAX}").unwrap());
    module.bind_module_const_names(["M".into(), "pkg::MAX".into()]);
    module.parse_program().unwrap();
    let mut client = Parser::with_known_types(
        tokenize("fn f(x: Large) {}").unwrap(),
        [("Large".into(), module.bound_alias("Large").unwrap().clone())].into(),
        Default::default(),
        Default::default(),
    );
    client.bind_module_consts([("M".into(), ExprKind::Int(0))]);
    let p = client.parse_program_raw().unwrap();
    assert_eq!(
        refinement(&p.functions[0].params[0].refinement).to_source(),
        "M..=pkg::MAX"
    );
}

#[test]
fn field_ranges_are_positional_and_keep_distinct_origins() {
    let src = SourceSnapshot::new(
        9,
        "struct Limit { min: i64{-4..0}, label: bool, max: u64{0..=18446744073709551615} = 1 }",
    );
    let mut parser = Parser::from_snapshot(&src).unwrap();
    let p = parser.parse_program_raw().unwrap();
    let s = &p.structs[0];
    assert_eq!(s.fields.len(), s.field_ranges.len());
    assert!(s.field_ranges[1].is_none());
    let lo = refinement(&s.field_ranges[0]).range_spec().unwrap();
    let hi = refinement(&s.field_ranges[2]).range_spec().unwrap();
    assert_eq!(lo.subject, Subject::Binding(()));
    assert_eq!(hi.subject, Subject::Binding(()));
    assert_ne!(lo.origin, hi.origin);
    assert_eq!(lo.lower.to_source(), "-4");
    assert_eq!(hi.upper.to_source(), u64::MAX.to_string());
    assert_eq!(refinement(&s.defaults[2]).to_source(), "1");
    for text in ["i64{v > 0}", "i64{3..2}", "u8{0..256}", "bool{0..1}"] {
        assert!(parse(&format!("struct S {{ f: {text} }}")).is_err());
    }
}
