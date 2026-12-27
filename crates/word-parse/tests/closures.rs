use word_ast::*;
use word_parse::{Parser, MAX_PARSE_DEPTH};
use word_surface::{desugar_with_try, program_has_control_exprs, resolve_surface};

fn parse(text: &str) -> Result<Program, String> {
    Parser::from_snapshot(&SourceSnapshot::new(17, text))?.parse_program()
}

fn expr(text: &str) -> Result<Expr, String> {
    Parser::from_snapshot(&SourceSnapshot::new(17, text))?.parse_complete_expr()
}

#[test]
fn move_identifier_preserves_infix_operators_in_its_scope() {
    let p = parse("fn either(move: bool, b: bool) -> bool { ret move || b }
                   fn bits(y: i64, z: i64) -> i64 { let move = 3; ret move | y | z }
                   fn outer() -> bool { let f = |move: bool| move || true; let g = move || f(false); ret g() }").unwrap();
    let StmtKind::Return(either) = &p.functions[0].body[0].kind else {
        panic!()
    };
    assert!(matches!(either.kind, ExprKind::BinOp(BinOp::Or, ..)));
    let StmtKind::Return(bits) = &p.functions[1].body[1].kind else {
        panic!()
    };
    assert!(matches!(bits.kind, ExprKind::BinOp(BinOp::BitOr, ..)));
    let StmtKind::Let { value: f, .. } = &p.functions[2].body[0].kind else {
        panic!()
    };
    let StmtKind::Let { value: g, .. } = &p.functions[2].body[1].kind else {
        panic!()
    };
    assert_eq!(f.to_source(), "|move: bool| (move || true)");
    assert_eq!(g.to_source(), "move || f(false)");
}

#[test]
fn callback_shorthand_requires_a_generic_parameter_scope() {
    for source in [
        r#"extern "C" fn apply(f: fn(i64) -> i64);"#,
        "iface Mapper { fn apply(view self, f: fn(i64) -> i64); }",
        "fn factory() -> fn(i64) -> i64 {}",
    ] {
        assert!(parse(source).is_err(), "{source}");
    }
}

#[test]
fn callable_bounds_keep_modes_ranges_effects_and_legacy_interfaces() {
    let p = parse("fn apply<T: Copy + Fn + FnMut<T> + pkg::FnOnce, F: Fn(view T, inout i64{-9..-1}, own u64{0..=18446744073709551615}) -> i64{-9223372036854775808..=0} eff { io.read, net }, G: FnMut() -> (), H: FnOnce(T) -> T>() {}").unwrap();
    let bs = &p.functions[0].type_bounds;
    let interfaces: Vec<_> = bs[0]
        .1
        .iter()
        .map(|b| b.interface().unwrap().iface.as_str())
        .collect();
    assert_eq!(interfaces, ["Copy", "Fn", "FnMut", "pkg::FnOnce"]);
    assert_eq!(
        bs[0].1[2].interface().unwrap().args,
        [Type::TypeParam("T".into())]
    );
    let f = bs[1].1[0].callable().unwrap();
    assert_eq!(f.kind, CallableKind::Fn);
    assert_eq!(
        f.inputs.iter().map(|p| p.ownership).collect::<Vec<_>>(),
        [Ownership::View, Ownership::Inout, Ownership::Own]
    );
    assert_eq!(f.inputs[0].ty, Type::TypeParam("T".into()));
    assert_eq!(
        f.inputs[1].refinement,
        Some(CallableRange {
            lower: -9,
            upper: -1,
            upper_closed: false
        })
    );
    assert_eq!(f.inputs[2].refinement.unwrap().upper, i128::from(u64::MAX));
    assert_eq!(
        f.result.refinement,
        Some(CallableRange {
            lower: i128::from(i64::MIN),
            upper: 0,
            upper_closed: true
        })
    );
    assert_eq!(f.allowed_effects, ["io.read", "net"]);
    let g = bs[2].1[0].callable().unwrap();
    assert_eq!(g.kind, CallableKind::FnMut);
    assert!(g.inputs.is_empty() && g.allowed_effects.is_empty());
    assert_eq!(bs[3].1[0].callable().unwrap().kind, CallableKind::FnOnce);
}

#[test]
fn callable_refinements_require_two_fixed_integer_literals() {
    for r in [
        "..1",
        "0..",
        "n..4",
        "0..=m",
        "0..=x.y",
        "0..f()",
        "0..=1+2",
        "v > 0",
        "2..2",
        "2..=1",
        "0..=9223372036854775808",
    ] {
        for text in [
            format!("fn f<F: Fn(i64{{{r}}}) -> i64>() {{}}"),
            format!("fn f<F: Fn() -> i64{{{r}}}>() {{}}"),
            format!("fn f() {{ let a = |x: i64{{{r}}}| x }}"),
            format!("fn f() {{ let a = || -> i64{{{r}}} {{ ret 0 }} }}"),
        ] {
            assert!(parse(&text).is_err(), "{text}");
        }
    }
    assert!(parse("fn f<F: Fn(bool{0..1}) -> i64>() {}").is_err());
}

#[test]
fn closure_source_round_trips_typed_parameters_and_blocks() {
    for text in [
        "move |view x: i64{-2..=1}, inout y: i64| -> i64{-4..5} { let z: i64 = (x | y); y = z; ret y }",
        "|x: bool, y| -> bool (x || y)",
        "|| move |x| if x { f()? } else { g() }",
        "|x| { match x { .Some(v) => { ret v }, _ => { ret 0 } } }",
        "move || -> () {}",
        r#"|| { ret "a\"b\\c\n" }"#,
        "|| if true {} else {}",
    ] {
        let rendered = expr(text).unwrap().to_source();
        assert_eq!(rendered, text);
        assert_eq!(expr(&rendered).unwrap().to_source(), rendered);
    }
    assert!(
        matches!(expr("move(1)").unwrap().kind, ExprKind::Call {callee,..} if callee == "move")
    );
    assert!(
        matches!(expr("a | b || c").unwrap().kind, ExprKind::BinOp(BinOp::Or, left, _) if matches!(left.kind, ExprKind::BinOp(BinOp::BitOr, ..)))
    );
    assert!(expr("|x, x| x").is_err());
    let deep = format!("{}0", "|| ".repeat(MAX_PARSE_DEPTH + 1));
    assert!(expr(&deep).unwrap_err().contains("depth"));
}

#[test]
fn closure_control_and_origins_stay_with_innermost_owner() {
    let text =
        "fn f() { run(move |x: i64| { let g = || fetch(x)?; ret if x == 0 { g() } else { x } }) }";
    let mut p = parse(text).unwrap();
    assert!(p.has_generics());
    resolve_surface(&mut p).unwrap();
    assert!(!program_has_control_exprs(&p));
    desugar_with_try(&mut p, &[]).unwrap();
    let [Stmt {
        kind:
            StmtKind::Expr(Expr {
                kind: ExprKind::Call { args, .. },
                ..
            }),
        ..
    }] = p.functions[0].body.as_slice()
    else {
        panic!()
    };
    let ExprKind::Closure(outer) = &args[0].kind else {
        panic!()
    };
    assert_eq!(
        outer.origin,
        Span::with_file(17, 1, text.find("move").unwrap() + 1)
    );
    assert_eq!(
        outer.params[0].origin,
        Span::with_file(17, 1, text.find("x:").unwrap() + 1)
    );
    let ClosureBody::Block(body) = &outer.body else {
        panic!()
    };
    let StmtKind::Let { value, .. } = &body[0].kind else {
        panic!()
    };
    let ExprKind::Closure(inner) = &value.kind else {
        panic!()
    };
    assert!(
        matches!(&inner.body, ClosureBody::Expr(Expr {kind: ExprKind::Try(_), span}) if span.col == text.find('?').unwrap()+1)
    );
    assert!(matches!(
        &body[1].kind,
        StmtKind::Return(Expr {
            kind: ExprKind::IfExpr { .. },
            ..
        })
    ));
}

#[test]
fn closure_parameters_and_result_shadow_outer_types() {
    let mut p = parse("enum Answer { Yes, No } fn f(x: i64) -> i64 { let g = |x: Slice<u8>| -> Answer { if x.is_empty() { ret .No } ret .Yes }; ret x }").unwrap();
    resolve_surface(&mut p).unwrap();
    let StmtKind::Let { value, .. } = &p.functions[0].body[0].kind else {
        panic!()
    };
    assert_eq!(
        value.to_source(),
        "|x: Slice<u8>| -> Answer { if (slice.len(x) == 0) { ret Answer::No }; ret Answer::Yes }"
    );
    assert!(matches!(&p.functions[0].body[1].kind, StmtKind::Return(e) if e.to_source()=="x"));
}

#[test]
fn callback_context_selects_methods_and_variants_without_overwriting_annotations() {
    let mut p = parse(
        "enum Answer { Yes, No }
        fn run<T, F: Fn(T) -> Answer>(f: F, item: T) -> Answer { ret f(item) }
        fn f(x: i64, bytes: Slice<u8>) -> Answer {
            ret run(|x| if x.is_empty() { .No } else { .Yes }, bytes)
        }",
    )
    .unwrap();
    resolve_surface(&mut p).unwrap();
    let StmtKind::Return(Expr {
        kind: ExprKind::Call { args, .. },
        ..
    }) = &p.functions[1].body[0].kind
    else {
        panic!()
    };
    assert_eq!(
        args[0].to_source(),
        "|x| if (slice.len(x) == 0) { Answer::No } else { Answer::Yes }"
    );
}

#[test]
fn move_as_an_operand_and_range_loops_in_typed_bodies_are_unambiguous() {
    assert!(matches!(
        expr("move | mask").unwrap().kind,
        ExprKind::BinOp(BinOp::BitOr, ..)
    ));
    expr("|| -> i64 { reset(); for i in 0..2 { run(i) } ret 1 }").unwrap();
}

#[test]
fn interface_methods_and_callable_arguments_use_distinct_bounds() {
    let mut p = parse("enum Key { Tag }
        iface Fn<T> { fn get(view self, value: T) -> T; }
        fn call(x: i64) -> i64 { ret x }
        fn dispatch<A: Copy + Fn<i64>, F: Fn(Key) -> i64>(a: A, call: F) -> i64 { ret a.get(call(.Tag)) }").unwrap();
    resolve_surface(&mut p).unwrap();
    let StmtKind::Return(value) = &p.functions[1].body[0].kind else {
        panic!()
    };
    assert_eq!(
        value.to_source(),
        "__iface::Fn::get::<A, i64>(a, call(Key::Tag))"
    );
}
