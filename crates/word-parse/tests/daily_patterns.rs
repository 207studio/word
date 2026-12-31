use word_ast::{Expr, ExprKind, SourceSnapshot, StmtKind, PATTERN_GUARD};
use word_parse::lexer::{tokenize, TokenKind};
use word_parse::Parser;

fn parser(text: &str) -> Parser {
    Parser::from_snapshot(&SourceSnapshot::new(3, text)).unwrap()
}

#[test]
fn payload_literals_and_nested_guards_survive_parsing() {
    let expr = parser(
        "match r {
            .Ok(56) => 1, .Ok(-1) => 2, .Ok(_) => 3,
            .Err(.BadChar(i)) if i > 0 => i,
            Result::Err(ErrKind::BadChar(_)) => 4, .Err(.Overflow) => 5
        }",
    )
    .parse_complete_expr()
    .unwrap();
    let ExprKind::MatchExpr { arms, .. } = expr.kind else {
        panic!()
    };
    fn payload(pattern: &Expr) -> &Expr {
        let ExprKind::EnumVariant {
            payload: Some(p), ..
        } = &pattern.kind
        else {
            panic!()
        };
        p
    }
    let arg = |index: usize| payload(arms[index].pattern.as_ref().unwrap());
    assert_eq!(arg(0).pattern_integer(), Some(56));
    assert_eq!(arg(1).pattern_integer(), Some(-1));
    assert!(matches!(&arg(2).kind, ExprKind::Var(n) if n == "_"));
    assert!(matches!(&payload(arg(3)).kind, ExprKind::Var(n) if n == "i"));
    assert!(matches!(&arms[3].body[0].kind, StmtKind::Let { name, .. } if name == PATTERN_GUARD));
    assert!(
        matches!(&arg(4).kind, ExprKind::EnumVariant { enum_name, variant, .. }
        if enum_name == "ErrKind" && variant == "BadChar")
    );
    assert!(arg(4).pattern_bindings().is_empty());
    assert!(
        matches!(&arg(5).kind, ExprKind::EnumVariant { variant, payload: None, .. }
        if variant == "Overflow")
    );
}

const PAYLOAD_TYPES: &str = "
    enum Result<T, E> { Ok(T), Err(E) }
    enum Option<T> { Some(T), None }
";

#[test]
fn guarded_enum_fallback_keeps_payload_patterns_until_surface_resolution() {
    for (pattern, guard, names) in [
        (".Some(v)", "v.len() > 2", &["v"][..]),
        (".Err(b)", "box_gt10(b)", &["b"]),
        (".Ok(s)", "s.len() > 3", &["s"]),
        (".Pair((a, b))", "a.len() > b.len()", &["a", "b"]),
    ] {
        let source =
            format!("match next() {{ {pattern} if {guard} => 1, other => use_it(other) }}");
        let parsed = parser(&source).parse_complete_expr().unwrap();
        let ExprKind::MatchExpr { arms, .. } = &parsed.kind else {
            panic!()
        };
        let StmtKind::Let { name, value, .. } = &arms[0].body[0].kind else {
            panic!()
        };
        assert_eq!(value.to_source(), "next()");
        let StmtKind::Expr(Expr {
            kind: ExprKind::MatchExpr { scrutinee, arms },
            ..
        }) = &arms[0].body[1].kind
        else {
            panic!()
        };
        assert_eq!(scrutinee.to_source(), *name);
        let bindings = arms[0].pattern.as_ref().unwrap().pattern_bindings();
        assert!(bindings.iter().map(|(n, _)| *n).eq(names.iter().copied()));
        assert!(
            matches!(&arms[0].body[0].kind, StmtKind::Let { name, .. } if name == PATTERN_GUARD)
        );
        assert!(
            matches!(&arms[1].body[0].kind, StmtKind::Let { name: n, value, .. }
            if n == "other" && value.to_source() == *name)
        );
    }
}

#[test]
fn guarded_whole_enum_binding_does_not_complete_coverage() {
    let source = "enum E { A(i64), B }
        fn f(own e: E, ok: bool) {
            match e { E::A(v) if v > 0 => {} other if ok => {} }
        }";
    let error = parser(source).parse_program().unwrap_err();
    assert!(error.contains("E_NON_EXHAUSTIVE_MATCH"), "{error}");
    assert!(!error.contains("word_local_subject_"), "{error}");
}

#[test]
fn statements_and_values_share_payload_pattern_compilation() {
    let src = include_str!("payload_patterns.word").replace("use std_core::*;", PAYLOAD_TYPES);
    let program = parser(&src).parse_program().unwrap();
    assert!(!word_surface::program_has_control_exprs(&program));
}

#[test]
fn payload_errors_report_coverage_and_type_without_temporaries() {
    for (arms, code) in [
        (
            ".Ok(_) => 0, .Err(.BadChar(i)) => i",
            "E_NON_EXHAUSTIVE_MATCH: missing match case '.Overflow'",
        ),
        (
            ".Ok(_) => 0, .Err(.BadChar(i)) if i > 0 => i, .Err(.Overflow) => 1",
            "E_NON_EXHAUSTIVE_MATCH",
        ),
        (".Ok(56) => 0, .Err(_) => 1", "E_NON_EXHAUSTIVE_MATCH"),
        (".Ok(56) => 0, .Ok(56) => 1, _ => 2", "E_DUPLICATE_PATTERN"),
        (".Ok(true) => 0, _ => 1", "E_TYPE_MISMATCH"),
        (".Err(.BadChar(false)) => 0, _ => 1", "E_TYPE_MISMATCH"),
    ] {
        let src = format!(
            "{PAYLOAD_TYPES} enum ErrKind {{ BadChar(i64), Overflow }}
             fn f(r: Result<i64, ErrKind>) -> i64 {{ ret match r {{ {arms} }}; }}"
        );
        let error = parser(&src).parse_program().unwrap_err();
        assert!(error.contains(code) && !error.contains("__"), "{error}");
    }
}

#[test]
fn compound_updates_and_pattern_branches_round_trip_without_repeating_calls() {
    for source in [
        "|| { x += 1; a[index()].n -= rhs(); grid[row()][col()] += 2 }",
        "if let .Pair(x, y) = next() { x } else if let .A(z) = second() { z } else { 0 }",
        "match next() { .Pair(x, y) if x > 1 => y, .Pair(a, b) => a, _ => 0 }",
        "match next() { .A(x) if accept(x) => x, .A(y) => y, _ => 0 }",
        "match next() { 1 | 2 if ready => 3, _ if other => 4, _ => 5 }",
        "match pair { Pair { a: x, .. } => x }",
        "match pair { (-10..0, y) => y, _ => 0 }",
        "(pair.0)(x)",
        "(handler.run)(x)",
    ] {
        let text = parser(source).parse_complete_expr().unwrap().to_source();
        for call in ["index()", "rhs()", "row()", "col()", "next()", "second()"] {
            assert_eq!(
                source.matches(call).count(),
                text.matches(call).count(),
                "{text}"
            );
        }
        assert_eq!(
            parser(&text).parse_complete_expr().unwrap().to_source(),
            text
        );
    }
}

#[test]
fn invalid_record_heads_are_diagnosed_and_loop_patterns_are_not_result_refinements() {
    let invalid = parser("fn f() { let _ { a } = p; }")
        .parse_program_raw()
        .unwrap_err();
    assert!(invalid.contains("expected a struct name"), "{invalid}");
    for effects in ["", "eff {}"] {
        parser(&format!(
            "fn pick(n: i64) -> fn() -> i64 {effects} {{ while let 0..10 = n {{ break; }} ret g; }}"
        ))
        .parse_program_raw()
        .unwrap();
    }
}

#[test]
fn guarded_alternatives_leave_unguarded_patterns_available() {
    let p = parser("fn f(n: i64) { match n { 1 | 2 if n > 0 => {} 1 => {} 2 => {} } }")
        .parse_program()
        .unwrap();
    let StmtKind::Match { arms, .. } = &p.functions[0].body[0].kind else {
        panic!()
    };
    assert_eq!(arms.len(), 2);
    for arm in arms {
        assert!(matches!(arm.body[0].kind, StmtKind::If { .. }));
    }
    let e = parser("if let .A(x) = next() { x } else { 0 }")
        .parse_complete_expr()
        .unwrap();
    let ExprKind::MatchExpr { arms, .. } = e.kind else {
        panic!()
    };
    assert_eq!(arms[0].binding.as_deref(), Some("x"));
    assert!(arms[1].binding.is_none() && arms[1].pattern.is_none());
}

#[test]
fn malformed_updates_and_unreachable_guards_are_rejected() {
    for body in [
        "x + = 1",
        "x -= ;",
        "get().x += 1",
        "x + y += 2",
        "let y = x += 1",
        "let y = if let .A(v) = x { v }",
        "if let .A(v) == x {}",
        "match x { 1 => {} 1 if false => {} }",
        "match x { _ => {} _ if true => {} }",
        "match x { 1 | 1 if true => {} _ => {} }",
        "match x { .A | .A if true => {} _ => {} }",
        "match x { _ if => {} }",
    ] {
        assert!(
            parser(&format!("fn f() {{ {body} }}"))
                .parse_program()
                .is_err(),
            "{body}"
        );
    }
}

#[test]
fn format_captures_and_wrapping_updates_require_complete_syntax() {
    for body in [
        r#"let s = f"{}""#,
        r#"let s = f"{x""#,
        r#"let s = f"x}""#,
        r#"let s = f"{   }""#,
        r#"let s = f"{a b}""#,
        r#"let s = f"{foo() ;}""#,
        r#"let s = f"{x +}""#,
        r#"let s = f"{__format_0}""#,
        "x +%= ;",
        "f() +%= 2",
        "let n = x *% ;",
        "let n = x ?? (1 + )",
    ] {
        assert!(
            parser(&format!("fn f() {{ {body}; }}"))
                .parse_program_raw()
                .is_err(),
            "{body}"
        );
    }
}

#[test]
fn nested_calls_and_fallbacks_observe_expression_depth_limits() {
    for op in [" ?? ", " +% ", " -% ", " *% "] {
        let source = vec!["x"; 10000].join(op);
        let error = parser(&source).parse_complete_expr().unwrap_err();
        assert!(error.contains("depth exceeds"), "{error}");
    }
}

#[test]
fn optional_payloads_use_the_subject_type_and_preserve_try_chains() {
    let src = "enum Option<T> { Some(T), None } fn pick(x: Option<i64>) -> i64 { ret x ?? Option::None ?? 4; }";
    parser(src).parse_program().unwrap();
    let impostor = "enum Other<T> { Some(T), None } fn pick(x: Other<i64>) -> i64 { ret x ?? 4; }";
    let error = parser(impostor).parse_program().unwrap_err();
    assert!(error.contains("Option<T>"), "{error}");
    for input in ["x??", "x? ?"] {
        let expr = parser(input).parse_complete_expr().unwrap();
        assert!(
            matches!(expr.kind, ExprKind::Try(inner) if matches!(inner.kind, ExprKind::Try(_)))
        );
    }
}

#[test]
fn wrapping_updates_use_longest_tokens_and_evaluate_places_once() {
    let tokens = tokenize("-%= -% *%= *% +%= +%").unwrap();
    for (token, expected) in tokens.iter().zip([
        TokenKind::WrapSubEq,
        TokenKind::WrapSub,
        TokenKind::WrapMulEq,
        TokenKind::WrapMul,
        TokenKind::WrapAddEq,
        TokenKind::WrapAdd,
    ]) {
        assert_eq!(token.kind, expected);
    }
    assert_eq!(tokens[0].kind.to_string(), "'-%='");
    assert_eq!(tokens[2].kind.to_string(), "'*%='");
    let expr = parser("|| { x -%= 2; xs[index()] *%= rhs() }")
        .parse_complete_expr()
        .unwrap();
    let text = expr.to_source();
    assert!(text.contains("wrapping_sub(x, 2)"), "{text}");
    assert!(text.contains("wrapping_mul(xs["), "{text}");
    assert_eq!(text.matches("index()").count(), 1);
    assert_eq!(text.matches("rhs()").count(), 1);
}

#[test]
fn pair_loops_only_read_requested_parts_of_each_item() {
    for (pattern, expected) in [
        ("(k, v)", vec![("k", "__for_key"), ("v", "__for_val")]),
        ("(_, v)", vec![("v", "__for_val")]),
        ("(k, _)", vec![("k", "__for_key")]),
        ("(_, _)", vec![]),
        ("x", vec![("x", "__for_item")]),
    ] {
        let p = parser(&format!("fn f() {{ for {pattern} in m {{}} }}"))
            .parse_program_raw()
            .unwrap();
        let StmtKind::If { then_body, .. } = &p.functions[0].body[0].kind else {
            panic!()
        };
        let StmtKind::If { then_body, .. } = &then_body.last().unwrap().kind else {
            panic!()
        };
        let StmtKind::While { body, .. } = &then_body.last().unwrap().kind else {
            panic!()
        };
        assert_eq!(body.len(), expected.len() + 1);
        for (stmt, (binding, method)) in body.iter().zip(expected) {
            let StmtKind::Let { name, value, .. } = &stmt.kind else {
                panic!()
            };
            assert_eq!(name, binding);
            assert_eq!(
                value.to_source(),
                format!("__for_items_0.{method}(__for_index_0)")
            );
        }
    }
    for (head, message) in [
        ("(k, v) in 0..10", "range"),
        ("(k, v) in 0..=10", "range"),
        ("(k, k) in m", "duplicate binding"),
        ("(__k, v) in m", "E_RESERVED_IDENT"),
        ("(k, __v) in m", "E_RESERVED_IDENT"),
        ("(a, b, c) in m", "expected"),
    ] {
        let error = parser(&format!("fn f() {{ for {head} {{}} }}"))
            .parse_program_raw()
            .unwrap_err();
        assert!(error.contains(message), "{error}");
    }
}

#[test]
fn format_captures_are_complete_expressions_with_source_spans() {
    let expr = parser(r#"f"{{{item.name}}} {a +% 1} {xs[0].f} {foo(1, 2)} {flag} {true}""#)
        .parse_complete_expr()
        .unwrap();
    let ExprKind::MatchExpr { arms, .. } = expr.kind else {
        panic!()
    };
    let parts: Vec<_> = arms[0]
        .body
        .iter()
        .filter_map(|stmt| {
            let StmtKind::Expr(e) = &stmt.kind else {
                return None;
            };
            let ExprKind::MethodCall { method, args, .. } = &e.kind else {
                return None;
            };
            (method == "__format_push").then_some(&args[0])
        })
        .collect();
    assert_eq!(parts[0].span.file_id, 3);
    assert_eq!(parts[1].span.col, 22);
    assert_eq!(
        parts.iter().map(|p| p.to_source()).collect::<Vec<_>>(),
        [
            "item.name",
            "wrapping_add(a, 1)",
            "xs[0].f",
            "foo(1, 2)",
            "flag",
            "true"
        ]
    );
    let error = parser("fn f() {\n  let x = f\"line\\n{a b}\";\n}")
        .parse_program_raw()
        .unwrap_err();
    assert!(error.contains("line 2:22: expected end of file"), "{error}");
    for input in [
        r#"f"{if flag { "}" } else { "{" }}""#,
        r#"f"{foo(\"}\", \"{\")}""#,
        r#"f"{match x { 1 => '}', _ => '{' }}""#,
    ] {
        parser(input)
            .parse_complete_expr()
            .unwrap_or_else(|e| panic!("{input}: {e}"));
    }
    parser(
        r#"struct S { x: i64 } const n: i64 = 2; fn f() { let s = f"{S { x: 1 }.x} {[0; n][0]}" }"#,
    )
    .parse_program_raw()
    .unwrap();
}

#[test]
fn match_binding_guards_select_scoped_bodies_and_evaluate_the_subject_once() {
    let program = parser(
        "fn f(x: i64) -> i64 { match x { n if n > 10 => { ret 1; } other => { ret other; } } }",
    )
    .parse_program_raw()
    .unwrap();
    let StmtKind::Match { arms, .. } = &program.functions[0].body[0].kind else {
        panic!()
    };
    let StmtKind::Let { name, value, .. } = &arms[0].body[0].kind else {
        panic!()
    };
    assert_eq!(value.to_source(), "x");
    let StmtKind::If {
        cond,
        then_body,
        else_body,
    } = &arms[0].body[1].kind
    else {
        panic!()
    };
    assert_eq!(cond.to_source(), format!("({name} > 10)"));
    for (body, binding, result) in [(then_body, "n", "1"), (else_body, "other", "other")] {
        assert!(
            matches!(&body[0].kind, StmtKind::Let { name: local, value, .. } if local == binding && value.to_source() == *name)
        );
        assert!(matches!(&body[1].kind, StmtKind::Return(e) if e.to_source() == result));
    }
    for source in [
        "match next() { n if n > 10 => n, 0 => 1, other => other }",
        "match next() { .Some(v) if v > 0 => v, _ if ok => 1, _ => 0 }",
        "match next() { Some(v) if v > 0 => v, .None => 0, _ => 1 }",
        "match next() { 1..5 if ok => 1, rest => rest }",
    ] {
        let text = parser(source).parse_complete_expr().unwrap().to_source();
        assert_eq!(text.matches("next()").count(), 1, "{text}");
    }
    for source in [
        "fn pick(x: i64) -> i64 { let y = match x { n if n > 10 => n, other => other }; ret y; }",
        "fn pick(x: i64) -> i64 { ret match x { n if n > 10 => n, other => other }; }",
        "enum E { Some(i64), None } fn pick(e: E) -> i64 { match e { .Some(v) if v > 0 => { ret v; } _ => { ret 0; } } }",
        "enum E { Some(i64), None } fn pick(e: E) -> i64 { let y = match e { .Some(v) if v > 0 => v, _ => 0 }; ret y; }",
    ] {
        parser(source).parse_program().unwrap_or_else(|e| panic!("{source}: {e}"));
    }
    for source in [
        "match x { n if ok => n }",
        "match x { other => other, _ => 0 }",
    ] {
        assert!(parser(source).parse_complete_expr().is_err(), "{source}");
    }
}

#[test]
fn named_constants_and_variants_remain_refutable() {
    let p = parser("const MAX: i64 = 9; fn f(x: i64) { match x { MAX => {} limit => {} _ => {} } } const limit: i64 = 2;").parse_program_raw().unwrap();
    let StmtKind::Match { arms, .. } = &p.functions[0].body[0].kind else {
        panic!()
    };
    assert_eq!(arms[0].pattern.as_ref().unwrap().to_source(), "MAX");
    assert_eq!(arms[1].pattern.as_ref().unwrap().to_source(), "limit");
    parser(
        "fn f(x: E) { match x { empty => {} item(v) => {} _ => {} } } enum E { item(i64), empty }",
    )
    .parse_program_raw()
    .unwrap();
    for source in [
        "match x { true => 1, false => 0 }",
        r#"match x { "text" => 1, _ => 0 }"#,
        "match x { Foo::A => 1, .B => 0 }",
    ] {
        parser(source).parse_complete_expr().unwrap();
    }
}
