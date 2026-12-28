use word_ast::{ExprKind, SourceSnapshot, StmtKind};
use word_parse::Parser;

fn parser(text: &str) -> Parser {
    Parser::from_snapshot(&SourceSnapshot::new(3, text)).unwrap()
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
        r#"let s = f"{x.y}""#,
        r#"let s = f"{call()}""#,
        r#"let s = f"{true}""#,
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
