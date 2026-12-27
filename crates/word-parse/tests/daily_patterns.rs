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
