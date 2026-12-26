use std::collections::HashMap;
use word_ast::*;
use word_parse::Parser;
use word_surface::{desugar_with_try, resolve_names_and_defaults, resolve_surface};

fn source(text: &str) -> SourceSnapshot {
    SourceSnapshot::new(17, text)
}

fn sites(src: &SourceSnapshot) -> Vec<Span> {
    src.text()
        .match_indices('?')
        .map(|(i, _)| src.span(i).unwrap())
        .collect()
}

fn plan(origin: Span, payload_ty: Type) -> TryExpansion {
    TryExpansion {
        source_enum: "Source".into(),
        return_enum: "Target".into(),
        success_variant: "Ok".into(),
        residual_variant: "Err".into(),
        payload_ty,
        residual_ty: Some(Type::I64),
        mode: Ownership::Copy,
        origin,
    }
}

fn parsed(src: &SourceSnapshot) -> Program {
    Parser::from_snapshot(src).unwrap().parse_program().unwrap()
}

#[test]
fn question_tokens_keep_distinct_origins_in_conditional_operands() {
    let src = source("fn f(c: bool) {\r\n let x = c && g()??; }");
    let q = sites(&src);
    for parse in [
        Parser::parse_program_raw,
        Parser::parse_program_syntax,
        Parser::parse_program,
    ] {
        let mut parser = Parser::from_snapshot(&src).unwrap();
        let mut program = parse(&mut parser).unwrap();
        let tokens: Vec<_> = parser
            .origins()
            .unwrap()
            .iter()
            .filter_map(|(_, origin)| match origin {
                Origin::Source(r) if src.slice(*r) == Some("?") => src.span(r.start),
                _ => None,
            })
            .collect();
        assert_eq!(tokens, q);
        resolve_names_and_defaults(&mut program).unwrap();
        resolve_surface(&mut program).unwrap();
        let StmtKind::Let {
            value:
                Expr {
                    kind: ExprKind::BinOp(BinOp::And, _, right),
                    ..
                },
            ..
        } = &program.functions[0].body[0].kind
        else {
            panic!()
        };
        let ExprKind::Try(inner) = &right.kind else {
            panic!()
        };
        assert_eq!(right.span, q[1]);
        assert!(matches!(inner.kind, ExprKind::Try(_)));
        assert_eq!(inner.span, q[0]);
    }
}

#[test]
fn checked_expansions_are_per_function_and_per_token() {
    let src = source("fn f() { let a = g()?; g()?; }");
    let q = sites(&src);
    let mut p = parsed(&src);
    p.functions.push(p.functions[0].clone());
    let mut first = plan(q[0], Type::Struct("D".into()));
    first.mode = Ownership::Own;
    let checked = HashMap::from([(q[0], first), (q[1], plan(q[1], Type::Bool))]);
    let mut second = checked.clone();
    second.get_mut(&q[0]).unwrap().origin = q[1];
    for invalid in [HashMap::new(), second] {
        let error = desugar_with_try(&mut p, &[checked.clone(), invalid]).unwrap_err();
        assert!(
            error.starts_with(&format!("line 1:{}:", q[0].col)),
            "{error}"
        );
        assert!(error.ends_with("[file_id=17]"));
    }
    let mut other = checked.clone();
    other.get_mut(&q[0]).unwrap().source_enum = "Other".into();
    desugar_with_try(&mut p, &[checked, other]).unwrap();
    for (f, source) in p.functions.iter().zip(["Source", "Other"]) {
        let [stmt, discard] = f.body.as_slice() else {
            panic!()
        };
        let StmtKind::LetMatch {
            ty,
            ownership,
            arms,
            ..
        } = &stmt.kind
        else {
            panic!()
        };
        assert_eq!(stmt.span, q[0]);
        assert_eq!(*ty, Type::Struct("D".into()));
        assert_eq!(*ownership, Ownership::Own);
        assert_eq!(
            arms[0].pattern.as_ref().unwrap().to_source(),
            format!("{source}::Ok")
        );
        assert_eq!(
            arms[1].pattern.as_ref().unwrap().to_source(),
            format!("{source}::Err")
        );
        let StmtKind::Return(ret) = &arms[1].body[0].kind else {
            panic!()
        };
        assert_eq!(ret.span, q[0]);
        assert_eq!(
            ret.to_source(),
            format!("Target::Err({})", arms[1].binding.as_ref().unwrap())
        );
        let StmtKind::Match { arms, .. } = &discard.kind else {
            panic!()
        };
        assert_eq!(discard.span, q[1]);
        assert!(arms[0].binding.is_some() && arms[0].body.is_empty());
    }
}

#[test]
fn forbidden_sites_report_the_operator() {
    for text in [
        "const A: i64 = g()?",
        "struct S { value: i64 = if true { g()? } else { 1 } }",
        "fn f() req g()? {}",
        "fn f() ens g()? {}",
        "fn f() dec g()? {}",
        "fn f() { while true inv g()? {} }",
        "fn f() { while true dec g()? {} }",
        "fn f() { let n: i64 { v > g()? } = 1; }",
        "type T = i64 { v > g()? }",
        "type T = i64 { 0..g()? }",
        "fn f(x: i64 { n?..4 }) {}",
        "struct S { x: i64 } drop S(s) { g()?; }",
        "fn f() -> view i64 { ret g()?; }",
    ] {
        let src = source(text);
        let error = Parser::from_snapshot(&src)
            .unwrap()
            .parse_program()
            .unwrap_err();
        let prefix = format!("line 1:{}: E_TYPE_MISMATCH:", sites(&src)[0].col);
        assert!(
            error.starts_with(&prefix) && error.ends_with("[file_id=17]"),
            "{text}: {error}"
        );
    }
}

fn expand(src: &SourceSnapshot) -> Result<Program, String> {
    let mut program = parsed(src);
    let mut plans = vec![HashMap::new(); program.functions.len()];
    for span in sites(src) {
        plans
            .last_mut()
            .unwrap()
            .insert(span, plan(span, Type::I64));
    }
    desugar_with_try(&mut program, &plans)?;
    Ok(program)
}

#[test]
fn earlier_owned_argument_is_live_at_the_failure_return() {
    for arg in ["make()", "x"] {
        let src = source(&format!("struct D {{ x: i64 }} drop D(d) {{}} fn make() -> D {{ ret D {{ x: 1 }}; }} fn use_all(own d: D, n: i64, m: i64) {{}} fn f(own x: D) {{ use_all({arg}, g()?, last()); }}"));
        let program = expand(&src).unwrap();
        let [saved, test, call] = program.functions.last().unwrap().body.as_slice() else {
            panic!()
        };
        let StmtKind::Let {
            name,
            ownership: Ownership::Own,
            ty: Type::Struct(t),
            value,
            ..
        } = &saved.kind
        else {
            panic!()
        };
        assert_eq!(t, "D");
        assert_eq!(value.to_source(), arg);
        let StmtKind::LetMatch {
            name: payload,
            scrutinee,
            arms,
            ..
        } = &test.kind
        else {
            panic!()
        };
        assert_eq!(scrutinee.to_source(), "g()");
        assert!(matches!(arms[1].body[0].kind, StmtKind::Return(_)));
        let StmtKind::Expr(e) = &call.kind else {
            panic!()
        };
        assert_eq!(e.to_source(), format!("use_all({name}, {payload}, last())"));
    }
}

#[test]
fn loop_short_circuit_keeps_failure_in_selected_arm() {
    for (op, arm) in [("&&", 0), ("||", 1)] {
        let src = source(&format!(
            "fn f(c: bool) {{ while c {op} g()? > 0 {{ break; }} }}"
        ));
        let program = expand(&src).unwrap();
        let [Stmt {
            kind: StmtKind::While {
                test_prefix, cond, ..
            },
            ..
        }] = program.functions[0].body.as_slice()
        else {
            panic!()
        };
        let [Stmt {
            kind: StmtKind::LetMatch { name, arms, .. },
            ..
        }] = test_prefix.as_slice()
        else {
            panic!()
        };
        assert_eq!(&cond.to_source(), name);
        assert!(matches!(arms[arm].body[0].kind, StmtKind::LetMatch { .. }));
        assert_eq!(arms[arm].body[0].span, sites(&src)[0]);
        assert_eq!(arms[1 - arm].body.len(), 1);
    }
}

#[test]
fn mutable_places_are_never_silently_copied() {
    let src = source("fn put(inout x: i64, y: i64) {} fn f(a: [i64; 4]) { put(a[idx()?], g()?); }");
    let program = expand(&src).unwrap();
    let body = &program.functions[1].body;
    let StmtKind::Expr(Expr {
        kind: ExprKind::Call { args, .. },
        ..
    }) = &body.last().unwrap().kind
    else {
        panic!()
    };
    assert!(matches!(&args[0].kind, ExprKind::Index(base,_) if base.to_source()=="a"));
    let src = source(
        "fn put(inout x: i64, y: i64) {} fn g(inout x: i64) {} fn f(x: i64) { put(x, g(x)?); }",
    );
    assert!(expand(&src).unwrap_err().contains("E_ALIAS_CONFLICT"));
}

#[test]
fn match_results_can_propagate_from_each_statement_position() {
    for head in ["let x = ", "ret ", ""] {
        let src = source(&format!(
            "fn f() {{ {head}match c {{ true => g(), _ => h() }}?; }}"
        ));
        let program = expand(&src).unwrap();
        let body = &program.functions[0].body;
        let StmtKind::LetMatch { name, arms, .. } = &body[0].kind else {
            panic!()
        };
        assert_eq!(arms.len(), 2);
        let (StmtKind::LetMatch { scrutinee, .. } | StmtKind::Match { scrutinee, .. }) =
            &body[1].kind
        else {
            panic!()
        };
        assert_eq!(&scrutinee.to_source(), name);
        assert_eq!(body[1].span, sites(&src)[0]);
        assert_eq!(body.len(), if head == "ret " { 3 } else { 2 });
    }
}

#[test]
fn computed_receivers_arrays_fields_and_indices_run_once_before_failure() {
    for (expression, first) in [
        ("first().take(g()?, last())", "D { ret D { x: 1 }; }"),
        ("[first(), g()?, last()]", "i64 { ret 1; }"),
        ("S { x: first(), y: g()?, z: last() }", "i64 { ret 1; }"),
        ("first()[g()?]", "[i64; 2] { ret [1, 2]; }"),
        ("first() + g()? + last()", "i64 { ret 1; }"),
    ] {
        let src = source(&format!("struct S {{ x: i64, y: i64, z: i64 }} struct D {{ x: i64 }} impl D {{ fn take(self, y: i64, z: i64) -> i64 {{ ret y; }} }} fn first() -> {first} fn f() {{ let a = {expression}; }}"));
        let program = expand(&src).unwrap();
        let body = &program.functions.last().unwrap().body;
        let [first, test, result] = body.as_slice() else {
            panic!("{expression}: {body:?}")
        };
        let StmtKind::Let { name, value, .. } = &first.kind else {
            panic!()
        };
        assert_eq!(value.to_source(), "first()");
        let StmtKind::LetMatch { scrutinee, .. } = &test.kind else {
            panic!()
        };
        assert_eq!(scrutinee.to_source(), "g()");
        let StmtKind::Let { value, .. } = &result.kind else {
            panic!()
        };
        let tail = value.to_source();
        assert!(tail.contains(name) && !tail.contains("first()") && !tail.contains("g()"));
        assert_eq!(
            tail.matches("last()").count(),
            expression.matches("last()").count()
        );
    }
}

#[test]
fn checked_tuple_try_keeps_unpack_and_projections_adjacent() {
    let src = source("fn f() { let (a,b) = fetch()? }");
    let mut program = parsed(&src);
    let origin = sites(&src)[0];
    let tuple = Type::Generic {
        name: "__word_tuple2".into(),
        args: vec![Type::I64, Type::Bool],
    };
    let plans = [HashMap::from([(origin, plan(origin, tuple))])];
    desugar_with_try(&mut program, &plans).unwrap();
    let [checked, unpack, a, b] = program.functions[0].body.as_slice() else {
        panic!()
    };
    let StmtKind::LetMatch { name: result, .. } = &checked.kind else {
        panic!()
    };
    let StmtKind::Let { name, value, .. } = &unpack.kind else {
        panic!()
    };
    assert_eq!(value.to_source(), *result);
    assert_eq!(unpack_arity(name), Some(2));
    for (i, stmt) in [a, b].into_iter().enumerate() {
        let StmtKind::Let { value, .. } = &stmt.kind else {
            panic!()
        };
        assert_eq!(value.to_source(), format!("{name}.{i}"));
    }
}
