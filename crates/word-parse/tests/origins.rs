use word_ast::{ExpansionRole, NodeKey, Origin, SourceMap, SourceSnapshot, StmtKind};
use word_parse::{lexer, Parser};

#[test]
fn ranges_match_legacy_positions_and_raw_bytes() {
    let src = SourceSnapshot::new(
        9,
        "\t\"한\\\"🦀\"\r\n//é\r\n\t'\\t' 0xff 1_2 3.4 => ..= <=> + //끝",
    );
    let (tokens, ranges) = lexer::tokenize_with_ranges(src.text(), 9).unwrap();
    let legacy = lexer::tokenize_with_file(src.text(), 9).unwrap();
    assert_eq!(tokens.len(), legacy.len());
    for (a, b) in tokens.iter().zip(legacy) {
        assert_eq!(a.span, b.span);
        assert_eq!(a.kind, b.kind);
    }
    assert_eq!(tokens.len(), ranges.len());
    for (token, range) in tokens.iter().zip(&ranges) {
        assert_eq!(Some(token.span), src.span(range.start));
    }
    let raw: Vec<_> = ranges.iter().map(|r| src.slice(*r).unwrap()).collect();
    assert_eq!(
        raw,
        [
            "\"한\\\"🦀\"",
            "'\\t'",
            "0xff",
            "1_2",
            "3.4",
            "=>",
            "..=",
            "<=>",
            "+",
            ""
        ]
    );
    assert_eq!(src.span(3), None);
    assert_eq!(
        src.slice(word_ast::ByteRange {
            file_id: 0,
            ..ranges[0]
        }),
        None
    );
}

#[test]
fn shadowed_for_loop_survives_path_remap() {
    let mut map = SourceMap::new();
    map.add_file("", "other.word");
    let loop_text = "for i in 0..=3 { let i: i64 = 7; ret i; }";
    let source = format!("const N: i64 = 1\r\nfn f() -> i64 {{\r\n\t{loop_text}\r\nret N; }}");
    let id = map.add_source("", "spool.word", source.clone());
    let snapshot = map.snapshot(id).unwrap();
    let hash = snapshot.content_hash();
    let mut parser = Parser::from_snapshot(snapshot).unwrap();
    let program = parser.parse_program().unwrap();
    let body = &program.functions[0].body;
    assert_eq!(body[0].span, body[1].span);
    assert_eq!(body[1].span, body[2].span);
    let StmtKind::If { then_body, .. } = &body[2].kind else {
        panic!()
    };
    let StmtKind::While { body, .. } = &then_body.last().unwrap().kind else {
        panic!()
    };
    assert!(matches!(&body[0].kind, StmtKind::Let {name, ..} if name == "i~0"));
    let origins = parser.into_origins().unwrap();
    map.remap_path("spool.word", "real.word");
    assert_eq!(map.get(id), Some(("", "real.word")));
    let snapshot = map.snapshot(id).unwrap();
    assert_eq!(hash, snapshot.content_hash());
    assert_ne!(
        hash,
        SourceSnapshot::new(id, source.replace("\r\n", "\n")).content_hash()
    );
    let parent = NodeKey {
        source_item: (id, 1),
        lexical_child_path: vec![0],
        expansion_role: ExpansionRole::Written,
    };
    for role in [
        ExpansionRole::ForLowerBound,
        ExpansionRole::ForUpperBound,
        ExpansionRole::ForGuard,
        ExpansionRole::ForLoop,
        ExpansionRole::ForIncrement,
        ExpansionRole::ForExitBreak,
    ] {
        let key = NodeKey {
            expansion_role: role.clone(),
            ..parent.clone()
        };
        assert_eq!(
            origins.get(&key),
            Some(&Origin::Generated(parent.clone(), role))
        );
        assert_eq!(
            snapshot.slice(origins.range(&key).unwrap()),
            Some(loop_text)
        );
    }
    assert!(origins.iter().any(
        |(_, o)| matches!(o, Origin::Source(r) if snapshot.slice(*r) == Some("let i: i64 = 7"))
    ));
}

#[test]
fn written_loop_clauses_keep_source_order_before_for_lowering() {
    let src = SourceSnapshot::new(
        7,
        "fn f() { for i in 0..=3 inv i >= 0 { while i > 0 inv i <= 3 dec i + 1 inv i != 4 {} } }",
    );
    let mut parser = Parser::from_snapshot(&src).unwrap();
    parser.parse_program_raw().unwrap();
    let table = parser.origins().unwrap();
    for (path, text) in [
        (vec![0, 2], "i >= 0"),
        (vec![0, 3, 1], "i <= 3"),
        (vec![0, 3, 2], "i + 1"),
        (vec![0, 3, 3], "i != 4"),
    ] {
        let key = NodeKey {
            source_item: (7, 0),
            lexical_child_path: path,
            expansion_role: ExpansionRole::Written,
        };
        assert_eq!(table.range(&key).and_then(|r| src.slice(r)), Some(text));
    }
}

#[test]
fn nested_loops_have_distinct_lexical_parents() {
    let source = SourceSnapshot::new(4, "fn f() { for i in 0..1 { for j in 0..1 {} } }");
    let mut parser = Parser::from_snapshot(&source).unwrap();
    parser.parse_program_syntax().unwrap();
    let origins = parser.origins().unwrap();
    let loops: Vec<_> = origins
        .iter()
        .filter(|(k, _)| k.expansion_role == ExpansionRole::ForLoop)
        .map(|(k, _)| source.slice(origins.range(k).unwrap()).unwrap())
        .collect();
    assert_eq!(
        loops,
        ["for i in 0..1 { for j in 0..1 {} }", "for j in 0..1 {}"]
    );
}

#[test]
fn imported_types_and_split_angles_keep_original_offsets() {
    let src = SourceSnapshot::new(0, "import \"a.word\"\r\nfn f(x: Box<Box<Small>>) { ret; }")
        .with_file_id(7);
    let mut parser = Parser::from_snapshot(&src).unwrap();
    assert_eq!(parser.tokens()[0].kind, lexer::TokenKind::Import);
    parser.bind_known_types(
        [("Small".into(), (word_ast::Type::I64, None))].into(),
        ["Box".into()].into(),
        Default::default(),
    );
    parser.parse_program_raw().unwrap();
    let ranges: Vec<_> = parser
        .origins()
        .unwrap()
        .iter()
        .map(|(_, origin)| {
            let Origin::Source(range) = origin else {
                panic!()
            };
            src.slice(*range).unwrap()
        })
        .collect();
    assert!(ranges.contains(&"x: Box<Box<Small>>"));
    assert!(ranges.contains(&"ret"));
}

#[test]
fn consecutive_expressions_have_distinct_roots() {
    let src = SourceSnapshot::new(0, "1 2");
    let mut parser = Parser::from_snapshot(&src).unwrap();
    parser.parse_expr().unwrap();
    parser.parse_expr().unwrap();
    let table = parser.origins().unwrap();
    for (ordinal, text) in [(0, "1"), (1, "2")] {
        let key = NodeKey {
            source_item: (0, ordinal),
            lexical_child_path: vec![],
            expansion_role: ExpansionRole::Written,
        };
        assert_eq!(src.slice(table.range(&key).unwrap()), Some(text));
    }
}

#[test]
fn complete_expression_rejects_trailing_tokens_before_committing_origins() {
    let src = SourceSnapshot::new(4, "n - i  true");
    let mut parser = Parser::from_snapshot(&src).unwrap();
    let err = parser.parse_complete_expr().unwrap_err();
    assert!(err.starts_with("line 1:8: expected end of file"), "{err}");
    assert_eq!(parser.origins().unwrap().iter().count(), 0);

    let src = SourceSnapshot::new(4, "n - i  ");
    let mut parser = Parser::from_snapshot(&src).unwrap();
    assert_eq!(parser.parse_complete_expr().unwrap().to_source(), "(n - i)");
    let key = NodeKey {
        source_item: (4, 0),
        lexical_child_path: vec![],
        expansion_role: ExpansionRole::Written,
    };
    let range = parser.origins().unwrap().range(&key).unwrap();
    assert_eq!(src.slice(range), Some("n - i"));
}

#[test]
fn failed_expression_leaves_no_open_root() {
    for text in ["", "(1) +"] {
        let src = SourceSnapshot::new(0, text);
        let mut parser = Parser::from_snapshot(&src).unwrap();
        assert!(parser.parse_expr().is_err());
        assert_eq!(parser.origins().unwrap().iter().count(), 0);
        parser.parse_program_raw().unwrap();
    }
}

#[test]
fn binary_subtrees_follow_precedence_and_associativity() {
    let src = SourceSnapshot::new(3, "1 + f(2) * 3 - 4");
    let mut parser = Parser::from_snapshot(&src).unwrap();
    parser.parse_expr().unwrap();
    let table = parser.origins().unwrap();
    for (path, text) in [
        (vec![], "1 + f(2) * 3 - 4"),
        (vec![0], "1 + f(2) * 3"),
        (vec![0, 0], "1"),
        (vec![0, 1], "f(2) * 3"),
        (vec![0, 1, 0], "f(2)"),
        (vec![0, 1, 0, 0], "2"),
        (vec![0, 1, 1], "3"),
        (vec![1], "4"),
    ] {
        let key = NodeKey {
            source_item: (3, 0),
            lexical_child_path: path,
            expansion_role: ExpansionRole::Written,
        };
        assert_eq!(
            table.range(&key).and_then(|r| src.slice(r)),
            Some(text),
            "{key:?}"
        );
    }
}

#[test]
fn guarded_loop_preserves_operand_and_rewrite_ranges() {
    let src = SourceSnapshot::new(
        0,
        "fn f() { for i in 0..=3 { if i == 1 { break } let n = i + 1 } }",
    );
    let mut parser = Parser::from_snapshot(&src).unwrap();
    parser.parse_program_raw().unwrap();
    let table = parser.origins().unwrap();
    let sum = table
        .iter()
        .find(|(_, o)| matches!(o,Origin::Source(r) if src.slice(*r)==Some("i + 1")))
        .unwrap()
        .0;
    for (index, text) in [(0, "i"), (1, "1")] {
        let mut key = sum.clone();
        key.lexical_child_path.push(index);
        assert_eq!(table.range(&key).and_then(|r| src.slice(r)), Some(text));
    }

    for (role, text) in [
        (ExpansionRole::ForBreakAssign, "break"),
        (ExpansionRole::ForBreakGuard, "let n = i + 1"),
    ] {
        let (key, origin) = table
            .iter()
            .find(|(k, _)| k.expansion_role == role)
            .unwrap();
        let parent = NodeKey {
            expansion_role: ExpansionRole::Written,
            ..key.clone()
        };
        assert_eq!(origin, &Origin::Generated(parent, role));
        assert_eq!(src.slice(table.range(key).unwrap()), Some(text));
    }
}

#[test]
fn failed_program_discards_only_uncommitted_origins() {
    let src = SourceSnapshot::new(7, "1 fn f() { for i in 0..=3 { if i == 1 { break } ret }");
    let mut parser = Parser::from_snapshot(&src).unwrap();
    parser.parse_expr().unwrap();
    assert!(parser.parse_program_raw().is_err());
    let table = parser.origins().unwrap();
    assert_eq!(table.iter().count(), 1);
    assert_eq!(
        src.slice(table.range(table.iter().next().unwrap().0).unwrap()),
        Some("1")
    );
}

#[test]
fn repeated_breaks_and_guards_have_distinct_parents() {
    let src = SourceSnapshot::new(
        0,
        "fn f() { for i in 0..=3 { if i == 1 { break } if i == 2 { break } ret } }",
    );
    let mut parser = Parser::from_snapshot(&src).unwrap();
    parser.parse_program_raw().unwrap();
    let table = parser.origins().unwrap();
    for role in [ExpansionRole::ForBreakAssign, ExpansionRole::ForBreakGuard] {
        let ranges: Vec<_> = table
            .iter()
            .filter(|(k, _)| k.expansion_role == role)
            .map(|(k, _)| table.range(k).unwrap())
            .collect();
        assert_eq!(ranges.len(), 2);
        assert_ne!(ranges[0], ranges[1]);
    }
}
