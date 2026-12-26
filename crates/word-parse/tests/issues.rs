use word_ast::{Applicability, ByteRange, SourceSnapshot, Span};
use word_parse::{lexer, ParseIssue, Parser};

const INPUT: &str = "fn f() -> i64 { ret (1 }\n";
const HASH: &str = "bc13ca733eca284d685b0d45dc74c0a403056c402199097ad209a28f2a6b4993";

fn diagnose(source: &SourceSnapshot) -> ParseIssue {
    let mut parser = Parser::from_snapshot(source).unwrap();
    let error = parser.parse_program_raw().unwrap_err();
    parser.issue(error, source, "fix.word", HASH)
}

fn repaired(source: &SourceSnapshot, issue: &ParseIssue) -> String {
    let [edit] = issue.edits.as_slice() else {
        panic!("{issue:?}")
    };
    assert_eq!(edit.applicability, Applicability::Certain);
    assert_eq!(edit.start_byte, edit.end_byte);
    let mut text = source.text().to_string();
    text.replace_range(edit.start_byte..edit.end_byte, &edit.replacement);
    Parser::new(lexer::tokenize(&text).unwrap())
        .parse_program_raw()
        .unwrap();
    text
}

#[test]
fn canonical_diagnostic_and_insertion_are_distinct() {
    let source = SourceSnapshot::new(0, INPUT);
    let issue = diagnose(&source);
    assert_eq!(issue.message, "line 1:24: expected ')', found '}'");
    assert_eq!(issue.span, Span::new(1, 24));
    assert_eq!(
        issue.range,
        Some(ByteRange {
            file_id: 0,
            start: 23,
            end: 24
        })
    );
    assert_eq!(repaired(&source, &issue), "fn f() -> i64 { ret (1) }\n");
    let edit = &issue.edits[0];
    assert_eq!(edit.group, 0);
    assert_eq!(edit.file, "fix.word");
    assert_eq!(edit.source_sha256, HASH);
    assert_eq!(
        (edit.start_byte, edit.start_line, edit.start_col),
        (22, 1, 23)
    );
    assert_eq!((edit.end_byte, edit.end_line, edit.end_col), (22, 1, 23));
}

#[test]
fn bom_and_trivia_preserve_scalar_columns_and_raw_token_ends() {
    let text = "\u{feff}fn f() {\r\n\tret (\"한e\u{301}🦀\" // ) }\r\n}\r\n";
    let source = SourceSnapshot::new(42, text);
    let (tokens, ranges) = lexer::tokenize_with_issues(text, 42).unwrap();
    assert_eq!(ranges[0].start, 3);
    for (token, range) in tokens.iter().zip(&ranges) {
        assert_eq!(source.span(range.start), Some(token.span));
    }
    let mut parser = Parser::new_with_file(tokens, 42);
    parser.track_ranges(ranges);
    let error = parser.parse_program_raw().unwrap_err();
    let issue = parser.issue(error, &source, "fix.word", HASH);
    assert_eq!(issue, diagnose(&source));
    assert_eq!(issue.span, Span::with_file(42, 3, 1));
    assert_eq!(repaired(&source, &issue), text.replace(" //", ") //"));
    let edit = &issue.edits[0];
    assert_eq!((edit.start_line, edit.start_col), (2, 13));
    assert_eq!(edit.start_byte, text.find(" //").unwrap());
}

#[test]
fn eof_keeps_trailing_bytes_outside_the_insertion() {
    for (prefix, close) in [
        ("fn f() -> i64 { ret 0x01", "}"),
        ("const X: i64 = (1_000", ")"),
        ("const X: [i64; 1] = [1", "]"),
    ] {
        for suffix in ["", "\r\n", " // }🦀", " // hi\n\t"] {
            let source = SourceSnapshot::new(1, format!("{prefix}{suffix}"));
            let issue = diagnose(&source);
            let end = source.text().len();
            assert_eq!(issue.span, source.span(end).unwrap());
            assert_eq!(
                issue.range,
                Some(ByteRange {
                    file_id: 1,
                    start: end,
                    end
                })
            );
            assert_eq!(
                repaired(&source, &issue),
                format!("{prefix}{close}{suffix}")
            );
        }
    }
}

#[test]
fn syntax_state_rejects_ambiguous_or_multiple_gaps() {
    for text in [
        "fn f() { ret (1 + 2 }",
        "fn f() { ret (1 + helper() }",
        "fn g() eff { io } { io.println(1) } fn f() eff { io } { ret (g() }",
        "fn f() { ret (helper(1) }",
        "fn f() { ret (helper(1 + 2) }",
        "fn f() { ret (1 + () }",
        "fn f() { ret ((1 }",
        "fn f() { ret (1 ] }",
        "fn f() { ret (1 } )",
        "fn f() { ret (1",
        "fn f() { ret ( }",
        "fn f() { ret 1 +",
        "fn f() { if true { ret 1",
        "fn f(b: bool) { if b { first(); second() }",
        "fn f() { ret (1 } fn g() { ret (2 }",
    ] {
        let source = SourceSnapshot::new(0, text);
        let mut parser = Parser::from_snapshot(&source).unwrap();
        parser.parse_program_raw().unwrap_err();
        let issue = parser.issue(
            "line 1:24: expected ')', found '}'".into(),
            &source,
            "f.word",
            HASH,
        );
        assert!(issue.edits.is_empty(), "{text}: {issue:?}");
    }
}

#[test]
fn missing_or_stale_mapping_never_produces_an_edit() {
    let source = SourceSnapshot::new(0, INPUT);
    let mut parser = Parser::from_snapshot(&source).unwrap();
    let error = parser.parse_program_raw().unwrap_err();
    for other in [
        source.with_file_id(1),
        SourceSnapshot::new(0, INPUT.replace('1', "2")),
    ] {
        let issue = parser.issue(error.clone(), &other, "fix.word", HASH);
        assert!(issue.range.is_none() && issue.edits.is_empty());
    }
    let mut parser = Parser::new(lexer::tokenize(INPUT).unwrap());
    let error = parser.parse_program_raw().unwrap_err();
    let issue = parser.issue(error, &source, "fix.word", HASH);
    assert!(issue.range.is_none() && issue.edits.is_empty());
}

#[test]
fn consumed_tokens_still_point_to_the_offending_bytes() {
    for (text, raw) in [
        ("fn f() {\r\n\tlet x = ; ret 1 }", ";"),
        ("fn 42() {}", "42"),
        ("fn f(a: Missing) {}", "Missing"),
        ("fn __f() {}", "__f"),
        ("import true", "true"),
        ("fn f(x: [i64; false]) {}", "false"),
        ("fn f(x: i64{10..5}) {}", "{"),
        ("fn f(x: u8{0..256}) {}", "256"),
        ("fn f() { ret 1 as bool }", "as"),
        ("const X: i64 = (1,)", "("),
        ("enum E { A = true }", "true"),
        ("enum E { A = 9223372036854775807, B }", "B"),
        ("extern true", "true"),
        ("type Limit = i64 { v < UNKNOWN }", "UNKNOWN"),
    ] {
        let source = SourceSnapshot::new(4, text);
        let issue = diagnose(&source);
        assert_eq!(source.slice(issue.range.unwrap()), Some(raw));
        assert_eq!(source.span(text.find(raw).unwrap()), Some(issue.span));
        assert!(issue.edits.is_empty());
    }
}

#[test]
fn lexical_failures_have_exact_scalar_ranges_and_legacy_messages() {
    for (tail, raw) in [
        ("🦀", "🦀"),
        ("'한'", "한"),
        ("'\\é'", "é"),
        ("0x", "0x"),
        ("1e999", "1e999"),
        ("\"abc", "\"abc"),
        ("\"\"\"🦀", "\"\"\"🦀"),
        ("\u{feff}", "\u{feff}"),
    ] {
        let text = format!("\u{feff}// 한\r\n\t\"한e\u{301}🦀\" {tail}");
        let source = SourceSnapshot::new(9, text.as_str());
        let issue = lexer::tokenize_with_issues(&text, 9).unwrap_err();
        assert_eq!(source.slice(issue.range.unwrap()), Some(raw));
        assert_eq!(source.span(text.rfind(raw).unwrap()), Some(issue.span));
        assert_eq!(lexer::tokenize(&text).unwrap_err(), issue.message);
        assert!(issue.edits.is_empty());
    }
}

#[test]
fn imports_and_split_generics_keep_the_same_mapping() {
    for text in [
        "import \"helper.word\"\nfn f() -> i64 { ret (1 }\n",
        "fn f(a: Slice<Slice<u8>>) -> i64 { let b: Slice<u8>= a; ret (1 }",
    ] {
        let source = SourceSnapshot::new(4, text);
        let (tokens, ranges) = lexer::tokenize_with_issues(text, 4).unwrap();
        let mut parser = Parser::new_with_file(tokens, 4);
        parser.track_ranges(ranges);
        let error = parser.parse_program_raw().unwrap_err();
        let issue = parser.issue(error, &source, "fix.word", HASH);
        assert_eq!(issue, diagnose(&source));
        assert_eq!(repaired(&source, &issue), text.replace(" }", ") }"));
    }
}

#[test]
fn tracked_ranges_must_agree_with_raw_source() {
    let source = SourceSnapshot::new(0, INPUT);
    let (tokens, mut ranges) = lexer::tokenize_with_ranges(INPUT, 0).unwrap();
    let atom = ranges
        .iter_mut()
        .find(|r| source.slice(**r) == Some("1"))
        .unwrap();
    atom.end += 1;
    let mut parser = Parser::new(tokens);
    parser.track_ranges(ranges);
    let message = parser.parse_program_raw().unwrap_err();
    let issue = parser.issue(message, &source, "fix.word", HASH);
    assert!(issue.range.is_none() && issue.edits.is_empty());
}
