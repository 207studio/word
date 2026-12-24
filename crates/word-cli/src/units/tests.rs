use super::{declarations, three_way_merge_word_source};

#[test]
fn test_extract_all_decls_skips_line_and_block_comments_after_eff() {
    let src = r#"pub fn logged(x: i64) -> i64
  eff { io } // trailing line comment
  req x >= 0
  // comment before body
{
  io.println(x)
  ret x
}
"#;
    let decl = declarations(src).remove("fn:logged").expect("fn:logged extracted");
    assert!(decl.contains("io.println(x)"), "truncated decl: {}", decl);
    assert!(decl.contains("ret x"), "truncated decl: {}", decl);
    assert!(decl.ends_with('}'), "decl must include closing brace: {}", decl);
}

#[test]
fn test_header_deletion_exact_line_match() {
    let base = "use math_extra::foo\nuse math::bar\n\npub fn f() -> i64 {\n  ret 1\n}\n";
    let a = "use math_extra::foo\n\npub fn f() -> i64 {\n  ret 2\n}\n";
    let b = "use math_extra::foo\nuse math::bar\n\npub fn f() -> i64 {\n  ret 1\n}\n\npub fn g() -> i64 {\n  ret 3\n}\n";
    let res = three_way_merge_word_source(base, a, b);
    assert!(res.conflicts.is_empty(), "unexpected conflicts: {:?}", res.conflicts);
    assert_eq!(
        res.merged,
        "use math_extra::foo\n\npub fn f() -> i64 {\n  ret 2\n}\n\npub fn g() -> i64 {\n  ret 3\n}\n"
    );
}

#[test]
fn merging_identical_sides_reproduces_every_byte() {
    let src = "// file header\n\nuse a::b\nimport \"x.word\"\n\n/// doc\nstruct S { v: i64 }\ninv v >= 0\n\nimpl S { pub fn a(view self) -> i64 { ret 1; } fn b(view self) -> i64 { ret 2; } }\nextern \"C\" {\n  // abs\n  fn abs(x: i64) -> i64 eff {io};\n  // end\n}\nimpl S {}\ndrop S(self) { }\nconst drop: i64 = 1;\n// trailer";
    let res = three_way_merge_word_source(src, src, src);
    assert!(res.conflicts.is_empty(), "{:?}", res.conflicts);
    assert_eq!(res.merged, src);
}

#[test]
fn contextual_keywords_in_clauses_do_not_split_declarations() {
    let src = "opaque struct S { impl: i64, drop: i64 }\ninv impl < 100\ninv drop < 3\nfn f(impl: i64, drop: i64) -> i64 req impl < 100 req drop < 2 { ret 1; }\n";
    let keys: Vec<String> = declarations(src).into_keys().collect();
    assert_eq!(keys, ["fn:f", "struct:S"]);
}
