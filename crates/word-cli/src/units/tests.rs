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
    let decl = declarations(src)
        .remove("fn:logged")
        .expect("fn:logged extracted");
    assert!(decl.contains("io.println(x)"), "truncated decl: {}", decl);
    assert!(decl.contains("ret x"), "truncated decl: {}", decl);
    assert!(
        decl.ends_with('}'),
        "decl must include closing brace: {}",
        decl
    );
}

#[test]
fn test_header_deletion_exact_line_match() {
    let base = "use math_extra::foo\nuse math::bar\n\npub fn f() -> i64 {\n  ret 1\n}\n";
    let a = "use math_extra::foo\n\npub fn f() -> i64 {\n  ret 2\n}\n";
    let b = "use math_extra::foo\nuse math::bar\n\npub fn f() -> i64 {\n  ret 1\n}\n\npub fn g() -> i64 {\n  ret 3\n}\n";
    let res = three_way_merge_word_source(base, a, b);
    assert!(
        res.conflicts.is_empty(),
        "unexpected conflicts: {:?}",
        res.conflicts
    );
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
fn disjoint_spec_edits_preserve_compact_units() {
    let base = concat!(
        "struct S { n:i64, ghost xs:Seq<i64> }\r\n",
        "model key value:i64 = n\r\n",
        "ghost model version:i64 = 1\r\n",
        "impl S {}\r\n",
        "impl S {pub ghost fn size(view self) -> i64 {ret self.n;}}",
        "lemma fn check() {assert(true);}",
    );
    let a = base.replace("version:i64 = 1", "version:i64 = 2");
    let b = base.replace("ret self.n;", "ret self.n + 1;");
    let merged = three_way_merge_word_source(base, &a, &b);
    assert!(merged.conflicts.is_empty(), "{:?}", merged.conflicts);
    assert_eq!(merged.merged, a.replace("ret self.n;", "ret self.n + 1;"));
    let units = declarations(&merged.merged);
    assert!(units["struct:S"].ends_with("ghost model version:i64 = 2"));
    assert!(units["fn:check"].starts_with("lemma fn"));
}

#[test]
fn only_line_comments_require_a_newline_before_the_next_function() {
    let base = "fn f() {}";
    let b = "fn f() {}fn g() {}";
    for (a, separator) in [("fn f() {let s = \"//\";}", ""), ("fn f() {} // end", "\n")] {
        let merged = three_way_merge_word_source(base, a, b);
        assert!(merged.conflicts.is_empty(), "{:?}", merged.conflicts);
        assert_eq!(merged.merged, format!("{a}{separator}fn g() {{}}"));
    }
}

#[test]
fn proof_declarations_merge_separately_from_their_owners() {
    let base = "struct Size { n:i64 }\ninv n >= 0\nghost fn valid(x:i64) -> bool { ret x >= 0; }\nfn next() -> i64 { ret 1; }\n";
    let a = base.replace("n >= 0", "n >= 1");
    let b = base.replace("x >= 0", "x >= 1");
    let joined = three_way_merge_word_source(base, &a, &b);
    assert!(joined.conflicts.is_empty(), "{:?}", joined.conflicts);
    assert_eq!(joined.merged, base.replace(">= 0", ">= 1"));
    assert!(declarations(base)["fn:valid"].starts_with("ghost fn"));
}

#[test]
fn contextual_keywords_in_clauses_do_not_split_declarations() {
    let src = "struct Bounds { impl: i64, drop: i64 }
               opaque struct S { b: Bounds }
               inv b.impl < 100
               inv b.drop < 3
               fn f(b: Bounds) -> i64 req b.impl < 100 req b.drop < 2 { ret 1; }";
    let keys: Vec<String> = declarations(src).into_keys().collect();
    assert_eq!(keys, ["fn:f", "struct:Bounds", "struct:S"]);
}

struct Random(u64);

impl Random {
    fn below(&mut self, bound: u64) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        (self.0 >> 33) % bound
    }

    fn one_in(&mut self, bound: u64) -> bool {
        self.below(bound) == 0
    }
}

#[derive(Clone, PartialEq)]
enum Block {
    Note(String),
    Function(String, u64, bool),
    Extern(Vec<String>, bool),
    Impl(Vec<(String, u64)>, bool),
}

fn render(blocks: &[Block]) -> String {
    let text = |block: &Block| match block {
        Block::Note(text) => format!("// {}\n", text),
        Block::Function(name, value, documented) => {
            let lead = if *documented {
                format!("// about {}\n", name)
            } else {
                String::new()
            };
            format!("{}fn {}() -> i64 {{ ret {}; }}\n", lead, name, value)
        }
        Block::Extern(names, documented) => {
            let lead = if *documented {
                format!("// about {}\n", names[0])
            } else {
                String::new()
            };
            let body: String = names
                .iter()
                .map(|n| format!("    fn {}(x: i64) -> i64 eff {{ io }};\n", n))
                .collect();
            format!("{}extern \"C\" {{\n{}}}\n", lead, body)
        }
        Block::Impl(methods, documented) => {
            let lead = if *documented {
                format!("// about {}\n", methods[0].0)
            } else {
                String::new()
            };
            let body: String = methods
                .iter()
                .map(|(n, v)| format!("    fn {}(view self) -> i64 {{ ret {}; }}\n", n, v))
                .collect();
            format!("{}impl P {{\n{}}}\n", lead, body)
        }
    };
    blocks.iter().map(text).collect::<Vec<_>>().join("\n")
}

fn fresh_block(random: &mut Random, next: &mut usize) -> Block {
    let mut name = |prefix: &str| {
        *next += 1;
        format!("{}{}_", prefix, next)
    };
    match random.below(4) {
        0 => Block::Note(name("note ")),
        1 => Block::Function(name("f"), 1, random.one_in(2)),
        2 => Block::Extern(
            (0..1 + random.below(3)).map(|_| name("e")).collect(),
            random.one_in(2),
        ),
        _ => Block::Impl(
            (0..1 + random.below(3)).map(|_| (name("m"), 1)).collect(),
            random.one_in(2),
        ),
    }
}

fn edited(
    random: &mut Random,
    next: &mut usize,
    base: &[Block],
    mine: impl Fn(usize) -> bool,
) -> Vec<Vec<Block>> {
    let mut out: Vec<Vec<Block>> = Vec::new();
    for (index, block) in base.iter().enumerate() {
        let mut here = Vec::new();
        if random.one_in(4) {
            here.push(fresh_block(random, next));
        }
        if !mine(index) {
            here.push(block.clone());
        } else if !random.one_in(3) {
            here.push(match block.clone() {
                Block::Note(text) => Block::Note(format!("{}edited", text)),
                Block::Function(name, _, documented) => Block::Function(name, 7, documented),
                Block::Extern(mut names, documented) => {
                    *next += 1;
                    names.push(format!("e{}_", next));
                    Block::Extern(names, documented)
                }
                Block::Impl(mut methods, documented) => {
                    methods.last_mut().expect("method").1 = 7;
                    Block::Impl(methods, documented)
                }
            });
        }
        out.push(here);
    }
    out
}

fn sorted_lines(blocks: &[Block]) -> Vec<String> {
    let mut lines: Vec<String> = render(blocks)
        .lines()
        .filter(|l| !l.is_empty())
        .map(str::to_string)
        .collect();
    lines.sort();
    lines
}

#[test]
fn edits_of_different_blocks_always_merge_to_exactly_both_edits() {
    for seed in 0..500 {
        let mut random = Random(seed);
        let mut next = 0;
        let base: Vec<Block> = (0..1 + random.below(7))
            .map(|_| fresh_block(&mut random, &mut next))
            .collect();
        let a = edited(&mut random, &mut next, &base, |i| i % 2 == 0);
        let b = edited(&mut random, &mut next, &base, |i| i % 2 == 1);
        let mut expected: Vec<Block> = Vec::new();
        for (index, block) in base.iter().enumerate() {
            let owner = if index % 2 == 0 { &a[index] } else { &b[index] };
            for side in [&a[index], &b[index]] {
                expected.extend(
                    side.iter()
                        .filter(|x| *x != block && !owner.contains(x))
                        .cloned(),
                );
            }
            expected.extend(owner.iter().cloned());
        }
        let (base, a, b) = (render(&base), render(&a.concat()), render(&b.concat()));
        let result = three_way_merge_word_source(&base, &a, &b);
        let shown = format!(
            "seed {}\n--- base\n{}--- a\n{}--- b\n{}--- merged\n{}",
            seed, base, a, b, result.merged
        );
        assert!(
            result.conflicts.is_empty(),
            "{:?} {}",
            result.conflicts,
            shown
        );
        let mut lines: Vec<String> = result
            .merged
            .lines()
            .filter(|l| !l.is_empty())
            .map(str::to_string)
            .collect();
        let merged: Vec<&str> = result.merged.lines().collect();
        lines.sort();
        assert_eq!(lines, sorted_lines(&expected), "{}", shown);
        for pair in merged.windows(2) {
            assert!(
                !pair[0].starts_with("// note") || pair[1].is_empty(),
                "{}",
                shown
            );
            if let Some(name) = pair[0].strip_prefix("// about ") {
                assert!(
                    pair[1].contains(name) || pair[1].ends_with('{'),
                    "{}",
                    shown
                );
            }
        }
        for (side, text) in [("a", &a), ("b", &b)] {
            let alone = if side == "a" {
                three_way_merge_word_source(&base, text, &base)
            } else {
                three_way_merge_word_source(&base, &base, text)
            };
            let sorted = |t: &str| {
                let mut lines: Vec<String> = t
                    .lines()
                    .filter(|l| !l.is_empty())
                    .map(str::to_string)
                    .collect();
                lines.sort();
                lines
            };
            assert!(alone.conflicts.is_empty(), "{}", shown);
            assert_eq!(sorted(&alone.merged), sorted(text), "{}", shown);
        }
    }
}
