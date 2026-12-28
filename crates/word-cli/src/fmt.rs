use std::collections::BTreeSet;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::process;

use word_parse::lexer::TokenKind;
use word_parse::parser::Parser;

use crate::scan::{Piece, Scan};
use crate::source;

pub fn cmd_fmt(args: &[String]) {
    let mut check_only = false;
    let mut paths: Vec<String> = Vec::new();
    for a in args {
        if a == "--check" {
            check_only = true;
        } else if a == "-h" || a == "--help" {
            eprintln!("Usage: wordc fmt [--check] <file.word|dir>...");
            process::exit(0);
        } else if a.starts_with('-') {
            eprintln!("wordc fmt: unknown flag '{}'", a);
            process::exit(2);
        } else {
            paths.push(a.clone());
        }
    }
    if paths.is_empty() {
        eprintln!("Usage: wordc fmt [--check] <file.word|dir>...");
        process::exit(2);
    }

    let mut walk = Walk::default();
    for p in &paths {
        walk.argument(Path::new(p));
    }
    let Walk {
        mut files,
        mut failed,
        ..
    } = walk;
    files.sort();
    files.dedup();

    let mut unformatted = 0usize;
    for file in &files {
        let src = match source::read(file) {
            Ok(s) => s,
            Err(e) => {
                eprintln!("wordc fmt: cannot read {}: {}", file.display(), e);
                failed += 1;
                continue;
            }
        };
        let formatted = match format_source(&src) {
            Ok(s) => s,
            Err(e) => {
                eprintln!("wordc fmt: {}: {}", file.display(), e);
                failed += 1;
                continue;
            }
        };
        if *formatted != *src {
            if check_only {
                eprintln!("would reformat {}", file.display());
                unformatted += 1;
            } else {
                if let Err(e) = replace(file, &src, &formatted) {
                    eprintln!("wordc fmt: failed to write {}: {}", file.display(), e);
                    failed += 1;
                }
            }
        }
    }

    if failed > 0 {
        process::exit(2);
    }
    if check_only && unformatted > 0 {
        process::exit(1);
    }
}

fn replace(path: &Path, expected: &str, content: &str) -> io::Result<()> {
    let target = fs::canonicalize(path)?;
    let original = source::lock(&target)?;
    let meta = original.metadata()?;
    if !meta.is_file() {
        return Err(io::Error::other(
            "not a regular file; use `--check` to only inspect it",
        ));
    }
    source::replace(&target, content, meta.permissions(), ".fmt.tmp", || {
        if fs::canonicalize(path)? != target || fs::read(&target)? != expected.as_bytes() {
            return Err(io::Error::other("source changed during formatting"));
        }
        Ok(())
    })
}

#[derive(Default)]
struct Walk {
    files: Vec<PathBuf>,
    visited: BTreeSet<PathBuf>,
    failed: usize,
}

impl Walk {
    fn report(&mut self, path: &Path, error: &io::Error) {
        eprintln!("wordc fmt: cannot read {}: {}", path.display(), error);
        self.failed += 1;
    }

    fn argument(&mut self, path: &Path) {
        match fs::metadata(path) {
            Ok(meta) if meta.is_dir() => self.directory(path),
            Ok(_) => self.files.push(path.to_path_buf()),
            Err(e) => self.report(path, &e),
        }
    }

    fn directory(&mut self, path: &Path) {
        match fs::canonicalize(path) {
            Ok(canonical) if !self.visited.insert(canonical.clone()) => return,
            Ok(_) => {}
            Err(e) => return self.report(path, &e),
        }
        let listed = fs::read_dir(path).and_then(|entries| {
            entries
                .map(|e| e.map(|e| e.path()))
                .collect::<io::Result<Vec<_>>>()
        });
        let mut children = match listed {
            Ok(children) => children,
            Err(e) => return self.report(path, &e),
        };
        children.sort();
        for child in children {
            let name = child.file_name().and_then(|n| n.to_str()).unwrap_or("");
            if name.starts_with('.') || name == "target" {
                continue;
            }
            match fs::symlink_metadata(&child) {
                Ok(meta) if meta.is_dir() => self.directory(&child),
                Ok(meta) if meta.is_file() && child.extension().is_some_and(|e| e == "word") => {
                    self.files.push(child);
                }
                Ok(_) => {}
                Err(e) => self.report(&child, &e),
            }
        }
    }
}

pub fn format_source(src: &str) -> Result<String, String> {
    let scan = Scan::new(src)?;
    Parser::new(scan.tokens.clone()).parse_program_syntax()?;
    let out = layout(src, &scan.pieces());
    same_content(src, &scan, &out)?;
    Ok(out)
}

fn same_content(src: &str, before: &Scan, out: &str) -> Result<(), String> {
    let refuse = |detail: String| {
        Err(format!(
            "internal error [E_FMT_INTERNAL]: {}; nothing was written",
            detail
        ))
    };
    let after = match Scan::new(out) {
        Ok(after) => after,
        Err(e) => return refuse(format!("the formatted text no longer lexes ({})", e)),
    };
    let (old, new) = (before.pieces(), after.pieces());
    let changed = old
        .iter()
        .map(Some)
        .chain(std::iter::repeat(None))
        .zip(new.iter().map(Some).chain(std::iter::repeat(None)))
        .take(old.len().max(new.len()))
        .find(|(x, y)| match (x, y) {
            (Some(Piece::Token(k, x)), Some(Piece::Token(l, y))) => {
                k != l || src[x.clone()] != out[y.clone()]
            }
            (Some(Piece::Comment(x)), Some(Piece::Comment(y))) => src[x.clone()] != out[y.clone()],
            _ => true,
        });
    let Some((x, y)) = changed else { return Ok(()) };
    let show = |text: &str, piece: Option<&Piece>| {
        piece.map_or("nothing".to_string(), |p| {
            format!("`{}`", text[p.span()].escape_debug())
        })
    };
    refuse(format!(
        "formatting would replace {} with {}",
        show(src, x),
        show(out, y)
    ))
}

fn range_openings(pieces: &[Piece]) -> BTreeSet<usize> {
    let mut ranges = BTreeSet::new();
    let mut brace = None;
    let mut has_bound = false;
    let mut separator = false;
    for piece in pieces {
        match piece {
            Piece::Token(TokenKind::LBrace, span) => {
                brace = Some(span.start);
                has_bound = false;
                separator = false;
            }
            Piece::Token(TokenKind::RBrace, _) => {
                if let Some(start) = brace.take().filter(|_| separator && has_bound) {
                    ranges.insert(start);
                }
            }
            Piece::Token(TokenKind::DotDot | TokenKind::DotDotEq, _) if has_bound => {
                separator = true;
                has_bound = false;
            }
            Piece::Token(
                TokenKind::Int(_)
                | TokenKind::IntMinMag
                | TokenKind::WideMagnitude(_)
                | TokenKind::Ident(_),
                _,
            ) => has_bound = true,
            Piece::Token(TokenKind::Minus | TokenKind::ColonColon | TokenKind::Dot, _)
            | Piece::Comment(_) => {}
            _ => brace = None,
        }
    }
    ranges
}

fn layout(src: &str, pieces: &[Piece]) -> String {
    let ranges = range_openings(pieces);
    let mut in_range = false;
    let mut out = String::with_capacity(src.len() + 16);
    let mut indent = 0usize;
    let mut match_clause = None;
    let mut end = 0;
    let mut rest = pieces;
    while let Some(first) = rest.first() {
        let breaks = src[end..first.span().start].matches('\n').count();
        if breaks > 1 && !out.is_empty() {
            out.push('\n');
        }
        let len = 1 + rest
            .windows(2)
            .take_while(|pair| !src[pair[0].span().end..pair[1].span().start].contains('\n'))
            .count();
        let (line, following) = rest.split_at(len);
        let is_close = |piece: &&Piece| matches!(piece, Piece::Token(TokenKind::RBrace, _));
        let clause = matches!(
            first,
            Piece::Token(
                TokenKind::Req | TokenKind::Ens | TokenKind::Dec | TokenKind::Eff,
                _
            )
        ) || (indent > 0 && matches!(first, Piece::Token(TokenKind::Inv, _)));
        let level = indent.saturating_sub(line.iter().take_while(is_close).count())
            + usize::from(clause || match_clause.is_some());
        out.push_str(&"    ".repeat(level));
        end = first.span().start;
        let mut pending_match = false;
        for piece in line {
            let span = piece.span();
            if matches!(piece, Piece::Token(TokenKind::LBrace, _)) {
                in_range = ranges.contains(&span.start);
            }
            let spaced = matches!(piece, Piece::Comment(_)) && span.start != first.span().start;
            if spaced || (!in_range && span.start > end) {
                out.push(' ');
            }
            out.push_str(&src[span.clone()]);
            end = span.end;
            if matches!(piece, Piece::Token(TokenKind::RBrace, _)) {
                in_range = false;
            }
            match piece {
                Piece::Token(TokenKind::Match, _) if clause => pending_match = true,
                Piece::Token(TokenKind::LBrace, _) => {
                    if pending_match {
                        match_clause.get_or_insert(indent);
                        pending_match = false;
                    }
                    indent += 1;
                }
                Piece::Token(TokenKind::RBrace, _) => {
                    indent = indent.saturating_sub(1);
                    if match_clause == Some(indent) {
                        match_clause = None;
                    }
                }
                _ => {}
            }
        }
        out.push('\n');
        rest = following;
    }
    out
}

#[cfg(test)]
mod tests {
    use super::format_source;

    #[test]
    fn formatting_rejects_a_locked_or_repaired_source() {
        let dir = crate::link::TempDir::create().unwrap();
        let file = dir.path.join("f.word");
        let old = "fn f() {let i = 3; while !(i <= 0) {i=i-1}}";
        let formatted = format_source(old).unwrap();
        std::fs::write(&file, old).unwrap();
        let guard = crate::source::lock(&file).unwrap();
        assert!(super::replace(&file, old, &formatted).is_err());
        drop(guard);
        let repaired = old.replace(" {i=", " dec i {i=");
        std::fs::write(&file, &repaired).unwrap();
        assert!(super::replace(&file, old, &formatted).is_err());
        assert_eq!(std::fs::read_to_string(&file).unwrap(), repaired);
        assert_eq!(std::fs::read_dir(dir.path.as_path()).unwrap().count(), 1);
    }

    #[test]
    fn borrowed_places_and_collection_loops_keep_source_syntax() {
        let src = "struct Lexer { src:  view Slice<u8>, pos: i64 }\nconst TABLE: [u64; 1] = [0xffff_ffff_ffff_ffff]\nfn scan(inout x: Lexer) {\nlet  view r = x.src\nlet  inout slot = x.pos\nfor ch in r {\nmatch  inout tree { .Pair(a, b) => { a.rows[i][j].n = ch }, _ => {} }\n}\n}\n";
        let out = format_source(src).unwrap();
        assert!(out.contains("src: view Slice<u8>"));
        assert!(out.contains("0xffff_ffff_ffff_ffff"));
        assert!(
            out.contains("\n    let view r = x.src\n    let inout slot = x.pos\n    for ch in r {")
        );
        assert!(out.contains("\n        match inout tree { .Pair(a, b) => { a.rows[i][j].n = ch }"));
        assert_eq!(format_source(&out).unwrap(), out);
    }

    #[test]
    fn tuples_ranges_and_indexed_writes_keep_source_syntax() {
        let src = "enum E { Pair(i64, bool) }\nstruct S { n: u8 { 0 ..= 7 } }\nfn f(a: Slice<S>, e: E, p: (i64, bool)) {\nlet (i, b) = p\nwhile b {\nmatch e { .Pair(x, y) => { a[i].n = (x, y).0 }, _ => { continue } }\n}\n}\n";
        let text = format_source(src).unwrap();
        assert!(text.contains("n: u8{0..=7}"));
        assert!(text.contains("\n    let (i, b) = p\n"));
        assert!(text.contains(
            "\n        match e { .Pair(x, y) => { a[i].n = (x, y).0 }, _ => { continue } }"
        ));
        assert_eq!(format_source(&text).unwrap(), text);
    }

    #[test]
    fn closures_preserve_operators_effects_and_block_layout() {
        let src = "fn run<F: FnMut(i64 { -3 .. 4 }) -> i64 { -4 ..= 7 } eff { io.read }>(f: F) {\nlet g = move |x: i64 { -3 .. 4 }| -> i64 { -4 ..= 7 } {\nret f(x | 1)\n}\nlet h = || true || false\n}\n";
        let formatted = format_source(src).unwrap();
        assert_eq!(formatted, "fn run<F: FnMut(i64{-3..4}) -> i64{-4..=7} eff { io.read }>(f: F) {\n    let g = move |x: i64{-3..4}| -> i64{-4..=7} {\n        ret f(x | 1)\n    }\n    let h = || true || false\n}\n");
        assert_eq!(format_source(&formatted).unwrap(), formatted);
    }

    #[test]
    fn proof_clauses_reparse_and_format_idempotently() {
        let src = "lemma  fn  check(n: i64)\nreq  forall i in 0..n => i < n\n{\nghost  let saved: i64 = n\nassert(exists j in 0..=saved => j == n)\n}\n";
        let out = format_source(src).unwrap();
        assert_eq!(out, "lemma fn check(n: i64)\n    req forall i in 0..n => i < n\n{\n    ghost let saved: i64 = n\n    assert(exists j in 0..=saved => j == n)\n}\n");
        assert_eq!(format_source(&out).unwrap(), out);
    }

    #[test]
    fn key_model_keeps_its_modifier_and_top_level_indent() {
        let src = "struct K { bytes: Bytes }\n  model  key  units: Seq<u8> = bytes.items\n";
        let formatted = format_source(src).unwrap();
        assert_eq!(
            formatted,
            "struct K { bytes: Bytes }\nmodel key units: Seq<u8> = bytes.items\n"
        );
        assert_eq!(format_source(&formatted).unwrap(), formatted);
    }

    #[test]
    fn ghost_models_and_contract_match_arms_keep_their_scopes() {
        let src = "struct S {\nghost  xs: Seq<i64>,\n}\nghost  model n: i64\nghost  fn f(x: S) -> Result\nens  match ret {\nResult::Ok(n) => n >= 0,\nResult::Err(_) => true\n}\n{\nghost  x.n = 1\nret Result::Ok(1)\n}\n";
        let out = format_source(src).unwrap();
        assert_eq!(out, "struct S {\n    ghost xs: Seq<i64>,\n}\nghost model n: i64\nghost fn f(x: S) -> Result\n    ens match ret {\n        Result::Ok(n) => n >= 0,\n        Result::Err(_) => true\n    }\n{\n    ghost x.n = 1\n    ret Result::Ok(1)\n}\n");
        assert_eq!(format_source(&out).unwrap(), out);
    }

    #[test]
    fn ranges_keep_spelling_and_format_idempotently() {
        let src = "type Full = u64 { 0 ..= 18_446_744_073_709_551_615 }\nfn f(v: i64, x: i64 { -1 .. v }) -> i64{0 ..= v} {\nlet n: Full = 0\nfor i in 0 ..= v {}\nret x\n}\n";
        let formatted = format_source(src).unwrap();
        assert!(formatted.contains("u64{0..=18_446_744_073_709_551_615}"));
        assert!(formatted.contains("i64{-1..v}) -> i64{0..=v}"));
        assert!(formatted.contains("\n    let n: Full = 0\n"));
        assert!(formatted.contains("for i in 0 ..= v {}"));
        assert_eq!(format_source(&formatted).unwrap(), formatted);
    }

    #[test]
    fn loop_invariants_align_with_decreases_and_models_keep_top_level_invariants() {
        let source = "opaque struct T { x: i64 }\nmodel n: i64 = x\ninv n >= 0\nfn run() {\nlet i = 2\nwhile i > 0\ninv i >= 0\ndec i\n{\ni = i - 1\n}\n}\n";
        let formatted = format_source(source).unwrap();
        assert!(formatted.contains("\nmodel n: i64 = x\ninv n >= 0\n"));
        assert!(formatted.contains("\n    while i > 0\n        inv i >= 0\n        dec i\n    {"));
        assert_eq!(format_source(&formatted).unwrap(), formatted);
    }

    #[test]
    fn fmt_is_idempotent_and_preserves_comments_and_m2a_syntax() {
        let messy = r#"
// Header comment
opaque struct Counter {
  n: i64,
}
model val: i64 = n
inv val >= 0


impl Counter {
pub fn new() -> Self
ens ret.val == 0
{
    ret Self { n: 0 };
}
}
"#;
        let first = format_source(messy).expect("format 1");
        let second = format_source(&first).expect("format 2");
        assert_eq!(first, second, "wordc fmt must be idempotent");
        assert!(first.contains("// Header comment"));
        assert!(first.contains("    pub fn new() -> Self\n"));
        assert!(first.contains("        ens ret.val == 0\n"));
    }
}
