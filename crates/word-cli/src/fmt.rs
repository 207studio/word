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

fn scan_source(src: &str) -> Result<Scan, String> {
    if !src.contains("/*") {
        return Scan::new(src);
    }
    let mut masked = src.as_bytes().to_vec();
    let mut blocks = Vec::new();
    let mut from = 0;
    for (start, _) in src.match_indices("/*") {
        if start < from {
            continue;
        }
        let Ok(prefix) = Scan::new(&src[from..start + 2]) else {
            continue;
        };
        if !prefix
            .spans
            .iter()
            .rev()
            .nth(1)
            .is_some_and(|s| from + s.start == start + 1)
        {
            continue;
        }
        let end = src[start + 2..]
            .find("*/")
            .ok_or("unterminated block comment")?
            + start
            + 4;
        for byte in &mut masked[start..end] {
            if *byte != b'\n' {
                *byte = b' ';
            }
        }
        blocks.push(start..end);
        from = end;
    }
    let mut scan = Scan::new(std::str::from_utf8(&masked).unwrap())?;
    scan.comments.extend(blocks);
    Ok(scan)
}

pub fn format_source(src: &str) -> Result<String, String> {
    let scan = scan_source(src)?;
    let out = layout(src, &scan)?;
    if out != src {
        let after = scan_source(&out).map_err(|e| format!("internal error [E_FMT_INTERNAL]: the formatted text no longer lexes ({e}); nothing was written"))?;
        same_content(src, &scan, &out, &after)?;
        if layout(&out, &after)? != out {
            return Err(
                "internal error [E_FMT_INTERNAL]: unstable layout; nothing was written".into(),
            );
        }
    }
    Ok(out)
}

fn same_content(src: &str, before: &Scan, out: &str, after: &Scan) -> Result<(), String> {
    let refuse = |detail: String| {
        Err(format!(
            "internal error [E_FMT_INTERNAL]: {}; nothing was written",
            detail
        ))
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

#[derive(Clone, Default)]
struct Mark {
    end: usize,
    ends_node: bool,
    lines: usize,
    tight_left: bool,
    tight_right: bool,
}

fn syntax(scan: &Scan) -> Result<Vec<Mark>, String> {
    let mut parser = Parser::new(scan.tokens.clone());
    parser.track_ranges(
        scan.spans
            .iter()
            .map(|s| word_ast::ByteRange {
                file_id: 0,
                start: s.start,
                end: s.end,
            })
            .collect(),
    );
    parser.parse_program_syntax()?;
    let mut marks = vec![Mark::default(); scan.tokens.len()];
    for (key, origin) in parser.origins().unwrap().iter() {
        let word_ast::Origin::Source(range) = origin else {
            continue;
        };
        let start = scan.spans.partition_point(|s| s.start < range.start);
        let end = scan.spans.partition_point(|s| s.start < range.end);
        if start >= end {
            continue;
        }
        if key.lexical_child_path.is_empty() {
            use TokenKind::*;
            let head = if scan.tokens[start].kind == Pub && start + 1 < scan.tokens.len() {
                &scan.tokens[start + 1].kind
            } else {
                &scan.tokens[start].kind
            };
            marks[start].lines = match head {
                Import | Use | Type | Resource | Const => 1,
                Ident(w) if w == "ghost" => 1,
                _ => 2,
            };
        } else {
            marks[start].end = marks[start].end.max(end);
            marks[end - 1].ends_node = true;
        }
    }
    Ok(marks)
}

fn members(scan: &Scan, marks: &mut [Mark], first: usize, close: usize, expand: bool) {
    use TokenKind::*;
    let mut depth = 0;
    let mut methods = Vec::new();
    let mut arms = Vec::new();
    let mut arm = first;
    for i in first..close {
        match scan.tokens[i].kind {
            LBrace | LBracket | LParen => depth += 1,
            RBrace | RBracket | RParen => depth -= 1,
            Fn if depth == 0 && scan.tokens[i + 1].kind != LParen => {
                let mut start = i;
                if matches!(&scan.tokens[i - 1].kind, Ident(s) if s == "ghost" || s == "lemma") {
                    start -= 1;
                }
                if scan.tokens[start - 1].kind == Pub {
                    start -= 1;
                }
                methods.push(start);
            }
            FatArrow if depth == 0 => arms.push(arm),
            Comma if depth == 0 => arm = i + 1,
            _ => {}
        }
    }
    let expand = expand || methods.len() > 1;
    let starts = if methods.is_empty() { arms } else { methods };
    if expand && !starts.is_empty() {
        for i in starts {
            marks[i].lines = 1;
        }
        marks[close].lines = 1;
    }
}

fn block(src: &str, scan: &Scan, marks: &mut [Mark], open: usize, close: usize) {
    use TokenKind::*;
    let tokens = &scan.tokens;
    let spans = &scan.spans;
    if close == open + 1 {
        marks[close].tight_left = src[spans[open].end..spans[close].start].trim().is_empty();
        return;
    }
    let prev = &tokens[open - 1].kind;
    let first = open + 1;
    let range = marks[open].end == close + 1;
    let predicate = matches!(&tokens[first].kind, Ident(name) if name == "v")
        && matches!(prev, I64 | Bool | Ident(_))
        && matches!(tokens[open - 2].kind, Eq | Colon);
    let path = matches!(prev, ColonColon);
    let effect = matches!(prev, Eff);
    if range || predicate || path || effect {
        marks[open].tight_left = !effect;
        let tight = !effect
            || (spans[open].start > spans[open - 1].end
                && spans[open].end == spans[first].start
                && spans[close - 1].end == spans[close].start);
        marks[open].tight_right = tight;
        marks[close].tight_left = tight;
        return;
    }

    let compressed =
        spans[open].end == spans[first].start || spans[close - 1].end == spans[close].start;
    let multiline = tokens[open].span.line != tokens[close].span.line;
    let nested = marks[first..close].iter().any(|m| m.lines > 0);
    let mut statements = Vec::new();
    let mut next = first;
    while next < close {
        let end = marks[next].end;
        if end <= next || end > close {
            members(scan, marks, first, close, compressed || nested || multiline);
            return;
        }
        statements.push(next);
        next = end;
        while next < close && matches!(tokens[next].kind, Semi) {
            next += 1;
        }
    }
    if statements.len() == 1 && !compressed && !nested && !multiline {
        return;
    }
    let inline_header = src[spans[open].end..spans[first].start]
        .trim_start()
        .starts_with("//");
    for i in statements {
        if multiline
            && i > first
            && tokens[i - 1].kind == Semi
            && src[spans[i - 2].clone()].starts_with('\'')
        {
            continue;
        }
        marks[i].lines = 1;
    }
    if !inline_header || compressed || nested {
        marks[close].lines = 1;
    }
}

fn spacing(src: &str, scan: &Scan, marks: &mut [Mark]) {
    use TokenKind::*;
    let mut braces = Vec::new();
    let mut params = false;
    let spans = &scan.spans;
    for (i, token) in scan.tokens.iter().enumerate() {
        let prev = i.checked_sub(1).map(|p| &scan.tokens[p].kind);
        let next = scan.tokens.get(i + 1).map(|t| &t.kind);
        let binary = i > 0 && marks[i - 1].ends_node && marks.get(i + 1).is_some_and(|m| m.end > 0);
        let (left, right) = match &token.kind {
            LBrace => {
                braces.push(i);
                continue;
            }
            RBrace => {
                block(src, scan, marks, braces.pop().unwrap(), i);
                continue;
            }
            Colon | Comma | Semi | RBracket => (true, false),
            RParen => {
                let padded_literal = matches!(prev, Some(Str(_)))
                    && spans[i - 1].end < spans[i].start
                    && (src[spans[i - 1].clone()].starts_with("\"\"\"")
                        || src[spans[i - 1].clone()].contains('\n'));
                (!padded_literal, false)
            }
            LParen | LBracket => {
                let resource_states = token.kind == LBracket
                    && matches!(prev, Some(Ident(_)))
                    && i >= 2
                    && scan.tokens[i - 2].kind == Resource;
                let ret_index = token.kind == LBracket
                    && matches!(prev, Some(Ret))
                    && spans[i - 1].end == spans[i].start;
                let call = !resource_states
                    && (ret_index
                        || matches!(
                            prev,
                            Some(Ident(_) | New | RParen | RBracket | Fn | Question)
                        )
                        || matches!(prev, Some(Gt | Shr)) && marks[i - 1].tight_left);
                (call, true)
            }
            At | ColonColon => (true, true),
            Dot => (
                marks[i].end == 0
                    && matches!(
                        prev,
                        Some(Ident(_) | RParen | RBracket | RBrace | Question | Int(_) | Ret)
                    ),
                true,
            ),
            DotDot | DotDotEq => {
                if token.kind == DotDot && matches!(next, Some(RBrace)) {
                    (false, false)
                } else {
                    let end = marks[i + 1].end;
                    let spaced = token.kind == DotDotEq
                        && end > i
                        && scan.tokens[end].kind == LBrace
                        && scan.tokens[end + 1].kind == RBrace
                        && spans[i - 1].end < spans[i].start
                        && spans[i].end < spans[i + 1].start;
                    (!spaced, !spaced)
                }
            }
            Lt if !binary => (true, true),
            Gt | Shr | Ge if !binary => (true, false),
            Minus if !binary => (false, true),
            Bang => (false, true),
            Pipe if params => {
                params = false;
                (true, false)
            }
            Pipe if !binary
                && matches!(
                    prev,
                    Some(Eq | LParen | LBracket | Comma | Ret | FatArrow | LBrace)
                )
                || matches!(prev, Some(Ident(name)) if name == "move") =>
            {
                params = true;
                (false, true)
            }
            Question if matches!(next, Some(Question)) && spans[i].end == spans[i + 1].start => {
                (false, true)
            }
            Question => (true, false),
            _ => continue,
        };
        marks[i].tight_left = left;
        marks[i].tight_right = right;
    }
}

fn layout(src: &str, scan: &Scan) -> Result<String, String> {
    use TokenKind::*;
    let mut marks = syntax(scan)?;
    spacing(src, scan, &mut marks);
    let mut out = String::with_capacity(src.len() + 16);
    let mut indent = 0usize;
    let mut match_clause = None;
    let mut clause = false;
    let mut pending_match = false;
    let mut end = 0;
    let mut index = 0;
    let mut tight = false;
    let mut leading_comment = false;
    for piece in scan.pieces() {
        let span = piece.span();
        let mut lines = src[end..span.start].matches('\n').count().min(2);
        let mut join = false;
        let mut next_tight = false;
        if let Piece::Token(kind, _) = piece {
            let mark = &marks[index];
            index += 1;
            if !leading_comment && index > 1 {
                lines = lines.max(mark.lines);
            }
            if matches!(kind, RBrace)
                && matches!(scan.tokens[index - 2].kind, LBrace)
                && scan.spans[index - 2].end == end
                && scan.tokens[index - 2].span.line == scan.tokens[index - 1].span.line
            {
                lines = 0;
            }
            leading_comment = false;
            join = tight || mark.tight_left;
            next_tight = mark.tight_right;
            if matches!(kind, RBrace) {
                indent = indent.saturating_sub(1);
            }
            if lines > 0 {
                clause = matches!(kind, Req | Ens | Dec | Eff) || indent > 0 && matches!(kind, Inv);
            }
            if matches!(kind, Match) && clause {
                pending_match = true;
            }
        } else {
            if lines > 0 && !leading_comment && index > 0 && marks[index].lines == 2 {
                lines = 2;
            }
            leading_comment |= lines > 0 || index == 0;
            clause = false;
        }
        if !out.is_empty() {
            if lines > 0 {
                let level = indent + usize::from(clause || match_clause.is_some());
                out.push_str(&"\n".repeat(lines));
                out.push_str(&"    ".repeat(level));
            } else if !join {
                out.push(' ');
            }
        }
        out.push_str(&src[span.clone()]);
        end = span.end;
        tight = next_tight;
        match piece {
            Piece::Token(LBrace, _) => {
                if pending_match {
                    match_clause.get_or_insert(indent);
                    pending_match = false;
                }
                indent += 1;
            }
            Piece::Token(RBrace, _) if match_clause == Some(indent) => match_clause = None,
            _ => {}
        }
    }
    if !out.is_empty() {
        out.push('\n');
    }
    Ok(out)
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
