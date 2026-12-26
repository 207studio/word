#[path = "../src/scan.rs"]
mod scan;

use scan::{Piece, Scan};
use std::collections::BTreeMap;
use std::env;
use std::fmt::Write;
use std::fs;
use std::path::{Path, PathBuf};
use word_hash::sha256_hex;
use word_parse::{lexer::TokenKind, Parser};

const HEADER: &str = "file\towner\tordinal\tpath\tline\tcol\tstart\tend\tguard\tclause\tkind\tfrom\tto\tpredicate\tsha256\n";

fn sources(root: &Path, files: &mut Vec<PathBuf>) {
    for entry in fs::read_dir(root).unwrap() {
        let entry = entry.unwrap();
        let path = entry.path();
        if entry.file_type().unwrap().is_dir() {
            if !matches!(entry.file_name().to_str(), Some("target" | ".wordcache")) {
                sources(&path, files);
            }
        } else if path.extension().is_some_and(|suffix| suffix == "word") {
            files.push(path);
        }
    }
}

fn collect(file: &str, text: &str, out: &mut String) -> (usize, usize, usize) {
    let scan = Scan::new(text).unwrap();
    let syntax = Parser::new(scan.tokens.clone())
        .parse_program_syntax()
        .unwrap();
    let mut owners = BTreeMap::new();
    for f in syntax.functions {
        owners.insert((f.span.line, f.span.col), f.name);
    }
    for d in syntax.drops {
        owners.insert((d.span.line, d.span.col), format!("drop {}", d.type_name));
    }
    let pieces: Vec<_> = scan
        .pieces()
        .into_iter()
        .filter_map(|p| match p {
            Piece::Token(kind, span) => Some((kind, span)),
            Piece::Comment(_) => None,
        })
        .collect();
    let normalize = |start: usize, end: usize| {
        pieces[start..end]
            .iter()
            .map(|(_, span)| &text[span.clone()])
            .collect::<Vec<_>>()
            .join(" ")
    };
    let mut counts = (0, 0, 0);
    let mut ordinals = BTreeMap::new();
    let mut parents = Vec::new();
    for (i, (kind, span)) in pieces.iter().enumerate() {
        if **kind != TokenKind::While {
            continue;
        }
        let spot = scan.tokens[i].span;
        let owner = owners
            .range(..=(spot.line, spot.col))
            .next_back()
            .unwrap()
            .1;
        let ordinal = ordinals.entry(owner).or_insert(0);
        *ordinal += 1;
        let open = (i + 1..pieces.len())
            .find(|&j| *pieces[j].0 == TokenKind::LBrace)
            .unwrap();
        let mut depth = 0;
        let close = (open..pieces.len())
            .find(|&j| {
                match pieces[j].0 {
                    TokenKind::LBrace => depth += 1,
                    TokenKind::RBrace => depth -= 1,
                    _ => (),
                }
                depth == 0
            })
            .unwrap();
        parents.retain(|&(end, _)| i < end);
        parents.push((close, *ordinal));
        let path = parents
            .iter()
            .map(|(_, n)| n.to_string())
            .collect::<Vec<_>>()
            .join(".");
        let mut cuts = (i + 1..open)
            .filter(|&j| matches!(pieces[j].0, TokenKind::Inv | TokenKind::Dec))
            .collect::<Vec<_>>();
        cuts.push(open);
        let guard = normalize(i + 1, cuts[0]);
        counts.0 += 1;
        for (index, pair) in cuts.windows(2).enumerate() {
            let (a, b) = (pair[0], pair[1]);
            match pieces[a].0 {
                TokenKind::Inv => counts.1 += 1,
                TokenKind::Dec => counts.2 += 1,
                _ => unreachable!(),
            }
            let start = pieces[a].1.start;
            let end = pieces[b - 1].1.end;
            let hash = sha256_hex(&text.as_bytes()[start..end]);
            writeln!(out, "{file}\t{owner}\t{ordinal}\t{path}\t{}\t{}\t{}\t{}\t{guard}\t{}\t{}\t{start}\t{end}\t{}\t{hash}",
                spot.line, spot.col, span.start, pieces[close].1.end, index+1, normalize(a,a+1), normalize(a+1,b)).unwrap();
        }
    }
    counts
}

#[test]
fn written_loop_clauses_before_desugaring() {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let root = env::var_os("WORD3_SOURCES").map_or_else(|| repo.clone(), PathBuf::from);
    let live = root == repo;
    let mut positive = String::from(HEADER);
    let mut negative = String::from(HEADER);
    let mut failures = (0, 0, 0);
    for (dir, expected) in [
        ("examples", if live { (16, 18, 16) } else { (14, 16, 14) }),
        ("bench/kernels", (13, 13, 13)),
        (
            "std/word-std",
            if live { (59, 65, 58) } else { (29, 34, 28) },
        ),
    ] {
        let mut files = vec![];
        sources(&root.join(dir), &mut files);
        files.sort();
        let mut totals = (0, 0, 0);
        for file in files {
            let name = file
                .strip_prefix(&root)
                .unwrap()
                .to_str()
                .unwrap()
                .replace('\\', "/");
            let (output, counts) = match name.as_str() {
                "examples/bug_counterexamples.word" | "examples/v1_soundness_regressions.word" => {
                    (&mut negative, &mut failures)
                }
                _ => (&mut positive, &mut totals),
            };
            let (loops, inv, dec) = collect(&name, &fs::read_to_string(file).unwrap(), output);
            counts.0 += loops;
            counts.1 += inv;
            counts.2 += dec;
        }
        assert_eq!(totals, expected, "{dir}");
    }
    assert_eq!(failures, (6, 6, 6));
    for (file, collected) in [("positive.tsv", positive), ("negative.tsv", negative)] {
        if let Some(out) = env::var_os("WORD3_COLLECT") {
            fs::write(Path::new(&out).join(file), &collected).unwrap();
        } else {
            let frozen = fs::read_to_string(repo.join("bench/word3/loops").join(file)).unwrap();
            if file == "positive.tsv" && live {
                check_live_clauses(&collected, &frozen);
            } else {
                assert_eq!(collected, frozen, "{file}");
            }
        }
    }
}

fn clause_id(row: &str) -> [&str; 5] {
    let fields: Vec<_> = row.split('\t').collect();
    let owner = match fields[1] {
        "utf8_error" => "string_is_utf8",
        "map_append_i64" => "map_insert_i64",
        "map_append_u64" => "map_insert_u64",
        "map_append_str" => "map_insert_str",
        name => name,
    };
    [fields[0], owner, fields[2], fields[3], fields[9]]
}

fn check_live_clauses(collected: &str, frozen: &str) {
    let mut required: BTreeMap<_, _> = frozen.lines().map(|row| (clause_id(row), row)).collect();
    assert_eq!(required.len(), frozen.lines().count());
    let mut changes = include_str!("fixtures/live_loop_changes.tsv").lines();
    for row in collected.lines() {
        if required.remove(&clause_id(row)) != Some(row) {
            assert_eq!(changes.next(), Some(row));
        }
    }
    assert!(required.is_empty(), "missing clauses: {required:?}");
    assert_eq!(changes.next(), None);
}
