use std::collections::BTreeSet;
use word_ast::{Applicability, EditCandidate, SourceSnapshot};
use word_hash::sha256_hex;
use word_parse::lexer::{tokenize, TokenKind};

use super::replay::Problem;
use crate::scan::Scan;

const LIMIT: usize = 8;

pub struct History {
    hashes: BTreeSet<String>,
    remaining: usize,
}

impl History {
    pub fn new(text: &str) -> Self {
        Self {
            hashes: BTreeSet::from([sha256_hex(text.as_bytes())]),
            remaining: LIMIT,
        }
    }

    pub fn visit(&mut self, text: &str) -> bool {
        self.hashes.insert(sha256_hex(text.as_bytes()))
    }

    pub fn apply(
        &mut self,
        text: &str,
        problems: &[Problem],
        matches: impl Fn(&str) -> bool,
    ) -> Option<String> {
        let snapshot = SourceSnapshot::new(0, text);
        let hash = sha256_hex(text.as_bytes());
        let mut selected = Vec::new();
        for problem in problems {
            let Some(first) = problem
                .edits
                .iter()
                .find(|e| e.applicability == Applicability::Certain)
            else {
                continue;
            };
            if !matches(&problem.file) {
                return None;
            }
            for edit in &problem.edits {
                if edit.group != first.group {
                    if edit.applicability == Applicability::Certain {
                        return None;
                    }
                    continue;
                }
                self.remaining = self.remaining.checked_sub(1)?;
                let start = snapshot.span(edit.start_byte)?;
                let end = snapshot.span(edit.end_byte)?;
                if edit.applicability != Applicability::Certain
                    || edit.file != problem.file
                    || edit.source_sha256 != hash
                    || edit.start_byte != edit.end_byte
                    || (start.line, start.col, end.line, end.col)
                        != (edit.start_line, edit.start_col, edit.end_line, edit.end_col)
                {
                    return None;
                }
                selected.push((problem, edit));
            }
        }
        if selected.is_empty() {
            return None;
        }
        selected.sort_by_key(|(_, e)| e.start_byte);
        if selected
            .windows(2)
            .any(|pair| pair[0].1.end_byte >= pair[1].1.start_byte)
        {
            return None;
        }
        let mut out = text.to_string();
        for (problem, edit) in selected.into_iter().rev() {
            out = insert(&out, problem, edit)?;
        }
        self.visit(&out).then_some(out)
    }
}

fn proof_position(tokens: &[word_parse::lexer::Token], at: usize) -> bool {
    use TokenKind::*;
    let prefix = &tokens[..at];
    if let Some(function) = prefix.iter().rposition(|t| t.kind == Fn) {
        if function > 0 && matches!(&prefix[function - 1].kind, Ident(name) if name == "lemma") {
            return true;
        }
    }
    prefix
        .iter()
        .rev()
        .take_while(|t| !matches!(t.kind, LBrace | RBrace | Semi | Fn))
        .any(|t| match &t.kind {
            Req | Ens | Inv | Dec => true,
            Ident(name) => matches!(name.as_str(), "forall" | "exists" | "ghost" | "assert"),
            _ => false,
        })
}

fn insert(text: &str, problem: &Problem, edit: &EditCandidate) -> Option<String> {
    let at = edit.start_byte;
    let before = Scan::new(text).ok()?;
    let pos = before.spans.partition_point(|range| range.start < at);
    if pos == 0 || before.spans[pos - 1].end > at {
        return None;
    }
    let addition = tokenize(&edit.replacement).ok()?;
    let added: Vec<_> = addition.iter().map(|t| &t.kind).collect();
    use TokenKind::*;
    match (problem.code.as_str(), added.as_slice()) {
        ("E_PARSE" | "E_PARSE_ERROR", [RParen | RBrace | RBracket, Eof])
            if matches!(edit.replacement.as_str(), ")" | "}" | "]")
                && before.spans[pos - 1].end == at
                && !proof_position(&before.tokens, pos) => {}
        ("E_LOOP_NON_TOTAL", [Dec, Ident(name), Eof])
            if edit.replacement == format!("dec {name} ")
                && text.get(at..)?.starts_with('{')
                && !matches!(
                    name.as_str(),
                    "diverge"
                        | "raw_mem"
                        | "ffi"
                        | "trap"
                        | "inout"
                        | "budget"
                        | "ghost"
                        | "lemma"
                        | "assert"
                        | "forall"
                        | "exists"
                )
                && before.tokens[..pos].iter().any(|t| {
                    t.kind == While && (t.span.line, t.span.col) == (problem.line, problem.col)
                }) => {}
        _ => return None,
    }
    let mut result = text.to_owned();
    result.insert_str(at, &edit.replacement);
    let after = Scan::new(&result).ok()?;
    let original = before.tokens.iter().map(|t| &t.kind);
    let expected = original
        .clone()
        .take(pos)
        .chain(added[..added.len() - 1].iter().copied())
        .chain(original.skip(pos));
    if !expected.eq(after.tokens.iter().map(|t| &t.kind))
        || !before
            .comments
            .iter()
            .map(|s| &text[s.clone()])
            .eq(after.comments.iter().map(|s| &result[s.clone()]))
    {
        return None;
    }
    Some(result)
}
