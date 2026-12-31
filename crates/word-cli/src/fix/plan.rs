use std::collections::{BTreeSet, HashMap};
use word_ast::{Applicability, EditCandidate, SourceSnapshot, Span};
use word_hash::sha256_hex;
use word_hir::{HirExprKind, HirNodeIndex, HirTy};
use word_parse::lexer::{tokenize, Token, TokenKind};

use super::replay::{Problem, Review};
use crate::scan::Scan;

pub(super) const LIMIT: usize = 8;

pub(crate) fn syntax_edits(file: &str, text: &str) -> Vec<EditCandidate> {
    use TokenKind::*;
    let Ok((mut tokens, mut ranges)) = word_parse::lexer::tokenize_with_ranges(text, 0) else {
        return Vec::new();
    };
    let snapshot = SourceSnapshot::new(0, text);
    let hash = sha256_hex(text.as_bytes());
    let mut edits = Vec::new();
    while let Err(message) = word_parse::Parser::new(tokens.clone()).parse_program_syntax() {
        let (Some(line), Some(col)) = crate::json::extract_line_col(&message) else {
            break;
        };
        let Some(i) = tokens
            .iter()
            .position(|t| (t.span.line, t.span.col) == (line, col))
        else {
            break;
        };
        let mut range = ranges[i];
        let replacement = match &tokens[i].kind {
            Ident(name)
                if name == "return" && message.contains("use `ret` instead of `return`") =>
            {
                tokens[i].kind = Ret;
                "ret"
            }
            Ident(name)
                if name == "mut"
                    && i > 0
                    && tokens[i - 1].kind == Let
                    && message.contains("bindings are reassignable by default") =>
            {
                let next = ranges[i + 1].start;
                if text[range.end..next]
                    .bytes()
                    .all(|b| matches!(b, b' ' | b'\t'))
                {
                    range.end = next;
                }
                tokens.remove(i);
                ranges.remove(i);
                ""
            }
            _ => break,
        };
        let Some(edit) = EditCandidate::new(
            &snapshot,
            file,
            &hash,
            range,
            replacement,
            Applicability::Certain,
        ) else {
            break;
        };
        edits.push(edit);
    }
    edits
}

fn captures(literal: &str) -> Option<Vec<&str>> {
    let mut names = Vec::new();
    let mut rest = literal.strip_prefix('"')?.strip_suffix('"')?;
    while let Some(i) = rest.find(['{', '}']) {
        rest = &rest[i..];
        if rest.starts_with("{{") || rest.starts_with("}}") || rest.starts_with("{}") {
            rest = &rest[2..];
            continue;
        }
        let (name, tail) = rest.strip_prefix('{')?.split_once('}')?;
        if !matches!(tokenize(name).ok()?.as_slice(), [Token {kind: TokenKind::Ident(id), ..}, Token {kind: TokenKind::Eof, ..}] if id == name)
        {
            return None;
        }
        names.push(name);
        rest = tail;
    }
    Some(names)
}

fn call_types(text: &str, scan: &Scan) -> Option<HashMap<Span, Vec<HirTy>>> {
    use TokenKind::*;
    let mut tokens = Vec::new();
    for (i, token) in scan.tokens.iter().enumerate() {
        if token.kind == Bang
            && i > 0
            && matches!(&scan.tokens[i - 1].kind, Ident(name) if name == "println")
            && scan.tokens[i + 1].kind == LParen
        {
            continue;
        }
        if matches!(token.kind, Str(_))
            && i >= 3
            && scan.tokens[i - 1].kind == LParen
            && scan.tokens[i - 2].kind == Bang
            && matches!(&scan.tokens[i-3].kind, Ident(name) if name == "println")
        {
            for name in captures(&text[scan.spans[i].clone()])? {
                for kind in [Ident(name.into()), Comma] {
                    tokens.push(Token {
                        kind,
                        span: token.span,
                    });
                }
            }
        }
        tokens.push(token.clone());
    }
    let program = word_parse::Parser::new(tokens)
        .parse_program_syntax()
        .ok()?;
    let hir = word_hir::build_hir(&program);
    let functions = program
        .functions
        .iter()
        .zip(&hir.fns)
        .map(|(f, h)| HirNodeIndex::for_fn(f, h));
    let drops = program
        .drops
        .iter()
        .zip(&hir.drops)
        .map(|(d, h)| HirNodeIndex::for_drop(d, h));
    let mut types = HashMap::new();
    for index in functions.chain(drops).flatten() {
        for (expr, typed) in index.expressions() {
            match &typed.kind {
                HirExprKind::Call { args, .. } if matches!(&expr.kind, word_ast::ExprKind::Call { callee, .. } if callee == "println") =>
                {
                    types.insert(expr.span, args.iter().map(|arg| arg.ty.clone()).collect());
                }
                HirExprKind::MethodCall { args, method, .. } if method == "push" => {
                    if let word_ast::ExprKind::MethodCall { receiver, .. } = &expr.kind {
                        types.insert(
                            receiver.span,
                            args.iter().map(|arg| arg.ty.clone()).collect(),
                        );
                    }
                }
                _ => (),
            }
        }
    }
    Some(types)
}

fn print_value(arg: &str, ty: &HirTy) -> Option<String> {
    match ty {
        HirTy::Bool if matches!(arg, "true" | "false") => Some(format!(r#""{arg}""#)),
        HirTy::Bool => Some(format!(r#"if {arg} {{ "true" }} else {{ "false" }}"#)),
        HirTy::Unknown(_) | HirTy::TypeParam(_) => None,
        _ => Some(arg.to_owned()),
    }
}

fn println_call(
    text: &str,
    scan: &Scan,
    open: usize,
    collections: bool,
    types: Option<&[HirTy]>,
) -> Option<(usize, String)> {
    use TokenKind::*;
    let mut args = Vec::new();
    let mut start = open + 1;
    let mut depth = 0usize;
    let mut end = start;
    loop {
        match scan.tokens.get(end)?.kind {
            RParen | Comma if depth == 0 => {
                if start < end {
                    args.push(&text[scan.spans[start].start..scan.spans[end - 1].end]);
                } else if scan.tokens[end].kind == Comma {
                    return None;
                }
                if scan.tokens[end].kind == RParen {
                    break;
                }
                start = end + 1;
            }
            LParen | LBracket => depth += 1,
            RParen | RBracket => depth = depth.checked_sub(1)?,
            LBrace | RBrace | Semi | Eof => return None,
            _ => (),
        }
        end += 1;
    }
    let Some((&literal, values)) = args.split_first() else {
        return Some((end, "io.println()".into()));
    };
    if !matches!(scan.tokens[open + 1].kind, Str(_)) {
        if !values.is_empty() {
            return None;
        }
        let value = match types.and_then(|args| args.first()) {
            Some(HirTy::Bool) => print_value(literal, &HirTy::Bool)?,
            _ if matches!(literal, "true" | "false") => format!(r#""{literal}""#),
            _ => literal.to_owned(),
        };
        return Some((end, format!("io.println({value})")));
    }
    if scan.spans[open + 1].len() != literal.len() {
        return None;
    }
    let mut chars = literal
        .strip_prefix('"')?
        .strip_suffix('"')?
        .chars()
        .peekable();
    let names = captures(literal)?;
    let formatted = collections && (!values.is_empty() || !names.is_empty());
    let mut named = names.iter().enumerate();
    let mut parts = String::new();
    let mut outputs = Vec::new();
    let mut captures = values.iter().enumerate();
    while let Some(c) = chars.next() {
        match c {
            '{' | '}' if chars.next_if_eq(&c).is_some() => {
                parts.push(c);
                if formatted {
                    parts.push(c);
                }
            }
            '{' => {
                let (index, arg) = if chars.next_if_eq(&'}').is_some() {
                    let (index, &arg) = captures.next()?;
                    (names.len() + 1 + index, arg)
                } else {
                    let (index, &name) = named.next()?;
                    for _ in 0..=name.chars().count() {
                        chars.next()?;
                    }
                    (index, name)
                };
                if arg.contains(['\r', '\n']) {
                    return None;
                }
                word_parse::Parser::new(tokenize(arg).ok()?)
                    .parse_complete_expr()
                    .ok()?;
                if formatted {
                    parts.push('{');
                    for ch in arg.chars() {
                        if matches!(ch, '"' | '\\') {
                            parts.push('\\');
                        }
                        parts.push(ch);
                    }
                    parts.push('}');
                } else {
                    if !parts.is_empty() {
                        outputs.push(format!(r#""{parts}""#));
                        parts.clear();
                    }
                    outputs.push(print_value(arg, types?.get(index)?)?);
                }
            }
            '}' => return None,
            _ => parts.push(c),
        }
    }
    if captures.next().is_some() {
        return None;
    }
    if formatted {
        return Some((end, format!(r#"io.println(f"{parts}")"#)));
    }
    if !parts.is_empty() || outputs.is_empty() {
        outputs.push(format!(r#""{parts}""#));
    }
    let last = outputs.pop()?;
    let mut calls = String::new();
    for value in outputs {
        calls.push_str(&format!("io.print({value}); "));
    }
    calls.push_str(&format!("io.println({last})"));
    Some((end, calls))
}

fn typed_vec(scan: &Scan, at: usize) -> bool {
    use TokenKind::*;
    let prefix = &scan.tokens[..at];
    let Some(last) = prefix.last() else {
        return false;
    };
    let annotation = match last.kind {
        Eq => {
            let Some(binding) = prefix
                .iter()
                .rposition(|t| matches!(t.kind, Let | Semi | LBrace | RBrace))
            else {
                return false;
            };
            if prefix[binding].kind != Let
                || !matches!(prefix.get(binding + 1).map(|t| &t.kind), Some(Ident(_)))
                || !prefix.get(binding + 2).is_some_and(|t| t.kind == Colon)
            {
                return false;
            }
            binding + 3
        }
        Ret => {
            let Some(function) = prefix.iter().rposition(|t| t.kind == Fn) else {
                return false;
            };
            let Some(arrow) = prefix[function..].iter().position(|t| t.kind == Arrow) else {
                return false;
            };
            function + arrow + 1
        }
        _ => return false,
    };
    matches!(prefix.get(annotation).map(|t| &t.kind), Some(Ident(name)) if name == "Vec")
        && prefix.get(annotation + 1).is_some_and(|t| t.kind == Lt)
        && (last.kind == Ret || matches!(prefix[at - 2].kind, Gt | Shr))
}

fn pushed_type(scan: &Scan, at: usize, types: &HashMap<Span, Vec<HirTy>>) -> Option<String> {
    use TokenKind::*;
    let tokens = &scan.tokens;
    let [binding, variable, equals] = tokens.get(at.checked_sub(3)?..at)? else {
        return None;
    };
    let Ident(name) = &variable.kind else {
        return None;
    };
    if binding.kind != Let || equals.kind != Eq {
        return None;
    }
    let first = tokens[at + 5..]
        .iter()
        .take_while(|t| !matches!(t.kind, LBrace | RBrace | Fn))
        .find(|t| matches!(&t.kind, Ident(id) if id == name))?;
    let [ty] = types.get(&first.span)?.as_slice() else {
        return None;
    };
    if !ty.is_scalar() && !matches!(ty, HirTy::F32 | HirTy::F64) {
        return None;
    }
    Some(ty.to_ast(&Default::default()).display())
}

pub(crate) fn call_edits(
    file: &str,
    text: &str,
    scan: &Scan,
    macros: bool,
) -> Option<Vec<EditCandidate>> {
    use TokenKind::*;
    let mut edits = Vec::new();
    let snapshot = SourceSnapshot::new(0, text);
    let hash = sha256_hex(text.as_bytes());
    let tokens = &scan.tokens;
    let collections = tokens.windows(2).any(|pair| {
        pair[0].kind == Use && matches!(&pair[1].kind, Ident(name) if name == "std_collections")
    });
    let types = std::cell::OnceCell::new();
    let types = || types.get_or_init(|| call_types(text, scan)).as_ref();
    let mut limit = tokens.len();
    for i in (0..tokens.len()).rev() {
        if i > 0 && matches!(tokens[i - 1].kind, Dot | ColonColon | Fn) {
            continue;
        }
        let Ident(name) = &tokens[i].kind else {
            continue;
        };
        let (last, replacement) = match name.as_str() {
            "println" if macros && tokens[i + 1].kind == Bang && tokens[i + 2].kind == LParen => {
                let args = types().and_then(|t| t.get(&tokens[i].span));
                println_call(text, scan, i + 2, collections, args.map(Vec::as_slice))?
            }
            "Vec" | "String"
                if collections
                    && tokens[i + 1].kind == ColonColon
                    && tokens[i + 2].kind == New
                    && tokens[i + 3].kind == LParen
                    && tokens[i + 4].kind == RParen =>
            {
                let constructor = if name == "String" {
                    "string_new".to_string()
                } else if typed_vec(scan, i) {
                    "vec_new".to_string()
                } else {
                    let ty = pushed_type(scan, i, types()?)?;
                    format!("vec_new::<{ty}>")
                };
                (i + 2, constructor)
            }
            _ => continue,
        };
        let range = scan.spans[i].start..scan.spans[last].end;
        if last >= limit || scan.comments.iter().any(|c| range.contains(&c.start)) {
            return None;
        }
        edits.push(EditCandidate::new(
            &snapshot,
            file,
            &hash,
            word_ast::ByteRange {
                file_id: 0,
                start: range.start,
                end: range.end,
            },
            replacement,
            Applicability::Certain,
        )?);
        limit = i;
    }
    edits.reverse();
    (!edits.is_empty()).then_some(edits)
}

pub struct Insertion {
    pub file: String,
    pub line: usize,
    pub col: usize,
    pub width: usize,
}

pub struct Proposal {
    pub text: String,
    pub insertions: Vec<Insertion>,
    pub keyword_repair: bool,
}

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

    pub fn proposals(
        &mut self,
        text: &str,
        review: &Review,
        matches: impl Fn(&str) -> bool,
    ) -> Vec<Proposal> {
        let Ok(scan) = Scan::new(text) else {
            return Vec::new();
        };
        if let Some(out) = review
            .problems
            .iter()
            .filter(|p| matches(&p.file))
            .find_map(|p| call_edits(&p.file, text, &scan, p.message.contains("Rust macros")))
            .map(|edits| {
                let mut out = text.to_owned();
                for edit in edits.into_iter().rev() {
                    out.replace_range(edit.start_byte..edit.end_byte, &edit.replacement);
                }
                out
            })
            .filter(|out| self.visit(out))
        {
            return vec![Proposal {
                text: out,
                insertions: Vec::new(),
                keyword_repair: true,
            }];
        }
        if !review.parsed() || review.has_certain_edits() {
            return self
                .apply(text, &review.problems, matches)
                .into_iter()
                .collect();
        }
        super::candidates::clauses(&scan, &review.problems, matches)
            .into_iter()
            .take(self.remaining)
            .filter_map(|(pos, clause)| {
                let at = scan.spans[pos].start;
                let gap = if text[..at].ends_with(char::is_whitespace) {
                    ""
                } else {
                    " "
                };
                let replacement = format!("{gap}{clause} ");
                let addition = tokenize(&replacement).ok()?;
                let added: Vec<_> = addition.iter().map(|t| &t.kind).collect();
                let out = splice(text, &scan, pos, at, &replacement, &added)?;
                self.visit(&out).then(|| {
                    self.remaining -= 1;
                    Proposal {
                        text: out,
                        insertions: Vec::new(),
                        keyword_repair: false,
                    }
                })
            })
            .collect()
    }

    pub fn apply(
        &mut self,
        text: &str,
        problems: &[Problem],
        matches: impl Fn(&str) -> bool,
    ) -> Option<Proposal> {
        if let [problem] = problems {
            if matches!(problem.code.as_str(), "E_PARSE" | "E_PARSE_ERROR")
                && matches(&problem.file)
                && problem.edits.iter().any(|e| e.start_byte != e.end_byte)
                && problem.edits == syntax_edits(&problem.file, text)
            {
                let mut out = text.to_owned();
                for edit in problem.edits.iter().rev() {
                    out.replace_range(edit.start_byte..edit.end_byte, &edit.replacement);
                }
                return self.visit(&out).then_some(Proposal {
                    text: out,
                    insertions: Vec::new(),
                    keyword_repair: true,
                });
            }
        }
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
        selected.sort_by_key(|(_, e)| (e.start_byte, &e.replacement));
        selected.dedup_by(|(a, x), (b, y)| {
            *x == *y
                && (effect_code(&a.code) && effect_code(&b.code) && a.function == b.function
                    || invariant_code(&a.code) && invariant_code(&b.code))
        });
        self.remaining = self.remaining.checked_sub(selected.len())?;
        let mut out = text.to_string();
        let mut insertions = Vec::new();
        for group in selected
            .chunk_by(|(_, a), (_, b)| a.start_byte == b.start_byte)
            .rev()
        {
            let (next, insertion) = insert(&out, group)?;
            insertions.push(insertion);
            out = next;
        }
        self.visit(&out).then_some(Proposal {
            text: out,
            insertions,
            keyword_repair: false,
        })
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

pub(super) fn effect_code(code: &str) -> bool {
    matches!(
        code,
        "E_EFFECT_DENIED" | "E_CAPABILITY_MISSING" | "E_EFFECT_MISSING"
    )
}

pub(crate) fn missing_effect_edit(
    d: &word_verify::Diagnostic,
    program: &word_ast::Program,
    sources: &word_ast::SourceMap,
) -> Option<EditCandidate> {
    use TokenKind::*;
    if !effect_code(d.code) || !d.edits.is_empty() {
        return None;
    }
    let contract = d.violated_contract.as_deref()?;
    let effect = contract.strip_prefix("eff { ")?.strip_suffix(" }")?;
    if !safe_effect(effect) {
        return None;
    }
    let f = program.functions.iter().find(|f| {
        f.name == d.function
            && f.span.file_id == d.span.file_id
            && !f.is_proof()
            && f.mono_origin.is_none()
            && !f.is_extern_c
    })?;
    let snapshot = sources.snapshot(f.span.file_id)?;
    let text = snapshot.text();
    let scan = Scan::new(text).ok()?;
    let pos = |span: word_ast::Span| {
        scan.tokens
            .iter()
            .position(|t| (t.span.line, t.span.col) == (span.line, span.col))
    };
    let start = pos(f.span)?;
    let name = crate::ws::demangle_local(&word_pkg::normalize_crate_ident(&f.crate_name), &f.name);
    let name = f.method_name.as_deref().unwrap_or(name);
    if scan.tokens[start].kind != Fn
        || !matches!(&scan.tokens.get(start+1)?.kind, Ident(s) if s == name)
    {
        return None;
    }
    let first = pos(f.body.first()?.span)?;
    let body = first.checked_sub(1)?;
    if body <= start || scan.tokens[body].kind != LBrace {
        return None;
    }
    let (at, replacement) =
        if let Some(offset) = scan.tokens[start..body].iter().rposition(|t| t.kind == Eff) {
            let open = start + offset + 1;
            if scan.tokens[open].kind != LBrace {
                return None;
            }
            let close = open
                + 1
                + scan.tokens[open + 1..body]
                    .iter()
                    .position(|t| t.kind == RBrace)?;
            if !(open + 1..close)
                .filter(|&i| scan.tokens[i].kind != Comma)
                .map(|i| &text[scan.spans[i].clone()])
                .eq(f.effects.iter().map(String::as_str))
            {
                return None;
            }
            if close == open + 1 {
                (scan.spans[open].end, effect.to_owned())
            } else {
                let last = close - 1 - usize::from(scan.tokens[close - 1].kind == Comma);
                (scan.spans[last].end, format!(", {effect}"))
            }
        } else {
            if !f.effects.is_empty() {
                return None;
            }
            let at = scan.spans[body].start;
            let gap = if text[..at].ends_with(char::is_whitespace) {
                ""
            } else {
                " "
            };
            (at, format!("{gap}{contract} "))
        };
    EditCandidate::new(
        snapshot,
        &d.file,
        &sha256_hex(text.as_bytes()),
        word_ast::ByteRange {
            file_id: f.span.file_id,
            start: at,
            end: at,
        },
        replacement,
        Applicability::Certain,
    )
}

pub(super) fn safe_effect(name: &str) -> bool {
    matches!(name, "mem" | "io")
}

pub(super) fn effect(edit: &EditCandidate) -> Option<&str> {
    let text = edit.replacement.trim_start();
    let name = text
        .strip_prefix("eff { ")
        .and_then(|s| s.strip_suffix(" } "))
        .or_else(|| text.strip_prefix(", "))
        .unwrap_or(text);
    safe_effect(name).then_some(name)
}

fn invariant_code(code: &str) -> bool {
    matches!(
        code,
        "E_BOUNDS_UNPROVEN" | "E_INT_OVERFLOW" | "E_POSTCOND_FAIL"
    )
}

fn is_blocked_measure_ident(name: &str) -> bool {
    matches!(
        name,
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
}

fn insert(text: &str, group: &[(&Problem, &EditCandidate)]) -> Option<(String, Insertion)> {
    let (problem, edit) = group[0];
    let at = edit.start_byte;
    let before = Scan::new(text).ok()?;
    let pos = before.spans.partition_point(|range| range.start < at);
    if pos == 0 || before.spans[pos - 1].end > at {
        return None;
    }
    let replacement = if group.len() == 1 {
        edit.replacement.clone()
    } else {
        let mut effects = Vec::new();
        for (p, e) in group {
            if !effect_code(&p.code) || p.function != problem.function {
                return None;
            }
            effects.push(effect(e)?);
        }
        edit.replacement
            .replacen(effects[0], &effects.join(", "), 1)
    };
    let addition = tokenize(&replacement).ok()?;
    let added: Vec<_> = addition.iter().map(|t| &t.kind).collect();
    use TokenKind::*;
    match (problem.code.as_str(), added.as_slice()) {
        ("E_PARSE" | "E_PARSE_ERROR", [RParen | RBrace | RBracket, Eof])
            if matches!(edit.replacement.as_str(), ")" | "}" | "]")
                && before.spans[pos - 1].end == at
                && !proof_position(&before.tokens, pos) => {}
        (code, [Eff, LBrace, .., RBrace, Eof])
            if effect_code(code) && effect(edit).is_some() && before.tokens[pos].kind == LBrace => {
        }
        (code, [Comma | Ident(_), .., Eof])
            if effect_code(code)
                && effect(edit).is_some()
                && matches!(before.tokens[pos].kind, RBrace | Comma)
                && before.tokens[..pos]
                    .iter()
                    .rev()
                    .take_while(|t| !matches!(t.kind, Fn | RBrace | Semi))
                    .any(|t| t.kind == Eff) => {}
        (code, [Inv, rest @ .., Eof])
            if invariant_code(code)
                && !rest.is_empty()
                && rest.iter().all(|tok| match tok {
                    Ident(name) => !is_blocked_measure_ident(name),
                    Int(_) | Le | Lt | Ge | Gt | EqEq | AndAnd | Plus | Minus | Star | LParen
                    | RParen => true,
                    _ => false,
                })
                && text.get(at..)?.starts_with('{')
                && before.tokens[..pos]
                    .iter()
                    .rev()
                    .take_while(|t| !matches!(t.kind, LBrace | RBrace | Semi | Fn))
                    .any(|t| matches!(t.kind, While | For)) => {}
        ("E_RECURSION_NON_TOTAL", [Dec, Ident(name), Eof])
            if edit.replacement.trim_start() == format!("dec {name} ")
                && text.get(at..)?.starts_with('{')
                && !is_blocked_measure_ident(name)
                && before.tokens[..pos].iter().any(|t| {
                    t.kind == Fn && (t.span.line, t.span.col) == (problem.line, problem.col)
                }) => {}
        ("E_LOOP_NON_TOTAL", [Dec, Ident(name), Eof])
            if edit.replacement.trim_start() == format!("dec {name} ")
                && text.get(at..)?.starts_with('{')
                && !is_blocked_measure_ident(name)
                && before.tokens[..pos].iter().any(|t| {
                    t.kind == While && (t.span.line, t.span.col) == (problem.line, problem.col)
                }) => {}
        ("E_LOOP_NON_TOTAL", [Dec, Ident(bound), Minus, Ident(counter), Eof])
            if bound != counter
                && edit.replacement.trim_start() == format!("dec {bound} - {counter} ")
                && text.get(at..)?.starts_with('{')
                && !is_blocked_measure_ident(bound)
                && !is_blocked_measure_ident(counter)
                && before.tokens[..pos].iter().any(|t| {
                    t.kind == While && (t.span.line, t.span.col) == (problem.line, problem.col)
                }) => {}
        _ => return None,
    }
    if replacement.contains('\n') {
        return None;
    }
    let insertion = Insertion {
        file: edit.file.clone(),
        line: edit.start_line,
        col: edit.start_col,
        width: replacement.chars().count(),
    };
    Some((
        splice(text, &before, pos, at, &replacement, &added)?,
        insertion,
    ))
}

fn splice(
    text: &str,
    before: &Scan,
    pos: usize,
    at: usize,
    replacement: &str,
    added: &[&TokenKind],
) -> Option<String> {
    let mut result = text.to_owned();
    result.insert_str(at, replacement);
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
