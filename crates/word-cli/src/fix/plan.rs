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
    let certain = |range, replacement: &str| {
        EditCandidate::new(
            &snapshot,
            file,
            &hash,
            range,
            replacement,
            Applicability::Certain,
        )
    };
    for i in (1..tokens.len().saturating_sub(1)).rev() {
        let field = tokens[i].kind == Pub
            && matches!(tokens[i - 1].kind, LBrace | Comma)
            && matches!(tokens[i + 1].kind, Ident(_))
            && tokens[i + 2].kind == Colon
            && tokens[..i]
                .iter()
                .rev()
                .find(|t| matches!(t.kind, Struct | Fn | Enum | RBrace | Semi))
                .is_some_and(|t| t.kind == Struct);
        if field
            || tokens[i - 1].kind == Let
                && matches!(&tokens[i].kind, Ident(name) if name == "mut")
                && matches!(tokens[i + 1].kind, Ident(_) | LParen)
        {
            let mut range = ranges.remove(i);
            tokens.remove(i);
            let next = ranges[i].start;
            if text[range.end..next]
                .bytes()
                .all(|b| matches!(b, b' ' | b'\t'))
            {
                range.end = next;
            }
            edits.extend(certain(range, ""));
        }
    }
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
        match &tokens[i].kind {
            Ident(name)
                if name == "return" && message.contains("use `ret` instead of `return`") =>
            {
                tokens[i].kind = Ret;
                edits.extend(certain(ranges[i], "ret"));
            }
            Amp if message.contains("read-only borrow") => {
                let Some((start, end, replacement)) = borrow_type(text, &tokens, &ranges, i) else {
                    break;
                };
                let range = word_ast::ByteRange {
                    end: ranges[end].end,
                    ..ranges[start]
                };
                edits.extend(certain(range, &replacement));
                break;
            }
            _ => break,
        }
    }
    edits.sort_by_key(|edit| edit.start_byte);
    edits
}

fn borrow_type(
    text: &str,
    tokens: &[Token],
    ranges: &[word_ast::ByteRange],
    amp: usize,
) -> Option<(usize, usize, String)> {
    use TokenKind::*;
    if tokens.get(amp + 1)?.kind != LBracket {
        if amp < 3
            || tokens[amp - 1].kind != Colon
            || !matches!(tokens[amp - 2].kind, Ident(_))
            || matches!(&tokens[amp + 1].kind, Ident(name) if name == "mut")
        {
            return None;
        }
        let start = match tokens[amp - 3].kind {
            LParen | Comma
                if tokens[..amp - 2]
                    .iter()
                    .rev()
                    .find(|t| matches!(t.kind, LBrace | LParen | RBrace))?
                    .kind
                    == LParen =>
            {
                amp - 2
            }
            View => amp,
            _ => return None,
        };
        let prefix = &text[ranges[start].start..ranges[amp].start];
        return Some((
            start,
            amp,
            if start == amp {
                String::new()
            } else {
                format!("view {prefix}")
            },
        ));
    }
    let mut depth = 0usize;
    let end = (amp + 2..tokens.len()).find(|&i| {
        match tokens[i].kind {
            LBracket => depth += 1,
            RBracket if depth == 0 => return true,
            RBracket => depth -= 1,
            _ => (),
        }
        false
    })?;
    let element = text[ranges[amp + 1].end..ranges[end].start].trim();
    let ty = format!("Slice<{element}>");
    word_parse::Parser::new(tokenize(&format!("fn f(view x: {ty}) {{}}")).ok()?)
        .parse_program_syntax()
        .ok()?;
    let start = match tokens[amp.checked_sub(1)?].kind {
        Arrow => amp,
        Colon if amp >= 3 && matches!(tokens[amp - 2].kind, Ident(_)) => {
            match tokens[amp - 3].kind {
                Let | LParen => amp - 2,
                Comma => {
                    let delimiter = tokens[..amp - 3]
                        .iter()
                        .rev()
                        .find(|t| matches!(t.kind, LParen | LBrace))?;
                    if delimiter.kind == LParen {
                        amp - 2
                    } else {
                        amp
                    }
                }
                LBrace => amp,
                View => return Some((amp, end, ty)),
                _ => return None,
            }
        }
        _ => return None,
    };
    if text[ranges[start].start..ranges[end].end].contains("//") {
        return None;
    }
    let prefix = &text[ranges[start].start..ranges[amp].start];
    Some((start, end, format!("view {prefix}{ty}")))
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
        word_parse::Parser::new(tokenize(name).ok()?)
            .parse_complete_expr()
            .ok()?;
        names.push(name);
        rest = tail;
    }
    Some(names)
}

fn vec_macro(tokens: &[Token]) -> bool {
    use TokenKind::*;
    matches!(tokens, [Token { kind: Ident(name), .. }, Token { kind: Bang, .. }, Token { kind: LBracket, .. }, ..] if name == "vec")
}

fn vec_binding(text: &str, scan: &Scan, at: usize) -> Option<(usize, usize, String)> {
    use TokenKind::*;
    let tokens = &scan.tokens;
    let binding = tokens[..at]
        .iter()
        .rposition(|t| matches!(t.kind, Let | Semi | LBrace | RBrace))?;
    let Ident(name) = &tokens[binding + 1].kind else {
        return None;
    };
    if tokens[binding].kind != Let || tokens[at - 1].kind != Eq {
        return None;
    }
    let typed = typed_vec(scan, at);
    if !typed && binding + 3 != at {
        return None;
    }
    let mut args = Vec::new();
    let mut depth = 0usize;
    let mut start = at + 3;
    let mut end = start;
    loop {
        match &tokens.get(end)?.kind {
            Comma | RBracket if depth == 0 => {
                if start < end {
                    let value = &text[scan.spans[start].start..scan.spans[end - 1].end];
                    word_parse::Parser::new(tokenize(value).ok()?)
                        .parse_complete_expr()
                        .ok()?;
                    args.push((start, end, value));
                } else if tokens[end].kind == Comma {
                    return None;
                }
                if tokens[end].kind == RBracket {
                    break;
                }
                start = end + 1;
            }
            LParen | LBracket | LBrace => depth += 1,
            RParen | RBracket | RBrace => depth = depth.checked_sub(1)?,
            Ident(id) if id == name => return None,
            Semi | Eof => return None,
            _ => (),
        }
        end += 1;
    }
    if tokens.get(end + 1)?.kind != Semi || args.is_empty() {
        return None;
    }
    let literal = |start: usize, end: usize| match (&tokens[start].kind, end - start) {
        (Int(_), 1) => Some("i64"),
        (Minus, 2) if matches!(tokens[start + 1].kind, Int(_) | IntMinMag) => Some("i64"),
        (True | False, 1) => Some("bool"),
        (Str(_), 1) => Some("String"),
        _ => None,
    };
    let (first, mut replacement, string) = if typed {
        (
            at,
            String::from("vec_new()"),
            matches!(&tokens[binding+5].kind, Ident(id) if id == "String"),
        )
    } else {
        let ty = args
            .iter()
            .find_map(|&(start, end, _)| literal(start, end))?;
        (
            binding + 1,
            format!("{name}: Vec<{ty}> = vec_new()"),
            ty == "String",
        )
    };
    let line = text[..scan.spans[binding].start].rsplit('\n').next()?;
    let indent = &line[..line.len() - line.trim_start_matches([' ', '\t']).len()];
    let extra = if line == indent { "" } else { "    " };
    let newline = if text.contains("\r\n") { "\r\n" } else { "\n" };
    for (start, end, value) in args {
        let value = if string && literal(start, end) == Some("String") {
            format!("string_from_str(slice.from_str({value}))")
        } else {
            value.to_owned()
        };
        replacement.push_str(&format!(";{newline}{indent}{extra}{name}.push({value})"));
    }
    Some((first, end, replacement))
}

fn empty_vec(tokens: &[Token]) -> bool {
    vec_macro(tokens) && tokens.get(3).is_some_and(|t| t.kind == TokenKind::RBracket)
}

#[derive(Default)]
struct CallTypes {
    prints: HashMap<Span, Vec<HirTy>>,
    pushes: HashMap<Span, String>,
}

fn call_types(text: &str, scan: &Scan) -> Option<CallTypes> {
    use TokenKind::*;
    let mut formats = std::collections::HashSet::new();
    let mut tokens = Vec::new();
    let mut skip = 0;
    for (i, token) in scan.tokens.iter().enumerate() {
        if i < skip {
            continue;
        }
        if matches!(token.kind, Format(_)) {
            formats.insert(token.span);
        }
        if string_from(&scan.tokens[i..]) || vec_macro(&scan.tokens[i..]) {
            skip = if empty_vec(&scan.tokens[i..]) {
                i + 4
            } else {
                vec_binding(text, scan, i)?.1 + 1
            };
            tokens.extend([Ident("vec_new".into()), LParen, RParen].map(|kind| Token {
                kind,
                span: token.span,
            }));
            continue;
        }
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
                let mut capture = tokenize(name).ok()?;
                capture.pop();
                tokens.extend(capture);
                tokens.push(Token {
                    kind: Comma,
                    span: token.span,
                });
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
    let mut types = CallTypes::default();
    for index in functions.chain(drops).flatten() {
        for (expr, typed) in index.expressions() {
            match &typed.kind {
                HirExprKind::Call { args, .. } if matches!(&expr.kind, word_ast::ExprKind::Call { callee, .. } if callee == "println") =>
                {
                    types
                        .prints
                        .insert(expr.span, args.iter().map(|arg| arg.ty.clone()).collect());
                }
                HirExprKind::MethodCall { args, method, .. } if method == "push" => {
                    let word_ast::ExprKind::MethodCall {
                        receiver,
                        args: values,
                        ..
                    } = &expr.kind
                    else {
                        continue;
                    };
                    let ([value], [arg]) = (values.as_slice(), args.as_slice()) else {
                        continue;
                    };
                    let ty = match &value.kind {
                        word_ast::ExprKind::Call { callee, .. }
                            if matches!(
                                callee.strip_prefix("std_collections::").unwrap_or(callee),
                                "string_new"
                                    | "string_from_str"
                                    | "string_concat"
                                    | "string_concat_bytes"
                                    | "String::new"
                            ) && !program.functions.iter().any(|f| f.name == *callee) =>
                        {
                            "String".into()
                        }
                        word_ast::ExprKind::MatchExpr { .. } if formats.contains(&value.span) => {
                            "String".into()
                        }
                        _ if arg.ty.is_scalar() => arg.ty.to_ast(&hir.defs).display(),
                        _ => continue,
                    };
                    types.pushes.insert(receiver.span, ty);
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

fn pushed_type<'a>(scan: &Scan, at: usize, types: &'a CallTypes) -> Option<&'a str> {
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
    let first = tokens[at + 4..]
        .iter()
        .take_while(|t| !matches!(t.kind, LBrace | RBrace | Fn))
        .find(|t| matches!(&t.kind, Ident(id) if id == name))?;
    types.pushes.get(&first.span).map(String::as_str)
}

fn inserted(mut at: usize, rounds: &[Vec<Change>]) -> bool {
    for change in rounds.iter().rev().flatten() {
        if at >= change.start {
            if at < change.start + change.inserted {
                return true;
            }
            at = at - change.inserted + change.end - change.start;
        }
    }
    false
}

fn string_from(tokens: &[Token]) -> bool {
    use TokenKind::*;
    matches!(tokens, [Token {kind: Ident(name), ..}, Token {kind: ColonColon, ..}, Token {kind: Ident(method), ..}, Token {kind: LParen, ..}, Token {kind: Str(_), ..}, Token {kind: RParen, ..}, ..] if name == "String" && method == "from")
}

fn collection_call(name: &str) -> bool {
    matches!(
        name,
        "vec_new" | "map_new" | "string_new" | "string_from_str"
    )
}

fn synthetic_effects(
    file: &str,
    text: &str,
    changes: &[Vec<Change>],
    imported: bool,
) -> Option<Vec<EditCandidate>> {
    use TokenKind::*;
    let scan = Scan::new(text).ok()?;
    let mut parsed = scan.tokens.clone();
    for i in (1..parsed.len()).rev() {
        if parsed[i].kind == Bang && matches!(&parsed[i - 1].kind, Ident(name) if name == "println")
        {
            parsed.remove(i);
        }
    }
    let program = word_parse::Parser::new(parsed)
        .parse_program_syntax()
        .ok()?;
    let snapshot = SourceSnapshot::new(0, text);
    let mut edits = Vec::new();
    for f in &program.functions {
        if f.is_proof() || f.is_extern_c {
            continue;
        }
        let Some(open) = super::candidates::brace(&scan, &f.body) else {
            continue;
        };
        let mut depth = 0usize;
        let mut effects = BTreeSet::new();
        for i in open + 1..scan.tokens.len() {
            match &scan.tokens[i].kind {
                LBrace => depth += 1,
                RBrace if depth == 0 => break,
                RBrace => depth -= 1,
                Ident(name)
                    if name == "io"
                        && scan.tokens[i + 1].kind == Dot
                        && matches!(&scan.tokens[i + 2].kind, Ident(method) if matches!(method.as_str(), "print" | "println"))
                        && inserted(scan.spans[i].start, changes) =>
                {
                    effects.insert("io");
                }
                Ident(name)
                    if collection_call(name)
                        && !matches!(scan.tokens[i - 1].kind, Dot | ColonColon)
                        && matches!(scan.tokens[i + 1].kind, LParen | ColonColon)
                        && (imported || inserted(scan.spans[i].start, changes)) =>
                {
                    effects.insert("mem");
                }
                _ => (),
            }
        }
        effects.retain(|&e| !f.effects.iter().any(|existing| existing == e));
        if !effects.is_empty() {
            let added = effects.into_iter().collect::<Vec<_>>().join(", ");
            edits.extend(effect_edit(file, &snapshot, &scan, f, &added));
        }
    }
    edits.sort_by_key(|edit| edit.start_byte);
    Some(edits)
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
        let mut first = i;
        let (last, replacement) = match name.as_str() {
            "vec" if collections && vec_macro(&tokens[i..]) && !empty_vec(&tokens[i..]) => {
                let Some((begin, last, replacement)) = vec_binding(text, scan, i) else {
                    continue;
                };
                first = begin;
                (last, replacement)
            }
            "println" if macros && tokens[i + 1].kind == Bang && tokens[i + 2].kind == LParen => {
                let args = types().and_then(|t| t.prints.get(&tokens[i].span));
                let Some(call) =
                    println_call(text, scan, i + 2, collections, args.map(Vec::as_slice))
                else {
                    continue;
                };
                call
            }
            "String" if collections && string_from(&tokens[i..]) => {
                (i + 2, "string_from_str".into())
            }
            "vec" | "Vec" | "String" if collections => {
                let is_macro = empty_vec(&tokens[i..]);
                if !is_macro
                    && (name == "vec"
                        || tokens[i + 1].kind != ColonColon
                        || tokens[i + 2].kind != New
                        || tokens[i + 3].kind != LParen
                        || tokens[i + 4].kind != RParen)
                {
                    continue;
                }
                let mut constructor = if name == "String" {
                    "string_new".to_string()
                } else if typed_vec(scan, i) {
                    "vec_new".to_string()
                } else {
                    let Some(ty) = types().and_then(|types| pushed_type(scan, i, types)) else {
                        continue;
                    };
                    format!("vec_new::<{ty}>")
                };
                if is_macro {
                    constructor.push_str("()");
                    (i + 3, constructor)
                } else {
                    (i + 2, constructor)
                }
            }
            _ => continue,
        };
        let range = scan.spans[first].start..scan.spans[last].end;
        if last >= limit || scan.comments.iter().any(|c| range.contains(&c.start)) {
            continue;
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
        limit = first;
    }
    edits.sort_by_key(|e| e.start_byte);
    (!edits.is_empty()).then_some(edits)
}

fn missing_import(
    text: &str,
    scan: &Scan,
    problems: &[&Problem],
    root: &std::path::Path,
) -> Option<String> {
    use TokenKind::*;
    let mut needed = BTreeSet::new();
    for problem in problems {
        let msg = &problem.message;
        for prefix in [
            "unknown type '",
            "undefined function '",
            "unresolved function '",
            "unknown enum variant `",
        ] {
            let Some((_, rest)) = msg.split_once(prefix) else {
                continue;
            };
            let symbol = rest.split(['\'', '`', ':']).next()?;
            match symbol {
                "Option" | "Result" | "clamp_i64" | "min_i64" | "max_i64" | "cmp_i64" => {
                    needed.insert("std_core");
                }
                "Vec" | "HashMap" | "String" | "vec_new" | "map_new" | "string_new"
                | "string_from_str" => {
                    needed.insert("std_collections");
                }
                _ => {}
            }
        }
    }
    let unknown_receiver = problems
        .iter()
        .any(|p| p.message.contains("receiver of type `<unknown>`"));
    for (i, token) in scan.tokens.iter().enumerate() {
        if i > 0 && matches!(scan.tokens[i - 1].kind, Dot | ColonColon | Fn) {
            continue;
        }
        if string_from(&scan.tokens[i..])
            || vec_macro(&scan.tokens[i..])
            || matches!(&token.kind, Ident(name) if name == "Vec" || name == "String")
                && scan.tokens[i + 1].kind == ColonColon
                && scan.tokens[i + 2].kind == New
            || unknown_receiver && matches!(&token.kind, Ident(name) if collection_call(name))
        {
            needed.insert("std_collections");
        }
    }
    let newline = if text.contains("\r\n") { "\r\n" } else { "\n" };
    let mut imports = String::new();
    for module in needed {
        let present = scan.tokens.windows(4).any(|w| {
            w[0].kind == Use
                && matches!(&w[1].kind, Ident(name) if name == module)
                && w[2].kind == ColonColon
                && w[3].kind == Star
        });
        if !present
            && root
                .join("crates")
                .join(module.replace('_', "-"))
                .join("Word.toml")
                .is_file()
        {
            imports.push_str(&format!("use {module}::*;{newline}"));
        }
    }
    (!imports.is_empty()).then_some(imports)
}

pub struct Change {
    start: usize,
    end: usize,
    inserted: usize,
}

impl From<&EditCandidate> for Change {
    fn from(edit: &EditCandidate) -> Self {
        Self {
            start: edit.start_byte,
            end: edit.end_byte,
            inserted: edit.replacement.len(),
        }
    }
}

pub fn format_changes(before: &str, after: &str) -> Result<Vec<Change>, String> {
    let old = Scan::new(before)?;
    let new = Scan::new(after)?;
    let mut changes = Vec::new();
    let (mut start, mut from) = (0, 0);
    let spans = old
        .pieces()
        .into_iter()
        .zip(new.pieces())
        .map(|(left, right)| (left.span().clone(), right.span().clone()))
        .chain(std::iter::once((
            before.len()..before.len(),
            after.len()..after.len(),
        )));
    for (left, right) in spans {
        if before[start..left.start] != after[from..right.start] {
            changes.push(Change {
                start,
                end: left.start,
                inserted: right.start - from,
            });
        }
        start = left.end;
        from = right.end;
    }
    Ok(changes)
}

pub fn planned_edits(
    file: &str,
    original: &str,
    candidate: &str,
    rounds: &[Vec<Change>],
) -> Option<Vec<EditCandidate>> {
    let mut unchanged = vec![(0..original.len(), 0usize)];
    for change in rounds.iter().flat_map(|round| round.iter().rev()) {
        let mut next = Vec::new();
        for (range, at) in unchanged {
            let left = range.len().min(change.start.saturating_sub(at));
            if left > 0 {
                next.push((range.start..range.start + left, at));
            }
            let right = change.end.saturating_sub(at);
            if right < range.len() {
                let shifted = at + right - change.end + change.start + change.inserted;
                next.push((range.start + right..range.end, shifted));
            }
        }
        unchanged = next;
    }
    let snapshot = SourceSnapshot::new(0, original);
    let hash = sha256_hex(original.as_bytes());
    let mut edits = Vec::new();
    let (mut start, mut from) = (0, 0);
    unchanged.push((original.len()..original.len(), candidate.len()));
    for (range, at) in unchanged {
        if start != range.start || from != at {
            edits.push(EditCandidate::new(
                &snapshot,
                file,
                &hash,
                word_ast::ByteRange {
                    file_id: 0,
                    start,
                    end: range.start,
                },
                candidate.get(from..at)?,
                Applicability::Certain,
            )?);
        }
        start = range.end;
        from = at + range.len();
    }
    Some(edits)
}

#[derive(PartialEq, Eq)]
pub enum Repair {
    Import,
    ReturnKeyword,
    Syntax,
    Insertion,
}

pub struct Insertion {
    pub file: String,
    pub line: usize,
    pub col: usize,
    pub width: usize,
}

pub struct Proposal {
    pub changes: Vec<Vec<Change>>,
    pub text: String,
    pub insertions: Vec<Insertion>,
    pub repair: Repair,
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
        file: &str,
        snapshot: &super::snapshot::Snapshot,
    ) -> Vec<Proposal> {
        let Ok(scan) = Scan::new(text) else {
            return Vec::new();
        };
        let matches = |path: &str| snapshot.matches(path);
        let local: Vec<_> = review
            .problems
            .iter()
            .filter(|p| matches(&p.file) || p.file.is_empty() && p.code == "E_UNRESOLVED_SYMBOL")
            .collect();
        if !local.is_empty() {
            let mut out = text.to_owned();
            let mut changes = Vec::new();
            let mut repair = Repair::ReturnKeyword;
            let mut imported = false;
            if let Some(replacement) = snapshot
                .std_root
                .as_deref()
                .and_then(|root| missing_import(text, &scan, &local, root))
            {
                let start = text.len() - text.trim_start_matches('\u{feff}').len();
                out.insert_str(start, &replacement);
                changes.push(vec![Change {
                    start,
                    end: start,
                    inserted: replacement.len(),
                }]);
                imported = replacement.contains("use std_collections::*;");
                repair = Repair::Import;
            }
            for _ in 0..LIMIT {
                let mut edits = syntax_edits(file, &out);
                if edits.is_empty() {
                    let Some(calls) = Scan::new(&out)
                        .ok()
                        .and_then(|scan| call_edits(file, &out, &scan, true))
                    else {
                        break;
                    };
                    edits = calls;
                }
                if repair == Repair::ReturnKeyword
                    && edits.iter().any(|edit| edit.replacement != "ret")
                {
                    repair = Repair::Syntax;
                }
                for edit in edits.iter().rev() {
                    out.replace_range(edit.start_byte..edit.end_byte, &edit.replacement);
                }
                if !self.visit(&out) {
                    return Vec::new();
                }
                changes.push(edits.iter().map(Change::from).collect());
            }
            if !changes.is_empty() {
                if let Some(effects) =
                    synthetic_effects(file, &out, &changes, imported).filter(|e| !e.is_empty())
                {
                    for edit in effects.iter().rev() {
                        out.insert_str(edit.start_byte, &edit.replacement);
                    }
                    if !self.visit(&out) {
                        return Vec::new();
                    }
                    changes.push(effects.iter().map(Change::from).collect());
                }
                return vec![Proposal {
                    text: out,
                    changes,
                    insertions: Vec::new(),
                    repair,
                }];
            }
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
                        changes: vec![vec![Change {
                            start: at,
                            end: at,
                            inserted: replacement.len(),
                        }]],
                        text: out,
                        insertions: Vec::new(),
                        repair: Repair::Insertion,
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
                    changes: vec![problem.edits.iter().map(Change::from).collect()],
                    text: out,
                    insertions: Vec::new(),
                    repair: Repair::Syntax,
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
        let groups = selected.chunk_by(|(_, a), (_, b)| a.start_byte == b.start_byte);
        self.remaining = self.remaining.checked_sub(groups.clone().count())?;
        let mut out = text.to_string();
        let mut insertions = Vec::new();
        let mut changes = Vec::new();
        for group in groups.rev() {
            let (next, insertion) = insert(&out, group)?;
            let at = group[0].1.start_byte;
            changes.push(Change {
                start: at,
                end: at,
                inserted: next.len() - out.len(),
            });
            insertions.push(insertion);
            out = next;
        }
        changes.reverse();
        self.visit(&out).then_some(Proposal {
            changes: vec![changes],
            text: out,
            insertions,
            repair: Repair::Insertion,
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
    if !effect_code(d.code) || !d.edits.is_empty() {
        return None;
    }
    let contract = d.violated_contract.as_deref()?;
    let effect = contract.strip_prefix("eff { ")?.strip_suffix(" }")?;
    if !safe_effect(effect) && !matches!(effect, "fs" | "os" | "net") {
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
    effect_edit(&d.file, snapshot, &scan, f, effect)
}

fn effect_edit(
    file: &str,
    snapshot: &SourceSnapshot,
    scan: &Scan,
    f: &word_ast::FnDecl,
    effect: &str,
) -> Option<EditCandidate> {
    use TokenKind::*;
    let text = snapshot.text();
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
    let body = super::candidates::brace(scan, &f.body).or_else(|| {
        let syntax = word_parse::Parser::new(scan.tokens.clone())
            .parse_program_syntax()
            .ok()?;
        let written = syntax
            .functions
            .iter()
            .find(|decl| pos(decl.span) == Some(start) && decl.effects == f.effects)?;
        super::candidates::brace(scan, &written.body)
    })?;
    if body <= start {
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
            (at, format!("{gap}eff {{ {effect} }} "))
        };
    EditCandidate::new(
        snapshot,
        file,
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
        let mut effects = BTreeSet::new();
        for (p, e) in group {
            if !effect_code(&p.code) || p.function != problem.function {
                return None;
            }
            effects.insert(effect(e)?);
        }
        edit.replacement.replacen(
            effect(edit)?,
            &effects.into_iter().collect::<Vec<_>>().join(", "),
            1,
        )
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
