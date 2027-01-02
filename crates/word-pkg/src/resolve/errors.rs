use word_ast::ast::Span;
use word_ast::sourcemap::SourceMap;

use crate::{PkgError, PkgErrorCode};

pub(super) fn extract_line_col(msg: &str) -> Option<(usize, usize)> {
    let rest = msg.strip_prefix("line ")?;
    let (line_str, after_line) = rest.split_once(':')?;
    let (col_str, _) = after_line.split_once(':')?;
    let line = line_str.trim().parse::<usize>().ok()?;
    let col = col_str.trim().parse::<usize>().ok()?;
    Some((line, col))
}

pub(super) fn syntax_error(
    raw: &str,
    is_lexer: bool,
    crate_name: &str,
    file_path: &str,
) -> PkgError {
    let message = if is_lexer {
        format!("lexer error: {}", raw)
    } else {
        raw.to_string()
    };
    let hint = if is_lexer {
        if raw.contains("unterminated") {
            "close the string or character literal before end of file"
        } else if raw.contains("invalid hex") || raw.contains("invalid integer") {
            "use valid integer literal syntax (e.g. `42` or `0xff`)"
        } else if raw.contains("unexpected character") {
            "remove or escape the unexpected character"
        } else {
            "check lexical syntax at the reported line and column"
        }
    } else if raw.contains("E_NON_EXHAUSTIVE_MATCH:") {
        word_parse::ParseIssue::MATCH_HINT
    } else if raw.contains("unknown type") {
        "declare the type locally, import it via `use crate_name::Type;`, or qualify it as `crate_name::Type`"
    } else if raw.contains("duplicate enum") {
        "give each enum variant a unique name and discriminant"
    } else if raw.contains("empty symbol list") {
        "list at least one symbol in `use crate_name::{Sym};`"
    } else if raw.contains("expected") {
        "check WORD syntax near the reported line and column (missing delimiter, keyword, or expression)"
    } else {
        "fix the syntax error at the reported line and column"
    };

    let mut err = PkgError::new(PkgErrorCode::ParseError, message)
        .with_crate(crate_name)
        .with_hint(hint);
    if let Some((line, col)) = extract_line_col(raw) {
        err = err.with_location(file_path, line, col);
    } else {
        err = err.with_file(file_path);
    }
    err
}

pub(crate) fn span_error(
    code: PkgErrorCode,
    msg: impl Into<String>,
    crate_name: &str,
    span: Span,
    source_map: &SourceMap,
    hint: &str,
) -> PkgError {
    let mut err = PkgError::new(code, msg)
        .with_crate(crate_name)
        .with_hint(hint);
    if let Some((_, file_path)) = source_map.get(span.file_id) {
        err = err.with_location(file_path, span.line, span.col);
    } else {
        err.line = Some(span.line);
        err.col = Some(span.col);
    }
    err
}

pub(super) fn surface_error(message: String, owner: &str, sources: &SourceMap) -> PkgError {
    let located = || {
        let (text, file) = match message.rsplit_once(" [file_id=") {
            Some((text, file)) => (text, Some(file.strip_suffix(']')?.parse().ok()?)),
            None => (message.as_str(), None),
        };
        let (line, col) = extract_line_col(text)?;
        let (_, reason) = text.split_once(": ")?;
        let (code, detail) = reason.split_once(": ")?;
        let (code, hint) = match code {
            "E_TYPE_MISMATCH" => (
                PkgErrorCode::TypeMismatch,
                "use a value of the expected type",
            ),
            "E_ALIAS_CONFLICT" => (
                PkgErrorCode::AliasConflict,
                "end the exclusive borrow before indexing the owner",
            ),
            "E_CLOSURE_EFFECT" => (
                PkgErrorCode::ClosureEffect,
                "match the function effects to the callback signature",
            ),
            _ => return None,
        };
        let mut error = span_error(
            code,
            detail,
            owner,
            Span::with_file(file.unwrap_or(0), line, col),
            sources,
            hint,
        );
        if file.is_none() && sources.get(0).is_some_and(|(name, _)| name != owner) {
            error.file = None;
        }
        Some(error)
    };
    located()
        .unwrap_or_else(|| PkgError::new(PkgErrorCode::UnresolvedSymbol, message).with_crate(owner))
}
