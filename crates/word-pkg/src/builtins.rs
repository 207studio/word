use word_ast::ast::{Program, Span};
use word_ast::sourcemap::SourceMap;

use crate::resolve::span_error;
use crate::{PkgError, PkgErrorCode};

pub fn reject_builtin_names(
    program: &Program,
    crate_name: &str,
    source_map: &SourceMap,
) -> Result<(), PkgError> {
    let declared = program
        .functions
        .iter()
        .map(|f| ("function", f.name.as_str(), f.span))
        .chain(
            program
                .extern_fns
                .iter()
                .map(|d| ("C symbol", d.name.as_str(), d.span)),
        );
    for (what, name, span) in declared {
        reject_builtin_name(what, name, crate_name, span, source_map)?;
    }
    Ok(())
}

pub(crate) fn reject_builtin_name(
    what: &str,
    name: &str,
    crate_name: &str,
    span: Span,
    source_map: &SourceMap,
) -> Result<(), PkgError> {
    if !word_hash::is_builtin_callee(name) {
        return Ok(());
    }
    Err(span_error(
        PkgErrorCode::DuplicateSymbol,
        format!("{what} '{name}' is reserved by WORD: it is the name of a builtin"),
        crate_name,
        span,
        source_map,
        "rename the function; a builtin name always refers to the builtin",
    ))
}
