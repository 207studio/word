use super::{load, LoadedWorkspace, PkgError, Request};
use std::collections::BTreeSet;
use std::path::Path;
use word_parse::lexer::{tokenize_with_file, TokenKind};

pub(super) fn load_input(
    req: &Request,
    replacement: Option<&str>,
) -> Result<Option<LoadedWorkspace>, PkgError> {
    load::single_input(req.file, req.target, req.std_dir, replacement).or_else(|error| {
        let source = explicit_type_import(req, replacement, &error).ok_or(error)?;
        load::single_input(req.file, req.target, req.std_dir, Some(&source))
    })
}

fn explicit_type_import(
    req: &Request,
    replacement: Option<&str>,
    error: &PkgError,
) -> Option<String> {
    if error.code != word_pkg::PkgErrorCode::ParseError
        || error.crate_name.as_deref() != Some("root")
    {
        return None;
    }
    let original;
    let text = match replacement {
        Some(text) => text,
        None => {
            original = crate::source::read(Path::new(req.file)).ok()?;
            &original
        }
    };
    let tokens = tokenize_with_file(text, 0).ok()?;
    let location = (error.line?, error.col?);
    let i = tokens
        .iter()
        .position(|t| (t.span.line, t.span.col) == location)?;
    let TokenKind::Ident(symbol) = &tokens[i].kind else {
        return None;
    };
    let generic = tokens.get(i + 1)?.kind == TokenKind::Lt;
    let symbol = symbol.clone();
    let syntax = word_parse::Parser::new(tokens)
        .parse_program_syntax()
        .ok()?;
    let wildcards: BTreeSet<_> = syntax
        .uses
        .iter()
        .filter(|decl| decl.symbols == ["*"])
        .map(|decl| &decl.crate_name)
        .collect();
    if wildcards.len() < 2 {
        return None;
    }
    let imports: String = wildcards
        .iter()
        .map(|name| format!("use {name}::*;\n"))
        .collect();
    let loaded = load::single_input(req.file, req.target, req.std_dir, Some(&imports)).ok()??;
    let mut alias = None;
    let mut constructor = None;
    for name in wildcards {
        let unit = &loaded.ws.crates[loaded.ws.graph.resolve_crate_name(name)?];
        let matches = |key: &str| crate::ws::demangle_local(&unit.ident, key) == symbol;
        let declarations = &unit.resolved_program;
        if declarations
            .type_aliases
            .iter()
            .any(|a| a.is_pub && matches(&a.name))
            && alias.replace(name).is_some()
        {
            return None;
        }
        if declarations
            .enums
            .iter()
            .any(|e| e.is_pub && matches(&e.name))
        {
            return None;
        }
        for ty in declarations
            .structs
            .iter()
            .filter(|ty| ty.is_pub && matches(&ty.name))
        {
            if ty.type_params.is_empty() || constructor.replace(name).is_some() {
                return None;
            }
        }
    }
    let (alias, constructor) = (alias?, constructor?);
    let owner = if generic { constructor } else { alias };
    Some(format!("{text}\nuse {owner}::{symbol};\n"))
}
