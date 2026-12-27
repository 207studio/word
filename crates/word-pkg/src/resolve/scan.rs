use word_ast::ast::UseDecl;
use word_parse::lexer::{Token, TokenKind};

use super::scan_impl::scan_impl_block;
use super::symbols::{RawCatalog, RawSymKind};

/// Scans top-level declarations and `use` imports from a token stream at brace depth 0.
pub(super) fn scan_top_level_symbols(tokens: &[Token], catalog: &mut RawCatalog) -> Vec<UseDecl> {
    let mut uses = Vec::new();
    let mut i = 0;
    let mut brace_depth: usize = 0;

    while i < tokens.len() {
        match &tokens[i].kind {
            TokenKind::LBrace => {
                brace_depth += 1;
                i += 1;
                continue;
            }
            TokenKind::RBrace => {
                brace_depth = brace_depth.saturating_sub(1);
                i += 1;
                continue;
            }
            TokenKind::Eof => break,
            _ => {}
        }

        if brace_depth > 0 {
            i += 1;
            continue;
        }

        if tokens[i].kind == TokenKind::Use {
            i = scan_use(tokens, i, &mut uses);
            continue;
        }

        let is_pub = if tokens[i].kind == TokenKind::Pub {
            i += 1;
            true
        } else {
            false
        };

        if i >= tokens.len() {
            break;
        }

        if matches!(&tokens[i].kind, TokenKind::Ident(s) if s == "extern")
            && matches!(tokens.get(i + 1).map(|t| &t.kind), Some(TokenKind::Str(_)))
        {
            i = scan_extern(tokens, i, is_pub, catalog);
            continue;
        }

        if matches!(&tokens[i].kind, TokenKind::Ident(s) if s == "iface") {
            i = scan_iface(tokens, i, is_pub, catalog);
            continue;
        }

        if matches!(&tokens[i].kind, TokenKind::Ident(s) if s == "impl") {
            i = scan_impl_block(tokens, i, catalog);
            continue;
        }

        if matches!(&tokens[i].kind, TokenKind::Ident(s) if s == "opaque")
            && tokens.get(i + 1).map(|t| &t.kind) == Some(&TokenKind::Struct)
            || matches!(&tokens[i].kind, TokenKind::Ident(s) if s == "lemma" || s == "ghost")
                && tokens.get(i + 1).map(|t| &t.kind) == Some(&TokenKind::Fn)
        {
            i += 1;
        }

        if let Some(next) = record_decl(tokens, i, is_pub, catalog) {
            i = next;
            continue;
        }

        if !is_pub {
            i += 1;
        }
    }

    uses
}

fn scan_use(tokens: &[Token], mut i: usize, uses: &mut Vec<UseDecl>) -> usize {
    let use_span = tokens[i].span;
    i += 1;
    if let Some(Token {
        kind: TokenKind::Ident(cname),
        ..
    }) = tokens.get(i)
    {
        let crate_name = cname.clone();
        i += 1;
        if matches!(tokens.get(i).map(|t| &t.kind), Some(TokenKind::ColonColon)) {
            i += 1;
            let mut symbols = Vec::new();
            match tokens.get(i).map(|t| &t.kind) {
                Some(TokenKind::Star) => {
                    symbols.push("*".to_string());
                    i += 1;
                }
                Some(TokenKind::LBrace) => {
                    i += 1;
                    while i < tokens.len() && tokens[i].kind != TokenKind::RBrace {
                        if let TokenKind::Ident(sym) = &tokens[i].kind {
                            symbols.push(sym.clone());
                        }
                        i += 1;
                    }
                    if i < tokens.len() && tokens[i].kind == TokenKind::RBrace {
                        i += 1;
                    }
                }
                Some(TokenKind::Ident(sym)) => {
                    symbols.push(sym.clone());
                    i += 1;
                }
                _ => {}
            }
            if !symbols.is_empty() {
                uses.push(UseDecl {
                    crate_name,
                    symbols,
                    span: use_span,
                });
            }
        }
    }
    i
}

fn scan_extern(tokens: &[Token], mut i: usize, is_pub: bool, catalog: &mut RawCatalog) -> usize {
    i += 2;
    if tokens.get(i).map(|t| &t.kind) == Some(&TokenKind::LBrace) {
        let mut depth = 0usize;
        i += 1;
        while i < tokens.len() {
            match tokens[i].kind {
                TokenKind::LBrace => depth += 1,
                TokenKind::RBrace if depth == 0 => {
                    i += 1;
                    break;
                }
                TokenKind::RBrace => depth -= 1,
                TokenKind::Fn if depth == 0 => scan_raw_fn(tokens.get(i + 1), is_pub, catalog),
                _ => {}
            }
            i += 1;
        }
    } else if tokens.get(i).map(|t| &t.kind) == Some(&TokenKind::Fn) {
        scan_raw_fn(tokens.get(i + 1), is_pub, catalog);
        i += 2;
    }
    i
}

fn scan_iface(tokens: &[Token], mut i: usize, is_pub: bool, catalog: &mut RawCatalog) -> usize {
    if let Some(TokenKind::Ident(iname)) = tokens.get(i + 1).map(|t| &t.kind) {
        catalog.record_symbol(iname.clone(), RawSymKind::Iface, is_pub);
        catalog.ifaces.entry(iname.clone()).or_insert(is_pub);
    }
    while i < tokens.len() && tokens[i].kind != TokenKind::LBrace {
        i += 1;
    }
    if tokens.get(i).map(|t| &t.kind) == Some(&TokenKind::LBrace) {
        let mut depth = 0usize;
        i += 1;
        while i < tokens.len() {
            match tokens[i].kind {
                TokenKind::LBrace => depth += 1,
                TokenKind::RBrace if depth == 0 => {
                    i += 1;
                    break;
                }
                TokenKind::RBrace => depth -= 1,
                _ => {}
            }
            i += 1;
        }
    }
    i
}

fn record_decl(
    tokens: &[Token],
    i: usize,
    is_pub: bool,
    catalog: &mut RawCatalog,
) -> Option<usize> {
    let decl_kind = match tokens[i].kind {
        TokenKind::Fn => Some(RawSymKind::Fn),
        TokenKind::Struct => Some(RawSymKind::Struct),
        TokenKind::Enum => Some(RawSymKind::Enum),
        TokenKind::Resource => Some(RawSymKind::Resource),
        TokenKind::Const => Some(RawSymKind::Const),
        TokenKind::Type => Some(RawSymKind::TypeAlias),
        _ => None,
    };

    if let Some(kind) = decl_kind {
        if let Some(Token {
            kind: TokenKind::Ident(name),
            ..
        }) = tokens.get(i + 1)
        {
            catalog.record_symbol(name.clone(), kind, is_pub);
            match kind {
                RawSymKind::Fn => {
                    catalog.fns.entry(name.clone()).or_insert(is_pub);
                }
                RawSymKind::Struct => {
                    catalog.structs.entry(name.clone()).or_insert(is_pub);
                }
                RawSymKind::Enum => {
                    catalog.enums.entry(name.clone()).or_insert(is_pub);
                }
                RawSymKind::Resource => {
                    catalog.resources.entry(name.clone()).or_insert(is_pub);
                }
                RawSymKind::Const => {
                    catalog.consts.entry(name.clone()).or_insert(is_pub);
                }
                RawSymKind::TypeAlias => {
                    catalog.type_aliases.entry(name.clone()).or_insert(is_pub);
                }
                RawSymKind::Iface => {
                    catalog.ifaces.entry(name.clone()).or_insert(is_pub);
                }
            }
            return Some(i + 2);
        }
    }
    None
}

fn scan_raw_fn(name: Option<&Token>, is_pub: bool, catalog: &mut RawCatalog) {
    if let Some(Token {
        kind: TokenKind::Ident(name),
        ..
    }) = name
    {
        catalog.record_symbol(name.clone(), RawSymKind::Fn, is_pub);
        *catalog.fns.entry(name.clone()).or_insert(is_pub) |= is_pub;
        catalog.raw_fns.insert(name.clone());
    }
}
