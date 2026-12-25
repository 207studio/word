use std::collections::BTreeSet;

use word_parse::lexer::{Token, TokenKind};
use word_parse::MAX_PARSE_DEPTH;

use super::symbols::{RawSymKind, RawCatalog};

pub(super) fn scan_impl_block(tokens: &[Token], mut i: usize, catalog: &mut RawCatalog) -> usize {
    i += 1;
    let (next, impl_tps) = scan_impl_type_params(tokens, i);
    i = next;
    let first_full = scan_impl_head(tokens, &mut i, &impl_tps);
    let (iface_name, target_base) = if tokens.get(i).map(|t| &t.kind) == Some(&TokenKind::For) {
        i += 1;
        let tfull = scan_impl_head(tokens, &mut i, &impl_tps);
        (Some(first_full), tfull)
    } else {
        (None, first_full)
    };
    while i < tokens.len() && tokens[i].kind != TokenKind::LBrace {
        i += 1;
    }
    if !target_base.is_empty() && tokens.get(i).map(|t| &t.kind) == Some(&TokenKind::LBrace)
    {
        i = scan_impl_methods(tokens, i, &target_base, iface_name.as_deref(), catalog);
    }
    i
}

fn scan_impl_type_params(tokens: &[Token], mut i: usize) -> (usize, BTreeSet<String>) {
    let mut impl_tps: BTreeSet<String> = BTreeSet::new();
    if tokens.get(i).map(|t| &t.kind) == Some(&TokenKind::Lt) {
        let mut angle = 0usize;
        let mut expect_tp = true;
        while i < tokens.len() {
            match &tokens[i].kind {
                TokenKind::Lt => {
                    angle += 1;
                    if angle == 1 {
                        expect_tp = true;
                    }
                }
                TokenKind::Gt => {
                    angle = angle.saturating_sub(1);
                    i += 1;
                    if angle == 0 {
                        break;
                    }
                    continue;
                }
                TokenKind::Shr => {
                    angle = angle.saturating_sub(2);
                    i += 1;
                    if angle == 0 {
                        break;
                    }
                    continue;
                }
                TokenKind::Comma if angle == 1 => {
                    expect_tp = true;
                }
                TokenKind::Colon if angle == 1 => {
                    expect_tp = false;
                }
                TokenKind::Ident(tp) if angle == 1 && expect_tp => {
                    impl_tps.insert(tp.clone());
                    expect_tp = false;
                }
                _ => {}
            }
            i += 1;
        }
    }
    (i, impl_tps)
}

fn consume_gt(tokens: &[Token], i: &mut usize, pending_gt: &mut bool) -> bool {
    if *pending_gt {
        *pending_gt = false;
        return true;
    }
    match tokens.get(*i).map(|t| &t.kind) {
        Some(TokenKind::Gt) => {
            *i += 1;
            true
        }
        Some(TokenKind::Shr) => {
            *i += 1;
            *pending_gt = true;
            true
        }
        _ => false,
    }
}
fn at_gt(tokens: &[Token], i: usize, pending_gt: bool) -> bool {
    pending_gt
        || matches!(
            tokens.get(i).map(|t| &t.kind),
            Some(TokenKind::Gt | TokenKind::Shr)
        )
}
fn scan_one_mangled_type(
    tokens: &[Token],
    i: &mut usize,
    pending_gt: &mut bool,
    depth: usize,
) -> String {
    if depth >= MAX_PARSE_DEPTH {
        return String::new();
    }
    match tokens.get(*i).map(|t| &t.kind) {
        Some(TokenKind::LBracket) => {
            *i += 1;
            let elem = scan_one_mangled_type(tokens, i, pending_gt, depth + 1);
            let mut len_str = String::new();
            if tokens.get(*i).map(|t| &t.kind) == Some(&TokenKind::Semi) {
                *i += 1;
                match tokens.get(*i).map(|t| &t.kind) {
                    Some(TokenKind::Int(n)) => {
                        len_str = n.to_string();
                        *i += 1;
                    }
                    Some(TokenKind::Ident(s)) => {
                        len_str = s.clone();
                        *i += 1;
                        while tokens.get(*i).map(|t| &t.kind) == Some(&TokenKind::ColonColon) {
                            *i += 1;
                            if let Some(TokenKind::Ident(sub)) = tokens.get(*i).map(|t| &t.kind) {
                                len_str.push_str("__");
                                len_str.push_str(sub);
                                *i += 1;
                            } else {
                                break;
                            }
                        }
                    }
                    _ => {}
                }
            }
            if tokens.get(*i).map(|t| &t.kind) == Some(&TokenKind::RBracket) {
                *i += 1;
            }
            if len_str.is_empty() {
                format!("Slice__{}t{}", elem.len(), elem)
            } else {
                format!("Arr{}__{}t{}", len_str, elem.len(), elem)
            }
        }
        Some(TokenKind::I64) => {
            *i += 1;
            "i64".to_string()
        }
        Some(TokenKind::Bool) => {
            *i += 1;
            "bool".to_string()
        }
        Some(TokenKind::Ident(name)) => {
            let mut base = name.clone();
            *i += 1;
            while tokens.get(*i).map(|t| &t.kind) == Some(&TokenKind::ColonColon) {
                *i += 1;
                if let Some(TokenKind::Ident(seg)) = tokens.get(*i).map(|t| &t.kind) {
                    base.push_str("__");
                    base.push_str(seg);
                    *i += 1;
                }
            }
            if !*pending_gt && tokens.get(*i).map(|t| &t.kind) == Some(&TokenKind::Lt) {
                *i += 1;
                let mut sub_args = Vec::new();
                while *i < tokens.len()
                    && !at_gt(tokens, *i, *pending_gt)
                    && tokens[*i].kind != TokenKind::Eof
                {
                    let a = scan_one_mangled_type(tokens, i, pending_gt, depth + 1);
                    if !a.is_empty() {
                        sub_args.push(a);
                    }
                    if !*pending_gt && tokens.get(*i).map(|t| &t.kind) == Some(&TokenKind::Comma) {
                        *i += 1;
                    } else {
                        break;
                    }
                }
                let _ = consume_gt(tokens, i, pending_gt);
                if base == "Slice" && sub_args.len() == 1 {
                    format!("Slice__{}t{}", sub_args[0].len(), sub_args[0])
                } else {
                    let parts: Vec<String> = sub_args
                        .iter()
                        .map(|a| format!("{}t{}", a.len(), a))
                        .collect();
                    format!("{}__g_{}", base, parts.join("_"))
                }
            } else {
                base
            }
        }
        _ => String::new(),
    }
}

fn scan_impl_head(tokens: &[Token], i: &mut usize, impl_tps: &BTreeSet<String>) -> String {
    let mut pending_gt = false;
    if tokens.get(*i).map(|t| &t.kind) == Some(&TokenKind::LBracket) {
        return scan_one_mangled_type(tokens, i, &mut pending_gt, 0);
    }
    let base = match tokens.get(*i).map(|t| &t.kind) {
        Some(TokenKind::Ident(name)) => {
            *i += 1;
            let mut full = name.clone();
            while tokens.get(*i).map(|t| &t.kind) == Some(&TokenKind::ColonColon) {
                *i += 1;
                if let Some(TokenKind::Ident(seg)) = tokens.get(*i).map(|t| &t.kind) {
                    full.push_str("__");
                    full.push_str(seg);
                    *i += 1;
                }
            }
            full
        }
        Some(TokenKind::I64) => {
            *i += 1;
            "i64".to_string()
        }
        Some(TokenKind::Bool) => {
            *i += 1;
            "bool".to_string()
        }
        _ => return String::new(),
    };
    if tokens.get(*i).map(|t| &t.kind) != Some(&TokenKind::Lt) {
        return base;
    }
    *i += 1;
    let mut args: Vec<String> = Vec::new();
    while *i < tokens.len()
        && !at_gt(tokens, *i, pending_gt)
        && tokens[*i].kind != TokenKind::Eof
    {
        let a = scan_one_mangled_type(tokens, i, &mut pending_gt, 0);
        if !a.is_empty() {
            args.push(a);
        }
        if !pending_gt && tokens.get(*i).map(|t| &t.kind) == Some(&TokenKind::Comma) {
            *i += 1;
        } else {
            break;
        }
    }
    let _ = consume_gt(tokens, i, &mut pending_gt);
    if base == "Slice" && args.len() == 1 {
        return format!("Slice__{}t{}", args[0].len(), args[0]);
    }
    let mut distinct_seen: BTreeSet<&str> = BTreeSet::new();
    let all_distinct_tps = !args.is_empty()
        && args
            .iter()
            .all(|a| impl_tps.contains(a) && distinct_seen.insert(a.as_str()));
    if args.is_empty() || all_distinct_tps {
        base
    } else {
        let parts: Vec<String> = args
            .iter()
            .map(|a| format!("{}t{}", a.len(), a))
            .collect();
        format!("{}__a_{}", base, parts.join("_"))
    }
}

fn scan_impl_methods(
    tokens: &[Token],
    mut i: usize,
    target_base: &str,
    iface_name: Option<&str>,
    catalog: &mut RawCatalog,
) -> usize {
    let mut depth = 0usize;
    i += 1;
    let mut m_pub = false;
    while i < tokens.len() {
        match &tokens[i].kind {
            TokenKind::LBrace => {
                depth += 1;
                m_pub = false;
            }
            TokenKind::RBrace if depth == 0 => {
                i += 1;
                break;
            }
            TokenKind::RBrace => {
                depth -= 1;
                m_pub = false;
            }
            TokenKind::Pub if depth == 0 => {
                m_pub = true;
            }
            TokenKind::Fn if depth == 0 => {
                let mname = match tokens.get(i + 1).map(|t| &t.kind) {
                    Some(TokenKind::Ident(s)) => Some(s.as_str()),
                    Some(TokenKind::New) => Some("new"),
                    _ => None,
                };
                if let Some(mname) = mname {
                    let eff_pub = m_pub || iface_name.is_some();
                    let mangled = if let Some(iname) = iface_name {
                        format!("{}__i_{}__m_{}", target_base, iname, mname)
                    } else {
                        format!("{}__m_{}", target_base, mname)
                    };
                    catalog.record_symbol(mangled.clone(), RawSymKind::Fn, eff_pub);
                    catalog.fns.entry(mangled).or_insert(eff_pub);
                }
                m_pub = false;
            }
            _ if depth == 0 => {
                m_pub = false;
            }
            _ => {}
        }
        i += 1;
    }
    i
}
