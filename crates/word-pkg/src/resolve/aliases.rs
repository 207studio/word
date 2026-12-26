use std::collections::{BTreeSet, HashMap, HashSet};

use word_ast::ast::{Expr, Span, Type};
use word_parse::lexer::{Token, TokenKind};
use word_parse::parser::Parser;

use super::consts::ConstValues;
use super::imports::{augment_known_types_for_file, CrateTypes, KnownTypes};
use super::symbols::{FileScope, TokenizedFile};

pub(super) type AliasMap = HashMap<String, (Type, Option<Expr>)>;

/// Extracts and parses top-level `pub? type Name = ...` declarations from a token stream so
/// multi-file crates can reference crate-local type aliases across files in any order.
pub(super) struct AliasDecl {
    pub(super) file: usize,
    pub(super) name: String,
    pub(super) tokens: Vec<Token>,
}

pub(super) fn alias_decls(file: usize, file_id: u32, tokens: &[Token]) -> Vec<AliasDecl> {
    let mut out = Vec::new();
    let mut i = 0;
    let mut brace_depth: usize = 0;

    while i < tokens.len() {
        match tokens[i].kind {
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

        let start = i;
        let is_type_decl = if tokens[i].kind == TokenKind::Pub {
            matches!(tokens.get(i + 1).map(|t| &t.kind), Some(TokenKind::Type))
        } else {
            tokens[i].kind == TokenKind::Type
        };

        if !is_type_decl {
            i += 1;
            continue;
        }

        // Advance until the next top-level declaration keyword or Eof at depth 0.
        let mut j = if tokens[i].kind == TokenKind::Pub {
            i + 2
        } else {
            i + 1
        };
        let mut d_brace = 0usize;
        let mut d_paren = 0usize;
        let mut d_brack = 0usize;
        while j < tokens.len() {
            match tokens[j].kind {
                TokenKind::Eof => break,
                TokenKind::LBrace => d_brace += 1,
                TokenKind::RBrace => d_brace = d_brace.saturating_sub(1),
                TokenKind::LParen => d_paren += 1,
                TokenKind::RParen => d_paren = d_paren.saturating_sub(1),
                TokenKind::LBracket => d_brack += 1,
                TokenKind::RBracket => d_brack = d_brack.saturating_sub(1),
                TokenKind::Semi if d_brace == 0 && d_paren == 0 && d_brack == 0 => {
                    j += 1;
                    break;
                }
                TokenKind::Pub
                | TokenKind::Const
                | TokenKind::Resource
                | TokenKind::Struct
                | TokenKind::Enum
                | TokenKind::Type
                | TokenKind::Fn
                | TokenKind::Use
                | TokenKind::Import
                    if d_brace == 0 && d_paren == 0 && d_brack == 0 =>
                {
                    break;
                }
                TokenKind::Ident(ref word)
                    if d_brace == 0
                        && d_paren == 0
                        && d_brack == 0
                        && matches!(
                            (word.as_str(), tokens.get(j + 1).map(|t| &t.kind)),
                            ("drop", Some(TokenKind::Ident(_)))
                                | ("extern", Some(TokenKind::Str(_)))
                                | ("opaque", Some(TokenKind::Struct))
                                | ("iface", Some(TokenKind::Ident(_)))
                                | ("impl", _)
                        ) =>
                {
                    break;
                }
                _ => {}
            }
            j += 1;
        }

        let name_at = if tokens[i].kind == TokenKind::Pub {
            i + 2
        } else {
            i + 1
        };
        if let Some(TokenKind::Ident(name)) = tokens.get(name_at).map(|t| &t.kind) {
            let mut slice = tokens[start..j].to_vec();
            let eof_span = slice
                .last()
                .map(|t| t.span)
                .unwrap_or_else(|| Span::with_file(file_id, 1, 1));
            slice.push(Token {
                kind: TokenKind::Eof,
                span: eof_span,
            });
            out.push(AliasDecl {
                file,
                name: name.clone(),
                tokens: slice,
            });
        }

        i = j;
    }

    out
}

pub(super) fn referenced_names(tokens: &[Token]) -> Vec<(String, bool)> {
    let mut out = Vec::new();
    let mut path: Vec<&str> = Vec::new();
    for (i, token) in tokens.iter().enumerate() {
        let TokenKind::Ident(word) = &token.kind else {
            continue;
        };
        let qualified = i >= 2 && tokens[i - 1].kind == TokenKind::ColonColon;
        if !qualified {
            path.clear();
        }
        path.push(word);
        let qualifies = tokens.get(i + 1).map(|t| &t.kind) == Some(&TokenKind::ColonColon);
        out.push((word.clone(), !qualified && !qualifies));
        if path.len() > 1 {
            out.push((path.join("::"), false));
        }
    }
    out
}

pub(super) fn order_local_aliases(
    files: &[TokenizedFile],
    decls: &[AliasDecl],
    mentioned: &[HashSet<String>],
    file_scopes: &[FileScope],
    crate_types: &CrateTypes,
    visible_consts: &[ConstValues],
    crate_local_aliases: &mut AliasMap,
) {
    if decls.is_empty() {
        return;
    }
    let known: Vec<_> = file_scopes
        .iter()
        .zip(mentioned)
        .map(|(scope, mentioned)| {
            augment_known_types_for_file(crate_types, &HashMap::new(), mentioned, scope)
        })
        .collect();
    let mut declared: HashMap<&str, Vec<usize>> = HashMap::new();
    for (i, decl) in decls.iter().enumerate() {
        declared.entry(&decl.name).or_default().push(i);
    }
    let references: Vec<Vec<(String, bool)>> =
        decls.iter().map(|d| referenced_names(&d.tokens)).collect();
    let mut waiting: Vec<usize> = vec![0; decls.len()];
    let mut dependents: HashMap<&str, Vec<usize>> = HashMap::new();
    for (i, decl) in decls.iter().enumerate() {
        let mut needs: BTreeSet<&str> = BTreeSet::new();
        let mut own_name_seen = false;
        for (word, bare) in &references[i] {
            if !bare {
                continue;
            }
            if !own_name_seen && *word == decl.name {
                own_name_seen = true;
                continue;
            }
            if let Some((&name, _)) = declared.get_key_value(word.as_str()) {
                needs.insert(name);
            }
        }
        waiting[i] = needs.len();
        for name in needs {
            dependents.entry(name).or_default().push(i);
        }
    }
    let mut ready: Vec<usize> = (0..decls.len())
        .rev()
        .filter(|&i| waiting[i] == 0)
        .collect();
    while let Some(i) = ready.pop() {
        let decl = &decls[i];
        let KnownTypes {
            structs,
            enums,
            aliases,
        } = &known[decl.file];
        let mut used_structs = HashSet::new();
        let mut used_enums = HashSet::new();
        let mut used_aliases = HashMap::new();
        for (word, _) in &references[i] {
            if structs.contains(word) {
                used_structs.insert(word.clone());
            }
            if enums.contains(word) {
                used_enums.insert(word.clone());
            }
            if let Some(found) = crate_local_aliases.get(word).or_else(|| aliases.get(word)) {
                used_aliases.insert(word.clone(), found.clone());
            }
        }
        used_aliases.remove(&decl.name);
        let mut parser = Parser::with_known_types_and_file(
            decl.tokens.clone(),
            used_aliases,
            used_structs,
            used_enums,
            files[decl.file].file_id,
        );
        parser.bind_module_const_names(
            references[i]
                .iter()
                .filter_map(|(name, _)| file_scopes[decl.file].const_names.get(name).cloned()),
        );
        parser.bind_module_consts(references[i].iter().filter_map(|(word, _)| {
            visible_consts[decl.file]
                .get_key_value(word)
                .map(|(name, value)| (name.clone(), value.clone()))
        }));
        let Ok(program) = parser.parse_program() else {
            continue;
        };
        for ta in program.type_aliases {
            if crate_local_aliases.contains_key(&ta.name) {
                continue;
            }
            for &next in dependents.get(ta.name.as_str()).into_iter().flatten() {
                waiting[next] -= 1;
                if waiting[next] == 0 {
                    ready.push(next);
                }
            }
            let bound = parser
                .bound_alias(&ta.name)
                .cloned()
                .unwrap_or((ta.base, ta.refinement));
            crate_local_aliases.insert(ta.name, bound);
        }
    }
}
