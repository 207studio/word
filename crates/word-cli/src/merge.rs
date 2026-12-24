use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process;
use std::time::Instant;

use word_ast::ast;
use word_hash::{contract_hash, proof_unit_hash};
use word_pkg::graph::WorkspaceGraph;
use word_pkg::resolve::ResolvedWorkspace;

use crate::json::{
    diag_to_json, emit_error, emit_human_diag, emit_pkg_error, extract_line_col, json_str,
    json_str_array,
};
use crate::link;
use crate::load;
use crate::single;
use crate::ws::{default_jobs, verify_workspace_crates, ALL_TARGETS, ALL_TARGETS_LIST};
use crate::{load_program_with_imports, LoadError};

fn next_char_offset(src: &str, i: usize) -> usize {
    if i >= src.len() {
        src.len()
    } else {
        i + src[i..].chars().next().map_or(1, char::len_utf8)
    }
}

/// Advances past `//` line comments, `/* ... */` block comments, `"""..."""` multiline strings,
/// `"..."` strings, and `'...'` char literals.
fn skip_non_code(bytes: &[u8], i: usize) -> usize {
    if i >= bytes.len() {
        return i;
    }
    if bytes[i] == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
        let mut j = i + 2;
        while j < bytes.len() && bytes[j] != b'\n' {
            j += 1;
        }
        return j;
    }
    if bytes[i] == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'*' {
        let mut j = i + 2;
        while j + 1 < bytes.len() && !(bytes[j] == b'*' && bytes[j + 1] == b'/') {
            j += 1;
        }
        return if j + 1 < bytes.len() {
            j + 2
        } else {
            bytes.len()
        };
    }
    if bytes[i] == b'"'
        && i + 2 < bytes.len()
        && bytes[i + 1] == b'"'
        && bytes[i + 2] == b'"'
    {
        let mut j = i + 3;
        while j < bytes.len() {
            if bytes[j] == b'\\' && j + 1 < bytes.len() {
                j += 2;
                continue;
            }
            if bytes[j] == b'"'
                && j + 2 < bytes.len()
                && bytes[j + 1] == b'"'
                && bytes[j + 2] == b'"'
            {
                return j + 3;
            }
            j += 1;
        }
        return j;
    }
    if bytes[i] == b'"' || bytes[i] == b'\'' {
        let quote = bytes[i];
        let mut j = i + 1;
        while j < bytes.len() {
            if bytes[j] == b'\\' && j + 1 < bytes.len() {
                j += 2;
                continue;
            }
            if bytes[j] == quote {
                return j + 1;
            }
            j += 1;
        }
        return j;
    }
    i
}

/// Skips ASCII whitespace, `//` line comments, and `/* ... */` block comments.
fn skip_ws_and_comments(bytes: &[u8], mut i: usize) -> usize {
    while i < bytes.len() {
        if bytes[i].is_ascii_whitespace() {
            i += 1;
            continue;
        }
        if bytes[i] == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
            i += 2;
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if bytes[i] == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'*' {
            i += 2;
            while i + 1 < bytes.len() && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
                i += 1;
            }
            if i + 1 < bytes.len() {
                i += 2;
            } else {
                i = bytes.len();
            }
            continue;
        }
        break;
    }
    i
}

fn starts_with_word_kw(s: &str, kw: &str) -> bool {
    if let Some(rest) = s.strip_prefix(kw) {
        rest.is_empty()
            || !rest
                .chars()
                .next()
                .map(|c| c.is_ascii_alphanumeric() || c == '_')
                .unwrap_or(false)
    } else {
        false
    }
}

fn parse_ident(s: &str) -> String {
    s.chars()
        .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
        .collect()
}

fn is_top_level_decl_start(src: &str, pos: usize) -> bool {
    if pos >= src.len() || !src.is_char_boundary(pos) {
        return false;
    }
    let bytes = src.as_bytes();
    let rem = &src[pos..];
    if starts_with_word_kw(rem, "pub") {
        let next = skip_ws_and_comments(bytes, pos + 3);
        return next > pos + 3 && is_top_level_decl_start_after_pub(src, next);
    }
    is_top_level_decl_start_after_pub(src, pos)
}

fn is_ident_start(b: u8) -> bool {
    b.is_ascii_alphabetic() || b == b'_'
}

fn scan_ident_end(bytes: &[u8], start: usize) -> usize {
    let mut i = start;
    while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
        i += 1;
    }
    i
}

fn is_top_level_decl_start_after_pub(src: &str, pos: usize) -> bool {
    if pos >= src.len() || !src.is_char_boundary(pos) {
        return false;
    }
    let bytes = src.as_bytes();
    let rem = &src[pos..];
    if starts_with_word_kw(rem, "opaque") {
        let next = skip_ws_and_comments(bytes, pos + 6);
        return next > pos + 6
            && next < src.len()
            && starts_with_word_kw(&src[next..], "struct");
    }
    if starts_with_word_kw(rem, "extern") {
        let next = skip_ws_and_comments(bytes, pos + 6);
        return next > pos + 6
            && next < src.len()
            && (bytes[next] == b'"' || starts_with_word_kw(&src[next..], "fn"));
    }
    if starts_with_word_kw(rem, "drop") {
        let next = skip_ws_and_comments(bytes, pos + 4);
        if next <= pos + 4 || next >= src.len() {
            return false;
        }
        if bytes[next] == b'<' {
            return true;
        }
        if !is_ident_start(bytes[next]) {
            return false;
        }
        let id_end = scan_ident_end(bytes, next);
        if &src[next..id_end] == "as" {
            return false;
        }
        let after = skip_ws_and_comments(bytes, id_end);
        return after < src.len() && matches!(bytes[after], b'(' | b'<');
    }
    if starts_with_word_kw(rem, "iface") {
        let next = skip_ws_and_comments(bytes, pos + 5);
        if next <= pos + 5 || next >= src.len() || !is_ident_start(bytes[next]) {
            return false;
        }
        let id_end = scan_ident_end(bytes, next);
        if &src[next..id_end] == "as" {
            return false;
        }
        let after = skip_ws_and_comments(bytes, id_end);
        return after < src.len() && matches!(bytes[after], b'{' | b'<');
    }
    if starts_with_word_kw(rem, "impl") {
        let next = skip_ws_and_comments(bytes, pos + 4);
        if next <= pos + 4 || next >= src.len() {
            return false;
        }
        if matches!(bytes[next], b'<' | b'[') {
            return true;
        }
        if !is_ident_start(bytes[next]) {
            return false;
        }
        let id_end = scan_ident_end(bytes, next);
        if &src[next..id_end] == "as" {
            return false;
        }
        let after = skip_ws_and_comments(bytes, id_end);
        if after >= src.len() {
            return false;
        }
        return matches!(bytes[after], b'{' | b'<')
            || src[after..].starts_with("::")
            || starts_with_word_kw(&src[after..], "for")
            || starts_with_word_kw(&src[after..], "where");
    }
    starts_with_word_kw(rem, "fn")
        || starts_with_word_kw(rem, "struct")
        || starts_with_word_kw(rem, "enum")
        || starts_with_word_kw(rem, "const")
        || starts_with_word_kw(rem, "resource")
        || starts_with_word_kw(rem, "type")
        || starts_with_word_kw(rem, "use")
        || starts_with_word_kw(rem, "import")
}

fn scan_statement_end(src: &str, start: usize, kw_len: usize) -> usize {
    let bytes = src.as_bytes();
    let mut j = (start + kw_len).min(bytes.len());
    let mut paren = 0i32;
    let mut bracket = 0i32;
    let mut brace = 0i32;
    let mut last_code = j;
    while j < bytes.len() {
        let sk = skip_non_code(bytes, j);
        if sk != j {
            let is_lit = matches!(bytes[j], b'"' | b'\'');
            j = sk;
            if is_lit {
                last_code = j;
            }
            continue;
        }
        if bytes[j].is_ascii_whitespace() {
            j += 1;
            continue;
        }
        if paren <= 0 && bracket <= 0 && brace <= 0 {
            if bytes[j] == b';' {
                return j + 1;
            }
            if is_top_level_decl_start(src, j) {
                return last_code;
            }
        }
        match bytes[j] {
            b'(' => paren += 1,
            b')' => paren -= 1,
            b'[' => bracket += 1,
            b']' => bracket -= 1,
            b'{' => brace += 1,
            b'}' => brace -= 1,
            _ => {}
        }
        j = next_char_offset(src, j);
        last_code = j;
    }
    last_code
}

fn scan_item_end(src: &str, start: usize) -> usize {
    let bytes = src.as_bytes();
    let mut j = start;
    let mut depth = 0i32;
    let mut paren = 0i32;
    let mut seen_body = false;
    while j < bytes.len() {
        let sk = skip_non_code(bytes, j);
        if sk != j {
            j = sk;
            continue;
        }
        match bytes[j] {
            b'(' | b'[' => paren += 1,
            b')' | b']' => paren -= 1,
            b';' if depth == 0 && paren <= 0 => return j + 1,
            b'{' => {
                depth += 1;
                seen_body = true;
            }
            b'}' => {
                depth -= 1;
                if seen_body && depth == 0 {
                    let after_pos = skip_ws_and_comments(bytes, j + 1);
                    let after = &src[after_pos..];
                    if after.starts_with('{')
                        || starts_with_word_kw(after, "req")
                        || starts_with_word_kw(after, "ens")
                        || starts_with_word_kw(after, "eff")
                        || starts_with_word_kw(after, "dec")
                        || starts_with_word_kw(after, "decreases")
                        || starts_with_word_kw(after, "where")
                        || after.starts_with(',')
                        || after.starts_with(')')
                        || after.starts_with("->")
                        || after.starts_with(':')
                        || after.starts_with(';')
                    {
                        seen_body = false;
                    } else {
                        return j + 1;
                    }
                }
            }
            _ => {}
        }
        j = next_char_offset(src, j);
    }
    bytes.len()
}

fn extract_impl_method_names(src: &str, open_brace: usize, end: usize) -> Vec<String> {
    let bytes = src.as_bytes();
    let limit = end.min(bytes.len());
    let mut j = open_brace;
    let mut depth = 0i32;
    let mut methods = BTreeSet::new();
    while j < limit {
        let sk = skip_non_code(bytes, j);
        if sk != j {
            j = sk;
            continue;
        }
        if bytes[j].is_ascii_whitespace() {
            j += 1;
            continue;
        }
        if bytes[j] == b'{' {
            depth += 1;
            j += 1;
            continue;
        }
        if bytes[j] == b'}' {
            depth -= 1;
            j += 1;
            continue;
        }
        if depth == 1 && starts_with_word_kw(&src[j..limit], "fn") {
            let name_pos = skip_ws_and_comments(bytes, j + 2);
            if name_pos < limit {
                let name = parse_ident(&src[name_pos..limit]);
                if !name.is_empty() {
                    methods.insert(name);
                }
            }
            j += 2;
            continue;
        }
        j = next_char_offset(src, j);
    }
    methods.into_iter().collect()
}

fn extern_decl_unit(src: &str, start: usize, extern_pos: usize, blocks: &mut usize) -> (String, usize) {
    let bytes = src.as_bytes();
    let abi_start = skip_ws_and_comments(bytes, extern_pos + "extern".len());
    let after_abi = if abi_start < bytes.len() && bytes[abi_start] == b'"' {
        skip_ws_and_comments(bytes, skip_non_code(bytes, abi_start))
    } else {
        abi_start
    };
    let rest = &src[after_abi..];
    if rest.starts_with('{') {
        let mut j = after_abi;
        let mut depth = 0i32;
        while j < bytes.len() {
            let sk = skip_non_code(bytes, j);
            if sk != j {
                j = sk;
                continue;
            }
            if bytes[j] == b'{' {
                depth += 1;
            } else if bytes[j] == b'}' {
                depth -= 1;
                if depth == 0 {
                    j += 1;
                    break;
                }
            }
            j = next_char_offset(src, j);
        }
        let key = format!("extern:block#{}", *blocks);
        *blocks += 1;
        return (key, j);
    }
    let name_pos = if starts_with_word_kw(rest, "fn") {
        skip_ws_and_comments(bytes, after_abi + 2)
    } else {
        after_abi
    };
    let name = parse_ident(&src[name_pos..]);
    let end = scan_item_end(src, start);
    let is_definition = src[..end].ends_with('}');
    let kind = if is_definition { "fn" } else { "extern" };
    (format!("{}:{}", kind, name), end)
}

#[derive(Debug, Clone, Default)]
pub struct ExtractedDecls {
    pub decls: BTreeMap<String, String>,
    pub spans: BTreeMap<String, (usize, usize)>,
    pub headers: BTreeSet<String>,
    pub header_spans: Vec<(String, usize, usize)>,
}

fn decl_start_with_indent(bytes: &[u8], k: usize) -> usize {
    let mut s = k;
    while s > 0 && (bytes[s - 1] == b' ' || bytes[s - 1] == b'\t') {
        s -= 1;
    }
    if s == 0 || bytes[s - 1] == b'\n' {
        s
    } else {
        k
    }
}

pub fn extract_all_decls(src: &str) -> ExtractedDecls {
    let mut out = ExtractedDecls::default();
    let bytes = src.as_bytes();
    let mut i = 0usize;
    let mut extern_blocks = 0usize;

    while i < bytes.len() {
        i = skip_ws_and_comments(bytes, i);
        if i >= bytes.len() {
            break;
        }
        if bytes[i] == b';' {
            i += 1;
            continue;
        }
        let sk = skip_non_code(bytes, i);
        if sk != i {
            i = sk;
            continue;
        }

        let k = i;
        let item_start = decl_start_with_indent(bytes, k);
        let slice = &src[k..];

        if starts_with_word_kw(slice, "use") || starts_with_word_kw(slice, "import") {
            let kw_len = if starts_with_word_kw(slice, "use") { 3 } else { 6 };
            let end = scan_statement_end(src, k, kw_len);
            let line = src[item_start..end].trim().to_string();
            if !line.is_empty() {
                out.headers.insert(line.clone());
                out.header_spans.push((line, item_start, end));
            }
            i = end.max(k + kw_len);
            continue;
        }

        let after_pub_pos = if starts_with_word_kw(slice, "pub") {
            let p = skip_ws_and_comments(bytes, k + 3);
            if p > k + 3 && p < bytes.len() {
                p
            } else {
                k
            }
        } else {
            k
        };
        let after_pub = &src[after_pub_pos..];

        if starts_with_word_kw(after_pub, "extern") {
            let (key, end) = extern_decl_unit(src, k, after_pub_pos, &mut extern_blocks);
            out.decls.insert(key.clone(), src[item_start..end].to_string());
            out.spans.insert(key, (item_start, end));
            i = end.max(after_pub_pos + 6);
            continue;
        }

        if starts_with_word_kw(after_pub, "drop") {
            let mut p = skip_ws_and_comments(bytes, after_pub_pos + 4);
            if p < bytes.len() && bytes[p] == b'<' {
                let mut d = 0usize;
                while p < bytes.len() {
                    if bytes[p] == b'<' {
                        d += 1;
                    } else if bytes[p] == b'>' {
                        d -= 1;
                        if d == 0 {
                            p += 1;
                            break;
                        }
                    }
                    p = next_char_offset(src, p);
                }
                p = skip_ws_and_comments(bytes, p);
            }
            let name = parse_ident(&src[p..]);
            if !name.is_empty() {
                let end = scan_item_end(src, k);
                let key = format!("drop:{}", name);
                out.decls.insert(key.clone(), src[item_start..end].to_string());
                out.spans.insert(key, (item_start, end));
                i = end.max(p + name.len());
                continue;
            }
        }

        if starts_with_word_kw(after_pub, "impl") {
            let mut j = k;
            let mut depth = 0i32;
            let mut started = false;
            let mut header_end = k;
            let mut end = bytes.len();
            while j < bytes.len() {
                let sk3 = skip_non_code(bytes, j);
                if sk3 != j {
                    j = sk3;
                    continue;
                }
                if bytes[j] == b'{' {
                    if !started {
                        header_end = j;
                    }
                    depth += 1;
                    started = true;
                } else if bytes[j] == b'}' {
                    depth -= 1;
                    if started && depth == 0 {
                        end = j + 1;
                        break;
                    }
                }
                j = next_char_offset(src, j);
            }
            let norm_header = src[k..header_end]
                .split_whitespace()
                .collect::<Vec<_>>()
                .join(" ");
            let methods = if started {
                extract_impl_method_names(src, header_end, end)
            } else {
                Vec::new()
            };
            let base_key = if methods.is_empty() {
                format!("impl:{}", norm_header)
            } else {
                format!("impl:{}::{}", norm_header, methods.join(","))
            };
            let mut key = base_key;
            if out.decls.contains_key(&key) {
                let mut n = 2usize;
                while out.decls.contains_key(&format!("{}#{}", key, n)) {
                    n += 1;
                }
                key = format!("{}#{}", key, n);
            }
            out.decls.insert(key.clone(), src[item_start..end].to_string());
            out.spans.insert(key, (item_start, end));
            i = end.max(after_pub_pos + 4);
            continue;
        }

        let after_opaque_pos = if starts_with_word_kw(after_pub, "opaque") {
            let p = skip_ws_and_comments(bytes, after_pub_pos + 6);
            if p > after_pub_pos + 6 && p < bytes.len() && starts_with_word_kw(&src[p..], "struct")
            {
                p
            } else {
                after_pub_pos
            }
        } else {
            after_pub_pos
        };
        let after_opaque = &src[after_opaque_pos..];

        if starts_with_word_kw(after_pub, "fn") {
            let name_pos = skip_ws_and_comments(bytes, after_pub_pos + 2);
            let name = if name_pos > after_pub_pos + 2 && name_pos < bytes.len() {
                parse_ident(&src[name_pos..])
            } else {
                String::new()
            };
            if !name.is_empty() {
                let end = scan_item_end(src, k);
                let key = format!("fn:{}", name);
                out.decls.insert(key.clone(), src[item_start..end].to_string());
                out.spans.insert(key, (item_start, end));
                i = end.max(name_pos + name.len());
                continue;
            }
        } else if let Some((kind_tag, kw_pos, kw_len)) = if starts_with_word_kw(after_opaque, "struct") {
            Some(("struct", after_opaque_pos, 6usize))
        } else if starts_with_word_kw(after_pub, "enum") {
            Some(("enum", after_pub_pos, 4usize))
        } else if starts_with_word_kw(after_pub, "iface") {
            Some(("iface", after_pub_pos, 5usize))
        } else {
            None
        } {
            let name_pos = skip_ws_and_comments(bytes, kw_pos + kw_len);
            let name = if name_pos > kw_pos + kw_len && name_pos < bytes.len() {
                parse_ident(&src[name_pos..])
            } else {
                String::new()
            };
            if !name.is_empty() {
                let mut j = k;
                let mut depth = 0i32;
                let mut started = false;
                let mut end = bytes.len();
                while j < bytes.len() {
                    let sk3 = skip_non_code(bytes, j);
                    if sk3 != j {
                        j = sk3;
                        continue;
                    }
                    if bytes[j] == b'{' {
                        depth += 1;
                        started = true;
                    } else if bytes[j] == b'}' {
                        depth -= 1;
                        if started && depth == 0 {
                            end = j + 1;
                            break;
                        }
                    }
                    j = next_char_offset(src, j);
                }
                if kind_tag == "struct" {
                    let mut p = skip_ws_and_comments(bytes, end);
                    while p < bytes.len()
                        && (starts_with_word_kw(&src[p..], "inv")
                            || starts_with_word_kw(&src[p..], "model"))
                    {
                        let kw_len2 = if starts_with_word_kw(&src[p..], "inv") {
                            3
                        } else {
                            5
                        };
                        let mut q = p + kw_len2;
                        let mut d_paren = 0i32;
                        let mut d_brace = 0i32;
                        let mut last_code = q;
                        while q < bytes.len() {
                            let sk3 = skip_non_code(bytes, q);
                            if sk3 != q {
                                let is_lit = matches!(bytes[q], b'"' | b'\'');
                                q = sk3;
                                if is_lit {
                                    last_code = q;
                                }
                                continue;
                            }
                            if bytes[q].is_ascii_whitespace() {
                                q += 1;
                                continue;
                            }
                            if d_paren == 0 && d_brace == 0 {
                                let rem = &src[q..];
                                let is_next_clause = starts_with_word_kw(rem, "inv")
                                    || starts_with_word_kw(rem, "model");
                                if is_next_clause || is_top_level_decl_start(src, q) {
                                    break;
                                }
                            }
                            match bytes[q] {
                                b'(' | b'[' => d_paren += 1,
                                b')' | b']' => d_paren = (d_paren - 1).max(0),
                                b'{' => d_brace += 1,
                                b'}' => d_brace = (d_brace - 1).max(0),
                                _ => {}
                            }
                            q = next_char_offset(src, q);
                            last_code = q;
                        }
                        end = last_code;
                        p = skip_ws_and_comments(bytes, end);
                    }
                }
                let key = format!("{}:{}", kind_tag, name);
                out.decls.insert(key.clone(), src[item_start..end].to_string());
                out.spans.insert(key, (item_start, end));
                i = end.max(name_pos + name.len());
                continue;
            }
        } else if let Some((kind_tag, kw_len)) = if starts_with_word_kw(after_pub, "const") {
            Some(("const", 5usize))
        } else if starts_with_word_kw(after_pub, "resource") {
            Some(("resource", 8usize))
        } else if starts_with_word_kw(after_pub, "type") {
            Some(("type", 4usize))
        } else {
            None
        } {
            let name_pos = skip_ws_and_comments(bytes, after_pub_pos + kw_len);
            let name = if name_pos > after_pub_pos + kw_len && name_pos < bytes.len() {
                parse_ident(&src[name_pos..])
            } else {
                String::new()
            };
            if !name.is_empty() {
                let end = scan_statement_end(src, after_pub_pos, kw_len);
                let key = format!("{}:{}", kind_tag, name);
                out.decls.insert(key.clone(), src[item_start..end].to_string());
                out.spans.insert(key, (item_start, end));
                i = end.max(name_pos + name.len());
                continue;
            }
        }

        i = next_char_offset(src, i);
    }

    out
}

fn decl_symbol_label(key: &str) -> &str {
    if let Some(name) = key.strip_prefix("fn:") {
        name
    } else {
        key
    }
}

pub struct WordSourceMergeResult {
    pub merged: String,
    pub conflicts: Vec<String>,
}

pub fn three_way_merge_word_source(
    base_src: &str,
    a_src: &str,
    b_src: &str,
) -> WordSourceMergeResult {
    let ext_base = extract_all_decls(base_src);
    let ext_a = extract_all_decls(a_src);
    let ext_b = extract_all_decls(b_src);

    let mut all_keys: BTreeSet<String> = BTreeSet::new();
    for k in ext_base
        .decls
        .keys()
        .chain(ext_a.decls.keys())
        .chain(ext_b.decls.keys())
    {
        all_keys.insert(k.clone());
    }

    let mut a_changed = Vec::new();
    let mut b_changed = Vec::new();
    let mut conflicts = Vec::new();

    for key in &all_keys {
        let vb = ext_base.decls.get(key);
        let va = ext_a.decls.get(key);
        let vbb = ext_b.decls.get(key);
        let a_mod = va != vb;
        let b_mod = vbb != vb;
        if a_mod && b_mod && va != vbb {
            conflicts.push(decl_symbol_label(key).to_string());
        } else if a_mod {
            a_changed.push(key.clone());
        } else if b_mod {
            b_changed.push(key.clone());
        }
    }

    let mut merged_src = base_src.to_string();

    if conflicts.is_empty() {
        let mut added_headers: BTreeSet<String> = BTreeSet::new();
        let mut removed_headers: BTreeSet<String> = BTreeSet::new();
        for h in ext_a.headers.difference(&ext_base.headers) {
            added_headers.insert(h.clone());
        }
        for h in ext_b.headers.difference(&ext_base.headers) {
            added_headers.insert(h.clone());
        }
        for h in ext_base.headers.difference(&ext_a.headers) {
            if !added_headers.contains(h) {
                removed_headers.insert(h.clone());
            }
        }
        for h in ext_base.headers.difference(&ext_b.headers) {
            if !added_headers.contains(h) {
                removed_headers.insert(h.clone());
            }
        }

        let mut span_edits: Vec<(usize, usize, String)> = Vec::new();
        let mut new_fn_decls: Vec<String> = Vec::new();
        let mut new_other_decls: Vec<String> = Vec::new();

        if !removed_headers.is_empty() {
            let mut rem_left = removed_headers.clone();
            let base_bytes = base_src.as_bytes();
            for (h_text, hs, he) in &ext_base.header_spans {
                if rem_left.remove(h_text) {
                    let mut del_end = *he;
                    if del_end < base_bytes.len() && base_bytes[del_end] == b'\r' {
                        del_end += 1;
                    }
                    if del_end < base_bytes.len() && base_bytes[del_end] == b'\n' {
                        del_end += 1;
                    }
                    span_edits.push((*hs, del_end, String::new()));
                }
            }
        }

        let mut collect_branch = |keys: &[String], source_map: &BTreeMap<String, String>| {
            for key in keys {
                if let Some(&(bs, be)) = ext_base.spans.get(key) {
                    if let Some(new_block) = source_map.get(key) {
                        span_edits.push((bs, be, new_block.clone()));
                    } else {
                        span_edits.push((bs, be, String::new()));
                    }
                } else if let Some(new_block) = source_map.get(key) {
                    if key.starts_with("fn:") {
                        new_fn_decls.push(new_block.clone());
                    } else {
                        new_other_decls.push(new_block.clone());
                    }
                }
            }
        };

        collect_branch(&a_changed, &ext_a.decls);
        collect_branch(&b_changed, &ext_b.decls);

        span_edits.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| b.1.cmp(&a.1)));
        for (s, e, repl) in span_edits {
            if s <= e && e <= merged_src.len() {
                merged_src.replace_range(s..e, &repl);
            }
        }

        if !added_headers.is_empty() {
            let prefix = added_headers.into_iter().collect::<Vec<_>>().join("\n");
            if merged_src.trim().is_empty() {
                merged_src = format!("{}\n", prefix);
            } else {
                merged_src = format!("{}\n{}", prefix, merged_src.trim_start_matches('\n'));
            }
        }

        for new_block in new_other_decls {
            if merged_src.trim().is_empty() {
                merged_src = format!("{}\n", new_block);
            } else {
                let insert_pos = find_after_headers_offset(&merged_src);
                let (head, tail) = merged_src.split_at(insert_pos);
                if head.trim().is_empty() {
                    merged_src = format!("{}\n\n{}\n", new_block, tail.trim_start());
                } else {
                    merged_src = format!(
                        "{}\n\n{}\n\n{}\n",
                        head.trim_end(),
                        new_block,
                        tail.trim_start()
                    );
                }
            }
        }

        for new_block in new_fn_decls {
            if merged_src.trim().is_empty() {
                merged_src = format!("{}\n", new_block);
            } else {
                merged_src = format!("{}\n\n{}\n", merged_src.trim_end(), new_block);
            }
        }
    }

    WordSourceMergeResult {
        merged: merged_src,
        conflicts,
    }
}

fn find_after_headers_offset(src: &str) -> usize {
    let ext = extract_all_decls(src);
    ext.header_spans.iter().map(|(_, _, e)| *e).max().unwrap_or(0)
}

fn map_program_hashes(p: &ast::Program) -> (BTreeMap<String, String>, BTreeMap<String, String>) {
    let mut ch_b = BTreeMap::new();
    for f in &p.functions {
        ch_b.insert(f.name.clone(), contract_hash(f));
    }
    let mut ph = BTreeMap::new();
    for f in &p.functions {
        ph.insert(f.name.clone(), proof_unit_hash(f, p));
    }
    (ch_b, ph)
}

fn handle_load_error(err: LoadError, file: &str, agent_fmt: bool) -> ! {
    match err {
        LoadError::Io(msg) => {
            emit_error(
                agent_fmt,
                "E_IO",
                None,
                Some(file),
                None,
                None,
                None,
                &msg,
                Some("verify the file path exists and is readable"),
            );
            process::exit(4);
        }
        LoadError::Parse(msg) => {
            let (line, col) = extract_line_col(&msg);
            emit_error(
                agent_fmt,
                "E_PARSE",
                None,
                Some(file),
                line,
                col,
                None,
                &msg,
                Some("fix the syntax error in the WORD source file at the reported line and column"),
            );
            process::exit(2);
        }
    }
}

fn load_single_for_parallel(file: &str, target: &str, agent_fmt: bool) -> ast::Program {
    match load::single_file(file, target, None) {
        Ok(Some(loaded)) => loaded.ws.crates["root"].own_program.clone(),
        Ok(None) => match load_program_with_imports(file) {
            Ok((p, _)) => p,
            Err(e) => handle_load_error(e, file, agent_fmt),
        },
        Err(e) => {
            emit_pkg_error(&e, agent_fmt);
            process::exit(2);
        }
    }
}

pub fn run_parallel_op(
    base_p: &str,
    a_p: &str,
    b_p: &str,
    merge_out: Option<&str>,
    agent_fmt: bool,
) {
    let t0 = Instant::now();
    let target = link::host_target().unwrap_or("linux-x64");
    let base = load_single_for_parallel(base_p, target, agent_fmt);
    let prog_a = load_single_for_parallel(a_p, target, agent_fmt);
    let prog_b = load_single_for_parallel(b_p, target, agent_fmt);

    let (base_c, base_p_h) = map_program_hashes(&base);
    let (a_c, a_p_h) = map_program_hashes(&prog_a);
    let (b_c, b_p_h) = map_program_hashes(&prog_b);

    let mut all_fns = BTreeSet::new();
    for k in base_p_h.keys().chain(a_p_h.keys()).chain(b_p_h.keys()) {
        all_fns.insert(k.clone());
    }

    let mut a_changed = Vec::new();
    let mut b_changed = Vec::new();
    let mut conflicts = Vec::new();
    let mut contract_changes = Vec::new();

    for name in &all_fns {
        let b_ph = base_p_h.get(name);
        let a_ph = a_p_h.get(name);
        let bb_ph = b_p_h.get(name);
        let a_mod = a_ph != b_ph;
        let b_mod = bb_ph != b_ph;
        if a_mod && b_mod && a_ph != bb_ph {
            conflicts.push(name.clone());
        } else if a_mod {
            a_changed.push(name.clone());
            if a_c.get(name) != base_c.get(name) {
                contract_changes.push(format!("agent_a:{}", name));
            }
        } else if b_mod {
            b_changed.push(name.clone());
            if b_c.get(name) != base_c.get(name) {
                contract_changes.push(format!("agent_b:{}", name));
            }
        }
    }

    let src_base = fs::read_to_string(base_p).unwrap_or_default();
    let src_a = fs::read_to_string(a_p).unwrap_or_default();
    let src_b = fs::read_to_string(b_p).unwrap_or_default();
    let src_merge = three_way_merge_word_source(&src_base, &src_a, &src_b);
    let decls_base = extract_all_decls(&src_base).decls;
    for (agent, src, changed) in [("agent_a", &src_a, &mut a_changed), ("agent_b", &src_b, &mut b_changed)] {
        let decls = extract_all_decls(src).decls;
        let keys: BTreeSet<&String> = decls_base.keys().chain(decls.keys()).collect();
        for key in keys {
            let is_item = key.starts_with("drop:") || key.starts_with("extern:");
            if is_item && decls_base.get(key) != decls.get(key) && !changed.contains(key) {
                changed.push(key.clone());
                if key.starts_with("extern:") {
                    contract_changes.push(format!("{}:{}", agent, key));
                }
            }
        }
    }

    for c in &src_merge.conflicts {
        if !conflicts.contains(c) {
            conflicts.push(c.clone());
        }
    }

    let mut merged_written = false;
    if let Some(out_file) = merge_out {
        if !conflicts.is_empty() {
            let msg = format!(
                "concurrent edits conflict on declarations: {}",
                conflicts.join(", ")
            );
            if agent_fmt {
                println!(
                    "{{\"ok\": false, \"status\": \"conflict\", \"code\": \"E_MERGE_CONFLICT\", \"crate\": null, \"file\": {}, \"line\": null, \"col\": null, \"fn\": null, \"message\": {}, \"conflicts\": {}, \"counterexample\": null, \"fix_hint\": \"resolve conflicting edits on the same symbol before merging\"}}",
                    json_str(out_file),
                    json_str(&msg),
                    json_str_array(conflicts.iter().map(String::as_str)),
                );
            } else {
                eprintln!("[E_MERGE_CONFLICT] {}", msg);
            }
            process::exit(1);
        }

        if let Some(parent) = Path::new(out_file).parent() {
            if !parent.as_os_str().is_empty() {
                if let Err(e) = fs::create_dir_all(parent) {
                    emit_error(
                        agent_fmt,
                        "E_IO",
                        None,
                        Some(out_file),
                        None,
                        None,
                        None,
                        &format!("failed to create output directory: {}", e),
                        None,
                    );
                    process::exit(4);
                }
            }
        }
        if let Err(e) = fs::write(out_file, &src_merge.merged) {
            emit_error(
                agent_fmt,
                "E_IO",
                None,
                Some(out_file),
                None,
                None,
                None,
                &e.to_string(),
                None,
            );
            process::exit(4);
        }

        let req = single::Request {
            file: out_file,
            target,
            std_dir: None,
            use_cache: true,
            link: false,
            export_pub: false,
        };
        match single::check(&req) {
            Ok(_) => {
                merged_written = true;
            }
            Err(single::Failure::Parse(msg)) => {
                handle_load_error(LoadError::Parse(msg), out_file, agent_fmt);
            }
            Err(single::Failure::Io(msg)) => {
                handle_load_error(LoadError::Io(msg), out_file, agent_fmt);
            }
            Err(single::Failure::Pkg(e)) => {
                emit_pkg_error(&e, agent_fmt);
                process::exit(2);
            }
            Err(single::Failure::Rejected { diagnostics, .. }) => {
                let has_cap = diagnostics
                    .iter()
                    .any(|d| d.code == "E_CAP_BUDGET_EXCEEDED");
                if agent_fmt {
                    let diags: Vec<String> = diagnostics.iter().map(diag_to_json).collect();
                    println!(
                        "{{\"ok\": false, \"status\": \"merge_verify_failed\", \"diagnostics\": [{}]}}",
                        diags.join(", ")
                    );
                } else {
                    eprintln!(
                        "MERGE VERIFICATION FAILED ({} error(s)):",
                        diagnostics.len()
                    );
                    for d in &diagnostics {
                        emit_human_diag(d);
                    }
                }
                process::exit(if has_cap { 3 } else { 1 });
            }
        }
    }

    let elapsed_us = t0.elapsed().as_micros();
    let mergeable = conflicts.is_empty() && contract_changes.is_empty();
    let ok = conflicts.is_empty();
    let status = if merged_written {
        "merged_and_proven"
    } else if !conflicts.is_empty() {
        "conflict"
    } else if mergeable {
        "auto_mergeable"
    } else {
        "needs_reverify"
    };

    if agent_fmt {
        println!(
            "{{\"ok\": {}, \"status\": {}, \"parallel_safe\": {}, \"merged_verified\": {}, \"agent_a_units\": {}, \"agent_b_units\": {}, \"conflicts\": {}, \"contract_breaks\": {}, \"elapsed_us\": {}}}",
            ok,
            json_str(status),
            mergeable,
            merged_written,
            json_str_array(a_changed.iter().map(String::as_str)),
            json_str_array(b_changed.iter().map(String::as_str)),
            json_str_array(conflicts.iter().map(String::as_str)),
            json_str_array(contract_changes.iter().map(String::as_str)),
            elapsed_us
        );
    } else {
        println!(
            "PARALLEL {} ({}µs) | safe={} | merged_proven={} | agent_a={:?} | agent_b={:?} | conflicts={:?} | contract_changes={:?}",
            if merge_out.is_some() { "MERGE" } else { "CHECK" },
            elapsed_us,
            mergeable,
            merged_written,
            a_changed,
            b_changed,
            conflicts,
            contract_changes
        );
    }
    if !conflicts.is_empty() {
        process::exit(1);
    }
}

fn collect_workspace_rel_files(
    root: &Path,
    cur: &Path,
    out: &mut BTreeSet<PathBuf>,
) -> Result<(), String> {
    let rd = fs::read_dir(cur)
        .map_err(|e| format!("failed to read directory '{}': {}", cur.display(), e))?;
    let mut entries: Vec<PathBuf> = Vec::new();
    for entry_res in rd {
        let entry = entry_res
            .map_err(|e| format!("failed to read entry in '{}': {}", cur.display(), e))?;
        entries.push(entry.path());
    }
    entries.sort();
    for p in entries {
        if let Some(name) = p.file_name().and_then(|n| n.to_str()) {
            if matches!(name, ".wordcache" | "target" | ".git") {
                continue;
            }
        }
        let meta = fs::symlink_metadata(&p)
            .map_err(|e| format!("failed to inspect '{}': {}", p.display(), e))?;
        if meta.file_type().is_symlink() {
            return Err(format!(
                "refusing to follow symlink '{}' during workspace parallel-merge",
                p.display()
            ));
        }
        if meta.file_type().is_dir() {
            collect_workspace_rel_files(root, &p, out)?;
        } else if meta.file_type().is_file() {
            let is_word = p.extension().and_then(|e| e.to_str()) == Some("word");
            let is_manifest = p.file_name().and_then(|n| n.to_str()) == Some("Word.toml");
            if is_word || is_manifest {
                if let Ok(rel) = p.strip_prefix(root) {
                    out.insert(rel.to_path_buf());
                }
            }
        }
    }
    Ok(())
}

fn read_opt_file(root: &Path, rel: &Path) -> Result<Option<String>, String> {
    let full = root.join(rel);
    match fs::symlink_metadata(&full) {
        Ok(meta) => {
            if meta.file_type().is_symlink() {
                return Err(format!(
                    "refusing to read symlink '{}'",
                    full.display()
                ));
            }
            if !meta.file_type().is_file() {
                return Ok(None);
            }
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(format!("failed to inspect '{}': {}", full.display(), e)),
    }
    fs::read_to_string(&full)
        .map(Some)
        .map_err(|e| format!("failed to read {}: {}", full.display(), e))
}

/// Workspace-wide 3-way parallel merge (`wordc ws parallel-merge <base_dir> <a_dir> <b_dir> -o <out_dir>`).
pub fn run_ws_parallel_merge(
    base_dir: &Path,
    a_dir: &Path,
    b_dir: &Path,
    out_dir: &Path,
    agent_fmt: bool,
    std_dir: Option<&Path>,
) {
    let t0 = Instant::now();

    for (label, d) in [("base_dir", base_dir), ("a_dir", a_dir), ("b_dir", b_dir)] {
        match fs::symlink_metadata(d) {
            Ok(meta) if meta.file_type().is_symlink() => {
                emit_error(
                    agent_fmt,
                    "E_IO",
                    None,
                    Some(&d.display().to_string()),
                    None,
                    None,
                    None,
                    &format!("{} '{}' is a symlink; refusing to follow symlinks", label, d.display()),
                    Some("pass three real workspace directories without symlinks"),
                );
                process::exit(4);
            }
            Ok(meta) if meta.file_type().is_dir() => {}
            _ => {
                emit_error(
                    agent_fmt,
                    "E_IO",
                    None,
                    Some(&d.display().to_string()),
                    None,
                    None,
                    None,
                    &format!("{} '{}' does not exist or is not a directory", label, d.display()),
                    Some("pass three existing workspace directories: <base_dir> <a_dir> <b_dir>"),
                );
                process::exit(4);
            }
        }
    }

    let mut rel_paths: BTreeSet<PathBuf> = BTreeSet::new();
    for d in [base_dir, a_dir, b_dir] {
        if let Err(e) = collect_workspace_rel_files(d, d, &mut rel_paths) {
            emit_error(
                agent_fmt,
                "E_IO",
                None,
                Some(&d.display().to_string()),
                None,
                None,
                None,
                &e,
                Some("ensure all workspace directories are readable and contain no symlinks"),
            );
            process::exit(4);
        }
    }

    let mut merged_files: BTreeMap<PathBuf, String> = BTreeMap::new();
    let mut a_changed_files: Vec<String> = Vec::new();
    let mut b_changed_files: Vec<String> = Vec::new();
    let mut conflicts: Vec<String> = Vec::new();

    for rel in &rel_paths {
        let rel_str = rel.to_string_lossy().replace('\\', "/");
        let base_c = match read_opt_file(base_dir, rel) {
            Ok(v) => v,
            Err(e) => {
                emit_error(agent_fmt, "E_IO", None, Some(&rel_str), None, None, None, &e, None);
                process::exit(4);
            }
        };
        let a_c = match read_opt_file(a_dir, rel) {
            Ok(v) => v,
            Err(e) => {
                emit_error(agent_fmt, "E_IO", None, Some(&rel_str), None, None, None, &e, None);
                process::exit(4);
            }
        };
        let b_c = match read_opt_file(b_dir, rel) {
            Ok(v) => v,
            Err(e) => {
                emit_error(agent_fmt, "E_IO", None, Some(&rel_str), None, None, None, &e, None);
                process::exit(4);
            }
        };

        if a_c == b_c {
            if a_c != base_c {
                a_changed_files.push(rel_str.clone());
                b_changed_files.push(rel_str);
            }
            if let Some(content) = a_c {
                merged_files.insert(rel.clone(), content);
            }
            continue;
        }
        if a_c == base_c {
            b_changed_files.push(rel_str);
            if let Some(content) = b_c {
                merged_files.insert(rel.clone(), content);
            }
            continue;
        }
        if b_c == base_c {
            a_changed_files.push(rel_str);
            if let Some(content) = a_c {
                merged_files.insert(rel.clone(), content);
            }
            continue;
        }

        // Both A and B changed this file differently!
        let is_word = rel.extension().and_then(|e| e.to_str()) == Some("word");
        if is_word {
            match (&base_c, &a_c, &b_c) {
                (Some(bs), Some(asrc), Some(bsrc)) => {
                    let res = three_way_merge_word_source(bs, asrc, bsrc);
                    if !res.conflicts.is_empty() {
                        for sym in res.conflicts {
                            conflicts.push(format!("{}:{}", rel_str, sym));
                        }
                    } else {
                        a_changed_files.push(rel_str.clone());
                        b_changed_files.push(rel_str);
                        merged_files.insert(rel.clone(), res.merged);
                    }
                }
                (None, Some(asrc), Some(bsrc)) => {
                    let res = three_way_merge_word_source("", asrc, bsrc);
                    if !res.conflicts.is_empty() {
                        for sym in res.conflicts {
                            conflicts.push(format!("{}:{}", rel_str, sym));
                        }
                    } else {
                        a_changed_files.push(rel_str.clone());
                        b_changed_files.push(rel_str);
                        merged_files.insert(rel.clone(), res.merged);
                    }
                }
                _ => {
                    // One side deleted the file while the other modified it.
                    conflicts.push(format!("{}:<file>", rel_str));
                }
            }
        } else {
            // Conflicting Word.toml edits fail closed.
            conflicts.push(format!("{}:manifest", rel_str));
        }
    }

    if !conflicts.is_empty() {
        let msg = format!(
            "workspace parallel-merge conflict on: {}",
            conflicts.join(", ")
        );
        if agent_fmt {
            println!(
                "{{\"ok\": false, \"status\": \"conflict\", \"code\": \"E_MERGE_CONFLICT\", \"crate\": null, \"file\": null, \"line\": null, \"col\": null, \"fn\": null, \"message\": {}, \"conflicts\": {}, \"counterexample\": null, \"fix_hint\": \"resolve conflicting edits on the reported file:symbol pairs before re-running ws parallel-merge\"}}",
                json_str(&msg),
                json_str_array(conflicts.iter().map(String::as_str)),
            );
        } else {
            eprintln!("[E_MERGE_CONFLICT] {}", msg);
        }
        process::exit(1);
    }

    // Write merged workspace to `out_dir`, rejecting any symlinks fail-closed.
    match fs::symlink_metadata(out_dir) {
        Ok(meta) if meta.file_type().is_symlink() => {
            emit_error(
                agent_fmt,
                "E_IO",
                None,
                Some(&out_dir.display().to_string()),
                None,
                None,
                None,
                &format!(
                    "refusing to write to symlink output directory '{}'",
                    out_dir.display()
                ),
                Some("specify a non-symlink output directory for ws parallel-merge"),
            );
            process::exit(4);
        }
        Ok(_) => {}
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
        Err(e) => {
            emit_error(
                agent_fmt,
                "E_IO",
                None,
                Some(&out_dir.display().to_string()),
                None,
                None,
                None,
                &format!("failed to inspect out_dir: {}", e),
                None,
            );
            process::exit(4);
        }
    }
    if let Err(e) = fs::create_dir_all(out_dir) {
        emit_error(
            agent_fmt,
            "E_IO",
            None,
            Some(&out_dir.display().to_string()),
            None,
            None,
            None,
            &format!("failed to create out_dir: {}", e),
            None,
        );
        process::exit(4);
    }
    for (rel, content) in &merged_files {
        let mut cur = out_dir.to_path_buf();
        for comp in rel.components() {
            cur.push(comp);
            match fs::symlink_metadata(&cur) {
                Ok(meta) if meta.file_type().is_symlink() => {
                    emit_error(
                        agent_fmt,
                        "E_IO",
                        None,
                        Some(&cur.display().to_string()),
                        None,
                        None,
                        None,
                        &format!(
                            "refusing to write through symlink '{}' in output directory",
                            cur.display()
                        ),
                        Some("remove symlinks from the output directory before running ws parallel-merge"),
                    );
                    process::exit(4);
                }
                Ok(_) => {}
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => break,
                Err(e) => {
                    emit_error(
                        agent_fmt,
                        "E_IO",
                        None,
                        Some(&cur.display().to_string()),
                        None,
                        None,
                        None,
                        &format!("failed to inspect output path '{}': {}", cur.display(), e),
                        None,
                    );
                    process::exit(4);
                }
            }
        }
        let dst = out_dir.join(rel);
        if let Some(parent) = dst.parent() {
            if let Err(e) = fs::create_dir_all(parent) {
                emit_error(
                    agent_fmt,
                    "E_IO",
                    None,
                    Some(&dst.display().to_string()),
                    None,
                    None,
                    None,
                    &format!("failed to create directory: {}", e),
                    None,
                );
                process::exit(4);
            }
        }
        if let Ok(meta) = fs::symlink_metadata(&dst) {
            if meta.file_type().is_symlink() {
                emit_error(
                    agent_fmt,
                    "E_IO",
                    None,
                    Some(&dst.display().to_string()),
                    None,
                    None,
                    None,
                    &format!("refusing to overwrite symlink '{}'", dst.display()),
                    Some("remove symlinks from the output directory before running ws parallel-merge"),
                );
                process::exit(4);
            }
        }
        if let Err(e) = fs::write(&dst, content) {
            emit_error(
                agent_fmt,
                "E_IO",
                None,
                Some(&dst.display().to_string()),
                None,
                None,
                None,
                &format!("failed to write merged file: {}", e),
                None,
            );
            process::exit(4);
        }
    }

    // Immediately verify the merged workspace with `ws verify` to prove `"merged_and_proven"`!
    let std_root = match load::std_root(base_dir, std_dir) {
        Ok(r) => r,
        Err(e) => {
            emit_pkg_error(&e, agent_fmt);
            process::exit(2);
        }
    };
    let graph = match WorkspaceGraph::load_for_target(out_dir, "linux-x64", std_root.as_deref()) {
        Ok(g) => g,
        Err(e) => {
            emit_pkg_error(&e, agent_fmt);
            process::exit(2);
        }
    };

    let jobs = default_jobs();
    let mut verified_crates: BTreeSet<String> = BTreeSet::new();
    let mut all_diagnostics: Vec<word_verify::Diagnostic> = Vec::new();
    let mut total_fns = 0usize;
    let mut total_verify_us = 0u128;

    // Verify EVERY crate on EVERY declared target it supports across all 8 WORD v2.0 targets
    // (using CrateProofCache per (crate, target) so repeated proofs stay fast and target-isolated).
    for &target in ALL_TARGETS {
        let mut to_verify = Vec::new();
        for cname in &graph.topo_order {
            let spec = &graph.crates[cname];
            if !spec.supports_target(target) {
                continue;
            }
            match graph.transitive_closure(cname) {
                Ok(closure) => {
                    if closure
                        .iter()
                        .all(|c| graph.crate_supports_target(c, target))
                    {
                        to_verify.push(cname.clone());
                    } else if spec.targets.is_some() {
                        // Crate explicitly declares `target`, yet a dependency does not support it -> fail-closed!
                        let bad_dep = closure
                            .iter()
                            .find(|c| !graph.crate_supports_target(c, target))
                            .cloned()
                            .unwrap_or_else(|| cname.clone());
                        let dep_spec = &graph.crates[&bad_dep];
                        let supported = dep_spec
                            .targets
                            .as_ref()
                            .map(|t| t.iter().cloned().collect::<Vec<_>>().join(", "))
                            .unwrap_or_else(|| "all".to_string());
                        emit_error(
                            agent_fmt,
                            "E_TARGET_UNSUPPORTED",
                            Some(cname),
                            Some(&spec.manifest_path.display().to_string()),
                            None,
                            None,
                            None,
                            &format!(
                                "crate '{}' declares target '{}' but depends on '{}' which only supports [{}]",
                                cname, target, bad_dep, supported
                            ),
                            Some(&format!(
                                "either remove \"{}\" from `{}` targets or add \"{}\" to `{}` targets",
                                target, cname, target, bad_dep
                            )),
                        );
                        process::exit(2);
                    }
                }
                Err(e) => {
                    emit_pkg_error(&e, agent_fmt);
                    process::exit(2);
                }
            }
        }
        if to_verify.is_empty() {
            continue;
        }
        let ws = match ResolvedWorkspace::load_for_target(out_dir, target, std_root.as_deref()) {
            Ok(w) => w,
            Err(e) => {
                emit_pkg_error(&e, agent_fmt);
                process::exit(2);
            }
        };
        let summary = verify_workspace_crates(&ws, &to_verify, target, jobs, true);
        total_verify_us += summary.total_verify_us;
        for r in summary.results {
            verified_crates.insert(r.crate_name);
            total_fns += r.functions_verified;
            all_diagnostics.extend(r.diagnostics);
        }
    }

    if !all_diagnostics.is_empty() {
        let has_cap = all_diagnostics
            .iter()
            .any(|d| d.code == "E_CAP_BUDGET_EXCEEDED");
        if agent_fmt {
            let diags: Vec<String> = all_diagnostics.iter().map(diag_to_json).collect();
            println!(
                "{{\"ok\": false, \"status\": \"merge_verify_failed\", \"output_dir\": {}, \"diagnostics\": [{}]}}",
                json_str(&out_dir.display().to_string()),
                diags.join(", "),
            );
        } else {
            eprintln!(
                "WS PARALLEL-MERGE VERIFICATION FAILED ({} error(s)):",
                all_diagnostics.len()
            );
            for d in &all_diagnostics {
                emit_human_diag(d);
            }
        }
        process::exit(if has_cap { 3 } else { 1 });
    }

    // Fail-closed: EVERY workspace crate MUST have been verified on at least one valid target.
    let unverified: Vec<String> = graph
        .topo_order
        .iter()
        .filter(|c| !verified_crates.contains(*c))
        .cloned()
        .collect();
    if !unverified.is_empty() {
        let msg = format!(
            "workspace crate(s) had 0 verifiable targets: {}",
            unverified.join(", ")
        );
        emit_error(
            agent_fmt,
            "E_TARGET_UNSUPPORTED",
            Some(&unverified[0]),
            None,
            None,
            None,
            None,
            &msg,
            Some(&format!(
                "ensure every crate and its dependency closure share at least one supported target ({})",
                ALL_TARGETS_LIST
            )),
        );
        process::exit(2);
    }

    let elapsed_us = t0.elapsed().as_micros();
    if agent_fmt {
        println!(
            "{{\"ok\": true, \"status\": \"merged_and_proven\", \"merged_verified\": true, \"output_dir\": {}, \"files_merged\": {}, \"crates_verified\": {}, \"functions_verified\": {}, \"agent_a_files\": {}, \"agent_b_files\": {}, \"conflicts\": [], \"verify_us\": {}, \"elapsed_us\": {}}}",
            json_str(&out_dir.display().to_string()),
            merged_files.len(),
            verified_crates.len(),
            total_fns,
            json_str_array(a_changed_files.iter().map(String::as_str)),
            json_str_array(b_changed_files.iter().map(String::as_str)),
            total_verify_us,
            elapsed_us,
        );
    } else {
        println!(
            "WS PARALLEL MERGE PROVEN ({}µs) | out={} | files={} | crates_verified={} | fns={} | verify={}µs",
            elapsed_us,
            out_dir.display(),
            merged_files.len(),
            verified_crates.len(),
            total_fns,
            total_verify_us,
        );
    }
}

#[cfg(test)]
mod tests {
    use super::{extract_all_decls, three_way_merge_word_source};

    #[test]
    fn test_extract_all_decls_skips_line_and_block_comments_after_eff() {
        let src = r#"pub fn logged(x: i64) -> i64
  eff { io } // trailing line comment
  /* block comment { with braces } */
  req x >= 0
  // comment before body
{
  io.println(x)
  ret x
}
"#;
        let ext = extract_all_decls(src);
        let decl = ext.decls.get("fn:logged").expect("fn:logged extracted");
        assert!(decl.contains("io.println(x)"), "truncated decl: {}", decl);
        assert!(decl.contains("ret x"), "truncated decl: {}", decl);
        assert!(decl.trim_end().ends_with('}'), "decl must include closing brace: {}", decl);
    }

    #[test]
    fn test_header_deletion_exact_line_match() {
        let base = "use math_extra::foo\nuse math\n\npub fn f() -> i64 {\n  ret 1\n}\n";
        let a = "use math_extra::foo\n\npub fn f() -> i64 {\n  ret 2\n}\n";
        let b = "use math_extra::foo\nuse math\n\npub fn f() -> i64 {\n  ret 1\n}\n\npub fn g() -> i64 {\n  ret 3\n}\n";
        let res = three_way_merge_word_source(base, a, b);
        assert!(res.conflicts.is_empty(), "unexpected conflicts: {:?}", res.conflicts);
        assert!(
            res.merged.lines().any(|l| l.trim() == "use math_extra::foo"),
            "use math_extra::foo must not be corrupted! got:\n{}",
            res.merged
        );
        assert!(
            !res.merged.lines().any(|l| l.trim() == "use math"),
            "use math must be removed! got:\n{}",
            res.merged
        );
    }
}

