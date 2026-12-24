use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process;
use std::time::Instant;

use word_ast::ast;
use word_hash::{contract_hash, proof_unit_hash, ProofCache};
use word_pkg::graph::WorkspaceGraph;
use word_pkg::resolve::ResolvedWorkspace;
use word_verify::Verifier;

use crate::json::{
    diag_to_json, emit_error, emit_human_diag, emit_pkg_error, extract_line_col, json_str,
    json_str_array,
};
use crate::pipeline;
use crate::ws::{default_jobs, verify_workspace_crates, ALL_TARGETS, ALL_TARGETS_LIST};
use crate::load;
use crate::{load_program_with_imports, LoadError};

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

fn scan_statement_end(bytes: &[u8], start: usize) -> usize {
    let mut j = start;
    let mut paren = 0i32;
    let mut bracket = 0i32;
    let mut brace = 0i32;
    while j < bytes.len() {
        let sk = skip_non_code(bytes, j);
        if sk != j {
            j = sk;
            continue;
        }
        match bytes[j] {
            b'(' => paren += 1,
            b')' => paren -= 1,
            b'[' => bracket += 1,
            b']' => bracket -= 1,
            b'{' => brace += 1,
            b'}' => brace -= 1,
            b';' if paren <= 0 && bracket <= 0 && brace <= 0 => return j + 1,
            b'\n' if paren <= 0 && bracket <= 0 && brace <= 0 => return j,
            _ => {}
        }
        j += 1;
    }
    bytes.len()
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
                    let after = &src[skip_ws_and_comments(bytes, j + 1)..];
                    if after.starts_with('{')
                        || starts_with_word_kw(after, "req")
                        || starts_with_word_kw(after, "ens")
                        || starts_with_word_kw(after, "eff")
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
        j += 1;
    }
    bytes.len()
}

/// Keys an `extern "C"` item: a definition shares the `fn:` namespace, a single
/// declaration is `extern:<name>`, and a block is one unit keyed by its ordinal.
fn extern_decl_unit(src: &str, start: usize, item: &str, blocks: &mut usize) -> (String, usize) {
    let bytes = src.as_bytes();
    let item_start = start + src[start..].find(item).unwrap_or(0);
    let abi_start = skip_ws_and_comments(bytes, item_start + "extern".len());
    let after_abi = skip_ws_and_comments(bytes, skip_non_code(bytes, abi_start));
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
            j += 1;
        }
        let key = format!("extern:block#{}", *blocks);
        *blocks += 1;
        return (key, j);
    }
    let name = parse_ident(rest.strip_prefix("fn").unwrap_or(rest).trim_start());
    let end = scan_item_end(src, start);
    let is_definition = src[..end].ends_with('}');
    let kind = if is_definition { "fn" } else { "extern" };
    (format!("{}:{}", kind, name), end)
}

#[derive(Debug, Clone, Default)]
pub struct ExtractedDecls {
    /// Deterministic map of declaration key -> exact source block.
    /// Keys: `fn:<name>`, `struct:<name>`, `enum:<name>`, `resource:<name>`, `const:<name>`,
    /// `type:<name>`, `drop:<type>`, `extern:<name>`, `extern:block#<n>`
    pub decls: BTreeMap<String, String>,
    /// Ordered unique `use` / `import` header lines.
    pub headers: BTreeSet<String>,
}

/// Extracts all top-level WORD declarations (including `pub` items) deterministically.
pub fn extract_all_decls(src: &str) -> ExtractedDecls {
    let mut out = ExtractedDecls::default();
    let bytes = src.as_bytes();
    let mut i = 0usize;
    let mut extern_blocks = 0usize;

    while i < bytes.len() {
        let sk = skip_non_code(bytes, i);
        if sk != i {
            i = sk;
            continue;
        }

        let at_line_start = i == 0 || bytes[i - 1] == b'\n';
        if !at_line_start {
            i += 1;
            continue;
        }

        // Allow leading spaces/tabs on top-level lines
        let line_start = i;
        let mut k = i;
        while k < bytes.len() && (bytes[k] == b' ' || bytes[k] == b'\t') {
            k += 1;
        }
        if k >= bytes.len() {
            break;
        }
        let sk2 = skip_non_code(bytes, k);
        if sk2 != k {
            i = sk2;
            continue;
        }

        let slice = &src[k..];
        if starts_with_word_kw(slice, "use") || starts_with_word_kw(slice, "import") {
            let end = scan_statement_end(bytes, k);
            let line = src[line_start..end].trim().to_string();
            if !line.is_empty() {
                out.headers.insert(line);
            }
            i = end;
            continue;
        }

        let after_pub = if let Some(rest) = slice.strip_prefix("pub") {
            let trimmed = rest.trim_start_matches([' ', '\t']);
            if trimmed.len() < rest.len() {
                trimmed
            } else {
                slice
            }
        } else {
            slice
        };

        if starts_with_word_kw(after_pub, "extern") {
            let (key, end) = extern_decl_unit(src, k, after_pub, &mut extern_blocks);
            out.decls.insert(key, src[line_start..end].to_string());
            i = end;
            continue;
        }

        if starts_with_word_kw(after_pub, "drop") {
            let mut rest = after_pub[4..].trim_start();
            if rest.starts_with('<') {
                let mut d = 0usize;
                let mut pos = 0usize;
                for (idx, ch) in rest.char_indices() {
                    if ch == '<' {
                        d += 1;
                    } else if ch == '>' {
                        d -= 1;
                        if d == 0 {
                            pos = idx + 1;
                            break;
                        }
                    }
                }
                rest = rest[pos..].trim_start();
            }
            let name = parse_ident(rest);
            if !name.is_empty() {
                let end = scan_item_end(src, k);
                out.decls
                    .insert(format!("drop:{}", name), src[line_start..end].to_string());
                i = end;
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
                j += 1;
            }
            let norm_header = src[k..header_end]
                .split_whitespace()
                .collect::<Vec<_>>()
                .join(" ");
            let mut key = format!("impl:{}", norm_header);
            if out.decls.contains_key(&key) {
                let mut n = 2usize;
                while out.decls.contains_key(&format!("{}#{}", key, n)) {
                    n += 1;
                }
                key = format!("{}#{}", key, n);
            }
            out.decls.insert(key, src[line_start..end].to_string());
            i = end;
            continue;
        }

        let after_opaque = if let Some(rest) = after_pub.strip_prefix("opaque") {
            let trimmed = rest.trim_start_matches([' ', '\t']);
            if trimmed.len() < rest.len() {
                trimmed
            } else {
                after_pub
            }
        } else {
            after_pub
        };

        if let Some(rest) = after_pub.strip_prefix("fn ") {
            let name = parse_ident(rest.trim_start());
            if !name.is_empty() {
                let end = scan_item_end(src, k);
                out.decls
                    .insert(format!("fn:{}", name), src[line_start..end].to_string());
                i = end;
                continue;
            }
        } else if let Some((kind_tag, rest)) = after_opaque
            .strip_prefix("struct ")
            .map(|r| ("struct", r))
            .or_else(|| after_pub.strip_prefix("enum ").map(|r| ("enum", r)))
            .or_else(|| after_pub.strip_prefix("iface ").map(|r| ("iface", r)))
        {
            let name = parse_ident(rest.trim_start());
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
                    j += 1;
                }
                if kind_tag == "struct" {
                    let mut p = skip_ws_and_comments(bytes, end);
                    while p < bytes.len()
                        && (starts_with_word_kw(&src[p..], "inv")
                            || starts_with_word_kw(&src[p..], "model"))
                    {
                        let kw_len = if starts_with_word_kw(&src[p..], "inv") {
                            3
                        } else {
                            5
                        };
                        let mut q = p + kw_len;
                        let mut d_paren = 0i32;
                        let mut d_brace = 0i32;
                        let mut last_code = q;
                        while q < bytes.len() {
                            let sk3 = skip_non_code(bytes, q);
                            if sk3 != q {
                                q = sk3;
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
                                let is_top_decl = starts_with_word_kw(rem, "pub")
                                    || starts_with_word_kw(rem, "opaque")
                                    || starts_with_word_kw(rem, "fn")
                                    || starts_with_word_kw(rem, "struct")
                                    || starts_with_word_kw(rem, "enum")
                                    || starts_with_word_kw(rem, "iface")
                                    || starts_with_word_kw(rem, "impl")
                                    || starts_with_word_kw(rem, "drop")
                                    || starts_with_word_kw(rem, "const")
                                    || starts_with_word_kw(rem, "resource")
                                    || starts_with_word_kw(rem, "type")
                                    || starts_with_word_kw(rem, "extern")
                                    || starts_with_word_kw(rem, "use")
                                    || starts_with_word_kw(rem, "import");
                                if is_next_clause || is_top_decl {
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
                            q += 1;
                            last_code = q;
                        }
                        end = last_code;
                        p = skip_ws_and_comments(bytes, end);
                    }
                }
                out.decls.insert(
                    format!("{}:{}", kind_tag, name),
                    src[line_start..end].to_string(),
                );
                i = end;
                continue;
            }
        } else if let Some((kind_tag, rest)) = after_pub
            .strip_prefix("const ")
            .map(|r| ("const", r))
            .or_else(|| after_pub.strip_prefix("resource ").map(|r| ("resource", r)))
            .or_else(|| after_pub.strip_prefix("type ").map(|r| ("type", r)))
        {
            let name = parse_ident(rest.trim_start());
            if !name.is_empty() {
                let end = scan_statement_end(bytes, k);
                out.decls.insert(
                    format!("{}:{}", kind_tag, name),
                    src[line_start..end].to_string(),
                );
                i = end;
                continue;
            }
        }

        i += 1;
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

/// Deterministic declaration-level 3-way merge on raw WORD source text.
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
        // Merge `use` / `import` header additions & deletions cleanly.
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
        if !removed_headers.is_empty() {
            let mut removed_set: BTreeSet<&str> =
                removed_headers.iter().map(|h| h.trim()).collect();
            let trailing_nl = merged_src.ends_with('\n');
            let mut kept_lines: Vec<&str> = Vec::new();
            for line in merged_src.lines() {
                if removed_set.remove(line.trim()) {
                    continue;
                }
                kept_lines.push(line);
            }
            merged_src = kept_lines.join("\n");
            if trailing_nl && !merged_src.is_empty() {
                merged_src.push('\n');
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

        // Apply non-overlapping changes from A and B in deterministic key order.
        let apply_changes = |src: &mut String, keys: &[String], source_map: &BTreeMap<String, String>| {
            for key in keys {
                let current = extract_all_decls(src);
                if let Some(new_block) = source_map.get(key) {
                    if let Some(old_block) = current.decls.get(key) {
                        *src = src.replacen(old_block, new_block, 1);
                    } else if key.starts_with("fn:") {
                        if src.trim().is_empty() {
                            *src = format!("{}\n", new_block);
                        } else {
                            *src = format!("{}\n\n{}\n", src.trim_end(), new_block);
                        }
                    } else {
                        // Place new const/type/struct/enum/resource declarations right after headers!
                        if src.trim().is_empty() {
                            *src = format!("{}\n", new_block);
                        } else {
                            let insert_pos = find_after_headers_offset(src);
                            let (head, tail) = src.split_at(insert_pos);
                            if head.trim().is_empty() {
                                *src = format!("{}\n\n{}\n", new_block, tail.trim_start());
                            } else {
                                *src = format!(
                                    "{}\n\n{}\n\n{}\n",
                                    head.trim_end(),
                                    new_block,
                                    tail.trim_start()
                                );
                            }
                        }
                    }
                } else if let Some(old_block) = current.decls.get(key) {
                    *src = src.replacen(old_block, "", 1);
                }
            }
        };

        apply_changes(&mut merged_src, &a_changed, &ext_a.decls);
        apply_changes(&mut merged_src, &b_changed, &ext_b.decls);
    }

    WordSourceMergeResult {
        merged: merged_src,
        conflicts,
    }
}

fn find_after_headers_offset(src: &str) -> usize {
    let bytes = src.as_bytes();
    let mut i = 0usize;
    let mut last_header_end = 0usize;
    while i < bytes.len() {
        let sk = skip_non_code(bytes, i);
        if sk != i {
            i = sk;
            continue;
        }
        let at_line_start = i == 0 || bytes[i - 1] == b'\n';
        if at_line_start {
            let mut k = i;
            while k < bytes.len() && (bytes[k] == b' ' || bytes[k] == b'\t') {
                k += 1;
            }
            if k < bytes.len() {
                let sl = &src[k..];
                if starts_with_word_kw(sl, "use") || starts_with_word_kw(sl, "import") {
                    let end = scan_statement_end(bytes, k);
                    last_header_end = end;
                    i = end;
                    continue;
                }
            }
        }
        i += 1;
    }
    last_header_end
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

/// Single-file `wordc parallel-check` and `wordc parallel-merge` (100% v1 backward compatible + v2 soundness).
pub fn run_parallel_op(
    base_p: &str,
    a_p: &str,
    b_p: &str,
    merge_out: Option<&str>,
    agent_fmt: bool,
) {
    let t0 = Instant::now();
    let (base, _) = match load_program_with_imports(base_p) {
        Ok(p) => p,
        Err(e) => handle_load_error(e, base_p, agent_fmt),
    };
    let (prog_a, _) = match load_program_with_imports(a_p) {
        Ok(p) => p,
        Err(e) => handle_load_error(e, a_p, agent_fmt),
    };
    let (prog_b, _) = match load_program_with_imports(b_p) {
        Ok(p) => p,
        Err(e) => handle_load_error(e, b_p, agent_fmt),
    };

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

        // Immediately re-verify the merged file with WORD's SMT verifier!
        match load_program_with_imports(out_file) {
            Ok((mp, sm)) => {
                let mut cache = ProofCache::load(".wordcache");
                if mp.functions.iter().any(|f| !f.type_params.is_empty())
                    || mp.structs.iter().any(|s| !s.type_params.is_empty())
                    || mp.enums.iter().any(|e| !e.type_params.is_empty())
                    || mp.drops.iter().any(|d| !d.type_params.is_empty())
                    || !mp.iface_impls.is_empty()
                    || !mp.ifaces.is_empty()
                {
                    let mut raw_resolved = mp.clone();
                    if word_ast::resolve_surface(&mut raw_resolved).is_ok() {
                        let (_, mod_rep) = Verifier::new(&raw_resolved)
                            .with_sourcemap(&sm)
                            .verify_modular_generics(&mut cache, false);
                        if !mod_rep.diagnostics.is_empty() {
                            if agent_fmt {
                                let diags: Vec<String> =
                                    mod_rep.diagnostics.iter().map(diag_to_json).collect();
                                println!(
                                    "{{\"ok\": false, \"status\": \"merge_verify_failed\", \"diagnostics\": [{}]}}",
                                    diags.join(", ")
                                );
                            } else {
                                for d in &mod_rep.diagnostics {
                                    emit_human_diag(d);
                                }
                            }
                            process::exit(1);
                        }
                    }
                }
                let mp = match pipeline::monomorphize(&mp, pipeline::diag_file(&mp, out_file), "") {
                    Ok(p) => p,
                    Err(d) => {
                        if agent_fmt {
                            println!(
                                "{{\"ok\": false, \"status\": \"merge_verify_failed\", \"diagnostics\": [{}]}}",
                                diag_to_json(&d)
                            );
                        } else {
                            emit_human_diag(&d);
                        }
                        process::exit(1);
                    }
                };
                let mut v = Verifier::new(&mp).with_sourcemap(&sm);
                let rep = v.verify_program(&mut cache, false);
                if !rep.diagnostics.is_empty() {
                    let has_cap = rep
                        .diagnostics
                        .iter()
                        .any(|d| d.code == "E_CAP_BUDGET_EXCEEDED");
                    if agent_fmt {
                        let diags: Vec<String> = rep.diagnostics.iter().map(diag_to_json).collect();
                        println!(
                            "{{\"ok\": false, \"status\": \"merge_verify_failed\", \"diagnostics\": [{}]}}",
                            diags.join(", ")
                        );
                    } else {
                        eprintln!(
                            "MERGE VERIFICATION FAILED ({} error(s)):",
                            rep.diagnostics.len()
                        );
                        for d in &rep.diagnostics {
                            emit_human_diag(d);
                        }
                    }
                    process::exit(if has_cap { 3 } else { 1 });
                }
                let _ = cache.save();
                merged_written = true;
            }
            Err(e) => handle_load_error(e, out_file, agent_fmt),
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

