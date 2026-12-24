use std::collections::BTreeSet;
use std::fs;
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::process;

use word_parse::{lexer, parser};

use crate::source;

pub fn cmd_fmt(args: &[String]) {
    let mut check_only = false;
    let mut paths: Vec<String> = Vec::new();
    for a in args {
        if a == "--check" {
            check_only = true;
        } else if a == "-h" || a == "--help" {
            eprintln!("Usage: wordc fmt [--check] <file.word|dir>...");
            process::exit(0);
        } else if a.starts_with('-') {
            eprintln!("wordc fmt: unknown flag '{}'", a);
            process::exit(2);
        } else {
            paths.push(a.clone());
        }
    }
    if paths.is_empty() {
        eprintln!("Usage: wordc fmt [--check] <file.word|dir>...");
        process::exit(2);
    }

    let mut walk = Walk::default();
    for p in &paths {
        walk.argument(Path::new(p));
    }
    let Walk { mut files, mut failed, .. } = walk;
    files.sort();
    files.dedup();

    let mut unformatted = 0usize;
    for file in &files {
        let src = match source::read(file) {
            Ok(s) => s,
            Err(e) => {
                eprintln!("wordc fmt: cannot read {}: {}", file.display(), e);
                failed += 1;
                continue;
            }
        };
        let formatted = match format_source(&src) {
            Ok(s) => s,
            Err(e) => {
                eprintln!("wordc fmt: {}: {}", file.display(), e);
                failed += 1;
                continue;
            }
        };
        if *formatted != *src {
            if check_only {
                eprintln!("would reformat {}", file.display());
                unformatted += 1;
            } else {
                let tmp = file.with_extension("word.fmt.tmp");
                if let Err(e) = write_new(&tmp, &formatted).and_then(|()| fs::rename(&tmp, file)) {
                    eprintln!("wordc fmt: failed to write {}: {}", file.display(), e);
                    failed += 1;
                }
            }
        }
    }

    if failed > 0 {
        process::exit(2);
    }
    if check_only && unformatted > 0 {
        process::exit(1);
    }
}

fn write_new(path: &Path, content: &str) -> io::Result<()> {
    let mut file = fs::OpenOptions::new().write(true).create_new(true).open(path)?;
    let written = file.write_all(content.as_bytes());
    if written.is_err() {
        let _ = fs::remove_file(path);
    }
    written
}

#[derive(Default)]
struct Walk {
    files: Vec<PathBuf>,
    visited: BTreeSet<PathBuf>,
    failed: usize,
}

impl Walk {
    fn report(&mut self, path: &Path, error: &io::Error) {
        eprintln!("wordc fmt: cannot read {}: {}", path.display(), error);
        self.failed += 1;
    }

    fn argument(&mut self, path: &Path) {
        match fs::metadata(path) {
            Ok(meta) if meta.is_dir() => self.directory(path),
            Ok(_) => self.file(path),
            Err(e) => self.report(path, &e),
        }
    }

    fn file(&mut self, path: &Path) {
        if path.extension().and_then(|e| e.to_str()) == Some("word") {
            self.files.push(path.to_path_buf());
        }
    }

    fn directory(&mut self, path: &Path) {
        match fs::canonicalize(path) {
            Ok(canonical) if !self.visited.insert(canonical.clone()) => return,
            Ok(_) => {}
            Err(e) => return self.report(path, &e),
        }
        let listed = fs::read_dir(path)
            .and_then(|entries| entries.map(|e| e.map(|e| e.path())).collect::<io::Result<Vec<_>>>());
        let mut children = match listed {
            Ok(children) => children,
            Err(e) => return self.report(path, &e),
        };
        children.sort();
        for child in children {
            let name = child.file_name().and_then(|n| n.to_str()).unwrap_or("");
            if name.starts_with('.') || name == "target" {
                continue;
            }
            match fs::symlink_metadata(&child) {
                Ok(meta) if meta.is_dir() => self.directory(&child),
                Ok(meta) if meta.is_file() => self.file(&child),
                Ok(_) => {}
                Err(e) => self.report(&child, &e),
            }
        }
    }
}

pub fn format_source(src: &str) -> Result<String, String> {
    let tokens = lexer::tokenize(src)?;
    let _ = parser::Parser::new(tokens).parse_program_raw()?;

    let mut out = String::with_capacity(src.len() + 16);
    let mut indent: usize = 0;
    let mut prev_blank = false;
    let mut in_multiline_str = false;

    for raw_line in src.lines() {
        if in_multiline_str {
            out.push_str(raw_line.trim_end());
            out.push('\n');
            if count_triple_quotes(raw_line) % 2 == 1 {
                in_multiline_str = false;
            }
            prev_blank = false;
            continue;
        }

        let trimmed = raw_line.trim();
        if trimmed.is_empty() {
            if !out.is_empty() && !prev_blank {
                out.push('\n');
                prev_blank = true;
            }
            continue;
        }
        prev_blank = false;

        let (code_part, comment_part) = split_line_comment(trimmed);
        let code_trimmed = code_part.trim();

        let leading_closes = code_trimmed
            .chars()
            .take_while(|&c| c == '}')
            .count();
        let line_indent = indent.saturating_sub(leading_closes);
        let extra_contract = is_contract_continuation(code_trimmed);
        let spaces = (line_indent + usize::from(extra_contract)) * 4;

        for _ in 0..spaces {
            out.push(' ');
        }

        if !code_trimmed.is_empty() {
            out.push_str(&normalize_code_spacing(code_trimmed));
            if let Some(c) = comment_part {
                out.push(' ');
                out.push_str(c.trim_end());
            }
        } else if let Some(c) = comment_part {
            out.push_str(c.trim_end());
        }
        out.push('\n');

        let (opens, closes, enters_multiline) = scan_braces(code_trimmed);
        indent = indent.saturating_sub(closes) + opens;
        if enters_multiline {
            in_multiline_str = true;
        }
    }

    while out.ends_with("\n\n") {
        out.pop();
    }
    if !out.is_empty() && !out.ends_with('\n') {
        out.push('\n');
    }

    let check_tokens = lexer::tokenize(&out)?;
    let _ = parser::Parser::new(check_tokens).parse_program_raw()?;
    Ok(out)
}

fn is_contract_continuation(code: &str) -> bool {
    let first = code.split_whitespace().next().unwrap_or("");
    matches!(first, "req" | "ens" | "inv" | "dec" | "eff")
        && !code.starts_with("inv ") // top-level struct `inv` sits at indent 0; handled by caller indent
        || (matches!(first, "req" | "ens" | "dec" | "eff"))
}

fn count_triple_quotes(line: &str) -> usize {
    let bytes = line.as_bytes();
    let mut i = 0;
    let mut n = 0;
    while i + 2 < bytes.len() {
        if bytes[i] == b'"' && bytes[i + 1] == b'"' && bytes[i + 2] == b'"' {
            n += 1;
            i += 3;
        } else {
            i += 1;
        }
    }
    n
}

fn split_line_comment(line: &str) -> (&str, Option<&str>) {
    let bytes = line.as_bytes();
    let mut i = 0;
    let mut in_str = false;
    while i < bytes.len() {
        if in_str {
            if bytes[i] == b'\\' && i + 1 < bytes.len() {
                i += 2;
                continue;
            }
            if bytes[i] == b'"' {
                in_str = false;
            }
            i += 1;
            continue;
        }
        if bytes[i] == b'"' {
            in_str = true;
            i += 1;
            continue;
        }
        if bytes[i] == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
            return (&line[..i], Some(&line[i..]));
        }
        i += 1;
    }
    (line, None)
}

fn scan_braces(code: &str) -> (usize, usize, bool) {
    let bytes = code.as_bytes();
    let mut i = 0;
    let mut in_str = false;
    let mut opens = 0usize;
    let mut closes = 0usize;
    let mut triple_quotes = 0usize;
    while i < bytes.len() {
        if !in_str && i + 2 < bytes.len() && bytes[i] == b'"' && bytes[i + 1] == b'"' && bytes[i + 2] == b'"' {
            triple_quotes += 1;
            i += 3;
            continue;
        }
        if in_str {
            if bytes[i] == b'\\' && i + 1 < bytes.len() {
                i += 2;
                continue;
            }
            if bytes[i] == b'"' {
                in_str = false;
            }
            i += 1;
            continue;
        }
        match bytes[i] {
            b'"' => in_str = true,
            b'{' => opens += 1,
            b'}' => {
                if opens > 0 {
                    opens -= 1;
                } else {
                    closes += 1;
                }
            }
            _ => {}
        }
        i += 1;
    }
    (opens, closes, triple_quotes % 2 == 1)
}

fn normalize_code_spacing(code: &str) -> String {
    let bytes = code.as_bytes();
    let mut out = String::with_capacity(code.len());
    let mut i = 0;
    let mut in_str = false;
    let mut prev_space = false;
    while i < bytes.len() {
        let ch = bytes[i] as char;
        if in_str {
            out.push(ch);
            if ch == '\\' && i + 1 < bytes.len() {
                i += 1;
                out.push(bytes[i] as char);
            } else if ch == '"' {
                in_str = false;
            }
            prev_space = false;
            i += 1;
            continue;
        }
        if ch == '"' {
            in_str = true;
            out.push(ch);
            prev_space = false;
            i += 1;
            continue;
        }
        if ch == ' ' || ch == '\t' {
            if !prev_space {
                out.push(' ');
                prev_space = true;
            }
            i += 1;
            continue;
        }
        out.push(ch);
        prev_space = false;
        i += 1;
    }
    out.trim_end().to_string()
}

#[cfg(test)]
mod tests {
    use super::format_source;

    #[test]
    fn fmt_is_idempotent_and_preserves_comments_and_m2a_syntax() {
        let messy = r#"
// Header comment
opaque struct Counter {
  n: i64,
}
model val: i64 = n
inv val >= 0


impl Counter {
pub fn new() -> Self
ens ret.val == 0
{
    ret Self { n: 0 };
}
}
"#;
        let first = format_source(messy).expect("format 1");
        let second = format_source(&first).expect("format 2");
        assert_eq!(first, second, "wordc fmt must be idempotent");
        assert!(first.contains("// Header comment"));
        assert!(first.contains("    pub fn new() -> Self\n"));
        assert!(first.contains("        ens ret.val == 0\n"));
    }
}
