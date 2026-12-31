use crate::LoadError;
use word_ast::{ast, edits_json, json_escape, EditCandidate};
use word_hash::{collect_fn_callees, contract_hash};
use word_pkg::PkgError;
use word_verify::Diagnostic;

pub fn diagnostic_code<'a>(code: &'a str, message: &str) -> &'a str {
    if !matches!(code, "E_PARSE" | "E_PARSE_ERROR") {
        return code;
    }
    let detail = message
        .strip_prefix("line ")
        .and_then(|s| s.split_once(": "))
        .map_or(message, |(_, text)| text);
    match detail.split_once(": ") {
        Some(("E_DUPLICATE_DEC", _)) => "E_DUPLICATE_DEC",
        Some(("E_NON_EXHAUSTIVE_MATCH", _)) => "E_NON_EXHAUSTIVE_MATCH",
        _ => code,
    }
}

/// Extracts `(Some(line), Some(col))` from lexer/parser diagnostics containing `"line <L>:<C>:"`
/// (or `"line <L>:<C>"`).
pub fn extract_line_col(msg: &str) -> (Option<usize>, Option<usize>) {
    let mut rest = msg;
    while let Some(idx) = rest.find("line ") {
        let after = &rest[idx + 5..];
        let line_digits_len = after.bytes().take_while(|b| b.is_ascii_digit()).count();
        if line_digits_len > 0 && after.as_bytes().get(line_digits_len) == Some(&b':') {
            let after_colon = &after[line_digits_len + 1..];
            let col_digits_len = after_colon
                .bytes()
                .take_while(|b| b.is_ascii_digit())
                .count();
            if col_digits_len > 0 {
                if let (Ok(l), Ok(c)) = (
                    after[..line_digits_len].parse::<usize>(),
                    after_colon[..col_digits_len].parse::<usize>(),
                ) {
                    return (Some(l), Some(c));
                }
            }
        }
        rest = &rest[idx + 5..];
    }
    (None, None)
}

/// Pre-scans CLI arguments for `--format=agent`, `--format=human`, `--json`,
/// or space-separated `--format agent` / `--format human` so early CLI usage errors
/// always honor the requested output format cleanly.
pub fn wants_agent_format(args: &[String], default_agent: bool) -> bool {
    let mut agent = default_agent;
    let mut i = 0;
    while i < args.len() {
        let a = args[i].as_str();
        if a == "--format=agent" || a == "--json" {
            agent = true;
        } else if a == "--format=human" {
            agent = false;
        } else if a == "--format" && i + 1 < args.len() {
            match args[i + 1].as_str() {
                "agent" => {
                    agent = true;
                    i += 1;
                }
                "human" => {
                    agent = false;
                    i += 1;
                }
                _ => {}
            }
        }
        i += 1;
    }
    agent
}

pub fn json_str(s: &str) -> String {
    format!("\"{}\"", json_escape(s))
}

pub fn json_opt_str(s: Option<&str>) -> String {
    match s {
        Some(v) => json_str(v),
        None => "null".to_string(),
    }
}

pub fn json_opt_usize(v: Option<usize>) -> String {
    match v {
        Some(n) => n.to_string(),
        None => "null".to_string(),
    }
}

pub fn json_str_array<'a, I>(items: I) -> String
where
    I: IntoIterator<Item = &'a str>,
{
    let parts: Vec<String> = items.into_iter().map(json_str).collect();
    format!("[{}]", parts.join(", "))
}

pub(crate) fn relative_file(file: &str) -> &str {
    let path = std::path::Path::new(file);
    if path.starts_with("/dev") || path.starts_with("/proc") {
        return file;
    }
    if let Ok(root) = std::env::current_dir() {
        if let Ok(p) = path.strip_prefix(root) {
            return p.to_str().unwrap_or(file);
        }
    }
    if path.is_absolute() {
        let mut root = None;
        for dir in path.ancestors().skip(1) {
            let manifest = dir.join("Word.toml");
            if manifest.is_file() {
                root.get_or_insert(dir);
                if word_pkg::ManifestFile::load(&manifest).is_ok_and(|m| m.workspace.is_some()) {
                    root = Some(dir);
                    break;
                }
            }
        }
        let root = root.or_else(|| path.parent());
        if let Some(relative) = root
            .and_then(|r| path.strip_prefix(r).ok())
            .and_then(|p| p.to_str())
        {
            return relative;
        }
    }
    path.strip_prefix(".")
        .ok()
        .and_then(|p| p.to_str())
        .unwrap_or(file)
}

fn mapped_edits(file: Option<&str>, edits: &[EditCandidate]) -> String {
    let Some(file) = file.filter(|s| !s.is_empty()) else {
        return "[]".into();
    };
    let path = std::path::Path::new(file);
    if edits.is_empty()
        || file.contains("://")
        || path.starts_with("/dev")
        || path.starts_with("/proc")
        || !path.is_file()
        || edits.iter().any(|edit| edit.file != file)
    {
        return "[]".into();
    }
    let id = relative_file(file);
    if id == file {
        return edits_json(edits);
    }
    let mut mapped = edits.to_vec();
    for edit in &mut mapped {
        edit.file = id.to_owned();
    }
    edits_json(&mapped)
}

fn import_hint(code: &str, message: &str) -> Option<&'static str> {
    if matches!(
        message,
        "undefined function 'Some'" | "unresolved function 'Some'" | "unknown function `Some`"
    ) {
        return Some("import `use std_core::*;` and construct the value with `Option::Some(...)`");
    }
    if let Some(hint) = message
        .strip_prefix("undefined function '")
        .and_then(|name| name.strip_suffix('\''))
        .and_then(word_pkg::resolve::collection_constructor_hint)
    {
        return Some(hint);
    }
    if code != "E_UNRESOLVED_SYMBOL"
        && !message.contains("unknown type")
        && !message.contains("unknown generic type")
    {
        return None;
    }
    message
        .split(|c: char| !c.is_alphanumeric() && c != '_')
        .find_map(|name| match name {
            "Option" | "Result" => Some("import the type with `use std_core::*;`"),
            "Vec" | "HashMap" | "String" => Some("import the type with `use std_collections::*;`"),
            _ => None,
        })
}

fn diagnostic_hint(d: &Diagnostic) -> &str {
    import_hint(d.code, &d.message).unwrap_or_else(|| d.hint())
}

fn package_hint(err: &PkgError) -> Option<&str> {
    let hint = err.fix_hint.as_deref();
    if err.code == word_pkg::PkgErrorCode::DepMissing
        && (err.message.contains("not declared")
            || hint.is_some_and(|s| s.contains("[dependencies]")))
        && (err.message.contains("std_") || err.message.contains("std-"))
    {
        return Some("use hyphenated std package names under [package] in Word.toml, e.g. `deps = [\"std-core\", \"std-collections\"]`, and pass `--std=DIR`");
    }
    import_hint(err.code.as_str(), &err.message).or(hint)
}

pub fn diagnostics_json<'a>(diagnostics: impl IntoIterator<Item = &'a Diagnostic>) -> Vec<String> {
    let mut seen = std::collections::BTreeSet::new();
    diagnostics
        .into_iter()
        .filter(|d| {
            seen.insert((
                d.code,
                relative_file(&d.file),
                d.line,
                d.col,
                &d.function,
                &d.message,
            ))
        })
        .map(diag_to_json)
        .collect()
}

pub fn diag_to_json(d: &Diagnostic) -> String {
    let ce = match &d.counterexample {
        Some(map) => {
            let items: Vec<String> = map
                .iter()
                .map(|(k, v)| format!("{}: {}", json_str(k), v))
                .collect();
            format!("{{{}}}", items.join(", "))
        }
        None => "null".to_string(),
    };
    let nonempty = |s: &str| {
        if s.is_empty() {
            "null".into()
        } else {
            json_str(s)
        }
    };
    format!(
        r#"{{"schema": "word.diagnostic.v3", "code": {}, "cause": {}, "classification": {}, "crate": {}, "file": {}, "line": {}, "col": {}, "fn": {}, "message": {}, "violated": {}, "counterexample": {}, "known": {}, "missing": {}, "fix_hint": {}, "trust_assumptions": [], "edits": {}}}"#,
        json_str(d.code),
        json_str(d.cause.as_str()),
        json_str(d.classification()),
        nonempty(&d.crate_name),
        nonempty(relative_file(&d.file)),
        d.line,
        d.col,
        nonempty(&d.function),
        json_str(&d.message),
        json_opt_str(d.violated_contract.as_deref()),
        ce,
        json_str_array(d.known.iter().map(String::as_str)),
        json_opt_str(d.missing.as_deref()),
        nonempty(diagnostic_hint(d)),
        mapped_edits(Some(&d.file), &d.edits),
    )
}

#[allow(clippy::too_many_arguments)]
pub fn emit_error(
    agent_fmt: bool,
    code: &str,
    crate_name: Option<&str>,
    file: Option<&str>,
    line: Option<usize>,
    col: Option<usize>,
    fn_name: Option<&str>,
    message: &str,
    fix_hint: Option<&str>,
) {
    Issue {
        code,
        crate_name,
        file,
        line,
        col,
        fn_name,
        message,
        fix_hint,
        edits: vec![],
    }
    .emit(agent_fmt);
}

#[derive(Default)]
pub struct Issue<'a> {
    pub code: &'a str,
    pub crate_name: Option<&'a str>,
    pub file: Option<&'a str>,
    pub line: Option<usize>,
    pub col: Option<usize>,
    pub fn_name: Option<&'a str>,
    pub message: &'a str,
    pub fix_hint: Option<&'a str>,
    pub edits: Vec<EditCandidate>,
}

impl<'a> Issue<'a> {
    fn with_syntax_edits(mut self) -> Self {
        if self.edits.is_empty()
            && (self.message.contains("Vec::new")
                || self.message.contains("String::new")
                || self
                    .fix_hint
                    .is_some_and(|hint| hint.contains("vec_new::<")))
        {
            if let Some(file) = self.file {
                if let Ok(text) = crate::source::read(std::path::Path::new(file)) {
                    self.edits = crate::scan::Scan::new(&text)
                        .ok()
                        .and_then(|scan| crate::fix::call_edits(file, &text, &scan, false))
                        .unwrap_or_default();
                }
            }
        }
        if self.edits.is_empty()
            && (self.message.contains("use `ret` instead of `return`")
                || self.message.contains("read-only borrow")
                || self
                    .message
                    .contains("bindings are reassignable by default"))
        {
            if let Some(file) = self.file {
                if let Ok(text) = crate::source::read(std::path::Path::new(file)) {
                    self.edits = crate::fix::syntax_edits(file, &text);
                }
            }
        }
        self
    }

    pub fn package(err: &'a PkgError) -> Self {
        let (line, col) = if err.line.is_some() || err.col.is_some() {
            (err.line, err.col)
        } else {
            extract_line_col(&err.message)
        };
        Self {
            code: err.code.as_str(),
            crate_name: err.crate_name.as_deref().filter(|s| !s.is_empty()),
            file: err.file.as_deref(),
            line,
            col,
            message: &err.message,
            fix_hint: package_hint(err),
            edits: word_pkg::diagnostic_edits(err),
            ..Self::default()
        }
        .with_syntax_edits()
    }

    pub fn load(err: &'a LoadError) -> Self {
        match err {
            LoadError::Pkg(e) => Self::package(e),
            LoadError::Io { file, message } => Self {
                code: "E_IO",
                file: Some(file),
                message,
                fix_hint: Some("verify the file path exists and is readable"),
                ..Self::default()
            },
            LoadError::Parse { file, issue } => Self {
                code: "E_PARSE",
                file: Some(file),
                message: &issue.message,
                line: Some(issue.span.line),
                col: Some(issue.span.col),
                edits: issue.edits.clone(),
                fix_hint: import_hint("E_PARSE", &issue.message).or(Some(match diagnostic_code("E_PARSE", &issue.message) {
                    "E_NON_EXHAUSTIVE_MATCH" => word_parse::ParseIssue::MATCH_HINT,
                    _ => "fix the syntax error in the WORD source file at the reported line and column",
                })),
                ..Self::default()
            }.with_syntax_edits(),
        }
    }

    pub fn fields(&self) -> String {
        self.fields_with_trust(r#""trust_assumptions": []"#)
    }

    fn fields_with_trust(&self, trust: &str) -> String {
        format!(
            r#""schema": "word.diagnostic.v3", "code": {}, "cause": "semantic", "classification": "semantic", "crate": {}, "file": {}, "line": {}, "col": {}, "fn": {}, "message": {}, "violated": null, "counterexample": null, "known": [], "missing": null, "fix_hint": {}, {trust}, "edits": {}"#,
            json_str(diagnostic_code(self.code, self.message)),
            json_opt_str(self.crate_name),
            json_opt_str(self.file.map(relative_file)),
            json_opt_usize(self.line),
            json_opt_usize(self.col),
            json_opt_str(self.fn_name),
            json_str(self.message),
            json_opt_str(self.fix_hint),
            mapped_edits(self.file, &self.edits)
        )
    }

    pub fn json(&self) -> String {
        format!("{{{}}}", self.fields())
    }

    pub fn emit(&self, agent: bool) {
        self.emit_with_fields(agent, "");
    }

    pub fn emit_with_fields(&self, agent: bool, extra: &str) {
        if agent {
            let fields = self.fields_with_trust(&crate::trust::Trust::default().report_fields(&[]));
            println!(
                r#"{{"ok": false, "status": "rejected", {extra}{fields}, "diagnostics": [{}]}}"#,
                self.json()
            );
            return;
        }
        let Self {
            code,
            crate_name,
            file,
            line,
            col,
            fn_name,
            message,
            fix_hint,
            ..
        } = *self;
        let code = diagnostic_code(code, message);
        let mut prefix = format!("[{}]", code);
        let mut message = message;
        if let Some(c) = crate_name {
            prefix.push_str(&format!(" ({})", c));
        }
        if let Some(f) = file {
            prefix.push_str(&format!(" {}", f));
            if let (Some(l), Some(c)) = (line, col) {
                prefix.push_str(&format!(":{}:{}", l, c));
                if code == "E_PARSE" {
                    message = message
                        .strip_prefix(&format!("line {l}:{c}: "))
                        .unwrap_or(message);
                }
            } else if let Some(l) = line {
                prefix.push_str(&format!(":{}", l));
            }
        }
        if let Some(fn_n) = fn_name {
            prefix.push_str(&format!(" in fn `{}`", fn_n));
        }
        eprintln!("{}: {}", prefix, message);
        if let Some(h) = fix_hint {
            eprintln!("  fix hint: {}", h);
        }
    }
}

pub fn emit_pkg_error(err: &PkgError, agent_fmt: bool) {
    Issue::package(err).emit(agent_fmt);
}

pub fn emit_human_diag(d: &Diagnostic) {
    let mut loc = String::new();
    if !d.crate_name.is_empty() {
        loc.push_str(&format!("({}) ", d.crate_name));
    }
    if !d.file.is_empty() {
        loc.push_str(&format!("{}:", d.file));
    }
    let scope = if d.function.is_empty() {
        String::new()
    } else {
        format!(" in fn `{}`", d.function)
    };
    eprintln!(
        "  [{}] {}{}:{}{}: {}",
        d.code, loc, d.line, d.col, scope, d.message
    );
    if let Some(ref vc) = d.violated_contract {
        eprintln!("    violated : {}", vc);
    }
    if let Some(ref ce) = d.counterexample {
        let parts: Vec<String> = ce.iter().map(|(k, v)| format!("{}={}", k, v)).collect();
        if d.cause == word_verify::DiagCause::ContractCounterexample {
            eprintln!("    contract_counterexample = {{ {} }}", parts.join(", "));
        } else {
            eprintln!("    witness  : {{ {} }}", parts.join(", "));
        }
    }
    let hint = diagnostic_hint(d);
    if !hint.is_empty() {
        eprintln!("    fix hint : {}", hint);
    }
}

pub fn ownership_prefix(ownership: ast::Ownership) -> &'static str {
    match ownership {
        ast::Ownership::Own => "own ",
        ast::Ownership::View => "view ",
        ast::Ownership::Inout => "inout ",
        ast::Ownership::Copy => "",
    }
}

pub fn generic_suffix(type_params: &[String]) -> String {
    if type_params.is_empty() {
        String::new()
    } else {
        format!("<{}>", type_params.join(", "))
    }
}

fn param_json(p: &ast::Param) -> String {
    let refinement = p
        .refinement
        .as_ref()
        .map(|r| format!("{{{}}}", r.to_source()))
        .unwrap_or_default();
    json_str(&format!(
        "{}{}: {}{}",
        ownership_prefix(p.ownership),
        p.name,
        p.ty.display(),
        refinement
    ))
}

fn drop_json(d: &ast::DropDecl) -> String {
    format!(
        "{{\"type\": {}, \"type_params\": {}, \"self\": {}, \"eff\": {}}}",
        json_str(&d.type_name),
        json_str_array(d.type_params.iter().map(String::as_str)),
        json_str(&d.self_name),
        json_str_array(d.effects.iter().map(String::as_str)),
    )
}

fn clauses_json(clauses: &[ast::Expr]) -> String {
    clauses
        .iter()
        .map(|e| json_str(&e.to_source()))
        .collect::<Vec<_>>()
        .join(", ")
}

fn extern_json(x: &ast::ExternFnDecl) -> String {
    let params: Vec<String> = x.params.iter().map(param_json).collect();
    format!(
        "{{\"name\": {}, \"pub\": {}, \"abi\": \"C\", \"params\": [{}], \"ret\": {}, \"eff\": {}, \"req\": [{}], \"ens\": [{}]}}",
        json_str(&x.name),
        x.is_pub,
        params.join(", "),
        json_str(&x.ret_ty.display()),
        json_str_array(x.effects.iter().map(String::as_str)),
        clauses_json(&x.requires),
        clauses_json(&x.ensures),
    )
}

pub fn contract_projection_json(program: &ast::Program) -> String {
    let consts_json: Vec<String> = program
        .consts
        .iter()
        .map(|c| {
            format!(
                "{{\"name\": {}, \"pub\": {}, \"type\": {}, \"value\": {}}}",
                json_str(&c.name),
                c.is_pub,
                json_str(&c.ty.display()),
                json_str(&c.value.to_source()),
            )
        })
        .collect();
    let structs_json: Vec<String> = program
        .structs
        .iter()
        .map(|s| {
            let fs: Vec<String> = s
                .fields
                .iter()
                .map(|(k, t)| json_str(&format!("{}: {}", k, t.display())))
                .collect();
            format!(
                "{{\"name\": {}, \"pub\": {}, \"type_params\": {}, \"fields\": [{}]}}",
                json_str(&s.name),
                s.is_pub,
                json_str_array(s.type_params.iter().map(String::as_str)),
                fs.join(", ")
            )
        })
        .collect();
    let enums_json: Vec<String> = program
        .enums
        .iter()
        .map(|e| {
            let vs: Vec<String> = e
                .variants
                .iter()
                .map(|v| match &v.payload {
                    Some(ty) => {
                        json_str(&format!("{}({})={}", v.name, ty.display(), v.discriminant))
                    }
                    None => json_str(&format!("{}={}", v.name, v.discriminant)),
                })
                .collect();
            format!(
                "{{\"name\": {}, \"pub\": {}, \"type_params\": {}, \"variants\": [{}]}}",
                json_str(&e.name),
                e.is_pub,
                json_str_array(e.type_params.iter().map(String::as_str)),
                vs.join(", ")
            )
        })
        .collect();
    let res_json: Vec<String> = program
        .resources
        .iter()
        .map(|r| {
            let ss: Vec<String> = r.states.iter().map(|s| json_str(s)).collect();
            format!(
                "{{\"name\": {}, \"pub\": {}, \"states\": [{}]}}",
                json_str(&r.name),
                r.is_pub,
                ss.join(", ")
            )
        })
        .collect();
    let mut fns_json = Vec::new();
    for f in &program.functions {
        let ch = contract_hash(f);
        let callees = collect_fn_callees(f);
        let callees_j: Vec<String> = callees
            .iter()
            .map(|c| json_str(crate::contract_name(f, c)))
            .collect();
        let params: Vec<String> = f.params.iter().map(param_json).collect();
        let ret_ref = f
            .ret_refinement
            .as_ref()
            .map(|r| json_str(&r.to_source()))
            .unwrap_or_else(|| "null".to_string());
        let effs: Vec<String> = f.effects.iter().map(|e| json_str(e)).collect();
        fns_json.push(format!(
            "{{\"name\": {}, \"pub\": {}, \"contract_hash\": {}, \"params\": [{}], \"ret\": {}, \"ret_refinement\": {}, \"eff\": [{}], \"req\": [{}], \"ens\": [{}], \"callees\": [{}], \"type_params\": {}, \"extern_c\": {}}}",
            json_str(crate::contract_name(f, &f.name)),
            f.is_pub,
            json_str(&ch),
            params.join(", "),
            json_str(&f.ret_ty.display()),
            ret_ref,
            effs.join(", "),
            clauses_json(&f.requires),
            clauses_json(&f.ensures),
            callees_j.join(", "),
            json_str_array(f.type_params.iter().map(String::as_str)),
            f.is_extern_c
        ));
    }
    let drops_json: Vec<String> = program.drops.iter().map(drop_json).collect();
    let externs_json: Vec<String> = program.extern_fns.iter().map(extern_json).collect();
    format!(
        "{{\"consts\": [{}], \"structs\": [{}], \"enums\": [{}], \"resources\": [{}], \"functions\": [{}], \"drops\": [{}], \"extern_fns\": [{}]}}",
        consts_json.join(", "),
        structs_json.join(", "),
        enums_json.join(", "),
        res_json.join(", "),
        fns_json.join(", "),
        drops_json.join(", "),
        externs_json.join(", ")
    )
}

#[cfg(test)]
mod tests {
    use super::{extract_line_col, wants_agent_format};

    #[test]
    fn test_extract_line_col_and_wants_agent_format() {
        assert_eq!(
            extract_line_col("line 12:34: expected RBrace, found Eof"),
            (Some(12), Some(34))
        );
        assert_eq!(
            extract_line_col("parse error at line 3:7: unterminated string"),
            (Some(3), Some(7))
        );
        assert_eq!(extract_line_col("no location here"), (None, None));

        let a1: Vec<String> = vec!["--bogus".into(), "--format".into(), "agent".into()];
        assert!(wants_agent_format(&a1, false));
        let a2: Vec<String> = vec!["--format=agent".into(), "--format".into(), "human".into()];
        assert!(!wants_agent_format(&a2, false));
        let a3: Vec<String> = vec!["--format".into(), "agent".into()];
        assert!(wants_agent_format(&a3, false));
    }
}
