use word_ast::ast;
use word_hash::{collect_fn_callees, contract_hash};
use word_pkg::PkgError;
use word_verify::Diagnostic;

pub fn diagnostic_code<'a>(code: &'a str, message: &str) -> &'a str {
    if matches!(code, "E_PARSE" | "E_PARSE_ERROR")
        && message
            .split_once(": ")
            .is_some_and(|(_, text)| text.starts_with("E_DUPLICATE_DEC: "))
    {
        "E_DUPLICATE_DEC"
    } else {
        code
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

/// RFC 8259 compliant JSON string escaper (escapes quotes, backslashes, and all control chars `< 0x20`).
pub fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\x08' => out.push_str("\\b"),
            '\x0c' => out.push_str("\\f"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                out.push_str(&format!("\\u{:04x}", c as u32));
            }
            c => out.push(c),
        }
    }
    out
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
    let crate_val = if d.crate_name.is_empty() {
        "null".to_string()
    } else {
        json_str(&d.crate_name)
    };
    let file_val = if d.file.is_empty() {
        "null".to_string()
    } else {
        json_str(&d.file)
    };
    let fn_val = if d.function.is_empty() {
        "null".to_string()
    } else {
        json_str(&d.function)
    };
    let hint = d.hint();
    let fix_hint_val = if hint.is_empty() {
        "null".to_string()
    } else {
        json_str(hint)
    };
    let known_arr = json_str_array(d.known.iter().map(String::as_str));
    format!(
        "{{\"code\": {}, \"cause\": {}, \"crate\": {}, \"file\": {}, \"line\": {}, \"col\": {}, \"fn\": {}, \"message\": {}, \"violated\": {}, \"counterexample\": {}, \"known\": {}, \"missing\": {}, \"fix_hint\": {}}}",
        json_str(d.code),
        json_str(d.cause.as_str()),
        crate_val,
        file_val,
        d.line,
        d.col,
        fn_val,
        json_str(&d.message),
        json_opt_str(d.violated_contract.as_deref()),
        ce,
        known_arr,
        json_opt_str(d.missing.as_deref()),
        fix_hint_val,
    )
}

#[allow(clippy::too_many_arguments)]
pub fn error_json(
    code: &str,
    crate_name: Option<&str>,
    file: Option<&str>,
    line: Option<usize>,
    col: Option<usize>,
    fn_name: Option<&str>,
    message: &str,
    fix_hint: Option<&str>,
) -> String {
    format!(
        "{{\"ok\": false, \"status\": \"rejected\", \"code\": {}, \"crate\": {}, \"file\": {}, \"line\": {}, \"col\": {}, \"fn\": {}, \"message\": {}, \"counterexample\": null, \"fix_hint\": {}}}",
        json_str(code),
        json_opt_str(crate_name),
        json_opt_str(file),
        json_opt_usize(line),
        json_opt_usize(col),
        json_opt_str(fn_name),
        json_str(message),
        json_opt_str(fix_hint),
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
    let code = diagnostic_code(code, message);
    if agent_fmt {
        println!(
            "{}",
            error_json(code, crate_name, file, line, col, fn_name, message, fix_hint)
        );
    } else {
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
    let (line, col) = if err.line.is_some() || err.col.is_some() {
        (err.line, err.col)
    } else {
        extract_line_col(&err.message)
    };
    emit_error(
        agent_fmt,
        err.code.as_str(),
        err.crate_name.as_deref(),
        err.file.as_deref(),
        line,
        col,
        None,
        &err.message,
        err.fix_hint.as_deref(),
    );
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
    let hint = d.hint();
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

fn extern_json(x: &ast::ExternFnDecl) -> String {
    let params: Vec<String> = x.params.iter().map(param_json).collect();
    format!(
        "{{\"name\": {}, \"pub\": {}, \"abi\": \"C\", \"params\": [{}], \"ret\": {}, \"eff\": {}}}",
        json_str(&x.name),
        x.is_pub,
        params.join(", "),
        json_str(&x.ret_ty.display()),
        json_str_array(x.effects.iter().map(String::as_str)),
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
        let reqs: Vec<String> = f
            .requires
            .iter()
            .map(|r| json_str(&r.to_source()))
            .collect();
        let enss: Vec<String> = f.ensures.iter().map(|e| json_str(&e.to_source())).collect();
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
            reqs.join(", "),
            enss.join(", "),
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
