use std::collections::BTreeMap;
use word_ast::ast::Span;

#[derive(Debug, Clone)]
pub struct Diagnostic {
    pub code: &'static str,
    pub crate_name: String,
    pub file: String,
    pub function: String,
    pub line: usize,
    pub col: usize,
    pub span: Span,
    pub message: String,
    pub violated_contract: Option<String>,
    pub counterexample: Option<BTreeMap<String, i128>>,
    pub repair_hint: String,
    pub fix_hint: Option<String>,
}

impl Diagnostic {
    pub fn fn_name(&self) -> &str {
        &self.function
    }

    pub fn hint(&self) -> &str {
        self.fix_hint.as_deref().unwrap_or(&self.repair_hint)
    }

    pub fn to_json(&self) -> String {
        let ce = match &self.counterexample {
            Some(map) => {
                let items: Vec<String> = map
                    .iter()
                    .map(|(k, v)| format!("\"{}\": {}", escape_json(k), v))
                    .collect();
                format!("{{{}}}", items.join(", "))
            }
            None => "null".to_string(),
        };
        let vc = match &self.violated_contract {
            Some(s) => format!("\"{}\"", escape_json(s)),
            None => "null".to_string(),
        };
        let fh = match &self.fix_hint {
            Some(s) => format!("\"{}\"", escape_json(s)),
            None => "null".to_string(),
        };
        format!(
            "{{\"code\": \"{}\", \"crate\": \"{}\", \"file\": \"{}\", \"fn\": \"{}\", \"line\": {}, \"col\": {}, \"msg\": \"{}\", \"violated\": {}, \"counterexample\": {}, \"repair_hint\": \"{}\", \"fix_hint\": {}}}",
            self.code,
            escape_json(&self.crate_name),
            escape_json(&self.file),
            escape_json(&self.function),
            self.line,
            self.col,
            escape_json(&self.message),
            vc,
            ce,
            escape_json(&self.repair_hint),
            fh
        )
    }
}

fn escape_json(s: &str) -> String {
    s.replace('\\', "\\\\")
        .replace('"', "\\\"")
        .replace('\n', "\\n")
}

#[derive(Debug, Clone)]
pub struct VerifyReport {
    pub total_functions: usize,
    pub cached_hits: usize,
    pub proven_obligations: usize,
    pub eliminated_bounds_checks: usize,
    pub eliminated_div_checks: usize,
    #[allow(dead_code)]
    pub proof_hashes: BTreeMap<String, String>,
    pub diagnostics: Vec<Diagnostic>,
}

