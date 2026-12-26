use std::collections::BTreeSet;

use word_ast::{ast, Span};
use word_hir::HirProgram;
use word_ir::ir::IrModule;
use word_ir_lower::{LowerOptions, OptLevel};
use word_verify::Diagnostic;

use crate::json::{extract_line_col, json_str, json_str_array};

pub const UNVERIFIED_GENERIC_CODE: &str = "W_UNVERIFIED_GENERIC";
const UNVERIFIED_GENERIC_MESSAGE: &str =
    "generic template(s) are never instantiated and therefore NOT verified";

fn mono_code_and_hint(message: &str) -> (&'static str, &'static str) {
    const CODES: &[(&str, &str)] = &[
        (
            "E_MONO_ARITY",
            "pass exactly as many type arguments as the generic declares",
        ),
        (
            "E_MONO_UNKNOWN",
            "declare or import the generic type or function before using it",
        ),
        (
            "E_MONO_INFER",
            "add explicit type arguments (`name::<T>(..)`) or a type annotation on the `let`",
        ),
        (
            "E_MONO_RECURSION",
            "break the polymorphic recursion so the set of instantiations is finite",
        ),
        (
            "E_MONO_COLLISION",
            "rename the declaration that collides with the mangled instance name",
        ),
        (
            "E_IFACE_NOT_IMPLEMENTED",
            "implement the required interface for this concrete type",
        ),
        (
            "E_IFACE_MISSING_METHOD",
            "implement all methods declared by the interface",
        ),
    ];
    CODES
        .iter()
        .find(|(code, _)| message.contains(code))
        .copied()
        .unwrap_or(("E_MONO", "fix the generic declaration or instantiation"))
}

#[derive(Clone, Copy)]
pub struct Lowerable<'a> {
    program: &'a ast::Program,
    verified_hir: Option<&'a HirProgram>,
}

impl<'a> Lowerable<'a> {
    pub fn unshared(program: &'a ast::Program) -> Self {
        Self {
            program,
            verified_hir: None,
        }
    }

    pub fn verified(program: &'a ast::Program, hir: &'a HirProgram) -> Self {
        Self {
            program,
            verified_hir: Some(hir),
        }
    }

    pub fn program(self) -> &'a ast::Program {
        self.program
    }

    pub fn to_ir(self, opts: LowerOptions, opt: OptLevel) -> Result<IrModule, String> {
        match self.verified_hir {
            Some(hir) => word_ir_lower::compile_hir_to_ir_with_opt(hir, self.program, opts, opt),
            None => word_ir_lower::compile_to_ir_with_opt(self.program, opts, opt),
        }
    }
}

pub fn diag_file<'a>(program: &ast::Program, entry: &'a str) -> &'a str {
    if program.imports.is_empty() {
        entry
    } else {
        ""
    }
}

pub fn monomorphize(
    program: &ast::Program,
    file: &str,
    crate_name: &str,
) -> Result<ast::Program, Box<Diagnostic>> {
    word_mono::monomorphize_program(program).map_err(|message| {
        let (line, col) = extract_line_col(&message);
        let (line, col) = (line.unwrap_or(0), col.unwrap_or(0));
        let (code, hint) = mono_code_and_hint(&message);
        Box::new(Diagnostic {
            code,
            cause: word_verify::DiagCause::Semantic,
            crate_name: crate_name.to_string(),
            owner_crate: crate_name.to_string(),
            file: file.to_string(),
            function: String::new(),
            line,
            col,
            span: Span::new(line, col),
            message,
            violated_contract: None,
            counterexample: None,
            known: Vec::new(),
            missing: None,
            repair_hint: hint.to_string(),
            fix_hint: Some(hint.to_string()),
        })
    })
}

fn bare(name: &str) -> &str {
    name.rsplit("::").next().unwrap_or(name)
}

pub fn generic_templates(program: &ast::Program) -> BTreeSet<String> {
    let structs = program
        .structs
        .iter()
        .filter(|s| !s.type_params.is_empty())
        .map(|s| format!("struct {}", bare(&s.name)));
    let enums = program
        .enums
        .iter()
        .filter(|e| !e.type_params.is_empty())
        .map(|e| format!("enum {}", bare(&e.name)));
    let functions = program
        .functions
        .iter()
        .filter(|f| !f.type_params.is_empty())
        .map(|f| format!("fn {}", bare(&f.name)));
    structs.chain(enums).chain(functions).collect()
}

pub fn instantiated_templates(mono: &ast::Program) -> BTreeSet<String> {
    let structs = mono
        .structs
        .iter()
        .filter_map(|s| s.mono_origin.as_deref())
        .map(|n| format!("struct {}", bare(n)));
    let enums = mono
        .enums
        .iter()
        .filter_map(|e| e.mono_origin.as_deref())
        .map(|n| format!("enum {}", bare(n)));
    let functions = mono
        .functions
        .iter()
        .filter_map(|f| f.mono_origin.as_deref())
        .map(|n| format!("fn {}", bare(n)));
    structs.chain(enums).chain(functions).collect()
}

pub fn warnings_json(unverified: &[String]) -> String {
    if unverified.is_empty() {
        return "[]".to_string();
    }
    format!(
        "[{{\"code\": {}, \"message\": {}, \"items\": {}}}]",
        json_str(UNVERIFIED_GENERIC_CODE),
        json_str(UNVERIFIED_GENERIC_MESSAGE),
        json_str_array(unverified.iter().map(String::as_str)),
    )
}

pub fn print_unverified_warning(unverified: &[String]) {
    if !unverified.is_empty() {
        eprintln!(
            "warning[{}]: {}: {}",
            UNVERIFIED_GENERIC_CODE,
            UNVERIFIED_GENERIC_MESSAGE,
            unverified.join(", ")
        );
    }
}
