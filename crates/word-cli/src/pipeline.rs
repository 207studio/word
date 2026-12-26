use std::collections::BTreeSet;

use word_ast::{ast, Span};
use word_hash::ProofCache;
use word_hir::{HirError, HirIssue, HirIssueKind, HirProgram};
use word_ir::ir::IrModule;
use word_ir_lower::{LowerOptions, OptLevel};
use word_verify::{CrateCapPolicy, Diagnostic, Verifier, VerifyReport};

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

pub struct CheckedUnit {
    program: ast::Program,
    hir: HirProgram,
    contract_only: BTreeSet<String>,
    target: String,
    hir_fallbacks: usize,
}

impl CheckedUnit {
    pub fn verify(
        program: ast::Program,
        target: &str,
        sources: &word_ast::SourceMap,
        policy: CrateCapPolicy,
        cache: &mut ProofCache,
        use_cache: bool,
    ) -> Result<(Self, VerifyReport), Vec<Diagnostic>> {
        let mut verifier = Verifier::new_for_target(&program, target)
            .with_sourcemap(sources)
            .with_cap_policy(policy);
        let report = verifier.verify_program(cache, use_cache);
        if !report.diagnostics.is_empty() {
            return Err(report.diagnostics);
        }
        let hir_fallbacks = verifier.hir_fallbacks();
        let hir = verifier.into_hir();
        validate_hir(&program, &hir, hir_fallbacks)
            .and_then(|()| check_coverage(&program, &report))
            .map_err(|error| vec![hir_diagnostic(error, sources)])?;
        Ok((
            Self {
                program,
                hir,
                contract_only: BTreeSet::new(),
                target: target.into(),
                hir_fallbacks,
            },
            report,
        ))
    }

    pub fn program(&self) -> &ast::Program {
        &self.program
    }

    pub fn hir_fallbacks(&self) -> usize {
        self.hir_fallbacks
    }

    pub fn target(&self) -> &str {
        &self.target
    }

    pub fn with_contract_only(mut self, names: BTreeSet<String>) -> Self {
        self.contract_only = names;
        self
    }

    pub fn to_ir(&self, opts: LowerOptions, opt: OptLevel) -> Result<IrModule, String> {
        word_ir_lower::compile_linked_hir(
            &self.hir,
            &self.program,
            opts,
            opt,
            false,
            &self.contract_only,
        )
    }

    pub fn to_ir_with_lines(&self, opts: LowerOptions, opt: OptLevel) -> Result<IrModule, String> {
        word_ir_lower::compile_linked_hir(
            &self.hir,
            &self.program,
            opts,
            opt,
            true,
            &self.contract_only,
        )
    }
}

fn mismatch(message: impl Into<String>) -> HirError {
    HirError {
        code: "E_HIR_MIRROR",
        owner_crate: String::new(),
        function: String::new(),
        span: Span::new(0, 0),
        message: message.into(),
    }
}

fn check_coverage(program: &ast::Program, report: &VerifyReport) -> Result<(), HirError> {
    for f in &program.functions {
        if !report
            .proof_hashes
            .contains_key(&word_cap::fn_canonical_key(f))
        {
            return Err(HirError {
                owner_crate: f.crate_name.clone(),
                function: f.name.clone(),
                span: f.span,
                ..mismatch("missing proof for concrete function")
            });
        }
    }
    let verified = report.total_functions;
    let info = ast::DropInfo::new(program);
    let drops = program
        .structs
        .iter()
        .map(|s| ast::Type::Struct(s.name.clone()))
        .chain(
            program
                .enums
                .iter()
                .map(|e| ast::Type::Enum(e.name.clone())),
        )
        .filter(|ty| info.needs_drop(ty))
        .count();
    let expected = program.functions.len() + drops;
    if verified != expected {
        return Err(mismatch(format!(
            "verified {verified} units, expected {expected} functions and drops"
        )));
    }
    Ok(())
}

fn open_iface_signature(program: &ast::Program, issue: &HirIssue) -> bool {
    issue.kind == HirIssueKind::UnknownType
        && program.ifaces.iter().any(|iface| {
            !iface.type_params.is_empty()
                && iface.crate_name == issue.owner_crate
                && iface.methods.iter().any(|method| {
                    method.name == issue.function
                        && ((method.span == issue.span && method.ret_ty.contains_generic())
                            || method.params.iter().any(|param| {
                                param.span == issue.span && param.ty.contains_generic()
                            }))
                })
        })
}

pub fn validate_hir(
    program: &ast::Program,
    hir: &HirProgram,
    fallbacks: usize,
) -> Result<(), HirError> {
    if fallbacks != 0 {
        return Err(mismatch(format!(
            "verification used {fallbacks} HIR fallbacks"
        )));
    }
    if program.has_generics() {
        return Err(mismatch("open generic declarations cannot be emitted"));
    }
    hir.validate_structure(program)?;
    if let Some(issue) = hir.validate_complete().err().and_then(|issues| {
        issues
            .into_iter()
            .find(|issue| !open_iface_signature(program, issue))
    }) {
        return Err(HirError {
            code: "E_HIR_INCOMPLETE",
            owner_crate: issue.owner_crate,
            function: issue.function,
            span: issue.span,
            message: issue.detail,
        });
    }
    Ok(())
}

pub fn hir_diagnostic(error: HirError, sources: &word_ast::SourceMap) -> Diagnostic {
    let (name, file) = sources
        .get(error.span.file_id)
        .unwrap_or((&error.owner_crate, ""));
    let hint = "check the concrete program and its typed declarations";
    Diagnostic {
        code: error.code,
        cause: word_verify::DiagCause::Semantic,
        crate_name: name.into(),
        owner_crate: error.owner_crate,
        file: file.into(),
        function: error.function,
        line: error.span.line,
        col: error.span.col,
        span: error.span,
        message: error.message,
        violated_contract: None,
        counterexample: None,
        known: Vec::new(),
        missing: None,
        repair_hint: hint.into(),
        fix_hint: Some(hint.into()),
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

#[cfg(test)]
mod tests {
    use super::*;

    fn parse(source: &str) -> ast::Program {
        let tokens = word_parse::lexer::tokenize(source).unwrap();
        word_parse::parser::Parser::new(tokens)
            .parse_program()
            .unwrap()
    }

    #[test]
    fn open_iface_does_not_mask_incomplete_concrete_method_namesake() {
        let source = "struct Wrap<T> { val: T }
                      iface Maker<T> { fn make(view self) -> Wrap<T>; }
                      fn make() -> i64 { ret 7; }";
        let program = monomorphize(&parse(source), "", "").unwrap();
        let mut hir = word_hir::build_hir(&program);
        validate_hir(&program, &hir, 0).unwrap();
        hir.fns[0].ret_ty = word_hir::HirTy::Unknown("Wrap".into());
        let error = validate_hir(&program, &hir, 0).unwrap_err();
        assert_eq!(error.code, "E_HIR_INCOMPLETE");
        assert_eq!(error.span, program.functions[0].span);
    }

    #[test]
    fn both_emitters_consume_the_checked_body() {
        let program = parse("fn main() -> i64 { ret 7; }");
        let scratch = crate::link::TempDir::create().unwrap();
        let mut cache = ProofCache::load(&scratch.path.to_string_lossy());
        let (mut unit, _) = CheckedUnit::verify(
            program,
            "macos-arm64",
            &word_ast::SourceMap::new(),
            CrateCapPolicy::unrestricted(),
            &mut cache,
            false,
        )
        .unwrap();
        let opts = LowerOptions::default();
        unit.to_ir(opts, OptLevel::Fast).unwrap();
        unit.to_ir_with_lines(opts, OptLevel::Release).unwrap();
        unit.hir.fns.clear();
        for result in [
            unit.to_ir(opts, OptLevel::Fast),
            unit.to_ir_with_lines(opts, OptLevel::Release),
        ] {
            assert!(result.unwrap_err().contains("E_HIR_MIRROR"));
        }
    }

    #[test]
    fn concrete_mirror_rejects_wrong_bodies_missing_drops_and_fallbacks() {
        let source = "struct Inner { n: i64 } drop Inner(self) {} struct Outer { x: Inner } fn main() -> i64 { ret 7; }";
        let program = parse(source);
        let mut hir = word_hir::build_hir(&program);
        validate_hir(&program, &hir, 0).unwrap();
        let scratch = crate::link::TempDir::create().unwrap();
        let mut cache = ProofCache::load(&scratch.path.to_string_lossy());
        let mut report =
            Verifier::new_with_hir(&program, &hir, "linux-x64").verify_program(&mut cache, false);
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        check_coverage(&program, &report).unwrap();
        assert_eq!(report.total_functions, 3);
        report.total_functions -= 1;
        assert!(check_coverage(&program, &report).is_err());
        report.total_functions += 1;
        report.proof_hashes.remove("main");
        assert!(check_coverage(&program, &report).is_err());
        let wrong = parse(&source.replace("ret 7", "ret 8"));
        assert_eq!(
            validate_hir(&wrong, &hir, 0).unwrap_err().code,
            "E_HIR_MIRROR"
        );
        assert!(validate_hir(&program, &hir, 1).is_err());
        hir.drops.clear();
        assert!(validate_hir(&program, &hir, 0).is_err());
    }
}
