use std::collections::BTreeSet;

use word_ast::{ast, Span};
use word_hash::ProofCache;
use word_hir::{HirError, HirIssue, HirIssueKind, HirProgram};
use word_ir::ir::IrModule;
use word_ir_lower::{CacheStats, CompileOptions, LowerOptions, OptLevel};
use word_verify::{CrateCapPolicy, Diagnostic, Verifier, VerifyReport};

use crate::json::{extract_line_col, json_str, json_str_array};

pub const UNVERIFIED_GENERIC_CODE: &str = "W_UNVERIFIED_GENERIC";
const UNVERIFIED_GENERIC_MESSAGE: &str =
    "generic template(s) are never instantiated and therefore NOT verified";

pub(crate) fn mono_code_and_hint(message: &str) -> (&'static str, &'static str) {
    const CODES: &[(&str, &str)] = &[
        (
            "E_CLOSURE_INFER",
            "annotate the closure parameter or result type, or supply a callable bound",
        ),
        (
            "E_CLOSURE_ESCAPE",
            "invoke the closure locally or pass it to a statically bound callable parameter",
        ),
        (
            "E_CLOSURE_ALIAS",
            "finish the current borrow or callback before accessing its captured place",
        ),
        (
            "E_CLOSURE_ARITY",
            "match the number of callback arguments to the callable signature",
        ),
        (
            "E_CLOSURE_BOUND",
            "declare one callable bound for the static callback parameter",
        ),
        (
            "E_CLOSURE_EFFECT",
            "check the effects of the callback, arguments and captured values against their budgets",
        ),
        (
            "E_CLOSURE_KIND",
            "use FnMut for mutation or FnOnce when consuming a captured value",
        ),
        (
            "E_CLOSURE_MODE",
            "use the parameter ownership mode declared by the callable bound",
        ),
        (
            "E_CLOSURE_MOVE",
            "use a move closure to transfer ownership of a captured value",
        ),
        (
            "E_CLOSURE_ONCE",
            "consume this callback at most once on each path",
        ),
        (
            "E_CLOSURE_RANGE",
            "prove every call satisfies its input range and every return satisfies its result range",
        ),
        ("E_PARTIAL_MOVE", "move the entire owner into the closure"),
        ("E_RESOURCE_LEAK", "consume the linear resource on every path"),
        ("E_STACK_ESCAPE", "keep borrowed values within their original lifetime"),
        ("E_USE_AFTER_MOVE", "use the value before transferring ownership"),
        ("E_INT_OVERFLOW", "bound the callback input or use explicit wrapping arithmetic"),
        ("E_PRECOND_FAIL", "prove the argument lies within the callback's input range"),
        ("E_POSTCOND_FAIL", "prove the callback result satisfies its declared range"),
        ("E_POSTCOND_UNPROVEN", "strengthen the callback's result guarantee"),
        ("E_RANGE_WRITE", "preserve the declared range after mutation"),
        ("E_RANGE_BOUND", "use an integer range within the declared type's limits"),
        (
            "E_TYPE_MISMATCH",
            "check the operand and return types, including the exact Result error type for `?`",
        ),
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

pub fn order_diagnostics(diagnostics: &mut [Diagnostic]) {
    diagnostics.sort_by(|a, b| {
        fn key(d: &Diagnostic) -> (&str, &str, usize, usize, &str, &str, &str) {
            (
                &d.owner_crate,
                &d.file,
                d.line,
                d.col,
                d.code,
                &d.function,
                &d.message,
            )
        }
        key(a).cmp(&key(b))
    });
}

pub struct CheckedUnit {
    fragments: crate::fragments::Fragments,
    program: ast::Program,
    hir: HirProgram,
    exits: word_verify::ExitPlans,
    excluded_exports: BTreeSet<String>,
    target: String,
    hir_fallbacks: usize,
}

impl CheckedUnit {
    pub fn verify(
        program: ast::Program,
        target: &str,
        sources: &word_ast::SourceMap,
        policy: CrateCapPolicy,
        cache: Option<&mut ProofCache>,
        scheduler: &crate::scheduler::Scheduler,
    ) -> Result<(Self, VerifyReport), Vec<Diagnostic>> {
        let mut verifier = Verifier::new_for_target(&program, target)
            .with_sourcemap(sources)
            .with_cap_policy(policy);
        let enabled = cache.is_some();
        let mut report = verifier.verify_scheduled(cache, scheduler);
        if !report.diagnostics.is_empty() {
            order_diagnostics(&mut report.diagnostics);
            return Err(report.diagnostics);
        }
        let hir_fallbacks = verifier.hir_fallbacks();
        let (hir, exits) = verifier.into_checked_parts();
        validate_hir(&program, &hir, hir_fallbacks)
            .and_then(|()| check_coverage(&program, &report, &exits))
            .map_err(|error| vec![hir_diagnostic(error, sources)])?;
        Ok((
            Self {
                fragments: crate::fragments::Fragments::new(target, &report.proof_hashes, enabled),
                program,
                hir,
                exits,
                excluded_exports: BTreeSet::new(),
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
        self.excluded_exports.extend(names);
        self
    }

    pub fn select_executable_exports(&mut self) {
        let Some(entry) = self.program.functions.iter().find(|f| f.name == "main") else {
            return;
        };
        self.excluded_exports.extend(
            self.program
                .functions
                .iter()
                .filter(|f| f.is_pub && !f.is_extern_c && f.crate_name != entry.crate_name)
                .map(|f| f.name.clone()),
        );
    }

    pub fn header_program(&self) -> std::borrow::Cow<'_, ast::Program> {
        if self.excluded_exports.is_empty() && !self.program.functions.iter().any(|f| f.is_lemma) {
            return std::borrow::Cow::Borrowed(&self.program);
        }
        let mut header = self.program.clone();
        header
            .functions
            .retain(|f| !f.is_lemma && (f.is_extern_c || !self.excluded_exports.contains(&f.name)));
        std::borrow::Cow::Owned(header)
    }

    pub fn to_ir(&self, opts: LowerOptions, opt: OptLevel) -> Result<IrModule, String> {
        self.emit(opts, opt, false).map(|(module, _)| module)
    }

    #[cfg(test)]
    pub fn to_ir_with_lines(&self, opts: LowerOptions, opt: OptLevel) -> Result<IrModule, String> {
        self.emit(opts, opt, true).map(|(module, _)| module)
    }

    pub fn emit(
        &self,
        opts: LowerOptions,
        opt: OptLevel,
        track_lines: bool,
    ) -> Result<(IrModule, CacheStats), String> {
        word_ir_lower::compile_cached(
            &self.hir,
            &self.program,
            &self.exits,
            CompileOptions {
                opts,
                opt_level: opt,
                track_lines,
                contract_only: &self.excluded_exports,
            },
            &self.fragments,
        )
        .inspect(|_| self.fragments.commit())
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

fn check_coverage(
    program: &ast::Program,
    report: &VerifyReport,
    exits: &word_verify::ExitPlans,
) -> Result<(), HirError> {
    for f in &program.functions {
        let key = word_cap::fn_canonical_key(f);
        if !report.proof_hashes.contains_key(&key) || !exits.contains_key(&key) {
            return Err(HirError {
                owner_crate: f.crate_name.clone(),
                function: f.name.clone(),
                span: f.span,
                ..mismatch("missing proof or exit plan for concrete function")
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
    if exits.len() != expected
        || exits
            .keys()
            .any(|key| !report.proof_hashes.contains_key(key))
    {
        return Err(mismatch(
            "exit plans do not cover the verified functions and drops",
        ));
    }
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
        edits: Vec::new(),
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
    sources: &word_ast::SourceMap,
    policy: &CrateCapPolicy,
) -> Result<ast::Program, Box<Diagnostic>> {
    elaborate_checked(program, policy).map_err(|message| {
        let location = message.rsplit_once(" [file_id=").and_then(|(text, id)| {
            let id = id.strip_suffix(']')?.parse::<u32>().ok()?;
            Some((text, id))
        });
        let (message, file_id) = location.unwrap_or((&message, 0));
        let (owner, file) = location
            .and_then(|(_, id)| sources.get(id))
            .unwrap_or((crate_name, file));
        let (line, col) = extract_line_col(message);
        let (line, col) = (line.unwrap_or(0), col.unwrap_or(0));
        let (code, hint) = mono_code_and_hint(message);
        Box::new(Diagnostic {
            code,
            cause: word_verify::DiagCause::Semantic,
            crate_name: crate_name.to_string(),
            owner_crate: owner.to_string(),
            file: file.to_string(),
            function: String::new(),
            line,
            col,
            span: Span::with_file(file_id, line, col),
            message: message.to_string(),
            violated_contract: None,
            counterexample: None,
            edits: Vec::new(),
            known: Vec::new(),
            missing: None,
            repair_hint: hint.to_string(),
            fix_hint: Some(hint.to_string()),
        })
    })
}

pub fn elaborate_checked(
    program: &ast::Program,
    policy: &CrateCapPolicy,
) -> Result<ast::Program, String> {
    word_mono::elaborate_program_with(program, |resolved| {
        word_verify::checked_closure_plan_with_policy(resolved, policy)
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
    fn try_diagnostic_retains_imported_source_and_operator() {
        let mut sources = word_ast::SourceMap::new();
        sources.add_file("main", "main.word");
        let id = sources.add_file("dep", "dep.word");
        for body in [
            "fn f(x: Result<i64,u8>) -> Result<bool,i64> { x?; }",
            "fn f(x: Result<i64,u8>) -> Result<bool,u8> req x? > 0 { ret .Ok(true); }",
        ] {
            let source = format!("enum Result<T,E> {{ Ok(T), Err(E) }}\n{body}");
            let tokens = word_parse::lexer::tokenize_with_file(&source, id).unwrap();
            let program = word_parse::parser::Parser::new_with_file(tokens, id)
                .parse_program_raw()
                .unwrap();
            let diag = monomorphize(
                &program,
                "",
                "main",
                &sources,
                &CrateCapPolicy::unrestricted(),
            )
            .unwrap_err();
            assert_eq!(diag.code, "E_TYPE_MISMATCH");
            assert_eq!(diag.owner_crate, "dep");
            assert_eq!(diag.file, "dep.word");
            assert_eq!(
                diag.span,
                Span::with_file(id, 2, body.find('?').unwrap() + 1)
            );
        }
    }

    #[test]
    fn open_iface_does_not_mask_incomplete_concrete_method_namesake() {
        let source = "struct Wrap<T> { val: T }
                      iface Maker<T> { fn make(view self) -> Wrap<T>; }
                      fn make() -> i64 { ret 7; }";
        let program = monomorphize(
            &parse(source),
            "",
            "",
            &word_ast::SourceMap::new(),
            &CrateCapPolicy::unrestricted(),
        )
        .unwrap();
        let mut hir = word_hir::build_hir(&program);
        validate_hir(&program, &hir, 0).unwrap();
        hir.fns[0].ret_ty = word_hir::HirTy::Unknown("Wrap".into());
        let error = validate_hir(&program, &hir, 0).unwrap_err();
        assert_eq!(error.code, "E_HIR_INCOMPLETE");
        assert_eq!(error.span, program.functions[0].span);
    }

    #[test]
    fn jobs_preserve_checked_hir_and_live_functions() {
        let check = |jobs| {
            let program = parse(
                "fn a() -> i64 ens ret > 0 { ret 1; }
                fn b() -> i64 ens ret > 0 { ret a(); }
                fn c() -> i64 { ret 7; }
                fn dead() -> i64 { ret 8; }
                fn main() -> i64 { ret b(); }",
            );
            let (unit, report) = CheckedUnit::verify(
                program,
                "wasm32",
                &word_ast::SourceMap::new(),
                CrateCapPolicy::unrestricted(),
                None,
                &crate::scheduler::Scheduler::new(jobs),
            )
            .unwrap();
            let identities = unit
                .hir
                .fns
                .iter()
                .map(|f| {
                    let summary = unit
                        .hir
                        .summaries
                        .get_for_callee(&f.crate_name, &f.name)
                        .unwrap();
                    (
                        f.def_id,
                        f.owner_crate,
                        f.name.clone(),
                        summary.canonical_bytes(),
                    )
                })
                .collect::<Vec<_>>();
            let ir = unit
                .to_ir(LowerOptions::default(), OptLevel::Release)
                .unwrap();
            assert!(ir.fn_index.contains_key("main"));
            assert!(!ir.fn_index.contains_key("dead"));
            (identities, report.proof_hashes, ir.fn_index, ir.entry)
        };
        assert_eq!(check(1), check(2));
    }

    #[test]
    fn both_emitters_consume_the_checked_body() {
        let program = parse("fn main() -> i64 { ret 7; }");
        let (mut unit, _) = CheckedUnit::verify(
            program,
            "macos-arm64",
            &word_ast::SourceMap::new(),
            CrateCapPolicy::unrestricted(),
            None,
            &crate::scheduler::Scheduler::new(1),
        )
        .unwrap();
        let opts = LowerOptions::default();
        unit.to_ir(opts, OptLevel::Fast).unwrap();
        unit.to_ir_with_lines(opts, OptLevel::Release).unwrap();
        let exits = std::mem::take(&mut unit.exits);
        assert!(unit.to_ir(opts, OptLevel::Fast).is_err());
        assert!(unit.to_ir_with_lines(opts, OptLevel::Release).is_err());
        unit.exits = exits;
        unit.hir.fns.clear();
        for result in [
            unit.to_ir(opts, OptLevel::Fast),
            unit.to_ir_with_lines(opts, OptLevel::Release),
        ] {
            assert!(result.unwrap_err().contains("E_HIR_MIRROR"));
        }
    }

    #[test]
    fn try_moves_one_buffer_and_invalidates_its_old_alias() {
        let source = r#"
            struct Buf { ptr: i64 }
            drop Buf(self) eff { mem, raw_mem } { mem.free(self.ptr, 8) }
            enum Result<T, E> { Err(E) = 13, Ok(T) = 57 }
            fn propagate(own r: Result<Buf, Buf>) -> Result<Buf, Buf> eff { mem, raw_mem } {
                let payload = r?
                ret .Ok(payload)
            }
            fn main() -> i64 eff { mem, raw_mem } {
                let p = mem.alloc(8)
                let item: Result<Buf, Buf> = Result::Ok(Buf { ptr: p })
                let returned = propagate(item)
                ret 0
            }
        "#;
        let scratch = crate::link::TempDir::create().unwrap();
        let mut cache = ProofCache::load(&scratch.path.to_string_lossy());
        let mut check = |text: &str| {
            let program = word_mono::elaborate_program(&parse(text)).unwrap();
            CheckedUnit::verify(
                program,
                "macos-arm64",
                &word_ast::SourceMap::new(),
                CrateCapPolicy::unrestricted(),
                Some(&mut cache),
                &crate::scheduler::Scheduler::new(2),
            )
        };
        for case in [
            source.to_owned(),
            source.replace("Result::Ok", "Result::Err"),
        ] {
            let (unit, report) = check(&case).unwrap();
            let (cached, hit) = check(&case).unwrap();
            assert_eq!(hit.cached_hits, report.total_functions);
            for checked in [&unit, &cached] {
                let ir = checked
                    .to_ir(LowerOptions::default(), OptLevel::Release)
                    .unwrap();
                let result = word_ir_interp::interpret_entry(&ir).unwrap();
                assert_eq!(result.ret, word_ir_interp::InterpVal::Scalar(0));
            }
            let invalid = case.replace("ret 0", "ret mem.load_i64(p, 0)");
            let errors = check(&invalid).err().unwrap();
            assert!(
                errors.iter().any(|d| d.code == "E_USE_AFTER_FREE"),
                "{errors:?}"
            );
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
        let mut verifier = Verifier::new_with_hir(&program, &hir, "linux-x64");
        let mut report = verifier.verify_program(&mut cache, false);
        let (_, mut exits) = verifier.into_checked_parts();
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        check_coverage(&program, &report, &exits).unwrap();
        assert_eq!(report.total_functions, 3);
        report.total_functions -= 1;
        assert!(check_coverage(&program, &report, &exits).is_err());
        report.total_functions += 1;
        let (key, plan) = exits.pop_last().unwrap();
        assert!(check_coverage(&program, &report, &exits).is_err());
        exits.insert(key, plan);
        report.proof_hashes.remove("main");
        assert!(check_coverage(&program, &report, &exits).is_err());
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
