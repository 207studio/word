use std::collections::{BTreeMap, BTreeSet};
use word_hir::canonical_key;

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

const PROOF_CALL: &str = "proof calls require a statically known pure function";
const PROOF_CALL_HINT: &str =
    "bind the closure call result to a local variable first: let r = f(...); assert(r == ...);";

const LOOP_OLD_CONTEXT: &str = "before the loop to reference pre-loop values in `inv`";
const LOOP_OLD_HINT: &str =
    "capture the initial value before the loop (e.g. `let x0 = x;`) and reference `x0` in `inv`";

pub(crate) fn mono_code_and_hint(message: &str) -> (&'static str, &'static str) {
    if message.contains(LOOP_OLD_CONTEXT) {
        return ("E_LOOP_OLD", LOOP_OLD_HINT);
    }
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
        ("E_DUPLICATE_PATTERN", "remove the unreachable pattern or narrow the preceding arms"),
        ("E_NON_EXHAUSTIVE_MATCH", word_parse::ParseIssue::MATCH_HINT),
        ("E_UNKNOWN_VARIANT", "use a declared variant of the matched enum"),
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

pub fn order_diagnostics(
    diagnostics: &mut Vec<Diagnostic>,
    program: &ast::Program,
    sources: &word_ast::SourceMap,
) {
    if diagnostics.iter().any(|d| {
        !d.owner_crate.starts_with("std-")
            && (d.code.starts_with("E_IFACE_SIG")
                || d.code == "E_TYPE_MISMATCH"
                    && d.message.contains("impl ")
                    && d.message.contains("iface "))
    }) {
        diagnostics.retain(|d| {
            !d.owner_crate.starts_with("std-")
                || !program.functions.iter().any(|f| {
                    f.mono_origin.is_some() && f.name == d.function && f.crate_name == d.owner_crate
                })
        });
    }
    for d in diagnostics.iter_mut() {
        if let Some(edit) = crate::fix::missing_effect_edit(d, program, sources) {
            d.edits.push(edit);
        }
        if d.code == "E_OLD_POSITION" && d.message.contains(LOOP_OLD_CONTEXT) {
            d.code = "E_LOOP_OLD";
            d.repair_hint = LOOP_OLD_HINT.into();
            d.fix_hint = Some(LOOP_OLD_HINT.into());
        }
    }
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

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum ArtifactKind {
    Executable,
    Object,
    WasmModule,
    Pal,
    #[cfg(unix)]
    TestHarness,
    #[default]
    CheckOnly,
}

impl ArtifactKind {
    pub fn build(target: &str, object: bool) -> Self {
        if target == "wasm32" {
            Self::WasmModule
        } else if object {
            Self::Object
        } else {
            Self::Executable
        }
    }

    pub fn for_program(self, target: &str, program: &ast::Program) -> Self {
        if self == Self::Executable
            && crate::ws::is_apple_object_target(target)
            && !program.functions.iter().any(|f| f.name == "main")
        {
            Self::Object
        } else {
            self
        }
    }

    pub fn keep_public(self) -> bool {
        matches!(self, Self::Object | Self::WasmModule)
    }

    fn manifest(self, owner: Option<&str>, crate_name: &str) -> bool {
        self == Self::Object
            || self == Self::WasmModule && owner.is_none_or(|name| name == crate_name)
    }

    fn root(self, f: &ast::FnDecl, owner: Option<&str>) -> bool {
        if f.is_proof() {
            return false;
        }
        match self {
            Self::CheckOnly => false,
            Self::Pal => {
                f.is_pub && f.is_extern_c && f.name == word_codegen::pal::PalSchemaV1::ENTRY
            }
            #[cfg(unix)]
            Self::TestHarness => f.name == crate::test::DISPATCH,
            _ => {
                f.name == "main"
                    || f.is_extern_c
                    || f.is_pub
                        && f.mono_origin.is_none()
                        && self.manifest(owner, &f.crate_name)
                        && (self == Self::Object
                            || owner.is_none_or(str::is_empty)
                            || f.method_name.is_none())
            }
        }
    }

    fn owner(program: &ast::Program) -> Option<&str> {
        program
            .functions
            .iter()
            .find(|f| f.name == "main")
            .map(|f| f.crate_name.as_str())
    }

    fn abi_items(self, program: &ast::Program) -> impl Iterator<Item = (&str, String)> {
        let owner = Self::owner(program);
        let structs = program
            .structs
            .iter()
            .filter(move |s| s.is_pub && self.manifest(owner, &s.crate_name))
            .map(|s| (s.name.as_str(), canonical_key(&s.crate_name, &s.name)));
        let enums = program
            .enums
            .iter()
            .filter(move |e| e.is_pub && self.manifest(owner, &e.crate_name))
            .map(|e| (e.name.as_str(), canonical_key(&e.crate_name, &e.name)));
        let constants = program
            .consts
            .iter()
            .filter(move |c| c.is_pub && self.manifest(owner, &c.crate_name))
            .map(|c| {
                (
                    c.name.as_str(),
                    format!("const {}", canonical_key(&c.crate_name, &c.name)),
                )
            });
        structs.chain(enums).chain(constants)
    }

    pub fn declarations(self, program: &ast::Program) -> BTreeSet<String> {
        let owner = Self::owner(program);
        program
            .functions
            .iter()
            .filter(|f| self.root(f, owner))
            .map(|f| f.name.clone())
            .chain(self.abi_items(program).map(|(name, _)| name.to_owned()))
            .collect()
    }

    fn label(self, target: &str) -> &'static str {
        match self {
            Self::Pal if target == "wasm32" => "wasm_module",
            Self::Object | Self::Pal => "object",
            Self::WasmModule => "wasm_module",
            Self::Executable => "executable",
            Self::CheckOnly => "check_only",
            #[cfg(unix)]
            Self::TestHarness => "test_harness",
        }
    }
}

#[derive(Default)]
pub struct Roots {
    declared: BTreeSet<String>,
    pub check: BTreeSet<String>,
    instantiated: BTreeSet<String>,
    pub emit: BTreeSet<String>,
    emitted: BTreeSet<String>,
    pub expose: BTreeMap<String, String>,
    pub abi_types: BTreeSet<String>,
    pub reason: BTreeMap<String, String>,
}

impl Roots {
    pub(crate) fn select(
        &mut self,
        program: &ast::Program,
        kind: ArtifactKind,
    ) -> Result<(), String> {
        if kind == ArtifactKind::CheckOnly {
            return Ok(());
        }
        self.abi_types
            .extend(kind.abi_items(program).map(|(_, key)| key));
        let owner = ArtifactKind::owner(program);
        let mut seeds = word_mono::MonoSeeds {
            functions: program
                .functions
                .iter()
                .filter(|f| kind.root(f, owner))
                .map(|f| canonical_key(&f.crate_name, &f.name))
                .collect(),
            abi_types: self.abi_types.clone(),
        };
        if kind.keep_public() {
            let public = word_mono::public_instances(program)?;
            seeds.functions.extend(
                program
                    .functions
                    .iter()
                    .filter(|f| {
                        kind.manifest(owner, &f.crate_name) && f.is_pub && f.mono_origin.is_some()
                    })
                    .map(|f| canonical_key(&f.crate_name, &f.name))
                    .filter(|key| public.contains(key)),
            );
        }
        let planned = word_mono::plan(program, &seeds, word_mono::PlanMode::Emit)?;
        self.reason = planned.reason;
        for f in &planned.program.functions {
            let key = canonical_key(&f.crate_name, &f.name);
            self.emit.insert(key.clone());
            if kind.root(f, owner) || kind.keep_public() && f.is_pub {
                let symbol = if f.is_extern_c {
                    f.name.rsplit("::").next().unwrap_or(&f.name)
                } else {
                    &f.name
                };
                if self.expose.insert(symbol.into(), key).is_some() {
                    return Err(format!("duplicate export '{symbol}'"));
                }
            }
        }
        Ok(())
    }

    pub fn record_declarations(&mut self, program: &ast::Program) {
        self.declared.extend(
            program
                .functions
                .iter()
                .map(|f| canonical_key(&f.crate_name, &f.name)),
        );
    }

    pub fn record_crate(&mut self, program: &ast::Program, result: &crate::ws::CrateVerifyResult) {
        self.record_declarations(program);
        self.check.extend(result.checked.iter().cloned());
        self.instantiated.extend(result.instances.iter().cloned());
    }

    fn validate_module(&self, program: &ast::Program, module: &IrModule) -> Result<(), String> {
        let mut exports: BTreeSet<_> = self.expose.values().map(String::as_str).collect();
        for f in &program.functions {
            let key = canonical_key(&f.crate_name, &f.name);
            if let Some(id) = module.fn_index.get(&f.name) {
                let ir = module
                    .functions
                    .get(id.0 as usize)
                    .ok_or_else(|| format!("invalid lowered ID for {key}"))?;
                if ir.name != f.name || ir.crate_name != f.crate_name || !self.emit.contains(&key) {
                    return Err(format!("lowered body outside emission plan: {key}"));
                }
                let exposed = exports.remove(key.as_str());
                if ir.is_extern_c != f.is_extern_c || ir.is_pub != (f.is_pub && exposed) {
                    return Err(format!("lowered ABI disagrees with export plan: {key}"));
                }
            }
        }
        if let Some(key) = exports.first() {
            return Err(format!("missing lowered export: {key}"));
        }
        Ok(())
    }

    pub fn record_module(&mut self, module: &IrModule) {
        let key = |f: &word_ir::IrFunc| canonical_key(&f.crate_name, &f.name);
        self.emitted = module.functions.iter().map(key).collect();
        for f in &module.functions {
            for id in word_ir::live::targets(f) {
                let target = &module.functions[id.0 as usize];
                self.reason.entry(key(target)).or_insert_with(|| key(f));
            }
        }
    }

    fn json(&self) -> String {
        let strings = |s: &BTreeSet<String>| json_str_array(s.iter().map(String::as_str));
        let reason = self
            .reason
            .iter()
            .map(|(k, v)| format!("{}: {}", json_str(k), json_str(v)))
            .collect::<Vec<_>>()
            .join(", ");
        format!(
            r#"{{"declared": {}, "check": {}, "instantiated": {}, "emit": {}, "emitted": {}, "expose": {}, "abi_types": {}, "reason": {{{}}}}}"#,
            strings(&self.declared),
            strings(&self.check),
            strings(&self.instantiated),
            strings(&self.emit),
            strings(&self.emitted),
            json_str_array(self.expose.keys().map(String::as_str)),
            strings(&self.abi_types),
            reason
        )
    }

    pub fn report_fields(
        &self,
        plan: Option<&word_ir::live::RuntimePlan>,
        target: &str,
        kind: ArtifactKind,
        bytes: &[u8],
        object: Option<&[u8]>,
        agent: bool,
    ) -> Result<String, String> {
        let plan = plan.ok_or_else(|| format!("missing runtime plan for {target}"))?;
        let json = word_codegen::size::report_with_format(
            plan,
            target,
            kind.label(target),
            bytes,
            object,
            agent,
        )?;
        if !agent {
            return Ok(json);
        }
        Ok(format!(
            r#""size_report": {json}, "roots": {}, "#,
            self.json()
        ))
    }
}

pub struct CheckedUnit {
    pub runtime_checks: word_hir::RuntimeChecks,
    pub kind: ArtifactKind,
    pub roots: Roots,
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
        expanded: impl Into<Expansion>,
        target: &str,
        sources: &word_ast::SourceMap,
        policy: CrateCapPolicy,
        cache: Option<&mut ProofCache>,
        scheduler: &crate::scheduler::Scheduler,
    ) -> Result<(Self, VerifyReport), Box<VerifyReport>> {
        let Expansion { program } = expanded.into();
        let mut verifier = Verifier::new_for_target(&program, target)
            .with_options(&scheduler.proof)
            .with_sourcemap(sources)
            .with_cap_policy(policy);
        let enabled = cache
            .as_ref()
            .is_some_and(|c| c.record_root().is_absolute());
        let mut report = verifier.verify_scheduled(cache, scheduler);
        if !report.diagnostics.is_empty() {
            order_diagnostics(&mut report.diagnostics, &program, sources);
            return Err(Box::new(report));
        }
        let hir_fallbacks = verifier.hir_fallbacks();
        let (hir, exits) = verifier.into_checked_parts();
        if let Err(error) = validate_hir(&program, &hir, hir_fallbacks)
            .and_then(|()| check_coverage(&program, &report, &exits))
        {
            report.diagnostics.push(hir_diagnostic(error, sources));
            return Err(Box::new(report));
        }
        Ok((
            Self {
                runtime_checks: report.runtime_checks.clone(),
                kind: ArtifactKind::CheckOnly,
                roots: Roots {
                    check: exits.keys().cloned().collect(),
                    instantiated: concrete_instances(&program),
                    ..Default::default()
                },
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

    pub fn select(
        mut self,
        kind: ArtifactKind,
        sources: &word_ast::SourceMap,
    ) -> Result<Self, Vec<Diagnostic>> {
        self.kind = kind.for_program(&self.target, &self.program);
        self.roots
            .select(&self.program, self.kind)
            .map_err(|msg| vec![hir_diagnostic(mismatch(msg), sources)])?;
        let exposed: BTreeSet<_> = self.roots.expose.values().collect();
        self.excluded_exports = self
            .program
            .functions
            .iter()
            .filter(|f| !exposed.contains(&canonical_key(&f.crate_name, &f.name)))
            .map(|f| f.name.clone())
            .collect();
        Ok(self)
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
        let result = word_ir_lower::compile_selected(
            &self.hir,
            &self.program,
            &self.exits,
            CompileOptions {
                runtime_checks: self.runtime_checks.clone(),
                opts,
                opt_level: opt,
                track_lines,
                contract_only: &self.excluded_exports,
            },
            &self.fragments,
            (self.kind != ArtifactKind::CheckOnly).then_some(&self.roots.expose),
        )?;
        if self.kind != ArtifactKind::CheckOnly {
            self.roots.validate_module(&self.program, &result.0)?;
        }
        self.fragments.commit();
        Ok(result)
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

#[derive(Debug)]
pub struct Expansion {
    pub program: ast::Program,
}

fn mono_context<'a>(
    program: &ast::Program,
    span: Span,
    code: &str,
    message: &'a str,
) -> (String, &'a str) {
    let detail = message
        .strip_prefix(&format!("line {}:{}: ", span.line, span.col))
        .unwrap_or(message);
    let detail = detail.strip_prefix(&format!("{code}: ")).unwrap_or(detail);
    let position = |s: Span| (s.line, s.col);
    let owner = program
        .functions
        .iter()
        .filter(|f| f.span.file_id == span.file_id && position(f.span) <= position(span))
        .max_by_key(|f| position(f.span))
        .filter(|f| {
            !program
                .structs
                .iter()
                .map(|s| s.span)
                .chain(program.enums.iter().map(|s| s.span))
                .chain(program.ifaces.iter().map(|s| s.span))
                .chain(program.consts.iter().map(|s| s.span))
                .chain(program.type_aliases.iter().map(|s| s.span))
                .chain(program.resources.iter().map(|s| s.span))
                .chain(program.drops.iter().map(|s| s.span))
                .chain(program.extern_fns.iter().map(|s| s.span))
                .any(|s| {
                    s.file_id == span.file_id
                        && position(f.span) < position(s)
                        && position(s) <= position(span)
                })
        })
        .map(|f| {
            crate::ws::demangle_local(&word_pkg::normalize_crate_ident(&f.crate_name), &f.name)
                .to_owned()
        })
        .unwrap_or_default();
    (owner, detail)
}

impl From<ast::Program> for Expansion {
    fn from(program: ast::Program) -> Self {
        Self { program }
    }
}

pub(crate) fn mono_diagnostic(
    program: &ast::Program,
    file: &str,
    crate_name: &str,
    sources: &word_ast::SourceMap,
    message: String,
) -> Diagnostic {
    let location = message.rsplit_once(" [file_id=").and_then(|(text, id)| {
        let id = id.strip_suffix(']')?.parse::<u32>().ok()?;
        Some((text, id))
    });
    let (message, file_id) = location.unwrap_or((&message, 0));
    let (owner, file) = location
        .and_then(|(_, id)| sources.get(id))
        .unwrap_or((crate_name, file));
    let (span, code, message, hint) =
        match word_pkg::resolve::unresolved_constructor(program, file_id, message) {
            Some((span, message, hint)) => (span, "E_UNKNOWN_FN", message, hint.to_string()),
            None => {
                let (line, col) = extract_line_col(message);
                let span = Span::with_file(file_id, line.unwrap_or(0), col.unwrap_or(0));
                let (code, hint) = mono_code_and_hint(message);
                let hint = word_pkg::resolve::method_hint(program, owner, message)
                    .unwrap_or_else(|| hint.to_string());
                (span, code, message.to_string(), hint)
            }
        };
    let (function, message) = mono_context(program, span, code, &message);
    let (message, hint) = if code == "E_MONO" && message.contains(PROOF_CALL) {
        (PROOF_CALL, PROOF_CALL_HINT.to_owned())
    } else {
        (message, hint)
    };
    Diagnostic {
        code,
        cause: word_verify::DiagCause::Semantic,
        crate_name: crate_name.to_string(),
        owner_crate: owner.to_string(),
        file: file.to_string(),
        function,
        line: span.line,
        col: span.col,
        span,
        message: message.to_owned(),
        violated_contract: None,
        counterexample: None,
        edits: Vec::new(),
        known: Vec::new(),
        missing: None,
        repair_hint: hint.clone(),
        fix_hint: Some(hint),
    }
}

pub fn monomorphize(
    program: &ast::Program,
    file: &str,
    crate_name: &str,
    sources: &word_ast::SourceMap,
    policy: &CrateCapPolicy,
    proof: &word_verify::ProofOptions,
) -> Result<Expansion, Vec<Diagnostic>> {
    let (expanded, issues, _) = word_mono::diagnose_program(program, |resolved, issues| {
        word_verify::collect_closure_plan(resolved, policy, proof, issues)
    });
    if let Some(program) = expanded.filter(|_| issues.is_empty()) {
        return Ok(Expansion { program });
    }
    let mut seen = BTreeSet::new();
    let mut diagnostics: Vec<_> = issues
        .into_iter()
        .map(|message| mono_diagnostic(program, file, crate_name, sources, message))
        .filter(|d| {
            seen.insert((
                d.span.file_id,
                d.line,
                d.col,
                d.code,
                d.function.clone(),
                d.message.clone(),
            ))
        })
        .collect();
    order_diagnostics(&mut diagnostics, program, sources);
    Err(diagnostics)
}

pub fn elaborate_checked(
    program: &ast::Program,
    policy: &CrateCapPolicy,
) -> Result<ast::Program, String> {
    word_mono::elaborate_program_with(program, |resolved| {
        word_verify::checked_closure_plan_with_policy(resolved, policy)
    })
}

pub fn modular_templates(
    program: &ast::Program,
    names: Vec<String>,
    owner: &str,
) -> BTreeSet<String> {
    let names: BTreeSet<_> = names.into_iter().collect();
    program
        .functions
        .iter()
        .filter(|f| {
            !f.type_params.is_empty()
                && (owner.is_empty() || f.crate_name == owner)
                && names.contains(&f.name)
        })
        .map(|f| format!("fn {}", canonical_key(&f.crate_name, &f.name)))
        .collect()
}

pub fn generic_templates(program: &ast::Program) -> BTreeSet<String> {
    let structs = program
        .structs
        .iter()
        .filter(|s| !s.type_params.is_empty())
        .map(|s| format!("struct {}", canonical_key(&s.crate_name, &s.name)));
    let enums = program
        .enums
        .iter()
        .filter(|e| !e.type_params.is_empty())
        .map(|e| format!("enum {}", canonical_key(&e.crate_name, &e.name)));
    let functions = program
        .functions
        .iter()
        .filter(|f| !f.type_params.is_empty())
        .map(|f| format!("fn {}", canonical_key(&f.crate_name, &f.name)));
    structs.chain(enums).chain(functions).collect()
}

pub fn concrete_instances(program: &ast::Program) -> BTreeSet<String> {
    program
        .functions
        .iter()
        .filter(|f| f.mono_origin.is_some())
        .map(|f| canonical_key(&f.crate_name, &f.name))
        .collect()
}

pub fn instantiated_templates(mono: &ast::Program) -> BTreeSet<String> {
    let structs = mono.structs.iter().filter_map(|s| {
        s.mono_origin
            .as_deref()
            .map(|n| format!("struct {}", canonical_key(&s.crate_name, n)))
    });
    let enums = mono.enums.iter().filter_map(|e| {
        e.mono_origin
            .as_deref()
            .map(|n| format!("enum {}", canonical_key(&e.crate_name, n)))
    });
    let functions = mono.functions.iter().filter_map(|f| {
        f.mono_origin
            .as_deref()
            .map(|n| format!("fn {}", canonical_key(&f.crate_name, n)))
    });
    structs.chain(enums).chain(functions).collect()
}

pub fn unverified_warning_json(unverified: &[String]) -> Option<String> {
    if unverified.is_empty() {
        return None;
    }
    Some(format!(
        "{{\"code\": {}, \"message\": {}, \"items\": {}}}",
        json_str(UNVERIFIED_GENERIC_CODE),
        json_str(UNVERIFIED_GENERIC_MESSAGE),
        json_str_array(unverified.iter().map(String::as_str)),
    ))
}

pub fn unverified_warning(unverified: &[String]) -> String {
    if unverified.is_empty() {
        return String::new();
    }
    format!(
        "warning[{}]: {}: {}\n",
        UNVERIFIED_GENERIC_CODE,
        UNVERIFIED_GENERIC_MESSAGE,
        unverified.join(", ")
    )
}

pub fn print_unverified_warning(unverified: &[String]) {
    eprint!("{}", unverified_warning(unverified));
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
    fn distinct_owners_do_not_share_generic_coverage() {
        let mut p = parse("fn id<T>(x:T)->T { ret x }");
        p.functions[0].crate_name = "left".into();
        let mut other = p.functions[0].clone();
        other.crate_name = "right".into();
        p.functions.push(other);
        let covered = modular_templates(&p, vec!["id".into()], "left");
        let missing: Vec<_> = generic_templates(&p)
            .difference(&covered)
            .cloned()
            .collect();
        assert_eq!(missing, ["fn right::id"]);
    }

    #[test]
    fn size_report_requires_a_recorded_plan() {
        let error = Roots::default()
            .report_fields(None, "wasm32", ArtifactKind::WasmModule, &[], None, true)
            .unwrap_err();
        assert!(error.contains("missing runtime plan"));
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
                &Default::default(),
            )
            .unwrap_err();
            let diag = &diag[0];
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
            &Default::default(),
        )
        .unwrap()
        .program;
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
                errors
                    .diagnostics
                    .iter()
                    .any(|d| d.code == "E_USE_AFTER_FREE"),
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
