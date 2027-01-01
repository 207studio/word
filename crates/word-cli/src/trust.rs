use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use word_ast::ast::{self, Expr, ExprKind, MatchArm, Stmt, StmtKind};
use word_hir::canonical_key;
use word_pkg::resolve::ResolvedWorkspace;
use word_verify::{audit_program_effects, runtime_recursive_functions, ProofOptions, SolverStats};

use crate::audit;
use crate::json::{json_str, json_str_array, relative_file};
use crate::pipeline::{self, ArtifactKind, CheckedUnit, Roots};

fn trusted_model(expr: &Expr) -> bool {
    matches!(&expr.kind, ExprKind::Call {callee,..} if callee == "trusted_model")
}

pub fn declaration_counts(program: &ast::Program) -> String {
    let recursive = runtime_recursive_functions(program);
    let mut counts = BTreeMap::from([
        ("functions", program.functions.len()),
        ("no_direct_marker", 0),
        ("raw_mem", 0),
        ("trusted_model", 0),
        ("ffi", 0),
        ("diverge", 0),
        ("stack_bound", 0),
        ("rt.trap", 0),
        ("trap_calls", 0),
        ("wrapping", 0),
        ("wrapping_calls", 0),
        ("extern_fns", program.extern_fns.len()),
        ("drops", program.drops.len()),
        (
            "trusted_fields",
            program
                .structs
                .iter()
                .flat_map(|s| &s.models)
                .filter(|m| trusted_model(&m.expr))
                .count(),
        ),
    ]);
    for f in &program.functions {
        let mut sites = IntrinsicSites::default();
        sites.function(f);
        let has = |effect: &str| f.effects.iter().any(|e| e == effect);
        let markers = [
            ("raw_mem", has("raw_mem")),
            ("ffi", has("ffi")),
            ("diverge", has("diverge")),
            ("trusted_model", f.ensures.iter().any(trusted_model)),
            (
                "stack_bound",
                recursive.contains(&word_cap::fn_canonical_key(f)),
            ),
            ("rt.trap", !sites.traps.is_empty()),
        ];
        for (name, set) in markers {
            *counts.entry(name).or_default() += usize::from(set);
        }
        *counts.entry("no_direct_marker").or_default() +=
            usize::from(!markers.iter().any(|(_, set)| *set));
        *counts.entry("trap_calls").or_default() += sites.traps.len();
        *counts.entry("wrapping").or_default() += usize::from(sites.wrapping != 0);
        *counts.entry("wrapping_calls").or_default() += sites.wrapping;
    }
    let fields = counts
        .into_iter()
        .map(|(name, value)| format!(r#""{name}": {value}"#))
        .collect::<Vec<_>>();
    format!("{{{}}}", fields.join(", "))
}

static SOLVER_UNAVAILABLE: std::sync::Once = std::sync::Once::new();
static SEED_WARNING: std::sync::OnceLock<(&str, String, String)> = std::sync::OnceLock::new();
const TARGET_MISS: &str = "W_TARGET_SEED_MISS";
const SEED_MISMATCH: &str = "W_STD_SEED_MISMATCH";

pub fn warn_seed(target: &str, mismatch: Option<&str>) {
    use std::io::Write;
    SEED_WARNING.get_or_init(|| {
        let (code, reason) = match mismatch {
            Some(name) => (SEED_MISMATCH, format!("seeded stdlib cache did not match current compiler/sources for '{name}' on target '{target}'")),
            None => (TARGET_MISS, format!("seeded stdlib cache does not contain target '{target}'")),
        };
        let message = format!("{reason}; missing proofs will be verified locally (run 'wordc ws verify <std_dir> --seed-std-cache --target={target}')");
        eprintln!("warning[{code}]: {message}");
        let _ = std::io::stderr().flush();
        (code, message, format!("{target} {}", mismatch.unwrap_or_default()))
    });
}

pub fn seed_notice() -> &'static str {
    SEED_WARNING.get().map_or("", |(_, _, notice)| notice)
}

pub fn replay_seed(notice: &str) {
    if let Some((target, name)) = notice.split_once(' ') {
        warn_seed(target, (!name.is_empty()).then_some(name));
    }
}

const SOLVER_CODE: &str = "W_SOLVER_UNAVAILABLE";
const SOLVER_MESSAGE: &str = "--solver=z3 requested but the version of z3 could not be determined";
const SOLVER_HINT: &str = "set WORD_Z3=/path/to/z3 or install z3 on PATH";

pub fn proof_flag(arg: &str, options: &mut ProofOptions) -> bool {
    match arg {
        "--solver=z3" => {
            options.enable_z3();
            if options.solver_identity().is_none() {
                SOLVER_UNAVAILABLE.call_once(|| {
                    eprintln!("warning[{SOLVER_CODE}]: {SOLVER_MESSAGE}. {SOLVER_HINT}")
                });
            }
        }
        "--runtime-checks" => options.runtime_checks = true,
        _ => return false,
    }
    true
}

pub fn solver_stats_field(options: &ProofOptions) -> String {
    if let Some(SolverStats {
        unsat,
        sat,
        unknown,
        errors,
    }) = options.solver_stats()
    {
        let queries = unsat + sat + unknown + errors;
        format!(
            r#""solver": "word-smt", "solver_fallback": {{"name": "z3", "queries": {queries}, "unsat": {unsat}, "sat": {sat}, "unknown": {unknown}, "errors": {errors}}}, "#
        )
    } else {
        String::new()
    }
}

const STRICT: [&str; 6] = [
    "raw_mem",
    "trusted_model",
    "ffi",
    "diverge",
    "stack_bound",
    "rt.trap",
];
const NON_STRICT: [&str; 3] = ["runtime_check", "z3", "unverified_generic"];

fn ordered_names() -> impl Iterator<Item = &'static str> {
    STRICT.into_iter().chain(NON_STRICT)
}

type Assumptions = BTreeSet<&'static str>;

#[derive(Debug, Clone, PartialEq, Eq)]
struct FfiCallSite {
    caller: String,
    callee: String,
    symbol: String,
    file_id: u32,
    file: String,
    line: usize,
    col: usize,
}

impl FfiCallSite {
    fn json(&self) -> String {
        format!(
            r#"{{"caller": {}, "callee": {}, "symbol": {}, "file": {}, "line": {}, "col": {}}}"#,
            json_str(&self.caller),
            json_str(&self.callee),
            json_str(&self.symbol),
            json_str(&self.file),
            self.line,
            self.col
        )
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Warning {
    code: &'static str,
    file: String,
    line: usize,
    col: usize,
    function: String,
    message: String,
    hint: Option<String>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Trust {
    user_assumptions: Assumptions,
    std_assumptions: Assumptions,
    std_crates: BTreeSet<String>,
    ffi_calls: Vec<FfiCallSite>,
    traps: TrapSites,
    runtime_checks: usize,
    crate_runtime_checks: usize,
    extra_warnings: BTreeSet<Warning>,
}

fn write_name(bytes: &mut Vec<u8>, name: &str) -> Option<()> {
    if name.is_empty() || name.contains('\0') {
        return None;
    }
    bytes.extend_from_slice(name.as_bytes());
    bytes.push(0);
    Some(())
}

fn read_name<'a>(data: &mut &'a [u8]) -> Option<&'a str> {
    let end = data.iter().position(|&b| b == 0)?;
    let name = std::str::from_utf8(&data[..end]).ok()?;
    *data = &data[end + 1..];
    Some(name)
}

fn read_number(data: &mut &[u8]) -> Option<u32> {
    let (n, rest) = data.split_first_chunk::<4>()?;
    *data = rest;
    Some(u32::from_le_bytes(*n))
}

pub struct RootLocations {
    pub id: u32,
    pub file: String,
    pub tokens: Vec<ast::Span>,
}

impl RootLocations {
    fn write(&self, bytes: &mut Vec<u8>, id: u32, line: usize, col: usize) -> Option<()> {
        bytes.extend(id.to_le_bytes());
        if id == self.id {
            let index = self
                .tokens
                .binary_search_by_key(&(line, col), |s| (s.line, s.col))
                .ok()?;
            bytes.extend(u32::try_from(index).ok()?.to_le_bytes());
        } else {
            bytes.extend(u32::try_from(line).ok()?.to_le_bytes());
            bytes.extend(u32::try_from(col).ok()?.to_le_bytes());
        }
        Some(())
    }

    fn read(&self, data: &mut &[u8]) -> Option<ast::Span> {
        let id = read_number(data)?;
        let first = read_number(data)? as usize;
        if id == self.id {
            return self.tokens.get(first).copied();
        }
        let col = read_number(data)? as usize;
        (first > 0 && col > 0).then(|| ast::Span::with_file(id, first, col))
    }
}

impl Trust {
    pub fn encode_strict(&self, root: &RootLocations) -> Option<Vec<u8>> {
        if !self.extra_warnings.is_empty() {
            return None;
        }
        let mut bytes = Vec::new();
        for group in [&self.user_assumptions, &self.std_assumptions] {
            if !group.iter().all(|name| STRICT.contains(name)) {
                return None;
            }
            bytes.extend(STRICT.map(|name| u8::from(group.contains(name))));
        }
        for name in &self.std_crates {
            write_name(&mut bytes, name)?;
        }
        bytes.push(0);
        for call in &self.ffi_calls {
            write_name(&mut bytes, &call.caller)?;
            write_name(&mut bytes, &call.callee)?;
            write_name(&mut bytes, &call.symbol)?;
            root.write(&mut bytes, call.file_id, call.line, call.col)?;
            if call.file_id != root.id {
                write_name(&mut bytes, &call.file)?;
            }
        }
        bytes.push(0);
        for site in &self.traps.0 {
            root.write(&mut bytes, site.file_id, site.line, site.col)?;
            for name in &site.path {
                write_name(&mut bytes, name)?;
            }
            bytes.push(0);
        }
        Some(bytes)
    }

    pub fn decode_strict(mut data: &[u8], root: &RootLocations) -> Option<Self> {
        let mut trust = Self::default();
        for group in [&mut trust.user_assumptions, &mut trust.std_assumptions] {
            for name in STRICT {
                let (flag, rest) = data.split_first()?;
                data = rest;
                match flag {
                    0 => {}
                    1 => {
                        group.insert(name);
                    }
                    _ => return None,
                }
            }
        }
        loop {
            let name = read_name(&mut data)?;
            if name.is_empty() {
                break;
            }
            if !trust.std_crates.insert(name.to_owned()) {
                return None;
            }
        }
        loop {
            let caller = read_name(&mut data)?;
            if caller.is_empty() {
                break;
            }
            let callee = read_name(&mut data)?;
            let symbol = read_name(&mut data)?;
            let ast::Span { file_id, line, col } = root.read(&mut data)?;
            let file = if file_id == root.id {
                &root.file
            } else {
                read_name(&mut data)?
            };
            if callee.is_empty() || symbol.is_empty() || file.is_empty() || line == 0 || col == 0 {
                return None;
            }
            trust.ffi_calls.push(FfiCallSite {
                caller: caller.to_owned(),
                callee: callee.to_owned(),
                symbol: symbol.to_owned(),
                file_id,
                file: file.to_owned(),
                line,
                col,
            });
        }
        while !data.is_empty() {
            let ast::Span { file_id, line, col } = root.read(&mut data)?;
            let mut path = Vec::new();
            loop {
                let name = read_name(&mut data)?;
                if name.is_empty() {
                    break;
                }
                path.push(name.to_owned());
            }
            if !trust.traps.0.insert(TrapSite {
                path,
                file_id,
                line,
                col,
            }) {
                return None;
            }
        }
        Some(trust)
    }

    fn group(&mut self, owner: &str) -> &mut Assumptions {
        let name = owner.split_once("::").map_or(owner, |(name, _)| name);
        if self.std_crates.contains(name) {
            &mut self.std_assumptions
        } else {
            &mut self.user_assumptions
        }
    }

    pub fn of_program(program: &ast::Program) -> Self {
        Self::default().scan(program)
    }

    fn scan(mut self, program: &ast::Program) -> Self {
        let report = audit_program_effects(program, &BTreeMap::new());
        for (key, direct) in &report.fn_direct_effects {
            self.declared(key, direct);
        }
        for f in &program.functions {
            self.declared(&f.crate_name, &f.effects);
            if f.ensures.iter().any(trusted_model) {
                self.group(&f.crate_name).insert("trusted_model");
            }
        }
        for d in &program.drops {
            self.declared(&d.crate_name, &d.effects);
        }
        for e in &program.extern_fns {
            self.group(&e.crate_name).insert("ffi");
            self.declared(&e.crate_name, &e.effects);
        }
        for iface in &program.ifaces {
            for method in &iface.methods {
                self.declared(&iface.crate_name, &method.effects);
            }
        }
        for s in &program.structs {
            if s.models.iter().any(|m| trusted_model(&m.expr)) {
                self.group(&s.crate_name).insert("trusted_model");
            }
        }
        for key in runtime_recursive_functions(program) {
            self.group(&key).insert("stack_bound");
        }
        self.with_traps(Some(TrapSites::scan(program, None)))
    }

    fn declared<'a>(&mut self, owner: &str, effects: impl IntoIterator<Item = &'a String>) {
        for effect in effects {
            if let Some(name) = ["raw_mem", "ffi", "diverge"]
                .into_iter()
                .find(|name| *name == effect)
            {
                self.group(owner).insert(name);
            }
        }
    }

    pub fn with_calls(mut self, program: &ast::Program, sources: &word_ast::SourceMap) -> Self {
        if program.extern_fns.is_empty() {
            return self;
        }
        let mut sites = IntrinsicSites {
            externs: program.extern_fns.iter().map(|e| e.name.as_str()).collect(),
            ..IntrinsicSites::default()
        };
        for f in &program.functions {
            sites.function(f);
            for (callee, span) in sites.calls.drain(..) {
                let Some((_, file)) = sources.get(span.file_id) else {
                    continue;
                };
                let caller = match f.crate_name.as_str() {
                    "" => f.name.clone(),
                    "root" => crate::ws::demangle_local("root", &f.name).to_owned(),
                    owner => {
                        let ident = word_pkg::normalize_crate_ident(owner);
                        canonical_key(owner, crate::ws::demangle_local(&ident, &f.name))
                    }
                };
                let symbol = callee
                    .rsplit_once("__")
                    .map_or(callee.as_str(), |(_, bare)| bare)
                    .to_owned();
                self.ffi_calls.push(FfiCallSite {
                    caller,
                    callee,
                    symbol,
                    file_id: span.file_id,
                    file: relative_file(file).to_owned(),
                    line: span.line,
                    col: span.col,
                });
            }
        }
        self
    }

    pub fn relocate_calls(mut self, staging: &Path, output: &Path) -> Self {
        let staging = staging.to_string_lossy();
        let prefix = Path::new(relative_file(&staging));
        for call in &mut self.ffi_calls {
            if let Ok(file) = Path::new(&call.file).strip_prefix(prefix) {
                call.file = relative_file(&output.join(file).to_string_lossy()).to_owned();
            }
        }
        self
    }

    pub fn of_crates<'a>(
        ws: &ResolvedWorkspace,
        crates: impl IntoIterator<Item = &'a String>,
    ) -> Self {
        let root = crate::load::std_root(&ws.graph.root_dir, None)
            .ok()
            .flatten();
        Self::of_workspace(ws, crates, root.as_deref())
    }

    pub fn of_workspace<'a>(
        ws: &ResolvedWorkspace,
        crates: impl IntoIterator<Item = &'a String>,
        std_root: Option<&Path>,
    ) -> Self {
        let mut trust = Self::default();
        let program = audit::declarations(
            ws,
            crates.into_iter().inspect(|name| {
                if let Some(root) = std_root {
                    let spec = &ws.graph.crates[*name];
                    if spec.manifest_path.ends_with("Word.toml")
                        && spec
                            .root_dir
                            .canonicalize()
                            .is_ok_and(|dir| dir.starts_with(root))
                    {
                        trust.std_crates.insert((*name).clone());
                    }
                }
            }),
        );
        trust.scan(&program).with_calls(&program, &ws.source_map)
    }

    pub fn for_unit(self, unit: &CheckedUnit) -> Self {
        if self.traps.0.is_empty() {
            return self;
        }
        self.with_traps(TrapSites::for_unit(unit))
    }

    pub fn with_traps(mut self, traps: Option<TrapSites>) -> Self {
        if let Some(traps) = traps {
            self.std_assumptions.remove("rt.trap");
            for site in &traps.0 {
                if let Some(key) = site.path.last() {
                    self.group(key.split_whitespace().last().unwrap_or(key))
                        .insert("rt.trap");
                }
            }
            self.traps = traps;
        }
        self
    }

    pub fn union(&self, mut other: Self) -> Self {
        other.traps.0.extend(self.traps.0.iter().cloned());
        other.user_assumptions.extend(&self.user_assumptions);
        other.std_assumptions.extend(&self.std_assumptions);
        other.std_crates.extend(self.std_crates.iter().cloned());
        other.ffi_calls.extend(self.ffi_calls.iter().cloned());
        other.runtime_checks += self.runtime_checks;
        other.crate_runtime_checks += self.crate_runtime_checks;
        other
            .extra_warnings
            .extend(self.extra_warnings.iter().cloned());
        other
    }

    pub fn with_input(mut self, file: &str, program: &ast::Program) -> Self {
        if program.imports.is_empty()
            && program.uses.is_empty()
            && program.consts.is_empty()
            && program.resources.is_empty()
            && program.structs.is_empty()
            && program.enums.is_empty()
            && program.type_aliases.is_empty()
            && program.ifaces.is_empty()
            && program.iface_impls.is_empty()
            && program.functions.is_empty()
            && program.dispatch_tables.is_empty()
            && program.drops.is_empty()
            && program.extern_fns.is_empty()
        {
            self.extra_warnings.insert(Warning {
                code: "W_EMPTY_INPUT",
                file: file.to_owned(),
                line: 1,
                col: 1,
                function: String::new(),
                message: "input has no top-level items to verify".into(),
                hint: Some("check the input path and file contents".into()),
            });
        }
        self
    }

    pub fn with_warnings(mut self, warnings: &[word_verify::Diagnostic]) -> Self {
        for w in warnings {
            self.extra_warnings.insert(Warning {
                code: w.code,
                file: w.file.clone(),
                line: w.line,
                col: w.col,
                function: w.function.clone(),
                message: w.message.clone(),
                hint: w.fix_hint.clone(),
            });
        }
        self
    }

    pub fn with_check_origins(mut self, results: &[crate::ws::CrateVerifyResult]) -> Self {
        for result in results.iter().filter(|result| result.runtime_checks > 0) {
            self.group(&result.crate_name).insert("runtime_check");
        }
        self
    }

    pub fn with_proof(mut self, proof: &ProofOptions, runtime_checks: usize) -> Self {
        self.runtime_checks = runtime_checks;
        if runtime_checks > 0 && !self.std_assumptions.contains("runtime_check") {
            self.user_assumptions.insert("runtime_check");
        }
        if proof.used_z3() {
            self.user_assumptions.insert("z3");
        }
        self
    }

    pub fn with_crate_checks(mut self, crate_runtime_checks: usize) -> Self {
        self.crate_runtime_checks = crate_runtime_checks;
        if crate_runtime_checks > 0 && !self.std_assumptions.contains("runtime_check") {
            self.user_assumptions.insert("runtime_check");
        }
        self
    }

    pub fn has_guards(&self) -> bool {
        self.runtime_checks > 0 || self.crate_runtime_checks > 0
    }

    pub fn status(&self) -> &'static str {
        if !self.has_guards() {
            "proven"
        } else {
            "runtime_checked"
        }
    }

    pub fn with_unverified(mut self, unverified: &[String]) -> Self {
        for item in unverified {
            self.group(item.split_whitespace().last().unwrap_or(item))
                .insert("unverified_generic");
        }
        self
    }

    pub fn assumptions(&self) -> Vec<&'static str> {
        ordered_names()
            .filter(|name| {
                self.user_assumptions.contains(name) || self.std_assumptions.contains(name)
            })
            .collect()
    }

    pub fn qualifier(&self) -> Option<String> {
        let names = self.assumptions();
        (!names.is_empty()).then(|| format!("with trusted assumptions: {}", names.join(", ")))
    }

    pub fn verdict(&self) -> String {
        match self.qualifier() {
            Some(_) => self.proven(),
            None => "PROVEN OK".to_string(),
        }
    }

    pub fn proven(&self) -> String {
        match self.qualifier() {
            Some(q) if self.has_guards() => format!("RUNTIME CHECKED ({q})"),
            Some(q) => format!("PROVEN ({q})"),
            None => "PROVEN".to_string(),
        }
    }

    pub fn json_field(&self) -> String {
        let mut fields = String::new();
        if self.has_guards() {
            fields = format!("\"runtime_checks\": {}, ", self.runtime_checks);
            if self.crate_runtime_checks > 0 {
                fields.push_str(&format!(
                    "\"crate_runtime_checks\": {}, ",
                    self.crate_runtime_checks
                ));
            }
        }
        if !self.traps.0.is_empty() {
            let sites = self.traps.0.iter().map(TrapSite::json).collect::<Vec<_>>();
            fields.push_str(&format!(r#""trap_sites": [{}], "#, sites.join(", ")));
        }
        let names = |group: &Assumptions| {
            json_str_array(ordered_names().filter(|name| group.contains(name)))
        };
        let calls = self
            .ffi_calls
            .iter()
            .map(FfiCallSite::json)
            .collect::<Vec<_>>();
        format!(
            r#"{fields}"user_trust_assumptions": {}, "std_trust_assumptions": {}, "ffi_calls": [{}], "trust_assumptions": {}"#,
            names(&self.user_assumptions),
            names(&self.std_assumptions),
            calls.join(", "),
            json_str_array(self.assumptions())
        )
    }

    pub fn human_warnings(&self) -> String {
        self.extra_warnings
            .iter()
            .map(|w| {
                let context = if w.function.is_empty() {
                    String::new()
                } else {
                    format!(" in fn {}", w.function)
                };
                format!(
                    "warning[{}] {}:{}:{}{context}: {}\n",
                    w.code,
                    relative_file(&w.file),
                    w.line,
                    w.col,
                    w.message
                )
            })
            .collect()
    }

    pub fn warning_denial(
        &self,
        deny: bool,
        unverified: &[String],
    ) -> Option<crate::json::Issue<'_>> {
        if !deny
            || (self.extra_warnings.is_empty()
                && unverified.is_empty()
                && !SOLVER_UNAVAILABLE.is_completed())
        {
            return None;
        }
        let warning = self
            .extra_warnings
            .iter()
            .find(|w| !w.file.is_empty() && w.line > 0);
        Some(crate::json::Issue {
            code: "E_WARNINGS_DENIED",
            file: warning.map(|w| w.file.as_str()),
            line: warning.map(|w| w.line),
            col: warning.map(|w| w.col),
            fn_name: warning
                .map(|w| w.function.as_str())
                .filter(|name| !name.is_empty()),
            message: "verification warnings are errors under --deny-warnings",
            fix_hint: Some("resolve the reported warnings or omit --deny-warnings"),
            ..Default::default()
        })
    }

    fn warnings(&self, unverified: &[String]) -> Vec<String> {
        let mut warnings = Vec::new();
        if let Some((code, message, _)) = SEED_WARNING.get() {
            warnings.push(format!(
                r#"{{"code": "{code}", "message": {}}}"#,
                json_str(message)
            ));
        }
        if let Some(warning) = pipeline::unverified_warning_json(unverified) {
            warnings.push(warning);
        }
        if SOLVER_UNAVAILABLE.is_completed() {
            warnings.push(format!(
                r#"{{"code": "{SOLVER_CODE}", "message": "{SOLVER_MESSAGE}", "hint": "{SOLVER_HINT}"}}"#
            ));
        }
        for w in &self.extra_warnings {
            let hint = w
                .hint
                .as_deref()
                .map_or_else(String::new, |h| format!(r#", "hint": {}"#, json_str(h)));
            warnings.push(format!(
                r#"{{"code": {}, "file": {}, "line": {}, "col": {}, "fn": {}, "message": {}{hint}}}"#,
                json_str(w.code),
                json_str(relative_file(&w.file)),
                w.line,
                w.col,
                json_str(&w.function),
                json_str(&w.message),
            ));
        }
        warnings
    }

    pub fn report_fields(&self, unverified: &[String]) -> String {
        format!(
            r#""warnings": [{}], {}"#,
            self.warnings(unverified).join(", "),
            self.json_field()
        )
    }

    pub fn print_proof(&self, options: &ProofOptions, agent: bool) {
        if options.is_default() {
            return;
        }
        if agent {
            eprintln!(
                r#"{{{}"status": "{}", {}}}"#,
                solver_stats_field(options),
                self.status(),
                self.report_fields(&[]),
            );
        } else {
            eprintln!("[wordc] {}", self.proven());
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct TrapSite {
    path: Vec<String>,
    file_id: u32,
    line: usize,
    col: usize,
}

impl TrapSite {
    fn json(&self) -> String {
        format!(
            r#"{{"path": {}, "file_id": {}, "line": {}, "col": {}}}"#,
            json_str_array(self.path.iter().map(String::as_str)),
            self.file_id,
            self.line,
            self.col
        )
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct TrapSites(BTreeSet<TrapSite>);

impl TrapSites {
    pub fn combine(mut sets: impl Iterator<Item = Option<Self>>) -> Option<Self> {
        let mut combined = sets.next()??;
        for set in sets {
            combined.0.extend(set?.0);
        }
        Some(combined)
    }

    fn scan(program: &ast::Program, roots: Option<&Roots>) -> Self {
        let mut sites = Self::default();
        let mut spans = IntrinsicSites::default();
        let mut record = |key: String, spans: &mut IntrinsicSites| {
            if spans.traps.is_empty() {
                return;
            }
            let mut path = Vec::new();
            if let Some(roots) = roots {
                if !roots.reason.contains_key(&key) && !roots.emit.contains(&key) {
                    spans.traps.clear();
                    return;
                }
                let mut current = &key;
                while let Some(parent) = roots.reason.get(current) {
                    if (parent == "root" && roots.expose.values().any(|name| name == current))
                        || (parent == "abi" && !roots.emit.contains(current))
                        || path.len() >= roots.reason.len()
                    {
                        break;
                    }
                    path.push(parent.clone());
                    current = parent;
                }
                path.reverse();
            }
            path.push(key);
            sites.0.extend(spans.traps.drain(..).map(|span| TrapSite {
                path: path.clone(),
                file_id: span.file_id,
                line: span.line,
                col: span.col,
            }));
        };
        for c in &program.consts {
            spans.expr(&c.value);
            record(
                format!("const {}", canonical_key(&c.crate_name, &c.name)),
                &mut spans,
            );
        }
        for a in &program.type_aliases {
            spans.exprs(&a.refinement);
            record(
                format!("type {}", canonical_key(&a.crate_name, &a.name)),
                &mut spans,
            );
        }
        for s in &program.structs {
            spans.exprs(s.defaults.iter().flatten());
            spans.exprs(&s.invariants);
            spans.exprs(s.models.iter().map(|m| &m.expr));
            record(
                format!("type {}", canonical_key(&s.crate_name, &s.name)),
                &mut spans,
            );
        }
        for f in &program.functions {
            spans.function(f);
            record(canonical_key(&f.crate_name, &f.name), &mut spans);
        }
        for i in &program.ifaces {
            for m in &i.methods {
                spans.params(&m.params);
                spans.exprs(&m.ret_refinement);
                spans.exprs(&m.requires);
                spans.exprs(&m.ensures);
                spans.exprs(&m.decreases);
                record(
                    format!("{}::{}", canonical_key(&i.crate_name, &i.name), m.name),
                    &mut spans,
                );
            }
        }
        for d in &program.drops {
            spans.stmts(&d.body);
            record(
                format!("drop {}", canonical_key(&d.crate_name, &d.type_name)),
                &mut spans,
            );
        }
        for e in &program.extern_fns {
            spans.params(&e.params);
            record(format!("extern {}", e.name), &mut spans);
        }
        sites
    }

    pub fn for_unit(unit: &CheckedUnit) -> Option<Self> {
        #[cfg(unix)]
        if unit.kind == ArtifactKind::TestHarness {
            return None;
        }
        let roots = (unit.kind != ArtifactKind::CheckOnly).then_some(&unit.roots);
        Self::rooted(unit.program(), unit.target(), roots)
    }

    fn rooted(program: &ast::Program, target: &str, roots: Option<&Roots>) -> Option<Self> {
        if !program.functions.iter().any(|f| f.name == "main") {
            return None;
        }
        if let Some(roots) = roots {
            return Some(Self::scan(program, Some(roots)));
        }
        let mut planned = Roots::default();
        planned
            .select(program, ArtifactKind::build(target, false))
            .ok()?;
        Some(Self::scan(program, Some(&planned)))
    }
}

#[derive(Default)]
struct IntrinsicSites<'a> {
    externs: BTreeSet<&'a str>,
    calls: Vec<(String, ast::Span)>,
    traps: Vec<ast::Span>,
    wrapping: usize,
}

impl IntrinsicSites<'_> {
    fn function(&mut self, f: &ast::FnDecl) {
        self.params(&f.params);
        self.exprs(&f.ret_refinement);
        self.exprs(&f.requires);
        self.exprs(&f.ensures);
        self.exprs(&f.decreases);
        self.stmts(&f.body);
    }

    fn params(&mut self, params: &[ast::Param]) {
        self.exprs(params.iter().filter_map(|p| p.refinement.as_ref()));
    }

    fn arms(&mut self, arms: &[MatchArm]) {
        for arm in arms {
            self.exprs(&arm.pattern);
            self.stmts(&arm.body);
        }
    }

    fn stmts(&mut self, stmts: &[Stmt]) {
        for stmt in stmts {
            match &stmt.kind {
                StmtKind::Let {
                    refinement, value, ..
                } => {
                    self.exprs(refinement);
                    self.expr(value);
                }
                StmtKind::LetMatch {
                    refinement,
                    scrutinee,
                    arms,
                    ..
                } => {
                    self.exprs(refinement);
                    self.expr(scrutinee);
                    self.arms(arms);
                }
                StmtKind::GhostLet { value, .. }
                | StmtKind::Assign { value, .. }
                | StmtKind::FieldAssign { value, .. }
                | StmtKind::Return(value)
                | StmtKind::Expr(value) => self.expr(value),
                StmtKind::PlaceAssign {
                    target: index,
                    value,
                }
                | StmtKind::IndexAssign { index, value, .. } => {
                    self.expr(index);
                    self.expr(value);
                }
                StmtKind::If {
                    cond,
                    then_body,
                    else_body,
                } => self.branch(cond, then_body, else_body),
                StmtKind::Match { scrutinee, arms } => {
                    self.expr(scrutinee);
                    self.arms(arms);
                }
                StmtKind::While {
                    test_prefix,
                    cond,
                    invariants,
                    decreases,
                    body,
                } => {
                    self.stmts(test_prefix);
                    self.expr(cond);
                    self.exprs(invariants);
                    self.exprs(decreases);
                    self.stmts(body);
                }
                StmtKind::Break
                | StmtKind::Continue
                | StmtKind::Transition { .. }
                | StmtKind::Consume { .. } => {}
            }
        }
    }

    fn branch(&mut self, cond: &Expr, then_body: &[Stmt], else_body: &[Stmt]) {
        self.expr(cond);
        self.stmts(then_body);
        self.stmts(else_body);
    }

    fn exprs<'a>(&mut self, exprs: impl IntoIterator<Item = &'a Expr>) {
        for expr in exprs {
            self.expr(expr);
        }
    }

    fn expr(&mut self, expr: &Expr) {
        match &expr.kind {
            ExprKind::Quantifier {
                lower, upper, body, ..
            } => self.exprs([&**lower, upper, body]),
            ExprKind::Closure(closure) => match &closure.body {
                ast::ClosureBody::Expr(body) => self.expr(body),
                ast::ClosureBody::Block(body) => self.stmts(body),
            },
            ExprKind::Int(_)
            | ExprKind::SpecInt(_)
            | ExprKind::RefSubject(_)
            | ExprKind::Bool(_)
            | ExprKind::Str(_)
            | ExprKind::Unit
            | ExprKind::Var(_)
            | ExprKind::Float(_)
            | ExprKind::NewResource { .. } => {}
            ExprKind::BinOp(_, l, r) | ExprKind::Index(l, r) => self.exprs([&**l, &**r]),
            ExprKind::UnOp(_, e)
            | ExprKind::Cast(e, _)
            | ExprKind::Try(e)
            | ExprKind::ArrayRepeat(e, _)
            | ExprKind::ArrayRepeatConst(e, _)
            | ExprKind::FieldAccess(e, _) => self.expr(e),
            ExprKind::Call { callee, args, .. } => {
                if self.externs.contains(callee.as_str()) {
                    self.calls.push((callee.clone(), expr.span));
                }
                match callee.as_str() {
                    "rt.trap" => self.traps.push(expr.span),
                    "wrapping_add" | "wrapping_sub" | "wrapping_mul" => self.wrapping += 1,
                    _ => {}
                }
                self.exprs(args);
            }
            ExprKind::MethodCall { receiver, args, .. } => {
                self.expr(receiver);
                self.exprs(args);
            }
            ExprKind::IfExpr {
                cond,
                then_body,
                else_body,
            } => self.branch(cond, then_body, else_body),
            ExprKind::MatchExpr { scrutinee, arms } => {
                self.expr(scrutinee);
                self.arms(arms);
            }
            ExprKind::ArrayLit(elems) => self.exprs(elems),
            ExprKind::StructLit { fields, .. } => self.exprs(fields.iter().map(|(_, e)| e)),
            ExprKind::EnumVariant { payload, .. } => self.exprs(payload.as_deref()),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use word_parse::{lexer, parser};

    fn parse(source: &str) -> ast::Program {
        let tokens = lexer::tokenize_with_file(source, 0).expect("tokens");
        parser::Parser::new_with_file(tokens, 0)
            .parse_program_syntax()
            .expect("parse")
    }

    fn names(source: &str) -> Vec<&'static str> {
        Trust::of_program(&parse(source)).assumptions()
    }

    #[test]
    fn pure_program_has_no_assumptions() {
        let trust = Trust::of_program(&parse("fn main() -> i64 { ret 0; }"));
        assert!(trust.assumptions().is_empty());
        assert_eq!(trust.verdict(), "PROVEN OK");
        assert_eq!(trust.proven(), "PROVEN");
        assert_eq!(
            trust.json_field(),
            r#""user_trust_assumptions": [], "std_trust_assumptions": [], "ffi_calls": [], "trust_assumptions": []"#
        );
    }

    #[test]
    fn declaration_markers_overlap_without_affecting_proof_status() {
        let program = parse(
            "opaque struct Region { n: i64 } model data: Seq<i64> = trusted_model(n)
             fn checked(n: i64) -> i64 { ret n +% n *% 2; }
             fn f() eff { diverge } { rt.trap(); f(); }
             fn g() -> bool ens trusted_model(ret) { ret true; }",
        );
        let counts = declaration_counts(&program);
        for expected in [
            r#""functions": 3"#,
            r#""no_direct_marker": 1"#,
            r#""trusted_fields": 1"#,
            r#""trusted_model": 1"#,
            r#""stack_bound": 1"#,
            r#""rt.trap": 1"#,
            r#""diverge": 1"#,
            r#""wrapping": 1"#,
            r#""wrapping_calls": 2"#,
        ] {
            assert!(counts.contains(expected), "{counts}");
        }
        assert_eq!(
            Trust::of_program(&program).assumptions(),
            ["trusted_model", "diverge", "stack_bound", "rt.trap"]
        );
    }

    #[test]
    fn storage_models_and_clauses_are_reported_in_every_summary() {
        let owner = Trust::of_program(&parse(
            "opaque struct Region { n:i64 } model data: Seq<i64> = trusted_model(n)",
        ));
        let clause = Trust::of_program(&parse(
            "fn f() -> bool ens trusted_model(ret) { ret true; }",
        ));
        assert_eq!(owner.assumptions(), ["trusted_model"]);
        assert_eq!(clause.assumptions(), ["trusted_model"]);
        assert_eq!(
            owner.union(clause).json_field(),
            r#""user_trust_assumptions": ["trusted_model"], "std_trust_assumptions": [], "ffi_calls": [], "trust_assumptions": ["trusted_model"]"#
        );
        assert!(names("struct S { n:i64, ghost xs: Seq<i64> = seq_empty() }").is_empty());
    }

    #[test]
    fn stack_bounds_are_independent_of_termination() {
        let direct = parse("fn f(n: i64) -> i64 dec n { if n == 0 { ret 0; } ret f(n - 1); }");
        let mutual = parse(
            "fn a() eff { diverge } { b(); }
             fn b() eff { diverge } { a(); }",
        );
        let recursive = Trust::of_program(&direct);
        assert_eq!(recursive.assumptions(), ["stack_bound"]);
        let diverging = Trust::of_program(&mutual);
        assert_eq!(diverging.assumptions(), ["diverge", "stack_bound"]);
        assert_eq!(recursive.union(diverging.clone()), diverging);
        assert!(names("fn f() {} fn g() { f(); f(); }").is_empty());
    }

    #[test]
    fn assumptions_are_ordered_and_deduplicated() {
        let program = parse(
            "extern \"C\" { fn puts(x: i64) -> i64; }
             fn c() eff { diverge } { rt.trap(); rt.trap(); }
             fn b(p: i64) -> i64 eff { raw_mem, mem, diverge } { ret mem.load_i64(p); }
             fn a(p: i64) -> i64 eff { raw_mem, mem } { ret b(p); }",
        );
        let trust = Trust::of_program(&program)
            .union(Trust::of_program(&program))
            .with_unverified(&["fn id".to_string()]);
        assert_eq!(
            trust.assumptions(),
            ["raw_mem", "ffi", "diverge", "rt.trap", "unverified_generic"]
        );
        assert_eq!(
            trust.verdict(),
            "PROVEN (with trusted assumptions: raw_mem, ffi, diverge, rt.trap, unverified_generic)"
        );
    }

    #[test]
    fn effects_come_from_bodies_and_drops_as_well_as_declarations() {
        assert_eq!(
            names("fn f(p: i64) -> i64 { ret mem.load_i64(p); }"),
            ["raw_mem"]
        );
        assert_eq!(
            names("struct B { n: i64 } drop B(self) eff { diverge } {}"),
            ["diverge"]
        );
        assert!(names("fn f() eff { mem, io } {}").is_empty());
    }

    #[test]
    fn trap_is_found_in_every_statement_and_expression_position() {
        for body in [
            "rt.trap();",
            "let x = rt.trap();",
            "let x = 0; x = rt.trap();",
            "let a = [0; 2]; a[rt.trap()] = 1;",
            "let a = [0; 2]; a[0] = rt.trap();",
            "grid[rt.trap()][0] = 1;",
            "rows[0].cells[rt.trap()].n = 1;",
            "rows[0].cells[1].n = rt.trap();",
            "ret rt.trap();",
            "ret 1 + rt.trap();",
            "ret -rt.trap();",
            "ret g(rt.trap());",
            "ret a[rt.trap()];",
            "ret [rt.trap()];",
            "if rt.trap() { }",
            "if true { rt.trap(); }",
            "if true { } else { rt.trap(); }",
            "while rt.trap() { }",
            "while true inv rt.trap() { }",
            "while true dec rt.trap() { }",
            "while true { rt.trap(); }",
            "match x { 0 => { rt.trap(); }, _ => { } }",
            "let v = match x { 0 => rt.trap(), _ => 1 };",
            "let v = if true { rt.trap() } else { 1 };",
            "let v = B { n: rt.trap() };",
            "let v = O::S(rt.trap());",
        ] {
            let source = format!("fn f(x: i64) -> i64 {{ {body} }}");
            assert_eq!(names(&source), ["rt.trap"], "{body}");
        }
        assert_eq!(
            names("struct B { n: i64 } drop B(self) { rt.trap(); }"),
            ["rt.trap"]
        );
        assert!(names("fn f() eff { io } { io.println(\"rt.trap\"); }").is_empty());
    }
}
