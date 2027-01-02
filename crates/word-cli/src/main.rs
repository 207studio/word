mod audit;
mod fix;
mod fmt;
mod fragments;
mod json;
mod link;
mod load;
mod loop_replay;
mod merge;
mod pipeline;
mod run;
mod scan;
mod scheduler;
mod single;
mod source;
mod stack;
#[cfg(unix)]
mod test;
mod trust;
mod units;
mod ws;

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::env;
use std::fs;
#[cfg(unix)]
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{self, Command};
use std::time::Instant;

use word_ast::{ast, SourceMap, Span};
use word_codegen::Artifact;
use word_hash::sha256_hex;
use word_parse::{lexer, parser};
use word_pkg::{PkgError, PkgErrorCode};

use crate::json::{
    contract_projection_json, diagnostics_json, emit_error, emit_human_diag, generic_suffix,
    json_str, ownership_prefix, wants_agent_format,
};
use crate::link::{
    can_link_apple, check_system_linker, link_debug_executable_with_flags,
    link_executable_with_flags, link_object_with_flags, take_link_flags, take_linker_flag,
    take_std_flag, take_target_flag, LinkFlags, Linker, TempDir, LINK_HINT, OBJ_WORKFLOW_HINT,
};
use crate::pipeline::ArtifactKind;
use crate::ws::is_valid_target;

#[derive(Debug)]
pub enum LoadError {
    Io {
        file: String,
        message: String,
    },
    Parse {
        file: String,
        issue: Box<word_parse::ParseIssue>,
    },
    Pkg(Box<PkgError>),
}

impl LoadError {
    fn pkg(mut error: PkgError) -> Self {
        error.crate_name = error.crate_name.take().filter(|name| !name.is_empty());
        Self::Pkg(Box::new(error))
    }
}

const COMMANDS: &[(&str, &str)] = &[
    ("verify", "<file.word> [--deny-warnings] [--spec-lock=<baseline.word> [--allow-safe-effects] [--lock-tests] [--lock-asserts]] [--target=<t>] [--std=DIR] [--format=agent|human] [--jobs=N] [--no-user-cache|--no-cache]"),
    ("build", "<file.word> [-o <out>] [--target=<t>] [--emit=obj] [--linker=system|none] [--link-lib=<name>] [--link-search=<dir>] [--release] [--debug|-g] [--size-report] [--std=DIR] [--format=agent|human] [--jobs=N] [--no-user-cache|--no-cache]"),
    ("run", "<file.word> [--release] [--link-lib=<name>] [--link-search=<dir>] [--std=DIR] [--format=agent|human] [--jobs=N] [--no-user-cache|--no-cache] [-- args...]\n       wordc run --interp   <file.word> [--steps=N] [--call-depth=N] [--leak-check] [--std=DIR] [--target=<t>] [--no-user-cache|--no-cache]"),
    #[cfg(unix)]
    ("test", test::USAGE),
    ("fix", fix::USAGE),
    ("ir", "<file.word> [--no-opt] [--target=<t>] [--std=DIR]"),
    ("fmt", "[--check] <file.word|dir>..."),
    ("inspect", "<file.word|dir> [--std=DIR] [--format=agent|human]"),
    ("parallel-check", "<base.word> <agent_a.word> <agent_b.word> [--std=DIR] [--format=agent|human]"),
    ("parallel-merge", "<base.word> <agent_a.word> <agent_b.word> -o <merged.word> [--std=DIR] [--lock-tests] [--allow-contract-weakening] [--format=agent|human]"),
];

fn usage() {
    eprintln!(
        "WORD v{} — Universal 6-Platform & Bare-Metal Proof-Carrying Language",
        env!("CARGO_PKG_VERSION")
    );
    eprintln!("Usage:");
    for (cmd, args) in COMMANDS {
        eprintln!("  wordc {cmd:<14} {args}");
    }
    eprintln!("  Proof options for verify, build, run, test and ir: --solver=z3 (fallback on Unknown), --runtime-checks (trap on unproved arithmetic or bounds)");
    eprintln!("    --deny-warnings    Reject verification warnings with E_WARNINGS_DENIED (also for ws verify)");
    eprintln!("    --lock-tests       Preserve the bodies of baseline test_* functions");
    eprintln!("    --lock-asserts     Preserve each baseline assertion, including duplicates");
    eprintln!("    --debug, -g        Include debug information for linux-x64 executables and macos-arm64 objects or native executables");
    eprintln!("  Targets: {}", ws::target_list());
    eprintln!();
    eprint!("{}", ws::ws_usage());
}

pub fn load_program_with_imports(entry: &str) -> Result<(ast::Program, SourceMap), LoadError> {
    load_source_with_imports(entry, None)
}

fn entry_path(path: &Path) -> PathBuf {
    let parent = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    fs::canonicalize(parent)
        .unwrap_or_else(|_| parent.into())
        .join(path.file_name().unwrap_or_default())
}

fn load_source_with_imports(
    entry: &str,
    replacement: Option<&str>,
) -> Result<(ast::Program, SourceMap), LoadError> {
    let mut loader = Loader::default();
    let path = Path::new(entry);
    if let Some(source) = replacement {
        let key = entry_path(path);
        loader.visited.insert(key.clone());
        loader.replacement = Some(key);
        loader.parse(path, word_ast::SourceSnapshot::new(0, source))?;
    } else {
        loader.file(path)?;
    }
    let Loader {
        merged, source_map, ..
    } = loader;
    word_pkg::reject_builtin_names(&merged, "", &source_map).map_err(LoadError::pkg)?;
    Ok((merged, source_map))
}

#[derive(Default)]
struct Loader {
    visited: BTreeSet<PathBuf>,
    replacement: Option<PathBuf>,
    aliases: HashMap<String, (ast::Type, Option<ast::Expr>)>,
    struct_names: HashSet<String>,
    enum_names: HashSet<String>,
    consts: BTreeMap<String, ast::ExprKind>,
    origins: BTreeMap<(&'static str, String), Span>,
    source_map: SourceMap,
    merged: ast::Program,
}

impl Loader {
    fn file(&mut self, path: &Path) -> Result<(), LoadError> {
        if self
            .replacement
            .as_ref()
            .is_some_and(|entry| *entry == entry_path(path))
        {
            return Ok(());
        }
        let canon = fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf());
        if !self.visited.insert(canon) {
            return Ok(());
        }
        let src = if self.replacement.is_some() {
            fs::read_to_string(path).map(|text| word_ast::SourceSnapshot::new(0, text))
        } else {
            source::snapshot(path, 0)
        }
        .map_err(|e| LoadError::Io {
            file: path.display().to_string(),
            message: format!("cannot read '{}': {}", path.display(), e),
        })?;
        self.parse(path, src)
    }

    fn parse(&mut self, path: &Path, snapshot: word_ast::SourceSnapshot) -> Result<(), LoadError> {
        let file = path.display().to_string();
        let parse_error = |issue| LoadError::Parse {
            file: file.clone(),
            issue: Box::new(issue),
        };
        let src = snapshot.text().clone();
        let file_id = self
            .source_map
            .add_snapshot("", path.display().to_string(), snapshot);

        let (tokens, ranges) = lexer::tokenize_with_issues(&src, file_id).map_err(parse_error)?;
        let mut parser = parser::Parser::new_with_file(tokens, file_id);
        parser.track_ranges(ranges);
        let base_dir = path.parent().unwrap_or_else(|| Path::new("."));
        for pair in parser.tokens().windows(2) {
            if let (lexer::TokenKind::Import, lexer::TokenKind::Str(rel)) =
                (&pair[0].kind, &pair[1].kind)
            {
                self.file(&base_dir.join(rel))?;
            }
        }

        parser.bind_known_types(
            self.aliases.clone(),
            self.struct_names.clone(),
            self.enum_names.clone(),
        );
        parser.bind_module_consts(self.consts.clone());
        let prog = match parser.parse_program_raw() {
            Ok(prog) => prog,
            Err(e) => {
                let issue = parser.issue(
                    e,
                    self.source_map.snapshot(file_id).unwrap(),
                    &file,
                    &sha256_hex(src.as_bytes()),
                );
                let tokens = parser.tokens().to_vec();
                if let Ok(prog) =
                    parser::Parser::new_with_file(tokens, file_id).parse_program_syntax()
                {
                    self.declare(&prog)?;
                }
                return Err(parse_error(issue));
            }
        };
        self.declare(&prog)?;

        self.struct_names
            .extend(prog.structs.iter().map(|s| s.name.clone()));
        self.enum_names
            .extend(prog.enums.iter().map(|e| e.name.clone()));
        for a in &prog.type_aliases {
            let bound = parser.bound_alias(&a.name).ok_or_else(|| {
                parse_error(word_parse::ParseIssue {
                    span: a.span,
                    range: None,
                    edits: Vec::new(),
                    message: format!(
                        "line {}:{}: type alias '{}' could not be bound in its defining file",
                        a.span.line, a.span.col, a.name
                    ),
                })
            })?;
            self.aliases.insert(a.name.clone(), bound.clone());
        }
        for c in &prog.consts {
            if let Some(value) = parser.bound_const(&c.name) {
                self.consts.insert(c.name.clone(), value.clone());
            }
        }

        self.source_map
            .set_origins(file_id, parser.into_origins().unwrap());
        let merged = &mut self.merged;
        merged.imports.extend(prog.imports);
        merged.uses.extend(prog.uses);
        merged.consts.extend(prog.consts);
        merged.resources.extend(prog.resources);
        merged.structs.extend(prog.structs);
        merged.enums.extend(prog.enums);
        merged.type_aliases.extend(prog.type_aliases);
        merged.ifaces.extend(prog.ifaces);
        merged.iface_impls.extend(prog.iface_impls);
        merged.functions.extend(prog.functions);
        merged.drops.extend(prog.drops);
        merged.extern_fns.extend(prog.extern_fns);
        Ok(())
    }

    fn declare(&mut self, program: &ast::Program) -> Result<(), LoadError> {
        let types = (program.structs.iter().map(|d| (&d.name, d.span)))
            .chain(program.enums.iter().map(|d| (&d.name, d.span)))
            .chain(program.type_aliases.iter().map(|d| (&d.name, d.span)))
            .chain(program.resources.iter().map(|d| (&d.name, d.span)))
            .chain(program.ifaces.iter().map(|d| (&d.name, d.span)))
            .map(|(name, span)| ("type", name, span));
        let consts = program.consts.iter().map(|d| ("const", &d.name, d.span));
        let mut declared: Vec<_> = types.chain(consts).collect();
        declared.sort_by_key(|(_, _, span)| (span.line, span.col));
        for (kind, name, span) in declared {
            let first = *self.origins.entry((kind, name.clone())).or_insert(span);
            if first != span {
                let place = |at: Span| {
                    let file = self.source_map.get(at.file_id).map_or("", |(_, path)| path);
                    (file.to_string(), at.line, at.col)
                };
                let ((file, line, col), (other, other_line, other_col)) =
                    (place(span), place(first));
                return Err(LoadError::pkg(
                    PkgError::new(
                        PkgErrorCode::DuplicateSymbol,
                        format!(
                            "duplicate {kind} '{name}': declared at {other}:{other_line}:{other_col} and again at {file}:{line}:{col}"
                        ),
                    )
                    .with_location(file, line, col)
                    .with_hint("a name has one definition: rename one declaration or remove the copy"),
                ));
            }
        }
        Ok(())
    }
}

fn collect_word_files(dir: &Path, out: &mut BTreeSet<PathBuf>) -> Result<(), String> {
    let rd = fs::read_dir(dir)
        .map_err(|e| format!("failed to read directory '{}': {}", dir.display(), e))?;
    for entry_res in rd {
        let entry =
            entry_res.map_err(|e| format!("failed to read entry in '{}': {}", dir.display(), e))?;
        let p = entry.path();
        if let Some(name) = p.file_name().and_then(|n| n.to_str()) {
            if matches!(name, ".wordcache" | "target" | ".git") {
                continue;
            }
        }
        let ft = entry
            .file_type()
            .map_err(|e| format!("failed to inspect file type of '{}': {}", p.display(), e))?;
        if ft.is_symlink() {
            continue;
        }
        if ft.is_dir() {
            collect_word_files(&p, out)?;
        } else if ft.is_file() && p.extension().and_then(|e| e.to_str()) == Some("word") {
            out.insert(p);
        }
    }
    Ok(())
}

fn codegen_hint(program: &ast::Program) -> &'static str {
    if program.extern_fns.is_empty() {
        "ensure all functions and builtins are supported on the selected target"
    } else {
        "this target may not link C symbols: use `--target=macos-arm64`, `--target=linux-x64 --emit=obj` or `--target=wasm32` and provide the extern symbols at link time"
    }
}

fn report_rejection(
    diagnostics: &[word_verify::Diagnostic],
    format_agent: bool,
    single::RejectionStats {
        parse_us,
        verify_us,
        counts,
    }: single::RejectionStats,
    unverified: &[String],
    std_used: Option<&str>,
    proof: &word_verify::ProofOptions,
    trust: &trust::Trust,
) {
    if format_agent {
        let diags: Vec<String> = diagnostics_json(diagnostics.iter());
        let stats = counts
            .map(|[functions, hits, fresh]| {
                format!(
                    r#""functions": {functions}, "cache_hits": {hits}, "fresh_queries": {fresh}, "#
                )
            })
            .unwrap_or_default();
        println!(
            "{{{stats}{}{}\"ok\": false, \"status\": \"rejected\", \"parse_us\": {}, \"verify_us\": {}, \"diagnostics\": [{}], {}}}",
            trust::solver_stats_field(proof),
            ws::std_root_field(std_used),
            parse_us,
            verify_us,
            diags.join(", "),
            trust.report_fields(unverified),
        );
    } else {
        eprint!("{}", trust.human_warnings());
        if let Some(p) = std_used {
            eprintln!("std_root: {}", p);
        }
        eprintln!(
            "WORD VERIFICATION FAILED ({} error(s), parse={}µs, verify={}µs):",
            diagnostics.len(),
            parse_us,
            verify_us
        );
        for d in diagnostics {
            emit_human_diag(d);
        }
    }
}

#[cfg(unix)]
const SIGPIPE: i32 = 13;

#[cfg(unix)]
fn restore_default_sigpipe() {
    extern "C" {
        fn signal(signum: i32, handler: usize) -> usize;
    }
    const SIG_DFL: usize = 0;
    unsafe {
        signal(SIGPIPE, SIG_DFL);
    }
}

#[cfg(unix)]
fn receive_sigpipe(receive: bool) {
    extern "C" {
        fn sigemptyset(set: *mut u64) -> i32;
        fn sigaddset(set: *mut u64, signum: i32) -> i32;
        fn pthread_sigmask(how: i32, set: *const u64, old: *mut u64) -> i32;
    }
    let sig_block = i32::from(cfg!(target_vendor = "apple"));
    let mut set = [0u64; 16];
    unsafe {
        sigemptyset(set.as_mut_ptr());
        sigaddset(set.as_mut_ptr(), SIGPIPE);
        pthread_sigmask(
            sig_block + i32::from(receive),
            set.as_ptr(),
            std::ptr::null_mut(),
        );
    }
}

#[cfg(not(unix))]
fn restore_default_sigpipe() {}

#[cfg(not(unix))]
fn receive_sigpipe(_receive: bool) {}

fn main() {
    word_hash::record::set_build_id(env!("WORD_BUILD_ID"));
    restore_default_sigpipe();
    receive_sigpipe(false);
    let compiler = stack::compiler_thread().spawn(|| {
        receive_sigpipe(true);
        compiler_main();
    });
    match compiler.map(|thread| thread.join()) {
        Ok(Ok(())) => {}
        Ok(Err(panic)) => std::panic::resume_unwind(panic),
        Err(e) => {
            eprintln!("error: cannot start the compiler thread: {}", e);
            process::exit(4);
        }
    }
}

fn wants_help(args: &[String]) -> bool {
    args.iter()
        .take_while(|arg| *arg != "--")
        .any(|arg| matches!(arg.as_str(), "-h" | "--help"))
}

fn compiler_main() {
    let args: Vec<String> = env::args().collect();
    let agent_fmt_any = wants_agent_format(&args, false);
    if let Err(error) = loop_replay::configure(&args) {
        emit_error(
            agent_fmt_any,
            "E_SHADOW_REPLAY",
            None,
            None,
            None,
            None,
            None,
            &error,
            None,
        );
        process::exit(2);
    }

    if args.len() < 2 {
        if agent_fmt_any {
            emit_error(
                true,
                "E_CLI_USAGE",
                None,
                None,
                None,
                None,
                None,
                "missing command",
                Some("run `wordc --help` for usage"),
            );
        } else {
            usage();
        }
        process::exit(2);
    }

    let cmd = args[1].as_str();
    if wants_help(&args[2..]) {
        if let Some((_, usage)) = COMMANDS.iter().find(|(name, _)| *name == cmd) {
            println!("Usage: wordc {cmd} {usage}");
            if matches!(cmd, "verify" | "build" | "run" | "test") {
                println!("{}", single::CacheMode::HELP);
            }
            if matches!(cmd, "verify" | "build" | "run" | "ir") {
                println!("Proof options: --solver=z3 --runtime-checks");
            }
            return;
        }
        if cmd == "audit" {
            println!("Usage: wordc audit [dir] [--verify] [--target=<t>] [--std=DIR] [--format=agent|human] [--no-user-cache|--no-cache]\n{}\n{}", ws::AUDIT_HELP, single::CacheMode::HELP);
            return;
        }
    }
    match cmd {
        "audit" => ws::dispatch_ws(&args[1..]),
        "-h" | "--help" => {
            usage();
            process::exit(0);
        }
        "-V" | "--version" => {
            println!("wordc {0} (WORD v{0})", env!("CARGO_PKG_VERSION"));
            process::exit(0);
        }
        "ws" => {
            ws::dispatch_ws(&args[2..]);
        }
        "parallel-check" | "parallel-merge" => {
            cmd_parallel(cmd, &args[2..]);
        }
        "inspect" => {
            cmd_inspect(&args[2..]);
        }
        "ir" => {
            cmd_ir(&args[2..]);
        }
        "fix" => process::exit(fix::command(&args[2..])),
        "fmt" => {
            fmt::cmd_fmt(&args[2..]);
        }
        #[cfg(unix)]
        "test" => test::command(&args[2..]),
        #[cfg(not(unix))]
        "test" => {
            emit_error(
                agent_fmt_any,
                "E_TARGET_UNSUPPORTED",
                None,
                None,
                None,
                None,
                None,
                "native tests are unsupported on this host",
                None,
            );
            process::exit(2);
        }
        "verify" | "build" | "run" => {
            cmd_single_file(cmd, &args[2..]);
        }
        other => {
            emit_error(
                agent_fmt_any,
                "E_CLI_USAGE",
                None,
                None,
                None,
                None,
                None,
                &format!("unknown command '{}'", other),
                Some("supported commands: verify, build, run, test, ir, fmt, fix, inspect, parallel-check, parallel-merge, ws"),
            );
            process::exit(2);
        }
    }
}

fn cmd_ir(args: &[String]) {
    let mut proof = word_verify::ProofOptions::default();
    let mut file: Option<String> = None;
    let mut no_opt = false;
    let (args, std_dir) = take_std_flag(args);
    let (args, target) = take_target_flag(&args, false);

    for arg in &args {
        if trust::proof_flag(arg, &mut proof) {
            continue;
        } else if arg == "--no-opt" {
            no_opt = true;
        } else if arg.starts_with('-') {
            eprintln!("error: unknown flag '{}' for `ir`", arg);
            eprintln!("usage: wordc ir <file.word> [--no-opt] [--target=<t>] [--std=DIR]");
            process::exit(2);
        } else if file.is_none() {
            file = Some(arg.clone());
        } else {
            eprintln!("error: unexpected positional argument '{}' for `ir`", arg);
            eprintln!("usage: wordc ir <file.word> [--no-opt] [--target=<t>] [--std=DIR]");
            process::exit(2);
        }
    }

    let file = match file {
        Some(f) => f,
        None => {
            eprintln!("error: missing `<file.word>` argument for `ir`");
            eprintln!("usage: wordc ir <file.word> [--no-opt] [--target=<t>] [--std=DIR]");
            process::exit(2);
        }
    };

    let checked = check_single(
        single::inspect(single::Request {
            proof: proof.clone(),
            file: &file,
            target: &target,
            std_dir: std_dir.as_deref(),
            cache_mode: (!proof.is_default()).into(),
            jobs: crate::ws::default_jobs(),
            artifact: ArtifactKind::build(&target, false),
        }),
        false,
        &proof,
        &file,
    );
    let unit = checked.unit;
    checked
        .trust
        .with_proof(&proof, unit.runtime_checks.len())
        .print_proof(&proof, false);
    let opt = if no_opt {
        word_ir_lower::OptLevel::Fast
    } else {
        word_ir_lower::OptLevel::Release
    };
    let module = match unit.to_ir(
        word_ir_lower::LowerOptions {
            keep_pub_exports: unit.kind.keep_public(),
        },
        opt,
    ) {
        Ok(m) => m,
        Err(msg) => {
            eprintln!("error: word-ir lowering failed: {}", msg);
            process::exit(1);
        }
    };
    print!("{}", word_ir::format_module(&module));
}

fn cmd_parallel(cmd: &str, args: &[String]) {
    let agent_fmt_early = wants_agent_format(args, false);
    let (args, std_dir) = take_std_flag(args);
    let mut positional: Vec<String> = Vec::new();
    let mut agent_fmt = false;
    let mut out_file: Option<String> = None;
    let mut contracts = ws::ContractPolicy::default();

    let mut i = 0;
    while i < args.len() {
        let arg = args[i].as_str();
        if arg == "--format=agent" || arg == "--json" {
            agent_fmt = true;
        } else if arg == "--format=human" {
            agent_fmt = false;
        } else if arg == "--format" {
            if i + 1 >= args.len() {
                emit_error(
                    agent_fmt_early,
                    "E_CLI_USAGE",
                    None,
                    None,
                    None,
                    None,
                    None,
                    "missing value for `--format`",
                    Some("use `--format=agent` or `--format=human`"),
                );
                process::exit(2);
            }
            i += 1;
            match args[i].as_str() {
                "agent" => agent_fmt = true,
                "human" => agent_fmt = false,
                other => {
                    emit_error(
                        agent_fmt_early,
                        "E_CLI_USAGE",
                        None,
                        None,
                        None,
                        None,
                        None,
                        &format!("unknown --format value '{}'", other),
                        Some("use `--format=agent` or `--format=human`"),
                    );
                    process::exit(2);
                }
            }
        } else if cmd == "parallel-merge" && arg == "--lock-tests" && !contracts.lock.tests {
            contracts.lock.tests = true;
        } else if cmd == "parallel-merge"
            && arg == "--allow-contract-weakening"
            && !contracts.allow_weakening
        {
            contracts.allow_weakening = true;
        } else if cmd == "parallel-merge" && arg == "-o" {
            if i + 1 >= args.len() {
                emit_error(
                    agent_fmt_early,
                    "E_CLI_USAGE",
                    None,
                    None,
                    None,
                    None,
                    None,
                    "missing output file after `-o`",
                    Some("pass `-o <merged.word>`"),
                );
                process::exit(2);
            }
            i += 1;
            out_file = Some(args[i].clone());
        } else if cmd == "parallel-merge" && arg.starts_with("-o=") {
            out_file = Some(arg[3..].to_string());
        } else if arg.starts_with('-') {
            emit_error(
                agent_fmt_early,
                "E_CLI_USAGE",
                None,
                None,
                None,
                None,
                None,
                &format!("unknown flag '{}' for `{}`", arg, cmd),
                Some("check `wordc --help` for supported flags"),
            );
            process::exit(2);
        } else {
            positional.push(arg.to_string());
        }
        i += 1;
    }

    if positional.len() != 3 {
        emit_error(
            agent_fmt,
            "E_CLI_USAGE",
            None,
            None,
            None,
            None,
            None,
            &format!(
                "`{}` requires exactly 3 file arguments: <base.word> <agent_a.word> <agent_b.word>",
                cmd
            ),
            Some("run `wordc --help` for usage"),
        );
        process::exit(2);
    }

    if cmd == "parallel-merge" && out_file.is_none() {
        out_file = Some("merged.word".to_string());
    }

    merge::run_parallel_op(
        &positional[0],
        &positional[1],
        &positional[2],
        out_file.as_deref(),
        std_dir.as_deref(),
        contracts,
        agent_fmt,
    );
}

fn contract_name<'a>(f: &ast::FnDecl, name: &'a str) -> &'a str {
    if f.crate_name == "root" && !f.is_extern_c {
        name.strip_prefix("root__").unwrap_or(name)
    } else {
        name
    }
}

fn format_fn_contract_human(f: &ast::FnDecl) -> String {
    let vis = if f.is_pub { "pub " } else { "" };
    let params: Vec<String> = f
        .params
        .iter()
        .map(|p| {
            let own = ownership_prefix(p.ownership);
            let rf = p
                .refinement
                .as_ref()
                .map(|r| format!("{{{}}}", r.to_source()))
                .unwrap_or_default();
            format!("{}{}: {}{}", own, p.name, p.ty.display(), rf)
        })
        .collect();
    let abi = if f.is_extern_c { "extern \"C\" " } else { "" };
    let mut sig = format!(
        "{}{}fn {}{}({}) -> {}",
        vis,
        abi,
        contract_name(f, &f.name),
        generic_suffix(&f.type_params),
        params.join(", "),
        f.ret_ty.display()
    );
    if let Some(ref rr) = f.ret_refinement {
        sig.push_str(&format!(" {{{}}}", rr.to_source()));
    }
    if !f.effects.is_empty() {
        sig.push_str(&format!(" eff {{{}}}", f.effects.join(", ")));
    }
    for req in &f.requires {
        sig.push_str(&format!(" req {}", req.to_source()));
    }
    for ens in &f.ensures {
        sig.push_str(&format!(" ens {}", ens.to_source()));
    }
    sig
}

fn print_human_program_contracts(prog: &ast::Program, indent: &str) {
    for c in &prog.consts {
        let vis = if c.is_pub { "pub " } else { "" };
        println!(
            "{}{}const {}: {} = {}",
            indent,
            vis,
            c.name,
            c.ty.display(),
            c.value.to_source()
        );
    }
    for s in &prog.structs {
        let vis = if s.is_pub { "pub " } else { "" };
        let fs: Vec<String> = s
            .fields
            .iter()
            .map(|(k, t)| format!("{}: {}", k, t.display()))
            .collect();
        println!(
            "{}{}struct {}{} {{ {} }}",
            indent,
            vis,
            s.name,
            generic_suffix(&s.type_params),
            fs.join(", ")
        );
    }
    for e in &prog.enums {
        let vis = if e.is_pub { "pub " } else { "" };
        let vs: Vec<String> = e
            .variants
            .iter()
            .map(|v| match &v.payload {
                Some(ty) => format!("{}({})={}", v.name, ty.display(), v.discriminant),
                None => format!("{}={}", v.name, v.discriminant),
            })
            .collect();
        println!(
            "{}{}enum {}{} {{ {} }}",
            indent,
            vis,
            e.name,
            generic_suffix(&e.type_params),
            vs.join(", ")
        );
    }
    for r in &prog.resources {
        let vis = if r.is_pub { "pub " } else { "" };
        println!(
            "{}{}resource {} [{}]",
            indent,
            vis,
            r.name,
            r.states.join(", ")
        );
    }
    for f in &prog.functions {
        println!("{}{}", indent, format_fn_contract_human(f));
    }
    for d in &prog.drops {
        let effects = if d.effects.is_empty() {
            String::new()
        } else {
            format!(" eff {{{}}}", d.effects.join(", "))
        };
        println!(
            "{}drop {}{}({}){}",
            indent,
            d.type_name,
            generic_suffix(&d.type_params),
            d.self_name,
            effects
        );
    }
    for x in &prog.extern_fns {
        let vis = if x.is_pub { "pub " } else { "" };
        let params: Vec<String> = x
            .params
            .iter()
            .map(|p| {
                format!(
                    "{}{}: {}",
                    ownership_prefix(p.ownership),
                    p.name,
                    p.ty.display()
                )
            })
            .collect();
        println!(
            "{}{}extern \"C\" fn {}({}) -> {} eff {{{}}}",
            indent,
            vis,
            x.name,
            params.join(", "),
            x.ret_ty.display(),
            x.effects.join(", ")
        );
    }
}

fn cmd_inspect(args: &[String]) {
    let agent_fmt_early = wants_agent_format(args, true);
    let (args, std_dir) = take_std_flag(args);
    let target = link::default_target();
    let declarations = |file: &str| load::declarations(file, target, std_dir.as_deref());
    let mut target_path: Option<String> = None;
    let mut human_fmt = false;

    let mut i = 0;
    while i < args.len() {
        let arg = args[i].as_str();
        if arg == "--format=agent" || arg == "--json" {
            human_fmt = false;
        } else if arg == "--format=human" {
            human_fmt = true;
        } else if arg == "--format" {
            if i + 1 >= args.len() {
                emit_error(
                    agent_fmt_early,
                    "E_CLI_USAGE",
                    None,
                    None,
                    None,
                    None,
                    None,
                    "missing value for `--format`",
                    Some("use `--format=agent` or `--format=human`"),
                );
                process::exit(2);
            }
            i += 1;
            match args[i].as_str() {
                "agent" => human_fmt = false,
                "human" => human_fmt = true,
                other => {
                    emit_error(
                        agent_fmt_early,
                        "E_CLI_USAGE",
                        None,
                        None,
                        None,
                        None,
                        None,
                        &format!("unknown --format value '{}'", other),
                        Some("use `--format=agent` or `--format=human`"),
                    );
                    process::exit(2);
                }
            }
        } else if arg.starts_with('-') {
            emit_error(
                agent_fmt_early,
                "E_CLI_USAGE",
                None,
                None,
                None,
                None,
                None,
                &format!("unknown flag '{}' for `inspect`", arg),
                Some("usage: wordc inspect <file.word|dir> [--std=DIR] [--format=agent|human]"),
            );
            process::exit(2);
        } else if target_path.is_none() {
            target_path = Some(arg.to_string());
        } else {
            emit_error(
                agent_fmt_early,
                "E_CLI_USAGE",
                None,
                None,
                None,
                None,
                None,
                &format!("unexpected positional argument '{}' for `inspect`", arg),
                Some("usage: wordc inspect <file.word|dir> [--std=DIR] [--format=agent|human]"),
            );
            process::exit(2);
        }
        i += 1;
    }

    let file = match target_path {
        Some(f) => f,
        None => {
            emit_error(
                !human_fmt,
                "E_CLI_USAGE",
                None,
                None,
                None,
                None,
                None,
                "missing <file.word|dir> argument for `inspect`",
                Some("usage: wordc inspect <file.word|dir> [--std=DIR] [--format=agent|human]"),
            );
            process::exit(2);
        }
    };

    let t_ins = Instant::now();
    let path = Path::new(&file);
    if path.is_dir() {
        let mut files = BTreeSet::new();
        let mut ok_modules: Vec<(String, ast::Program)> = Vec::new();
        let mut err_modules: Vec<LoadError> = Vec::new();
        if let Err(msg) = collect_word_files(path, &mut files) {
            err_modules.push(LoadError::Io {
                file: file.clone(),
                message: msg,
            });
        }
        for f in files {
            let f_str = f.to_string_lossy().to_string();
            match declarations(&f_str) {
                Ok(prog) => ok_modules.push((f_str, prog)),
                Err(e) => err_modules.push(e),
            }
        }
        let ok = err_modules.is_empty();
        if human_fmt {
            println!(
                "CONTRACT SUMMARY [dir] {} ({} module(s), {}µs):",
                file,
                ok_modules.len(),
                t_ins.elapsed().as_micros()
            );
            for (f_str, prog) in &ok_modules {
                println!("  module {}", f_str);
                print_human_program_contracts(prog, "    ");
            }
            for error in &err_modules {
                json::Issue::load(error).emit(false);
            }
        } else {
            let entries: Vec<String> = ok_modules
                .iter()
                .map(|(f_str, prog)| {
                    format!(
                        "{{\"file\": {}, \"declaration_counts\": {}, \"projection\": {}}}",
                        json_str(f_str),
                        trust::declaration_counts(prog),
                        contract_projection_json(prog)
                    )
                })
                .collect();
            let parse_errors: Vec<String> = err_modules
                .iter()
                .map(|error| {
                    let issue = json::Issue::load(error);
                    format!(
                        "{{\"error\": {}, {}}}",
                        json_str(issue.message),
                        issue.fields()
                    )
                })
                .collect();
            println!(
                "{{\"ok\": {}, \"mode\": \"workspace_contract_dag\", \"parse_us\": {}, \"modules\": [{}], \"parse_errors\": [{}]}}",
                ok,
                t_ins.elapsed().as_micros(),
                entries.join(", "),
                parse_errors.join(", ")
            );
        }
        if !ok {
            let has_parse_err = err_modules
                .iter()
                .any(|e| matches!(e, LoadError::Parse { .. }));
            if has_parse_err {
                process::exit(2);
            } else {
                process::exit(4);
            }
        }
        return;
    }

    match declarations(&file) {
        Ok(prog) => {
            if human_fmt {
                println!(
                    "CONTRACT SUMMARY {} ({} fn(s), {}µs):",
                    file,
                    prog.functions.len(),
                    t_ins.elapsed().as_micros()
                );
                print_human_program_contracts(&prog, "  ");
            } else {
                println!(
                    "{{\"ok\": true, \"mode\": \"contract_projection\", \"parse_us\": {}, \"declaration_counts\": {}, \"projection\": {}}}",
                    t_ins.elapsed().as_micros(),
                    trust::declaration_counts(&prog),
                    contract_projection_json(&prog)
                );
            }
        }
        Err(e) => merge::handle_load_error(e, !human_fmt),
    }
}

fn check_single<T>(
    result: Result<T, single::Failure>,
    format_agent: bool,
    proof: &word_verify::ProofOptions,
    file: &str,
) -> T {
    match result {
        Ok(c) => c,
        Err(single::Failure::Load(mut e)) => {
            if let LoadError::Pkg(err) = &mut e {
                err.file.get_or_insert_with(|| file.to_owned());
                if err.code == word_pkg::PkgErrorCode::TypeMismatch
                    && err.message.starts_with("cannot format ")
                {
                    let mut issue = json::Issue::package(err);
                    if let Some((_, hint)) = err.message.split_once("; ") {
                        issue.fix_hint = Some(hint);
                    }
                    issue.emit(format_agent);
                    process::exit(1);
                }
            }
            merge::handle_load_error(e, format_agent)
        }
        Err(single::Failure::Rejected {
            mut diagnostics,
            trust,
            stats,
            std_used,
            unverified,
        }) => {
            for diagnostic in &mut diagnostics {
                if diagnostic.file.is_empty() {
                    diagnostic.file = file.to_owned();
                }
            }
            let has_cap = diagnostics
                .iter()
                .any(|d| d.code == "E_CAP_BUDGET_EXCEEDED");
            report_rejection(
                &diagnostics,
                format_agent,
                *stats,
                &unverified,
                std_used.as_deref(),
                proof,
                &trust,
            );
            process::exit(if has_cap { 3 } else { 1 });
        }
    }
}

fn qualify_locked_hints(diagnostics: &mut [word_verify::Diagnostic]) {
    for diagnostic in diagnostics {
        diagnostic
            .edits
            .retain(|edit| !edit.replacement.trim_start().starts_with("req "));
        for hint in diagnostic
            .fix_hint
            .iter_mut()
            .chain([&mut diagnostic.repair_hint])
        {
            let lower = hint.to_ascii_lowercase();
            if ["precondition", "`req ", "add `req", "add a `req", "add req"]
                .iter()
                .any(|s| lower.contains(s))
            {
                *hint = "under --spec-lock, preserve baseline preconditions and repair the implementation or loop invariant instead".into();
            }
        }
    }
}

fn cmd_single_file(cmd: &str, args: &[String]) {
    let (args, program_args) = match args.iter().position(|a| a == "--") {
        Some(i) if cmd == "run" => (&args[..i], &args[i + 1..]),
        _ => (args, &[][..]),
    };
    let mut proof = word_verify::ProofOptions::default();
    let agent_fmt_early = wants_agent_format(args, false);
    let mut file: Option<String> = None;
    let mut format_agent = false;
    let mut cache_mode = crate::single::CacheMode::All;
    let mut jobs = ws::default_jobs();
    let mut out_path = String::from("a.word.out");
    let mut out_explicit = false;
    let mut target = link::default_target().to_owned();
    let mut emit_obj = false;
    let mut size_report = false;
    let mut release = false;
    let mut debug = false;
    let mut interp = false;
    let mut leak_check = false;
    let mut steps: Option<u64> = None;
    let mut call_depth = None;
    let (args, std_dir) = take_std_flag(args);
    let (args, link_flags) = if matches!(cmd, "build" | "run") {
        take_link_flags(&args)
    } else {
        (args, LinkFlags::default())
    };
    let mut lock_options = fix::spec_lock::LockOptions::default();
    let mut deny_warnings = false;
    let (args, spec_lock) = if cmd == "verify" {
        match fix::spec_lock::take_spec_lock_flag(&args) {
            Ok(parsed) => parsed,
            Err(msg) => {
                emit_error(
                    agent_fmt_early,
                    "E_CLI_USAGE",
                    None,
                    None,
                    None,
                    None,
                    None,
                    &msg,
                    Some("pass `--spec-lock=<baseline.word>`"),
                );
                process::exit(2);
            }
        }
    } else {
        (args, None)
    };
    let (args, linker) = if cmd == "build" {
        take_linker_flag(&args)
    } else {
        (args, None)
    };
    let args = args.as_slice();

    let mut i = 0;
    while i < args.len() {
        let arg = args[i].as_str();
        if arg == "--format=agent" || arg == "--json" {
            format_agent = true;
        } else if arg == "--format=human" {
            format_agent = false;
        } else if arg == "--format" {
            if i + 1 >= args.len() {
                emit_error(
                    agent_fmt_early,
                    "E_CLI_USAGE",
                    None,
                    None,
                    None,
                    None,
                    None,
                    "missing value for `--format`",
                    Some("use `--format=agent` or `--format=human`"),
                );
                process::exit(2);
            }
            i += 1;
            match args[i].as_str() {
                "agent" => format_agent = true,
                "human" => format_agent = false,
                other => {
                    emit_error(
                        agent_fmt_early,
                        "E_CLI_USAGE",
                        None,
                        None,
                        None,
                        None,
                        None,
                        &format!("unknown --format value '{}'", other),
                        Some("use `--format=agent` or `--format=human`"),
                    );
                    process::exit(2);
                }
            }
        } else if let Some(value) = arg.strip_prefix("--jobs=") {
            jobs = ws::parse_jobs(value, agent_fmt_early);
        } else if arg == "--jobs" {
            i += 1;
            jobs = ws::parse_jobs(args.get(i).map_or("", String::as_str), agent_fmt_early);
        } else if cmd == "verify" && arg == "--deny-warnings" {
            deny_warnings = true;
        } else if cmd == "verify"
            && matches!(
                arg,
                "--allow-safe-effects" | "--lock-tests" | "--lock-asserts"
            )
        {
            let flag = match arg {
                "--lock-tests" => &mut lock_options.tests,
                "--lock-asserts" => &mut lock_options.asserts,
                _ => &mut lock_options.allow_safe_effects,
            };
            if spec_lock.is_none() || *flag {
                link::usage_exit(
                    agent_fmt_early,
                    &format!("expected {arg} once with --spec-lock"),
                    &format!("pass --spec-lock=<baseline.word> {arg}"),
                );
            }
            *flag = true;
        } else if cache_mode.flag(arg) || trust::proof_flag(arg, &mut proof) {
        } else if cmd == "run" && arg == "--interp" {
            interp = true;
        } else if cmd == "run" && arg == "--leak-check" {
            leak_check = true;
        } else if cmd == "run" && (arg == "--call-depth" || arg.starts_with("--call-depth=")) {
            let value = arg.strip_prefix("--call-depth=").unwrap_or_else(|| {
                i += 1;
                args.get(i).map_or("", String::as_str)
            });
            let depth = value.parse::<std::num::NonZeroUsize>().unwrap_or_else(|_| {
                link::usage_exit(
                    agent_fmt_early,
                    "invalid --call-depth value",
                    "pass `--call-depth=N` with N >= 1",
                )
            });
            call_depth = Some(depth.get());
        } else if let Some(n) = arg.strip_prefix("--steps=").filter(|_| cmd == "run") {
            let limit = n.parse::<std::num::NonZeroU64>().unwrap_or_else(|_| {
                link::usage_exit(
                    agent_fmt_early,
                    "invalid --steps value",
                    "pass `--steps=N` with N >= 1",
                )
            });
            steps = Some(limit.get());
        } else if matches!(cmd, "build" | "run") && arg == "--release" {
            release = true;
        } else if cmd == "build" && matches!(arg, "--debug" | "-g") {
            debug = true;
        } else if cmd == "build" && arg == "--size-report" {
            size_report = true;
        } else if cmd == "build" && arg == "--emit=obj" {
            emit_obj = true;
        } else if cmd == "build" && arg == "--emit" {
            if args.get(i + 1).map(String::as_str) != Some("obj") {
                emit_error(
                    agent_fmt_early,
                    "E_CLI_USAGE",
                    None,
                    None,
                    None,
                    None,
                    None,
                    "`--emit` only supports `obj`",
                    Some("pass `--emit=obj`"),
                );
                process::exit(2);
            }
            i += 1;
            emit_obj = true;
        } else if let Some(t) = arg.strip_prefix("--target=") {
            target = t.to_string();
        } else if arg == "--target" {
            if i + 1 >= args.len() {
                emit_error(
                    agent_fmt_early,
                    "E_CLI_USAGE",
                    None,
                    None,
                    None,
                    None,
                    None,
                    "missing value for `--target`",
                    Some(&format!(
                        "pass `--target=<t>` where `<t>` is one of: {}",
                        ws::target_list()
                    )),
                );
                process::exit(2);
            }
            i += 1;
            target = args[i].clone();
        } else if cmd == "build" && arg == "-o" {
            if i + 1 >= args.len() {
                emit_error(
                    agent_fmt_early,
                    "E_CLI_USAGE",
                    None,
                    None,
                    None,
                    None,
                    None,
                    "missing output path after `-o`",
                    Some("pass `-o <out>`"),
                );
                process::exit(2);
            }
            i += 1;
            out_path = args[i].clone();
            out_explicit = true;
        } else if cmd == "build" && arg.starts_with("-o=") {
            out_path = arg[3..].to_string();
            out_explicit = true;
        } else if arg.starts_with('-') {
            emit_error(
                agent_fmt_early,
                "E_CLI_USAGE",
                None,
                None,
                None,
                None,
                None,
                &format!("unknown flag '{}' for `{}`", arg, cmd),
                Some("run `wordc --help` to see supported flags"),
            );
            process::exit(2);
        } else if file.is_none() {
            file = Some(arg.to_string());
        } else {
            emit_error(
                agent_fmt_early,
                "E_CLI_USAGE",
                None,
                None,
                None,
                None,
                None,
                &format!("unexpected positional argument '{}' for `{}`", arg, cmd),
                Some("pass a single `<file.word>` path"),
            );
            process::exit(2);
        }
        i += 1;
    }

    let file = match file {
        Some(f) => f,
        None => {
            emit_error(
                format_agent,
                "E_CLI_USAGE",
                None,
                None,
                None,
                None,
                None,
                &format!("missing `<file.word>` argument for `{}`", cmd),
                Some("run `wordc --help` for usage"),
            );
            process::exit(2);
        }
    };

    if !is_valid_target(&target) {
        emit_error(
            format_agent,
            "E_CLI_USAGE",
            None,
            Some(&file),
            None,
            None,
            None,
            &format!(
                "unknown target '{}' (supported targets: {})",
                target,
                ws::target_list()
            ),
            Some(&format!(
                "pass `--target=<t>` where `<t>` is one of: {}",
                ws::target_list()
            )),
        );
        process::exit(2);
    }

    if !interp && (leak_check || steps.is_some() || call_depth.is_some()) {
        emit_error(
            format_agent,
            "E_CLI_USAGE",
            None,
            Some(&file),
            None,
            None,
            None,
            "`--steps`, `--call-depth` and `--leak-check` require `--interp`",
            Some("use `wordc run --interp`"),
        );
        process::exit(2);
    }

    if cmd == "run" && !interp && link::host_target() != Some(target.as_str()) {
        emit_error(
            format_agent,
            "E_CLI_USAGE",
            None,
            Some(&file),
            None,
            None,
            None,
            &format!(
                "`wordc run` requires a matching linux-x64, linux-arm64, macos-arm64 or windows-x64 host (got '{}')",
                target
            ),
            Some(&format!(
                "use `wordc build --target=<t>` for cross targets ({})",
                ws::target_list()
            )),
        );
        process::exit(2);
    }
    if emit_obj {
        if target != "linux-x64" && !ws::is_apple_object_target(&target) {
            emit_error(
                format_agent,
                "E_CLI_USAGE",
                None,
                Some(&file),
                None,
                None,
                None,
                &format!("`--emit=obj` is not available for target '{}'", target),
                Some("use `--emit=obj` with `--target=linux-x64`, `macos-arm64` or `ios-arm64`"),
            );
            process::exit(2);
        }
        if !out_explicit {
            out_path = String::from("a.word.o");
        }
    }
    let elf_object = emit_obj && target == "linux-x64";
    if debug && (elf_object || !matches!(target.as_str(), "linux-x64" | "macos-arm64")) {
        let output = if emit_obj { " with `--emit=obj`" } else { "" };
        emit_error(
            format_agent,
            "E_CLI_USAGE",
            None,
            Some(&file),
            None,
            None,
            None,
            &format!("`--debug` is not available for target '{target}'{output}"),
            Some("use a linux-x64 executable or a macos-arm64 object or native executable"),
        );
        process::exit(2);
    }
    if linker == Some(Linker::System) && emit_obj {
        emit_error(
            format_agent,
            "E_CLI_USAGE",
            None,
            Some(&file),
            None,
            None,
            None,
            "`--linker=system` cannot be combined with `--emit=obj`",
            Some("drop one of the two flags"),
        );
        process::exit(2);
    }

    if interp && !program_args.is_empty() {
        link::usage_exit(
            format_agent,
            "the interpreter has no runtime argument input",
            "use native `wordc run <file> -- args...`",
        );
    }
    let t0 = Instant::now();
    let request = single::Request {
        proof,
        file: &file,
        target: &target,
        std_dir: std_dir.as_deref(),
        cache_mode,
        jobs,
        artifact: match cmd {
            "verify" => ArtifactKind::CheckOnly,
            "build" => {
                let apple_object = ws::is_apple_object_target(&target)
                    && (!can_link_apple(&target)
                        || match linker {
                            Some(Linker::System) => false,
                            Some(Linker::None) => true,
                            None => out_path.ends_with(".o"),
                        });
                ArtifactKind::build(&target, emit_obj || apple_object)
            }
            _ => ArtifactKind::Executable,
        },
    };

    if cmd == "verify" {
        if let Some(baseline_path) = spec_lock.as_deref() {
            if !baseline_path.is_file() {
                emit_error(
                    format_agent,
                    "E_IO",
                    None,
                    Some(&baseline_path.display().to_string()),
                    None,
                    None,
                    None,
                    &format!(
                        "cannot read baseline '{}': file not found",
                        baseline_path.display()
                    ),
                    Some("verify the --spec-lock baseline file path exists and is readable"),
                );
                process::exit(4);
            }
            let candidate_src = source::read(Path::new(&file)).unwrap_or_else(|error| {
                merge::handle_load_error(
                    LoadError::Io {
                        file: file.clone(),
                        message: error.to_string(),
                    },
                    format_agent,
                )
            });
            let candidate_prog = fix::spec_lock::parse(&candidate_src).unwrap_or_else(|message| {
                let (line, col) = json::extract_line_col(&message);
                json::Issue {
                    code: "E_PARSE",
                    file: Some(&file),
                    message: &message,
                    line,
                    col,
                    edits: fix::syntax_edits(&file, &candidate_src),
                    ..Default::default()
                }
                .emit(format_agent);
                process::exit(2);
            });
            match fix::spec_lock::check_baseline(
                baseline_path,
                &candidate_prog,
                &request,
                lock_options,
            ) {
                Ok(mut diags) if !diags.is_empty() => {
                    qualify_locked_hints(&mut diags);
                    if format_agent {
                        let items: Vec<String> = diagnostics_json(diags.iter());
                        println!(
                            r#"{{"ok": false, "status": "rejected", "diagnostics": [{}], {}}}"#,
                            items.join(", "),
                            trust::Trust::default().report_fields(&[])
                        );
                    } else {
                        eprintln!("WORD SPEC-LOCK FAILED ({} error(s)):", diags.len());
                        for d in &diags {
                            emit_human_diag(d);
                        }
                    }
                    process::exit(1);
                }
                Ok(_) => {}
                Err(msg) => {
                    emit_error(
                        format_agent,
                        "E_PARSE",
                        None,
                        Some(&baseline_path.display().to_string()),
                        None,
                        None,
                        None,
                        &msg,
                        Some("fix syntax errors in the --spec-lock baseline file"),
                    );
                    process::exit(2);
                }
            }
        }
        let mut verification = single::verify(&request);
        if let (Some(_), Err(single::Failure::Rejected { diagnostics, .. })) =
            (&spec_lock, &mut verification)
        {
            qualify_locked_hints(diagnostics);
        }
        let single::Verification {
            report,
            unverified,
            std_used,
            parse_us,
            verify_us,
            trust,
        } = check_single(verification, format_agent, &request.proof, request.file);
        if !format_agent {
            eprint!("{}", trust.human_warnings());
        }
        let denial = trust.warning_denial(deny_warnings, &unverified);
        let solver_field = trust::solver_stats_field(&request.proof);
        let total_us = t0.elapsed().as_micros();
        if format_agent {
            println!(
                "{{{solver_field}{}\"ok\": {}, \"status\": {}, \"diagnostics\": [{}], \"target\": {}, \"functions\": {}, \"cache_hits\": {}, \"fresh_queries\": {}, \"proven_obligations\": {}, \"eliminated_bounds_checks\": {}, \"eliminated_div_checks\": {}, \"parse_us\": {}, \"verify_us\": {}, \"total_us\": {}, {}}}",
                ws::std_root_field(std_used.as_deref()),
                denial.is_none(),
                json_str(if denial.is_some() { "rejected" } else { trust.status() }),
                denial.as_ref().map(json::Issue::json).unwrap_or_default(),
                json_str(&target),
                report.total_functions,
                report.cached_hits,
                report.fresh_queries,
                report.proven_obligations,
                report.eliminated_bounds_checks,
                report.eliminated_div_checks,
                parse_us,
                verify_us,
                total_us,
                trust.report_fields(&unverified)
            );
        } else if let Some(issue) = &denial {
            issue.emit(false);
        } else {
            ws::print_std_root(std_used.as_deref());
            pipeline::print_unverified_warning(&unverified);
            println!(
                "{} | fns={} (cached={}) | obligations={} | bounds_eliminated={} | div_eliminated={} | parse={}µs verify={}µs total={}µs",
                trust.verdict(),
                report.total_functions,
                report.cached_hits,
                report.proven_obligations,
                report.eliminated_bounds_checks,
                report.eliminated_div_checks,
                parse_us,
                verify_us,
                total_us
            );
        }
        if denial.is_some() {
            process::exit(1);
        }
        return;
    }

    let checked = check_single(
        single::check_input(&request, None, cmd == "build" && !size_report),
        format_agent,
        &request.proof,
        request.file,
    );
    let single::Checked {
        mut unit,
        source_map,
        report,
        unverified,
        std_used,
        parse_us,
        verify_us,
        trust,
    } = checked;
    let trust = trust.with_proof(&request.proof, unit.runtime_checks.len());
    let solver_field = trust::solver_stats_field(&request.proof);
    let has_main = unit.program().functions.iter().any(|f| f.name == "main");
    let has_link_flags = !link_flags.libs.is_empty() || !link_flags.search.is_empty();
    let has_program_externs = !unit.program().extern_fns.is_empty();
    let link_linux = target == "linux-x64"
        && link::host_target() == Some("linux-x64")
        && !debug
        && (has_link_flags
            || (has_program_externs && (cmd == "run" || linker == Some(Linker::System))));
    let link_native = cmd == "run" && (can_link_apple(&target) || link_linux);
    let link_build = cmd == "build"
        && (can_link_apple(&target) || (link_linux && linker != Some(Linker::None) && !emit_obj))
        && unit.kind == ArtifactKind::Executable;
    if cmd == "run" && (interp || format_agent) {
        trust.print_proof(&request.proof, format_agent);
    }
    if interp {
        run::interpret(
            &unit,
            steps.unwrap_or(run::DEFAULT_STEP_LIMIT),
            call_depth,
            leak_check,
            format_agent,
        );
    }

    let t_cg = Instant::now();
    let opt = if cmd == "run" || release {
        word_ir_lower::OptLevel::Release
    } else {
        word_ir_lower::OptLevel::Fast
    };
    let opts = word_ir_lower::LowerOptions {
        keep_pub_exports: unit.kind.keep_public(),
    };
    let module = unit.emit(opts, opt, debug);
    if linker == Some(Linker::System) {
        let has_externs = module.as_ref().is_ok_and(|(m, _)| !m.externs.is_empty());
        let checked = check_system_linker(&target, has_externs).and_then(|()| {
            if can_link_apple(&target) && !has_main {
                Err(
                    "`--linker=system` needs a `main` function to produce an executable"
                        .to_string(),
                )
            } else {
                Ok(())
            }
        });
        if let Err(msg) = checked {
            emit_error(
                format_agent,
                "E_LINKER",
                None,
                Some(&file),
                None,
                None,
                None,
                &msg,
                Some(OBJ_WORKFLOW_HINT),
            );
            process::exit(2);
        }
    }
    let debug_field = if debug && format_agent {
        module
            .as_ref()
            .map(|(ir, _)| {
                let key = fragments::debug_key(ir, &source_map, &target);
                format!("\"debug_key\": {}, ", json_str(&key))
            })
            .unwrap_or_default()
    } else {
        String::new()
    };
    if size_report {
        if let Ok((ir, _)) = &module {
            unit.roots.record_module(ir);
        }
    }
    let program = unit.program();
    let (compiled, plan) = word_ir::live::capture(size_report, || {
        module.and_then(|(module, stats)| {
            if debug {
                let info = word_ir::debug::DebugInfo::for_module(program, &source_map, &module);
                word_codegen::compile_ir_with_debug(&module, &target, &info)
            } else if elf_object || ((link_build || link_native) && target == "linux-x64") {
                word_codegen::x64::CodegenX64::compile_ir_to_elf_object_bytes(&module)
                    .map(Artifact::Bytes)
            } else {
                ws::compile_module_bytes(&unit, &module).map(Artifact::Bytes)
            }
            .map(|artifact| (artifact, stats))
        })
    });
    let (artifact, ir) = match compiled {
        Ok(b) => b,
        Err(e) => {
            emit_error(
                format_agent,
                "E_CODEGEN",
                None,
                Some(&file),
                None,
                None,
                None,
                &e,
                Some(codegen_hint(program)),
            );
            process::exit(4);
        }
    };

    let mut object_bytes = None;
    let (run_dir_guard, target_bin, compiled_bytes) = if cmd == "run" {
        let compiled_bytes = artifact.into_bytes();
        let dir = match TempDir::create() {
            Ok(d) => d,
            Err(e) => {
                emit_error(format_agent, "E_IO", None, None, None, None, None, &e, None);
                process::exit(4);
            }
        };
        let file_name = match target.as_str() {
            "macos-arm64" => "prog.o",
            "linux-x64" if link_native => "prog.o",
            "windows-x64" => "prog.exe",
            _ => "prog.elf",
        };
        let mut bin = match dir.write_executable(file_name, &compiled_bytes) {
            Ok(p) => p,
            Err(e) => {
                drop(dir);
                emit_error(format_agent, "E_IO", None, None, None, None, None, &e, None);
                process::exit(4);
            }
        };
        if link_native {
            let exe = dir.path.join("prog");
            if let Err(e) = link_object_with_flags(&bin, &exe, &link_flags) {
                drop(dir);
                emit_error(
                    format_agent,
                    "E_LINK",
                    None,
                    Some(&file),
                    None,
                    None,
                    None,
                    &e,
                    Some(LINK_HINT),
                );
                process::exit(4);
            }
            bin = exe;
        }
        let bin = bin.to_string_lossy().to_string();
        (Some(dir), bin, compiled_bytes)
    } else {
        if let Some(parent) = Path::new(&out_path).parent() {
            if !parent.as_os_str().is_empty() {
                if let Err(e) = fs::create_dir_all(parent) {
                    emit_error(
                        format_agent,
                        "E_IO",
                        None,
                        Some(&out_path),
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
        let compiled_bytes = if link_build {
            let exe = Path::new(&out_path);
            let linked = match &artifact {
                Artifact::Bytes(bytes) => link_executable_with_flags(bytes, exe, &link_flags),
                Artifact::MachODebug(object) => {
                    link_debug_executable_with_flags(object, exe, &link_flags)
                }
            };
            if size_report {
                object_bytes = Some(artifact.into_bytes());
            }
            match linked {
                Ok(b) => b,
                Err(e) => {
                    emit_error(
                        format_agent,
                        "E_LINK",
                        None,
                        Some(&file),
                        None,
                        None,
                        None,
                        &e,
                        Some(LINK_HINT),
                    );
                    process::exit(4);
                }
            }
        } else {
            let bytes = artifact.into_bytes();
            if let Err(e) = fs::write(&out_path, &bytes) {
                emit_error(
                    format_agent,
                    "E_IO",
                    None,
                    Some(&out_path),
                    None,
                    None,
                    None,
                    &format!("failed to write '{}': {}", out_path, e),
                    None,
                );
                process::exit(4);
            }
            bytes
        };
        if ws::is_apple_object_target(&target) || elf_object {
            let stem = Path::new(&out_path)
                .file_stem()
                .and_then(|s| s.to_str())
                .unwrap_or("word_module");
            if let Err(e) = ws::write_sibling_c_header(Path::new(&out_path), &unit, stem) {
                emit_error(
                    format_agent,
                    "E_IO",
                    None,
                    Some(&out_path),
                    None,
                    None,
                    None,
                    &e,
                    None,
                );
                process::exit(4);
            }
        }
        #[cfg(unix)]
        if ws::is_elf_exec_target(&target) && !elf_object {
            if let Ok(meta) = fs::metadata(&out_path) {
                let mut perms = meta.permissions();
                perms.set_mode(0o755);
                if let Err(e) = fs::set_permissions(&out_path, perms) {
                    emit_error(
                        format_agent,
                        "E_IO",
                        None,
                        Some(&out_path),
                        None,
                        None,
                        None,
                        &format!("failed to set executable permissions: {}", e),
                        None,
                    );
                    process::exit(4);
                }
            }
        }
        (None, out_path, compiled_bytes)
    };

    let size_fields = if size_report {
        unit.roots
            .report_fields(
                plan.as_ref(),
                &target,
                unit.kind,
                &compiled_bytes,
                object_bytes.as_deref(),
                format_agent,
            )
            .unwrap_or_else(|e| {
                emit_error(
                    format_agent,
                    "E_SIZE_REPORT",
                    None,
                    Some(&target_bin),
                    None,
                    None,
                    None,
                    &e,
                    None,
                );
                process::exit(4);
            })
    } else {
        String::new()
    };
    let out_bytes = compiled_bytes.len();
    let sha256 = sha256_hex(&compiled_bytes);
    let codegen_us = t_cg.elapsed().as_micros();
    let total_us = t0.elapsed().as_micros();

    if cmd == "build" {
        if format_agent {
            println!(
                "{{{solver_field}{}{debug_field}{size_fields}\"ok\": true, \"status\": \"built\", \"release\": {}, \"target\": {}, \"output\": {}, \"bytes\": {}, \"sha256\": {}, \"functions\": {}, \"cache_hits\": {}, \"fresh_queries\": {}, \"lower_hits\": {}, \"lower_runs\": {}, \"opt_hits\": {}, \"opt_runs\": {}, \"hir_fallbacks\": {}, \"proven_obligations\": {}, \"eliminated_bounds_checks\": {}, \"parse_us\": {}, \"verify_us\": {}, \"codegen_us\": {}, \"total_us\": {}, {}}}",
                ws::std_root_field(std_used.as_deref()),
                release,
                json_str(&target),
                json_str(&target_bin),
                out_bytes,
                json_str(&sha256),
                report.total_functions,
                report.cached_hits,
                report.fresh_queries,
                ir.lower_hits, ir.lower_runs, ir.opt_hits, ir.opt_runs,
                report.hir_fallbacks,
                report.proven_obligations,
                report.eliminated_bounds_checks,
                parse_us,
                verify_us,
                codegen_us,
                total_us,
                trust.report_fields(&unverified)
            );
        } else {
            ws::print_std_root(std_used.as_deref());
            pipeline::print_unverified_warning(&unverified);
            println!(
                "BUILT [{}] {} ({} bytes, sha256={}) | {} | bounds_eliminated={} | parse={}µs verify={}µs codegen={}µs total={}µs",
                target,
                target_bin,
                out_bytes,
                &sha256[..16],
                trust.proven(),
                report.eliminated_bounds_checks,
                parse_us,
                verify_us,
                codegen_us,
                total_us
            );
            if size_report {
                println!("{size_fields}");
            }
        }
        return;
    }

    let status = Command::new(&target_bin).args(program_args).status();
    drop(run_dir_guard);
    match status {
        Ok(st) => {
            let code = run::exit_code_of(st);
            if !format_agent {
                let assumed = trust
                    .qualifier()
                    .map(|q| format!(" ({q})"))
                    .unwrap_or_default();
                eprintln!(
                    "[wordc] {}+compiled{} [{}] in {}µs ({}B {}, {} runtime checks) | exit={}",
                    if trust.has_guards() {
                        "runtime-checked"
                    } else {
                        "verified"
                    },
                    assumed,
                    target,
                    total_us,
                    out_bytes,
                    if link_native {
                        "Mach-O object + cc"
                    } else if target == "windows-x64" {
                        "PE64"
                    } else {
                        "W^X ELF64"
                    },
                    unit.runtime_checks.len(),
                    code
                );
            }
            process::exit(code);
        }
        Err(e) => {
            emit_error(
                format_agent,
                "E_EXEC",
                None,
                Some(&target_bin),
                None,
                None,
                None,
                &format!("failed to execute {}: {}", target_bin, e),
                None,
            );
            process::exit(4);
        }
    }
}
