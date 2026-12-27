use std::path::{Path, PathBuf};

use word_ast::ast::Program;
use word_hash::ProofCache;
use word_hir::{build_hir, HirNodeIndex, HirProgram, HirTy};
use word_ir::format_module;
use word_ir_lower::{lower_hir_program, lower_program, LowerOptions};
use word_verify::{Verifier, VerifyReport};

const SINGLE_FILES: [&str; 5] = [
    "examples/verified_showcase.word",
    "examples/v2_1_showcase.word",
    "examples/v3_phase2_showcase.word",
    "examples/http_loopback_demo.word",
    "selfhost/wordc_bootstrap.word",
];
const WORKSPACES: [&str; 2] = ["std/word-std", "std/word-ui"];
const TARGET: &str = "linux-x64";

fn repo() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn parse_post_surface(path: &str) -> Program {
    let src = std::fs::read_to_string(repo().join(path)).unwrap();
    let tokens = word_parse::lexer::tokenize(&src).unwrap();
    word_parse::parser::Parser::new(tokens)
        .parse_program()
        .unwrap_or_else(|e| panic!("{path}: {e}"))
}

fn parse_source(src: &str) -> Program {
    let tokens = word_parse::lexer::tokenize(src).unwrap();
    word_parse::parser::Parser::new(tokens)
        .parse_program()
        .unwrap()
}

fn verify(verifier: &mut Verifier<'_>) -> VerifyReport {
    let mut cache = ProofCache::load("/tmp/word_cli_hir_ssot_unused_cache");
    verifier.verify_program(&mut cache, false)
}

fn outcome(report: &VerifyReport) -> (Vec<String>, usize, usize, usize, usize) {
    let diagnostics = report
        .diagnostics
        .iter()
        .map(|d| {
            format!(
                "{} {} {}:{} {}",
                d.code, d.function, d.line, d.col, d.message
            )
        })
        .collect();
    (
        diagnostics,
        report.total_functions,
        report.proven_obligations,
        report.eliminated_bounds_checks,
        report.eliminated_div_checks,
    )
}

fn mono(label: &str, program: &Program) -> Program {
    word_mono::elaborate_program(program).unwrap_or_else(|e| panic!("{label}: {e}"))
}

fn production_corpus() -> Vec<(String, Program)> {
    let mut out = Vec::new();
    for path in SINGLE_FILES {
        let surfaced = parse_post_surface(path);
        out.push((format!("{path} [mono]"), mono(path, &surfaced)));
        out.push((format!("{path} [surface]"), surfaced));
    }
    for workspace in WORKSPACES {
        let dir = repo().join(workspace);
        let std_root = word_pkg::find_std_root(&dir, None);
        let ws = word_pkg::ResolvedWorkspace::load_for_target(&dir, TARGET, std_root.as_deref())
            .unwrap_or_else(|e| panic!("{workspace}: {e:?}"));
        for (name, rc) in &ws.crates {
            let label = format!("{workspace}:{name}");
            let surfaced = word_mono::elaborate_templates(&rc.verify_program)
                .unwrap_or_else(|e| panic!("{label}: {e}"));
            out.push((
                format!("{label} [verify mono]"),
                mono(&label, &rc.verify_program),
            ));
            out.push((format!("{label} [verify surface]"), surfaced));
            let linked = ws
                .linked_program(name, TARGET)
                .unwrap_or_else(|e| panic!("{label}: {e:?}"));
            out.push((format!("{label} [linked mono]"), mono(&label, &linked)));
        }
    }
    out
}

fn incomplete(label: &str, program: &Program, hir: &HirProgram) -> Option<String> {
    let mut problems = Vec::new();
    if let Err(issues) = hir.validate_complete() {
        let shown: Vec<String> = issues
            .iter()
            .take(8)
            .map(|i| {
                format!(
                    "    [{:?}] {}::{} {}:{} {}",
                    i.kind, i.owner_crate, i.function, i.span.line, i.span.col, i.detail
                )
            })
            .collect();
        problems.push(format!("  {} issues\n{}", issues.len(), shown.join("\n")));
    }
    let counts = (
        hir.count_opaque_nodes(),
        hir.count_unknown_types(),
        hir.count_unresolved_calls(),
    );
    if counts != (0, 0, 0) {
        problems.push(format!("  opaque/unknown/unresolved = {counts:?}"));
    }
    if hir.fns.len() != program.functions.len() || hir.drops.len() != program.drops.len() {
        problems.push("  fn/drop lists are not one-to-one with the program".to_string());
    }
    for (decl, hf) in program.functions.iter().zip(&hir.fns) {
        if let Err(e) = HirNodeIndex::for_fn(decl, hf) {
            problems.push(format!("  fn {}: {}", decl.name, e.message));
        }
    }
    for (decl, hd) in program.drops.iter().zip(&hir.drops) {
        if let Err(e) = HirNodeIndex::for_drop(decl, hd) {
            problems.push(format!("  drop {}: {}", decl.type_name, e.message));
        }
    }
    (!problems.is_empty()).then(|| format!("{label}:\n{}", problems.join("\n")))
}

#[test]
fn hir_is_complete_on_every_production_program_form() {
    let corpus = production_corpus();
    assert!(corpus.len() >= 30, "corpus shrank to {}", corpus.len());
    let failures: Vec<String> = corpus
        .iter()
        .filter_map(|(label, program)| incomplete(label, program, &build_hir(program)))
        .collect();
    assert!(
        failures.is_empty(),
        "{} incomplete programs\n{}",
        failures.len(),
        failures
            .iter()
            .take(6)
            .cloned()
            .collect::<Vec<_>>()
            .join("\n")
    );
}

#[test]
fn verifier_and_backend_run_on_one_shared_hir() {
    for path in SINGLE_FILES {
        let program = mono(path, &parse_post_surface(path));
        let hir = build_hir(&program);

        let mut shared = Verifier::new_with_hir(&program, &hir, TARGET);
        assert!(
            std::ptr::eq(shared.hir(), &hir),
            "{path}: the verifier did not keep the shared HIR"
        );
        let shared_report = verify(&mut shared);
        assert_eq!(
            shared.hir_fallbacks(),
            0,
            "{path}: functions verified without their HIR"
        );
        assert!(
            shared_report.diagnostics.is_empty(),
            "{path}: {:?}",
            outcome(&shared_report).0
        );
        assert!(shared_report.total_functions > 0, "{path}");

        let mut owned = Verifier::new_for_target(&program, TARGET);
        assert!(!std::ptr::eq(owned.hir(), &hir));
        assert!(owned.hir().validate_complete().is_ok(), "{path}");
        let owned_report = verify(&mut owned);
        assert_eq!(outcome(&shared_report), outcome(&owned_report), "{path}");

        for keep_pub_exports in [false, true] {
            let opts = LowerOptions { keep_pub_exports };
            let through_shared = lower_hir_program(&hir, &program, opts).map(|m| format_module(&m));
            let through_default = lower_program(&program, opts).map(|m| format_module(&m));
            assert!(through_shared.is_ok(), "{path}: {through_shared:?}");
            assert_eq!(through_shared, through_default, "{path}");
        }
    }
}

#[test]
fn std_aliases_propagate_the_original_option_and_result() {
    let dir = std::env::temp_dir().join(format!("word-std-try-{}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    std::fs::write(
        dir.join("main.word"),
        r#"
        use std_core::*;
        type MaybeNumber = Option<i64>;
        type NumberResult = Result<i64, i64>;

        fn is_seven(x: MaybeNumber) -> Option<bool> { ret .Some(x? == 7) }
        fn check(x: NumberResult) -> Result<bool, i64> { ret .Ok(x? == 7) }

        fn main() -> i64 {
            let a: MaybeNumber = .Some(7)
            let b: NumberResult = .Err(3)
            let ok = match is_seven(a) { .Some(t) => t, .None => false }
            match check(b) {
                .Err(e) => { if ok && e == 3 { ret 0 } ret 2 },
                .Ok(x) => { ret 1 },
            }
        }
    "#,
    )
    .unwrap();
    let run = std::process::Command::new(env!("CARGO_BIN_EXE_wordc"))
        .current_dir(&dir)
        .args([
            "run",
            "main.word",
            "--interp",
            "--leak-check",
            "--no-cache",
            "--std",
        ])
        .arg(repo().join("std/word-std"))
        .output()
        .unwrap();
    std::fs::remove_dir_all(dir).unwrap();
    assert!(run.status.success(), "{run:?}");
    assert!(
        String::from_utf8_lossy(&run.stderr).contains("live_heap_blocks=0"),
        "{run:?}"
    );
}

#[test]
fn std_single_file_build_reuses_verified_hir_without_fallbacks() {
    let temp = std::env::temp_dir().join(format!("word-std-hir-{}", std::process::id()));
    std::fs::create_dir_all(&temp).unwrap();
    let source = temp.join("main.word");
    let output = temp.join("app");
    let sdk = repo().join("std/word-std");
    let program = "use std_collections::*;\nfn main() -> i64 eff { mem } { let xs: Vec<i64> = vec_new(); xs.push(5); ret xs.get(0); }\n";
    std::fs::write(&source, program).unwrap();
    let build = || {
        std::process::Command::new(env!("CARGO_BIN_EXE_wordc"))
            .current_dir(&temp)
            .args(["build", "main.word", "--target=linux-x64", "--std"])
            .arg(&sdk)
            .args(["--release", "--format=agent", "--no-cache", "-o", "app"])
            .output()
            .unwrap()
    };
    let built = build();
    let json = String::from_utf8(built.stdout).unwrap();
    assert!(
        built.status.success(),
        "{json} {}",
        String::from_utf8_lossy(&built.stderr)
    );
    assert!(json.contains("\"hir_fallbacks\": 0"), "{json}");
    assert!(std::fs::read(output).unwrap().starts_with(b"\x7fELF"));

    let ws = word_pkg::ResolvedWorkspace::from_single_file(&source, TARGET, &sdk).unwrap();
    let root = mono("root", &ws.crates["root"].verify_program);
    let policy = word_verify::CrateCapPolicy {
        crate_name: "root".into(),
        model_sources: ws.graph.model_sources.clone(),
        sealed: ws
            .graph
            .crates
            .values()
            .filter(|s| !s.sealed_effects.is_empty())
            .map(|s| (s.name.clone(), s.sealed_effects.clone()))
            .collect(),
        crate_budgets: ws
            .crates
            .iter()
            .filter_map(|(n, c)| Some((n.clone(), c.allowed_effects.clone()?)))
            .collect(),
        ..Default::default()
    };
    let mut verifier = Verifier::new_for_target(&root, TARGET)
        .with_sourcemap(&ws.source_map)
        .with_cap_policy(policy);
    let bodies = verifier.hir().fns.as_ptr();
    let report = verify(&mut verifier);
    assert!(report.diagnostics.is_empty(), "{:?}", outcome(&report).0);
    assert_eq!(verifier.hir_fallbacks(), 0);
    let mut hir = verifier.into_hir();
    assert_eq!(bodies, hir.fns.as_ptr());
    let mut live = root;
    let stats = word_pkg::dce::eliminate_dead_code(&mut live, &["main"]);
    assert!(stats.functions_removed > 0);
    hir.retain_declarations(&live);
    assert_eq!(bodies, hir.fns.as_ptr());
    assert!(incomplete("filtered root", &live, &hir).is_none());
    let opts = LowerOptions::default();
    let shared = lower_hir_program(&hir, &live, opts).unwrap();
    assert_eq!(
        format_module(&shared),
        format_module(&lower_program(&live, opts).unwrap())
    );
    std::fs::remove_dir_all(temp).unwrap();
}

#[test]
fn a_hir_of_another_program_cannot_drive_the_backend() {
    let lowered = parse_source("fn main() -> i64 { let x = 1; let y = x + 2; ret y; }\n");
    let other = parse_source("fn main() -> i64 { ret 3; }\n");
    let opts = LowerOptions {
        keep_pub_exports: false,
    };
    assert!(lower_hir_program(&build_hir(&lowered), &lowered, opts).is_ok());
    let error = lower_hir_program(&build_hir(&other), &lowered, opts).unwrap_err();
    assert!(error.contains("E_HIR_MIRROR"), "{error}");
}

#[test]
fn a_match_bound_local_is_proven_at_the_width_the_backend_compiles() {
    let program = parse_source(
        "fn pick(c: i64, w: u32) -> i64\n  ens ret >= 1\n{\n  let x = match c { 0 => 1, _ => w };\n  let y = x + 1;\n  ret y as i64;\n}\n",
    );
    let hir = build_hir(&program);
    let pick = hir.fn_by_name("", "pick").unwrap();
    let width = |name: &str| {
        pick.locals
            .iter()
            .find(|l| l.name == name)
            .map(|l| l.ty.clone())
    };
    assert_eq!(width("x"), Some(HirTy::U32));
    assert_eq!(width("y"), Some(HirTy::U32));

    let report = verify(&mut Verifier::new_with_hir(&program, &hir, TARGET));
    let overflow: Vec<&str> = report
        .diagnostics
        .iter()
        .filter(|d| d.code == "E_INT_OVERFLOW")
        .map(|d| d.function.as_str())
        .collect();
    assert_eq!(overflow, ["pick"], "{:?}", outcome(&report).0);

    let guarded = parse_source(
        "fn pick(c: i64, w: u32) -> i64\n  req w < 1000\n  ens ret >= 1\n{\n  let x = match c { 0 => 1, _ => w };\n  let y = x + 1;\n  ret y as i64;\n}\n",
    );
    let report = verify(&mut Verifier::new_for_target(&guarded, TARGET));
    assert!(report.diagnostics.is_empty(), "{:?}", outcome(&report).0);
}

#[test]
fn mixed_bool_and_integer_builtins_cannot_type_as_bool() {
    for expr in [
        "max(b, 6)",
        "max(6, b)",
        "min(b, 6)",
        "wrapping_sub(b, 6)",
        "sat_sub(b, 6)",
    ] {
        let src = format!(
            "fn main() -> i64 eff {{ io }} {{\n  let b = true;\n  let c: bool = {expr};\n  let n = c as i64;\n  let a = [10, 20, 30];\n  io.println(a[n - 6]);\n  ret 0;\n}}\n"
        );
        let program = parse_source(&src);
        let hir = build_hir(&program);
        let report = verify(&mut Verifier::new_with_hir(&program, &hir, TARGET));
        assert!(
            report
                .diagnostics
                .iter()
                .any(|d| d.code == "E_TYPE_MISMATCH"),
            "{expr}: expected E_TYPE_MISMATCH, got {:?}",
            outcome(&report).0
        );
    }
}

#[test]
fn dep_extern_c_symbol_never_binds_to_app_prefixed_function() {
    use word_ast::ast::{FnDecl, Program};
    let mut dep = parse_source("pub extern \"C\" fn probe(x: i64) -> i64 { ret 0; }\n");
    for f in &mut dep.functions {
        f.crate_name = "dep".to_string();
    }
    let mut app = parse_source(
        "fn app__probe(x: i64) -> i64 ens ret == 77 { ret 77; }\n\
         fn main() -> i64 eff { io } {\n\
           let a = probe(5);\n\
           let b = app__probe(5);\n\
           let t = [10, 20, 30];\n\
           io.println(t[a - 75] + b);\n\
           ret 0;\n\
         }\n",
    );
    for f in &mut app.functions {
        f.crate_name = "app".to_string();
    }
    let mut combined = Program::default();
    combined
        .functions
        .extend(dep.functions.into_iter().map(|mut f: FnDecl| {
            f.crate_name = "dep".to_string();
            f
        }));
    combined.functions.extend(app.functions);
    let hir = build_hir(&combined);
    let report = verify(&mut Verifier::new_with_hir(&combined, &hir, TARGET));
    assert!(
        !report.diagnostics.is_empty(),
        "dep::probe must not inherit app__probe's ens ret == 77"
    );
    let safe = {
        let mut dep = parse_source("pub extern \"C\" fn probe(x: i64) -> i64 { ret 0; }\n");
        let mut app = parse_source(
            "fn app__probe(x: i64) -> i64 { ret 1; }\n\
             fn main() -> i64 { ret probe(5) + app__probe(5); }\n",
        );
        for f in &mut dep.functions {
            f.crate_name = "dep".to_string();
        }
        for f in &mut app.functions {
            f.crate_name = "app".to_string();
        }
        let mut p = Program::default();
        p.functions.extend(dep.functions);
        p.functions.extend(app.functions);
        p
    };
    let safe_hir = build_hir(&safe);
    assert!(
        lower_hir_program(
            &safe_hir,
            &safe,
            LowerOptions {
                keep_pub_exports: false
            }
        )
        .is_ok(),
        "calling both dep's extern C probe and app__probe must lower cleanly"
    );
}

#[test]
fn checked_cli_preserves_shadowed_locals_and_rejects_unproven_ir_without_caching() {
    let temp = std::env::temp_dir().join(format!("word-shadow-hir-{}", std::process::id()));
    std::fs::create_dir(&temp).unwrap();
    let source = temp.join("main.word");
    let run = |args: &[&str]| {
        std::process::Command::new(env!("CARGO_BIN_EXE_wordc"))
            .current_dir(&temp)
            .args(args)
            .output()
            .unwrap()
    };
    let body = "fn main() -> i64 ens ret == 42 { let x = 42; if x == 42 { let x: u32 = 7; if x != 7 { ret 0; } } ret x; }";
    std::fs::write(&source, body).unwrap();
    let output = run(&["run", "main.word", "--interp", "--no-cache"]);
    assert_eq!(
        output.status.code(),
        Some(42),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    std::fs::write(&source, "fn main() -> i64 { ret 9 / 0; }").unwrap();
    for args in [vec!["ir", "main.word"], vec!["ir", "main.word", "--no-opt"]] {
        let output = run(&args);
        assert_eq!(output.status.code(), Some(1));
        assert!(output.stdout.is_empty());
        assert!(String::from_utf8_lossy(&output.stderr).contains("E_DIV_BY_ZERO"));
    }
    std::fs::write(
        &source,
        "pub fn add_pair(a: i64, b: i64) -> i64 { ret a + b; } fn main() -> i64 { ret 0; }",
    )
    .unwrap();
    let output = run(&["ir", "main.word"]);
    assert_eq!(output.status.code(), Some(1));
    assert!(output.stdout.is_empty());
    assert!(String::from_utf8_lossy(&output.stderr).contains("E_INT_OVERFLOW"));
    assert!(!temp.join(".wordcache").exists());
    std::fs::remove_dir_all(temp).unwrap();
}

#[test]
fn baremetal_clock_guard_distinguishes_hardware_cycles_from_host_time() {
    let temp = std::env::temp_dir().join(format!("word-clock-hir-{}", std::process::id()));
    std::fs::create_dir(&temp).unwrap();
    for (effect, intrinsic, allowed) in [("hw", "hw.rdtsc", true), ("clock", "clock.now_ns", false)]
    {
        let source = format!("fn main() -> i64 eff {{ {effect} }} {{ ret {intrinsic}(); }}");
        std::fs::write(temp.join("main.word"), &source).unwrap();
        let output = std::process::Command::new(env!("CARGO_BIN_EXE_wordc"))
            .current_dir(&temp)
            .args([
                "build",
                "main.word",
                "--target=baremetal-x64",
                "--no-cache",
                "--format=agent",
                "-o",
                effect,
            ])
            .output()
            .unwrap();
        let json = String::from_utf8(output.stdout).unwrap();
        assert_eq!(output.status.success(), allowed, "{json}");
        assert_eq!(temp.join(effect).exists(), allowed);
        let program = parse_source(&source);
        let hir = build_hir(&program);
        let module = lower_hir_program(&hir, &program, LowerOptions::default()).unwrap();
        let bytes = word_codegen::x64::CodegenX64::compile_ir_to_baremetal_bytes_for_program(
            &module, &program,
        );
        if allowed {
            assert_eq!(std::fs::read(temp.join(effect)).unwrap(), bytes.unwrap());
        } else {
            assert!(json.contains("E_TARGET_UNSUPPORTED"), "{json}");
            assert!(bytes.unwrap_err().contains("clock.now_ns"));
        }
    }
    std::fs::remove_dir_all(temp).unwrap();
}
