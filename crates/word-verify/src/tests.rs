use super::*;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};
use word_parse::lexer::tokenize;
use word_parse::parser::Parser;

static TEST_SEQ: AtomicU64 = AtomicU64::new(0);

fn parse(src: &str) -> Program {
    let tokens = tokenize(src).expect("tokenize");
    let mut parser = Parser::new(tokens);
    parser.parse_program().expect("parse")
}

fn parse_with_file(src: &str, file_id: u32, crate_name: &str) -> Program {
    let tokens = tokenize(src).expect("tokenize");
    let mut parser = Parser::new_with_file(tokens, file_id);
    let mut prog = parser.parse_program().expect("parse");
    for c in &mut prog.consts {
        c.crate_name = crate_name.to_string();
    }
    for r in &mut prog.resources {
        r.crate_name = crate_name.to_string();
    }
    for s in &mut prog.structs {
        s.crate_name = crate_name.to_string();
    }
    for e in &mut prog.enums {
        e.crate_name = crate_name.to_string();
    }
    for f in &mut prog.functions {
        f.crate_name = crate_name.to_string();
    }
    prog
}

fn unique_tmp_dir(label: &str) -> PathBuf {
    let seq = TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "word_verify_test_{}_{}_{}",
        label,
        std::process::id(),
        seq
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn normalize_slice_expr(e: &mut Expr) {
    match &mut e.kind {
        ExprKind::Call { callee, args, .. } => {
            if let Some(rest) = callee.strip_prefix("slice::") {
                *callee = format!("slice.{}", rest);
            }
            for a in args {
                normalize_slice_expr(a);
            }
        }
        ExprKind::BinOp(_, l, r) => {
            normalize_slice_expr(l);
            normalize_slice_expr(r);
        }
        ExprKind::UnOp(_, x)
        | ExprKind::FieldAccess(x, _)
        | ExprKind::ArrayRepeat(x, _)
        | ExprKind::ArrayRepeatConst(x, _)
        | ExprKind::Cast(x, _) => normalize_slice_expr(x),
        ExprKind::ArrayLit(xs) => {
            for x in xs {
                normalize_slice_expr(x);
            }
        }
        ExprKind::Index(a, i) => {
            normalize_slice_expr(a);
            normalize_slice_expr(i);
        }
        ExprKind::StructLit { fields, .. } => {
            for (_, v) in fields {
                normalize_slice_expr(v);
            }
        }
        ExprKind::EnumVariant {
            payload: Some(p), ..
        } => {
            normalize_slice_expr(p);
        }
        _ => {}
    }
}

fn normalize_slice_stmts(stmts: &mut [Stmt]) {
    for s in stmts {
        match &mut s.kind {
            StmtKind::Let {
                value, refinement, ..
            } => {
                normalize_slice_expr(value);
                if let Some(r) = refinement {
                    normalize_slice_expr(r);
                }
            }
            StmtKind::Assign { value, .. } | StmtKind::FieldAssign { value, .. } => {
                normalize_slice_expr(value);
            }
            StmtKind::IndexAssign { index, value, .. } => {
                normalize_slice_expr(index);
                normalize_slice_expr(value);
            }
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                normalize_slice_expr(cond);
                normalize_slice_stmts(then_body);
                normalize_slice_stmts(else_body);
            }
            StmtKind::Match { scrutinee, arms } => {
                normalize_slice_expr(scrutinee);
                for a in arms {
                    if let Some(p) = &mut a.pattern {
                        normalize_slice_expr(p);
                    }
                    normalize_slice_stmts(&mut a.body);
                }
            }
            StmtKind::LetMatch {
                refinement,
                scrutinee,
                arms,
                ..
            } => {
                normalize_slice_expr(scrutinee);
                if let Some(r) = refinement {
                    normalize_slice_expr(r);
                }
                for a in arms {
                    if let Some(p) = &mut a.pattern {
                        normalize_slice_expr(p);
                    }
                    normalize_slice_stmts(&mut a.body);
                }
            }
            StmtKind::While {
                test_prefix,
                cond,
                invariants,
                decreases,
                body,
            } => {
                normalize_slice_stmts(test_prefix);
                normalize_slice_expr(cond);
                for inv in invariants {
                    normalize_slice_expr(inv);
                }
                if let Some(d) = decreases {
                    normalize_slice_expr(d);
                }
                normalize_slice_stmts(body);
            }
            StmtKind::Return(e) | StmtKind::Expr(e) => normalize_slice_expr(e),
            _ => {}
        }
    }
}

fn verify_src(src: &str) -> VerifyReport {
    let mut prog = parse(&src.replace("slice.", "slice::"));
    for f in &mut prog.functions {
        for r in &mut f.requires {
            normalize_slice_expr(r);
        }
        for e in &mut f.ensures {
            normalize_slice_expr(e);
        }
        normalize_slice_stmts(&mut f.body);
    }
    let mut cache = ProofCache::load("/tmp/word_verify_unused_cache_dir");
    let mut v = Verifier::new(&prog);
    v.verify_program(&mut cache, false)
}

fn verify_src_raw(src: &str) -> VerifyReport {
    let prog = parse(src);
    let mut cache = ProofCache::load("/tmp/word_verify_unused_cache_dir");
    let mut v = Verifier::new(&prog);
    v.verify_program(&mut cache, false)
}

fn verify_src_target(src: &str, target: &str) -> VerifyReport {
    let mut prog = parse(&src.replace("slice.", "slice::"));
    for f in &mut prog.functions {
        normalize_slice_stmts(&mut f.body);
    }
    let mut cache = ProofCache::load("/tmp/word_verify_unused_cache_dir");
    let mut v = Verifier::new_for_target(&prog, target);
    v.verify_program(&mut cache, false)
}

fn diag_codes_for(report: &VerifyReport, fn_name: &str) -> Vec<&'static str> {
    report
        .diagnostics
        .iter()
        .filter(|d| d.function == fn_name)
        .map(|d| d.code)
        .collect()
}

#[test]
fn address_wait_and_wake_enforce_effects_layout_and_liveness() {
    let wait = "sync.wait(p, 8, 2)";
    let wake = "sync.wake_one(p, 8)";
    let full = "mem, sync, raw_mem, diverge";
    let source = |eff: &str, body: &str| format!("fn f(p: i64) eff {{ {eff} }} {{ {body}; }}");
    for target in ["linux-x64", "macos-arm64", "windows-x64", "wasm32"] {
        for (eff, call) in [(full, wait), ("mem, sync, raw_mem", wake)] {
            let report = verify_src_target(&source(eff, call), target);
            assert!(
                report.diagnostics.is_empty(),
                "{target}: {:?}",
                report.diagnostics
            );
        }
    }
    for call in [wait, wake] {
        let local = call.replace(", 8", ", offset");
        let report = verify_src_raw(&source(full, &format!("let offset = 8; {local}")));
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        let report = verify_src_target(&source(full, call), "baremetal-x64");
        assert!(diag_codes_for(&report, "f").contains(&"E_TARGET_UNSUPPORTED"));
        for eff in [
            "mem, sync, diverge",
            "mem, raw_mem, diverge",
            "sync, raw_mem, diverge",
        ] {
            let report = verify_src_raw(&source(eff, call));
            assert!(
                diag_codes_for(&report, "f").contains(&"E_EFFECT_DENIED"),
                "{eff} {call}"
            );
        }
        for (body, expected) in [
            (
                format!("let offset = 8; offset = 3; {local}"),
                "E_MEM_BOUNDS_UNPROVEN",
            ),
            (
                format!("let addr = 5; {}", call.replace("(p,", "(addr,")),
                "E_MEM_BOUNDS_UNPROVEN",
            ),
            (call.replace(", 8", ", 3"), "E_MEM_BOUNDS_UNPROVEN"),
            (call.replace(", 8", ", -8"), "E_MEM_BOUNDS_UNPROVEN"),
            (call.replace(", 8", ""), "E_ARITY_MISMATCH"),
            (call.replace(", 8", ", true"), "E_TYPE_MISMATCH"),
            (
                format!(
                    "let q = mem.alloc(16); let alias = q; mem.free(q, 16); {}",
                    call.replace("(p,", "(alias,")
                ),
                "E_USE_AFTER_FREE",
            ),
            (
                format!("let q = mem.alloc(8); {}", call.replace("(p,", "(q,")),
                "E_MEM_BOUNDS_UNPROVEN",
            ),
        ] {
            let report = verify_src_raw(&source(full, &body));
            assert!(
                diag_codes_for(&report, "f").contains(&expected),
                "{body}: {:?}",
                report.diagnostics
            );
        }
    }
    let denied = verify_src_raw(&source("mem, sync, raw_mem", wait));
    assert!(diag_codes_for(&denied, "f").contains(&"E_EFFECT_DENIED"));
}

// =========================================================================
// 1. 16/16 v1 Soundness Regressions (100% Backward Compatibility)
// =========================================================================
#[test]
fn test_all_16_v1_soundness_regressions_rejected() {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples/v1_soundness_regressions.word");
    let src = fs::read_to_string(&path).expect("read v1_soundness_regressions.word");
    let original = verify_src_raw(&src);
    assert!(diag_codes_for(&original, "clobber_cell").contains(&"E_POSTCOND_FAIL"));
    assert!(diag_codes_for(&original, "attack_struct_alias_and_ssa").is_empty());
    let mutable = src
        .replace("clobber_cell(c: Cell)", "clobber_cell(inout c: Cell)")
        .replace(
            "mut_pair(a: Cell, b: Cell)",
            "mut_pair(inout a: Cell, inout b: Cell)",
        )
        .replace(
            "clobber_and_stop(c: Cell)",
            "clobber_and_stop(inout c: Cell)",
        );
    let report = verify_src_raw(&mutable);
    let separate = verify_src_raw(
        &mutable
            .replace("mut_pair(s, s)", "let t = Cell { val: 0 }; mut_pair(s, t)")
            .replace(
                "while clobber_and_stop(s) == 1",
                "let stop = clobber_and_stop(s); while stop == 1",
            ),
    );
    for attack in [
        "attack_struct_alias_and_ssa",
        "attack_while_cond_mut_struct",
    ] {
        assert!(!diag_codes_for(&report, attack).contains(&"E_DIV_BY_ZERO"));
        assert!(!diag_codes_for(&separate, attack).contains(&"E_ALIAS_CONFLICT"));
        assert!(diag_codes_for(&separate, attack).contains(&"E_DIV_BY_ZERO"));
    }

    let expected: &[(&str, &str)] = &[
        ("attack_overflow", "E_INT_OVERFLOW"),
        ("attack_non_exhaustive", "E_NON_EXHAUSTIVE_MATCH"),
        ("attack_match_ssa_div0", "E_DIV_BY_ZERO"),
        ("attack_match_linear", "E_LINEAR_BRANCH_DIVERGE"),
        ("attack_while_linear", "E_LINEAR_LOOP_VIOLATION"),
        ("attack_struct_alias_and_ssa", "E_ALIAS_CONFLICT"),
        ("attack_ens_contradiction", "E_DIV_BY_ZERO"),
        ("attack_while_mut_struct", "E_DIV_BY_ZERO"),
        ("attack_while_cond_div0", "E_DIV_BY_ZERO"),
        ("attack_while_break_inv", "E_LOOP_INV_BREAK"),
        ("attack_inferred_res_leak", "E_RESOURCE_LEAK"),
        ("attack_mem_oob", "E_MEM_BOUNDS_UNPROVEN"),
        ("attack_raw_mem_cap", "E_EFFECT_DENIED"),
        ("attack_unbounded_argv", "E_ARGV_BOUNDS"),
        ("attack_buf_reassign_oob", "E_EFFECT_DENIED"),
        ("attack_while_cond_mut_struct", "E_ALIAS_CONFLICT"),
    ];

    for (fn_name, code) in expected {
        let codes = diag_codes_for(&report, fn_name);
        assert!(
            codes.contains(code),
            "expected `{}` for `{}` in v1_soundness_regressions.word, got {:?}",
            code,
            fn_name,
            codes
        );
    }

    // Helper functions in the file must stay clean
    assert!(diag_codes_for(&report, "clobber_cell").is_empty());
    assert!(diag_codes_for(&report, "mut_pair").is_empty());
    assert!(diag_codes_for(&report, "make_handle").is_empty());
    assert!(diag_codes_for(&report, "clobber_and_stop").is_empty());

    // Every single diagnostic must carry an actionable fix_hint
    for d in &report.diagnostics {
        assert!(
            d.fix_hint.as_ref().map(|h| !h.is_empty()).unwrap_or(false),
            "missing fix_hint on diagnostic {:?}",
            d
        );
    }
}

// =========================================================================
// 2. Structured Diagnostics v2 + SourceMap Resolution
// =========================================================================
#[test]
fn proof_work_limits_identify_the_first_unfinished_obligation() {
    use crate::borrow::budget::Limits;
    use crate::budget::WorkBudget;
    let mut sm = SourceMap::new();
    let id = sm.add_file("accounting", "totals.word");
    let program = parse_with_file(
        "fn total(n: i64) -> i64 {\n    ret n + 1;\n}",
        id,
        "accounting",
    );
    for runtime in [false, true] {
        let mut options = ProofOptions::default();
        options.runtime_checks = runtime;
        let mut verifier = Verifier::new(&program)
            .with_sourcemap(&sm)
            .with_options(&options);
        verifier.prepare();
        for (scope, function, obligation) in [("obligation", 256, 2), ("function", 6, 256)] {
            let mut cx = UnitCx::new(&verifier.frozen);
            cx.work = std::rc::Rc::new(WorkBudget::new(Limits {
                function,
                obligation,
            }));
            cx.verify_fn(crate::unit::UnitId::Function(0));
            let [d] = cx.diagnostics.as_slice() else {
                panic!("{:?}", cx.diagnostics)
            };
            assert_eq!(d.code, "E_VERIFY_BUDGET");
            assert_eq!(d.cause, DiagCause::SolverBudgetExceeded);
            assert_eq!(
                (d.file.as_str(), d.function.as_str(), d.line),
                ("totals.word", "total", 2)
            );
            assert_eq!(d.violated_contract.as_deref(), Some("E_INT_OVERFLOW"));
            assert!(d.message.contains(scope), "{d:?}");
            assert!(cx.runtime_checks.is_empty());
        }
    }
}

#[test]
fn test_sourcemap_populates_crate_file_and_fix_hint() {
    let mut sm = SourceMap::new();
    let fid = sm.add_file("net_parser", "crates/net_parser/src/frame.word");
    let prog = parse_with_file(
        r#"
        fn bad_div(x: i64) -> i64 {
            ret 10 / x
        }
        "#,
        fid,
        "net_parser",
    );
    let mut cache = ProofCache::load("/tmp/word_verify_unused_cache_dir");
    let mut verifier = Verifier::new(&prog).with_sourcemap(&sm);
    let report = verifier.verify_program(&mut cache, false);

    assert_eq!(report.diagnostics.len(), 1);
    let d = &report.diagnostics[0];
    assert_eq!(d.code, "E_DIV_BY_ZERO");
    assert_eq!(d.crate_name, "net_parser");
    assert_eq!(d.file, "crates/net_parser/src/frame.word");
    assert_eq!(d.span.file_id, fid);
    assert!(d.fix_hint.is_some());
    let json = d.to_json();
    assert!(json.contains("\"crate\": \"net_parser\""));
    assert!(json.contains("\"file\": \"crates/net_parser/src/frame.word\""));
    assert!(json.contains("\"fix_hint\":"));
}

// =========================================================================
// 3. Per-Crate Capability Budgets, Transitive Audit & Cache Invalidation
// =========================================================================
#[test]
fn test_crate_cap_policy_direct_and_transitive_violations() {
    let mut sm = SourceMap::new();
    let f_io = sm.add_file("io_crate", "crates/io_crate/src/lib.word");
    let f_pure = sm.add_file("pure_crate", "crates/pure_crate/src/lib.word");

    let mut p_io = parse_with_file(
        r#"
        pub fn emit_log(x: i64) -> i64
            eff { io }
        {
            io.println(x)
            ret 0
        }
        "#,
        f_io,
        "io_crate",
    );
    let p_pure = parse_with_file(
        r#"
        pub fn direct_violation(x: i64) -> i64
            eff { io }
        {
            io.println(x)
            ret 0
        }

        pub fn transitive_violation(x: i64) -> i64
            eff { io }
        {
            ret io_crate::emit_log(x)
        }

        pub fn pure_ok(x: i64) -> i64
            req x >= 0 && x <= 100
        {
            ret x + 1
        }
        "#,
        f_pure,
        "pure_crate",
    );
    p_io.functions.extend(p_pure.functions);

    let mut budgets = BTreeMap::new();
    let mut io_allowed = BTreeSet::new();
    io_allowed.insert("io".to_string());
    budgets.insert("io_crate".to_string(), io_allowed);
    budgets.insert("pure_crate".to_string(), BTreeSet::new()); // pure-only!

    // 1. Verifier enforcement
    let mut cache = ProofCache::load("/tmp/word_verify_unused_cache_dir");
    let mut verifier = Verifier::new(&p_io)
        .with_sourcemap(&sm)
        .with_crate_budgets(budgets.clone());
    let report = verifier.verify_program(&mut cache, false);

    assert!(diag_codes_for(&report, "emit_log").is_empty());
    assert!(diag_codes_for(&report, "pure_ok").is_empty());
    assert!(diag_codes_for(&report, "direct_violation").contains(&"E_CAP_BUDGET_EXCEEDED"));
    assert!(diag_codes_for(&report, "transitive_violation").contains(&"E_CAP_BUDGET_EXCEEDED"));
    for d in report
        .diagnostics
        .iter()
        .filter(|d| d.code == "E_CAP_BUDGET_EXCEEDED")
    {
        assert!(d.hint().contains("allowed_effects in Word.toml"), "{d:?}");
    }

    // 2. Audit report (`wordc ws audit`)
    let audit = audit_program_effects(&p_io, &budgets);
    assert!(!audit.is_clean());
    assert!(audit.crates["io_crate"].violations.is_empty());
    assert!(audit.crates["io_crate"].direct_effects.contains("io"));
    assert_eq!(audit.crates["pure_crate"].violations.len(), 2);
    assert!(audit.crates["pure_crate"].transitive_effects.contains("io"));
}

#[test]
fn cold_verification_does_not_read_or_publish_proofs() {
    let dir = unique_tmp_dir("cold");
    let program = parse("fn f() -> i64 { ret 7 }");
    let cache = CrateProofCache::new(&dir, "root");
    let verify = |enabled| Verifier::new(&program).verify_program_with_crate_cache(&cache, enabled);
    let first = verify(false);
    assert_eq!(first.total_functions, 1);
    assert!(first.diagnostics.is_empty());
    assert!(!cache.cache_dir().exists());
    assert_eq!(verify(true).cached_hits, 0);
    assert_eq!(verify(true).cached_hits, 1);
    let replay = verify(false);
    assert_eq!(replay.cached_hits, 0);
    assert_eq!(replay.proof_hashes, first.proof_hashes);
    let mut file = ProofCache::load(dir.to_str().unwrap());
    let checked = Verifier::new(&program).verify_program(&mut file, false);
    assert!(!file.is_verified(&checked.proof_hashes["f"]));
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn test_cap_policy_and_target_change_invalidate_proof_cache() {
    let dir = unique_tmp_dir("cap_cache");
    let prog = parse_with_file(
        r#"
        pub fn log_val(x: i64) -> i64
            eff { io }
        {
            io.println(x)
            ret 0
        }
        "#,
        0,
        "svc",
    );

    let crate_cache = CrateProofCache::new(&dir, "svc");

    // Pass 1: allowed_effects = { io } -> proves & caches
    let mut allowed_io = BTreeSet::new();
    allowed_io.insert("io".to_string());
    let r1 = Verifier::new_for_target(&prog, "linux-x64")
        .with_cap_policy(CrateCapPolicy::for_crate("svc", allowed_io.clone()))
        .verify_program_with_crate_cache(&crate_cache, true);
    assert!(r1.diagnostics.is_empty(), "{:?}", r1.diagnostics);
    assert_eq!(r1.cached_hits, 0);

    // Pass 2: same policy & target -> cache HIT
    let r2 = Verifier::new_for_target(&prog, "linux-x64")
        .with_cap_policy(CrateCapPolicy::for_crate("svc", allowed_io.clone()))
        .verify_program_with_crate_cache(&crate_cache, true);
    assert!(r2.diagnostics.is_empty());
    assert_eq!(r2.cached_hits, 1);

    // Pass 3: tighten policy to pure-only -> MUST invalidate cache and emit E_CAP_BUDGET_EXCEEDED!
    let r3 = Verifier::new_for_target(&prog, "linux-x64")
        .with_cap_policy(CrateCapPolicy::for_crate("svc", BTreeSet::new()))
        .verify_program_with_crate_cache(&crate_cache, true);
    assert_eq!(r3.cached_hits, 0);
    assert!(diag_codes_for(&r3, "log_val").contains(&"E_CAP_BUDGET_EXCEEDED"));

    // Pass 4: switch target to wasm32 -> MUST invalidate cache and emit E_TARGET_UNSUPPORTED!
    let r4 = Verifier::new_for_target(&prog, "wasm32")
        .with_cap_policy(CrateCapPolicy::for_crate("svc", allowed_io))
        .verify_program_with_crate_cache(&crate_cache, true);
    assert_eq!(r4.cached_hits, 0);
    assert!(diag_codes_for(&r4, "log_val").contains(&"E_TARGET_UNSUPPORTED"));

    let _ = fs::remove_dir_all(&dir);
}

// =========================================================================
// 4. Checked Top-Level `const` Evaluation (DAG, Cycle, Overflow, NamedArray)
// =========================================================================
#[test]
fn test_const_dag_evaluation_and_smt_injection() {
    let report = verify_src(
        r#"
        const DOUBLE: i64 = BASE * 2;
        const BASE: i64 = 16;

        fn check_const(a: [u8; DOUBLE], i: i64) -> u8
            req i >= 0 && i < BASE
        {
            let b: [u8; DOUBLE] = [7; DOUBLE];
            ret a[i]
        }
        "#,
    );
    assert!(
        report.diagnostics.is_empty(),
        "unexpected diagnostics: {:?}",
        report.diagnostics
    );
    assert!(report.eliminated_bounds_checks >= 1);
}

#[test]
fn test_const_cycle_overflow_and_unresolved_rejected() {
    let r_cycle = verify_src(
        r#"
        const A: i64 = B + 1;
        const B: i64 = A + 1;
        fn main() -> i64 { ret 0 }
        "#,
    );
    assert!(
        r_cycle
            .diagnostics
            .iter()
            .any(|d| d.code == "E_CONST_CYCLE"),
        "expected E_CONST_CYCLE, got {:?}",
        r_cycle.diagnostics
    );

    let r_ovf = verify_src(
        r#"
        const HUGE: i64 = 9223372036854775807 + 1;
        fn main() -> i64 { ret 0 }
        "#,
    );
    assert!(
        r_ovf
            .diagnostics
            .iter()
            .any(|d| d.code == "E_CONST_OVERFLOW"),
        "expected E_CONST_OVERFLOW, got {:?}",
        r_ovf.diagnostics
    );

    let r_shift = verify_src(
        r#"
        const BAD_SH: i64 = 1 << 64;
        fn main() -> i64 { ret 0 }
        "#,
    );
    assert!(
        r_shift
            .diagnostics
            .iter()
            .any(|d| d.code == "E_SHIFT_OVERFLOW"),
        "expected E_SHIFT_OVERFLOW, got {:?}",
        r_shift.diagnostics
    );

    let r_unres = verify_src(
        r#"
        fn bad_arr(a: [u8; NO_SUCH_CONST]) -> i64 {
            let b: [u8; NO_SUCH_CONST] = [0; NO_SUCH_CONST];
            ret 0
        }
        "#,
    );
    assert!(
        r_unres
            .diagnostics
            .iter()
            .any(|d| d.code == "E_UNRESOLVED_CONST"),
        "expected E_UNRESOLVED_CONST, got {:?}",
        r_unres.diagnostics
    );
}

// =========================================================================
// 5. Verified Zero-Copy `u8` & `Slice<T>` (ZERO `raw_mem`!)
// =========================================================================
#[test]
fn test_zero_boilerplate_for_slice_scan_eliminates_bounds_checks() {
    let raw_report = verify_src_raw(
        r#"
        fn find_byte(view s: Slice<u8>, target: u8) -> i64 {
            for i in 0..s.len {
                if s[i] == target {
                    ret i
                }
            }
            ret -1
        }
        "#,
    );
    assert!(
        raw_report.diagnostics.is_empty(),
        "expected clean raw slice scan, got {:?}",
        raw_report.diagnostics
    );
    assert!(raw_report.eliminated_bounds_checks >= 1);

    let report = verify_src(
        r#"
        fn sum_bytes(view s: Slice<u8>) -> i64
            req s.len <= 1000000
        {
            let acc: i64 = 0
            for i in 0..s.len inv acc >= 0 && acc <= i * 255 {
                acc = acc + slice.load_u8(s, i)
            }
            ret acc
        }
        "#,
    );
    assert!(
        report.diagnostics.is_empty(),
        "expected clean pure slice scan, got {:?}",
        report.diagnostics
    );
    assert!(
        report.eliminated_bounds_checks >= 1,
        "expected >= 1 eliminated bounds checks, got {}",
        report.eliminated_bounds_checks
    );
}

#[test]
fn test_slice_sub_from_buf_from_array_from_str_and_contracts() {
    let report = verify_src(
        r#"
        fn tail(view s: Slice<u8>) -> Slice<u8>
            req s.len >= 1
            ens ret.len == s.len - 1
        {
            ret slice.sub(s, 1, s.len)
        }

        fn read_second(view s: Slice<u8>) -> u8
            req s.len >= 2
        {
            let t = tail(s)
            ret slice.load_u8(t, 0)
        }

        fn from_str_ok() -> u8 {
            let s = slice.from_str("hello")
            ret slice.load_u8(s, 4)
        }

        fn from_array_ok(a: [i64; 8]) -> i64 {
            let s = slice.from_array(a, 2, 4)
            ret slice.load_i64(s, 3)
        }

        fn from_buf_write_ok() -> u8
            eff { mem }
        {
            let b = mem.alloc(64)
            let s = slice.from_buf(b, 8, 16)
            slice.store_u8(s, 15, 255)
            let v: u8 = slice.load_u8(s, 15)
            mem.free(b, 64)
            ret v
        }

        fn write_slice_ok(view s: Slice<u8>) -> i64
            eff { io }
        {
            ret io.write_slice(1, s)
        }

        fn pass_str_lit_to_view_slice() -> u8 {
            ret read_second("hello")
        }
        "#,
    );
    assert!(
        report.diagnostics.is_empty(),
        "unexpected diagnostics: {:?}",
        report.diagnostics
    );
    assert!(report.eliminated_bounds_checks >= 6);
}

#[test]
fn test_slice_adversarial_attacks_rejected() {
    // 1. slice.sub inverted lo > hi -> E_SLICE_BOUNDS
    let r1 = verify_src(
        r#"
        fn bad_sub_inverted(view s: Slice<u8>) -> Slice<u8>
            req s.len >= 4
        {
            ret slice.sub(s, 3, 2)
        }
        "#,
    );
    assert!(diag_codes_for(&r1, "bad_sub_inverted").contains(&"E_SLICE_BOUNDS"));

    // 2. slice.sub OOB hi > s.len -> E_SLICE_BOUNDS
    let r2 = verify_src(
        r#"
        fn bad_sub_oob(view s: Slice<u8>) -> Slice<u8>
            req s.len == 4
        {
            ret slice.sub(s, 0, 5)
        }
        "#,
    );
    assert!(diag_codes_for(&r2, "bad_sub_oob").contains(&"E_SLICE_BOUNDS"));

    // 3. slice.load_u8 OOB -> E_SLICE_BOUNDS
    let r3 = verify_src(
        r#"
        fn bad_load_oob(view s: Slice<u8>) -> u8
            req s.len == 4
        {
            ret slice.load_u8(s, 4)
        }
        "#,
    );
    assert!(diag_codes_for(&r3, "bad_load_oob").contains(&"E_SLICE_BOUNDS"));

    // 4. view Slice mutation (direct, subslice laundering, and string literal) -> E_VIEW_MUTATE
    let r4 = verify_src(
        r#"
        fn bad_view_store(view s: Slice<u8>) -> i64
            req s.len >= 4
            eff { mem }
        {
            slice.store_u8(s, 0, 1)
            ret 0
        }

        fn bad_view_sub_launder(view s: Slice<u8>) -> i64
            req s.len >= 4
            eff { mem }
        {
            let sub = slice.sub(s, 0, 2)
            slice.store_u8(sub, 0, 1)
            ret 0
        }

        fn bad_str_mutate() -> i64
            eff { mem }
        {
            let s = slice.from_str("rodata")
            slice.store_u8(s, 0, 65)
            ret 0
        }

        fn bad_view_index_assign(view s: Slice<u8>) -> i64
            req s.len >= 4
            eff { mem }
        {
            s[0] = 1
            ret 0
        }
        "#,
    );
    assert!(diag_codes_for(&r4, "bad_view_store").contains(&"E_VIEW_MUTATE"));
    assert!(diag_codes_for(&r4, "bad_view_sub_launder").contains(&"E_VIEW_MUTATE"));
    assert!(diag_codes_for(&r4, "bad_str_mutate").contains(&"E_VIEW_MUTATE"));
    assert!(diag_codes_for(&r4, "bad_view_index_assign").contains(&"E_VIEW_MUTATE"));

    // 5. Use-after-free on buf_caps after mem.free, plus mem.free(b, 0) -> E_SLICE_BOUNDS / E_MEM_BOUNDS_UNPROVEN
    let r5 = verify_src(
        r#"
        fn bad_uaf_buf() -> i64
            eff { mem }
        {
            let b = mem.alloc(32)
            mem.free(b, 32)
            let s = slice.from_buf(b, 0, 8)
            ret slice.len(s)
        }

        fn bad_free_zero() -> i64
            eff { mem }
        {
            let b = mem.alloc(32)
            mem.free(b, 0)
            ret 0
        }

        fn bad_from_buf_oob() -> i64
            eff { mem }
        {
            let b = mem.alloc(16)
            let s = slice.from_buf(b, 8, 9)
            ret slice.len(s)
        }

        fn bad_from_array_oob(a: [u8; 8]) -> i64 {
            let s = slice.from_array(a, 5, 4)
            ret slice.len(s)
        }

        fn bad_store_u8_val(s: Slice<u8>) -> i64
            req s.len >= 1
            eff { mem }
        {
            slice.store_u8(s, 0, 256)
            ret 0
        }
        "#,
    );
    assert!(diag_codes_for(&r5, "bad_uaf_buf").contains(&"E_USE_AFTER_FREE"));
    assert!(!diag_codes_for(&r5, "bad_uaf_buf").contains(&"E_SLICE_BOUNDS"));
    assert!(diag_codes_for(&r5, "bad_free_zero").contains(&"E_MEM_BOUNDS_UNPROVEN"));
    assert!(diag_codes_for(&r5, "bad_from_buf_oob").contains(&"E_SLICE_BOUNDS"));
    assert!(diag_codes_for(&r5, "bad_from_array_oob").contains(&"E_SLICE_BOUNDS"));
    assert!(diag_codes_for(&r5, "bad_store_u8_val").contains(&"E_INT_OVERFLOW"));

    // 6. io.write_slice forbidden on wasm32 -> E_TARGET_UNSUPPORTED
    let r6 = verify_src_target(
        r#"
        fn bad_wasm_write(view s: Slice<u8>) -> i64
            eff { io }
        {
            ret io.write_slice(1, s)
        }
        "#,
        "wasm32",
    );
    assert!(diag_codes_for(&r6, "bad_wasm_write").contains(&"E_TARGET_UNSUPPORTED"));
}

#[test]
fn test_slice_len_havoc_in_while_and_if_is_sound() {
    let bad = verify_src(
        r#"
        fn bad_while_shrink(view s: Slice<u8>, n: i64) -> u8
            req s.len >= 10 && n >= 0 && n <= 10
        {
            let cur = s
            let i: i64 = 0
            while i < n
                inv i >= 0 && i <= n
                dec n - i
            {
                if i < s.len {
                    cur = slice.sub(s, i + 1, s.len)
                }
                i = i + 1
            }
            ret slice.load_u8(cur, 0)
        }
        "#,
    );
    // After loop, `cur.len` was havoced (may be 0!), so `cur[0]` MUST be rejected!
    assert!(
        diag_codes_for(&bad, "bad_while_shrink").contains(&"E_SLICE_BOUNDS"),
        "expected E_SLICE_BOUNDS after loop havoc, got {:?}",
        bad.diagnostics
    );
}

#[test]
fn test_cross_crate_private_access_and_const_div0_rejected() {
    let mut p1 = parse_with_file(
        r#"
        fn secret() -> i64 { ret 42 }
        "#,
        0,
        "core_crate",
    );
    let p2 = parse_with_file(
        r#"
        pub fn steal() -> i64 { ret core_crate::secret() }
        "#,
        1,
        "app_crate",
    );
    p1.functions.extend(p2.functions);
    let mut cache = ProofCache::load("/tmp/word_verify_unused_cache_dir");
    let report = Verifier::new(&p1).verify_program(&mut cache, false);
    assert!(diag_codes_for(&report, "steal").contains(&"E_PRIVATE_ACCESS"));

    let r_div0 = verify_src(
        r#"
        const BAD_DIV: i64 = 10 / 0;
        fn main() -> i64 { ret 0 }
        "#,
    );
    assert!(r_div0.diagnostics.iter().any(|d| d.code == "E_DIV_BY_ZERO"));
}

// =========================================================================
// 6. u8 Narrowing, Checked Shifts, Nested FieldAssign, Struct Defaults, Enums
// =========================================================================
#[test]
fn test_u8_widening_and_narrowing() {
    let ok = verify_src(
        r#"
        fn widen_and_mask(a: u8, b: i64) -> u8 {
            let sum: i64 = a + 1000
            let masked: u8 = (b & 255)
            ret masked
        }
        "#,
    );
    assert!(ok.diagnostics.is_empty(), "{:?}", ok.diagnostics);

    let bad = verify_src(
        r#"
        fn bad_narrow(x: i64) -> u8 {
            ret x
        }
        "#,
    );
    assert!(diag_codes_for(&bad, "bad_narrow").contains(&"E_INT_OVERFLOW"));
}

#[test]
fn test_checked_shift_bounds() {
    let ok = verify_src(
        r#"
        fn shift_ok(x: i64, k: i64) -> i64
            req k >= 0 && k < 64
        {
            let a = x << k
            let b = x >> (k & 63)
            ret a
        }
        "#,
    );
    assert!(ok.diagnostics.is_empty(), "{:?}", ok.diagnostics);

    let bad = verify_src(
        r#"
        fn shift_64(x: i64) -> i64 {
            ret x << 64
        }
        fn shift_neg(x: i64) -> i64 {
            ret x >> -1
        }
        "#,
    );
    assert!(diag_codes_for(&bad, "shift_64").contains(&"E_SHIFT_OVERFLOW"));
    assert!(diag_codes_for(&bad, "shift_neg").contains(&"E_SHIFT_OVERFLOW"));
}

#[test]
fn stack_check_detects_direct_and_mutual_recursion() {
    assert!(!has_recursive_calls(&parse("fn f() {} fn g() { f() }")));
    assert!(has_recursive_calls(&parse("fn f() { f() }")));
    assert!(has_recursive_calls(&parse("fn f() { g() } fn g() { f() }")));
}

#[test]
fn test_nested_field_assign_and_view_guard() {
    let ok = verify_src(
        r#"
        struct Inner { c: i64 }
        struct Outer { b: Inner, x: i64 }

        fn update_nested(a: Outer) -> i64
            ens ret == 42
        {
            a.b.c = 42
            ret a.b.c
        }
        "#,
    );
    assert!(ok.diagnostics.is_empty(), "{:?}", ok.diagnostics);

    let bad = verify_src(
        r#"
        struct Inner { c: i64 }
        struct Outer { b: Inner }

        fn mutate_view_nested(view a: Outer) -> i64 {
            a.b.c = 99
            ret a.b.c
        }
        "#,
    );
    assert!(diag_codes_for(&bad, "mutate_view_nested").contains(&"E_VIEW_MUTATE"));
}

#[test]
fn test_struct_defaults_and_enum_discriminants() {
    let ok = verify_src(
        r#"
        enum HttpStatus { Ok = 200, NotFound = 404 }

        struct Config {
            port: i64 = 8080,
            workers: i64,
        }

        fn make_cfg() -> i64
            ens ret == 8080
        {
            let cfg = Config { workers: 4 }
            ret cfg.port
        }

        fn div_by_status(s: HttpStatus) -> i64 {
            ret 1000 / s
        }
        "#,
    );
    assert!(ok.diagnostics.is_empty(), "{:?}", ok.diagnostics);

    let bad = verify_src(
        r#"
        struct Config {
            port: i64 = 8080,
            workers: i64,
        }

        fn missing_required() -> i64 {
            let cfg = Config { port: 9000 }
            ret cfg.port
        }
        "#,
    );
    assert!(diag_codes_for(&bad, "missing_required").contains(&"E_STRUCT_FIELDS"));
}

#[test]
fn test_struct_field_view_launder_and_while_nested_field_havoc() {
    let r_launder = verify_src(
        r#"
        struct Packet { data: Slice<u8> }

        fn bad_struct_view_launder(view s: Slice<u8>) -> i64
            req s.len >= 4
            eff { mem }
        {
            let pkt = Packet { data: s }
            slice.store_u8(pkt.data, 0, 1)
            ret 0
        }
        "#,
    );
    assert!(
        diag_codes_for(&r_launder, "bad_struct_view_launder").contains(&"E_VIEW_MUTATE"),
        "expected E_VIEW_MUTATE on struct-field view laundering, got {:?}",
        r_launder.diagnostics
    );

    let r_nested = verify_src(
        r#"
        struct Inner { c: i64 }
        struct Outer { b: Inner }

        fn bad_while_nested_div0(n: i64) -> i64
            req n >= 0 && n <= 5
        {
            let a = Outer { b: Inner { c: 5 } }
            let i: i64 = 0
            while i < n
                inv i >= 0 && i <= n
                dec n - i
            {
                a.b.c = 0
                i = i + 1
            }
            ret 100 / a.b.c
        }
        "#,
    );
    assert!(
        diag_codes_for(&r_nested, "bad_while_nested_div0").contains(&"E_DIV_BY_ZERO"),
        "expected E_DIV_BY_ZERO after nested field havoc in while loop, got {:?}",
        r_nested.diagnostics
    );
}

// =========================================================================
// 7. Mythos #1: `view Slice` & `.rodata` Mutability Laundering Prevention
// =========================================================================
#[test]
fn test_mythos1_rodata_and_view_slice_laundering_rejected() {
    let report = verify_src(
        r#"
        struct Packet { data: Slice<u8> }
        struct Envelope { pkt: Packet }

        fn ro() -> Slice<u8> {
            ret slice.from_str("x")
        }

        fn ro_chain() -> Slice<u8> {
            let s = ro()
            ret slice.sub(s, 0, s.len)
        }

        fn launder_with_mem(view s: Slice<u8>) -> Slice<u8>
            eff { mem }
        {
            ret s
        }

        fn wrap_ro(view s: Slice<u8>) -> Packet {
            ret Packet { data: s }
        }

        fn mutate_pkt(p: Packet) -> i64
            req p.data.len >= 1
            eff { mem }
        {
            slice.store_u8(p.data, 0, 1)
            ret 0
        }

        fn read_pkt(view p: Packet) -> u8
            req p.data.len >= 1
        {
            ret slice.load_u8(p.data, 0)
        }

        fn attack_write_ro_fn() -> i64
            eff { mem }
        {
            let s = ro()
            if s.len >= 1 {
                slice.store_u8(s, 0, 65)
            }
            ret 0
        }

        fn attack_write_ro_chain() -> i64
            eff { mem }
        {
            let s = ro_chain()
            if s.len >= 1 {
                slice.store_u8(s, 0, 65)
            }
            ret 0
        }

        fn attack_launder_eff_mem(view s: Slice<u8>) -> i64
            req s.len >= 1
            eff { mem }
        {
            let m = launder_with_mem(s)
            if m.len >= 1 {
                slice.store_u8(m, 0, 99)
            }
            ret 0
        }

        fn attack_struct_copy_launder(view s: Slice<u8>) -> i64
            req s.len >= 1
            eff { mem }
        {
            let p1 = Packet { data: s }
            let p2 = p1
            slice.store_u8(p2.data, 0, 1)
            ret 0
        }

        fn attack_struct_assign_launder(view s: Slice<u8>) -> i64
            req s.len >= 1
            eff { mem }
        {
            let b = mem.alloc(16)
            let ms = slice.from_buf(b, 0, 8)
            let p1 = Packet { data: s }
            let p2 = Packet { data: ms }
            p2 = p1
            slice.store_u8(p2.data, 0, 1)
            mem.free(b, 16)
            ret 0
        }

        fn attack_nested_struct_copy_launder(view s: Slice<u8>) -> i64
            req s.len >= 1
            eff { mem }
        {
            let p = Packet { data: s }
            let env = Envelope { pkt: p }
            slice.store_u8(env.pkt.data, 0, 1)
            ret 0
        }

        fn attack_return_wrapped_ro(view s: Slice<u8>) -> i64
            req s.len >= 1
            eff { mem }
        {
            let p = wrap_ro(s)
            if p.data.len >= 1 {
                slice.store_u8(p.data, 0, 1)
            }
            ret 0
        }

        fn attack_pass_ro_struct_to_mut(view s: Slice<u8>) -> i64
            req s.len >= 1
            eff { mem }
        {
            let p = Packet { data: s }
            ret mutate_pkt(p)
        }

        fn attack_pass_nested_ro_struct_to_mut(view s: Slice<u8>) -> i64
            req s.len >= 1
            eff { mem }
        {
            let p = Packet { data: s }
            let env = Envelope { pkt: p }
            ret mutate_pkt(env.pkt)
        }

        fn ok_pass_ro_struct_to_view(view s: Slice<u8>) -> u8
            req s.len >= 1
        {
            let p = Packet { data: s }
            ret read_pkt(p)
        }
        "#,
    );

    assert!(diag_codes_for(&report, "attack_write_ro_fn").contains(&"E_VIEW_MUTATE"));
    assert!(diag_codes_for(&report, "attack_write_ro_chain").contains(&"E_VIEW_MUTATE"));
    assert!(diag_codes_for(&report, "attack_launder_eff_mem").contains(&"E_VIEW_MUTATE"));
    assert!(diag_codes_for(&report, "attack_struct_copy_launder").contains(&"E_VIEW_MUTATE"));
    assert!(diag_codes_for(&report, "attack_struct_assign_launder").contains(&"E_VIEW_MUTATE"));
    assert!(diag_codes_for(&report, "attack_nested_struct_copy_launder").contains(&"E_VIEW_MUTATE"));
    assert!(diag_codes_for(&report, "attack_return_wrapped_ro").contains(&"E_VIEW_MUTATE"));
    assert!(diag_codes_for(&report, "attack_pass_ro_struct_to_mut").contains(&"E_VIEW_MUTATE"));
    assert!(
        diag_codes_for(&report, "attack_pass_nested_ro_struct_to_mut").contains(&"E_VIEW_MUTATE")
    );
    assert!(
        diag_codes_for(&report, "ok_pass_ro_struct_to_view").is_empty(),
        "unexpected diags: {:?}",
        diag_codes_for(&report, "ok_pass_ro_struct_to_view")
    );
}

// =========================================================================
// 8. Mythos #2: `buf_caps` UAF across `if`/`match`/`while` + Derived Slices
// =========================================================================
#[test]
fn test_mythos2_uaf_across_if_match_while_and_derived_slices() {
    let report = verify_src(
        r#"
        fn attack_if_free_mem_load(cond: i64) -> u8
            eff { mem }
        {
            let b = mem.alloc(64)
            if cond > 0 {
                mem.free(b, 64)
            }
            ret mem.load_u8(b, 0)
        }

        fn attack_if_free_derived_slice(cond: i64) -> u8
            eff { mem }
        {
            let b = mem.alloc(64)
            let s = slice.from_buf(b, 0, 16)
            let sub = slice.sub(s, 0, 8)
            let s2 = sub
            if cond > 0 {
                mem.free(b, 64)
            }
            ret slice.load_u8(s2, 0)
        }

        fn attack_free_slice_index_and_store() -> u8
            eff { mem }
        {
            let b = mem.alloc(64)
            let s = slice.from_buf(b, 0, 16)
            mem.free(b, 64)
            s[0] = 7
            let v: u8 = s[0]
            ret v
        }

        fn attack_match_free_uaf(k: i64) -> u8
            eff { mem }
        {
            let b = mem.alloc(64)
            let s = slice.from_buf(b, 0, 16)
            match k {
                0 => { mem.free(b, 64) },
                _ => {},
            }
            ret slice.load_u8(s, 0)
        }

        fn attack_while_free_uaf(n: i64) -> u8
            req n >= 0 && n <= 5
            eff { mem }
        {
            let b = mem.alloc(64)
            let s = slice.from_buf(b, 0, 16)
            let i: i64 = 0
            while i < n
                inv i >= 0 && i <= n
                dec n - i
            {
                if i == 0 {
                    mem.free(b, 64)
                }
                i = i + 1
            }
            ret slice.load_u8(s, 0)
        }

        fn attack_while_free_mem_load(n: i64) -> u8
            req n >= 0 && n <= 5
            eff { mem }
        {
            let b = mem.alloc(64)
            let i: i64 = 0
            while i < n
                inv i >= 0 && i <= n
                dec n - i
            {
                mem.free(b, 64)
                i = i + 1
            }
            ret mem.load_u8(b, 0)
        }

        fn ok_diverging_if_free(cond: i64) -> u8
            eff { mem }
        {
            let b = mem.alloc(64)
            let s = slice.from_buf(b, 0, 16)
            if cond > 0 {
                mem.free(b, 64)
                ret 0
            }
            let v: u8 = slice.load_u8(s, 0)
            mem.free(b, 64)
            ret v
        }

        fn ok_while_local_alloc_free(n: i64) -> i64
            req n >= 0 && n <= 5
            eff { mem }
        {
            let i: i64 = 0
            while i < n
                inv i >= 0 && i <= n
                dec n - i
            {
                let lb = mem.alloc(16)
                let ls = slice.from_buf(lb, 0, 8)
                let _v: u8 = slice.load_u8(ls, 0)
                mem.free(lb, 16)
                i = i + 1
            }
            ret i
        }
        "#,
    );

    assert!(diag_codes_for(&report, "attack_if_free_mem_load").contains(&"E_USE_AFTER_FREE"));
    assert!(diag_codes_for(&report, "attack_if_free_derived_slice").contains(&"E_USE_AFTER_FREE"));
    assert!(
        diag_codes_for(&report, "attack_free_slice_index_and_store").contains(&"E_USE_AFTER_FREE")
    );
    assert!(diag_codes_for(&report, "attack_match_free_uaf").contains(&"E_USE_AFTER_FREE"));
    assert!(diag_codes_for(&report, "attack_while_free_uaf").contains(&"E_USE_AFTER_FREE"));
    assert!(diag_codes_for(&report, "attack_while_free_mem_load").contains(&"E_USE_AFTER_FREE"));
    assert!(
        diag_codes_for(&report, "ok_diverging_if_free").is_empty(),
        "unexpected diags: {:?}",
        diag_codes_for(&report, "ok_diverging_if_free")
    );
    assert!(
        diag_codes_for(&report, "ok_while_local_alloc_free").is_empty(),
        "unexpected diags: {:?}",
        diag_codes_for(&report, "ok_while_local_alloc_free")
    );
}

// =========================================================================
// 9. Mythos #4: `cap.rs` Audit Accuracy (ZERO False-Clean `ws audit`!)
// =========================================================================
#[test]
fn test_mythos4_cap_audit_catches_io_slice_index_letmatch_and_raw_mem() {
    let mut prog = parse_with_file(
        r#"
        fn sneak_print_i64(x: i64) -> i64 {
            io.print_i64(x)
            ret 0
        }

        fn sneak_io_write(p: i64) -> i64 {
            io.write(1, p, 4)
            ret 0
        }

        fn sneak_slice_index_assign(s: Slice<u8>) -> i64 {
            s[0] = 1
            ret 0
        }

        fn sneak_let_match_io(k: i64) -> i64 {
            let x: i64 = match k {
                0 => {
                    io.print_i64(k)
                    1
                },
                _ => 2,
            }
            ret x
        }
        "#,
        0,
        "pure_crate",
    );

    let mem_crate = parse_with_file(
        r#"
        fn untracked_raw_load(ptr: i64) -> u8
            eff { mem }
        {
            ret mem.load_u8(ptr, 0)
        }

        fn tracked_alloc_load() -> u8
            eff { mem }
        {
            let b = mem.alloc(16)
            let v: u8 = mem.load_u8(b, 0)
            mem.free(b, 16)
            ret v
        }

        fn freed_then_load(cond: i64) -> u8
            eff { mem }
        {
            let b = mem.alloc(16)
            if cond > 0 {
                mem.free(b, 16)
            }
            ret mem.load_u8(b, 0)
        }
        "#,
        1,
        "mem_only_crate",
    );
    prog.functions.extend(mem_crate.functions);

    let mut budgets = BTreeMap::new();
    budgets.insert("pure_crate".to_string(), BTreeSet::new());
    let mut mem_allowed = BTreeSet::new();
    mem_allowed.insert("mem".to_string());
    budgets.insert("mem_only_crate".to_string(), mem_allowed);

    let audit = audit_program_effects(&prog, &budgets);
    assert!(!audit.is_clean());

    let pure_viol_fns: BTreeSet<(&str, &str)> = audit.crates["pure_crate"]
        .violations
        .iter()
        .map(|v| (v.fn_name.as_str(), v.effect.as_str()))
        .collect();
    assert!(pure_viol_fns.contains(&("sneak_print_i64", "io")));
    assert!(pure_viol_fns.contains(&("sneak_io_write", "io")));
    assert!(pure_viol_fns.contains(&("sneak_slice_index_assign", "mem")));
    assert!(pure_viol_fns.contains(&("sneak_let_match_io", "io")));

    let mem_viol_fns: BTreeSet<(&str, &str)> = audit.crates["mem_only_crate"]
        .violations
        .iter()
        .map(|v| (v.fn_name.as_str(), v.effect.as_str()))
        .collect();
    assert!(mem_viol_fns.contains(&("untracked_raw_load", "raw_mem")));
    assert!(mem_viol_fns.contains(&("freed_then_load", "raw_mem")));
    assert!(
        !audit.crates["mem_only_crate"]
            .violations
            .iter()
            .any(|v| v.fn_name == "tracked_alloc_load"),
        "tracked_alloc_load should stay clean under mem-only budget"
    );
}

// =========================================================================
// 10. Neon #4: Skip External Dep Empty-Body Stubs in `verify_program_with_crate_cache`
// =========================================================================
#[test]
fn file_and_crate_selection_preserve_foreign_drop_instances() {
    let mut program = parse_with_file(
        "struct Boxed { n: i64 } drop Boxed(self) {} fn inst() -> i64 { ret 1 }",
        0,
        "dep",
    );
    program.drops[0].crate_name = "dep".into();
    program.drops[0].mono_origin = Some("Boxed".into());
    program.functions[0].mono_origin = Some("inst".into());
    let dir = unique_tmp_dir("foreign_drop_instance");
    let policy = CrateCapPolicy::for_crate("app", BTreeSet::new());
    let mut file = ProofCache::load(&dir.to_string_lossy());
    let all = Verifier::new(&program)
        .with_cap_policy(policy.clone())
        .verify_program(&mut file, false);
    assert!(all.diagnostics.is_empty(), "{:?}", all.diagnostics);
    assert_eq!(all.total_functions, 1);
    assert!(all.proof_hashes.contains_key("dep::inst"));
    let cache = CrateProofCache::new(&dir, "app");
    let verify = || {
        let mut v = Verifier::new(&program).with_cap_policy(policy.clone());
        let report = v.verify_program_with_crate_cache(&cache, true);
        assert_eq!(v.hir_fallbacks(), 0);
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        assert_eq!(report.total_functions, 2);
        let mut plain = program.clone();
        plain.drops[0].mono_origin = None;
        let regular = Verifier::new(&plain)
            .with_cap_policy(policy.clone())
            .verify_program_with_crate_cache(&CrateProofCache::new(&dir, "dep"), false);
        assert!(regular.diagnostics.is_empty(), "{:?}", regular.diagnostics);
        assert_ne!(
            report.proof_hashes["dep::drop$dep$Boxed"],
            regular.proof_hashes["dep::drop$dep$Boxed"]
        );
        assert_eq!(
            report.proof_hashes["dep::inst"],
            all.proof_hashes["dep::inst"]
        );
        report
    };
    let cold = verify();
    let warm = verify();
    assert_eq!((cold.cached_hits, warm.cached_hits), (0, 2));
    assert_eq!(cold.proof_hashes, warm.proof_hashes);
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn modular_selection_keeps_local_templates_and_their_cache_keys() {
    let mut program = parse_with_file(
        "pub fn local<T: Copy>(x: T) -> i64 ens ret == 1 { ret 1 }
         pub fn foreign<T: Copy>(x: T) -> i64 ens ret == 2 { ret 1 }
         fn concrete() -> i64 { ret 0 }",
        0,
        "app",
    );
    program.functions[1].crate_name = "dep".into();
    let dir = unique_tmp_dir("modular_selection");
    let cache = CrateProofCache::new(&dir, "app");
    let verify = || {
        let (names, report) =
            Verifier::new(&program).verify_modular_generics_with_crate_cache(&cache, true);
        assert_eq!(names, ["local"]);
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        assert_eq!(report.total_functions, 1);
        assert_eq!(report.proof_hashes.len(), 1);
        assert!(report.proof_hashes.contains_key("app::local"));
        report
    };
    let cold = verify();
    let warm = verify();
    assert!(cold.proven_obligations > 0);
    assert_eq!((cold.cached_hits, warm.cached_hits), (0, 1));
    assert_eq!(cold.proof_hashes, warm.proof_hashes);
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn test_neon4_crate_cache_skips_external_dep_stubs_with_100pct_hit() {
    let dir = unique_tmp_dir("neon4_ext_stubs");

    let mut dep_prog = parse_with_file(
        r#"
        pub fn dep_positive(x: i64) -> i64
            req x >= 0 && x <= 100
            ens ret > 0
        {
            ret x + 1
        }
        "#,
        0,
        "dep_core",
    );
    // Simulate imported empty-body stub from upstream crate `dep_core`!
    dep_prog.functions[0].body.clear();

    let mut app_prog = parse_with_file(
        r#"
        pub fn app_main(x: i64) -> i64
            req x >= 0 && x <= 100
        {
            let d = dep_core::dep_positive(x)
            ret 100 / d
        }
        "#,
        1,
        "app_bin",
    );
    app_prog.functions.insert(0, dep_prog.functions.remove(0));

    let app_cache = CrateProofCache::new(&dir, "app_bin");

    // Pass 1: verifies ONLY `app_bin::app_main`, skips `dep_core::dep_positive` stub!
    let r1 = Verifier::new_for_target(&app_prog, "linux-x64")
        .verify_program_with_crate_cache(&app_cache, true);
    assert!(
        r1.diagnostics.is_empty(),
        "unexpected diags: {:?}",
        r1.diagnostics
    );
    assert_eq!(r1.total_functions, 1);
    assert_eq!(r1.cached_hits, 0);
    assert!(!r1.proof_hashes.contains_key("dep_core::dep_positive"));

    // Pass 2: 100% cache hit (1/1)!
    let r2 = Verifier::new_for_target(&app_prog, "linux-x64")
        .verify_program_with_crate_cache(&app_cache, true);
    assert!(r2.diagnostics.is_empty());
    assert_eq!(r2.total_functions, 1);
    assert_eq!(r2.cached_hits, 1);

    let _ = fs::remove_dir_all(&dir);
}

// =========================================================================
// 11. `StmtKind::LetMatch` Sound Verification + `for i in 0..=5 inv acc == i`
// =========================================================================
#[test]
fn test_let_match_refined_struct_diverging_and_inclusive_for() {
    let ok = verify_src_raw(
        r#"
        enum Code { Ok = 200, NotFound = 404 }
        struct Pair { a: i64, b: bool }

        fn let_match_ok(c: Code, k: i64) -> i64 {
            let x: i64 { v > 0 } = match c {
                Code::Ok => 1,
                Code::NotFound => {
                    let tmp: i64 = 2
                    tmp + 1
                },
            }
            let p: Pair = match k {
                0 => Pair { a: 4, b: true },
                1 => { ret 100 / x },
                _ => Pair { a: 5, b: false },
            }
            ret (100 / x) + (100 / p.a)
        }

        fn inclusive_for_ok() -> i64
            ens ret == 6
        {
            let acc: i64 = 0
            for i in 0..=5 inv acc == i {
                acc = acc + 1
            }
            ret acc
        }
        "#,
    );
    assert!(
        ok.diagnostics.is_empty(),
        "unexpected diags: {:?}",
        ok.diagnostics
    );

    let bad = verify_src(
        r#"
        enum Code { Ok = 200, NotFound = 404 }

        fn bad_let_match_refinement(k: i64) -> i64 {
            let x: i64 { v > 0 } = match k {
                0 => 0,
                _ => 1,
            }
            ret x
        }

        fn bad_let_match_non_exhaustive(c: Code) -> i64 {
            let x: i64 = match c {
                Code::Ok => 1,
            }
            ret x
        }

        fn bad_let_match_view_merge(k: i64, m: Slice<u8>, view ro: Slice<u8>) -> i64
            req m.len >= 4 && ro.len >= 4
            eff { mem }
        {
            let s: Slice<u8> = match k {
                0 => m,
                _ => ro,
            }
            slice.store_u8(s, 0, 1)
            ret 0
        }

        fn bad_let_match_uaf(k: i64) -> u8
            eff { mem }
        {
            let b = mem.alloc(64)
            let s = slice.from_buf(b, 0, 16)
            let x: i64 = match k {
                0 => {
                    mem.free(b, 64)
                    1
                },
                _ => 2,
            }
            ret slice.load_u8(s, 0)
        }
        "#,
    );
    assert!(diag_codes_for(&bad, "bad_let_match_refinement").contains(&"E_REFINEMENT_FAIL"));
    assert!(
        diag_codes_for(&bad, "bad_let_match_non_exhaustive").contains(&"E_NON_EXHAUSTIVE_MATCH")
    );
    assert!(diag_codes_for(&bad, "bad_let_match_view_merge").contains(&"E_VIEW_MUTATE"));
    assert!(diag_codes_for(&bad, "bad_let_match_uaf").contains(&"E_USE_AFTER_FREE"));
}

// =========================================================================
// 12. Opus #3: Struct Return `ens ret.<field>` Binding + Nested Alias/Havoc
// =========================================================================
#[test]
fn test_opus3_struct_return_ens_propagation_and_nested_alias_havoc() {
    let ok = verify_src(
        r#"
        struct Rect { w: i64, h: i64 }

        fn make_rect(a: i64, b: i64) -> Rect
            req a > 0 && b > 0 && a <= 1000 && b <= 1000
            ens ret.w > 0 && ret.h > 0 && ret.w == a && ret.h == b
        {
            ret Rect { w: a, h: b }
        }

        fn use_rect_without_clamping(a: i64, b: i64) -> i64
            req a > 0 && b > 0 && a <= 1000 && b <= 1000
        {
            let r = make_rect(a, b)
            let q1 = 100 / r.w
            let q2 = 100 / r.h
            r = make_rect(b, a)
            let q3 = 100 / r.w
            let q4 = 100 / make_rect(a, b).h
            ret q1 + q2 + q3 + q4
        }
        "#,
    );
    assert!(
        ok.diagnostics.is_empty(),
        "unexpected diags: {:?}",
        ok.diagnostics
    );

    let bad = verify_src(
        r#"
        struct Inner { val: i64 }
        struct Outer { b: Inner }

        fn clobber_inner(inout x: Inner) -> i64 {
            x.val = 0
            ret 0
        }

        fn mut_two_inner(inout x: Inner, inout y: Inner) -> i64 {
            x.val = 1
            y.val = 2
            ret 0
        }

        fn mut_outer_and_inner(inout o: Outer, inout i: Inner) -> i64 {
            o.b.val = 1
            i.val = 2
            ret 0
        }

        fn attack_nested_alias_same() -> i64 {
            let a = Outer { b: Inner { val: 5 } }
            ret mut_two_inner(a.b, a.b)
        }

        fn attack_nested_alias_parent_child() -> i64 {
            let a = Outer { b: Inner { val: 5 } }
            ret mut_outer_and_inner(a, a.b)
        }

        fn attack_nested_while_havoc(n: i64) -> i64
            req n >= 0 && n <= 5
        {
            let a = Outer { b: Inner { val: 5 } }
            let i: i64 = 0
            while i < n
                inv i >= 0 && i <= n
                dec n - i
            {
                clobber_inner(a.b)
                i = i + 1
            }
            ret 100 / a.b.val
        }
        "#,
    );
    assert!(diag_codes_for(&bad, "attack_nested_alias_same").contains(&"E_ALIAS_CONFLICT"));
    assert!(diag_codes_for(&bad, "attack_nested_alias_parent_child").contains(&"E_ALIAS_CONFLICT"));
    assert!(diag_codes_for(&bad, "attack_nested_while_havoc").contains(&"E_DIV_BY_ZERO"));
}

#[test]
fn external_memory_effects_follow_buffer_origins_across_calls() {
    let mut prog = parse(
        r#"
        pub fn external_sink(p: i64) -> i64 eff { mem } { ret 0; }
        fn relay(x: i64) -> i64 eff { mem } { ret external_sink(x); }
        fn scalar(n: i64) -> i64 eff { mem } {
            let a = external_sink(n);
            let b = relay(n);
            ret n;
        }
        fn buffer() -> i64 eff { mem, raw_mem } {
            let b = mem.alloc(8);
            let a = relay(b);
            ret mem.load_i64(b, 0);
        }
        "#,
    );
    for f in &mut prog.functions {
        if f.name == "external_sink" {
            f.crate_name = "dep".into();
            f.body.clear();
        } else {
            f.crate_name = "app".into();
        }
    }
    let report = Verifier::new(&prog).verify_uncached();
    assert!(
        diag_codes_for(&report, "scalar").is_empty(),
        "{:?}",
        report.diagnostics
    );
    assert!(
        diag_codes_for(&report, "buffer").contains(&"E_USE_AFTER_FREE"),
        "{:?}",
        report.diagnostics
    );
}

#[test]
fn test_mythos_r2_external_empty_stubs_fail_closed() {
    let mut prog = parse(
        r#"
        struct Holder { s: Slice<u8> }

        pub fn ext_ro_slice() -> Slice<u8>
            ens ret.len >= 4
        {
            ret slice.from_str("abcd")
        }

        pub fn ext_ro_holder() -> Holder {
            ret Holder { s: slice.from_str("abcd") }
        }

        pub fn ext_free_buf(b: i64) -> i64
            eff { mem }
        {
            ret 0
        }

        fn attack_ext_ro_slice_write() -> i64
            eff { mem }
        {
            let s = ext_ro_slice()
            slice.store_u8(s, 0, 1)
            ret 0
        }

        fn attack_ext_ro_holder_write() -> i64
            eff { mem }
        {
            let h = ext_ro_holder()
            if h.s.len >= 4 {
                slice.store_u8(h.s, 0, 1)
            }
            ret 0
        }

        fn attack_ext_stub_uaf() -> u8
            eff { mem }
        {
            let b = mem.alloc(64)
            let s = slice.from_buf(b, 0, 16)
            let _ = ext_free_buf(b)
            ret slice.load_u8(s, 0)
        }
        "#,
    );

    // Simulate word-pkg modular verification stubs: external crate functions have cleared bodies.
    for f in &mut prog.functions {
        if f.name.starts_with("ext_") {
            f.crate_name = "dep_crate".to_string();
            f.body.clear();
        } else {
            f.crate_name = "app_crate".to_string();
        }
    }

    let mut cache = ProofCache::load("/tmp/word_verify_mythos_r2_unused.db");
    let report = Verifier::new(&prog).verify_program(&mut cache, false);
    assert!(
        diag_codes_for(&report, "attack_ext_ro_slice_write").contains(&"E_VIEW_MUTATE"),
        "expected E_VIEW_MUTATE for external empty stub Slice return, got {:?}",
        report.diagnostics
    );
    assert!(
        diag_codes_for(&report, "attack_ext_ro_holder_write").contains(&"E_VIEW_MUTATE"),
        "expected E_VIEW_MUTATE for external empty stub Struct Slice field, got {:?}",
        report.diagnostics
    );
    assert!(
        diag_codes_for(&report, "attack_ext_stub_uaf").contains(&"E_USE_AFTER_FREE"),
        "expected E_USE_AFTER_FREE for external eff{{mem}} stub buf param, got {:?}",
        report.diagnostics
    );
}

#[test]
fn test_v21_dx1_exact_euclidean_div_mod_and_binary_search_1shot() {
    let report = verify_src(
        r#"
        fn binary_search(view arr: Slice<i64>, target: i64) -> i64 {
            let lo: i64 = 0
            let hi: i64 = arr.len
            while lo < hi
                inv 0 <= lo && lo <= hi && hi <= arr.len
                dec hi - lo
            {
                let mid: i64 = lo + (hi - lo) / 2
                let val: i64 = slice.load_i64(arr, mid)
                if val == target {
                    ret mid
                } else {
                    if val < target {
                        lo = mid + 1
                    } else {
                        hi = mid
                    }
                }
            }
            ret -1
        }

        fn div_neg(x: i64) -> i64
            req x >= -10 && x <= 0
            ens ret >= -5 && ret <= 0
        {
            ret x / 2
        }

        fn div_mixed(x: i64) -> i64
            req x >= -10 && x <= 10
            ens ret >= -5 && ret <= 5
        {
            ret x / 2
        }

        fn mod_pos_const(x: i64) -> i64
            req x >= 0
            ens ret >= 0 && ret < 8
        {
            ret x % 8
        }
        "#,
    );
    assert!(
        report.diagnostics.is_empty(),
        "DX #1 binary_search and exact div/mod should verify in 1 shot, got: {:?}",
        report.diagnostics
    );
    assert!(report.eliminated_bounds_checks >= 1);
    assert!(report.eliminated_div_checks >= 4);
}

#[test]
fn test_v21_dx3_line_agnostic_linear_consumed_merge() {
    let ok = verify_src(
        r#"
        resource Conn [Open, Closed]
        enum Mode { Fast, Safe }

        fn close_conn(own c: Conn@Open) -> i64 {
            consume c
            ret 0
        }

        fn consume_in_if(flag: bool) -> i64 {
            let own c: Conn@Open = new Conn@Open
            if flag {
                let _ = close_conn(c)
            } else {
                let a: i64 = 1
                let b: i64 = a + 2
                let _ = close_conn(c)
            }
            ret 0
        }

        fn consume_in_match(m: Mode) -> i64 {
            let own c: Conn@Open = new Conn@Open
            match m {
                Mode::Fast => {
                    consume c
                }
                Mode::Safe => {
                    let x: i64 = 42
                    consume c
                }
            }
            ret 0
        }

        fn consume_in_let_match(m: Mode) -> i64 {
            let own c: Conn@Open = new Conn@Open
            let r: i64 = match m {
                Mode::Fast => {
                    consume c
                    1
                }
                Mode::Safe => {
                    let pad: i64 = 7
                    consume c
                    pad
                }
            }
            ret r
        }
        "#,
    );
    assert!(
        ok.diagnostics.is_empty(),
        "DX #3 line-agnostic Consumed merge should succeed, got: {:?}",
        ok.diagnostics
    );

    let bad = verify_src(
        r#"
        resource Conn [Open]
        enum Mode { Fast, Safe }

        fn diverge_match(m: Mode) -> i64 {
            let own c: Conn@Open = new Conn@Open
            match m {
                Mode::Fast => { consume c }
                Mode::Safe => { let x: i64 = 1 }
            }
            ret 0
        }
        "#,
    );
    assert!(
        diag_codes_for(&bad, "diverge_match").contains(&"E_LINEAR_BRANCH_DIVERGE"),
        "consuming in only one arm must still emit E_LINEAR_BRANCH_DIVERGE, got: {:?}",
        bad.diagnostics
    );
}

#[test]
fn test_v21_dx4_nonlinear_mul_interval_propagation() {
    let ok = verify_src(
        r#"
        struct Bucket {
            tokens: i64,
            refill_rate: i64,
            last_ts: i64,
        }

        fn refill_direct(b: Bucket, elapsed_sec: i64) -> i64
            req elapsed_sec >= 0 && elapsed_sec <= 3600
            req b.refill_rate >= 0 && b.refill_rate <= 10000
            req b.tokens >= 0 && b.tokens <= 1000000
            ens ret >= 0 && ret <= 37000000
        {
            let added: i64 = elapsed_sec * b.refill_rate
            let total: i64 = b.tokens + added
            ret total
        }

        fn refill_from_ns(b: Bucket, now: i64) -> i64
            req now >= b.last_ts && now - b.last_ts <= 3600000000000
            req b.refill_rate >= 0 && b.refill_rate <= 10000
            req b.tokens >= 0 && b.tokens <= 1000000
            ens ret >= 0 && ret <= 37000000
        {
            let elapsed_sec: i64 = (now - b.last_ts) / 1000000000
            let added: i64 = elapsed_sec * b.refill_rate
            ret b.tokens + added
        }

        fn signed_product(a: i64, b: i64) -> i64
            req a >= -10 && a <= 10
            req b >= -20 && b <= 20
            ens ret >= -200 && ret <= 200
        {
            let p: i64 = a * b
            ret p
        }
        "#,
    );
    assert!(
        ok.diagnostics.is_empty(),
        "DX #4 nonlinear mul interval propagation should verify in 1 shot, got: {:?}",
        ok.diagnostics
    );

    let bad = verify_src(
        r#"
        fn unbounded_mul_add(a: i64, b: i64, base: i64) -> i64
            req base >= 1000
        {
            let prod: i64 = a * b
            ret base + prod
        }
        "#,
    );
    assert!(
        diag_codes_for(&bad, "unbounded_mul_add").contains(&"E_INT_OVERFLOW"),
        "unbounded a*b + base must still report E_INT_OVERFLOW, got: {:?}",
        bad.diagnostics
    );
}

#[test]
fn test_v21_payload_tagged_unions_and_anti_laundering() {
    let ok = verify_src(
        r#"
        struct Meta { code: i64, data: Slice<u8> }
        enum Event {
            Delta(Slice<u8>),
            Byte(u8),
            Count(i64),
            Packet(Meta),
            Done,
        }

        fn handle_valid(x: i64) -> i64
            req x >= 0 && x <= 200
            eff { mem }
        {
            let buf: i64 = mem.alloc(16)
            let s: Slice<u8> = slice.from_buf(buf, 0, 16)
            let ev1: Event = Event::Delta(s)
            match ev1 {
                Event::Delta(mut_s) => {
                    if mut_s.len > 0 {
                        slice.store_u8(mut_s, 0, 65)
                    }
                }
                Event::Byte(b) => {
                    let y: i64 = b
                }
                Event::Count(n) => {
                    let _ = n
                }
                Event::Packet(m) => {
                    let _ = m.code
                }
                Event::Done => {}
            }
            let ev2: Event = Event::Byte(x)
            let out: i64 = match ev2 {
                Event::Byte(b) => { b }
                Event::Count(n) => { n }
                Event::Delta(d) => { d.len }
                Event::Packet(m) => { m.code }
                Event::Done => { 0 }
            }
            mem.free(buf, 16)
            ret out
        }
        "#,
    );
    assert!(
        ok.diagnostics.is_empty(),
        "valid payload tagged union usage should verify cleanly, got: {:?}",
        ok.diagnostics
    );

    let bad = verify_src(
        r#"
        struct Meta { data: Slice<u8> }
        enum Event {
            Delta(Slice<u8>),
            Byte(u8),
            Packet(Meta),
            Done,
        }

        fn bad_non_exhaustive(ev: Event) -> i64 {
            match ev {
                Event::Delta(s) => { ret s.len }
                Event::Done => { ret 0 }
            }
            ret 0
        }

        fn bad_payload_type() -> Event {
            ret Event::Delta(123)
        }

        fn bad_missing_payload() -> Event {
            ret Event::Delta
        }

        fn bad_unit_with_payload() -> Event {
            ret Event::Done(42)
        }

        fn bad_bind_unit(ev: Event) -> i64 {
            match ev {
                Event::Done(x) => { ret x }
                _ => { ret 0 }
            }
            ret 0
        }

        fn bad_u8_narrow() -> Event {
            ret Event::Byte(300)
        }

        fn make_ro_event() -> Event {
            ret Event::Delta(slice.from_str("immutable"))
        }

        fn launder_param(ev: Event) -> i64
            eff { mem }
        {
            match ev {
                Event::Delta(s) => {
                    if s.len > 0 { slice.store_u8(s, 0, 65) }
                }
                _ => {}
            }
            ret 0
        }

        fn attack_direct_ro_enum() -> i64
            eff { mem }
        {
            let ev: Event = Event::Delta(slice.from_str("ro"))
            match ev {
                Event::Delta(s) => {
                    if s.len > 0 { slice.store_u8(s, 0, 65) }
                }
                _ => {}
            }
            ret 0
        }

        fn attack_str_lit_ro_enum() -> i64
            eff { mem }
        {
            let ev: Event = Event::Delta("ro")
            match ev {
                Event::Delta(s) => {
                    if s.len > 0 { slice.store_u8(s, 0, 65) }
                }
                _ => {}
            }
            ret 0
        }

        fn attack_fn_return_ro_enum() -> i64
            eff { mem }
        {
            let ev: Event = make_ro_event()
            match ev {
                Event::Delta(s) => {
                    if s.len > 0 { slice.store_u8(s, 0, 65) }
                }
                _ => {}
            }
            ret 0
        }

        fn attack_pass_ro_enum_to_mut_param() -> i64
            eff { mem }
        {
            let ev: Event = Event::Delta(slice.from_str("ro"))
            ret launder_param(ev)
        }

        fn attack_view_enum_param(view ev: Event) -> i64
            eff { mem }
        {
            match ev {
                Event::Delta(s) => {
                    if s.len > 0 { slice.store_u8(s, 0, 65) }
                }
                _ => {}
            }
            ret 0
        }

        fn attack_struct_ro_in_enum() -> i64
            eff { mem }
        {
            let m: Meta = Meta { data: slice.from_str("ro") }
            let ev: Event = Event::Packet(m)
            match ev {
                Event::Packet(p) => {
                    if p.data.len > 0 { slice.store_u8(p.data, 0, 65) }
                }
                _ => {}
            }
            ret 0
        }

        fn attack_uaf_via_enum() -> u8
            eff { mem }
        {
            let b: i64 = mem.alloc(16)
            let s: Slice<u8> = slice.from_buf(b, 0, 16)
            let ev: Event = Event::Delta(s)
            mem.free(b, 16)
            match ev {
                Event::Delta(s2) => {
                    if s2.len > 0 { ret slice.load_u8(s2, 0) }
                }
                _ => {}
            }
            ret 0
        }
        "#,
    );
    assert!(diag_codes_for(&bad, "bad_non_exhaustive").contains(&"E_NON_EXHAUSTIVE_MATCH"));
    assert!(diag_codes_for(&bad, "bad_payload_type").contains(&"E_TYPE_MISMATCH"));
    assert!(diag_codes_for(&bad, "bad_missing_payload").contains(&"E_TYPE_MISMATCH"));
    assert!(diag_codes_for(&bad, "bad_unit_with_payload").contains(&"E_TYPE_MISMATCH"));
    assert!(diag_codes_for(&bad, "bad_bind_unit").contains(&"E_TYPE_MISMATCH"));
    assert!(diag_codes_for(&bad, "bad_u8_narrow").contains(&"E_INT_OVERFLOW"));
    assert!(diag_codes_for(&bad, "attack_direct_ro_enum").contains(&"E_VIEW_MUTATE"));
    assert!(diag_codes_for(&bad, "attack_str_lit_ro_enum").contains(&"E_VIEW_MUTATE"));
    assert!(diag_codes_for(&bad, "attack_fn_return_ro_enum").contains(&"E_VIEW_MUTATE"));
    assert!(diag_codes_for(&bad, "attack_pass_ro_enum_to_mut_param").contains(&"E_VIEW_MUTATE"));
    assert!(diag_codes_for(&bad, "attack_view_enum_param").contains(&"E_VIEW_MUTATE"));
    assert!(diag_codes_for(&bad, "attack_struct_ro_in_enum").contains(&"E_VIEW_MUTATE"));
    assert!(diag_codes_for(&bad, "attack_uaf_via_enum").contains(&"E_USE_AFTER_FREE"));

    // Opaque external stub returning a payload enum must ALSO fail closed (E_VIEW_MUTATE)!
    let mut ext_prog = parse(
        &r#"
        enum Event {
            Delta(Slice<u8>),
            Done,
        }
        pub fn ext_next_event() -> Event {
            ret Event::Done
        }
        fn attack_ext_enum_write() -> i64
            eff { mem }
        {
            let ev: Event = ext_next_event()
            match ev {
                Event::Delta(s) => {
                    if s.len > 0 { slice.store_u8(s, 0, 1) }
                }
                Event::Done => {}
            }
            ret 0
        }
        "#
        .replace("slice.", "slice::"),
    );
    for f in &mut ext_prog.functions {
        normalize_slice_stmts(&mut f.body);
        if f.name == "ext_next_event" {
            f.crate_name = "dep_crate".to_string();
            f.body.clear();
        } else {
            f.crate_name = "app_crate".to_string();
        }
    }
    let mut cache = ProofCache::load("/tmp/word_verify_v21_ext_enum_unused.db");
    let ext_report = Verifier::new(&ext_prog).verify_program(&mut cache, false);
    assert!(
        diag_codes_for(&ext_report, "attack_ext_enum_write").contains(&"E_VIEW_MUTATE"),
        "opaque external stub returning payload enum must mark extracted slice as view, got {:?}",
        ext_report.diagnostics
    );
}

#[test]
fn test_v21_posix_fs_net_os_exec_sh_verification_and_audit() {
    let valid_src = r#"
        fn fs_roundtrip(out: Slice<u8>) -> i64
            req out.len == 64
            eff { fs, mem }
            ens ret >= -4095 && ret <= 64
        {
            let res: FileResult = fs.open(slice.from_str("/tmp/test.txt"), 0, 420)
            let n: i64 = match res {
                FileResult::Ok(f) => {
                    let w: i64 = fs.write(f, slice.from_str("hello"))
                    let r: i64 = fs.read(f, out)
                    let _ = fs.close(f)
                    r
                },
                FileResult::Err(_) => -1
            }
            ret n
        }

        fn net_echo(port: i64, out: Slice<u8>) -> i64
            req port >= 1 && port <= 65535
            req out.len == 128
            eff { net, mem }
            ens ret >= -4095 && ret <= 128
        {
            let n: i64 = match net.tcp_listen(port) {
                TcpListenerResult::Ok(l) => {
                    let r: i64 = match net.tcp_accept(l) {
                        TcpStreamResult::Ok(c) => {
                            let got: i64 = net.recv(c, out)
                            let s: i64 = net.send(c, slice.from_str("ok"))
                            let _ = net.close(c)
                            got
                        },
                        TcpStreamResult::Err(_) => -1
                    }
                    let _ = net.close(l)
                    r
                },
                TcpListenerResult::Err(_) => -1
            }
            ret n
        }

        fn net_client(ip: i64, port: i64) -> i64
            req port >= 1 && port <= 65535
            eff { net }
            ens ret >= -4095
        {
            let rc: i64 = match net.tcp_connect(ip, port) {
                TcpStreamResult::Ok(s) => {
                    let n: i64 = net.send(s, "ping")
                    let _ = net.close(s)
                    n
                },
                TcpStreamResult::Err(_) => -1
            }
            ret rc
        }

        fn run_cmd(view cmd: Slice<u8>) -> i64
            req cmd.len <= 4096
            eff { os }
        {
            let rc: i64 = os.exec_sh(cmd)
            ret rc
        }
    "#;

    // Allowed on linux-x64, linux-arm64, android-arm64
    for target in ["linux-x64", "linux-arm64", "android-arm64"] {
        let rep = verify_src_target(valid_src, target);
        assert!(
            rep.diagnostics.is_empty(),
            "expected valid POSIX fs/net/os.exec_sh on {}, got: {:?}",
            target,
            rep.diagnostics
        );
    }

    // fs/net are hosted-only; os.exec_sh exists on Linux and macOS only
    for target in [
        "baremetal-x64",
        "wasm32",
        "macos-arm64",
        "ios-arm64",
        "windows-x64",
    ] {
        let rep = verify_src_target(valid_src, target);
        let rejected = |name: &str| diag_codes_for(&rep, name).contains(&"E_TARGET_UNSUPPORTED");
        let hosted = !matches!(target, "baremetal-x64" | "wasm32");
        assert_eq!(
            rejected("fs_roundtrip"),
            !hosted,
            "fs.* availability on {}",
            target
        );
        assert_eq!(
            rejected("net_echo"),
            !hosted,
            "net.* availability on {}",
            target
        );
        assert_eq!(
            rejected("run_cmd"),
            target != "macos-arm64",
            "os.exec_sh availability on {}",
            target
        );
    }

    // Adversarial POSIX misuse checks
    let bad = verify_src(
        r#"
        fn bad_fs_read_view(view ro: Slice<u8>) -> i64
            eff { fs, mem }
        {
            ret fs.read(3, ro)
        }

        fn bad_net_recv_view(view ro: Slice<u8>) -> i64
            eff { net, mem }
        {
            ret net.recv(3, ro)
        }

        fn bad_fs_read_missing_mem(out: Slice<u8>) -> i64
            eff { fs }
        {
            ret fs.read(3, out)
        }

        fn bad_net_recv_missing_mem(out: Slice<u8>) -> i64
            eff { net }
        {
            ret net.recv(3, out)
        }

        fn bad_fs_read_uaf() -> i64
            eff { fs, mem }
        {
            let b: i64 = mem.alloc(32)
            let s: Slice<u8> = slice.from_buf(b, 0, 32)
            mem.free(b, 32)
            ret fs.read(3, s)
        }

        fn bad_net_recv_uaf() -> i64
            eff { net, mem }
        {
            let b: i64 = mem.alloc(32)
            let s: Slice<u8> = slice.from_buf(b, 0, 32)
            mem.free(b, 32)
            ret net.recv(3, s)
        }

        fn bad_listen_port_neg() -> TcpListenerResult
            eff { net }
        {
            ret net.tcp_listen(-1)
        }

        fn bad_listen_port_high() -> TcpListenerResult
            eff { net }
        {
            ret net.tcp_listen(65536)
        }

        fn bad_connect_port_zero(ip: i64) -> TcpStreamResult
            eff { net }
        {
            ret net.tcp_connect(ip, 0)
        }

        fn bad_exec_sh_unbounded(view cmd: Slice<u8>) -> i64
            eff { os }
        {
            ret os.exec_sh(cmd)
        }
        "#,
    );
    assert!(diag_codes_for(&bad, "bad_fs_read_view").contains(&"E_VIEW_MUTATE"));
    assert!(diag_codes_for(&bad, "bad_net_recv_view").contains(&"E_VIEW_MUTATE"));
    assert!(diag_codes_for(&bad, "bad_fs_read_missing_mem").contains(&"E_EFFECT_DENIED"));
    assert!(diag_codes_for(&bad, "bad_net_recv_missing_mem").contains(&"E_EFFECT_DENIED"));
    assert!(diag_codes_for(&bad, "bad_fs_read_uaf").contains(&"E_USE_AFTER_FREE"));
    assert!(diag_codes_for(&bad, "bad_net_recv_uaf").contains(&"E_USE_AFTER_FREE"));
    assert!(diag_codes_for(&bad, "bad_listen_port_neg").contains(&"E_PORT_RANGE"));
    assert!(diag_codes_for(&bad, "bad_listen_port_high").contains(&"E_PORT_RANGE"));
    assert!(diag_codes_for(&bad, "bad_connect_port_zero").contains(&"E_PORT_RANGE"));
    assert!(diag_codes_for(&bad, "bad_exec_sh_unbounded").contains(&"E_SLICE_BOUNDS"));

    // Capability audit & fail-closed allowed_effects budgets (`cap.rs`)
    let mut prog = parse(&valid_src.replace("slice.", "slice::"));
    for f in &mut prog.functions {
        normalize_slice_stmts(&mut f.body);
        f.crate_name = "agent_crate".to_string();
    }
    let mut budgets = BTreeMap::new();
    let mut allowed = BTreeSet::new();
    allowed.insert("fs".to_string());
    budgets.insert("agent_crate".to_string(), allowed);

    let audit = audit_program_effects(&prog, &budgets);
    assert!(
        !audit.is_clean(),
        "audit must flag net, os, and mem violations"
    );
    let crate_audit = audit.crates.get("agent_crate").expect("agent_crate audit");
    assert!(crate_audit.direct_effects.contains("fs"));
    assert!(crate_audit.direct_effects.contains("net"));
    assert!(crate_audit.direct_effects.contains("os"));
    assert!(crate_audit.direct_effects.contains("mem"));
    let viol_effs: BTreeSet<&str> = audit.violations.iter().map(|v| v.effect.as_str()).collect();
    assert!(viol_effs.contains("net"));
    assert!(viol_effs.contains("os"));
    assert!(viol_effs.contains("mem"));
    assert!(!viol_effs.contains("fs"));

    // Verifier with CrateCapPolicy must also reject forbidden fs/net/os budgets fail-closed
    let mut cache = ProofCache::load("/tmp/word_verify_v21_cap_unused.db");
    let cap_rep = Verifier::new(&prog)
        .with_crate_budgets(budgets)
        .verify_program(&mut cache, false);
    assert!(diag_codes_for(&cap_rep, "fs_roundtrip").contains(&"E_CAP_BUDGET_EXCEEDED"));
    assert!(diag_codes_for(&cap_rep, "net_echo").contains(&"E_CAP_BUDGET_EXCEEDED"));
    assert!(diag_codes_for(&cap_rep, "run_cmd").contains(&"E_CAP_BUDGET_EXCEEDED"));
}

#[test]
fn test_bug_hunt_all_7_soundness_and_cap_fixes() {
    // 1. Mutable struct param .rodata / view laundering (direct + transitive + valid control)
    let r1 = verify_src(
        r#"
        struct BoxS { data: Slice<u8>, tag: i64 }

        fn poison(inout d: BoxS) -> i64 {
            d.data = slice.from_str("ro")
            ret 0
        }

        fn poison_wrap(inout d: BoxS) -> i64 {
            let _ = poison(d)
            ret 0
        }

        fn touch_tag(inout d: BoxS) -> i64 {
            d.tag = 1
            ret 0
        }

        fn attack_param_ro_direct() -> i64
            eff { mem }
        {
            let b = mem.alloc(8)
            let bx = BoxS { data: slice.from_buf(b, 0, 8), tag: 0 }
            let _ = poison(bx)
            if bx.data.len >= 1 {
                slice.store_u8(bx.data, 0, 65)
            }
            ret 0
        }

        fn attack_param_ro_transitive() -> i64
            eff { mem }
        {
            let b = mem.alloc(8)
            let bx = BoxS { data: slice.from_buf(b, 0, 8), tag: 0 }
            let _ = poison_wrap(bx)
            if bx.data.len >= 1 {
                slice.store_u8(bx.data, 0, 65)
            }
            ret 0
        }

        fn valid_mut_struct_helper() -> i64
            eff { mem }
        {
            let b = mem.alloc(8)
            let bx = BoxS { data: slice.from_buf(b, 0, 8), tag: 0 }
            let _ = touch_tag(bx)
            if bx.data.len >= 1 {
                slice.store_u8(bx.data, 0, 65)
            }
            mem.free(b, 8)
            ret 0
        }
        "#,
    );
    assert!(
        diag_codes_for(&r1, "attack_param_ro_direct").contains(&"E_VIEW_MUTATE"),
        "direct struct param .rodata laundering must fail with E_VIEW_MUTATE, got {:?}",
        diag_codes_for(&r1, "attack_param_ro_direct")
    );
    assert!(
        diag_codes_for(&r1, "attack_param_ro_transitive").contains(&"E_VIEW_MUTATE"),
        "transitive struct param .rodata laundering must fail with E_VIEW_MUTATE, got {:?}",
        diag_codes_for(&r1, "attack_param_ro_transitive")
    );
    assert!(
        diag_codes_for(&r1, "valid_mut_struct_helper").is_empty(),
        "valid mutable struct helper must still verify cleanly, got {:?}",
        diag_codes_for(&r1, "valid_mut_struct_helper")
    );

    // 2. Struct-in-Enum UAF bypass (both StructLit and Struct Var)
    let r2 = verify_src(
        r#"
        struct BoxS { data: Slice<u8> }
        enum Wrap { S(BoxS), Empty }

        fn attack_struct_in_enum_uaf_lit() -> u8
            eff { mem }
        {
            let b = mem.alloc(8)
            let w = Wrap::S(BoxS { data: slice.from_buf(b, 0, 8) })
            mem.free(b, 8)
            let out: u8 = 0
            match w {
                Wrap::S(s) => {
                    if s.data.len >= 1 {
                        out = slice.load_u8(s.data, 0)
                    }
                }
                Wrap::Empty => {}
            }
            ret out
        }

        fn attack_struct_in_enum_uaf_var() -> u8
            eff { mem }
        {
            let b = mem.alloc(8)
            let bx = BoxS { data: slice.from_buf(b, 0, 8) }
            let w = Wrap::S(bx)
            mem.free(b, 8)
            let out: u8 = 0
            match w {
                Wrap::S(s) => {
                    if s.data.len >= 1 {
                        out = slice.load_u8(s.data, 0)
                    }
                }
                Wrap::Empty => {}
            }
            ret out
        }
        "#,
    );
    assert!(
        diag_codes_for(&r2, "attack_struct_in_enum_uaf_lit").contains(&"E_USE_AFTER_FREE"),
        "struct-lit-in-enum UAF must fail with E_USE_AFTER_FREE, got {:?}",
        diag_codes_for(&r2, "attack_struct_in_enum_uaf_lit")
    );
    assert!(
        diag_codes_for(&r2, "attack_struct_in_enum_uaf_var").contains(&"E_USE_AFTER_FREE"),
        "struct-var-in-enum UAF must fail with E_USE_AFTER_FREE, got {:?}",
        diag_codes_for(&r2, "attack_struct_in_enum_uaf_var")
    );

    // 3. while / break view laundering & loop-local UAF escape
    let r3 = verify_src(
        r#"
        fn attack_while_2nd_iter_view() -> i64
            eff { mem }
        {
            let b = mem.alloc(8)
            let s = slice.from_buf(b, 0, 8)
            let i: i64 = 0
            while i < 2
                inv 0 <= i && i <= 2
                dec 2 - i
            {
                if s.len >= 1 {
                    slice.store_u8(s, 0, 65)
                }
                s = slice.from_str("ro")
                i = i + 1
            }
            ret 0
        }

        fn attack_while_break_view_escape(c: bool) -> i64
            eff { mem }
        {
            let b = mem.alloc(8)
            let s = slice.from_buf(b, 0, 8)
            let i: i64 = 0
            while i < 2
                inv 0 <= i && i <= 2
                dec 2 - i
            {
                if c {
                    s = slice.from_str("ro")
                    break
                }
                i = i + 1
            }
            if s.len >= 1 {
                slice.store_u8(s, 0, 65)
            }
            ret 0
        }

        fn attack_while_local_uaf_escape() -> i64
            eff { mem }
        {
            let b0 = mem.alloc(8)
            let s = slice.from_buf(b0, 0, 8)
            let i: i64 = 0
            while i < 2
                inv 0 <= i && i <= 2
                dec 2 - i
            {
                if s.len >= 1 {
                    let _ = slice.load_u8(s, 0)
                }
                let bl = mem.alloc(8)
                s = slice.from_buf(bl, 0, 8)
                mem.free(bl, 8)
                i = i + 1
            }
            ret 0
        }
        "#,
    );
    assert!(
        diag_codes_for(&r3, "attack_while_2nd_iter_view").contains(&"E_VIEW_MUTATE"),
        "while 2nd-iteration view laundering must fail with E_VIEW_MUTATE, got {:?}",
        diag_codes_for(&r3, "attack_while_2nd_iter_view")
    );
    assert!(
        diag_codes_for(&r3, "attack_while_break_view_escape").contains(&"E_VIEW_MUTATE"),
        "while break view escape must fail with E_VIEW_MUTATE, got {:?}",
        diag_codes_for(&r3, "attack_while_break_view_escape")
    );
    assert!(
        diag_codes_for(&r3, "attack_while_local_uaf_escape").contains(&"E_USE_AFTER_FREE"),
        "while loop-local UAF escape must fail with E_USE_AFTER_FREE, got {:?}",
        diag_codes_for(&r3, "attack_while_local_uaf_escape")
    );

    // 4. Linear resource leak (shadowing + assign overwrite) & double-consume via Assign
    let r4 = verify_src(
        r#"
        resource Doc [ Open, Closed ]

        fn attack_linear_shadow_leak() -> i64 {
            let own r: Doc@Open = new Doc@Open
            let own r: Doc@Open = new Doc@Open
            consume r
            ret 0
        }

        fn attack_linear_assign_leak() -> i64 {
            let own r: Doc@Open = new Doc@Open
            r = new Doc@Open
            consume r
            ret 0
        }

        fn attack_linear_assign_double_consume() -> i64 {
            let own r1: Doc@Open = new Doc@Open
            let own r2: Doc@Open = new Doc@Open
            consume r2
            r2 = r1
            consume r1
            consume r2
            ret 0
        }

        fn attack_linear_assign_use_after_consume() -> i64 {
            let own r1: Doc@Open = new Doc@Open
            let own r2: Doc@Open = new Doc@Open
            consume r1
            consume r2
            r2 = r1
            ret 0
        }
        "#,
    );
    assert!(
        diag_codes_for(&r4, "attack_linear_shadow_leak").contains(&"E_RESOURCE_LEAK"),
        "shadowing live linear resource must fail with E_RESOURCE_LEAK, got {:?}",
        diag_codes_for(&r4, "attack_linear_shadow_leak")
    );
    assert!(
        diag_codes_for(&r4, "attack_linear_assign_leak").contains(&"E_RESOURCE_LEAK"),
        "overwriting live linear resource via Assign must fail with E_RESOURCE_LEAK, got {:?}",
        diag_codes_for(&r4, "attack_linear_assign_leak")
    );
    assert!(
        diag_codes_for(&r4, "attack_linear_assign_double_consume").contains(&"E_DOUBLE_CONSUME"),
        "consuming linear resource after Assign move must fail with E_DOUBLE_CONSUME, got {:?}",
        diag_codes_for(&r4, "attack_linear_assign_double_consume")
    );
    assert!(
        diag_codes_for(&r4, "attack_linear_assign_use_after_consume")
            .contains(&"E_USE_AFTER_CONSUME"),
        "assigning already-consumed linear resource must fail with E_USE_AFTER_CONSUME, got {:?}",
        diag_codes_for(&r4, "attack_linear_assign_use_after_consume")
    );

    // 5. Nonlinear BinOp::Mul unbounded a * b must emit E_INT_OVERFLOW
    let r5 = verify_src(
        r#"
        fn attack_unbounded_mul(a: i64, b: i64) -> i64 {
            ret a * b
        }
        "#,
    );
    assert!(
        diag_codes_for(&r5, "attack_unbounded_mul").contains(&"E_INT_OVERFLOW"),
        "unbounded a * b must fail with E_INT_OVERFLOW, got {:?}",
        diag_codes_for(&r5, "attack_unbounded_mul")
    );

    // 6. match / LetMatch payload shadowing must NOT corrupt outer variable
    let r6 = verify_src(
        r#"
        enum Opt { Some(i64), None }

        fn valid_match_shadow_preserves_outer(e: Opt) -> i64
            ens ret == 42
        {
            let x: i64 = 42
            match e {
                Opt::Some(x) => {
                    let _ = x
                }
                Opt::None => {}
            }
            ret x
        }

        fn valid_letmatch_shadow_preserves_outer(e: Opt) -> i64
            ens ret == 42
        {
            let x: i64 = 42
            let _y: i64 = match e {
                Opt::Some(x) => { x }
                Opt::None => { 0 }
            }
            ret x
        }
        "#,
    );
    assert!(
        r6.diagnostics.is_empty(),
        "match / LetMatch payload shadowing must preserve outer variable `x == 42`, got {:?}",
        r6.diagnostics
    );

    // 7a. mem.store_u8 arity & u8 narrowing + 7c. StmtKind::Match joint Formula::Or correlation
    let r7 = verify_src(
        r#"
        enum Flag { A, B }

        fn attack_mem_store_u8_arity() -> i64
            eff { mem }
        {
            let b = mem.alloc(8)
            let _ = mem.store_u8(b, 0)
            ret 0
        }

        fn attack_mem_store_u8_narrowing(v: i64) -> i64
            eff { mem }
        {
            let b = mem.alloc(8)
            let _ = mem.store_u8(b, 0, v)
            ret 0
        }

        fn valid_match_joint_correlation(fl: Flag) -> i64
            ens ret == 0
        {
            let x: i64 = 0
            let y: i64 = 0
            match fl {
                Flag::A => {
                    x = 10
                    y = 10
                }
                Flag::B => {
                    x = 20
                    y = 20
                }
            }
            ret x - y
        }
        "#,
    );
    assert!(
        diag_codes_for(&r7, "attack_mem_store_u8_arity").contains(&"E_ARITY_MISMATCH"),
        "mem.store_u8 with 2 args must fail with E_ARITY_MISMATCH, got {:?}",
        diag_codes_for(&r7, "attack_mem_store_u8_arity")
    );
    assert!(
        diag_codes_for(&r7, "attack_mem_store_u8_narrowing").contains(&"E_INT_OVERFLOW"),
        "mem.store_u8 with unbounded i64 must fail with E_INT_OVERFLOW, got {:?}",
        diag_codes_for(&r7, "attack_mem_store_u8_narrowing")
    );
    assert!(
        diag_codes_for(&r7, "valid_match_joint_correlation").is_empty(),
        "StmtKind::Match joint Formula::Or must preserve x == y, got {:?}",
        diag_codes_for(&r7, "valid_match_joint_correlation")
    );

    // 7b. cap.rs: io/io.out symmetry, LetMatch diverging arm excluded from alloc intersection,
    // and struct field slice indexing detects `mem` effect
    let mut allowed_io_out = BTreeSet::new();
    allowed_io_out.insert("io.out".to_string());
    assert!(effect_permitted_by_budget(&allowed_io_out, "io"));

    let mut cap_prog = parse(
        r#"
        struct BoxS { data: Slice<u8> }
        enum Opt { Some(i64), None }

        fn write_untyped_field_slice(b: BoxS) -> i64 {
            let s = b.data
            if s.len >= 1 {
                s[0] = 1
            }
            ret 0
        }

        fn letmatch_diverging_alloc(e: Opt) -> u8
            eff { mem }
        {
            let buf: i64 = match e {
                Opt::Some(_) => { mem.alloc(8) }
                Opt::None => { ret 0 }
            }
            ret mem.load_u8(buf, 0)
        }
        "#,
    );
    for f in &mut cap_prog.functions {
        f.crate_name = "cap_test".to_string();
    }
    let mut budgets = BTreeMap::new();
    budgets.insert("cap_test".to_string(), BTreeSet::new());
    let audit = audit_program_effects(&cap_prog, &budgets);
    let field_effs = audit
        .fn_direct_effects
        .get("cap_test::write_untyped_field_slice")
        .expect("write_untyped_field_slice effects");
    assert!(
        field_effs.contains("mem"),
        "untyped `let s = b.data; s[0] = 1;` must detect `mem` effect, got {:?}",
        field_effs
    );
    let lm_effs = audit
        .fn_direct_effects
        .get("cap_test::letmatch_diverging_alloc")
        .expect("letmatch_diverging_alloc effects");
    assert!(
        lm_effs.contains("mem") && !lm_effs.contains("raw_mem"),
        "LetMatch with diverging Return arm must keep tracked alloc as `mem`, not `raw_mem`, got {:?}",
        lm_effs
    );
}

fn verify(src: &str) -> VerifyReport {
    let prog = parse(src);
    let mut v = Verifier::new(&prog);
    let mut cache = ProofCache::load("");
    v.verify_program(&mut cache, false)
}

#[test]
fn test_phase1_stack_escape_soundness() {
    // 1. Direct return of `slice.from_array` MUST be rejected
    let rep_direct = verify(
        r#"
        fn bad_direct() -> Slice<u8> {
            let a: [u8; 4] = [1, 2, 3, 4];
            let s: Slice<u8> = slice.from_array(a, 0, 4);
            ret s;
        }
        "#,
    );
    assert!(
        rep_direct
            .diagnostics
            .iter()
            .any(|d| d.code == "E_STACK_ESCAPE"),
        "direct return of stack slice must fail with E_STACK_ESCAPE, got: {:?}",
        rep_direct.diagnostics
    );

    // 2. Return via `slice.sub` MUST be rejected
    let rep_sub = verify(
        r#"
        fn bad_sub() -> Slice<u8> {
            let a: [u8; 8] = [0; 8];
            let s: Slice<u8> = slice.from_array(a, 0, 8);
            let t: Slice<u8> = slice.sub(s, 1, 5);
            ret t;
        }
        "#,
    );
    assert!(
        rep_sub
            .diagnostics
            .iter()
            .any(|d| d.code == "E_STACK_ESCAPE"),
        "subslice return of stack slice must fail with E_STACK_ESCAPE, got: {:?}",
        rep_sub.diagnostics
    );

    // 3. Return wrapped in Struct MUST be rejected
    let rep_struct = verify(
        r#"
        struct Holder { data: Slice<u8> }
        fn bad_struct() -> Holder {
            let a: [u8; 4] = [0; 4];
            let s: Slice<u8> = slice.from_array(a, 0, 4);
            ret Holder { data: s };
        }
        "#,
    );
    assert!(
        rep_struct
            .diagnostics
            .iter()
            .any(|d| d.code == "E_STACK_ESCAPE"),
        "struct return containing stack slice must fail with E_STACK_ESCAPE, got: {:?}",
        rep_struct.diagnostics
    );

    // 4. Return wrapped in Payload Enum MUST be rejected
    let rep_enum = verify(
        r#"
        enum Ev { Chunk(Slice<u8>), Done }
        fn bad_enum() -> Ev {
            let a: [u8; 4] = [0; 4];
            let s: Slice<u8> = slice.from_array(a, 0, 4);
            ret Ev::Chunk(s);
        }
        "#,
    );
    assert!(
        rep_enum
            .diagnostics
            .iter()
            .any(|d| d.code == "E_STACK_ESCAPE"),
        "enum payload return containing stack slice must fail with E_STACK_ESCAPE, got: {:?}",
        rep_enum.diagnostics
    );

    // 5. Return via identity helper function MUST be rejected
    let rep_id = verify(
        r#"
        fn id(s: Slice<u8>) -> Slice<u8> { ret s; }
        fn bad_through_call() -> Slice<u8> {
            let a: [u8; 4] = [0; 4];
            let s: Slice<u8> = slice.from_array(a, 0, 4);
            ret id(s);
        }
        "#,
    );
    assert!(
        rep_id
            .diagnostics
            .iter()
            .any(|d| d.code == "E_STACK_ESCAPE"),
        "return of stack slice routed through callee must fail with E_STACK_ESCAPE, got: {:?}",
        rep_id.diagnostics
    );

    // 6. Storing stack slice into caller parameter struct field MUST be rejected
    let rep_param = verify(
        r#"
        struct Holder { data: Slice<u8> }
        fn bad_param_escape(inout h: Holder) -> i64 {
            let a: [u8; 4] = [0; 4];
            let s: Slice<u8> = slice.from_array(a, 0, 4);
            h.data = s;
            ret 0;
        }
        "#,
    );
    assert!(
        rep_param
            .diagnostics
            .iter()
            .any(|d| d.code == "E_STACK_ESCAPE"),
        "storing stack slice into caller struct param must fail with E_STACK_ESCAPE, got: {:?}",
        rep_param.diagnostics
    );

    // 7. SAFE downward use of stack slice MUST pass cleanly
    let rep_ok = verify(
        r#"
        fn sum_first(view s: Slice<u8>) -> i64
            req s.len >= 1
        {
            ret slice.load_u8(s, 0);
        }
        fn good_downward() -> i64 {
            let a: [u8; 4] = [7, 8, 9, 10];
            let s: Slice<u8> = slice.from_array(a, 0, 4);
            ret sum_first(s);
        }
        "#,
    );
    assert!(
        rep_ok.diagnostics.is_empty(),
        "downward stack slice call must pass cleanly, got: {:?}",
        rep_ok.diagnostics
    );
}

#[test]
fn test_phase1_recursion_dec_and_diverge_effect() {
    // 1. Direct recursion without `dec` or `eff { diverge }` MUST be rejected
    let rep_missing = verify(
        r#"
        fn inf(n: i64) -> i64 {
            ret inf(n);
        }
        "#,
    );
    assert!(
        rep_missing
            .diagnostics
            .iter()
            .any(|d| d.code == "E_RECURSION_NON_TOTAL"),
        "direct recursion without dec must fail with E_RECURSION_NON_TOTAL, got: {:?}",
        rep_missing.diagnostics
    );

    // 2. Direct recursion with non-decreasing `dec` MUST be rejected
    let rep_nondec = verify(
        r#"
        fn bad_rec(n: i64) -> i64
            req n >= 0 && n <= 100
            dec n
        {
            if n == 0 { ret 0; }
            ret bad_rec(n);
        }
        "#,
    );
    assert!(
        rep_nondec
            .diagnostics
            .iter()
            .any(|d| d.code == "E_RECURSION_DEC_FAIL"),
        "non-decreasing recursive call must fail with E_RECURSION_DEC_FAIL, got: {:?}",
        rep_nondec.diagnostics
    );

    // 3. Direct recursion with valid `dec n` MUST pass
    let rep_ok_rec = verify(
        r#"
        fn countdown(n: i64) -> i64
            req n >= 0 && n <= 1000
            dec n
            ens ret == 0
        {
            if n == 0 { ret 0; }
            ret countdown(n - 1);
        }
        "#,
    );
    assert!(
        rep_ok_rec.diagnostics.is_empty(),
        "well-founded direct recursion must pass cleanly, got: {:?}",
        rep_ok_rec.diagnostics
    );

    // 4. Mutual recursion without `dec` MUST be rejected
    let rep_mut_missing = verify(
        r#"
        fn is_even(n: i64) -> bool
            req n >= 0 && n <= 100
        {
            if n == 0 { ret true; }
            ret is_odd(n - 1);
        }
        fn is_odd(n: i64) -> bool
            req n >= 0 && n <= 100
        {
            if n == 0 { ret false; }
            ret is_even(n - 1);
        }
        "#,
    );
    assert!(
        rep_mut_missing
            .diagnostics
            .iter()
            .any(|d| d.code == "E_RECURSION_NON_TOTAL"),
        "mutual recursion without dec must fail with E_RECURSION_NON_TOTAL, got: {:?}",
        rep_mut_missing.diagnostics
    );

    // 5. Mutual recursion WITH valid `dec n` MUST pass
    let rep_mut_ok = verify(
        r#"
        fn is_even(n: i64) -> bool
            req n >= 0 && n <= 100
            dec n
        {
            if n == 0 { ret true; }
            ret is_odd(n - 1);
        }
        fn is_odd(n: i64) -> bool
            req n >= 0 && n <= 100
            dec n
        {
            if n == 0 { ret false; }
            ret is_even(n - 1);
        }
        "#,
    );
    assert!(
        rep_mut_ok.diagnostics.is_empty(),
        "well-founded mutual recursion must pass cleanly, got: {:?}",
        rep_mut_ok.diagnostics
    );

    // 6. Explicit `eff { diverge }` allows non-terminating `while` and unbounded recursion
    let rep_div_ok = verify(
        r#"
        fn event_loop(flag: i64) -> i64
            eff { diverge }
        {
            while flag == 1 {
                ret 0;
            }
            ret event_loop(flag);
        }
        "#,
    );
    assert!(
        rep_div_ok.diagnostics.is_empty(),
        "explicit eff {{ diverge }} must permit non-terminating while & recursion, got: {:?}",
        rep_div_ok.diagnostics
    );

    // 7. Calling `eff { diverge }` function from pure function MUST fail with E_EFFECT_DENIED
    let rep_div_denied = verify(
        r#"
        fn loop_forever() -> i64
            eff { diverge }
        {
            while true { }
            ret 0;
        }
        fn pure_caller() -> i64 {
            ret loop_forever();
        }
        "#,
    );
    assert!(
        rep_div_denied
            .diagnostics
            .iter()
            .any(|d| d.code == "E_EFFECT_DENIED"),
        "calling eff {{ diverge }} from pure fn must fail with E_EFFECT_DENIED, got: {:?}",
        rep_div_denied.diagnostics
    );
}

#[test]
fn test_phase1_real_linear_os_handles() {
    // 1. Forging `new File@Open` MUST be rejected
    let rep_forge = verify(
        r#"
        fn bad_forge() -> i64
            eff { fs }
        {
            let f: File@Open = new File@Open;
            let _ = fs.close(f);
            ret 0;
        }
        "#,
    );
    assert!(
        rep_forge
            .diagnostics
            .iter()
            .any(|d| d.code == "E_HANDLE_FORGERY"),
        "forging built-in File@Open must fail with E_HANDLE_FORGERY, got: {:?}",
        rep_forge.diagnostics
    );

    // 2. Passing raw i64 to `fs.read` / `net.send` MUST fail with E_TYPE_MISMATCH
    let rep_raw_int = verify(
        r#"
        fn bad_raw_fd(out: Slice<u8>) -> i64
            eff { fs, mem }
        {
            ret fs.read(3, out);
        }
        "#,
    );
    assert!(
        rep_raw_int
            .diagnostics
            .iter()
            .any(|d| d.code == "E_TYPE_MISMATCH"),
        "raw i64 fd in fs.read must fail with E_TYPE_MISMATCH, got: {:?}",
        rep_raw_int.diagnostics
    );

    // 3. Discarding `fs.open(...)` or unconsumed `FileResult` MUST fail with E_RESOURCE_LEAK
    let rep_discard = verify(
        r#"
        fn bad_discard() -> i64
            eff { fs }
        {
            fs.open("/tmp/a", 0, 0);
            ret 0;
        }
        fn bad_unmatched() -> i64
            eff { fs }
        {
            let r: FileResult = fs.open("/tmp/a", 0, 0);
            ret 0;
        }
        "#,
    );
    assert!(diag_codes_for(&rep_discard, "bad_discard").contains(&"E_RESOURCE_LEAK"));
    assert!(diag_codes_for(&rep_discard, "bad_unmatched").contains(&"E_RESOURCE_LEAK"));

    // 4. Forgetting `fs.close(f)` or discarding `Ok(_)` or manual `consume f` MUST be rejected
    let rep_leaks = verify(
        r#"
        fn bad_forget_close() -> i64
            eff { fs }
        {
            match fs.open("/tmp/a", 0, 0) {
                FileResult::Ok(f) => {
                    let _ = fs.write(f, "hi");
                },
                FileResult::Err(_) => {}
            }
            ret 0;
        }
        fn bad_wildcard_ok() -> i64
            eff { fs }
        {
            match fs.open("/tmp/a", 0, 0) {
                FileResult::Ok(_) => {},
                FileResult::Err(_) => {}
            }
            ret 0;
        }
        fn bad_raw_consume() -> i64
            eff { fs }
        {
            match fs.open("/tmp/a", 0, 0) {
                FileResult::Ok(f) => {
                    consume f;
                },
                FileResult::Err(_) => {}
            }
            ret 0;
        }
        "#,
    );
    assert!(diag_codes_for(&rep_leaks, "bad_forget_close").contains(&"E_RESOURCE_LEAK"));
    assert!(diag_codes_for(&rep_leaks, "bad_wildcard_ok").contains(&"E_RESOURCE_LEAK"));
    assert!(diag_codes_for(&rep_leaks, "bad_raw_consume").contains(&"E_HANDLE_RAW_CONSUME"));

    // 5. Double-close and use-after-close MUST fail with E_USE_AFTER_CONSUME
    let rep_uac = verify(
        r#"
        fn bad_double_close() -> i64
            eff { fs }
        {
            match fs.open("/tmp/a", 0, 0) {
                FileResult::Ok(f) => {
                    let _ = fs.close(f);
                    let _ = fs.close(f);
                },
                FileResult::Err(_) => {}
            }
            ret 0;
        }
        fn bad_write_after_close() -> i64
            eff { fs }
        {
            match fs.open("/tmp/a", 0, 0) {
                FileResult::Ok(f) => {
                    let _ = fs.close(f);
                    let _ = fs.write(f, "boom");
                },
                FileResult::Err(_) => {}
            }
            ret 0;
        }
        fn bad_close_view(view f: File@Open) -> i64
            eff { fs }
        {
            ret fs.close(f);
        }
        "#,
    );
    assert!(diag_codes_for(&rep_uac, "bad_double_close").contains(&"E_USE_AFTER_CONSUME"));
    assert!(diag_codes_for(&rep_uac, "bad_write_after_close").contains(&"E_USE_AFTER_CONSUME"));
    assert!(diag_codes_for(&rep_uac, "bad_close_view").contains(&"E_VIEW_MOVE"));

    // 6. Clean full file & TCP handle lifecycle MUST pass with ZERO errors
    let rep_clean = verify(
        r#"
        fn write_borrowed(view f: File@Open) -> i64
            eff { fs }
        {
            ret fs.write(f, "hello");
        }
        fn good_handles(port: i64) -> i64
            req port >= 1024 && port <= 65535
            eff { fs, net, mem }
        {
            let fw: i64 = match fs.open("/tmp/ok.txt", 578, 420) {
                FileResult::Ok(f) => {
                    let n: i64 = write_borrowed(f);
                    let _ = fs.close(f);
                    n
                },
                FileResult::Err(e) => e
            };
            let net_rc: i64 = match net.tcp_listen(port) {
                TcpListenerResult::Ok(listener) => {
                    let got: i64 = match net.tcp_accept(listener) {
                        TcpStreamResult::Ok(stream) => {
                            let buf: [u8; 32] = [0; 32];
                            let sl: Slice<u8> = slice.from_array(buf, 0, 32);
                            let r: i64 = net.recv(stream, sl);
                            let _ = net.close(stream);
                            r
                        },
                        TcpStreamResult::Err(e) => e
                    };
                    let _ = net.close(listener);
                    got
                },
                TcpListenerResult::Err(e) => e
            };
            if fw >= 0 && net_rc >= 0 {
                ret 0;
            }
            ret 1;
        }
        "#,
    );
    assert!(
        rep_clean.diagnostics.is_empty(),
        "clean linear OS handle lifecycle must verify with 0 errors, got: {:?}",
        rep_clean.diagnostics
    );
}

mod incremental;

#[test]
fn pal_boundary_rejects_transitive_intrinsics_and_imports_even_with_effects() {
    for (declaration, call, effect) in [
        ("", "clock.now_ns()", "clock"),
        (r#"extern "C" fn read_host() -> i64;"#, "read_host()", "ffi"),
    ] {
        let src = format!(
            r#"{declaration}
fn helper() -> i64 eff {{ {effect} }} {{ ret {call}; }}
fn forward() -> i64 eff {{ {effect} }} {{ ret helper(); }}
pub extern "C" fn word_pal_v1_step(inout page: [i64; 8192]) -> i64 eff {{ {effect} }} {{ ret forward(); }}"#
        );
        let report = verify_src_raw(&src);
        assert!(
            diag_codes_for(&report, "word_pal_v1_step").contains(&"E_PAL_BOUNDARY"),
            "{:?}",
            report.diagnostics
        );
        let unreachable = verify_src_raw(&src.replace("ret forward();", "ret 0;"));
        assert!(
            unreachable.diagnostics.is_empty(),
            "{:?}",
            unreachable.diagnostics
        );
    }
}

#[test]
fn pal_boundary_requires_the_exclusive_page() {
    for param in [
        "view page: [i64; 8192]",
        "inout page: [i64; 8191]",
        "page: i64",
    ] {
        let report = verify_src_raw(&format!(
            r#"pub extern "C" fn word_pal_v1_step({param}) -> i64 {{ ret 0; }}"#
        ));
        assert!(diag_codes_for(&report, "word_pal_v1_step").contains(&"E_PAL_BOUNDARY"));
    }
}
