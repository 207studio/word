mod support;

use std::fs;
use std::process::{Command, Output};
use support::Scratch;

fn result(command: &mut Command, code: i32) -> String {
    let output = command.output().unwrap();
    assert_eq!(output.status.code(), Some(code), "{command:?}: {output:?}");
    String::from_utf8(output.stdout).unwrap()
}

fn verify(case: &Scratch, extra: &[&str], code: i32) -> String {
    result(
        case.wordc(&["verify", "main.word", "--format=agent"])
            .env("WORD_CACHE_DIR", case.0.join("cache"))
            .args(extra),
        code,
    )
}

fn hard(bound: i64) -> String {
    let parts = |f: fn(usize) -> String, sep: &str| (0..10).map(f).collect::<Vec<_>>().join(sep);
    let params = parts(|i| format!("x{i}:i64"), ", ");
    let req = parts(|i| format!("(x{i} == 0 || x{i} == 1)"), " && ");
    let sum = parts(|i| format!("x{i}"), " + ");
    format!("fn pack({params}) -> i64 req {req} ens {sum} <= {bound} {{ ret 0; }} fn main() -> i64 {{ ret 0; }}")
}

#[test]
fn missing_explicit_solver_warns_even_without_fallback_queries() {
    let case = Scratch::new();
    fs::write(case.0.join("main.word"), "fn main() -> i64 { ret 0; }").unwrap();
    for flag in [None, Some("--solver=z3")] {
        let output = case
            .wordc(&["verify", "main.word", "--no-cache", "--format=agent"])
            .env("PATH", &case.0)
            .args(flag)
            .output()
            .unwrap();
        assert!(output.status.success(), "{output:?}");
        let report = String::from_utf8(output.stdout).unwrap();
        assert!(report.contains(r#""trust_assumptions": []"#), "{report}");
        let warnings = String::from_utf8(output.stderr).unwrap();
        assert_eq!(
            warnings.contains("--solver=z3"),
            flag.is_some(),
            "{warnings}"
        );
        if flag.is_some() {
            assert!(
                warnings.contains("PATH") && warnings.contains("warning"),
                "{warnings}"
            );
            assert!(report.contains(r#""queries": 0"#), "{report}");
        }
    }
}

#[test]
fn ghost_call_bindings_keep_the_definition_at_the_call_site() {
    let case = Scratch::new();
    let src = "ghost fn twice(x:i64) -> i64 { ret x + x; }
               ghost fn positive(x:i64) -> bool { ret x > 0; }
               fn check(n:i64) req n >= 0 && n <= 100 {
                   ghost let g = twice(n);
                   ghost let p:bool = positive(n);
                   n = n + 1;
                   assert(g == n + n - 2);
                   assert(p == (n > 1));
               }
               fn main() -> i64 { check(7); ret 0; }";
    let path = case.0.join("main.word");
    fs::write(&path, src).unwrap();
    verify(&case, &[], 0);
    for (before, after) in [("x + x", "x + x + x"), ("x > 0", "x >= 0")] {
        fs::write(&path, src.replace(before, after)).unwrap();
        let report = verify(&case, &[], 1);
        assert!(report.contains("E_ASSERT_FAIL"), "{report}");
    }
}

#[test]
fn closure_errors_preserve_independent_diagnostics_and_block_emission() {
    let case = Scratch::new();
    fs::write(
        case.0.join("Word.toml"),
        "[package]\nname = \"app\"\nkind = \"bin\"\nentry = \"main.word\"\n",
    )
    .unwrap();
    for (callback, code) in [
        ("|x: i64| x + 1", "E_INT_OVERFLOW"),
        ("|x: i64| -> bool { x }", "E_CLOSURE_INFER"),
        ("|x| x", "E_CLOSURE_INFER"),
    ] {
        let source = format!(
            "fn before(a: i64) -> i64 {{ ret 1/a; }}
             fn middle(n: i64) -> i64 {{
                 let f = {callback};
                 let y = 3/n;
                 ret y;
             }}
             fn after(x: i64) -> i64 {{ ret x + 1; }}
             fn main() -> i64 {{ ret 0; }}"
        );
        fs::write(case.0.join("main.word"), source).unwrap();
        for args in [
            &["verify", "main.word", "--jobs=1"][..],
            &["ws", "verify", ".", "--jobs=2"],
            &["build", "main.word", "--target=wasm32", "-o", "app.wasm"],
        ] {
            let report = result(
                case.wordc(args)
                    .arg("--format=agent")
                    .env("WORD_CACHE_DIR", case.0.join("cache")),
                1,
            );
            for (line, kind) in [
                (1, "E_DIV_BY_ZERO"),
                (3, code),
                (4, "E_DIV_BY_ZERO"),
                (7, "E_INT_OVERFLOW"),
            ] {
                assert!(
                    report
                        .split(r#""schema": "word.diagnostic.v3""#)
                        .any(|d| d.contains(&format!(r#""code": "{kind}""#))
                            && d.contains(&format!(r#""line": {line},"#))),
                    "{args:?}: {report}"
                );
            }
            assert!(!case.0.join("app.wasm").exists());
        }
    }
}

#[test]
fn solver_fallback_checks_quantified_array_updates_and_replays_products() {
    if !Command::new("z3")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
    {
        return;
    }
    let case = Scratch::new();
    let main = case.0.join("main.word");
    let options = ["--solver=z3", "--no-cache"];
    fs::write(
        &main,
        "fn property(inout a:[i64;128], b:bool)
            req forall j in 0..128 => a[j] == j
        {
            if b { a[0] = 1; } else { a[1] = 2; }
            assert(forall j in 0..128 => a[j] * a[j] >= j);
        }
        fn main() -> i64 { ret 0; }",
    )
    .unwrap();
    let proven = verify(&case, &options, 0);
    assert!(
        proven.contains(r#""trust_assumptions": ["z3"]"#),
        "{proven}"
    );
    assert!(proven.contains(r#""errors": 0"#), "{proven}");
    fs::write(
        &main,
        "fn main() -> i64 { assert(forall j in 0..128 => j * j > j); ret 0; }",
    )
    .unwrap();
    let rejected = verify(&case, &options, 1);
    assert!(rejected.contains("real_counterexample"), "{rejected}");
    assert!(rejected.contains(r#""sat": 1"#), "{rejected}");
}

#[test]
fn strict_dependency_proofs_are_reusable_in_all_relaxed_modes() {
    let case = Scratch::new();
    let write = |path: &str, source: &str| {
        let path = case.0.join(path);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, source).unwrap();
    };
    write("std/Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    write(
        "std/crates/std-example/Word.toml",
        "[package]\nname = \"std-example\"\nkind = \"lib\"\nentry = \"lib.word\"\n",
    );
    let library = "std/crates/std-example/lib.word";
    let good = "fn local() -> i64 ens ret == 7 { ret 7; }
                pub fn answer() -> i64 ens ret == 7 { ret local(); }";
    write(library, good);
    write(
        "Word.toml",
        "[workspace]\nmembers = [\"std/crates/std-example\", \"app\"]\n",
    );
    write(
        "app/Word.toml",
        "[package]\nname = \"app\"\nkind = \"bin\"\nentry = \"main.word\"\n\
         [dependencies]\nstd-example = { path = \"../std/crates/std-example\" }\n",
    );
    write(
        "app/main.word",
        "use std_example::*; fn main() -> i64 { ret answer(); }",
    );
    for args in [
        ["verify", "app/main.word", "--std=std"],
        ["ws", "verify", "."],
    ] {
        let run = |flags: &[&str], code| {
            result(
                case.wordc(&args)
                    .env_remove("WORD_STD")
                    .env("WORD_CACHE_DIR", case.0.join(args[0]))
                    .arg("--format=agent")
                    .args(flags),
                code,
            )
        };
        let cold = run(&[], 0);
        assert!(cold.contains(r#""cache_hits": 0"#), "{cold}");
        for flags in [
            &["--solver=z3"][..],
            &["--runtime-checks"],
            &["--solver=z3", "--runtime-checks"],
        ] {
            let hit = run(flags, 0);
            for field in [
                r#""cache_hits": 3"#,
                r#""fresh_queries": 0"#,
                r#""status": "proven""#,
                r#""trust_assumptions": []"#,
            ] {
                assert!(hit.contains(field), "{flags:?} {hit}");
            }
            if flags.contains(&"--solver=z3") {
                assert!(hit.contains(r#""queries": 0"#), "{hit}");
            }
        }
        write(library, &good.replace("ret 7;", "ret 8;"));
        let invalid = run(&["--runtime-checks"], 1);
        assert!(invalid.contains("E_POSTCOND_FAIL"), "{invalid}");
        write(
            library,
            &format!("{good} fn inc(x:i64) -> i64 {{ ret x+1; }}"),
        );
        for hits in [3, 4] {
            let guarded = run(&["--runtime-checks"], 0);
            assert!(
                guarded.contains(&format!(r#""cache_hits": {hits}"#)),
                "{guarded}"
            );
            assert!(
                guarded.contains(r#""trust_assumptions": ["runtime_check"]"#),
                "{guarded}"
            );
        }
        for flags in [&["--solver=z3"][..], &[]] {
            let rejected = run(flags, 1);
            assert!(rejected.contains("E_INT_OVERFLOW"), "{rejected}");
        }
        write(library, good);
    }
}

#[test]
fn cached_solver_proofs_keep_their_assumptions_and_mode() {
    let case = Scratch::new();
    let main = case.0.join("main.word");
    fs::write(&main, hard(10)).unwrap();
    let original = verify(&case, &[], 1);
    assert!(
        original.contains("E_PROOF_UNKNOWN") && !original.contains("z3"),
        "{original}"
    );
    let missing = result(
        case.wordc(&["verify", "main.word", "--format=agent", "--solver=z3"])
            .env("PATH", &case.0),
        1,
    );
    assert!(
        missing.contains(r#""errors": 1"#) && missing.contains("E_PROOF_UNKNOWN"),
        "{missing}"
    );
    if Command::new("z3")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
    {
        let proof = verify(&case, &["--solver=z3"], 0);
        assert!(proof.contains(r#""cache_hits": 1"#), "{proof}");
        assert!(
            proof.contains(r#""solver_fallback": {"name": "z3""#)
                && proof.contains(r#""unsat": 1"#),
            "{proof}"
        );
        assert!(proof.contains(r#""trust_assumptions": ["z3"]"#), "{proof}");
        let warm = verify(&case, &["--solver=z3"], 0);
        assert!(
            warm.contains(r#""cache_hits": 2"#) && warm.contains(r#""queries": 0"#),
            "{warm}"
        );
        assert!(warm.contains(r#""trust_assumptions": ["z3"]"#), "{warm}");
        assert!(verify(&case, &["--solver=z3", "--no-cache"], 0).contains(r#""unsat": 1"#));
        let built = result(
            case.wordc(&[
                "build",
                "main.word",
                "--format=agent",
                "--solver=z3",
                "--target=wasm32",
                "-o",
                "pack.wasm",
            ])
            .env("WORD_CACHE_DIR", case.0.join("cache")),
            0,
        );
        assert!(built.contains(r#""unsat": 1"#), "{built}");
        assert!(verify(&case, &[], 1).contains("E_PROOF_UNKNOWN"));
        fs::write(&main, hard(9)).unwrap();
        let rejected = verify(&case, &["--solver=z3"], 1);
        assert!(
            rejected.contains(r#""sat": 1"#)
                && rejected.contains("real_counterexample")
                && (0..10).all(|i| rejected.contains(&format!(r#""x{i}": 1"#))),
            "{rejected}"
        );
    }
    fs::write(&main, "fn main() -> i64 { ret 0; }").unwrap();
    let easy = verify(&case, &["--solver=z3", "--runtime-checks"], 0);
    assert!(
        easy.contains(r#""queries": 0"#) && easy.contains(r#""trust_assumptions": []"#),
        "{easy}"
    );
    fs::write(&main, "fn main() -> i64 ens ret == 1 { ret 0; }").unwrap();
    let wrong = verify(&case, &["--solver=z3", "--runtime-checks"], 1);
    assert!(
        wrong.contains("E_POSTCOND_FAIL") && wrong.contains(r#""queries": 0"#),
        "{wrong}"
    );
}

#[cfg(unix)]
#[test]
fn a_solver_version_change_invalidates_cached_proofs() {
    use std::os::unix::fs::PermissionsExt;
    let case = Scratch::new();
    fs::write(case.0.join("main.word"), hard(10)).unwrap();
    let solver = case.0.join("z3");
    let run = |version: &str, answer: &str, exit| {
        fs::write(&solver, format!("#!/bin/sh\nif [ \"$1\" = --version ]; then echo \"Z3 version {version}\"; exit 0; fi\n/bin/cat >/dev/null\necho {answer}\n")).unwrap();
        fs::set_permissions(&solver, fs::Permissions::from_mode(0o700)).unwrap();
        result(
            case.wordc(&["verify", "main.word", "--solver=z3", "--format=agent"])
                .env("PATH", &case.0)
                .env("WORD_CACHE_DIR", case.0.join("cache")),
            exit,
        )
    };
    assert!(run("1.0.0", "unsat", 0).contains(r#""unsat": 1"#));
    assert!(run("1.0.0", "unsat", 0).contains(r#""queries": 0"#));
    assert!(run("1.0.1", "unknown", 1).contains("E_PROOF_UNKNOWN"));
    assert!(run("unknown", "unknown", 1).contains("E_PROOF_UNKNOWN"));
}

#[cfg(unix)]
#[test]
fn malformed_solver_responses_cannot_prove_a_goal() {
    use std::os::unix::fs::PermissionsExt;
    let case = Scratch::new();
    fs::write(case.0.join("main.word"), hard(9)).unwrap();
    let solver = case.0.join("z3");
    for response in [
        "echo unsat; exit 1",
        "echo unsat; echo sat",
        "echo unsat; echo failure >&2",
        "echo sat; echo '((t0 0))'",
        "echo unknown",
    ] {
        fs::write(
            &solver,
            format!("#!/bin/sh\n/bin/cat > query\n{response}\n"),
        )
        .unwrap();
        fs::set_permissions(&solver, fs::Permissions::from_mode(0o700)).unwrap();
        let rejected = result(
            case.wordc(&["verify", "main.word", "--solver=z3", "--format=agent"])
                .env("PATH", &case.0),
            1,
        );
        assert!(rejected.contains("E_PROOF_UNKNOWN"), "{rejected}");
        let query = fs::read_to_string(case.0.join("query")).unwrap();
        assert!(
            query.contains("(assert (not ") && query.contains("(check-sat)"),
            "{query}"
        );
    }
}

fn native_trap(status: std::process::ExitStatus) -> bool {
    #[cfg(unix)]
    {
        use std::os::unix::process::ExitStatusExt;
        let expected = if cfg!(target_arch = "aarch64") { 5 } else { 4 };
        status.signal() == Some(expected)
    }
    #[cfg(windows)]
    {
        status.code() == Some(0xc000_001d_u32 as i32)
    }
}

fn check_trap(output: Output, interp: bool) {
    if interp {
        assert_eq!(output.status.code(), Some(4), "{output:?}");
        assert!(
            String::from_utf8_lossy(&output.stderr).contains("rt.trap()"),
            "{output:?}"
        );
    } else {
        assert!(native_trap(output.status), "{output:?}");
    }
}

#[test]
fn dynamic_guards_check_values_and_keep_strict_caches_clean() {
    let case = Scratch::new();
    let main = case.0.join("main.word");
    let source = "fn read(i:i64, x:i64, y:i64) -> i64 eff { mem } {
        let a:[i64;3] = [1,2,3];
        let s = slice.from_array(a, i, 1);
        let t = slice.sub(s, 0, i);
        t[i-1] = x / y;
        ret t[i-1] + a[i];
    }
    fn main() -> i64 eff { mem } { if read(1,21,1) == 42 { ret 0; } ret 17; }";
    fs::write(&main, source).unwrap();
    let strict = verify(&case, &[], 1);
    for code in [
        "E_BOUNDS_UNPROVEN",
        "E_SLICE_BOUNDS",
        "E_DIV_BY_ZERO",
        "E_INT_OVERFLOW",
    ] {
        assert!(strict.contains(code), "{strict}");
    }
    let checked = verify(&case, &["--runtime-checks"], 0);
    assert!(
        checked.contains(r#""status": "runtime_checked""#)
            && checked.contains(r#""trust_assumptions": ["runtime_check"]"#),
        "{checked}"
    );
    let ir = result(
        &mut case.wordc(&["ir", "main.word", "--runtime-checks", "--no-opt"]),
        0,
    );
    assert!(ir.contains("intrinsic trap()"), "{ir}");
    let args = [
        "build",
        "main.word",
        "--release",
        "--runtime-checks",
        "--format=agent",
        "-o",
        "app.exe",
    ];
    let built = result(&mut case.wordc(&args), 0);
    assert!(
        built.contains(r#""trust_assumptions": ["runtime_check"]"#),
        "{built}"
    );
    let mut exe = Command::new(case.0.join("app.exe"));
    exe.current_dir(&case.0);
    result(&mut exe, 0);
    fs::write(&main, source.replace("1,21,1", "1,20,1")).unwrap();
    result(&mut case.wordc(&args), 0);
    let ordinary = exe.status().unwrap();
    assert_eq!(ordinary.code(), Some(17));
    assert!(!native_trap(ordinary));
    fs::write(&main, source).unwrap();
    let run = ["run", "main.word", "--runtime-checks", "--interp"];
    result(&mut case.wordc(&run), 0);
    assert!(verify(&case, &[], 1).contains("E_DIV_BY_ZERO"));
    assert!(result(
        &mut case.wordc(&["build", "main.word", "--format=agent"]),
        1
    )
    .contains("E_INT_OVERFLOW"));
    for input in [
        "1,21,0",
        "1,-9223372036854775808,-1",
        "1,9223372036854775807,1",
        "3,21,1",
        "0,21,1",
        "2,21,1",
    ] {
        fs::write(&main, source.replace("1,21,1", input)).unwrap();
        result(&mut case.wordc(&args), 0);
        check_trap(exe.output().unwrap(), false);
        check_trap(case.wordc(&run).output().unwrap(), true);
    }
}

#[test]
fn checked_arithmetic_and_indexing_preserve_evaluation_order() {
    let case = Scratch::new();
    let main = case.0.join("main.word");
    let checked = ["run", "main.word", "--runtime-checks", "--interp"];
    for (ty, expr, x, y) in [
        ("i8", "x + y", "127", "1"),
        ("i16", "x - y", "-32768", "1"),
        ("i32", "-x", "-2147483648", "0"),
        ("u16", "x - y", "0", "1"),
        ("u32", "x * y", "4294967295", "4294967295"),
        ("i64", "x * y", "-9223372036854775808", "-1"),
        ("u64", "x * y", "18446744073709551615", "2"),
        ("u64", "x + y", "18446744073709551615", "1"),
        ("i64", "x % y", "-9223372036854775808", "-1"),
        ("i64", "x << y", "1", "-1"),
        ("i64", "x >> y", "1", "64"),
        ("u8", "x >> y", "1", "8"),
        ("i16", "x << y", "1", "16"),
        ("u64", "x >> y", "1", "18446744073709551615"),
    ] {
        fs::write(
            &main,
            format!(
                "fn calc(x:{ty},y:{ty}) -> {ty} {{ ret {expr}; }}
            fn main() -> i64 {{ let v = calc({x}, {y}); ret 0; }}"
            ),
        )
        .unwrap();
        check_trap(case.wordc(&checked).output().unwrap(), true);
    }
    fs::write(
        &main,
        "fn mark(x:i64) -> i64 eff { io } { io.print(x); ret x; }
        fn main() -> i64 eff { io } {
            let a:[i64;3] = [1,2,3];
            a[mark(1)] = mark(2) * mark(3);
            if false && a[mark(5)] == 3 { ret 1; }
            io.println(a[mark(1)]);
            ret 0;
        }",
    )
    .unwrap();
    assert_eq!(result(&mut case.wordc(&checked), 0), "12316\n");
}

#[test]
fn narrowing_is_checked_before_the_conversion() {
    let case = Scratch::new();
    let file = case.0.join("main.word");
    for (from, to, expr, valid, expected, invalid) in [
        ("u8", "u8", "x + 1", "254", "255", "255"),
        ("i64", "u8", "x", "255", "255", "-1"),
        ("i64", "i8", "x as i8", "-128", "-128", "128"),
        ("u16", "i8", "x as i8", "127", "127", "128"),
        ("i64", "u64", "x as u64", "42", "42", "-1"),
        ("u64", "i64", "x as i64", "42", "42", "9223372036854775808"),
        (
            "usize",
            "i64",
            "x as i64",
            "42",
            "42",
            "18446744073709551615",
        ),
        (
            "u64",
            "u32",
            "x as u32",
            "4294967295",
            "4294967295",
            "18446744073709551615",
        ),
    ] {
        let source = |input: &str| {
            format!(
            "fn conv(x:{from}) -> {to} {{ ret {expr}; }} fn main() -> i64 eff {{ io }} {{ io.println(conv({input})); ret 0; }}"
        )
        };
        fs::write(&file, source(valid)).unwrap();
        let strict = verify(&case, &[], 1);
        assert!(
            strict.contains(if expr.contains(" as ") {
                "E_CAST_RANGE"
            } else {
                "E_INT_OVERFLOW"
            }),
            "{strict}"
        );
        for mode in ["--interp", "--release"] {
            let output = case
                .wordc(&[
                    "run",
                    "main.word",
                    mode,
                    "--runtime-checks",
                    "--format=agent",
                ])
                .output()
                .unwrap();
            assert!(output.status.success(), "{output:?}");
            assert_eq!(
                String::from_utf8(output.stdout).unwrap(),
                format!("{expected}\n")
            );
            let proof = String::from_utf8(output.stderr).unwrap();
            assert!(
                proof.contains(r#""trust_assumptions": ["runtime_check"]"#),
                "{proof}"
            );
        }
        fs::write(&file, source(invalid)).unwrap();
        check_trap(
            case.wordc(&["run", "main.word", "--runtime-checks", "--interp"])
                .output()
                .unwrap(),
            true,
        );
    }
}

#[test]
fn constant_arithmetic_is_checked_before_folding() {
    let case = Scratch::new();
    for body in [
        "ret 1 / 0;",
        "ret 1 << 64;",
        "ret 9223372036854775807 + 1;",
        "let a = [1, 2]; ret a[2];",
        "let x: u64 = 18446744073709551615; let v = x * x; ret 0;",
    ] {
        fs::write(
            case.0.join("main.word"),
            format!("fn main() -> i64 {{ {body} }}"),
        )
        .unwrap();
        verify(&case, &[], 1);
        check_trap(
            case.wordc(&["run", "main.word", "--runtime-checks", "--interp"])
                .output()
                .unwrap(),
            true,
        );
    }
}

#[test]
fn runtime_mode_keeps_contracts_and_static_obligations_strict() {
    let case = Scratch::new();
    for (src, code) in [
        (
            "fn main() -> i64 ens ret == 42 { ret 0; }",
            "E_POSTCOND_FAIL",
        ),
        (
            "fn main() -> i64 { assert(false); ret 0; }",
            "E_ASSERT_FAIL",
        ),
        (
            "fn f(x:i64) { ghost let value:i64 = x+1; } fn main() -> i64 { f(1); ret 0; }",
            "E_INT_OVERFLOW",
        ),
        (
            "fn main() -> i64 { let x:u8 = 256; ret x; }",
            "E_INT_OVERFLOW",
        ),
        (
            "fn f(x:i64) req x > 0 {} fn main() -> i64 { f(0); ret 0; }",
            "E_PRECOND_FAIL",
        ),
        (
            "fn main() -> i64 { io.println(1); ret 0; }",
            "E_EFFECT_DENIED",
        ),
        (
            "fn main() -> i64 { let n = 0; while n < 4 inv n == 0 dec 4-n { n=n+1; } ret n; }",
            "E_LOOP_INV_PRESERVE",
        ),
    ] {
        fs::write(case.0.join("main.word"), src).unwrap();
        let rejected = verify(&case, &["--runtime-checks"], 1);
        assert!(rejected.contains(code), "{rejected}");
    }
}

#[test]
fn workspace_builds_reverify_and_emit_the_guards() {
    let case = Scratch::new();
    fs::create_dir_all(case.0.join("crates/app/src")).unwrap();
    fs::write(
        case.0.join("Word.toml"),
        "[workspace]\nmembers = [\"crates/*\"]\n",
    )
    .unwrap();
    fs::write(
        case.0.join("crates/app/Word.toml"),
        "[package]\nname = \"app\"\nkind = \"bin\"\ntargets = [\"wasm32\"]\nallowed_effects = []\n",
    )
    .unwrap();
    fs::write(
        case.0.join("crates/app/src/main.word"),
        "fn unused(n:i64) -> i64 { ret n*n; } fn next(n:i64) -> i64 { ret n+1; } fn main() -> i64 { ret next(41); }",
    )
    .unwrap();
    for action in ["verify", "build"] {
        let args = ["ws", action, ".", "--target=wasm32", "--format=agent"];
        let ok = result(case.wordc(&args).arg("--runtime-checks"), 0);
        assert!(
            ok.contains(r#""trust_assumptions": ["runtime_check"]"#),
            "{ok}"
        );
        if action == "verify" {
            assert!(ok.contains(r#""status": "runtime_checked""#), "{ok}");
            assert!(ok.contains(r#""runtime_checks": 2"#), "{ok}");
        } else {
            assert!(ok.contains(r#""status": "built""#), "{ok}");
            assert!(ok.contains(r#""runtime_checks": 1"#), "{ok}");
            assert!(ok.contains(r#""crate_runtime_checks": 2"#), "{ok}");
        }
        let strict = result(&mut case.wordc(&args), 1);
        assert!(strict.contains("E_INT_OVERFLOW"), "{strict}");
    }
}
