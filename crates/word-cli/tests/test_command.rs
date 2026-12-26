#![cfg(any(
    all(target_os = "macos", target_arch = "aarch64"),
    all(
        target_os = "linux",
        any(target_arch = "x86_64", target_arch = "aarch64")
    )
))]

use std::fs;
use std::os::unix::fs::symlink;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

struct Project(PathBuf);

impl Project {
    fn new() -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let index = NEXT.fetch_add(1, Ordering::Relaxed);
        let root = std::env::temp_dir().join(format!("wordc-test-{}-{index}", std::process::id()));
        fs::create_dir(&root).unwrap();
        fs::create_dir(root.join("tmp")).unwrap();
        Self(root)
    }

    fn write(&self, path: &str, content: &str) {
        let file = self.0.join(path);
        fs::create_dir_all(file.parent().unwrap()).unwrap();
        fs::write(file, content).unwrap();
    }

    fn run(&self, args: &[&str], code: i32) -> String {
        let temp = self.0.join("tmp");
        let output = Command::new(env!("CARGO_BIN_EXE_wordc"))
            .arg("test")
            .args(args)
            .current_dir(&self.0)
            .env_remove("WORD_STD")
            .env("WORD_TEST_INDEX", "999")
            .env("TMPDIR", &temp)
            .output()
            .unwrap();
        let out = String::from_utf8(output.stdout).unwrap();
        let err = String::from_utf8(output.stderr).unwrap();
        assert_eq!(output.status.code(), Some(code), "{out}\n{err}");
        assert!(!fs::read_dir(temp).unwrap().any(|e| e
            .unwrap()
            .file_name()
            .to_string_lossy()
            .starts_with("word_run_")));
        if args.contains(&"--format=agent") {
            assert_eq!(out.lines().count(), 1, "{out}");
            assert!(
                out.starts_with('{') && out.trim_end().ends_with('}'),
                "{out}"
            );
            assert!(err.is_empty(), "{err}");
        }
        out + &err
    }
}

impl Drop for Project {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn discovers_declarations_and_keeps_main_callable() {
    let p = Project::new();
    let src = r#"fn main() -> i64 ens ret == 37 { ret 37; }
fn test_with_input(n: i64) -> i64 { ret n; }
fn test_wrong() -> bool { ret false; }
fn test_generic<T>() -> i64 { ret 5; }
fn test_unit() eff { io } { io.println("fn test_fake()"); }
pub fn test_call_main() -> i64 { ret main() - 37; }
"#;
    p.write("with main.word", src);
    let out = p.run(&["with main.word", "--format=human"], 0);
    assert!(
        out.contains("PASS ") && out.contains("2 passed, 0 failed"),
        "{out}"
    );
    assert!(out.find("::test_call_main").unwrap() < out.find("::test_unit").unwrap());
    assert!(out.contains("fn test_fake()"));
    assert_eq!(fs::read_to_string(p.0.join("with main.word")).unwrap(), src);
}

#[test]
fn isolates_traps_checks_full_width_and_filters_before_dispatch() {
    let p = Project::new();
    p.write(
        "test.word",
        r#"fn test_a() -> i64 { ret 256; }
fn test_b() { rt.trap(); }
fn test_c() -> i64 { ret -4294967296; }
fn test_last() eff { io } { io.println("quoted \"text\""); }
"#,
    );
    let out = p.run(&["test.word", "--release", "--format=agent"], 1);
    assert!(
        out.contains(r#""ok": false, "status": "failed", "passed": 1, "failed": 3"#),
        "{out}"
    );
    assert!(out.contains(r#""name": "test_last", "status": "passed", "duration_us": "#));
    assert!(out.contains(r#""stdout": "quoted \"text\"\n""#), "{out}");
    let filtered = p.run(&["--filter=las", "test.word"], 0);
    assert!(filtered.contains("1 passed, 0 failed") && !filtered.contains("test_a"));
    assert!(out.contains(r#""trust_assumptions": ["rt.trap"]"#), "{out}");
}

#[test]
fn dispatches_each_case_without_user_arguments() {
    let p = Project::new();
    p.write(
        "args.word",
        r#"fn test_a() -> i64 eff { io, os } { io.println("first"); ret os.argc() - 1; }
fn test_b() -> i64 eff { io, os } { io.println("second"); ret os.argc() - 1; }
"#,
    );
    for release in [false, true] {
        let mut args = vec!["args.word", "--format=agent"];
        if release {
            args.push("--release");
        }
        let out = p.run(&args, 0);
        assert!(out.contains(r#""passed": 2"#), "{out}");
        assert_eq!(out.matches("first").count(), 1, "{out}");
        assert_eq!(out.matches("second").count(), 1, "{out}");
        args.push("--filter=test_b");
        let out = p.run(&args, 0);
        assert!(
            out.contains(r#""passed": 1"#) && !out.contains("first"),
            "{out}"
        );
        assert!(
            out.contains(r#""name": "test_b""#) && out.contains("second"),
            "{out}"
        );
    }
}

#[test]
fn test_selector_overrides_inherited_environment_and_handles_two_digits() {
    let p = Project::new();
    let src = (1..=12).map(|n|
        format!("fn test_{n:02}() -> i64 eff {{ os, io }} {{ io.println(os.env(\"WORD_TEST_INDEX\")); ret os.argc() - 1; }}\n")
    ).collect::<String>();
    p.write("indices.word", &src);
    let out = p.run(&["indices.word", "--release", "--format=agent"], 0);
    assert!(out.contains(r#""passed": 12"#), "{out}");
    for n in 1..=12 {
        assert_eq!(
            out.matches(&format!(r#""stdout": "{n}\n""#)).count(),
            1,
            "{out}"
        );
    }
}

#[test]
fn requires_a_filter_match_across_the_whole_selection() {
    let p = Project::new();
    p.write("cases/a.word", "fn test_a() {}");
    p.write("cases/b.word", "fn test_b() {}");
    assert!(p.run(&["cases", "--filter=test_b"], 0).contains("1 passed"));
    let out = p.run(&["cases", "--filter=none"], 1);
    assert!(
        out.contains("no tests matched") && out.contains("none"),
        "{out}"
    );
    let out = p.run(&["cases", "--filter=none", "--format=agent"], 1);
    assert!(
        out.contains(r#""ok": false"#) && out.contains(r#""tests": []"#),
        "{out}"
    );
    assert!(
        out.contains(r#""errors": ["no tests matched"#) && out.contains("none"),
        "{out}"
    );
}

#[test]
fn times_out_verified_loop_captures_both_streams_and_continues() {
    let p = Project::new();
    p.write(
        "loop.word",
        r#"fn test_loop() eff { io, os, diverge } {
    io.println("before");
    os.exec_sh("echo warning >&2");
    while true inv true {}
}
fn test_next() eff { io } { io.println("after"); }
"#,
    );
    for invalid in ["0", "-1", "", "1.5", "abc", "18446744073709551616"] {
        let out = p.run(
            &[
                "loop.word",
                &format!("--timeout={invalid}"),
                "--format=agent",
            ],
            2,
        );
        assert!(
            out.contains("E_CLI_USAGE") && out.contains("--timeout"),
            "{out}"
        );
    }
    let out = p.run(&["loop.word", "--timeout=1", "--format=agent"], 1);
    assert!(out.contains(r#""passed": 1, "failed": 1"#), "{out}");
    assert!(
        out.contains(r#""name": "test_loop", "status": "failed""#),
        "{out}"
    );
    assert!(
        out.contains(r#""stdout": "before\n", "stderr": "warning\n""#),
        "{out}"
    );
    assert!(out.contains("timed out after 1s"), "{out}");
    assert!(
        out.contains(r#""name": "test_next", "status": "passed""#) && out.contains("after"),
        "{out}"
    );
}

#[test]
fn drains_full_pipes_and_limits_inherited_writers() {
    let p = Project::new();
    p.write(
        "output.word",
        r#"fn test_background() -> i64 eff { os } { ret os.exec_sh("sleep 5 &"); }
fn test_output() -> i64 eff { os } {
    ret os.exec_sh("printf '%200000d' 1; printf '%200000d' 2 >&2");
}
"#,
    );
    let out = p.run(&["output.word", "--timeout=1", "--format=agent"], 1);
    assert!(out.contains(r#""name": "test_background", "status": "failed""#));
    assert!(out.contains("timed out after 1s"));
    assert!(out.contains(r#""name": "test_output", "status": "passed""#));
    let padding = " ".repeat(199_999);
    for (stream, value) in [("stdout", 1), ("stderr", 2)] {
        assert!(out.contains(&format!(r#""{stream}": "{padding}{value}""#)));
    }
}

#[test]
fn bounds_each_output_stream_and_keeps_draining_for_later_cases() {
    let p = Project::new();
    p.write(
        "large.word",
        r#"fn test_large() -> i64 eff { os } {
    ret os.exec_sh("printf '%1048576d' 1; printf '%2097152d' 3; printf '%1048576d' 2 >&2");
}
fn test_small() eff { io } { io.println("after"); }
"#,
    );
    let out = p.run(&["large.word", "--format=agent"], 0);
    assert!(out.contains(r#""passed": 2, "failed": 0"#));
    assert!(out.contains(r#""stdout_truncated": true, "stderr_truncated": false"#));
    assert!(out.contains(r#""stdout": "after\n", "stderr": "", "stdout_truncated": false"#));
    let padding = " ".repeat(1_048_575);
    assert!(out.contains(&format!(
        r#""stdout": "{padding}1", "stderr": "{padding}2""#
    )));
    assert!(out.len() < 2 * 1_048_576 + 4096);
    let human = p.run(&["large.word"], 0);
    assert!(human.contains("test_large: stdout truncated"));
    assert!(!human.contains("stderr truncated"));
    assert!(human.contains("after"));
}

#[test]
fn combines_trust_from_verified_files_even_without_matching_cases() {
    let p = Project::new();
    p.write("cases/a.word", "fn test_a() eff { diverge } {}");
    p.write("cases/nested/b.word", "fn test_b() { rt.trap(); }");
    let out = p.run(&["cases", "--filter=test_a", "--format=agent"], 0);
    assert!(
        out.contains(r#""trust_assumptions": ["diverge", "rt.trap"]"#),
        "{out}"
    );
    assert!(out.contains(r#"cases/a.word", "name": "test_a""#), "{out}");
}

#[test]
fn rejects_unproven_calls_and_continues_independent_files() {
    let p = Project::new();
    p.write(
        "cases/bad.word",
        "fn test_bad() -> i64 req 1 == 2 { ret 0; }",
    );
    p.write("cases/target/ignored.word", "invalid");
    p.write("cases/nested/good.word", "fn test_ok() req 1 == 1 {}");
    symlink(&p.0, p.0.join("cases/loop")).unwrap();
    let out = p.run(&["cases", "--format=agent"], 1);
    assert!(
        out.contains("E_PRECOND_FAIL") && out.contains(r#""passed": 1"#),
        "{out}"
    );
    assert!(!out.contains(r#""name": "test_bad""#) && !out.contains("ignored.word"));
}

#[test]
fn respects_workspace_selection_dependencies_and_budgets() {
    let p = Project::new();
    p.write("Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    p.write(
        "crates/dep/Word.toml",
        "[package]\nname = \"dep\"\nkind = \"lib\"\n",
    );
    p.write(
        "crates/dep/src/lib.word",
        "pub fn answer() -> i64 ens ret == 42 { ret 42; } fn test_dep() {}",
    );
    p.write(
        "crates/app/Word.toml",
        "[package]\nname = \"app\"\nkind = \"bin\"\ndeps = [\"dep\"]\nallowed_effects = []\n",
    );
    p.write(
        "crates/app/src/main.word",
        "fn main() -> i64 { ret 9; } fn test_other() {}",
    );
    let file = "crates/app/src/tests.word";
    p.write(
        file,
        "use dep::answer\nfn test_answer() -> i64 { ret answer() - 42; }",
    );
    let out = p.run(&[file], 0);
    assert!(
        out.contains("::test_answer") && out.contains("1 passed, 0 failed"),
        "{out}"
    );
    let out = p.run(&[".", "--format=agent"], 0);
    assert!(out.contains(r#""passed": 3, "failed": 0"#), "{out}");
    for (path, name) in [
        ("crates/dep/src/lib.word", "test_dep"),
        ("crates/app/src/main.word", "test_other"),
        (file, "test_answer"),
    ] {
        assert!(
            out.contains(&format!(r#"{path}", "name": "{name}""#)),
            "{out}"
        );
    }
    p.write(file, "fn test_io() eff { io } { io.println(1); }");
    assert!(p
        .run(&[file, "--format=agent"], 3)
        .contains("E_CAP_BUDGET_EXCEEDED"));
}

#[test]
fn links_private_tests_using_explicit_std_and_reports_usage_errors() {
    let p = Project::new();
    p.write("sdk/Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    p.write(
        "sdk/crates/std-util/Word.toml",
        "[package]\nname = \"std-util\"\nkind = \"lib\"\n",
    );
    p.write(
        "sdk/crates/std-util/src/lib.word",
        "pub fn answer() -> i64 ens ret == 42 { ret 42; } fn unused() { rt.trap(); }",
    );
    p.write(
        "app.word",
        "use std_util::answer\nfn test_std() -> i64 { ret answer() - 42; }",
    );
    let out = p.run(&["app.word", "--std=sdk", "--format=agent"], 0);
    assert!(out.contains(r#""trust_assumptions": ["rt.trap"]"#), "{out}");
    assert!(
        out.contains(r#""name": "test_std", "status": "passed""#),
        "{out}"
    );
    assert!(p
        .run(&["--format=agent", "--unknown"], 2)
        .contains("E_CLI_USAGE"));
}

#[test]
fn selects_each_imported_declaration_once_and_checks_unselected_code() {
    let p = Project::new();
    p.write("suite/lib.word", "fn test_lib() {}");
    p.write(
        "suite/app.word",
        "import \"lib.word\"\nfn test_app() { test_lib(); }",
    );
    let out = p.run(&["suite"], 0);
    assert_eq!(out.matches("::test_lib").count(), 1, "{out}");
    assert!(out.contains("2 passed, 0 failed"), "{out}");
    p.write(
        "suite/lib.word",
        "fn test_lib() {} fn broken() -> i64 ens ret == 1 { ret 0; }",
    );
    let out = p.run(&["suite/app.word", "--filter=app", "--format=agent"], 1);
    assert!(
        out.contains(r#""tests": []"#) && out.contains("broken"),
        "{out}"
    );
}

#[test]
fn refuses_manifest_escape_and_never_falls_back_to_loose_files() {
    let p = Project::new();
    p.write("outside.word", "fn test_outside() {}");
    p.write("pkg/src/tests.word", "fn test_inside() {}");
    p.write(
        "pkg/Word.toml",
        "[package]\nname = \"pkg\"\nentry = \"../outside.word\"\n",
    );
    for path in ["pkg", "pkg/src/tests.word"] {
        let out = p.run(&[path, "--format=agent"], 1);
        assert!(
            out.contains(r#""tests": []"#) && out.contains("entry"),
            "{out}"
        );
    }
    symlink(p.0.join("outside.word"), p.0.join("pkg/link.word")).unwrap();
    assert!(p
        .run(&["pkg/link.word", "--format=agent"], 1)
        .contains("symlink"));
}
