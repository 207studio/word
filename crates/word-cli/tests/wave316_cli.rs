mod support;

use std::fs;
use std::io::{BufRead, BufReader};
use std::path::Path;
use std::process::{Command, Stdio};
use support::Scratch;

const APP: &str = "[package]\nname = \"app\"\nkind = \"bin\"\nentry = \"main.word\"\n";

fn std_flag() -> String {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../std/word-std")
        .canonicalize()
        .unwrap();
    format!("--std={}", root.display())
}

fn write(dir: &Scratch, path: &str, source: &str) {
    let path = dir.0.join(path);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, source).unwrap();
}

fn command(dir: &Scratch, args: &[&str]) -> Command {
    let mut cmd = dir.wordc(args);
    cmd.env_remove("WORD_STD")
        .env("WORD_CACHE_DIR", dir.0.join("cache"));
    cmd
}

fn agent(dir: &Scratch, args: &[&str], code: i32) -> String {
    let output = command(dir, args).arg("--format=agent").output().unwrap();
    assert_eq!(output.status.code(), Some(code), "{args:?} {output:?}");
    let json = String::from_utf8(output.stdout).unwrap();
    assert_eq!(json.lines().count(), 1, "{json}");
    json
}

#[test]
fn mixed_repairs_plan_and_publish_the_same_partial_result() {
    let dir = Scratch::new();
    let std = std_flag();
    let path = dir.0.join("main.word");
    for annotation in ["", ": Vec<i64>"] {
        let source = format!("fn divide(a: i64, b: i64) -> i64 {{ return a / b; }}\nfn main() eff {{ mem, io }} {{ let xs{annotation} = Vec::new(); println!(\"hello\"); }}\n");
        fs::write(&path, &source).unwrap();
        let plan = agent(&dir, &["fix", "main.word", &std, "--check"], 1);
        let planned = plan.split_once(r#""diagnostics":"#).unwrap().0;
        assert!(
            planned.contains(r#""status": "planned""#) && planned.contains(r#""edits": [{"#),
            "{plan}"
        );
        for edit in ["use std_collections::*;", "ret", "io.println"] {
            assert!(planned.contains(edit), "{plan}");
        }
        assert_eq!(fs::read_to_string(&path).unwrap(), source);
        let applied = agent(&dir, &["fix", "main.word", &std], 1);
        assert!(applied.contains(r#""status": "partial""#), "{applied}");
        assert_eq!(
            planned.split_once(r#""edits":"#).unwrap().1,
            applied
                .split_once(r#""diagnostics":"#)
                .unwrap()
                .0
                .split_once(r#""edits":"#)
                .unwrap()
                .1
        );
        let fixed = fs::read_to_string(&path).unwrap();
        assert!(
            fixed.starts_with("use std_collections::*;\n")
                && fixed.contains("ret a / b;")
                && fixed.contains(r#"io.println("hello");"#),
            "{fixed}"
        );
        if !annotation.is_empty() {
            assert!(fixed.contains("let xs: Vec<i64> = vec_new();"), "{fixed}");
            assert!(applied.contains("E_DIV_BY_ZERO"), "{applied}");
        }
        let again = agent(&dir, &["fix", "main.word", &std], 1);
        assert!(
            again.contains(r#""status": "unresolved", "edits": []"#),
            "{again}"
        );
        assert_eq!(fs::read_to_string(&path).unwrap(), fixed);
    }
}

#[test]
fn untyped_constructor_and_invalid_macro_do_not_cancel_independent_edits() {
    let dir = Scratch::new();
    for tail in ["", r#" println!("{} {}" , 1);"#] {
        write(
            &dir,
            "main.word",
            &format!(r#"fn main() {{ let xs = Vec::new(); println!("hi");{tail} }}"#),
        );
        let json = agent(&dir, &["fix", "main.word", &std_flag()], 1);
        assert!(json.contains(r#""status": "partial""#), "{json}");
        let fixed = fs::read_to_string(dir.0.join("main.word")).unwrap();
        assert!(
            fixed.contains(r#"io.println("hi");"#)
                && fixed.contains("fn main() eff { io }")
                && fixed.contains(tail),
            "{fixed}"
        );
    }
}

#[test]
fn nested_mutable_calls_write_back_before_short_circuit_rhs() {
    let dir = Scratch::new();
    for cond in [
        "arr[add(4)] == 0 && n == 9",
        "(Boxed { v: add(4) }).v == 9 && n == 9",
        "arr[add(4)] != 0 || n == 9",
    ] {
        let source = format!(
            "struct Boxed {{ v:i64 }}
            fn main()->i64 {{
                let arr: [i64; 10] = [0; 10];
                let n = 5;
                let add = |d:i64| -> i64{{0..10}} {{ n = n +% d; if n == 9 {{ret n;}} ret 0; }};
                if {cond} {{ret 0;}} ret 1;
            }}"
        );
        write(&dir, "main.word", &source);
        let out = command(&dir, &["run", "main.word", "--interp"])
            .output()
            .unwrap();
        assert!(out.status.success(), "{cond}: {out:?}");
    }
}

#[test]
fn vector_pushes_use_formatted_indentation_and_expression_capture_runs() {
    let dir = Scratch::new();
    let std = std_flag();
    write(&dir, "main.word", "fn main() eff { mem, io } {\r\n\tlet ys = vec![1, 2, 3];\r\n\tprintln!(\"n={ys.len()}\");\r\n}\r\n");
    agent(&dir, &["fix", "main.word", &std], 0);
    let fixed = fs::read_to_string(dir.0.join("main.word")).unwrap();
    assert!(fixed.contains("    let ys: Vec<i64> = vec_new();\n    ys.push(1);\n    ys.push(2);\n    ys.push(3);\n    io.println(f\"n={ys.len()}\");"), "{fixed}");
    let out = command(&dir, &["run", "main.word", "--interp", &std])
        .output()
        .unwrap();
    assert!(out.status.success(), "{out:?}");
    assert_eq!(out.stdout, b"n=3\n");
}

#[cfg(unix)]
#[test]
fn tests_bypass_the_cache_for_files_and_workspaces() {
    let dir = Scratch::new();
    let source = "fn main() {} fn test_ok() -> i64 { ret 0; }";
    write(&dir, "foo.word", source);
    write(&dir, "app/Word.toml", APP);
    write(&dir, "app/main.word", source);
    for path in ["foo.word", "app"] {
        let json = agent(&dir, &["test", path, "--no-cache"], 0);
        assert!(
            json.contains(r#""cache_hits": 0"#) && json.contains("test_ok"),
            "{json}"
        );
        assert!(!dir.0.join("cache").exists());
    }
}

#[test]
fn target_seed_miss_is_first_flushed_and_informational() {
    let dir = Scratch::new();
    write(
        &dir,
        "kit/Word.toml",
        "[workspace]\nmembers = [\"crates/*\"]\n",
    );
    write(
        &dir,
        "kit/crates/std-base/Word.toml",
        "[package]\nname = \"std-base\"\nkind = \"lib\"\nentry = \"lib.word\"\n",
    );
    write(
        &dir,
        "kit/crates/std-base/lib.word",
        "pub fn value() -> i64 { ret 7; }",
    );
    agent(
        &dir,
        &[
            "ws",
            "verify",
            "kit",
            "--seed-std-cache",
            "--target=macos-arm64",
        ],
        0,
    );
    write(
        &dir,
        "main.word",
        "use std_base::*; fn main() -> i64 { ret value(); }",
    );
    let verify = |target: &str| {
        command(
            &dir,
            &[
                "verify",
                "main.word",
                "--std=kit",
                target,
                "--format=agent",
                "--deny-warnings",
            ],
        )
    };
    let matched = verify("--target=macos-arm64").output().unwrap();
    assert!(
        matched.status.success() && matched.stderr.is_empty(),
        "{matched:?}"
    );
    assert!(String::from_utf8(matched.stdout)
        .unwrap()
        .contains(r#""warnings": []"#));
    for _ in 0..2 {
        let mut child = verify("--target=linux-x64")
            .stderr(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        let mut lines = BufReader::new(child.stderr.take().unwrap()).lines();
        let first = lines.next().unwrap().unwrap();
        assert!(
            first.starts_with("warning[W_TARGET_SEED_MISS]")
                && first.contains("does not contain target 'linux-x64'"),
            "{first}"
        );
        let out = child.wait_with_output().unwrap();
        assert!(out.status.success(), "{out:?}");
        assert!(lines.next().is_none());
        let json = String::from_utf8(out.stdout).unwrap();
        assert!(
            json.contains(r#""warnings": [{"code": "W_TARGET_SEED_MISS", "message": "#),
            "{json}"
        );
        assert_eq!(json.matches("W_TARGET_SEED_MISS").count(), 1);
    }
    write(&dir, "kit/crates/std-base/lib.word", "pub fn broken(");
    let failed = verify("--target=linux-x64").output().unwrap();
    assert!(!failed.status.success(), "{failed:?}");
    assert!(failed.stderr.starts_with(b"warning[W_TARGET_SEED_MISS]"));
}

#[test]
fn merge_ffi_paths_point_to_published_sources() {
    let dir = Scratch::new();
    for root in ["base", "left", "right"] {
        write(
            &dir,
            &format!("{root}/Word.toml"),
            "[workspace]\nmembers = [\"crates/*\"]\n",
        );
        write(
            &dir,
            &format!("{root}/crates/app/Word.toml"),
            &APP.replace("main.word", "src/main.word"),
        );
        write(
            &dir,
            &format!("{root}/crates/app/src/main.word"),
            r#"extern "C" fn probe(n: i64) -> i64 eff { ffi };
fn main() -> i64 eff { ffi } { ret probe(1); }"#,
        );
    }
    let json = agent(
        &dir,
        &[
            "ws",
            "parallel-merge",
            "base",
            "left",
            "right",
            "-o",
            "ws/merged",
            "--target=linux-x64",
        ],
        0,
    );
    let calls = json.split_once(r#""ffi_calls": ["#).unwrap().1;
    assert!(
        !json.contains(".word-merge.staging")
            && calls
                .replace("\\\\", "/")
                .contains(r#""file": "ws/merged/crates/app/src/main.word""#),
        "{json}"
    );
    assert!(dir.0.join("ws/merged/crates/app/src/main.word").is_file());
}

#[test]
fn workspace_diagnostics_have_one_payload_per_error() {
    let dir = Scratch::new();
    write(&dir, "Word.toml", APP);
    write(
        &dir,
        "main.word",
        "fn a() -> i64 ens ret == 1 { ret 0; } fn main() -> i64 ens ret == 2 { ret 0; }",
    );
    for cmd in ["verify", "build"] {
        let json = agent(&dir, &["ws", cmd, "."], 1);
        assert_eq!(
            json.matches(r#""code": "E_POSTCOND_FAIL""#).count(),
            2,
            "{json}"
        );
        assert!(json.contains(r#""diagnostic_indices": [0, 1]"#), "{json}");
    }
}

#[test]
fn warm_receipts_survive_equivalent_flag_spellings() {
    let dir = Scratch::new();
    for root in ["base", "app"] {
        write(&dir, &format!("{root}/Word.toml"), APP);
        write(
            &dir,
            &format!("{root}/main.word"),
            "fn main() -> i64 { ret 0; }",
        );
    }
    agent(
        &dir,
        &["ws", "verify", "app", "--spec-lock=base", "--jobs=1"],
        0,
    );
    let hit = agent(
        &dir,
        &["ws", "verify", "--jobs=2", "--spec-lock", "base", "app"],
        0,
    );
    assert!(hit.contains(r#""verify_us": 0,"#), "{hit}");
    agent(&dir, &["ws", "audit", "app", "--target=linux-x64"], 0);
    let audit = agent(&dir, &["ws", "audit", "--target", "linux-x64", "app"], 0);
    assert!(
        audit.contains(r#""functions": 1, "cache_hits": 1"#),
        "{audit}"
    );
}
