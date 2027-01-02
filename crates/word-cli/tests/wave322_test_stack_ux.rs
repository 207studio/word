mod support;

use std::fs;
use std::path::Path;
use support::Scratch;

fn write(dir: &Scratch, name: &str, source: &str) {
    let path = dir.0.join(name);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, source).unwrap();
}

fn run(dir: &Scratch, args: &[&str], exit: i32) -> String {
    let mut command = dir.wordc(args);
    command.env("WORD_CACHE_DIR", dir.0.join("cache")).env(
        "WORD_STD",
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../std/word-std")
            .canonicalize()
            .unwrap(),
    );
    if args[0] != "run" {
        command.arg("--format=agent");
    }
    let result = command.output().unwrap();
    assert_eq!(result.status.code(), Some(exit), "{args:?} {result:?}");
    if args.contains(&"--leak-check") {
        let stderr = String::from_utf8_lossy(&result.stderr);
        assert!(
            stderr.lines().any(|line| line == "live_heap_blocks=0"),
            "{stderr}"
        );
    }
    String::from_utf8(result.stdout).unwrap()
}

#[test]
fn bounded_recursion_charges_each_step_in_the_component() {
    let dir = Scratch::new();
    let verify = |source: &str, exit| {
        write(&dir, "stack.word", source);
        run(&dir, &["verify", "stack.word"], exit)
    };
    let direct =
        "fn f(n:i64)->i64 req 0<=n && n<=10000000 dec n { if n==0 { ret 0; } ret f(n-1); }";
    let pair = format!(
        "{} {}",
        direct.replace("ret f(", "ret g("),
        direct.replace("fn f(", "fn g(")
    );
    for source in [
        direct.to_string(),
        pair.clone(),
        pair.replace(
            "i64)->i64 req 0<=n && n<=10000000",
            "i64{0..=10000000})->i64",
        ),
    ] {
        let json = verify(&source, 1);
        assert!(json.contains("E_STACK_FRAME_LIMIT") && json.contains("estimated recursive stack usage of `f` (~80000008 bytes) exceeds portable 7 MiB stack limit"), "{json}");
    }
    verify(&pair.replace("10000000", "64"), 0);
    let json = verify("fn large() { let a=[0;917505]; }", 1);
    assert!(json.contains("static stack frame of `large`"), "{json}");
}

#[test]
fn nested_output_preserves_borrowed_and_temporary_payloads() {
    let dir = Scratch::new();
    write(
        &dir,
        "main.word",
        r#"use std_core::*; use std_collections::*;
fn main() -> i64 eff { mem, io } {
    io.println(Option::Some(Option::Some(42)));
    let a: Option<Result<String, i64>> = .Some(.Ok(f"hello"));
    let b: Result<Option<bool>, i64> = .Ok(.Some(true));
    let c: Result<i64, Option<String>> = .Err(.Some(f"bad"));
    let d: Option<Option<Option<Option<i64>>>> = .Some(.Some(.Some(.None)));
    io.print(a); io.println(f" {a} {b} {c} {d}");
    io.println(c);
    io.println(Option::Some(Result::Ok(f"temp")));
    ret 0;
}"#,
    );
    let expected = "Some(Some(42))\nSome(Ok(hello)) Some(Ok(hello)) Ok(Some(true)) Err(Some(bad)) Some(Some(Some(None)))\nErr(Some(bad))\nSome(Ok(temp))\n";
    assert_eq!(
        run(&dir, &["run", "main.word", "--interp", "--leak-check"], 0),
        expected
    );
    #[cfg(unix)]
    assert_eq!(run(&dir, &["run", "main.word"], 0), expected);
}

#[test]
fn fix_specializes_empty_vectors_from_pushes() {
    let dir = Scratch::new();
    write(
        &dir,
        "main.word",
        r#"use std_collections::*;
fn main() eff { mem } {
    let v = Vec::new(); v.push(string_new());
    let w = Vec::new(); w.push(f"hi");
    let x = Vec::new(); x.push(true);
    let y = Vec::new(); y.push(string_from_str("ok"));
}"#,
    );
    run(&dir, &["fix", "main.word", "--budget-ms=600000"], 0);
    let fixed = fs::read_to_string(dir.0.join("main.word")).unwrap();
    assert_eq!(fixed.matches("vec_new::<String>()").count(), 3, "{fixed}");
    assert!(fixed.contains("vec_new::<bool>()"), "{fixed}");
    run(&dir, &["verify", "main.word", "--no-cache"], 0);
}

#[cfg(unix)]
fn binaries(dir: &Scratch) -> Vec<std::path::PathBuf> {
    fs::read_dir(dir.0.join("cache/WORD_TEST_BIN_1"))
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_none())
        .collect()
}

#[cfg(unix)]
#[test]
fn warm_test_reuses_the_executable_but_still_runs_cases_and_checks_inputs() {
    use std::os::unix::fs::{symlink, MetadataExt};
    let dir = Scratch::new();
    write(&dir, "helper.word", "fn value()->i64 { ret 0; }");
    let source = "import \"helper.word\"\nfn test_value()->i64 { ret value(); }";
    write(&dir, "app.word", source);
    let args = ["test", "app.word"];
    for flag in ["--no-user-cache", "--no-cache"] {
        run(&dir, &["test", "app.word", flag], 0);
        assert!(!dir.0.join("cache/WORD_TEST_BIN_1").exists());
    }
    run(&dir, &args, 0);
    let path = binaries(&dir).pop().unwrap();
    let original = path.metadata().unwrap();
    assert_eq!(original.mode() & 0o777, 0o755);
    let warm = run(&dir, &args, 0);
    assert!(
        warm.contains("\"fresh_queries\": 0") && warm.contains("\"passed\": 1"),
        "{warm}"
    );
    assert_eq!(original.ino(), path.metadata().unwrap().ino());
    for flag in ["--filter=value", "--filter=test_value", "--release"] {
        run(&dir, &["test", "app.word", flag], 0);
    }
    assert_eq!(binaries(&dir).len(), 4);
    fs::write(&path, "invalid").unwrap();
    run(&dir, &args, 0);
    assert_ne!(fs::read(&path).unwrap(), b"invalid");
    let target = dir.0.join("unrelated");
    fs::rename(&path, &target).unwrap();
    fs::write(&target, "unchanged").unwrap();
    symlink(&target, &path).unwrap();
    run(&dir, &args, 0);
    assert!(path.is_symlink());
    assert_eq!(fs::read(&target).unwrap(), b"unchanged");
    write(&dir, "helper.word", "fn value()->i64 { ret 1; }");
    assert!(run(&dir, &args, 1).contains("\"failed\": 1"));
    write(&dir, "app.word", &source.replace("ret value()", "ret 0"));
    run(&dir, &args, 0);
    assert_eq!(binaries(&dir).len(), 6);
    write(
        &dir,
        "app.word",
        &source.replace("{ ret value()", "ens ret==0 { ret 0"),
    );
    run(&dir, &args, 0);
    assert_eq!(binaries(&dir).len(), 7);
    write(
        &dir,
        "app.word",
        &source.replace("{ ret", "ens ret==0 { ret"),
    );
    assert!(run(&dir, &args, 1).contains("E_POSTCOND"));
    assert_eq!(binaries(&dir).len(), 7);
}

#[cfg(unix)]
#[test]
fn std_inputs_invalidate_the_binary_and_symlinked_cache_directories_are_skipped() {
    use std::os::unix::fs::symlink;
    let dir = Scratch::new();
    write(
        &dir,
        "kit/Word.toml",
        "[workspace]\nmembers = [\"crates/*\"]\n",
    );
    write(
        &dir,
        "kit/crates/std-demo/Word.toml",
        "[package]\nname = \"std-demo\"\nkind = \"lib\"\n",
    );
    let lib = "kit/crates/std-demo/src/lib.word";
    write(&dir, lib, "pub fn answer()->i64 { ret 0; }");
    write(
        &dir,
        "app.word",
        "use std_demo::answer\nfn test_std()->i64 { ret answer(); }",
    );
    let args = ["test", "app.word", "--std=kit"];
    run(&dir, &args, 0);
    assert_eq!(binaries(&dir).len(), 1);
    write(&dir, lib, "pub fn answer()->i64 { ret 1; }");
    assert!(run(&dir, &args, 1).contains("\"failed\": 1"));
    assert_eq!(binaries(&dir).len(), 2);
    let cache = dir.0.join("cache/WORD_TEST_BIN_1");
    let other = dir.0.join("other");
    fs::rename(&cache, &other).unwrap();
    symlink(&other, &cache).unwrap();
    write(&dir, lib, "pub fn answer()->i64 { ret 2; }");
    assert!(run(&dir, &args, 1).contains("\"failed\": 1"));
    assert_eq!(binaries(&dir).len(), 2);
}

#[cfg(unix)]
#[test]
fn workspace_key_includes_manifest_and_dependency_contents() {
    use std::os::unix::fs::MetadataExt;
    let dir = Scratch::new();
    let manifest = "[workspace]\nmembers = [\"crates/*\"]\n";
    write(&dir, "Word.toml", manifest);
    write(
        &dir,
        "crates/app/Word.toml",
        "[package]\nname = \"app\"\nkind = \"lib\"\ndeps = [\"dep\"]\n",
    );
    write(
        &dir,
        "crates/dep/Word.toml",
        "[package]\nname = \"dep\"\nkind = \"lib\"\n",
    );
    write(
        &dir,
        "crates/app/src/lib.word",
        "use dep::value\nfn test_ok()->i64 { ret value(); }",
    );
    write(
        &dir,
        "crates/dep/src/lib.word",
        "pub fn value()->i64 { ret 0; }",
    );
    let args = ["test", "."];
    run(&dir, &args, 0);
    let path = binaries(&dir).pop().unwrap();
    let original = path.metadata().unwrap();
    run(&dir, &args, 0);
    assert_eq!(original.ino(), path.metadata().unwrap().ino());
    write(&dir, "Word.toml", &format!("{manifest}\n"));
    run(&dir, &args, 0);
    assert_eq!(binaries(&dir).len(), 2);
    write(
        &dir,
        "crates/dep/src/lib.word",
        "pub fn value()->i64 { ret 2; }",
    );
    assert!(run(&dir, &args, 1).contains("\"failed\": 1"));
    assert_eq!(binaries(&dir).len(), 3);
}
