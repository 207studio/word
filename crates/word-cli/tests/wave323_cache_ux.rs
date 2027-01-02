mod support;

use std::fs;
use support::Scratch;

fn write(dir: &Scratch, name: &str, source: &str) {
    let path = dir.0.join(name);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, source).unwrap();
}

fn run(dir: &Scratch, args: &[&str], exit: i32) -> String {
    let result = dir
        .wordc(args)
        .arg("--format=agent")
        .env_remove("WORD_STD")
        .env("WORD_CACHE_DIR", dir.0.join("cache"))
        .output()
        .unwrap();
    assert_eq!(result.status.code(), Some(exit), "{args:?} {result:?}");
    String::from_utf8(result.stdout).unwrap()
}

fn field<'a>(json: &'a str, key: &str) -> &'a str {
    json.split_once(&format!(r#""{key}": "#))
        .unwrap_or_else(|| panic!("{json}"))
        .1
        .split([',', '}'])
        .next()
        .unwrap()
}

fn count(json: &str, key: &str) -> usize {
    field(json, key).parse().unwrap()
}

fn kit(dir: &Scratch) {
    write(
        dir,
        "kit/Word.toml",
        "[workspace]\nmembers = [\"crates/*\"]\n",
    );
    for (name, deps) in [("std-core", "[]"), ("std-demo", "[\"std-core\"]")] {
        write(
            dir,
            &format!("kit/crates/{name}/Word.toml"),
            &format!("[package]\nname = \"{name}\"\nkind = \"lib\"\ndeps = {deps}\n"),
        );
    }
    write(
        dir,
        "kit/crates/std-demo/src/lib.word",
        "use std_core::*; pub fn answer()->i64 ens ret == 0 { ret value0(); }",
    );
    let core: String = (0..20)
        .map(|i| format!("pub fn value{i}()->i64 ens ret == {i} {{ ret {i}; }}\n"))
        .collect();
    write(dir, CORE, &core);
}

const CORE: &str = "kit/crates/std-core/src/lib.word";

#[test]
fn edited_seed_reuses_only_matching_units() {
    let dir = Scratch::new();
    kit(&dir);
    let old = fs::read_to_string(dir.0.join(CORE)).unwrap();
    write(
        &dir,
        CORE,
        &format!("{old}pub fn identity<T>(own value:T)->T {{ ret value; }}"),
    );
    let seeded = run(&dir, &["ws", "verify", "kit", "--seed-std-cache"], 0);
    let target = field(&seeded, "target").trim_matches('"');
    let core = fs::read_to_string(dir.0.join(CORE)).unwrap();
    write(&dir, CORE, &core.replace("ret 0;", "ret 1 - 1;"));
    let verify = || {
        run(
            &dir,
            &["ws", "verify", "kit", "--std=kit", "--no-user-cache"],
            0,
        )
    };
    let edited = verify();
    assert!(edited.contains("W_STD_SEED_MISMATCH"), "{edited}");
    assert_eq!(count(&edited, "functions"), 22, "{edited}");
    assert_eq!(count(&edited, "cache_hits"), 21, "{edited}");
    assert!(count(&edited, "fresh_queries") < 5, "{edited}");
    let key = word_hash::record::digest("WORD_LIBRARY_UNITS_3", &[target.as_bytes(), b"std-core"]);
    let bundle = dir
        .0
        .join("kit/.wordcache")
        .join(word_hash::DOMAIN_PROOF)
        .join(format!("{key}.v3"));
    let mut bytes = fs::read(&bundle).unwrap();
    let pos = bytes.len() / 2;
    bytes[pos] ^= 1;
    fs::write(&bundle, bytes).unwrap();
    let invalid = verify();
    assert_eq!(count(&invalid, "cache_hits"), 1, "{invalid}");
    assert!(
        count(&invalid, "fresh_queries") > count(&edited, "fresh_queries"),
        "{invalid}"
    );
    write(&dir, CORE, &core.replace("ret 0;", "ret 1;"));
    assert!(run(
        &dir,
        &["ws", "verify", "kit", "--std=kit", "--no-user-cache"],
        1
    )
    .contains("E_POSTCOND"));
}

#[test]
fn tuple_and_variant_diagnostics() {
    let dir = Scratch::new();
    for source in [
        "fn f(){ let t: (u8,i64) = (1.5,1); }",
        "fn f(){ let t: (i64,i64) = (1,2,3); }",
        "enum E { A(i64,i64) } fn f(){ let e = E::A(1,2,3); }",
        "enum E<T> { A(T) } fn f(){ let e:E<i64> = E::A; }",
        "enum E { A } fn f(){ let e = E::A(1); }",
    ] {
        write(&dir, "main.word", source);
        let json = run(&dir, &["verify", "main.word"], 1);
        assert!(
            json.contains(r#""code": "E_TYPE_MISMATCH""#),
            "{source} {json}"
        );
    }
}

#[test]
fn repairs_fields_borrows_and_string_literals() {
    let dir = Scratch::new();
    write(
        &dir,
        "kit/Word.toml",
        "[workspace]\nmembers = [\"crates/*\"]\n",
    );
    write(
        &dir,
        "kit/crates/std-collections/Word.toml",
        "[package]\nname = \"std-collections\"\nkind = \"lib\"\n",
    );
    write(&dir, "kit/crates/std-collections/src/lib.word",
        "pub struct String { len: i64 } pub fn string_from_str(view data: Slice<u8>) -> String eff { mem } { ret String { len: slice.len(data) }; }");
    write(
        &dir,
        "app.word",
        r#"use std_collections::*;
struct A { pub x: i64, pub y: i64 }
fn f(x: &i64, y: &String) {}
fn main() { let s = String::from("a"); }"#,
    );
    run(
        &dir,
        &["fix", "app.word", "--std=kit", "--budget-ms=600000"],
        0,
    );
    let fixed = fs::read_to_string(dir.0.join("app.word")).unwrap();
    for text in ["view x: i64", "view y: String", "string_from_str(\"a\")"] {
        assert!(fixed.contains(text), "{fixed}");
    }
    assert!(!fixed.contains("pub"), "{fixed}");
    run(&dir, &["verify", "app.word", "--std=kit"], 0);
}

#[cfg(unix)]
fn warm(dir: &Scratch, args: &[&str], passed: usize) -> String {
    let json = run(dir, args, 0);
    assert_eq!(field(&json, "binary_cache_hit"), "true", "{json}");
    assert_eq!(
        count(&json, "functions"),
        count(&json, "cache_hits"),
        "{json}"
    );
    assert_eq!(count(&json, "fresh_queries"), 0);
    assert_eq!(count(&json, "passed"), passed);
    assert!(json.contains("\"timings_ms\": {"));
    for key in ["cache", "verify", "build", "exec", "total"] {
        let timing = field(&json, key).parse::<f64>().unwrap();
        if matches!(key, "verify" | "build") {
            assert_eq!(timing, 0.0, "{json}");
        } else {
            assert!(timing > 0.0, "{json}");
        }
    }
    json
}

#[cfg(unix)]
#[test]
fn std_receipt_replays_proofs_and_checks_every_input() {
    use std::os::unix::fs::{symlink, PermissionsExt};
    let dir = Scratch::new();
    kit(&dir);
    run(&dir, &["ws", "verify", "kit", "--seed-std-cache"], 0);
    write(
        &dir,
        "app.word",
        "use std_demo::*; fn test_std()->i64 { ret answer(); }",
    );
    let args = ["test", "app.word", "--std=kit"];
    let cold = run(&dir, &args, 0);
    assert_eq!(field(&cold, "binary_cache_hit"), "false");
    let second = run(&dir, &args, 0);
    let replay = warm(&dir, &args, 1);
    assert_eq!(
        second.split_once("\"warnings\":").unwrap().1,
        replay.split_once("\"warnings\":").unwrap().1
    );
    let receipts = dir.0.join("cache/WORD_TEST_RECEIPT_1");
    let path = fs::read_dir(&receipts)
        .unwrap()
        .next()
        .unwrap()
        .unwrap()
        .path();
    assert_eq!(path.extension().unwrap(), "v1");
    assert_eq!(
        receipts.metadata().unwrap().permissions().mode() & 0o777,
        0o700
    );
    assert_eq!(path.metadata().unwrap().permissions().mode() & 0o777, 0o600);
    let mut bytes = fs::read(&path).unwrap();
    for flag in ["--no-cache", "--no-user-cache"] {
        let result = run(&dir, &[&args[..], &[flag]].concat(), 0);
        assert_eq!(field(&result, "binary_cache_hit"), "false");
        assert_eq!(fs::read(&path).unwrap(), bytes);
    }
    let miss = || {
        let json = run(&dir, &args, 0);
        assert!(
            field(&json, "verify").parse::<f64>().unwrap() > 0.0,
            "{json}"
        );
    };
    bytes[12] ^= 1;
    fs::write(&path, bytes).unwrap();
    miss();
    warm(&dir, &args, 1);
    fs::set_permissions(&path, fs::Permissions::from_mode(0o644)).unwrap();
    miss();
    fs::set_permissions(&path, fs::Permissions::from_mode(0o600)).unwrap();
    let saved = dir.0.join("saved");
    fs::rename(&path, &saved).unwrap();
    symlink(&saved, &path).unwrap();
    miss();
    assert!(path.is_symlink());
    fs::rename(&saved, &path).unwrap();
    let bin = fs::read_dir(dir.0.join("cache/WORD_TEST_BIN_1"))
        .unwrap()
        .map(|e| e.unwrap().path())
        .find(|p| p.extension().is_none())
        .unwrap();
    fs::write(&bin, "invalid").unwrap();
    let rebuilt = run(&dir, &args, 0);
    assert_eq!(field(&rebuilt, "binary_cache_hit"), "false");
    warm(&dir, &args, 1);
    for name in ["kit/Word.toml", "kit/crates/std-demo/Word.toml", CORE] {
        let path = dir.0.join(name);
        let original = fs::read_to_string(&path).unwrap();
        write(&dir, name, &format!("{original}\n"));
        miss();
        warm(&dir, &args, 1);
    }
    let src = fs::read_to_string(dir.0.join(CORE)).unwrap();
    write(&dir, CORE, &src.replace("ret 0;", "ret 1;"));
    assert!(run(&dir, &args, 1).contains("E_POSTCOND"));
}

#[cfg(unix)]
#[test]
fn directory_receipts_check_membership_and_execute_all_suites() {
    let dir = Scratch::new();
    write(
        &dir,
        "project/Word.toml",
        "[workspace]\nmembers = [\"crates/*\"]\n",
    );
    for name in ["first", "second"] {
        write(
            &dir,
            &format!("project/crates/{name}/Word.toml"),
            &format!("[package]\nname = \"{name}\"\nkind = \"lib\"\n"),
        );
        write(
            &dir,
            &format!("project/crates/{name}/src/lib.word"),
            &format!("fn test_{name}() {{}}"),
        );
    }
    let args = ["test", "project"];
    run(&dir, &args, 0);
    run(&dir, &args, 0);
    warm(&dir, &args, 2);
    write(
        &dir,
        "project/crates/first/src/new.word",
        "fn test_new()->i64 { ret 2; }",
    );
    let new = run(&dir, &args, 1);
    assert_eq!(count(&new, "passed"), 2);
    assert_eq!(count(&new, "failed"), 1);
}

#[cfg(unix)]
#[test]
fn loose_files_check_imports_even_with_unchanged_timestamps() {
    let dir = Scratch::new();
    write(&dir, "helper.word", "fn answer()->i64 { ret 0; }");
    write(
        &dir,
        "suite.word",
        "import \"helper.word\"\nfn test_value()->i64 { ret answer(); }",
    );
    let args = ["test", "suite.word"];
    run(&dir, &args, 0);
    run(&dir, &args, 0);
    warm(&dir, &args, 1);
    let path = dir.0.join("helper.word");
    let stamp = path.metadata().unwrap().modified().unwrap();
    write(&dir, "helper.word", "fn answer()->i64 { ret 1; }");
    fs::File::options()
        .write(true)
        .open(&path)
        .unwrap()
        .set_modified(stamp)
        .unwrap();
    assert_eq!(count(&run(&dir, &args, 1), "failed"), 1);
}

#[test]
fn audit_only_counts_reused_audit_coverage() {
    let dir = Scratch::new();
    kit(&dir);
    run(&dir, &["ws", "verify", "kit", "--seed-std-cache"], 0);
    let plain = run(
        &dir,
        &["ws", "audit", "kit", "--std=kit", "--no-user-cache"],
        0,
    );
    assert_eq!(field(&plain, "proofs_checked"), "false");
    assert_eq!(count(&plain, "cache_hits"), 0);
    let checked = run(&dir, &["ws", "audit", "kit", "--std=kit", "--verify"], 0);
    assert_eq!(field(&checked, "proofs_checked"), "true");
    assert_eq!(count(&checked, "functions"), count(&plain, "functions"));
}

#[cfg(unix)]
#[test]
fn std_verify_reports_tuple_arity_as_a_type_error() {
    let dir = Scratch::new();
    kit(&dir);
    write(
        &dir,
        "main.word",
        "use std_demo::*; fn main() { let t: (i64, i64) = (1, 2, 3); }",
    );
    let json = run(&dir, &["verify", "main.word", "--std=kit"], 1);
    assert!(field(&json, "file").ends_with("main.word\""), "{json}");
    assert_eq!(field(&json, "line"), "1");
    assert_eq!(field(&json, "col"), "50");
    assert!(
        json.contains(r#""code": "E_TYPE_MISMATCH""#)
            && json.contains("tuple arity 3")
            && !json.contains("E_UNRESOLVED_SYMBOL"),
        "{json}"
    );
}

#[test]
fn workspace_test_reports_tuple_arity_as_a_type_error() {
    let dir = Scratch::new();
    write(
        &dir,
        "Word.toml",
        "[package]\nname = \"app\"\nkind = \"lib\"\n",
    );
    write(
        &dir,
        "src/lib.word",
        "fn test_pair(){ let t: (i64,i64) = (1,2,3); }",
    );
    let json = run(&dir, &["test", "."], 1);
    assert!(
        json.contains(r#""code": "E_TYPE_MISMATCH""#) && !json.contains("E_UNRESOLVED_SYMBOL"),
        "{json}"
    );
}

#[cfg(unix)]
#[test]
fn replay_runs_the_selected_cases_again_with_current_environment() {
    let dir = Scratch::new();
    write(
        &dir,
        "suite.word",
        r#"fn test_first() eff { os, io } { io.println(os.env("WORD_CASE_VALUE")); }
fn test_second() eff { os, io } { io.println(os.env("WORD_TEST_INDEX")); }"#,
    );
    let args = ["test", "suite.word", "--release", "--runtime-checks"];
    run(&dir, &args, 0);
    run(&dir, &args, 0);
    for value in ["first-run", "next-run"] {
        let output = dir
            .wordc(&args)
            .arg("--format=agent")
            .env_remove("WORD_STD")
            .env("WORD_CACHE_DIR", dir.0.join("cache"))
            .env("WORD_CASE_VALUE", value)
            .output()
            .unwrap();
        assert!(output.status.success(), "{output:?}");
        let json = String::from_utf8(output.stdout).unwrap();
        assert!(
            json.contains(value) && json.contains(r#""stdout": "2\n""#),
            "{json}"
        );
        assert_eq!(count(&json, "passed"), 2);
        assert_eq!(count(&json, "verify"), 0);
        assert_eq!(field(&json, "binary_cache_hit"), "true");
    }
    let filtered = [&args[..], &["--filter=second"]].concat();
    let json = run(&dir, &filtered, 0);
    assert_eq!(count(&json, "passed"), 1);
    assert!(json.contains(r#""stdout": "1\n""#), "{json}");
    assert_eq!(field(&json, "binary_cache_hit"), "false");
}
