mod support;

use std::fs;
use std::io::{BufRead, BufReader};
use std::path::Path;
use std::process::{Command, Stdio};
use support::Scratch;

const APP: &str =
    "[package]\nname = \"app\"\nkind = \"bin\"\nentry = \"main.word\"\ndeps = [\"std-base\"]\n";
const LIB: &str = "kit/crates/std-base/lib.word";
const MAC: &str = "--target=macos-arm64";
const LINUX: &str = "--target=linux-x64";

fn write(dir: &Scratch, path: &str, text: &str) {
    let path = dir.0.join(path);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, text).unwrap();
}

fn command(dir: &Scratch, args: &[&str]) -> Command {
    let mut cmd = dir.wordc(args);
    cmd.env_remove("WORD_STD")
        .env("WORD_CACHE_DIR", dir.0.join("cache"));
    cmd
}

fn agent(dir: &Scratch, args: &[&str], exit: i32) -> (String, String) {
    let out = command(dir, args).arg("--format=agent").output().unwrap();
    assert_eq!(out.status.code(), Some(exit), "{args:?}: {out:?}");
    let json = String::from_utf8(out.stdout).unwrap();
    assert_eq!(json.lines().count(), 1, "{json}");
    (json, String::from_utf8(out.stderr).unwrap())
}

fn seed(dir: &Scratch) {
    write(
        dir,
        "kit/Word.toml",
        "[workspace]\nmembers = [\"crates/*\"]\n",
    );
    write(
        dir,
        "kit/crates/std-base/Word.toml",
        "[package]\nname = \"std-base\"\nkind = \"lib\"\nentry = \"lib.word\"\n",
    );
    write(dir, LIB, "pub fn value() -> i64 ens ret == 7 { ret 7; }");
    agent(dir, &["ws", "verify", "kit", "--seed-std-cache", MAC], 0);
}

#[test]
fn seed_advisories_follow_target_sources_and_reseeding() {
    let dir = Scratch::new();
    seed(&dir);
    write(&dir, "app/Word.toml", APP);
    let app = "use std_base::*; fn main() -> i64 ens ret == 7 { ret value(); }";
    write(&dir, "app/main.word", app);
    let verify = |target: &str, exit, code: &str| {
        for cmd in [&["verify", "app/main.word"][..], &["ws", "verify", "app"]] {
            let args = [cmd, &["--std=kit", target, "--deny-warnings"]].concat();
            let (json, err) = agent(&dir, &args, exit);
            assert!(
                json.contains(if exit == 0 {
                    r#""status": "proven""#
                } else {
                    r#""status": "rejected""#
                }),
                "{json}"
            );
            if code.is_empty() {
                assert!(
                    err.is_empty() && json.contains(r#""warnings": []"#),
                    "{err} {json}"
                );
            } else {
                let reason = if target == MAC {
                    "compiler/sources"
                } else {
                    "does not contain target 'linux-x64'"
                };
                assert!(
                    err.starts_with(&format!("warning[{code}]")) && err.lines().count() == 1,
                    "{err}"
                );
                assert!(
                    json.contains(&format!(r#""warnings": [{{"code": "{code}""#)),
                    "{json}"
                );
                for output in [&json, &err] {
                    assert!(
                        output.contains(reason)
                            && output.contains(&format!("--seed-std-cache {target}")),
                        "{output}"
                    );
                    assert!(!output.contains("E_WARNINGS_DENIED"), "{output}");
                }
            }
        }
    };
    verify(MAC, 0, "");
    write(&dir, LIB, "pub fn value() -> i64 ens ret == 7 { ret 7; }\n");
    verify(MAC, 0, "");
    write(
        &dir,
        LIB,
        "pub fn value() -> i64 ens ret == 7 { ret 3 + 4; }",
    );
    for _ in 0..2 {
        verify(MAC, 0, "W_STD_SEED_MISMATCH");
        verify(LINUX, 0, "W_TARGET_SEED_MISS");
    }
    write(&dir, "app/main.word", &app.replace("== 7", "== 8"));
    let mut child = command(
        &dir,
        &[
            "verify",
            "app/main.word",
            "--std=kit",
            MAC,
            "--format=agent",
            "--no-user-cache",
        ],
    )
    .stderr(Stdio::piped())
    .stdout(Stdio::piped())
    .spawn()
    .unwrap();
    let mut lines = BufReader::new(child.stderr.take().unwrap()).lines();
    let first = lines.next().unwrap().unwrap();
    assert!(
        first.starts_with("warning[W_STD_SEED_MISMATCH]") && first.contains("std-base"),
        "{first}"
    );
    let output = child.wait_with_output().unwrap();
    assert_eq!(output.status.code(), Some(1));
    assert!(lines.next().is_none());
    assert!(String::from_utf8(output.stdout)
        .unwrap()
        .contains("W_STD_SEED_MISMATCH"));
    verify(MAC, 1, "W_STD_SEED_MISMATCH");
    verify(LINUX, 1, "W_TARGET_SEED_MISS");
    write(&dir, "app/main.word", app);
    agent(&dir, &["ws", "verify", "kit", "--seed-std-cache", MAC], 0);
    verify(MAC, 0, "");
}

#[test]
fn partial_synthetic_repairs_format_and_scope_both_effects() {
    let dir = Scratch::new();
    let std = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../std/word-std")
        .canonicalize()
        .unwrap();
    let flag = format!("--std={}", std.display());
    let source = r#"fn divide(a:i64,b:i64)->i64{return a / b;}
fn main(){let xs: Vec<i64> = Vec::new();println!("hi");}"#;
    write(&dir, "main.word", source);
    let (json, _) = agent(&dir, &["fix", "main.word", &flag], 1);
    assert!(
        json.contains(r#""status": "partial""#)
            && json.contains("E_DIV_BY_ZERO")
            && !json.contains("E_EFFECT_DENIED"),
        "{json}"
    );
    let text = fs::read_to_string(dir.0.join("main.word")).unwrap();
    assert!(
        text.contains("fn main() eff { mem, io }") || text.contains("fn main() eff { io, mem }"),
        "{text}"
    );
    assert!(
        text.contains("fn divide(a: i64, b: i64) -> i64 {")
            && text.contains("vec_new()")
            && text.contains("io.println"),
        "{text}"
    );
    let fmt = command(&dir, &["fmt", "--check", "main.word"])
        .output()
        .unwrap();
    assert!(fmt.status.success(), "{fmt:?}");
}

#[test]
fn nested_synthetic_constructors_only_affect_their_owners() {
    let dir = Scratch::new();
    let std = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../std/word-std")
        .canonicalize()
        .unwrap();
    let source = r#"fn divide(a:i64,b:i64)->i64{return a / b;}
fn branch(){if false {} else {while false {match true { true => {let xs = vec![1,2];}, false => {}, }}}}
fn string(){if true {let s=String::new();}}
fn table(){let m:HashMap<i64,i64> = map_new();}
fn text(){let s=string_from_str(slice.from_str("abc"));}
fn main() eff { io } {let mut ys=Vec::new();ys.push(1);println!("hi");}"#;
    write(&dir, "main.word", source);
    let (json, _) = agent(
        &dir,
        &["fix", "main.word", &format!("--std={}", std.display())],
        1,
    );
    assert!(
        json.contains(r#""status": "partial""#) && !json.contains("E_EFFECT_DENIED"),
        "{json}"
    );
    let text = fs::read_to_string(dir.0.join("main.word")).unwrap();
    for expected in [
        "fn branch() eff { mem }",
        "fn string() eff { mem }",
        "fn table() eff { mem }",
        "fn text() eff { mem }",
        "fn main() eff { io, mem }",
        "vec_new::<i64>()",
        "string_new()",
        "xs.push(2)",
    ] {
        assert!(text.contains(expected), "{expected}: {text}");
    }
}

fn tamper(dir: &Scratch, file: &str, old: &str, new: &str) {
    let path = dir.0.join(file);
    let before = fs::read_to_string(&path).unwrap();
    let after = before.replacen(old, new, 1);
    assert_eq!(before.len(), after.len());
    assert_eq!(
        before
            .bytes()
            .zip(after.bytes())
            .filter(|(a, b)| a != b)
            .count(),
        1
    );
    let modified = fs::metadata(&path).unwrap().modified().unwrap();
    fs::write(&path, after).unwrap();
    fs::File::options()
        .write(true)
        .open(&path)
        .unwrap()
        .set_modified(modified)
        .unwrap();
    assert_eq!(fs::metadata(path).unwrap().modified().unwrap(), modified);
}

#[test]
fn warm_receipts_bind_candidate_baseline_and_manifest_bytes() {
    let dir = Scratch::new();
    seed(&dir);
    for name in ["base", "app"] {
        write(&dir, &format!("{name}/Word.toml"), APP);
        write(
            &dir,
            &format!("{name}/main.word"),
            "use std_base::*; fn main() -> i64 ens ret >= 0 { ret value(); }",
        );
    }
    let lock = ["ws", "verify", "app", "--std=kit", MAC, "--spec-lock=base"];
    let audit = ["ws", "audit", "app", "--std=kit", MAC];
    let checked = [&audit[..], &["--verify"]].concat();
    let modes = [&lock[..], &audit, &checked];
    agent(&dir, &lock[..5], 0);
    let cache = dir.0.join("cache").join(word_hash::DOMAIN_PROOF);
    let records = || {
        fs::read_dir(&cache)
            .unwrap()
            .map(|item| {
                let item = item.unwrap();
                (
                    item.file_name(),
                    item.metadata().unwrap().modified().unwrap(),
                )
            })
            .collect::<std::collections::BTreeMap<_, _>>()
    };
    let before = records();
    assert!(!before.is_empty());
    for args in modes.into_iter().cycle().take(modes.len() * 2) {
        let (warm, _) = agent(&dir, args, 0);
        if args == lock {
            assert!(warm.contains(r#""verify_us": 0,"#), "{warm}");
        }
        assert!(
            warm.contains(r#""cache_hits": 2"#) && warm.contains(r#""fresh_queries": 0"#),
            "{warm}"
        );
        assert_eq!(before, records());
    }
    tamper(&dir, "app/main.word", ">= 0", ">= 8");
    assert!(agent(&dir, &lock, 1).0.contains("E_POSTCOND"));
    assert!(agent(&dir, &checked, 1).0.contains("E_POSTCOND"));
    assert!(agent(&dir, &audit, 0)
        .0
        .contains(r#""proofs_checked": false"#));
    tamper(&dir, "app/main.word", ">= 8", ">= 0");
    tamper(&dir, "base/main.word", ">= 0", ">= 8");
    assert!(agent(&dir, &lock, 1).0.contains("E_SPEC_WEAKENED"));
    tamper(&dir, "base/main.word", ">= 8", ">= 0");
    tamper(&dir, "app/main.word", "ret value()", "ret value(]");
    for args in modes {
        assert!(agent(&dir, args, 2).0.contains("E_PARSE"));
    }
    tamper(&dir, "app/main.word", "ret value(]", "ret value()");
    tamper(&dir, "app/Word.toml", "main.word", "maix.word");
    for args in modes {
        assert!(agent(&dir, args, 2).0.contains(r#""ok": false"#));
    }
}
