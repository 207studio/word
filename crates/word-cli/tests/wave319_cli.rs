mod support;

use std::fs;
use std::path::Path;
use support::Scratch;

fn write(dir: &Scratch, path: &str, text: &str) {
    let file = dir.0.join(path);
    fs::create_dir_all(file.parent().unwrap()).unwrap();
    fs::write(file, text).unwrap();
}

fn agent(dir: &Scratch, args: &[&str], exit: i32) -> (String, String) {
    let out = dir
        .wordc(args)
        .env_remove("WORD_STD")
        .env("WORD_CACHE_DIR", dir.0.join("cache"))
        .args(["--format=agent", "--std=kit"])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(exit), "{args:?} {out:?}");
    (
        String::from_utf8(out.stdout).unwrap(),
        String::from_utf8(out.stderr).unwrap(),
    )
}

fn count(json: &str, key: &str) -> usize {
    json.split_once(&format!(r#""{key}": "#))
        .unwrap_or_else(|| panic!("{json}"))
        .1
        .split([',', '}'])
        .next()
        .unwrap()
        .parse()
        .unwrap()
}

#[test]
fn seed_binds_source_and_manifest_tokens() {
    let dir = Scratch::new();
    let lib = "kit/crates/std-base/lib.word";
    let manifest = "kit/crates/std-base/Word.toml";
    let package = "[package]\nname = \"std-base\"\nkind = \"lib\"\nentry = \"lib.word\"\n";
    let source = "pub fn value() -> i64 ens ret == 7 { ret 7; }";
    write(
        &dir,
        "kit/Word.toml",
        "[workspace]\nmembers = [\"crates/*\"]\n",
    );
    write(&dir, manifest, package);
    write(&dir, lib, source);
    write(
        &dir,
        "app.word",
        "use std_base::*; fn main() -> i64 { ret value(); }",
    );
    agent(&dir, &["ws", "verify", "kit", "--seed-std-cache"], 0);
    let verify = |exit, stale| {
        let (json, err) = agent(&dir, &["verify", "app.word", "--deny-warnings"], exit);
        for output in [&json, &err] {
            assert_eq!(output.contains("W_STD_SEED_MISMATCH"), stale, "{output}");
        }
        json
    };
    write(
        &dir,
        lib,
        &format!(
            "\n// header\n{}\n\n// tail\n",
            source.replace("ret 7", "ret   7")
        ),
    );
    let cold = verify(0, false);
    assert_eq!(count(&cold, "cache_hits"), 1, "{cold}");
    assert_eq!(count(&cold, "fresh_queries"), 0, "{cold}");
    write(&dir, lib, source);
    let warm = verify(0, false);
    assert_eq!(
        count(&warm, "cache_hits"),
        count(&warm, "functions"),
        "{warm}"
    );
    write(&dir, manifest, &format!("{package}\n# comment only\n"));
    let unchanged = verify(0, false);
    assert_eq!(count(&unchanged, "fresh_queries"), 0, "{unchanged}");
    assert_eq!(
        count(&unchanged, "cache_hits"),
        count(&unchanged, "functions"),
        "{unchanged}"
    );
    write(
        &dir,
        manifest,
        &format!("{package}allowed_effects = [\"mem\"]\n"),
    );
    verify(0, true);
    write(&dir, manifest, package);
    write(&dir, lib, &source.replace("ret 7;", "ret 8;"));
    assert!(verify(1, true).contains("E_POSTCOND_FAIL"));
}

#[test]
fn cold_sorts_and_format_effects() {
    let dir = Scratch::new();
    let std = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../std/word-std");
    let copy = |path: &str| {
        write(
            &dir,
            &format!("kit/{path}"),
            &fs::read_to_string(std.join(path)).unwrap(),
        )
    };
    copy("Word.toml");
    for name in ["std-core", "std-alloc", "std-collections"] {
        for file in ["Word.toml", "src/lib.word"] {
            copy(&format!("crates/{name}/{file}"));
        }
    }
    agent(
        &dir,
        &["ws", "verify", "kit", "--seed-std-cache", "--jobs=2"],
        0,
    );
    let file = dir.0.join("app.word");
    fs::write(
        &file,
        "use std_core::*; fn main() -> i64 { ret min_i64(1, 2); }",
    )
    .unwrap();
    agent(&dir, &["verify", "app.word"], 0);
    let path = "kit/crates/std-core/src/lib.word";
    write(
        &dir,
        path,
        &format!(
            "{}\n// trailing comment\n",
            fs::read_to_string(dir.0.join(path)).unwrap()
        ),
    );
    let (core, err) = agent(&dir, &["verify", "app.word"], 0);
    assert!(
        !err.contains("W_STD_SEED_MISMATCH") && !core.contains("W_STD_SEED_MISMATCH"),
        "{core} {err}"
    );
    assert_eq!(count(&core, "fresh_queries"), 0, "{core}");
    assert_eq!(
        count(&core, "cache_hits"),
        count(&core, "functions"),
        "{core}"
    );
    let (kit, err) = agent(&dir, &["ws", "verify", "kit", "--no-user-cache"], 0);
    assert!(
        !err.contains("W_STD_SEED_MISMATCH") && !kit.contains("W_STD_SEED_MISMATCH"),
        "{kit} {err}"
    );
    assert_eq!(count(&kit, "fresh_queries"), 0, "{kit}");
    assert_eq!(
        count(&kit, "cache_hits"),
        count(&kit, "functions_verified"),
        "{kit}"
    );
    let src = r#"use std_core::*;
use std_collections::*;
fn show(n: i64) { io.println(f"total={n}"); }
fn main() -> i64 eff { mem, io } { show(1); ret 0; }"#;
    fs::write(&file, src).unwrap();
    let (fixed, err) = agent(&dir, &["fix", "app.word", "--allow-safe-effects"], 0);
    assert!(!err.contains("W_STD_SEED_MISMATCH"), "{err}");
    assert_eq!(fixed.matches(r#""replacement":"#).count(), 1, "{fixed}");
    assert_eq!(
        fs::read_to_string(&file).unwrap(),
        src.replace("show(n: i64)", "show(n: i64) eff { io, mem }")
    );
    let mixed = src.replace(
        "fn main",
        r#"fn more(n: i64) eff { io } { io.println(f"{n}"); }
fn main"#,
    );
    fs::write(&file, &mixed).unwrap();
    agent(&dir, &["fix", "app.word"], 0);
    assert_eq!(
        fs::read_to_string(&file)
            .unwrap()
            .matches("eff { io, mem }")
            .count(),
        2
    );
    assert!(agent(&dir, &["fix", "app.word"], 0)
        .0
        .contains(r#""status": "clean""#));
    for (ty, cmp) in [
        (
            "f64",
            "if a < b { Ordering::Less } else { Ordering::Greater }",
        ),
        ("String", "a.cmp(b)"),
        ("Row", "cmp_i64(a.key,b.key)"),
    ] {
        let text = format!(
            "use std_core::*; use std_collections::*;
            struct Row {{ key:i64, name:String }}
            fn driver(inout xs:Vec<{ty}>) eff {{mem}} {{ xs.sort_by(|a,b| {cmp}); }}"
        );
        fs::write(&file, text).unwrap();
        let (json, err) = agent(&dir, &["verify", "app.word", "--no-user-cache"], 0);
        assert!(!err.contains("W_STD_SEED_MISMATCH"), "{err}");
        let fresh = count(&json, "fresh_queries");
        let misses = count(&json, "functions") - count(&json, "cache_hits");
        assert!(fresh < 30 && misses <= 5, "{ty} {json}");
    }
}
