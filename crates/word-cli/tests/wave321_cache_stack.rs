mod support;

use std::{fs, path::Path};
use support::Scratch;

fn write(dir: &Scratch, name: &str, text: &str) {
    let file = dir.0.join(name);
    fs::create_dir_all(file.parent().unwrap()).unwrap();
    fs::write(file, text).unwrap();
}

fn agent(dir: &Scratch, args: &[&str], exit: i32) -> String {
    let out = dir
        .wordc(args)
        .env_remove("WORD_STD")
        .env("WORD_CACHE_DIR", dir.0.join("cache"))
        .arg("--format=agent")
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(exit), "{args:?} {out:?}");
    String::from_utf8(out.stdout).unwrap()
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
fn target_order_preserves_seed_and_sort_proofs() {
    let dir = Scratch::new();
    let std = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../std/word-std");
    let copy = |file: &str| {
        write(
            &dir,
            &format!("kit/{file}"),
            &fs::read_to_string(std.join(file)).unwrap(),
        )
    };
    copy("Word.toml");
    for name in ["std-core", "std-alloc", "std-collections"] {
        for file in ["Word.toml", "src/lib.word"] {
            copy(&format!("crates/{name}/{file}"));
        }
    }
    let path = "kit/crates/std-collections/Word.toml";
    let manifest = fs::read_to_string(dir.0.join(path)).unwrap();
    let head = manifest.split_once("targets = ").unwrap().0;
    let set = |targets: &str| write(&dir, path, &format!("{head}targets = [{targets}]\n"));
    set(r#""linux-x64", "macos-arm64", "linux-arm64""#);
    agent(
        &dir,
        &[
            "ws",
            "verify",
            "kit",
            "--std=kit",
            "--seed-std-cache",
            "--jobs=2",
        ],
        0,
    );
    set(r#""macos-arm64", "linux-arm64", "linux-x64""#);
    let args = ["verify", "app.word", "--std=kit", "--no-user-cache"];
    for (name, decl, cmp) in [
        (
            "String",
            "",
            "{if rev {ret Ordering::Equal;} ret a.cmp(b);}",
        ),
        (
            "Rec",
            "struct Rec {id:i64, score:i64, extra:[i64;3]}",
            "cmp_i64(a.id,b.id)",
        ),
        (
            "Rec",
            "struct Rec {id:i64, score:i64, extra:[i64;3], name:String}",
            "cmp_i64(a.id,b.id)",
        ),
    ] {
        write(
            &dir,
            "app.word",
            &format!(
                "use std_core::*; use std_collections::*; {decl}
            fn driver(inout v:Vec<{name}>) eff {{mem}} {{let rev=false; v.sort_by(|a,b| {cmp});}}"
            ),
        );
        let json = agent(&dir, &args, 0);
        assert!(!json.contains("W_STD_SEED_MISMATCH"), "{json}");
        let fresh = count(&json, "fresh_queries");
        let misses = count(&json, "functions") - count(&json, "cache_hits");
        eprintln!("{name} {decl} {misses} misses, {fresh} fresh queries");
        assert!((2..=7).contains(&misses) && fresh < 150, "{json}");
    }
    set(r#""macos-arm64", "linux-arm64", "linux-x64", "wasm32""#);
    write(&dir, "app.word", "use std_collections::*; fn main() {}");
    assert!(agent(&dir, &args, 0).contains("W_STD_SEED_MISMATCH"));
}

#[cfg(unix)]
#[test]
fn test_cache_reuses_checked_invariants_and_rechecks_edits() {
    let dir = Scratch::new();
    let src = "struct Rect {w:i64,h:i64,area:i64} inv area==w*h
        fn test_area()->i64 ens ret==0 {ret 0;}";
    write(&dir, "area.word", src);
    let args = ["test", "area.word"];
    let cold = agent(&dir, &args, 0);
    assert!(count(&cold, "fresh_queries") > 0, "{cold}");
    let warm = agent(&dir, &args, 0);
    assert_eq!(count(&warm, "passed"), 1);
    assert_eq!(count(&warm, "functions"), count(&warm, "cache_hits"));
    assert_eq!(count(&warm, "fresh_queries"), 0, "{warm}");
    write(&dir, "area.word", &src.replace("area==w*h", "w*w==2"));
    assert!(agent(&dir, &args, 1).contains("E_CONTRACT_UNDECIDABLE"));
}

#[test]
fn oversized_static_and_bounded_recursive_frames_are_rejected_before_execution() {
    let dir = Scratch::new();
    for src in [
        "fn f()->i64 {let xs:[i64;1046000]=[0;1046000]; ret xs[0];}",
        "fn f(n:i64)->i64 req 0<=n && n<=200 dec n {
            let xs:[i64;10240]=[0;10240]; if n==0 {ret xs[0];} ret f(n-1);
        }",
    ] {
        write(&dir, "stack.word", src);
        for _ in 0..2 {
            let json = agent(&dir, &["verify", "stack.word"], 1);
            assert!(
                json.contains("E_STACK_FRAME_LIMIT") && json.contains("7 MiB"),
                "{json}"
            );
        }
    }
}
