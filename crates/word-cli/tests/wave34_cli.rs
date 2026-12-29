mod support;

use std::fs;
use support::Scratch;

fn agent(dir: &Scratch, args: &[&str], exit: i32) -> String {
    let output = dir
        .wordc(args)
        .arg("--format=agent")
        .env_remove("WORD_STD")
        .env("WORD_CACHE_DIR", dir.0.join("cache"))
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(exit), "{args:?}: {output:?}");
    String::from_utf8(output.stdout).unwrap()
}

const LIB: &str = "pub fn number() -> i64 ens ret == 7 { ret 7; }";
const APP: &str = "use std_base::*; fn main() -> i64 { ret number(); }";
const VERIFY: &[&str] = &["verify", "app.word", "--std=relocated"];

fn library(source: &str) -> Scratch {
    let dir = Scratch::new();
    let base = dir.0.join("std/crates/std-base");
    fs::create_dir_all(&base).unwrap();
    fs::write(
        dir.0.join("std/Word.toml"),
        "[workspace]\nmembers = [\"crates/*\"]\n",
    )
    .unwrap();
    fs::write(
        base.join("Word.toml"),
        "[package]\nname = \"std-base\"\nkind = \"lib\"\nentry = \"lib.word\"\n",
    )
    .unwrap();
    fs::write(base.join("lib.word"), source).unwrap();
    fs::write(dir.0.join("app.word"), APP).unwrap();
    dir
}

#[test]
fn relocated_seed_is_reused_without_copying_the_summary() {
    let dir = library(LIB);
    agent(&dir, &["ws", "verify", "std", "--seed-std-cache"], 0);
    let std = dir.0.join("relocated");
    fs::rename(dir.0.join("std"), &std).unwrap();
    let seed = std.join(".wordcache").join(word_hash::DOMAIN_PROOF);
    let proofs: Vec<_> = fs::read_dir(&seed)
        .unwrap()
        .map(|entry| {
            let path = entry.unwrap().path();
            let mut mode = path.metadata().unwrap().permissions();
            mode.set_readonly(true);
            fs::set_permissions(&path, mode).unwrap();
            (path.clone(), fs::read(path).unwrap())
        })
        .collect();
    assert!(!proofs.is_empty());
    assert!(!dir.0.join("cache").exists());
    let cold = agent(&dir, VERIFY, 0);
    assert!(
        cold.contains("\"cache_hits\": 1,") && cold.contains("\"fresh_queries\": 0,"),
        "{cold}"
    );
    assert_eq!(fs::read_dir(&seed).unwrap().count(), proofs.len());
    for (path, bytes) in proofs {
        assert_eq!(fs::read(path).unwrap(), bytes);
    }
    fs::rename(std.join(".wordcache"), dir.0.join("offline")).unwrap();
    fs::write(dir.0.join("app.word"), APP.replace("ret number()", "ret 0")).unwrap();
    let unseeded = agent(&dir, VERIFY, 0);
    assert!(unseeded.contains("\"cache_hits\": 0,"), "{unseeded}");
}

#[test]
fn root_type_error_precedes_unproved_library_contract() {
    let dir = library(&LIB.replace("ret 7;", "ret 8;"));
    fs::rename(dir.0.join("std"), dir.0.join("relocated")).unwrap();
    let app = dir.0.join("app.word");
    fs::write(
        &app,
        r#"use std_base::*; fn main() -> i64 { let s = "dep"; if s == "dep" { ret 1; } ret 0; }"#,
    )
    .unwrap();
    for args in [
        VERIFY,
        &["verify", "app.word", "--std=relocated", "--no-cache"],
    ] {
        let report = agent(&dir, args, 1);
        assert!(
            report.contains("E_TYPE_MISMATCH") && !report.contains("E_POSTCOND_FAIL"),
            "{report}"
        );
    }
    fs::write(app, APP).unwrap();
    assert!(agent(&dir, VERIFY, 1).contains("E_POSTCOND_FAIL"));
}

#[test]
fn formatting_reuses_summary_but_a_changed_token_does_not() {
    let dir = library(LIB);
    fs::rename(dir.0.join("std"), dir.0.join("relocated")).unwrap();
    agent(&dir, VERIFY, 0);
    let app = dir.0.join("app.word");
    let records = || {
        fs::read_dir(dir.0.join("cache").join(word_hash::DOMAIN_PROOF))
            .unwrap()
            .count()
    };
    let count = records();
    for source in [
        format!("{APP}\n"),
        APP.replace("ret number", "// note\n  ret  number"),
    ] {
        fs::write(&app, source).unwrap();
        let report = agent(&dir, VERIFY, 0);
        assert!(
            report.contains("\"cache_hits\": 2,") && report.contains("\"fresh_queries\": 0,"),
            "{report}"
        );
        assert_eq!(records(), count);
    }
    fs::write(app, APP.replace("number()", "false")).unwrap();
    assert!(agent(&dir, VERIFY, 1).contains("E_TYPE_MISMATCH"));
}

#[test]
fn spacing_that_splits_an_implication_is_not_a_cache_hit() {
    let dir = library(LIB);
    fs::rename(dir.0.join("std"), dir.0.join("relocated")).unwrap();
    let app = dir.0.join("app.word");
    let source = "use std_base::*; fn main() -> i64 ens true ==> ret == 7 { ret number(); }";
    fs::write(&app, source).unwrap();
    agent(&dir, VERIFY, 0);
    fs::write(app, source.replace("==>", "== >")).unwrap();
    assert!(agent(&dir, VERIFY, 2).contains("E_PARSE"));
}

#[test]
fn formatting_refreshes_ffi_call_locations() {
    let dir = library(LIB);
    fs::rename(dir.0.join("std"), dir.0.join("relocated")).unwrap();
    let source = r#"use std_base::*;
extern "C" fn probe(n: i64) -> i64 eff { ffi };
fn main() -> i64 eff { ffi } {
    ret probe(number());
}"#;
    for (line, text) in [(4, source.to_string()), (5, format!("\n{source}"))] {
        fs::write(dir.0.join("app.word"), text).unwrap();
        let report = agent(&dir, VERIFY, 0);
        assert!(
            report.contains(&format!("\"line\": {line}, \"col\": 9")),
            "{report}"
        );
    }
}

#[cfg(any(
    all(target_os = "macos", target_arch = "aarch64"),
    all(target_os = "linux", target_arch = "x86_64")
))]
#[test]
fn sqlite_workspace_defaults_to_a_runnable_host_binary() {
    let dir = Scratch::new();
    let root = concat!(env!("CARGO_MANIFEST_DIR"), "/../../examples/ffi_sqlite3");
    let host = if cfg!(target_os = "macos") {
        "macos-arm64"
    } else {
        "linux-x64"
    };
    let report = agent(
        &dir,
        &["ws", "build", root, "--crate=ffi-sqlite3", "-o", "sqlite"],
        0,
    );
    assert!(
        report.contains(&format!("\"target\": \"{host}\"")),
        "{report}"
    );
    let output = std::process::Command::new(dir.0.join("sqlite"))
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    #[cfg(target_os = "macos")]
    for option in ["--linker=none", "--target=macos-arm64"] {
        agent(&dir, &["ws", "build", root, option, "-o", "sqlite.o"], 0);
        let object = fs::read(dir.0.join("sqlite.o")).unwrap();
        assert_eq!(u32::from_le_bytes(object[12..16].try_into().unwrap()), 1);
    }
}

#[test]
fn independent_strengthenings_reverify_the_untouched_caller() {
    let dir = Scratch::new();
    let base = "fn a() -> i64 { ret 1; }\nfn b() -> i64 { ret 2; }\nfn main() -> i64 ens ret == 3 { ret a() + b(); }\n";
    fs::write(dir.0.join("base.word"), base).unwrap();
    for (name, n) in [("a", 1), ("b", 2)] {
        let source = base.replace(
            &format!("{{ ret {n};"),
            &format!("ens ret == {n} {{ ret {n};"),
        );
        fs::write(dir.0.join(format!("{name}.word")), source).unwrap();
    }
    let report = agent(
        &dir,
        &[
            "parallel-merge",
            "base.word",
            "a.word",
            "b.word",
            "-o",
            "out.word",
        ],
        0,
    );
    for field in [
        "merged_and_proven",
        "\"agent_a_units\": [\"a\"]",
        "\"agent_b_units\": [\"b\"]",
        "\"conflicts\": []",
    ] {
        assert!(report.contains(field), "{report}");
    }
    agent(&dir, &["verify", "out.word", "--no-cache"], 0);
}

#[test]
fn unbraced_return_in_match_expression_suggests_a_block() {
    let dir = Scratch::new();
    fs::write(
        dir.0.join("app.word"),
        "fn f(b: bool) -> i64 { ret match b { _ => ret 0; }; }",
    )
    .unwrap();
    let report = agent(&dir, &["verify", "app.word"], 2);
    assert!(
        report.contains("wrap match-arm statements in braces, e.g. `=> { ret ...; }`"),
        "{report}"
    );
}

#[test]
fn unknown_method_receiver_preserves_factory_hint() {
    let dir = Scratch::new();
    let std = concat!("--std=", env!("CARGO_MANIFEST_DIR"), "/../../std/word-std");
    for (imports, exit) in [("", 1), ("use std_collections::*;", 2)] {
        fs::write(
            dir.0.join("app.word"),
            format!("{imports} fn main() eff {{ mem }} {{ let xs = Vec::new(); xs.push(1); }}"),
        )
        .unwrap();
        let report = agent(&dir, &["verify", "app.word", std], exit);
        assert!(report.contains("vec_new::<T>()"), "{report}");
    }
}
