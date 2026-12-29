mod support;

use std::fs;
use support::Scratch;
use word_hash::{record, DOMAIN_PROOF};

const STD: &str = concat!("--std=", env!("CARGO_MANIFEST_DIR"), "/../../std/word-std");

fn agent(dir: &Scratch, args: &[&str], exit: i32) -> String {
    let output = dir
        .wordc(args)
        .arg("--format=agent")
        .env_remove("WORD_STD")
        .env("WORD_Z3", dir.0.join("missing-z3"))
        .env("WORD_CACHE_DIR", dir.0.join("cache"))
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(exit), "{args:?}: {output:?}");
    String::from_utf8(output.stdout).unwrap()
}

#[test]
fn uncalled_public_trap_is_a_user_assumption() {
    let dir = Scratch::new();
    fs::write(dir.0.join("app.word"), "pub fn f(x: i64) -> i64 ens ret == x + 1 { rt.trap(); ret 0; } fn main() -> i64 { ret 0; }").unwrap();
    let json = agent(&dir, &["verify", "app.word", "--target=linux-x64"], 0);
    for field in ["user_trust_assumptions", "trust_assumptions"] {
        assert!(
            json.contains(&format!(r#""{field}": ["rt.trap"]"#)),
            "{json}"
        );
    }
}

#[test]
fn lock_relaxes_only_memory_and_console_effects() {
    let dir = Scratch::new();
    fs::write(dir.0.join("base.word"), "fn f() {}").unwrap();
    for effect in ["mem", "io", "fs", "net", "os", "thread", "sync"] {
        let allowed = matches!(effect, "mem" | "io");
        fs::write(
            dir.0.join("app.word"),
            format!("fn f() eff {{ {effect} }} {{}}"),
        )
        .unwrap();
        for command in ["verify", "fix"] {
            let json = agent(
                &dir,
                &[
                    command,
                    "app.word",
                    "--spec-lock=base.word",
                    "--allow-safe-effects",
                ],
                i32::from(!allowed),
            );
            assert_eq!(
                json.contains("E_SPEC_WEAKENED"),
                !allowed,
                "{effect}: {json}"
            );
            if command == "fix" {
                assert!(json.contains(r#""warnings": []"#), "{json}");
            }
        }
    }
}

fn retain_strict_summary(dir: &Scratch) {
    record::set_build_id(env!("WORD_BUILD_ID"));
    let cache = dir.0.join("cache");
    let saved = dir.0.join("saved");
    fs::create_dir(&saved).unwrap();
    for entry in fs::read_dir(cache.join(DOMAIN_PROOF)).unwrap() {
        let entry = entry.unwrap();
        let path = entry.path();
        let key = path.file_stem().unwrap().to_str().unwrap();
        if record::read(&cache, DOMAIN_PROOF, key, b"verify").is_none() {
            fs::rename(&path, saved.join(entry.file_name())).unwrap();
        }
    }
}

#[test]
fn build_reuses_strict_proofs_and_rechecks_edited_declarations() {
    let dir = Scratch::new();
    let app = dir.0.join("app.word");
    for (prefix, result) in [("", "f(1)"), ("use std_core::*;", "0")] {
        let source = format!("{prefix}\nfn f(x: i64) -> i64 req x < 100 ens ret > x {{ ret x + 1; }}\nfn main() -> i64 {{ ret {result}; }}");
        fs::write(&app, &source).unwrap();
        let verify = agent(&dir, &["verify", "app.word", "--target=wasm32", STD], 0);
        assert!(!verify.contains(r#""fresh_queries": 0,"#), "{verify}");
        if !prefix.is_empty() {
            retain_strict_summary(&dir);
        }
        let build = [
            "build",
            "app.word",
            "-o",
            "app.wasm",
            "--target=wasm32",
            STD,
        ];
        let json = agent(&dir, &build, 0);
        assert!(json.contains(r#""fresh_queries": 0,"#), "{json}");
        let hits = json
            .split_once(r#""cache_hits": "#)
            .unwrap()
            .1
            .split(',')
            .next()
            .unwrap();
        assert!(hits.parse::<usize>().unwrap() > 0, "{json}");
        assert!(fs::read(dir.0.join("app.wasm"))
            .unwrap()
            .starts_with(b"\0asm"));
        fs::write(
            &app,
            format!("{source}\nfn unused() -> i64 ens ret == 1 {{ ret 0; }}"),
        )
        .unwrap();
        assert!(agent(&dir, &build, 1).contains("E_POSTCOND"));
    }
}

#[test]
fn disjoint_strengthenings_are_parallel_safe() {
    let dir = Scratch::new();
    let base = "fn f() -> i64 ens ret >= 0 { ret 2; }\nfn g() -> i64 ens ret <= 10 { ret 1; }\n";
    for (path, source) in [
        ("base.word", base.to_owned()),
        ("a.word", base.replace(">= 0", ">= 1")),
        ("b.word", base.replace("<= 10", "<= 9")),
    ] {
        fs::write(dir.0.join(path), source).unwrap();
    }
    let json = agent(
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
        r#""status": "merged_and_proven""#,
        r#""parallel_safe": true"#,
        r#""contract_breaks": []"#,
        r#""contract_strengthenings": ["agent_a:f", "agent_b:g"]"#,
        r#""warnings": []"#,
    ] {
        assert!(json.contains(field), "{json}");
    }
}

#[cfg(unix)]
#[test]
fn test_accepts_proof_options_without_external_solver() {
    let dir = Scratch::new();
    fs::write(
        dir.0.join("app.word"),
        "fn increment(x: i64) -> i64 { ret x + 1; } fn test_ok() -> i64 { ret increment(0) -% 1; }",
    )
    .unwrap();
    let json = agent(
        &dir,
        &["test", "app.word", "--solver=z3", "--runtime-checks"],
        0,
    );
    assert!(
        json.contains(r#""passed": 1"#) && json.contains("W_SOLVER_UNAVAILABLE"),
        "{json}"
    );
    assert!(
        json.contains(r#""runtime_checks": 1"#) && json.contains(r#""solver_fallback""#),
        "{json}"
    );
}

#[test]
fn missing_match_arm_has_an_actionable_hint() {
    let dir = Scratch::new();
    fs::write(
        dir.0.join("app.word"),
        "enum Color { A, B } fn f(c: Color) -> i64 { ret match c { Color::A => 1 }; }",
    )
    .unwrap();
    let json = agent(&dir, &["verify", "app.word"], 1);
    assert!(
        json.contains("E_NON_EXHAUSTIVE_MATCH")
            && json.contains("missing variant(s) B")
            && json.contains("wildcard")
            && !json.contains("syntax error"),
        "{json}"
    );
    for prefix in ["", "use std_core::*;"] {
        fs::write(
            dir.0.join("app.word"),
            format!(
                "{prefix} fn f(b: bool) -> i64 {{ ret match b {{ true if b => 1, false => 0 }}; }}"
            ),
        )
        .unwrap();
        let json = agent(&dir, &["verify", "app.word", STD], 2);
        assert!(
            json.contains("E_NON_EXHAUSTIVE_MATCH")
                && json.contains("wildcard")
                && !json.contains("syntax error"),
            "{json}"
        );
    }
}

#[test]
fn collection_error_points_to_constructor_before_method_use() {
    let dir = Scratch::new();
    for (prefix, exit) in [("", 1), ("use std_collections::*;", 2)] {
        for ty in ["Vec", "HashMap", "String"] {
            fs::write(
                dir.0.join("app.word"),
                format!("{prefix}\nfn f() {{\n    let v = {ty}::new();\n    v.push(1);\n}}"),
            )
            .unwrap();
            let json = agent(&dir, &["verify", "app.word", STD], exit);
            assert!(
                json.contains(r#""line": 3, "col": 13"#)
                    && json.contains("vec_new")
                    && !json.contains("<unknown>"),
                "{json}"
            );
        }
    }
}
