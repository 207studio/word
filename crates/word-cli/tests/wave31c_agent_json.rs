mod support;

use std::fs;
use support::Scratch;

const STD: &str = concat!("--std=", env!("CARGO_MANIFEST_DIR"), "/../../std/word-std");

fn agent(dir: &Scratch, args: &[&str], success: bool) -> String {
    let output = dir
        .wordc(args)
        .args(["--format=agent", "--jobs=2"])
        .env_remove("WORD_STD")
        .env("WORD_CACHE_DIR", dir.0.join("cache"))
        .env("WORD_Z3", "/nonexistent/z3")
        .output()
        .unwrap();
    assert_eq!(output.status.success(), success, "{output:?}");
    String::from_utf8(output.stdout).unwrap()
}

fn array<'a>(json: &'a str, name: &str) -> &'a str {
    json.rsplit_once(&format!(r#""{name}": ["#))
        .and_then(|(_, values)| values.split_once(']'))
        .unwrap_or_else(|| panic!("missing {name} in {json}"))
        .0
}

fn count(json: &str, name: &str) -> usize {
    json.split_once(&format!(r#""{name}": "#))
        .unwrap()
        .1
        .split_once(',')
        .unwrap()
        .0
        .parse()
        .unwrap()
}

#[test]
fn safe_collections_preserve_provenance_on_cache_hit() {
    let dir = Scratch::new();
    fs::write(
        dir.0.join("input.word"),
        "use std_collections::*;
fn main() -> i64 eff { mem } {
    let xs: Vec<i64> = vec_new();
    xs.push(1);
    ret 0;
}",
    )
    .unwrap();
    let verify = || agent(&dir, &["verify", "input.word", STD], true);
    let cold = verify();
    let warm = verify();
    assert!(
        count(&cold, "cache_hits") < count(&cold, "functions"),
        "{cold}"
    );
    assert_eq!(count(&warm, "cache_hits"), count(&warm, "functions"));
    for json in [&cold, &warm] {
        assert_eq!(array(json, "user_trust_assumptions"), "", "{json}");
        assert!(array(json, "std_trust_assumptions").contains("\"raw_mem\""));
        assert_eq!(
            array(json, "trust_assumptions"),
            array(json, "std_trust_assumptions")
        );
        assert_eq!(array(json, "ffi_calls"), "");
    }
    for field in [
        "user_trust_assumptions",
        "std_trust_assumptions",
        "trust_assumptions",
        "ffi_calls",
    ] {
        assert_eq!(array(&cold, field), array(&warm, field));
    }
}

#[test]
fn user_effect_survives_verification_rejection() {
    let dir = Scratch::new();
    for (contract, ok) in [("", true), ("ens ret == 1", false)] {
        fs::write(
            dir.0.join("input.word"),
            format!("fn main() -> i64 {contract} eff {{ raw_mem }} {{ ret 0; }}"),
        )
        .unwrap();
        let json = agent(&dir, &["verify", "input.word"], ok);
        assert_eq!(
            array(&json, "user_trust_assumptions"),
            "\"raw_mem\"",
            "{json}"
        );
        assert_eq!(array(&json, "std_trust_assumptions"), "");
        assert_eq!(array(&json, "trust_assumptions"), "\"raw_mem\"");
        if !ok {
            assert!(
                json.contains(r#""trust_assumptions": [], "edits""#),
                "{json}"
            );
        }
    }
}

#[test]
fn only_extern_calls_are_listed_with_source_locations() {
    let dir = Scratch::new();
    fs::write(
        dir.0.join("input.word"),
        r#"extern "C" fn probe(n: i64) -> i64 eff { ffi };
extern "C" fn unused() -> i64 eff { ffi };
fn main() -> i64 eff { ffi } {
    ret probe(probe(1));
}"#,
    )
    .unwrap();
    let json = agent(&dir, &["verify", "input.word"], true);
    let outer = r#"{"caller": "main", "callee": "probe", "symbol": "probe", "file": "input.word", "line": 4, "col": 9}"#;
    let inner = r#"{"caller": "main", "callee": "probe", "symbol": "probe", "file": "input.word", "line": 4, "col": 15}"#;
    assert_eq!(
        array(&json, "ffi_calls"),
        format!("{outer}, {inner}"),
        "{json}"
    );
    assert_eq!(array(&json, "user_trust_assumptions"), "\"ffi\"");
}

#[test]
fn single_file_errors_report_the_input_in_diagnostics() {
    let dir = Scratch::new();
    library(&dir);
    for (source, std) in [
        ("fn broken(", "--std=kit"),
        (
            "struct S { n: i64 } fn bad(x: S) -> i64 { ret x.missing(); }",
            "--std=kit",
        ),
        (
            "use helper::*; fn main() -> i64 { ret missing(); }",
            "--std=kit",
        ),
        (
            "use helper::*; fn main() -> i64 { ret number(); }",
            "--std=missing",
        ),
    ] {
        fs::write(dir.0.join("input.word"), source).unwrap();
        for command in ["verify", "build", "run"] {
            let json = agent(&dir, &[command, "input.word", std], false);
            let (_, diagnostics) = json
                .split_once(r#""diagnostics": [{"#)
                .unwrap_or_else(|| panic!("{json}"));
            assert!(diagnostics.contains(r#""file": "input.word""#), "{json}");
            assert!(!json.contains(r#""file": null"#), "{json}");
            if source == "fn broken(" {
                assert_eq!(json.matches(r#""code": "E_PARSE""#).count(), 2, "{json}");
            }
        }
    }
}

#[test]
fn unavailable_solver_warns_on_success_and_both_rejection_paths() {
    let dir = Scratch::new();
    for (source, ok) in [
        ("fn main() -> i64 { ret 0; }", true),
        ("fn main() -> i64 ens ret == 1 { ret 0; }", false),
        ("fn broken(", false),
    ] {
        fs::write(dir.0.join("input.word"), source).unwrap();
        let json = agent(&dir, &["verify", "input.word", "--solver=z3"], ok);
        let warnings = array(&json, "warnings");
        assert!(
            warnings.contains(r#""code": "W_SOLVER_UNAVAILABLE""#),
            "{json}"
        );
        assert!(warnings.contains(r#""hint": "set WORD_Z3="#), "{json}");
        assert_eq!(json.matches("\"warnings\"").count(), 1);
    }
}

fn library(dir: &Scratch) {
    let path = dir.0.join("kit/crates/helper");
    fs::create_dir_all(&path).unwrap();
    fs::write(
        dir.0.join("kit/Word.toml"),
        "[workspace]\nmembers = [\"crates/*\"]\n",
    )
    .unwrap();
    fs::write(
        path.join("Word.toml"),
        "[package]\nname = \"helper\"\nkind = \"lib\"\nentry = \"lib.word\"\n",
    )
    .unwrap();
    fs::write(
        path.join("lib.word"),
        "pub fn number() -> i64 { ret 7; } fn internal() eff { raw_mem } {}",
    )
    .unwrap();
}

#[test]
fn cached_calls_keep_their_location_and_overlapping_assumptions() {
    let dir = Scratch::new();
    library(&dir);
    fs::write(
        dir.0.join("app.word"),
        r#"use helper::*;
extern "C" fn probe(n: i64) -> i64 eff { ffi };
fn main() -> i64 eff { ffi, raw_mem } {
    ret probe(number());
}"#,
    )
    .unwrap();
    let verify = || agent(&dir, &["verify", "app.word", "--std=kit"], true);
    let cold = verify();
    let warm = verify();
    assert_eq!(count(&warm, "cache_hits"), count(&warm, "functions"));
    for json in [&cold, &warm] {
        assert_eq!(
            array(json, "ffi_calls"),
            r#"{"caller": "main", "callee": "probe", "symbol": "probe", "file": "app.word", "line": 4, "col": 9}"#,
            "{json}"
        );
        assert_eq!(array(json, "user_trust_assumptions"), r#""raw_mem", "ffi""#);
        assert_eq!(array(json, "std_trust_assumptions"), r#""raw_mem""#);
        assert_eq!(array(json, "trust_assumptions"), r#""raw_mem", "ffi""#);
    }
}

#[test]
fn workspace_uses_paths_for_attribution_even_when_rejected() {
    let dir = Scratch::new();
    library(&dir);
    let app = dir.0.join("app");
    fs::create_dir(&app).unwrap();
    fs::write(
        app.join("Word.toml"),
        "[package]\nname = \"std-client\"\nkind = \"bin\"\nentry = \"main.word\"\ndeps = [\"helper\"]\ntargets = [\"linux-x64\"]\n",
    ).unwrap();
    for (contract, ok) in [("", true), ("ens ret == 1", false)] {
        fs::write(
            app.join("main.word"),
            format!("use helper::*; fn main() -> i64 {contract} eff {{ diverge }} {{ ret 0; }}"),
        )
        .unwrap();
        for command in ["verify", "build"] {
            let json = agent(
                &dir,
                &[
                    "ws",
                    command,
                    "app",
                    "--std=kit",
                    "--target=linux-x64",
                    "--solver=z3",
                ],
                ok,
            );
            assert_eq!(
                array(&json, "user_trust_assumptions"),
                r#""diverge""#,
                "{json}"
            );
            assert_eq!(array(&json, "std_trust_assumptions"), r#""raw_mem""#);
            assert_eq!(array(&json, "trust_assumptions"), r#""raw_mem", "diverge""#);
            assert!(array(&json, "warnings").contains("W_SOLVER_UNAVAILABLE"));
            assert_eq!(json.matches("\"warnings\"").count(), 1);
            if !ok {
                assert!(json.contains("E_POSTCOND_FAIL"), "{json}");
            }
        }
    }
}
