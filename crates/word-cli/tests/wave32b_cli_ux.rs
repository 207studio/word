mod support;

use std::fs;
use std::process::Command;
use support::Scratch;

const RECURSIVE: &str = r#"fn count(n: i64) -> i64 req n >= 0 dec n {
    if n == 0 { ret 0; }
    ret count(n - 1);
}
fn main() -> i64 eff { io } { io.write_str("start"); ret count(600); }"#;

fn package(source: &str) -> Scratch {
    let dir = Scratch::new();
    fs::write(
        dir.0.join("Word.toml"),
        "[package]\nname = \"app\"\nkind = \"bin\"\nentry = \"main.word\"\n",
    )
    .unwrap();
    fs::write(dir.0.join("main.word"), source).unwrap();
    dir
}

fn invoke(dir: &Scratch, args: &[&str], exit: i32) -> (String, String) {
    let output = dir
        .wordc(args)
        .env_remove("WORD_STD")
        .env("WORD_CACHE_DIR", dir.0.join("cache"))
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(exit), "{args:?}: {output:?}");
    (
        String::from_utf8(output.stdout).unwrap(),
        String::from_utf8(output.stderr).unwrap(),
    )
}

fn agent(dir: &Scratch, args: &[&str], exit: i32) -> String {
    let mut args = args.to_vec();
    args.push("--format=agent");
    invoke(dir, &args, exit).0
}

fn field<'a>(json: &'a str, key: &str) -> &'a str {
    json.split_once(&format!(r#""{key}": "#))
        .and_then(|(_, rest)| rest.split_once(','))
        .unwrap_or_else(|| panic!("missing {key}: {json}"))
        .0
}

#[test]
fn callback_result_mismatch_precedes_independent_proofs() {
    let dir = package(
        "enum Ordering { Less, Equal, Greater }
         fn sort_by<F: Fn(i64, i64) -> Ordering>(cmp: F) -> Ordering { ret cmp(1, 2); }
         fn independent(n: i64) -> i64 { ret 1 / n; }
         fn main() -> i64 { let ord = sort_by(|a, b| -> i64 { a }); ret 0; }",
    );
    for args in [&["verify", "main.word"][..], &["ws", "verify", "."]] {
        let json = agent(&dir, args, 1);
        assert!(json.contains("E_CLOSURE_INFER"), "{json}");
        assert!(!json.contains("E_DIV_BY_ZERO"), "{json}");
        if args[0] == "ws" {
            assert_eq!(field(&json, "functions_verified"), "0", "{json}");
            assert_eq!(field(&json, "fresh_queries"), "0", "{json}");
        }
    }
}

#[test]
fn successful_generic_proofs_survive_a_failed_user_proof() {
    let source = "fn id<T>(x:T) -> T { ret x; }
                  fn keep() -> i64 { ret id(1); }
                  fn main() -> i64 ens ret == 0 { ret 1; }";
    for args in [&["verify", "main.word"][..], &["ws", "verify", "."]] {
        let dir = package(source);
        let failed = agent(&dir, args, 1);
        assert!(failed.contains("E_POSTCOND_FAIL"), "{failed}");
        fs::write(dir.0.join("main.word"), source.replace("ret 1;", "ret 0;")).unwrap();
        let repaired = agent(&dir, args, 0);
        assert!(
            field(&repaired, "cache_hits").parse::<usize>().unwrap() >= 2,
            "{repaired}"
        );
    }
}

#[test]
fn imported_std_proofs_survive_a_failed_user_proof() {
    let source = "use helper::*; fn keep() -> i64 { ret id(number()); }
                  fn main() -> i64 ens ret == 0 { ret 1; }";
    let dir = package(source);
    let helper = dir.0.join("kit/crates/helper");
    fs::create_dir_all(&helper).unwrap();
    fs::write(
        dir.0.join("kit/Word.toml"),
        "[workspace]\nmembers = [\"crates/*\"]\n",
    )
    .unwrap();
    fs::write(
        helper.join("Word.toml"),
        "[package]\nname = \"helper\"\nkind = \"lib\"\nentry = \"lib.word\"\n",
    )
    .unwrap();
    fs::write(
        helper.join("lib.word"),
        "pub fn id<T>(x:T) -> T { ret x; } pub fn number() -> i64 { ret 7; }",
    )
    .unwrap();
    let args = ["verify", "main.word", "--std=kit"];
    let failed = agent(&dir, &args, 1);
    assert!(failed.contains("E_POSTCOND_FAIL"), "{failed}");
    fs::write(dir.0.join("main.word"), source.replace("ret 1;", "ret 0;")).unwrap();
    let repaired = agent(&dir, &args, 0);
    assert_eq!(field(&repaired, "cache_hits"), "2", "{repaired}");
}

#[test]
fn audit_and_verify_choose_the_same_default_target() {
    let dir = package("fn main() -> i64 { ret 0; }");
    let verify = agent(&dir, &["ws", "verify", "."], 0);
    let audit = agent(&dir, &["ws", "audit", "."], 0);
    assert_eq!(field(&audit, "target"), field(&verify, "target"));
}

#[test]
fn early_rejections_have_unique_keys_and_empty_trust_arrays() {
    let dir = package("fn main() -> i64 { ret 0; }");
    fs::write(dir.0.join("bad.word"), "fn broken(").unwrap();
    fs::write(
        dir.0.join("baseline.word"),
        "fn main() -> i64 ens ret == 0 { ret 0; }",
    )
    .unwrap();
    for (args, exit, code) in [
        (&["verify", "bad.word"][..], 2, "E_PARSE"),
        (&["verify", "--invalid"], 2, "E_CLI_USAGE"),
        (
            &["verify", "main.word", "--spec-lock=baseline.word"],
            1,
            "E_SPEC_WEAKENED",
        ),
    ] {
        let json = agent(&dir, args, exit);
        let status = Command::new(if cfg!(windows) { "python" } else { "python3" })
            .args(["-c", r#"
import json, sys
def unique(pairs):
    obj = dict(pairs)
    assert len(obj) == len(pairs), pairs
    return obj
report = json.loads(sys.argv[1], object_pairs_hook=unique)
assert report["ok"] is False and report["status"] == "rejected"
assert report["diagnostics"][0]["code"] == sys.argv[2]
for key in ("warnings", "user_trust_assumptions", "std_trust_assumptions", "ffi_calls", "trust_assumptions"):
    assert report[key] == [], key
"#, &json, code])
            .status()
            .unwrap();
        assert!(status.success(), "{json}");
    }
}

#[test]
fn spec_lock_qualifies_precondition_hints() {
    let dir = package(
        "fn f(x:i64) -> i64 { ret 1 / x; }
                       fn g(x:i64) -> i64 { ret 1 << x; }
                       fn h(x:i64) -> i64 ens ret == 0 { ret x; }",
    );
    let plain = agent(&dir, &["verify", "main.word"], 1);
    for advice in ["add precondition", "add `req", "add missing precondition"] {
        assert!(plain.contains(advice), "{plain}");
    }
    let args = ["verify", "main.word", "--spec-lock=main.word"];
    for report in [agent(&dir, &args, 1), invoke(&dir, &args, 1).1] {
        assert_eq!(report.matches("under --spec-lock, preserve baseline preconditions and repair the implementation or loop invariant instead").count(), 3, "{report}");
        for advice in [
            "add precondition",
            "add `req",
            "add req",
            "add missing precondition",
        ] {
            assert!(!report.contains(advice), "{report}");
        }
    }
}

#[test]
fn interpreter_flushes_on_depth_failure_and_accepts_a_larger_limit() {
    let dir = package(RECURSIVE);
    for (flags, limit) in [(&[][..], 512), (&["--call-depth", "8"], 8)] {
        let mut args = vec!["run", "--interp", "main.word"];
        args.extend_from_slice(flags);
        let (out, err) = invoke(&dir, &args, 4);
        assert_eq!(out, "start");
        assert!(
            err.contains(&format!("call depth limit ({limit})")),
            "{err}"
        );
    }
    let (out, _) = invoke(
        &dir,
        &["run", "--interp", "main.word", "--call-depth=1000"],
        0,
    );
    assert_eq!(out, "start");
}

#[test]
fn call_depth_requires_a_positive_integer_and_interpreter() {
    let dir = package(RECURSIVE);
    for flags in [
        &["--interp", "--call-depth=0"][..],
        &["--interp", "--call-depth", "-1"],
        &["--interp", "--call-depth=abc"],
        &["--interp", "--call-depth"],
        &["--call-depth=10"],
    ] {
        let mut args = vec!["run", "main.word"];
        args.extend_from_slice(flags);
        let report = agent(&dir, &args, 2);
        assert!(
            report.contains("E_CLI_USAGE") && report.contains("--call-depth"),
            "{report}"
        );
    }
}

#[test]
fn only_recursive_proofs_warn_about_the_runtime_stack_bound() {
    let bounded = RECURSIVE
        .replace("n: i64", "n: i64{0..=20}")
        .replace("count(600)", "count(20)");
    for (source, warns) in [
        (RECURSIVE, true),
        (bounded.as_str(), false),
        ("fn main() -> i64 { ret 0; }", false),
    ] {
        let dir = package(source);
        for (args, function) in [
            (&["verify", "main.word"][..], "count"),
            (&["ws", "verify", "."][..], "app__count"),
        ] {
            let json = agent(&dir, args, 0);
            let warnings = if warns {
                format!(
                    r#"[{{"code": "W_STACK_BOUND", "file": "main.word", "line": 1, "col": 1, "fn": "{function}", "message": "recursion in `{function}` relies on the runtime stack bound", "hint": "bound the decreasing measure to 256 or less, or use iteration"}}]"#
                )
            } else {
                "[]".to_owned()
            };
            assert!(
                json.contains(&format!(r#""warnings": {warnings}"#)),
                "{json}"
            );
            assert_eq!(json.matches("W_STACK_BOUND").count(), usize::from(warns));
        }
    }
}

#[test]
fn direct_break_reports_counterexample_and_wildcard_typo_suggests_export() {
    for src in [
        "fn count(n: i64) -> i64 req 0 <= n && n <= 100 ens ret == n {
            let i = 0;
            while i < n inv 0 <= i && i <= n dec n - i { break; }
            ret i;
        }
        fn main() -> i64 { ret count(1); }",
        "fn count(n: i64) -> i64 req 0 <= n && n <= 100 ens ret == n {
            let i = 0;
            while i < n inv 0 <= i && i <= n dec n - i { if i == 0 { break; } i += 1; }
            ret i;
        }
        fn main() -> i64 { ret count(1); }",
    ] {
        let dir = package(src);
        let report = agent(&dir, &["verify", "main.word"], 1);
        assert!(
            report.contains(r#""code": "E_POSTCOND_FAIL""#)
                && report.contains(r#""classification": "counterexample""#),
            "{report}"
        );
    }

    let typo = Scratch::new();
    let std = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../std/word-std");
    fs::write(
        typo.0.join("typo.word"),
        "use std_collections::*;\nfn main() -> i64 eff { mem } { let m = hashmap_new::<String, i64>(); ret 0; }\n",
    )
    .unwrap();
    let out = typo
        .wordc(&[
            "verify",
            "typo.word",
            "--format=agent",
            "--std",
            std.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    let stdout = String::from_utf8(out.stdout).unwrap();
    assert!(!out.status.success(), "{stdout}");
    assert!(
        stdout.contains("did you mean `map_new`"),
        "expected map_new suggestion, got: {stdout}"
    );
}
