mod support;

use std::fs;
use support::Scratch;

const APP: &str = "[package]\nname = \"app\"\nkind = \"bin\"\nentry = \"main.word\"\n";
const BAD: &str = "fn main() -> i64 ens ret == 1 { ret 0; }";

fn std_flag() -> String {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../std/word-std")
        .canonicalize()
        .unwrap();
    format!("--std={}", path.display())
}

fn invoke(dir: &Scratch, args: &[&str], exit: i32) -> (String, String) {
    let output = dir
        .wordc(args)
        .env_remove("WORD_STD")
        .env("WORD_CACHE_DIR", dir.0.join("cache"))
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(exit), "{args:?} {output:?}");
    (
        String::from_utf8(output.stdout).unwrap(),
        String::from_utf8(output.stderr).unwrap(),
    )
}

fn agent(dir: &Scratch, args: &[&str], exit: i32) -> String {
    let (json, _) = invoke(dir, &[args, &["--format=agent"]].concat(), exit);
    assert_eq!(json.lines().count(), 1, "{json}");
    json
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
fn audit_scope_and_verified_receipts() {
    let dir = Scratch::new();
    for args in [&["ws", "audit"][..], &["audit", "--target=invalid"]] {
        assert!(agent(&dir, args, 2).contains(r#""proofs_checked": false"#));
    }
    fs::write(dir.0.join("Word.toml"), APP).unwrap();
    let file = dir.0.join("main.word");
    fs::write(&file, BAD).unwrap();
    for cmd in [&["audit"][..], &["ws", "audit"]] {
        let (help, _) = invoke(&dir, &[cmd, &["--help"]].concat(), 0);
        assert!(help.contains("--verify") && help.contains("--no-cache"));
        let (_, note) = invoke(&dir, cmd, 0);
        assert!(note.contains("audit checks capabilities and trust surface only"));
        let default = agent(&dir, cmd, 0);
        assert!(default.contains(r#""proofs_checked": false"#) && default.contains("audit_ok"));
        let args = [cmd, &["--verify"]].concat();
        assert!(agent(&dir, &args, 1).contains("E_POSTCOND_FAIL"));
        fs::write(&file, BAD.replace("ret 0", "ret 1")).unwrap();
        for _ in 0..2 {
            let checked = agent(&dir, &args, 0);
            assert!(
                checked.contains(r#""proofs_checked": true"#)
                    && checked.contains("audit_ok")
                    && checked.contains("raw_mem_crates"),
                "{checked}"
            );
        }
        fs::write(&file, BAD).unwrap();
        assert!(agent(&dir, &args, 1).contains("E_POSTCOND_FAIL"));
    }
    for cmd in [&["ws", "verify", "main.word"][..], &["verify", "main.word"]] {
        let rejected = agent(&dir, cmd, 1);
        assert_eq!(count(&rejected, "functions"), 1);
        assert_eq!(count(&rejected, "cache_hits"), 0);
        assert!(count(&rejected, "fresh_queries") > 0, "{rejected}");
    }
}

#[test]
fn std_templates_are_not_user_warnings_or_extra_audit_functions() {
    let dir = Scratch::new();
    let std = std_flag();
    fs::write(
        dir.0.join("Word.toml"),
        format!("{APP}deps = [\"std-collections\"]\nallowed_effects = [\"mem\"]\n"),
    )
    .unwrap();
    let source = "use std_collections::*; fn main() eff { mem } { let xs: Vec<i64> = vec_new(); xs.push(1); }";
    let file = dir.0.join("main.word");
    fs::write(&file, source).unwrap();
    let verify = ["ws", "verify", ".", &std, "--deny-warnings"];
    let json = agent(&dir, &verify, 0);
    assert!(!json.contains("W_UNVERIFIED_GENERIC"), "{json}");
    let audit = ["ws", "audit", ".", &std];
    let first = count(&agent(&dir, &audit, 0), "functions");
    assert!(first > 1);
    assert_eq!(count(&agent(&dir, &audit, 0), "cache_hits"), first);
    let cold = agent(&dir, &[&audit[..], &["--no-cache"]].concat(), 0);
    assert_eq!(count(&cold, "functions"), first);
    assert_eq!(count(&cold, "cache_hits"), 0);
    let verified = [&audit[..], &["--verify"]].concat();
    let checked = agent(&dir, &verified, 0);
    assert_eq!(count(&checked, "functions"), first);
    assert!(!checked.contains("W_UNVERIFIED_GENERIC"), "{checked}");
    fs::write(file, format!("{source} struct UnusedBox<T> {{ item: T }}")).unwrap();
    let checked = agent(&dir, &verified, 0);
    assert!(
        checked.contains("W_UNVERIFIED_GENERIC") && checked.contains("UnusedBox"),
        "{checked}"
    );
    let denied = agent(&dir, &verify, 1);
    assert!(
        denied.contains("W_UNVERIFIED_GENERIC")
            && denied.contains("UnusedBox")
            && denied.contains("E_WARNINGS_DENIED"),
        "{denied}"
    );
}

const RECURSION: &str = "fn count(n: i64) -> i64 req n >= 0 dec n { if n == 0 { ret 0; } ret count(n - 1); } fn main() -> i64 { ret count(600); }";

#[test]
fn verified_audit_replays_warnings_in_both_formats() {
    for (cmd, format) in [
        (&["audit", "."][..], "--format=human"),
        (&["ws", "audit", "."][..], "--format=agent"),
    ] {
        let dir = Scratch::new();
        fs::write(dir.0.join("Word.toml"), APP).unwrap();
        fs::write(
            dir.0.join("main.word"),
            format!("{RECURSION} struct UnusedBox<T> {{ item:T }}"),
        )
        .unwrap();
        let args = [cmd, &["--verify", format]].concat();
        let mut first = None;
        for (i, extra) in [&[][..], &[], &["--no-cache"]].into_iter().enumerate() {
            let (out, err) = invoke(&dir, &[&args[..], extra].concat(), 0);
            let warnings = if format == "--format=human" {
                assert!(
                    err.contains("warning[W_STACK_BOUND] main.word:1:1 in fn app__count:"),
                    "{err}"
                );
                err
            } else {
                assert!(out.contains(r#""proofs_checked": true"#), "{out}");
                assert_eq!(count(&out, "functions"), 2);
                assert_eq!(count(&out, "cache_hits"), if i == 1 { 2 } else { 0 });
                assert!(
                    out.contains(
                        r#""user_trust_assumptions": ["stack_bound", "unverified_generic"]"#
                    ),
                    "{out}"
                );
                let warnings = out
                    .split_once(r#""warnings": ["#)
                    .unwrap()
                    .1
                    .split_once(r#"], "user_trust_assumptions""#)
                    .unwrap()
                    .0;
                assert!(warnings.contains(r#""code": "W_STACK_BOUND", "file": "main.word", "line": 1, "col": 1, "fn": "app__count""#), "{out}");
                warnings.to_owned()
            };
            assert_eq!(warnings.matches("W_STACK_BOUND").count(), 1);
            assert_eq!(warnings.matches("W_UNVERIFIED_GENERIC").count(), 1);
            assert!(warnings.contains("UnusedBox"));
            assert_eq!(&warnings, first.get_or_insert_with(|| warnings.clone()));
        }
        let plain = agent(&dir, cmd, 0);
        assert!(
            plain.contains(r#""proofs_checked": false"#) && plain.contains(r#""warnings": []"#),
            "{plain}"
        );
        assert_eq!(count(&plain, "functions"), 2);
    }
}

#[test]
fn recursion_warning_and_denial_locate_the_function() {
    let dir = Scratch::new();
    fs::write(dir.0.join("Word.toml"), APP).unwrap();
    fs::write(dir.0.join("main.word"), RECURSION).unwrap();
    for (args, name) in [
        (&["verify", "main.word"][..], "count"),
        (&["ws", "verify", "."][..], "app__count"),
    ] {
        for _ in 0..2 {
            let (_, err) = invoke(&dir, args, 0);
            assert!(
                err.contains("W_STACK_BOUND")
                    && err.contains(&format!("main.word:1:1 in fn {name}")),
                "{err}"
            );
        }
        let json = agent(&dir, &[args, &["--deny-warnings"]].concat(), 1);
        let denial = json
            .split_once("E_WARNINGS_DENIED")
            .unwrap()
            .1
            .split_once('}')
            .unwrap()
            .0;
        assert!(
            denial.contains(&format!(
                r#""file": "main.word", "line": 1, "col": 1, "fn": "{name}""#
            )),
            "{json}"
        );
    }
}

#[test]
fn partial_fix_replays_proofs_and_respects_locks() {
    let dir = Scratch::new();
    let file = dir.0.join("main.word");
    let src = "fn f(a: i64, b: i64) -> i64 { return a / b; }";
    fs::write(&file, src).unwrap();
    let plan = agent(&dir, &["fix", "main.word", "--check"], 1);
    assert!(
        plan.contains("planned") && plan.contains("certain"),
        "{plan}"
    );
    assert_eq!(fs::read_to_string(&file).unwrap(), src);
    fs::write(
        dir.0.join("base.word"),
        "fn f(a: i64, b: i64) -> i64 ens ret == 1 { ret 1; }",
    )
    .unwrap();
    assert!(
        agent(&dir, &["fix", "main.word", "--spec-lock=base.word"], 1).contains("E_SPEC_WEAKENED")
    );
    assert_eq!(fs::read_to_string(&file).unwrap(), src);
    let fixed = agent(&dir, &["fix", "main.word"], 1);
    assert!(
        fixed.contains(r#""status": "partial""#)
            && fixed.contains("certain")
            && fixed.contains("E_DIV_BY_ZERO"),
        "{fixed}"
    );
    assert_eq!(
        fs::read_to_string(&file).unwrap(),
        src.replace("return", "ret")
    );
}

#[test]
fn combined_imports_print_and_constructor_converge() {
    let dir = Scratch::new();
    let file = dir.0.join("main.word");
    let std = std_flag();
    fs::write(&file,r#"fn main() { let n: Option<i64> = Option::Some(1); println!("hello"); let xs = Vec::new(); xs.push(2); }"#).unwrap();
    let fixed = agent(&dir, &["fix", "main.word", &std, "--allow-safe-effects"], 0);
    assert!(fixed.contains(r#""status": "fixed""#), "{fixed}");
    let source = fs::read_to_string(file).unwrap();
    for item in [
        "use std_core::*;",
        "use std_collections::*;",
        "io.println",
        "vec_new::<i64>()",
    ] {
        assert!(source.contains(item), "{source}");
    }
    agent(&dir, &["verify", "main.word", &std], 0);
}

#[test]
fn vector_literals_fix_verify_and_run_in_order() {
    let dir = Scratch::new();
    let file = dir.0.join("main.word");
    let std = std_flag();
    fs::write(&file, r#"fn main() { let xs = vec![1, 2, 3]; let ys: Vec<i64> = vec![1, (1 + 2),]; let flags = vec![true, false]; let names = vec!["a", "b"]; io.println(xs.len()); }"#).unwrap();
    agent(&dir, &["fix", "main.word", &std, "--allow-safe-effects"], 0);
    let source = fs::read_to_string(file).unwrap();
    for item in [
        "use std_collections::*;",
        "mem",
        "let xs: Vec<i64> = vec_new();\n    xs.push(1);\n    xs.push(2);\n    xs.push(3);",
        "ys.push((1 + 2))",
        "flags: Vec<bool>",
        "names: Vec<String>",
    ] {
        assert!(source.contains(item), "{source}");
    }
    agent(&dir, &["verify", "main.word", &std], 0);
    assert_eq!(
        invoke(&dir, &["run", "main.word", "--interp", &std], 0).0,
        "3\n"
    );
}

#[test]
fn seeded_cache_reports_the_missing_target() {
    let dir = Scratch::new();
    let lib = dir.0.join("kit/crates/std-base");
    fs::create_dir_all(&lib).unwrap();
    fs::write(
        dir.0.join("kit/Word.toml"),
        "[workspace]\nmembers = [\"crates/*\"]\n",
    )
    .unwrap();
    fs::write(
        lib.join("Word.toml"),
        "[package]\nname = \"std-base\"\nkind = \"lib\"\nentry = \"lib.word\"\n",
    )
    .unwrap();
    fs::write(lib.join("lib.word"), "pub fn value() -> i64 { ret 7; }").unwrap();
    agent(
        &dir,
        &[
            "ws",
            "verify",
            "kit",
            "--seed-std-cache",
            "--target=linux-x64",
        ],
        0,
    );
    fs::write(
        dir.0.join("main.word"),
        "use std_base::*; fn main() -> i64 { ret value(); }",
    )
    .unwrap();
    let (_, err) = invoke(
        &dir,
        &["verify", "main.word", "--std=kit", "--target=wasm32"],
        0,
    );
    assert!(
        err.contains("does not contain target 'wasm32'")
            && err.contains("--seed-std-cache --target=wasm32"),
        "{err}"
    );
}

#[test]
fn import_and_syntax_edits_survive_a_remaining_proof_error() {
    let dir = Scratch::new();
    let file = dir.0.join("main.word");
    let std = std_flag();
    fs::write(
        &file,
        "fn main() -> i64 ens ret == 0 { let v: Option<i64> = Option::Some(2); return 2; }",
    )
    .unwrap();
    let json = agent(&dir, &["fix", "main.word", &std], 1);
    assert!(
        json.contains(r#""status": "partial""#) && json.contains("E_POSTCOND_FAIL"),
        "{json}"
    );
    let repaired = fs::read_to_string(file).unwrap();
    assert_eq!(repaired, "use std_core::*;\n\nfn main() -> i64 ens ret == 0 {\n    let v: Option<i64> = Option::Some(2);\n    ret 2;\n}\n");
    invoke(&dir, &["fmt", "--check", "main.word"], 0);
}
