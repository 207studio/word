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

fn inputs(base: &str, candidate: &str) -> Scratch {
    let dir = Scratch::new();
    for (path, text) in [("base.word", base), ("a.word", candidate), ("b.word", base)] {
        fs::write(dir.0.join(path), text).unwrap();
    }
    dir
}

const CHECK: &[&str] = &["parallel-check", "base.word", "a.word", "b.word"];
const MERGE: &[&str] = &[
    "parallel-merge",
    "base.word",
    "a.word",
    "b.word",
    "-o",
    "out.word",
];
const VERIFY: &[&str] = &["verify", "a.word", "--spec-lock=base.word"];

fn locked(dir: &Scratch, flags: &[&str], allowed: bool) {
    for args in [VERIFY, CHECK, MERGE] {
        let report = agent(dir, &[args, flags].concat(), i32::from(!allowed));
        if args == VERIFY {
            assert_eq!(report.contains("E_SPEC_WEAKENED"), !allowed, "{report}");
        } else {
            assert!(
                report.contains(&format!(r#""parallel_safe": {allowed}"#)),
                "{report}"
            );
            assert_eq!(report.contains("contract_weakened"), !allowed, "{report}");
        }
    }
    assert_eq!(dir.0.join("out.word").exists(), allowed);
}

const LIB: &str =
    "pub struct String { len: i64 } pub fn string_len(view s: String) -> i64 ens ret == s.len { ret s.len; }";
const BASE: &str = "use std_collections::*;\nfn f(view s: String) -> i64 ens ret == string_len(s) { ret string_len(s); }\n";
const SHADOW: &str = "fn string_len(view s: String) -> i64 { ret 7; }";

fn library(dir: &Scratch) {
    let lib = dir.0.join("std/crates/std-collections");
    fs::create_dir_all(&lib).unwrap();
    fs::write(
        dir.0.join("std/Word.toml"),
        "[workspace]\nmembers = [\"crates/*\"]\n",
    )
    .unwrap();
    fs::write(
        lib.join("Word.toml"),
        "[package]\nname = \"std-collections\"\nkind = \"lib\"\nentry = \"lib.word\"\n",
    )
    .unwrap();
    fs::write(lib.join("lib.word"), LIB).unwrap();
}

#[test]
fn imported_contract_bindings_survive_all_lock_paths() {
    for base in [
        BASE.to_owned(),
        format!(
            "{}fn length(view s: String) -> i64 {{ ret string_len(s); }}",
            BASE.replace("string_len(s)", "length(s)")
        ),
    ] {
        let dir = inputs(&base, &format!("{base}\n{SHADOW}"));
        library(&dir);
        locked(&dir, &["--std=std"], false);
    }
    let dir = inputs(BASE, &format!("{BASE}fn unrelated() -> i64 {{ ret 7; }}"));
    library(&dir);
    locked(&dir, &["--std=std"], true);
}

#[test]
fn changed_origins_and_shadowed_types_or_constants_are_locked() {
    for (base, next) in [
        (BASE, BASE.replace("std_collections", "other")),
        (BASE, format!("{BASE}struct String {{ len: i64 }}")),
        (
            "use math::*; fn f(n:i64) req n > LIMIT {}",
            "use math::*; const LIMIT:i64 = 1; fn f(n:i64) req n > LIMIT {}".into(),
        ),
    ] {
        let dir = inputs(base, &next);
        library(&dir);
        locked(&dir, &["--std=std"], false);
    }
}

#[test]
fn wildcard_changes_follow_the_exporting_crate() {
    for (symbol, allowed) in [("unrelated", true), ("string_len", false)] {
        let import = if allowed { "*" } else { symbol };
        let dir = inputs(BASE, &format!("use std_extra::{import};\n{BASE}"));
        library(&dir);
        let lib = dir.0.join("std/crates/std-extra");
        fs::create_dir_all(&lib).unwrap();
        fs::write(
            lib.join("Word.toml"),
            "[package]\nname = \"std-extra\"\nkind = \"lib\"\nentry = \"lib.word\"\n",
        )
        .unwrap();
        fs::write(
            lib.join("lib.word"),
            format!("pub fn {symbol}() -> i64 {{ ret 0; }}"),
        )
        .unwrap();
        locked(&dir, &["--std=std"], allowed);
    }
}

#[test]
fn trap_paths_and_removal_are_locked_but_non_trap_edits_are_safe() {
    let base =
        "pub fn cost(n: i64) -> i64 req n >= 0 ens ret == n { if n == 0 { rt.trap(); } ret n; }";
    for guard in ["n == 1", "n <= 1"] {
        let dir = inputs(base, &base.replace("n == 0", guard));
        locked(&dir, &[], false);
        agent(&dir, &[MERGE, &["--allow-contract-weakening"]].concat(), 0);
    }
    for (change, allowed) in [
        ("", false),
        ("if (n==0) {\n rt.trap(); } let copy = n;", true),
    ] {
        let dir = inputs(base, &base.replace("if n == 0 { rt.trap(); }", change));
        locked(&dir, &[], allowed);
    }
    let before = base.replace("if n == 0", "if n == 2 { ret n; } if n <= 3");
    locked(
        &inputs(&before, &before.replace("n == 2", "n == 1")),
        &[],
        false,
    );
    for before in [
        base.replace("if n == 0", "let trap_now = n == 0; if trap_now"),
        format!(
            "fn trap_now(n: i64) -> bool {{ ret n == 0; }}\n{}",
            base.replace("if n == 0", "if trap_now(n)")
        ),
    ] {
        locked(
            &inputs(&before, &before.replace("n == 0", "n == 1")),
            &[],
            false,
        );
    }
}

#[test]
fn std_merge_checks_before_publication_and_reuses_proofs() {
    let dir = inputs(BASE, BASE);
    library(&dir);
    agent(&dir, &["ws", "verify", "std", "--seed-std-cache"], 0);
    agent(&dir, &["verify", "a.word", "--std=std"], 0);
    for command in [CHECK, MERGE] {
        let report = agent(&dir, &[command, &["--std=std"]].concat(), 0);
        assert!(
            report.contains(r#""fresh_queries": 0"#)
                && report.contains(r#""cache_hits": "#)
                && !report.contains(r#""cache_hits": 0"#),
            "{report}"
        );
    }
    assert!(fs::read_to_string(dir.0.join("out.word"))
        .unwrap()
        .contains("string_len"));
    let output = dir
        .wordc(MERGE)
        .env("WORD_STD", dir.0.join("std"))
        .env("WORD_CACHE_DIR", dir.0.join("cache"))
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    fs::write(
        dir.0.join("std/crates/std-collections/lib.word"),
        LIB.replace("{ ret s.len;", "ens false { ret s.len;"),
    )
    .unwrap();
    fs::rename(dir.0.join("out.word"), dir.0.join("previous.word")).unwrap();
    let report = agent(&dir, &[MERGE, &["--std=std"]].concat(), 1);
    assert!(report.contains("E_"), "{report}");
    assert!(!dir.0.join("out.word").exists());
}

#[test]
fn audit_checks_changed_capability_budgets_with_a_seeded_library() {
    let dir = inputs(BASE, BASE);
    library(&dir);
    agent(&dir, &["ws", "verify", "std", "--seed-std-cache"], 0);
    let app = dir.0.join("app");
    fs::create_dir(&app).unwrap();
    let manifest = "[package]\nname = \"app\"\nkind = \"bin\"\nentry = \"main.word\"\ndeps = [\"std-collections\"]\nallowed_effects = [\"io\"]\n";
    fs::write(app.join("Word.toml"), manifest).unwrap();
    fs::write(
        app.join("main.word"),
        format!("{BASE}fn main() eff {{ io }} {{ io.println(1); }}"),
    )
    .unwrap();
    let args = ["ws", "audit", "app", "--std=std"];
    agent(&dir, &args, 0);
    fs::write(app.join("Word.toml"), manifest.replace("\"io\"", "")).unwrap();
    assert!(agent(&dir, &args, 3).contains("E_CAP_BUDGET_EXCEEDED"));
    fs::write(
        app.join("Word.toml"),
        manifest.replace("\"std-collections\"", ""),
    )
    .unwrap();
    let hint = agent(&dir, &args, 2);
    assert!(
        hint.contains("deps = [")
            && hint.contains("std-collections")
            && !hint.contains("[dependencies]"),
        "{hint}"
    );
    fs::write(app.join("main.word"), "fn main() { let c = |x| x; }").unwrap();
    let json = agent(&dir, &args, 2);
    assert!(
        json.contains("E_CLOSURE_INFER")
            && json.contains(r#""fn": "main""#)
            && !json.contains(r#""message": "line "#),
        "{json}"
    );
}

#[test]
fn diagnostics_keep_one_copy_and_report_context() {
    let dir = inputs(
        "fn f() -> i64 ens ret == 9 ens ret == 9 { ret 9; }",
        "fn f() -> i64 { ret 1; }",
    );
    let json = agent(&dir, VERIFY, 1);
    assert_eq!(json.matches("E_SPEC_WEAKENED").count(), 1, "{json}");
    let check = |text: &str, exit| {
        fs::write(dir.0.join("a.word"), text).unwrap();
        agent(&dir, &["verify", "a.word"], exit)
    };
    let json = check(
        r#"extern "C" fn bad() -> i64 ens false eff { ffi }; fn main() -> i64 eff { ffi } { ret bad(); }"#,
        1,
    );
    assert_eq!(json.matches("E_EXTERN_ENS_UNSAT").count(), 2, "{json}");
    assert_eq!(
        json.matches("unsatisfiable postcondition").count(),
        1,
        "{json}"
    );
    assert_eq!(
        json.matches("contradictory at this call site").count(),
        1,
        "{json}"
    );
    let json = check("fn example() { let c = |x| x; }", 1);
    assert!(
        json.contains(r#""fn": "example""#)
            && json.contains("E_CLOSURE_INFER")
            && !json.contains(r#""message": "line "#),
        "{json}"
    );
    let json = check("fn example(x: Option<i64>) {}", 2);
    assert!(json.contains("use std_core::*;"), "{json}");
}

#[test]
fn certain_rust_syntax_edits_are_replayed() {
    let input = "fn main() -> i64 { let mut x = 1; x = 2; return x; }";
    let dir = inputs(input, input);
    let preview = agent(&dir, &["fix", "a.word", "--check"], 1);
    assert!(
        preview.contains("certain") && preview.contains("planned"),
        "{preview}"
    );
    assert_eq!(fs::read_to_string(dir.0.join("a.word")).unwrap(), input);
    agent(&dir, &["fix", "a.word"], 0);
    assert_eq!(
        fs::read_to_string(dir.0.join("a.word")).unwrap(),
        "fn main() -> i64 {\n    let x = 1;\n    x = 2;\n    ret x;\n}\n"
    );
}

#[test]
fn native_run_forwards_program_arguments() {
    let dir = inputs(
        "",
        "fn main() -> i64 eff { os, io } { io.println(os.argc()); ret 0; }",
    );
    for args in [vec!["arg1"], vec!["--std=missing", "--interp", "two words"]] {
        let output = dir
            .wordc(&["run", "a.word", "--"])
            .args(&args)
            .output()
            .unwrap();
        assert!(output.status.success(), "{output:?}");
        assert_eq!(
            String::from_utf8(output.stdout).unwrap().trim(),
            (args.len() + 1).to_string()
        );
    }
}
