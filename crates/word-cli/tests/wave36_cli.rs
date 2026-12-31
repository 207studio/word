mod support;

use std::fs;
use support::Scratch;

fn agent(dir: &Scratch, args: &[&str], exit: i32) -> String {
    let mut command = dir.wordc(args);
    if let Some(z3) = std::env::var_os("Z3") {
        command.env("WORD_Z3", z3);
    }
    let output = command
        .env_remove("WORD_STD")
        .env("WORD_CACHE_DIR", dir.0.join("cache"))
        .arg("--format=agent")
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(exit), "{args:?}: {output:?}");
    String::from_utf8(output.stdout).unwrap()
}

fn inputs(base: &str, new: &str) -> Scratch {
    let dir = Scratch::new();
    for (path, source) in [("base.word", base), ("a.word", new), ("b.word", base)] {
        fs::write(dir.0.join(path), source).unwrap();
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

#[test]
fn entry_facts_do_not_constrain_inout_exits() {
    for (signature, guarantee, replacement, write) in [
        ("fn f(inout x:i64) -> i64 req x == 0", "x == 0", "", "x = 9;"),
        ("fn f(inout x:i64) -> i64 req x == 0", "x == 0", "ens x >= 0", "x = 9;"),
        ("fn f(inout x:i64) -> i64 req x == 0", "x == old(x)", "ens old(x) == 0", "x = 9;"),
        ("struct Account { balance:i64 } fn ok(view a:Account) -> bool { ret a.balance >= 0; } fn f(inout a:Account) -> i64 req ok(a)", "ok(a)", "", "a.balance = -1;"),
        ("struct A { n:i64 } struct B { a:A } fn f(inout b:B) -> i64 req b.a.n == 0", "b.a.n == 0", "ens b.a.n >= 0", "b.a.n = 9;"),
    ] {
        let base = format!("{signature} ens {guarantee} {{ ret 1; }}");
        let new = format!("{signature} {replacement} {{ {write} ret 1; }}");
        let dir = inputs(&base, &new);
        agent(&dir, &["verify", "a.word"], 0);
        for command in ["verify", "fix"] {
            let json = agent(&dir, &[command, "a.word", "--spec-lock=base.word"], 1);
            assert!(json.contains("E_SPEC_WEAKENED"), "{json}");
        }
        for args in [CHECK, MERGE] {
            let json = agent(&dir, args, 1);
            for field in [r#""ok": false"#, r#""status": "contract_weakened""#, r#""parallel_safe": false"#, r#""contract_breaks": ["agent_a:f"]"#] {
                assert!(json.contains(field), "{json}");
            }
        }
        assert!(!dir.0.join("out.word").exists());
        assert_eq!(fs::read_to_string(dir.0.join("a.word")).unwrap(), new);
    }
}

#[test]
fn stronger_exit_facts_and_explicit_preservation_are_accepted() {
    for (signature, old, new, body) in [
        (
            "fn f(inout x:i64) -> i64",
            "x >= 0",
            "x >= 5",
            "x = 5; ret 1;",
        ),
        ("fn f(inout x:i64) req x == 0", "x == 0", "x == old(x)", ""),
        (
            "fn f(inout x:i64) -> i64 req x >= 0",
            "x == old(x)",
            "old(x) == x && x >= 0",
            "ret 1;",
        ),
        ("fn f(x:i64) -> i64", "ret == old(x)", "ret == x", "ret x;"),
        (
            "struct A { n:i64 } fn f(inout a:A) -> i64 req a.n == 0",
            "a.n == 0",
            "a.n == old(a.n)",
            "ret 1;",
        ),
    ] {
        let source = |ens: &str| format!("{signature} ens {ens} {{ {body} }}");
        let dir = inputs(&source(old), &source(new));
        agent(&dir, &["verify", "a.word", "--spec-lock=base.word"], 0);
        for args in [CHECK, MERGE] {
            let json = agent(&dir, args, 0);
            assert!(
                json.contains(r#""parallel_safe": true"#)
                    && json.contains(r#""contract_breaks": []"#),
                "{json}"
            );
        }
    }
}

#[test]
fn concurrent_changes_fail_parallel_check() {
    let dir = inputs("fn f() -> i64 { ret 0; }", "fn f() -> i64 { ret 1; }");
    fs::write(dir.0.join("b.word"), "fn f() -> i64 { ret 2; }").unwrap();
    let json = agent(&dir, CHECK, 1);
    assert!(
        json.contains(r#""status": "conflict""#) && json.contains(r#""ok": false"#),
        "{json}"
    );
}

#[test]
fn loop_old_points_to_a_pre_loop_capture() {
    let dir = Scratch::new();
    fs::write(
        dir.0.join("app.word"),
        "fn f(x:i64) { while x > 0 inv x == old(x) { break; } }",
    )
    .unwrap();
    let json = agent(&dir, &["verify", "app.word"], 1);
    assert!(
        json.contains("E_LOOP_OLD")
            && json.contains("let x0 = x;")
            && !json.contains("E_MONO")
            && !json.contains("generic declaration"),
        "{json}"
    );
}

#[cfg(any(unix, windows))]
#[test]
fn certain_edits_preserve_shifted_diagnostics_on_the_same_line() {
    let dir = Scratch::new();
    let app = dir.0.join("app.word");
    let source = "fn f() { let i = 5; while !(i <= 0) { i = i - 1 } } fn bad() -> i64 ens ret >= 0 { io.println(1); ret -1; }";
    fs::write(&app, source).unwrap();
    let preview = agent(&dir, &["fix", "app.word", "--check"], 1);
    assert!(preview.contains(r#""status": "planned""#), "{preview}");
    assert_eq!(fs::read_to_string(&app).unwrap(), source);
    let json = agent(&dir, &["fix", "app.word"], 1);
    assert!(
        json.contains(r#""status": "partial""#) && json.contains("E_POSTCOND_FAIL"),
        "{json}"
    );
    assert_eq!(
        fs::read_to_string(&app).unwrap(),
        source
            .replace("{ i =", "dec i { i =")
            .replace("{ io.", "eff { io } { io.")
    );
}

#[cfg(unix)]
#[test]
fn tests_reuse_seeded_and_user_proofs_before_z3() {
    let dir = Scratch::new();
    let write = |path: &str, source: &str| {
        let path = dir.0.join(path);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, source).unwrap();
    };
    write(
        "project/word-std/Word.toml",
        "[workspace]\nmembers = [\"crates/*\"]\n",
    );
    write(
        "project/word-std/crates/std-example/Word.toml",
        "[package]\nname = \"std-example\"\nkind = \"lib\"\nentry = \"lib.word\"\n",
    );
    let library = "project/word-std/crates/std-example/lib.word";
    write(library, "pub fn answer() -> i64 ens ret == 7 { ret 7; }");
    agent(
        &dir,
        &["ws", "verify", "--seed-std-cache", "project/word-std"],
        0,
    );
    let app = "use std_example::*; fn test_answer() -> i64 { ret answer() - 7; } fn main() -> i64 { ret answer(); }";
    write("app.word", app);
    let cold = agent(&dir, &["test", "app.word", "--std=project/word-std"], 0);
    assert!(cold.contains(r#""cache_hits": 2,"#), "{cold}");
    write(
        "project/Word.toml",
        "[workspace]\nmembers = [\"app\", \"word-std/crates/std-example\"]\n",
    );
    write("project/app/Word.toml", "[package]\nname = \"app\"\nkind = \"bin\"\nentry = \"main.word\"\n[dependencies]\nstd-example = { path = \"../word-std/crates/std-example\" }\n");
    write(
        "project/app/main.word",
        &app.replace("test_answer", "test_workspace")
            .replace("ret answer();", "ret 0;"),
    );
    let verified = agent(&dir, &["ws", "verify", "project"], 0);
    assert!(verified.contains(r#""cache_hits": 1,"#), "{verified}");
    let built = agent(
        &dir,
        &["ws", "build", "project", "--crate=app", "-o", "program"],
        0,
    );
    assert!(built.contains(r#""cache_hits": 3,"#), "{built}");
    agent(&dir, &["test", "project/app"], 0);
    for path in ["app.word", "project/app"] {
        let json = agent(
            &dir,
            &["test", path, "--std=project/word-std", "--solver=z3"],
            0,
        );
        for field in [r#""passed": 1"#, r#""queries": 0"#, r#""fresh_queries": 0"#] {
            assert!(json.contains(field), "{json}");
        }
    }
    write(library, "pub fn answer() -> i64 ens ret == 7 { ret 8; }");
    let json = agent(&dir, &["test", "app.word", "--std=project/word-std"], 1);
    assert!(json.contains("E_POSTCOND_FAIL"), "{json}");
}

#[test]
fn move_closures_hide_sealed_drop_effects_across_generics_and_consumes() {
    let dir = Scratch::new();
    let std_dir = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../std/word-std")
        .canonicalize()
        .unwrap();
    let std_flag = format!("--std={}", std_dir.display());
    let good = dir.0.join("good.word");
    fs::write(
        &good,
        concat!(
            "use std_collections::*;\n",
            "use std_alloc::*;\n",
            "fn run<F: Fn() -> i64 eff { mem }>(cb: F) -> i64 eff { mem } { ret cb(); }\n",
            "fn eat(own v: Vec<i64>) -> i64 eff { mem } { ret v.len(); }\n",
            "fn main() -> i64 eff { mem } {\n",
            "    let v = vec_new::<i64>();\n",
            "    let a = run(move || { ret v.len(); });\n",
            "    let s = string_from_str(\"hi\");\n",
            "    let b = run(move || { ret s.len(); });\n",
            "    let bx = box_new::<i64>(7);\n",
            "    let c = run(move || { let view x = box_at(bx); ret x; });\n",
            "    let w = vec_new::<i64>();\n",
            "    let f = move || -> i64 { ret eat(w); };\n",
            "    ret a +% b +% c +% f();\n",
            "}\n",
        ),
    )
    .unwrap();
    let ok = agent(&dir, &["verify", "good.word", &std_flag], 0);
    assert!(ok.contains(r#""ok": true"#), "{ok}");
    let bad = dir.0.join("bad.word");
    fs::write(
        &bad,
        concat!(
            "use std_collections::*;\n",
            "fn run<F: Fn() -> i64 eff { mem }>(cb: F) -> i64 eff { mem } { ret cb(); }\n",
            "fn main() -> i64 eff { mem } {\n",
            "    let v = vec_new::<i64>();\n",
            "    ret run(move || { let p = mem.alloc(8); let q = mem.realloc(p, 8, 16); mem.free(q, 16); ret v.len(); });\n",
            "}\n",
        ),
    )
    .unwrap();
    let rejected = agent(&dir, &["verify", "bad.word", &std_flag], 1);
    assert!(
        rejected.contains("E_CLOSURE_EFFECT") || rejected.contains("E_EFFECT_DENIED"),
        "{rejected}"
    );
}
