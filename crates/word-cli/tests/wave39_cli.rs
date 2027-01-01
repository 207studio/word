mod support;

use std::fs;
use support::Scratch;

const STD: &str = concat!("--std=", env!("CARGO_MANIFEST_DIR"), "/../../std/word-std");
const VECTOR: &str = "use std_collections::*;
fn main() -> i64 eff { mem } {
    let xs: Vec<i64> = vec_new();
    xs.push(1);
    ret xs.get(0);
}";
const LOCK: &[&str] = &["verify", "a.word", "--spec-lock=base.word"];
const CHECK: &[&str] = &["parallel-check", "base.word", "a.word", "b.word"];
const MERGE: &[&str] = &[
    "parallel-merge",
    "base.word",
    "a.word",
    "b.word",
    "-o",
    "out.word",
];

fn write(dir: &Scratch, name: &str, contents: &str) {
    let path = dir.0.join(name);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, contents).unwrap();
}

fn agent(dir: &Scratch, args: &[&str], exit: i32) -> String {
    let output = dir
        .wordc(args)
        .arg("--format=agent")
        .args(matches!(args, ["verify", ..] | ["ws", "verify" | "build", ..]).then_some("--jobs=2"))
        .env_remove("WORD_STD")
        .env("WORD_CACHE_DIR", dir.0.join("cache"))
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(exit), "{args:?}: {output:?}");
    let json = String::from_utf8(output.stdout).unwrap();
    if exit == 0 && !args[0].starts_with("parallel") {
        assert!(
            json.contains(r#""ok": true"#) && json.contains(r#""diagnostics": []"#),
            "{json}"
        );
    }
    json
}

fn count(json: &str, key: &str) -> usize {
    json.split_once(&format!(r#""{key}": "#))
        .unwrap()
        .1
        .split([',', '}'])
        .next()
        .unwrap()
        .parse()
        .unwrap()
}

#[test]
fn formatting_preserves_library_sites_and_relocates_user_sites() {
    let dir = Scratch::new();
    let verify = ["verify", "a.word", STD, "--target=linux-x64"];
    for text in [
        VECTOR.to_owned(),
        VECTOR.replace("ret xs.get(0);", "if xs.get(0) == 0 { rt.trap(); } ret 1;"),
        "fn main() -> i64 { rt.trap(); }".to_owned(),
    ] {
        write(&dir, "a.word", &text);
        let before = agent(&dir, &verify, 0);
        let edited = format!(
            "\n\n{}",
            text.replace("rt.trap()", "  rt.trap()")
                .replace("xs.push(1)", "xs.push( 1 )")
        );
        write(&dir, "a.word", &edited);
        let hit = agent(&dir, &verify, 0);
        assert_eq!(count(&hit, "fresh_queries"), 0, "{hit}");
        assert_eq!(count(&hit, "cache_hits"), count(&hit, "functions"));
        let full = agent(&dir, &[&verify[..], &["--no-cache"]].concat(), 0);
        let fields = |json: &str| json.split_once(r#""trap_sites": "#).unwrap().1.to_owned();
        assert_eq!(fields(&hit), fields(&full));
        if text.contains("rt.trap()") {
            assert_ne!(fields(&before), fields(&hit));
        } else {
            assert!(before.contains("\"trap_sites\""), "{before}");
            assert_eq!(fields(&before), fields(&hit));
        }
    }
}

#[test]
fn build_reuses_workspace_proofs_and_invalidates_private_bodies() {
    let dir = Scratch::new();
    write(
        &dir,
        "Word.toml",
        "[workspace]\nmembers = [\"app\", \"helper\"]\n",
    );
    write(&dir, "app/Word.toml", "[package]\nname = \"app\"\nkind = \"bin\"\nentry = \"main.word\"\ndeps = [\"helper\", \"std-collections\"]\n");
    write(
        &dir,
        "helper/Word.toml",
        "[package]\nname = \"helper\"\nkind = \"lib\"\nentry = \"lib.word\"\n",
    );
    let helper = "fn private() -> i64 ens ret == 1 { ret 1; } pub fn answer() -> i64 ens ret == 1 { ret private(); }";
    write(&dir, "helper/lib.word", helper);
    let main = format!(
        "use helper::*;\n{}",
        VECTOR.replace("xs.push(1)", "xs.push(answer())")
    );
    write(&dir, "app/main.word", &main);
    let run = |cmd, exit| agent(&dir, &["ws", cmd, ".", STD, "--target=linux-x64"], exit);
    let verified = run("verify", 0);
    let built = run("build", 0);
    assert_eq!(
        count(&built, "cache_hits"),
        count(&verified, "functions_verified")
    );
    assert_eq!(count(&built, "fresh_queries"), 0, "{built}");
    assert!(count(&built, "bytes") > 0);
    let warm = run("verify", 0);
    let (_, crates) = warm.split_once(r#""crates": ["#).unwrap();
    assert_eq!(
        crates.matches(r#""verify_us": 0,"#).count(),
        count(&warm, "crates_verified")
    );
    run("audit", 0);
    write(
        &dir,
        "app/main.word",
        &format!("{main}\nfn bad() -> i64 ens ret == 1 {{ ret 0; }}"),
    );
    assert!(run("build", 1).contains("E_POSTCOND_FAIL"));
    write(&dir, "app/main.word", &main);
    write(&dir, "helper/lib.word", &helper.replace("ret 1;", "ret 2;"));
    assert!(run("build", 1).contains("E_POSTCOND_FAIL"));
}

#[test]
fn warning_policy_preserves_warnings_on_warm_verification() {
    let dir = Scratch::new();
    write(
        &dir,
        "Word.toml",
        "[package]\nname = \"app\"\nkind = \"lib\"\nentry = \"a.word\"\n",
    );
    for (src, warning) in [
        ("fn f() eff { diverge } { f(); }", "W_STACK_BOUND"),
        (
            r#"extern "C" fn test()->i64 ens (ret & 1)==1 && ret%2==0 eff {ffi};"#,
            "W_EXTERN_ENS_UNKNOWN",
        ),
        ("fn clean() {}", ""),
    ] {
        write(&dir, "a.word", src);
        for args in [&["verify", "a.word"][..], &["ws", "verify", "."]] {
            let normal = agent(&dir, args, 0);
            assert!(normal.contains(warning), "{normal}");
            let denied = agent(
                &dir,
                &[args, &["--deny-warnings"]].concat(),
                i32::from(!warning.is_empty()),
            );
            if !warning.is_empty() {
                for field in [
                    r#""ok": false"#,
                    r#""status": "rejected""#,
                    "E_WARNINGS_DENIED",
                    warning,
                ] {
                    assert!(denied.contains(field), "{denied}");
                }
            }
        }
    }
}

fn inputs(base: &str, candidate: &str) -> Scratch {
    let dir = Scratch::new();
    for (file, text) in [("base.word", base), ("a.word", candidate), ("b.word", base)] {
        write(&dir, file, text);
    }
    dir
}

#[test]
fn optional_locks_preserve_test_bodies_and_assertion_multiplicity() {
    for (flag, base, candidate) in [
        (
            "--lock-tests",
            "fn test_a() { assert(true); }",
            "fn test_a() {}",
        ),
        (
            "--lock-tests",
            "fn test_a() { let x = 1; }",
            "fn test_a() { let x = 2; }",
        ),
        ("--lock-asserts", "fn f() { assert(true); }", "fn f() {}"),
        (
            "--lock-asserts",
            "fn f(x:i64) { if x == 1 { assert(x == 1); } }",
            "fn f(x:i64) { if x == 1 { assert(true); } }",
        ),
        (
            "--lock-asserts",
            "fn f() { assert(true); assert(true); }",
            "fn f() { assert(true); }",
        ),
    ] {
        let dir = inputs(base, candidate);
        agent(&dir, LOCK, 0);
        assert!(agent(&dir, &[LOCK, &[flag]].concat(), 1).contains("E_SPEC_WEAKENED"));
        agent(&dir, &["verify", "a.word", flag], 2);
    }
    let dir = inputs(
        "fn test_a() { assert(true); }",
        "fn test_a(){\n assert( true ); }",
    );
    agent(
        &dir,
        &[LOCK, &["--lock-tests", "--lock-asserts"]].concat(),
        0,
    );
    write(&dir, "a.word", "fn other() {}");
    assert!(agent(&dir, &[LOCK, &["--lock-tests"]].concat(), 1).contains("E_SPEC_WEAKENED"));
    write(
        &dir,
        "a.word",
        "fn test_a() { assert(true); assert(2 > 1); }",
    );
    agent(&dir, &[LOCK, &["--lock-asserts"]].concat(), 0);
}

#[test]
fn locked_assertions_preserve_reachability_and_conditions() {
    let base = "fn f(y:i64) -> i64 req y > 0 { assert(y > 0); ret y; }";
    let args = [LOCK, &["--lock-asserts"]].concat();
    for body in [
        "if false { assert(y > 0); } ret y;",
        "if y > 0 { assert(y > 0); } ret y;",
        "ret y; assert(y > 0);",
        "if y > 0 { ret y; } assert(y > 0); ret y;",
        "assert(true); ret y;",
        "ret y;",
    ] {
        let dir = inputs(base, &base.replace("assert(y > 0); ret y;", body));
        let out = agent(&dir, &args, 1);
        assert!(out.contains("E_SPEC_WEAKENED"), "{body}: {out}");
    }
    for body in [
        "assert(y > 0); let z = 1; ret y;",
        "let z = 1; assert(0 < y); ret y;",
        "assert(y != 0); assert(y > 0); ret y;",
    ] {
        let dir = inputs(base, &base.replace("assert(y > 0); ret y;", body));
        agent(&dir, &args, 0);
    }
    for base in [
        "fn f(y:i64) { if y > 0 { assert(y > 0); } }",
        "fn f(y:i64) { while y > 0 { assert(y > 0); break; } }",
    ] {
        let candidate = base
            .replace("y > 0", "0 < y")
            .replace("assert(0 < y);", "assert(y != 0); assert(0 < y);");
        agent(&inputs(base, &candidate), &args, 0);
    }
}

#[test]
fn locked_assertions_preserve_guards_inputs_and_helpers() {
    let base = "fn positive(x:i64) -> bool { ret x > 0; }
        fn check(x:i64) -> bool { ret positive(x); }
        fn gate(x:i64) -> bool { ret x != 0; }
        fn f(x:i64) req x > 0 { let y = x; if gate(y) { assert(check(y)); } }";
    let args = [LOCK, &["--lock-asserts"]].concat();
    for (old, new) in [
        ("ret x > 0", "ret true"),
        ("ret x != 0", "ret false"),
        ("let y = x;", "let y = 1;"),
        ("if gate(y)", "y = 1; if gate(y)"),
        ("if gate(y)", "if !gate(y)"),
    ] {
        let dir = inputs(base, &base.replace(old, new));
        let out = agent(&dir, &args, 1);
        assert!(out.contains("E_SPEC_WEAKENED"), "{new}: {out}");
    }
    let base = "fn set(inout y:i64) { y = 1; } fn f() { let y = 0; set(y); assert(y > 0); }";
    let dir = inputs(base, &base.replace("y = 1", "y = 2"));
    let out = agent(&dir, &args, 1);
    assert!(out.contains("changed locked function body"), "{out}");
}

#[test]
fn locked_assertions_preserve_match_loop_and_try_paths() {
    for (base, old, new) in [
        (
            "fn f(y:i64) { match y > 0 { true => { assert(y > 0); }, false => {} } }",
            "match y > 0",
            "match false",
        ),
        (
            "fn f(y:i64) { while y > 0 { assert(y > 0); break; } }",
            "assert(y > 0); break;",
            "break; assert(y > 0);",
        ),
        (
            "fn f(y:i64) { while y > 0 { assert(y > 0); break; } }",
            "assert(y > 0);",
            "continue; assert(y > 0);",
        ),
        (
            "fn f() { let y = 2; while y > 0 { assert(y > 0); y = y - 1; } }",
            "y = y - 1;",
            "y = 0;",
        ),
        (
            "enum Option<T> { None, Some(T) }
             fn f(o:Option<i64>) -> Option<i64> { assert(true); let y = o?; ret .Some(y); }",
            "assert(true); let y = o?;",
            "let y = o?; assert(true);",
        ),
    ] {
        let dir = inputs(base, &base.replace(old, new));
        let out = agent(&dir, &[LOCK, &["--lock-asserts"]].concat(), 1);
        assert!(out.contains("E_SPEC_WEAKENED"), "{new}: {out}");
    }
}

#[test]
fn pure_guard_flips_are_equivalent_in_verification_and_merge() {
    for (old, new, exit) in [
        ("n == 0", "0 == n", 0),
        ("n != 0", "0 != n", 0),
        ("n < 10", "10 > n", 0),
        ("n <= 10", "10 >= n", 0),
        ("n == 0", "n == 1", 1),
        ("n == 0", "n <= 0", 1),
        ("id(n) == 0", "0 == id(n)", 1),
    ] {
        let base = format!(
            "fn id(x:i64) -> i64 {{ ret x; }} pub fn f(n:i64) {{ if {old} {{ rt.trap(); }} }}"
        );
        let dir = inputs(&base, &base.replace(old, new));
        for args in [LOCK, CHECK, MERGE] {
            let out = agent(&dir, args, exit);
            assert_eq!(out.contains("E_SPEC_WEAKENED"), exit == 1, "{out}");
            if args != LOCK {
                for field in [
                    "user_trust_assumptions",
                    "std_trust_assumptions",
                    "ffi_calls",
                    "warnings",
                ] {
                    assert!(out.contains(&format!(r#""{field}": ["#)), "{out}");
                }
            }
        }
    }
}

#[test]
fn field_guards_normalize_but_their_helpers_stay_locked() {
    let base = "struct S { n:i64 } fn f(view s:S) { if s.n < 10 && s.n != 0 { rt.trap(); } }";
    let dir = inputs(
        base,
        &base.replace("s.n < 10 && s.n != 0", "10 > s.n && 0 != s.n"),
    );
    agent(&dir, LOCK, 0);
    agent(&dir, MERGE, 0);
    let base = "fn bad(n:i64) -> bool { ret n == 0; } fn f(n:i64) { if bad(n) { rt.trap(); } }";
    let dir = inputs(base, &base.replace("n == 0", "n == 1"));
    let out = agent(&dir, LOCK, 1);
    assert!(
        out.contains("changed locked function body") && out.contains("rt.trap() guard"),
        "{out}"
    );
}

#[test]
fn new_functions_are_changes_without_strengthening_the_baseline() {
    let dir = inputs(
        "fn f() {}",
        "fn f() {} fn added() -> i64 ens ret == 1 { ret 1; }",
    );
    let out = agent(&dir, CHECK, 0);
    assert!(
        out.contains(r#""agent_a_units": ["added"]"#)
            && out.contains(r#""contract_strengthenings": []"#),
        "{out}"
    );
}

#[test]
fn relocated_ffi_sites_follow_the_current_tokens_and_path() {
    let dir = Scratch::new();
    write(
        &dir,
        "kit/Word.toml",
        "[workspace]\nmembers = [\"crates/*\"]\n",
    );
    write(
        &dir,
        "kit/crates/helper/Word.toml",
        "[package]\nname = \"helper\"\nkind = \"lib\"\nentry = \"lib.word\"\n",
    );
    write(
        &dir,
        "kit/crates/helper/lib.word",
        "pub fn number() -> i64 { ret 7; }",
    );
    let src = r#"use helper::*;
extern "C" fn probe(n: i64) -> i64 eff { ffi };
fn main() -> i64 eff { ffi } {
    ret probe(number());
}"#;
    write(&dir, "a.word", src);
    agent(&dir, &["verify", "a.word", "--std=kit"], 0);
    write(
        &dir,
        "b.word",
        &format!("\n{}", src.replace("ret probe", "ret   probe")),
    );
    let moved = agent(&dir, &["verify", "b.word", "--std=kit"], 0);
    assert!(
        moved.contains(r#""file": "b.word", "line": 5, "col": 11"#),
        "{moved}"
    );
    assert_eq!(count(&moved, "fresh_queries"), 0);
    assert_eq!(count(&moved, "cache_hits"), count(&moved, "functions"));
}
