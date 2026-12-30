mod support;

use std::fs;
use support::Scratch;

const LOCK: &str = "--spec-lock=base.word";
const SAFE: &str = "--allow-safe-effects";
const ALLOW: &str = "--allow-contract-weakening";
const HELPER: &str = "fn in_range(x: i64) -> bool { ret x >= 1; }";

fn inputs(base: &str, candidate: &str) -> Scratch {
    let dir = Scratch::new();
    fs::write(dir.0.join("base.word"), base).unwrap();
    fs::write(dir.0.join("a.word"), candidate).unwrap();
    fs::write(dir.0.join("b.word"), base).unwrap();
    dir
}

fn run(dir: &Scratch, args: &[&str], exit: i32) -> String {
    let mut command = dir.wordc(args);
    if args[0] != "fmt" {
        command.arg("--format=agent");
    }
    let output = command.env_remove("WORD_STD").output().unwrap();
    assert_eq!(output.status.code(), Some(exit), "{args:?}: {output:?}");
    String::from_utf8(output.stdout).unwrap()
}

fn locked(dir: &Scratch, exit: i32) {
    let report = run(dir, &["verify", "a.word", LOCK, "--no-cache"], exit);
    if exit == 1 {
        assert!(report.contains("E_SPEC_WEAKENED"), "{report}");
    }
}

#[test]
fn direct_and_transitive_helpers_are_locked() {
    for contract in [
        "fn f(x:i64) -> bool ens ret ==> in_range(x) { ret false; }",
        "fn f(x:i64) req in_range(x) {}",
        "fn f(x:i64{in_range(x)}) {}",
        "fn f() -> i64{in_range(ret)} { ret 1; }",
        "fn valid(x:i64) -> bool { ret in_range(x); }\nghost fn good(x:i64) -> bool { ret valid(x); }\nfn f(x:i64) req good(x) {}",
        "lemma fn check(x:i64) { assert(in_range(x) || x < 1); }",
        "struct S { x:i64 } inv in_range(x)",
        "opaque struct S { x:i64 } model valid: bool = in_range(x)",
        "iface I { fn f(view self, x:i64) req in_range(x); }",
        r#"extern "C" fn f(x:i64) req in_range(x);"#,
    ] {
        let base = format!("{HELPER}\n{contract}\n");
        locked(&inputs(&base, &base.replace(">= 1", ">= 0")), 1);
    }
    let base = format!("{HELPER}\nfn f(x:i64) -> bool {{ ret in_range(x); }}");
    locked(&inputs(&base, &base.replace(">= 1", ">= 0")), 0);
}

#[test]
fn helper_signature_and_canonical_body_are_locked() {
    let base = format!("{HELPER}\nfn f(x:i64) req in_range(x) {{}}");
    locked(&inputs(&base, &base.replace("x >= 1", "(x>=1)")), 0);
    locked(&inputs(&base, &base.replace(HELPER, "")), 1);
    locked(&inputs(&base, &base.replacen("i64", "i32", 1)), 1);
    locked(
        &inputs(&base, &base.replace("bool {", "bool ens true {")),
        1,
    );
}

#[test]
fn stronger_upper_bound_is_accepted() {
    for req in ["", "req in_range(x)"] {
        let base = format!("{HELPER}\nfn f(x:i64) -> i64 {req} ens ret <= 100 {{ ret 1; }}");
        locked(&inputs(&base, &base.replace("100", "99")), 0);
        locked(&inputs(&base, &base.replace("100", "101")), 1);
    }
}

#[test]
fn weaker_disjunctive_precondition_is_accepted() {
    let base = "fn ok_in(x:i64) -> bool { ret x <= 50; }\nfn f(x:i64) req ok_in(x) {}";
    locked(
        &inputs(
            base,
            &base.replace("req ok_in(x)", "req ok_in(x) || x == 60"),
        ),
        0,
    );
    locked(
        &inputs(
            base,
            &base.replace("req ok_in(x)", "req ok_in(x) && x == 1"),
        ),
        1,
    );
}

fn merge(dir: &Scratch, allow: bool, exit: i32) -> String {
    let mut args = vec![
        "parallel-merge",
        "base.word",
        "a.word",
        "b.word",
        "-o",
        "out.word",
    ];
    if allow {
        args.push(ALLOW);
    }
    run(dir, &args, exit)
}

#[test]
fn parallel_operations_detect_body_only_weakening() {
    let base = format!("{HELPER}\nfn f(x:i64) req in_range(x) {{}}\n");
    let dir = inputs(&base, &base.replace(">= 1", ">= 0"));
    let check = run(
        &dir,
        &["parallel-check", "base.word", "a.word", "b.word"],
        1,
    );
    for report in [check, merge(&dir, false, 1)] {
        assert!(report.contains(r#""parallel_safe": false"#), "{report}");
        assert!(
            report.contains(r#""contract_weakenings": ["agent_a:in_range"]"#),
            "{report}"
        );
    }
    assert!(!dir.0.join("out.word").exists());
    merge(&dir, true, 0);
    assert!(fs::read_to_string(dir.0.join("out.word"))
        .unwrap()
        .contains(">= 0"));
}

#[test]
fn weakening_requires_explicit_permission_before_publication() {
    let base = "fn f() -> i64 ens ret <= 100 { ret 1; }\n";
    let dir = inputs(base, &base.replace("100", "101"));
    let report = merge(&dir, false, 1);
    for field in [
        r#""ok": false"#,
        r#""status": "contract_weakened""#,
        r#""contract_changes": ["agent_a:f"]"#,
        r#""contract_weakenings": ["agent_a:f"]"#,
        r#""contract_strengthenings": []"#,
    ] {
        assert!(report.contains(field), "{report}");
    }
    let out = dir.0.join("out.word");
    assert!(!out.exists());
    fs::write(&out, "unchanged").unwrap();
    merge(&dir, false, 1);
    assert_eq!(fs::read_to_string(&out).unwrap(), "unchanged");
    assert!(merge(&dir, true, 0).contains("merged_and_proven"));
    assert!(fs::read_to_string(&out).unwrap().contains("101"));
    fs::write(dir.0.join("a.word"), base.replace("100", "99")).unwrap();
    let report = merge(&dir, false, 0);
    assert!(
        report.contains(r#""contract_strengthenings": ["agent_a:f"]"#),
        "{report}"
    );
    assert!(fs::read_to_string(out).unwrap().contains("99"));
}

#[test]
fn verify_matches_locked_safe_effect_repair() {
    let base = "fn f() { io.println(1) }";
    let dir = inputs(base, base);
    run(&dir, &["fix", "a.word", LOCK, SAFE], 0);
    assert!(fs::read_to_string(dir.0.join("a.word"))
        .unwrap()
        .contains("eff { io }"));
    locked(&dir, 1);
    run(&dir, &["verify", "a.word", SAFE, LOCK], 0);
    for args in [
        vec!["verify", "a.word", SAFE],
        vec!["verify", "a.word", LOCK, SAFE, SAFE],
    ] {
        assert!(run(&dir, &args, 2).contains("E_CLI_USAGE"));
    }
    fs::write(dir.0.join("a.word"), "fn f() eff { ffi } {}").unwrap();
    assert!(run(&dir, &["verify", "a.word", LOCK, SAFE], 1).contains("E_SPEC_WEAKENED"));
}

#[test]
fn invalid_input_is_never_formatted() {
    for src in ["fn f(){/* block comment */}", "fn f( {", "fn f(){ @@@ }"] {
        let dir = inputs(src, src);
        for args in [vec!["fmt", "a.word"], vec!["fmt", "--check", "a.word"]] {
            assert!(run(&dir, &args, 2).is_empty());
            assert_eq!(fs::read_to_string(dir.0.join("a.word")).unwrap(), src);
        }
    }
    let valid = "fn f(){}";
    let dir = inputs("fn bad( {", valid);
    run(&dir, &["fmt", "a.word", "b.word"], 2);
    assert_eq!(fs::read_to_string(dir.0.join("a.word")).unwrap(), valid);
}
