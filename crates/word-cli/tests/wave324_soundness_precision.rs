mod support;

use std::fs;
use support::Scratch;

const MERGE: &[&str] = &[
    "parallel-merge",
    "base/lib.word",
    "a/lib.word",
    "b/lib.word",
    "-o",
    "out.word",
];
const WS_MERGE: &[&str] = &["ws", "parallel-merge", "base", "a", "b", "-o", "out"];
const VERIFY: &[&str] = &["verify", "a/lib.word", "--spec-lock=base/lib.word"];

fn compare(base: &str, edited: &str, command: &[&str], locked: bool, exit: i32) -> String {
    let dir = Scratch::new();
    for (name, source) in [("base", base), ("a", edited), ("b", base)] {
        let root = dir.0.join(name);
        fs::create_dir(&root).unwrap();
        fs::write(
            root.join("Word.toml"),
            "[package]\nname = \"sample\"\nkind = \"lib\"\nentry = \"lib.word\"\n",
        )
        .unwrap();
        fs::write(root.join("lib.word"), source).unwrap();
    }
    let mut cmd = dir.wordc(command);
    if locked {
        cmd.arg("--lock-tests");
    }
    let output = cmd
        .env_remove("WORD_STD")
        .env("WORD_CACHE_DIR", dir.0.join("cache"))
        .arg("--format=agent")
        .output()
        .unwrap();
    assert_eq!(
        output.status.code(),
        Some(exit),
        "{command:?} {edited} {output:?}"
    );
    String::from_utf8(output.stdout).unwrap()
}

fn changes(report: &str) -> &str {
    report
        .split_once("\"test_changes\": [")
        .unwrap()
        .1
        .split(']')
        .next()
        .unwrap()
}

#[test]
fn float_equality_does_not_fix_zero_sign() {
    let base = "pub fn z()->f64 ens ret==0.0 {ret -0.0;}
              fn test_sign()->i64 {if 1.0/z()<0.0 {ret 1;} ret 0;}";
    for command in [VERIFY, MERGE, WS_MERGE] {
        let report = compare(
            base,
            &base.replace("ret -0.0;", "ret 0.0;"),
            command,
            true,
            1,
        );
        assert!(report.contains("locked test helper body"), "{report}");
    }
    let exact = base.replace("ret==0.0", "same_value(ret,-0.0)");
    compare(
        &exact,
        &exact.replace("ret -0.0;", "let x=-0.0;ret x;"),
        VERIFY,
        true,
        0,
    );
    let dependent = base.replace("ret==0.0", "same_value(ret,ret)");
    assert!(compare(
        &dependent,
        &dependent.replace("ret -0.0;", "ret 0.0;"),
        VERIFY,
        true,
        1
    )
    .contains("locked test helper body"));
}

#[test]
fn wrapping_results_are_deterministic() {
    for op in ["+%", "-%", "*%"] {
        let base = format!(
            "pub fn f(a:i64,b:i64)->i64 ens ret==a {op} b {{ret a {op} b;}}
            fn test_f()->i64 {{ret f(1,2);}}"
        );
        let next = base.replace(&format!("ret a {op} b;"), &format!("let r=a {op} b;ret r;"));
        compare(&base, &next, VERIFY, true, 0);
    }
}

#[test]
fn negated_float_equality_and_order() {
    let base = "fn guard(x:f64,y:f64) {if !(x==y) {rt.trap();}}";
    let next = base.replace("!(x==y)", "x!=y");
    compare(base, &next, VERIFY, false, 0);
    compare(&next, base, VERIFY, false, 0);
    let report = compare(
        &base.replace("==", ">="),
        &next.replace("!=", "<"),
        VERIFY,
        false,
        1,
    );
    assert!(report.contains("E_SPEC_WEAKENED"), "{report}");
}

#[test]
fn merges_report_reached_helpers_methods_and_drops() {
    let base = "struct Item {v:i64}
        drop Item(self) {let q=self.v;}
        impl Item {fn check(view self)->i64 {ret self.v;}}
        fn indirect(x:i64)->i64 {ret x;}
        fn run()->i64 {let a=Item {v:1}; ret indirect(a.check());}
        fn test_run()->i64 {ret run();}";
    for (old, new, label) in [
        ("let q=self.v;", "let q=3;", "drop:Item"),
        ("ret self.v;", "ret 0;", "check"),
        ("ret x;", "ret 0;", "indirect"),
    ] {
        for command in [MERGE, WS_MERGE] {
            for locked in [false, true] {
                let report = compare(
                    base,
                    &base.replace(old, new),
                    command,
                    locked,
                    i32::from(locked),
                );
                let tests = changes(&report);
                assert!(
                    tests.contains("agent_a:") && tests.contains(label),
                    "{report}"
                );
                if locked {
                    assert!(report.contains("E_SPEC_WEAKENED"), "{report}");
                }
            }
        }
    }
}

#[test]
fn adjacent_pushes_preserve_interpolation_postconditions() {
    let dir = Scratch::new();
    let source = r#"use std_core::*;
use std_collections::*;
fn set_f(inout x:f64) -> i64 ens x == 1.5 { x = 1.5; ret 0; }
fn set_g(inout x:f32) -> i64 ens x == 1.5 { x = 1.5; ret 0; }
fn set_a0(inout a:[i64; 4]) -> i64 ens a[0] == 99 { a[0] = 99; ret 0; }
fn boom() -> i64 ens false { rt.trap(); }
fn floats() eff { mem } {
    let v: Vec<String> = vec_new();
    let x:f64 = 0.0;
    v.push(f"a");
    v.push(f"b{set_f(x)}");
    assert(x == 1.5);
}
fn singles() eff { mem } {
    let v: Vec<String> = vec_new();
    let x:f32 = 0.0;
    v.push(f"a");
    v.push(f"b{set_g(x)}");
    assert(x == 1.5);
}
fn arrays(inout a: [i64; 4]) eff { mem } {
    let v: Vec<String> = vec_new();
    v.push(f"a");
    v.push(f"b{set_a0(a)}");
    assert(a[0] == 99);
}
fn local_array() eff { mem } {
    let v: Vec<String> = vec_new();
    let a = [0; 4];
    v.push(f"a");
    v.push(f"b{set_a0(a)}");
    assert(a[0] == 99);
}
fn impossible() eff { mem } {
    let v: Vec<String> = vec_new();
    v.push(f"a");
    v.push(f"b{boom()}");
    assert(false);
}"#;
    fs::write(dir.0.join("push.word"), source).unwrap();
    let output = dir
        .wordc(&[
            "verify",
            "push.word",
            concat!("--std=", env!("CARGO_MANIFEST_DIR"), "/../../std/word-std"),
            "--format=agent",
        ])
        .env_remove("WORD_STD")
        .env("WORD_CACHE_DIR", dir.0.join("cache"))
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
}
