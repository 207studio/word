mod support;

use std::fs;
use std::path::Path;
use support::Scratch;

fn invoke(dir: &Scratch, args: &[&str], exit: i32) -> String {
    let mut command = dir.wordc(args);
    command
        .env_remove("WORD_STD")
        .env("WORD_CACHE_DIR", dir.0.join("cache"));
    if args[0] != "ws" {
        command.env(
            "WORD_STD",
            Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("../../std/word-std")
                .canonicalize()
                .unwrap(),
        );
    }
    if args[0] != "run" {
        command.arg("--format=agent");
    }
    let output = command.output().unwrap();
    assert_eq!(output.status.code(), Some(exit), "{args:?} {output:?}");
    if args.contains(&"--leak-check") {
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(
            stderr.lines().any(|line| line == "live_heap_blocks=0"),
            "{stderr}"
        );
    }
    String::from_utf8(output.stdout).unwrap()
}

#[test]
fn nested_get_copies_the_sequence_without_leaks() {
    let dir = Scratch::new();
    for (ty, value, expected) in [("i64", "42", "42\n"), ("String", r#"f"word""#, "word\n")] {
        let source = format!(
            r#"use std_collections::*;
fn main() -> i64 eff {{ mem, io }} {{
    let rows: Vec<Vec<{ty}>> = vec_new();
    let row: Vec<{ty}> = vec_with_capacity(8);
    row.push({value});
    rows.push(row);
    let copy: Vec<{ty}> = rows.get(0);
    assert(same_value(copy, seq_get(rows.items, 0)));
    if copy.len() != 1 {{ ret 1; }}
    io.println(copy.get(0));
    ret 0;
}}"#
        );
        fs::write(dir.0.join("main.word"), source).unwrap();
        invoke(&dir, &["verify", "main.word", "--no-cache"], 0);
        let output = invoke(&dir, &["run", "main.word", "--interp", "--leak-check"], 0);
        assert_eq!(output, expected);
    }
}

#[test]
fn nested_clone_rejects_changed_elements_and_length() {
    let dir = Scratch::new();
    for mutation in ["copy.set(0, 7);", "copy.push(7);"] {
        let source = format!(
            r#"use std_collections::*;
fn broken(view rows: Vec<Vec<i64>>) -> Vec<i64>
    req rows.len == 1
    ens same_value(ret, seq_get(rows.items, 0))
    eff {{ mem }}
{{
    let copy: Vec<i64> = rows.get(0);
    if copy.len() == 0 {{ rt.trap(); }}
    {mutation}
    ret copy;
}}
fn main() -> i64 {{ ret 0; }}"#
        );
        fs::write(dir.0.join("main.word"), source).unwrap();
        let json = invoke(&dir, &["verify", "main.word", "--no-cache"], 1);
        assert!(
            json.contains("E_POSTCOND_FAIL") && json.contains("root__broken"),
            "{json}"
        );
    }
}

#[test]
fn safe_allocations_require_release_on_every_path() {
    let dir = Scratch::new();
    for source in [
        "fn main() -> i64 eff { mem } { let p = mem.alloc(64); ret 0; }",
        "fn f(c: bool) -> i64 eff { mem } { let p = mem.alloc(64); if c { mem.free(p, 64); } ret 0; }",
        "fn main() -> i64 eff { mem } { let p = mem.alloc(64); p = mem.alloc(32); mem.free(p, 32); ret 0; }",
    ] {
        fs::write(dir.0.join("main.word"), source).unwrap();
        let json = invoke(&dir, &["verify", "main.word", "--no-cache"], 1);
        assert!(json.contains("E_MEMORY_LEAK"), "{json}");
        assert!(json.contains("free the allocation or transfer ownership before returning"), "{json}");
        assert!(!json.contains("E_USE_AFTER_FREE"), "{json}");
    }
}

#[test]
fn raw_memory_keeps_explicit_trust_and_liveness_checks() {
    let dir = Scratch::new();
    let file = dir.0.join("main.word");
    let source = "fn main() -> i64 eff { mem, raw_mem } { let p = mem.alloc(64); ret 0; }";
    fs::write(&file, source).unwrap();
    let args = ["verify", "main.word", "--no-cache"];
    let json = invoke(&dir, &args, 0);
    assert!(
        json.contains(r#""user_trust_assumptions": ["raw_mem"]"#),
        "{json}"
    );
    fs::write(
        &file,
        source.replace("ret 0;", "mem.free(p, 64); mem.free(p, 64); ret 0;"),
    )
    .unwrap();
    let json = invoke(&dir, &args, 1);
    assert!(json.contains("E_USE_AFTER_FREE"), "{json}");
    assert!(!json.contains("E_MEMORY_LEAK"), "{json}");
}

#[test]
fn inferred_payloads_print_and_format_without_leaks() {
    let dir = Scratch::new();
    fs::write(
        dir.0.join("main.word"),
        r#"use std_core::*;
use std_collections::*;
fn main() -> i64 eff { mem, io } {
    let s = Option::Some(f"opt");
    if let .Some(q) = s { io.println(q); io.println(f"{q}"); }
    let other = Option::Some(f"match");
    match other { .Some(q) => io.println(q), .None => {} }
    let r = Result::Ok(f"ok");
    if let .Ok(v) = r { io.println(f"got={v}"); }
    let err = Result::Err(f"bad");
    match err { .Err(e) => io.println(f"err={e}"), .Ok(_) => {} }
    let n = Option::Some(42);
    if let .Some(x) = n { io.println(f"n={x}"); }
    if let .Ok(b) = Result::Ok(true) { io.println(f"b={b}"); }
    let bytes = Option::Some("abc");
    if let .Some(t) = bytes { io.println(f"bytes={t}"); }
    let d = Result::Ok(2.5);
    if let .Ok(v) = d { io.println(f"d={v}"); }
    ret 0;
}"#,
    )
    .unwrap();
    invoke(&dir, &["verify", "main.word"], 0);
    let output = invoke(&dir, &["run", "main.word", "--interp", "--leak-check"], 0);
    assert_eq!(
        output,
        "opt\nopt\nmatch\ngot=ok\nerr=bad\nn=42\nb=true\nbytes=abc\nd=2.5\n"
    );
}

#[test]
fn fix_offers_fs_edits_for_helper_and_caller_without_granting_access() {
    let dir = Scratch::new();
    let file = dir.0.join("main.word");
    let source = r#"use std_core::*;
use std_collections::*;
use std_fs::*;
fn save() -> i64 { let r = write_all("/tmp/x.txt", "abc"); ret 0; }
fn main() -> i64 { ret save(); }"#;
    fs::write(&file, source).unwrap();
    let verify = invoke(&dir, &["verify", "main.word"], 1);
    assert_eq!(verify.matches(r#""replacement":"eff { fs } ""#).count(), 2);
    let json = invoke(&dir, &["fix", "main.word"], 1);
    let (plan, diagnostics) = json.split_once(r#""diagnostics": "#).unwrap();
    assert_eq!(plan.matches(r#""applicability":"suggested""#).count(), 2);
    assert_eq!(
        diagnostics
            .matches(r#""replacement":"eff { fs } ""#)
            .count(),
        2
    );
    for needle in ["{ let r", "{ ret save"] {
        let start = source.find(needle).unwrap();
        assert!(
            plan.contains(&format!(r#""start_byte":{start},"#)),
            "{plan}"
        );
    }
    assert_eq!(fs::read_to_string(file).unwrap(), source);
}

#[test]
fn fix_applies_mem_and_keeps_os_for_review() {
    let dir = Scratch::new();
    let file = dir.0.join("main.word");
    let source = r#"use std_core::*;
use std_collections::*;
use std_os::*;
fn collect() -> i64 { let r = args(); ret 0; }
fn main() -> i64 { ret collect(); }"#;
    fs::write(&file, source).unwrap();
    let verify = invoke(&dir, &["verify", "main.word"], 1);
    assert_eq!(verify.matches(r#""replacement":"eff { os } ""#).count(), 2);
    let args = ["fix", "main.word", "--allow-safe-effects"];
    let json = invoke(&dir, &args, 1);
    let (plan, diagnostics) = json.split_once(r#""diagnostics": "#).unwrap();
    assert!(plan.contains(r#""status": "partial""#), "{plan}");
    assert_eq!(plan.matches(r#""applicability":"certain""#).count(), 2);
    assert_eq!(diagnostics.matches(r#""replacement":", os""#).count(), 2);
    assert_eq!(
        diagnostics
            .matches(r#""applicability":"suggested""#)
            .count(),
        2
    );
    let expected = source.replace("i64 {", "i64 eff { mem } {");
    assert_eq!(fs::read_to_string(&file).unwrap(), expected);
    invoke(&dir, &args, 1);
    assert_eq!(fs::read_to_string(file).unwrap(), expected);
}

#[test]
fn certain_io_repairs_survive_unresolved_effects() {
    let dir = Scratch::new();
    let file = dir.0.join("main.word");
    for effect in ["net", "raw_mem"] {
        let source = format!(
            "fn op() eff {{ {effect} }} {{}}\nfn helper() {{ io.println(1); op(); }}\nfn main() {{ helper(); }}"
        );
        fs::write(&file, &source).unwrap();
        let json = invoke(&dir, &["fix", "main.word"], 1);
        let (plan, diagnostics) = json.split_once(r#""diagnostics": "#).unwrap();
        assert!(plan.contains(r#""status": "partial""#), "{plan}");
        assert_eq!(plan.matches(r#""replacement":"eff { io } ""#).count(), 2);
        assert_eq!(
            diagnostics.matches(r#""code": "E_EFFECT_DENIED""#).count(),
            2
        );
        assert_eq!(
            diagnostics.matches(r#""edits": []"#).count(),
            if effect == "raw_mem" { 2 } else { 0 }
        );
        assert_eq!(
            fs::read_to_string(&file).unwrap(),
            source.replace("() {", "() eff { io } {")
        );
    }
}

#[test]
fn workspace_test_lock_checks_bodies_even_after_unlocked_verification() {
    let dir = Scratch::new();
    for workspace in ["base", "candidate"] {
        let root = dir.0.join(workspace);
        fs::create_dir_all(root.join("lib")).unwrap();
        fs::write(root.join("Word.toml"), "[workspace]\nmembers = [\"lib\"]\n").unwrap();
        fs::write(
            root.join("lib/Word.toml"),
            "[package]\nname = \"lib\"\nkind = \"lib\"\nentry = \"lib.word\"\n",
        )
        .unwrap();
        fs::write(
            root.join("lib/lib.word"),
            "fn test_value() -> i64 { ret 0; }",
        )
        .unwrap();
    }
    let args = [
        "ws",
        "verify",
        "candidate",
        "--spec-lock=base",
        "--lock-tests",
    ];
    invoke(&dir, &args, 0);
    fs::write(
        dir.0.join("candidate/lib/lib.word"),
        "fn test_value() -> i64 { ret 1; }",
    )
    .unwrap();
    invoke(&dir, &args[..4], 0);
    let json = invoke(&dir, &args, 1);
    assert!(
        json.contains("E_SPEC_WEAKENED") && json.contains("changed locked test body"),
        "{json}"
    );
    let usage = invoke(&dir, &["ws", "verify", "candidate", "--lock-tests"], 2);
    assert!(usage.contains("E_CLI_USAGE") && usage.contains("--spec-lock"));
}

#[test]
fn inline_if_contract_hint_explains_implication() {
    let dir = Scratch::new();
    for source in [
        "fn f(b: bool) -> i64 ens ret == (if b { 1 } else { 0 }) { ret 0; }",
        "fn f(b: bool) req (if b { true } else { false }) {}",
        "fn f(b: bool) { assert(if b { true } else { false }); }",
        "fn f(b: bool) { while b inv (if b { true } else { false }) {} }",
    ] {
        fs::write(dir.0.join("main.word"), source).unwrap();
        let json = invoke(&dir, &["verify", "main.word"], 1);
        for needle in [
            "E_PROOF_PURITY",
            "(cond ==> a) && (!cond ==> b)",
            "mark helper as `ghost fn`",
        ] {
            assert!(json.contains(needle), "{json}");
        }
    }
}
