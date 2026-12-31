#[path = "support/formatted.rs"]
mod formatted;

mod support;

use std::fs;
use std::time::{Duration, Instant};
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
    let json = String::from_utf8(output.stdout).unwrap();
    assert_eq!(json.lines().count(), 1, "{json}");
    let (_, envelope) = json
        .split_once(r#""user_trust_assumptions": ["#)
        .unwrap_or_else(|| panic!("{json}"));
    for field in ["std_trust_assumptions", "ffi_calls", "trust_assumptions"] {
        assert_eq!(
            envelope.matches(&format!("\"{field}\": [")).count(),
            1,
            "{json}"
        );
    }
    json
}

fn repair(input: &str, expected: &str, locked: bool) -> String {
    let dir = Scratch::new();
    let file = dir.0.join("input.word");
    fs::write(&file, input).unwrap();
    let mut args = vec!["fix", "input.word"];
    if locked {
        fs::write(dir.0.join("base.word"), input).unwrap();
        args.push("--spec-lock=base.word");
    }
    args.push("--check");
    let preview = agent(&dir, &args, 1);
    assert!(preview.contains(r#""status": "planned""#), "{preview}");
    assert_eq!(fs::read_to_string(&file).unwrap(), input);
    args.pop();
    let fixed = agent(&dir, &args, 0);
    assert!(fixed.contains(r#""status": "fixed""#), "{fixed}");
    assert_eq!(
        fs::read_to_string(&file).unwrap(),
        formatted::expected(&dir.0, expected)
    );
    let clean = agent(&dir, &args, 0);
    assert!(clean.contains(r#""status": "clean""#), "{clean}");
    args[0] = "verify";
    args.push("--no-cache");
    agent(&dir, &args, 0);
    fixed
}

#[test]
fn recursive_fact_replays_with_and_without_spec_lock() {
    let input = "fn fact(n: i64) -> i64 req n >= 0 && n <= 12 ens ret >= 1 {
    if n == 0 { ret 1; }
    let prev = fact(n - 1);
    if prev > 39916800 { ret prev; }
    ret n * prev;
}";
    for locked in [false, true] {
        let fixed = repair(input, &input.replacen("1 {", "1 dec n {", 1), locked);
        assert!(
            fixed.contains(r#""user_trust_assumptions": ["stack_bound"]"#),
            "{fixed}"
        );
    }
}

#[test]
fn skips_a_non_decreasing_parameter_and_preserves_comments() {
    let input = "fn down(x: i64, n: i64) -> i64 req n >= 0 // { dec x\r\n{ if n == 0 { ret x; } ret down(x, n - 1); }";
    repair(input, &input.replace("{ if", "dec n { if"), true);
}

#[test]
fn recursion_measure_cannot_hide_unproved_multiplication() {
    let dir = Scratch::new();
    let input = "fn fact(n: i64) -> i64 req n >= 0 && n <= 21 ens ret >= 1 { if n == 0 { ret 1; } ret n * fact(n - 1); }";
    let file = dir.0.join("input.word");
    fs::write(&file, input).unwrap();
    let json = agent(&dir, &["fix", "input.word", "--no-cache"], 1);
    assert!(
        json.contains("E_INT_OVERFLOW")
            && !json.contains("E_RECURSION_NON_TOTAL")
            && json.contains(r#""status": "partial""#),
        "{json}"
    );
    assert_eq!(
        fs::read_to_string(file).unwrap(),
        input.replace("{ if", "dec n { if")
    );
}

#[test]
fn cache_is_shared_with_verify_unless_disabled() {
    for cached in [true, false] {
        let dir = Scratch::new();
        fs::write(
            dir.0.join("input.word"),
            "fn main() -> i64 ens ret == 0 { ret 0; }",
        )
        .unwrap();
        let mut args = vec!["fix", "input.word"];
        if !cached {
            args.push("--no-cache");
        }
        agent(&dir, &args, 0);
        let json = agent(&dir, &["verify", "input.word"], 0);
        let hits = u8::from(cached);
        assert!(
            json.contains(&format!(r#""cache_hits": {hits},"#)),
            "{json}"
        );
    }
}

#[test]
fn locked_accumulator_gets_bounds_and_missing_measure() {
    for measure in ["", "dec n - i "] {
        let input = format!(
            "fn sum(n: i64) -> i64 req 0 <= n && n <= 1000 ens ret >= 0 && ret <= n * n {{
    let i = 0;
    let s = 0;
    while i < n {measure}{{ s += i; i += 1; }}
    ret s;
}}"
        );
        let missing = if measure.is_empty() { "dec n - i " } else { "" };
        let expected = input.replace(
            "{ s +=",
            &format!("inv 0 <= i && i <= n && 0 <= s && s <= i * n {missing}{{ s +="),
        );
        repair(&input, &expected, true);
    }
}

#[test]
fn budget_limits_initial_verification_without_staging_a_write() {
    let dir = Scratch::new();
    let file = dir.0.join("input.word");
    let mut input = String::new();
    for i in 0..100 {
        input.push_str(&format!(
            "fn count{i}(n: i64) -> i64 req n >= 0 && n <= 1000 ens ret < 0 {{
            let i = 0; let s = 0;
            while i < n {{ let j = 0; while j < i {{ s += j; j += 1; }} i += 1; }}
            ret s;
        }}\n"
        ));
    }
    fs::write(&file, &input).unwrap();
    let start = Instant::now();
    let json = agent(
        &dir,
        &["fix", "input.word", "--budget-ms=10", "--no-cache"],
        1,
    );
    assert!(
        start.elapsed() < Duration::from_secs(2),
        "{:?}",
        start.elapsed()
    );
    assert!(
        json.contains(r#""status": "unresolved""#) && json.contains("E_FIX_BUDGET"),
        "{json}"
    );
    assert_eq!(fs::read_to_string(file).unwrap(), input);
    assert!(!dir.0.join("input.word.fix.tmp").exists());
}

#[test]
fn errors_and_rejections_keep_trust_fields_and_call_sites() {
    let dir = Scratch::new();
    let usage = agent(&dir, &["fix", "--budget-ms=bad"], 2);
    assert!(usage.contains("E_CLI_USAGE"), "{usage}");
    let lib = dir.0.join("kit/crates/helper");
    fs::create_dir_all(&lib).unwrap();
    fs::write(
        dir.0.join("kit/Word.toml"),
        "[workspace]\nmembers = [\"crates/*\"]\n",
    )
    .unwrap();
    fs::write(
        lib.join("Word.toml"),
        "[package]\nname = \"helper\"\nkind = \"lib\"\nentry = \"lib.word\"\n",
    )
    .unwrap();
    fs::write(
        lib.join("lib.word"),
        "pub fn number() -> i64 { ret 7; } fn internal() eff { raw_mem } {}",
    )
    .unwrap();
    let input = r#"use helper::*;
extern "C" fn probe(n: i64) -> i64 eff { ffi };
fn main() -> i64 ens ret == 1 eff { ffi } { ret probe(number()); }"#;
    fs::write(dir.0.join("input.word"), input).unwrap();
    for cmd in ["verify", "fix"] {
        let json = agent(&dir, &[cmd, "input.word", "--std=kit"], 1);
        for needle in [
            r#""user_trust_assumptions": ["ffi"]"#,
            r#""std_trust_assumptions": ["raw_mem"]"#,
            r#""symbol": "probe""#,
            "E_POSTCOND_FAIL",
        ] {
            assert!(json.contains(needle), "{json}");
        }
    }
}

#[test]
fn rejected_workspace_retains_declared_trust() {
    let dir = Scratch::new();
    fs::write(
        dir.0.join("Word.toml"),
        "[package]\nname = \"demo\"\nkind = \"lib\"\nentry = \"lib.word\"\n",
    )
    .unwrap();
    fs::write(
        dir.0.join("lib.word"),
        "pub fn wrong() -> i64 ens ret == 1 eff { diverge } { ret 0; }",
    )
    .unwrap();
    let json = agent(&dir, &["fix", "lib.word"], 1);
    assert!(
        json.contains(r#""user_trust_assumptions": ["diverge"]"#),
        "{json}"
    );
}
