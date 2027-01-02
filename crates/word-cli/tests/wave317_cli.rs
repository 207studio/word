mod support;

use std::fs;
use std::process::Command;
use support::Scratch;

fn write(dir: &Scratch, path: &str, text: &str) {
    let path = dir.0.join(path);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, text).unwrap();
}

fn command(dir: &Scratch, args: &[&str]) -> Command {
    let mut cmd = dir.wordc(args);
    cmd.env_remove("WORD_STD")
        .env("WORD_CACHE_DIR", dir.0.join("cache"));
    cmd
}

fn agent(dir: &Scratch, args: &[&str], exit: i32) -> String {
    let out = command(dir, args).arg("--format=agent").output().unwrap();
    assert_eq!(out.status.code(), Some(exit), "{args:?}: {out:?}");
    let json = String::from_utf8(out.stdout).unwrap();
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
fn float_const_casts_preserve_upper_u64_values() {
    for (value, expected) in [
        ("9223372036854775808.0", "9223372036854775808"),
        ("18446744073709549568.0", "18446744073709549568"),
        ("(9223372036854775808.0 as f32)", "9223372036854775808"),
    ] {
        let dir = Scratch::new();
        let source = format!(
            "const U: u64 = {value} as u64; fn main() -> i64 {{ if U == {expected} {{ ret 0; }} ret 1; }}"
        );
        write(&dir, "main.word", &source);
        for args in [
            &["verify", "main.word"][..],
            &["build", "main.word", "-o", "app"],
            &["run", "main.word"],
            &["run", "main.word", "--interp"],
        ] {
            let out = command(&dir, args).output().unwrap();
            assert!(out.status.success(), "{source} {args:?}: {out:?}");
        }
    }
}

#[test]
fn float_const_casts_reject_out_of_range_values() {
    let dir = Scratch::new();
    for source in [
        "const A: i8 = 1000.0 as i8;",
        "const B: u64 = 18446744073709551616.0 as u64;",
    ] {
        write(&dir, "input.word", source);
        let json = agent(&dir, &["verify", "input.word"], 1);
        assert!(json.contains("E_CAST_RANGE"), "{source}: {json}");
    }
}

#[test]
fn empty_input_warns_and_can_be_denied() {
    let dir = Scratch::new();
    for text in ["", " \n\t", "// nothing here\n  // still empty"] {
        write(&dir, "input.word", text);
        let verify = ["verify", "input.word"];
        let result = agent(&dir, &verify, 0);
        assert!(
            result.contains(r#""warnings": [{"code": "W_EMPTY_INPUT", "file": "input.word""#),
            "{result}"
        );
        assert_eq!(count(&result, "functions"), 0);
        let out = command(&dir, &verify).output().unwrap();
        assert!(out.status.success(), "{out:?}");
        let stderr = String::from_utf8(out.stderr).unwrap();
        assert!(
            stderr.contains("warning[W_EMPTY_INPUT] input.word:1:1"),
            "{stderr}"
        );
        let denied = agent(&dir, &["verify", "input.word", "--deny-warnings"], 1);
        assert!(
            denied.contains("E_WARNINGS_DENIED")
                && denied.contains("W_EMPTY_INPUT")
                && denied.contains(r#""status": "rejected""#),
            "{denied}"
        );
    }
    for source in [
        "fn f() {}",
        "fn test_ok() {}",
        "const N: i64 = 1;",
        "type Count = i64",
        "struct S { n: i64 }",
        "enum Answer { Yes, No }",
        "iface Value { fn get(view self: Self) -> i64; }",
        r#"extern "C" fn probe() -> i64 eff { ffi };"#,
    ] {
        write(&dir, "input.word", source);
        let json = agent(&dir, &["verify", "input.word", "--deny-warnings"], 0);
        assert!(!json.contains("W_EMPTY_INPUT"), "{source}: {json}");
    }
}

fn seeded(dir: &Scratch, functions: usize) {
    write(
        dir,
        "kit/Word.toml",
        "[workspace]\nmembers = [\"crates/*\"]\n",
    );
    write(
        dir,
        "kit/crates/std-base/Word.toml",
        "[package]\nname = \"std-base\"\nkind = \"lib\"\nentry = \"lib.word\"\n",
    );
    let lib = (0..functions)
        .map(|n| format!("pub fn value{n}() -> i64 ens ret == {n} {{ ret {n}; }}\n"))
        .collect::<String>();
    write(dir, "kit/crates/std-base/lib.word", &lib);
    agent(dir, &["ws", "verify", "kit", "--seed-std-cache"], 0);
    assert!(!dir.0.join("cache").exists());
}

#[test]
fn seed_only_rechecks_user_functions_even_with_warm_receipts() {
    let dir = Scratch::new();
    seeded(&dir, 12);
    write(&dir, "app.word", "use std_base::*; fn main() -> i64 ens ret == 0 { ret value0(); } fn test_zero() -> i64 { ret value0(); }");
    let check = |cmd| {
        let run = |flags: &[&str]| {
            agent(
                &dir,
                &[&[cmd, "app.word", "--std=kit"][..], flags].concat(),
                0,
            )
        };
        let seed = run(&["--no-user-cache"]);
        assert!(count(&seed, "cache_hits") >= 12, "{seed}");
        assert!(
            count(&seed, "cache_hits") < count(&seed, "functions"),
            "{seed}"
        );
        assert!(count(&seed, "fresh_queries") > 0, "{seed}");
        let cold = run(&["--no-cache"]);
        assert_eq!(count(&cold, "cache_hits"), 0, "{cold}");
        assert!(
            count(&cold, "fresh_queries") > count(&seed, "fresh_queries"),
            "{cold} {seed}"
        );
        assert!(!dir.0.join("cache").exists());
    };
    check("verify");
    #[cfg(unix)]
    check("test");
    let verify = &["verify", "app.word", "--std=kit"];
    agent(&dir, verify, 0);
    let warm = agent(&dir, verify, 0);
    assert_eq!(
        count(&warm, "cache_hits"),
        count(&warm, "functions"),
        "{warm}"
    );
    let bypass = agent(&dir, &[&verify[..], &["--no-user-cache"]].concat(), 0);
    assert!(
        count(&bypass, "fresh_queries") > 0
            && count(&bypass, "cache_hits") < count(&bypass, "functions"),
        "{bypass}"
    );
    for flags in [
        ["--no-cache", "--no-user-cache"],
        ["--no-user-cache", "--no-cache"],
    ] {
        let full = agent(&dir, &[&verify[..], &flags].concat(), 0);
        assert_eq!(count(&full, "cache_hits"), 0, "{full}");
    }
}

#[test]
fn first_audits_reuse_full_verification_but_invalidate_changed_input() {
    let dir = Scratch::new();
    seeded(&dir, 427);
    write(
        &dir,
        "app/Word.toml",
        "[package]\nname = \"app\"\nkind = \"bin\"\nentry = \"main.word\"\ndeps = [\"std-base\"]\n",
    );
    let source = "use std_base::*; fn main() -> i64 ens ret == 0 { ret value0(); } fn a() {} fn b() {} fn c() {}";
    write(&dir, "app/main.word", source);
    let verify = ["ws", "verify", "app", "--std=kit"];
    agent(&dir, &verify, 0);
    let warm = agent(&dir, &verify, 0);
    assert_eq!(
        count(&warm, "cache_hits"),
        count(&warm, "functions"),
        "{warm}"
    );
    let audit = ["ws", "audit", "app", "--std=kit"];
    let checked = [&audit[..], &["--verify"]].concat();
    let plain = agent(&dir, &audit, 0);
    assert_eq!(count(&plain, "functions"), 431, "{plain}");
    assert_eq!(count(&plain, "cache_hits"), 431, "{plain}");
    assert_eq!(count(&plain, "fresh_queries"), 0, "{plain}");
    assert!(plain.contains(r#""proofs_checked": false"#), "{plain}");
    let plain_bypass = agent(&dir, &[&audit[..], &["--no-user-cache"]].concat(), 0);
    assert_eq!(count(&plain_bypass, "cache_hits"), 0, "{plain_bypass}");

    let json = agent(&dir, &checked, 0);
    assert_eq!(count(&json, "functions"), 431, "{json}");
    assert_eq!(count(&json, "cache_hits"), 431, "{json}");
    assert_eq!(count(&json, "fresh_queries"), 0, "{json}");
    assert!(json.contains(r#""proofs_checked": true"#), "{json}");
    let bypass = agent(&dir, &[&checked[..], &["--no-user-cache"]].concat(), 0);
    assert_eq!(count(&bypass, "cache_hits"), 427, "{bypass}");
    write(
        &dir,
        "app/main.word",
        &source.replace("ret == 0", "ret == 1"),
    );
    let changed = agent(&dir, &audit, 0);
    assert!(
        count(&changed, "cache_hits") < count(&changed, "functions"),
        "{changed}"
    );
    assert!(agent(&dir, &checked, 1).contains("E_POSTCOND_FAIL"));
}

#[test]
fn fix_borrows_and_mutable_bindings_then_formats() {
    let dir = Scratch::new();
    for (source, expected) in [
        ("fn main(){let mut x = 1;}", "let x = 1;"),
        (
            "fn sum(xs: &[i64])->i64{let mut x = 1; return x;}",
            "fn sum(view xs: Slice<i64>)",
        ),
        (
            "fn f(n:i64, xs: &[u8]) {let mut x = n;}",
            "view xs: Slice<u8>",
        ),
    ] {
        write(&dir, "fix.word", source);
        let plan = agent(&dir, &["fix", "fix.word", "--check"], 1);
        assert!(
            plan.contains("planned") && plan.contains("certain"),
            "{plan}"
        );
        let path = dir.0.join("fix.word");
        assert_eq!(fs::read_to_string(&path).unwrap(), source);
        let json = agent(&dir, &["fix", "fix.word"], 0);
        assert!(json.contains(r#""status": "fixed""#), "{json}");
        assert_eq!(
            plan.split_once(r#""edits": "#)
                .unwrap()
                .1
                .split_once(r#""diagnostics":"#)
                .unwrap()
                .0,
            json.split_once(r#""edits": "#)
                .unwrap()
                .1
                .split_once(r#""diagnostics":"#)
                .unwrap()
                .0
        );
        let text = fs::read_to_string(path).unwrap();
        assert!(
            text.contains(expected)
                && !text.contains("mut ")
                && !text.contains("return")
                && !text.contains("&["),
            "{text}"
        );
        let fmt = command(&dir, &["fmt", "--check", "fix.word"])
            .output()
            .unwrap();
        assert!(fmt.status.success(), "{fmt:?}");
        agent(&dir, &["verify", "fix.word"], 0);
    }
}

#[test]
fn partial_print_repair_adds_io_only_to_its_owner() {
    let dir = Scratch::new();
    for prefix in [
        "",
        "fn sum(xs: &[i64]) -> i64 { let mut x = 1; return x; }\n",
    ] {
        let source = format!("{prefix}fn main() {{ let xs = Vec::new(); println!(\"hi\"); }}");
        write(&dir, "fix.word", &source);
        let json = agent(&dir, &["fix", "fix.word"], 1);
        assert!(
            json.contains(r#""status": "partial""#) && json.contains("certain"),
            "{json}"
        );
        let text = fs::read_to_string(dir.0.join("fix.word")).unwrap();
        assert!(
            text.contains(r#"fn main() eff { io } { let xs = Vec::new(); io.println("hi"); }"#),
            "{text}"
        );
        if !prefix.is_empty() {
            assert!(
                text.contains("fn sum(view xs: Slice<i64>) -> i64 { let x = 1; ret x; }"),
                "{text}"
            );
        }
    }
}

#[test]
fn partial_nested_print_repair_adds_io_only_to_its_owner() {
    let dir = Scratch::new();
    for body in [
        r#"if true { println!("hi"); }"#,
        r#"if false {} else { println!("hi"); }"#,
        r#"while false { println!("hi"); }"#,
        r#"match true { true => { println!("hi"); }, false => {}, }"#,
    ] {
        let source = format!(
            "fn before() {{ ret; }} fn main() {{ let xs = Vec::new(); {body} }} fn after() {{ ret; }}"
        );
        write(&dir, "fix.word", &source);
        let json = agent(&dir, &["fix", "fix.word"], 1);
        assert!(json.contains(r#""status": "partial""#), "{json}");
        let text = fs::read_to_string(dir.0.join("fix.word")).unwrap();
        assert_eq!(
            text,
            source
                .replace("fn main()", "fn main() eff { io }")
                .replace("println!", "io.println")
        );
    }
}

#[test]
fn seed_only_is_documented_and_skips_user_artifacts() {
    let dir = Scratch::new();
    for args in [
        &["verify"][..],
        &["build"],
        &["run"],
        #[cfg(unix)]
        &["test"],
        &["ws", "verify"],
        &["ws", "build"],
        &["ws", "audit"],
    ] {
        let out = command(&dir, args).arg("--help").output().unwrap();
        assert!(out.status.success(), "{out:?}");
        let usage = String::from_utf8(out.stdout).unwrap();
        assert!(
            usage.contains("--no-user-cache")
                && usage.contains("--no-cache")
                && usage.contains("seeded"),
            "{usage}"
        );
    }
    seeded(&dir, 3);
    let source = "use std_base::*; fn main() -> i64 { ret value0(); }";
    write(&dir, "app.word", source);
    write(&dir, "app/main.word", source);
    write(
        &dir,
        "app/Word.toml",
        "[package]\nname = \"app\"\nkind = \"bin\"\nentry = \"main.word\"\ndeps = [\"std-base\"]\n",
    );
    for args in [
        &["build", "app.word", "-o", "single", "--target=linux-x64"][..],
        &["run", "app.word", "--interp"],
        &["ws", "verify", "app"],
        &[
            "ws",
            "build",
            "app",
            "-o",
            "workspace",
            "--target=linux-x64",
        ],
        &["ws", "audit", "app", "--verify"],
    ] {
        let out = command(&dir, args)
            .args(["--std=kit", "--no-user-cache"])
            .output()
            .unwrap();
        assert!(out.status.success(), "{args:?}: {out:?}");
        assert!(!dir.0.join("cache").exists(), "{args:?}");
    }
}
