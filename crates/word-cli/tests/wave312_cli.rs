#[path = "support/formatted.rs"]
mod formatted;

mod support;

use std::{fs, path::Path};
use support::Scratch;

const APP: &str = "[package]\nname = \"app\"\nkind = \"bin\"\nentry = \"main.word\"\n";
const VERIFY: &[&str] = &["ws", "verify", "a", "--spec-lock=base"];
const MERGE: &[&str] = &["ws", "parallel-merge", "base", "a", "b", "-o", "out"];
const ALLOW: &str = "--allow-contract-weakening";

fn write(dir: &Scratch, path: &str, source: &str) {
    let file = dir.0.join(path);
    fs::create_dir_all(file.parent().unwrap()).unwrap();
    fs::write(file, source).unwrap();
}

fn agent(dir: &Scratch, args: &[&str], code: i32) -> String {
    let output = dir
        .wordc(args)
        .arg("--format=agent")
        .env_remove("WORD_STD")
        .env("WORD_CACHE_DIR", dir.0.join("cache"))
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(code), "{args:?} {output:?}");
    String::from_utf8(output.stdout).unwrap()
}

fn count(json: &str, field: &str) -> usize {
    json.split_once(&format!(r#""{field}": "#))
        .unwrap_or_else(|| panic!("{json}"))
        .1
        .split([',', '}'])
        .next()
        .unwrap()
        .parse()
        .unwrap()
}

fn project(dir: &Scratch, name: &str, manifest: &str) {
    write(dir, &format!("{name}/Word.toml"), manifest);
    write(
        dir,
        &format!("{name}/main.word"),
        "fn main() -> i64 ens ret == 0 { ret 0; }",
    );
}

#[test]
fn seeded_workspace_build_and_tests_reuse_verified_functions() {
    let dir = Scratch::new();
    let std = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../std/word-std");
    let copy = |file: &str| {
        write(
            &dir,
            &format!("kit/{file}"),
            &fs::read_to_string(std.join(file)).unwrap(),
        )
    };
    copy("Word.toml");
    for name in ["std-core", "std-alloc", "std-collections", "std-json"] {
        for file in ["Word.toml", "src/lib.word"] {
            copy(&format!("crates/{name}/{file}"));
        }
    }
    agent(
        &dir,
        &["ws", "verify", "kit", "--seed-std-cache", "--jobs=2"],
        0,
    );
    assert!(dir.0.join("kit/.wordcache").is_dir());
    let manifest =
        format!("{APP}deps = [\"std-core\", \"std-collections\"]\nallowed_effects = [\"mem\"]\n");
    let app = "use std_collections::*; fn main() -> i64 eff { mem } { let v: Vec<i64> = vec_new(); v.push(0); ret v.get(0); } fn test_vector() -> i64 eff { mem } { ret main(); }";
    write(&dir, "app/Word.toml", &manifest);
    write(&dir, "app/main.word", app);
    let verified = agent(&dir, &["ws", "verify", "app", "--std=kit"], 0);
    let total = count(&verified, "functions_verified");
    assert!(
        total > 100 && count(&verified, "cache_hits") > total * 9 / 10,
        "{verified}"
    );
    let build = ["ws", "build", "app", "--std=kit", "-o", "artifact"];
    let built = agent(&dir, &build, 0);
    for json in [
        built.as_str(),
        built.split_once(r#""artifacts": ["#).unwrap().1,
    ] {
        assert_eq!(count(json, "functions"), total, "{json}");
        assert!(count(json, "linked_functions") > 0, "{json}");
        assert_eq!(
            count(json, "linked_functions"),
            count(json, "linked_cache_hits"),
            "{json}"
        );
        assert_eq!(
            count(json, "cache_hits"),
            count(json, "functions"),
            "{json}"
        );
        assert_eq!(count(json, "fresh_queries"), 0, "{json}");
    }
    assert!(dir.0.join("artifact").metadata().unwrap().len() > 0);
    let audit = agent(&dir, &["ws", "audit", "app", "--std=kit"], 0);
    assert!(
        count(&audit, "cache_hits") > 100 && count(&audit, "fresh_queries") == 0,
        "{audit}"
    );
    #[cfg(unix)]
    {
        write(&dir, "sample.word", "use std_collections::*; use std_json::*; fn main() {} fn test_json() -> i64 eff { mem } { let limits = default_limits(); let v: Vec<i64> = vec_new(); v.push(0); ret v.get(0); }");
        let single = agent(&dir, &["verify", "sample.word", "--std=kit"], 0);
        for (input, functions) in [("app", total), ("sample.word", count(&single, "functions"))] {
            let args = ["test", input, "--std=kit"];
            let tested = agent(&dir, &args, 0);
            assert_eq!(count(&tested, "passed"), 1, "{tested}");
            assert!(
                count(&tested, "cache_hits") >= functions && count(&tested, "fresh_queries") == 0,
                "{tested}"
            );
            let warm = agent(&dir, &args, 0);
            assert_eq!(count(&warm, "fresh_queries"), 0, "{warm}");
            for report in [&tested, &warm] {
                assert_eq!(
                    count(report, "cache_hits"),
                    count(report, "functions"),
                    "{report}"
                );
            }
        }
    }
    write(&dir, "app/Word.toml", &manifest.replace("[\"mem\"]", "[]"));
    assert!(agent(&dir, &build, 3).contains("E_CAP_BUDGET_EXCEEDED"));
    write(&dir, "app/Word.toml", &manifest);
    write(
        &dir,
        "app/main.word",
        &app.replace("ret v.get(0)", "ret v.get(1)"),
    );
    assert!(agent(&dir, &build, 1).contains(r#""ok": false"#));
    write(
        &dir,
        "fix.word",
        "use std_collections::*; fn main() eff { mem } { let xs = Vec::new(); xs.push(1); }",
    );
    agent(&dir, &["fix", "fix.word", "--std=kit"], 0);
    let fixed = fs::read_to_string(dir.0.join("fix.word")).unwrap();
    assert!(
        fixed.contains("vec_new") && fixed.contains("xs.push(1)"),
        "{fixed}"
    );
    agent(&dir, &["verify", "fix.word", "--std=kit"], 0);
    let typed = r#"use std_collections::*; fn values() -> Vec<i64> eff { mem } { ret Vec::new(); } fn main() eff { mem, io } { let x = 1; println!("{}", x); }"#;
    write(&dir, "fix.word", typed);
    agent(
        &dir,
        &["fix", "fix.word", "--std=kit", "--allow-safe-effects"],
        0,
    );
    let fixed = fs::read_to_string(dir.0.join("fix.word")).unwrap();
    assert!(
        fixed.contains("ret vec_new();") && fixed.contains(r#"io.println(f"{x}")"#),
        "{fixed}"
    );
    agent(&dir, &["verify", "fix.word", "--std=kit"], 0);
    check_println_repairs(&dir);
}

#[test]
fn proof_keys_track_callbacks_contracts_and_targets() {
    let dir = Scratch::new();
    project(&dir, "app", APP);
    let source = "fn apply<F: Fn(i64) -> i64>(n: i64, f: F) -> i64 { ret f(n); } fn main() -> i64 { ret apply(1, |x: i64| x -% 1); }";
    write(&dir, "app/main.word", source);
    agent(&dir, &["ws", "verify", "app"], 0);
    let build = ["ws", "build", "app"];
    let warm = agent(&dir, &build, 0);
    assert_eq!(count(&warm, "functions"), count(&warm, "cache_hits"));
    assert_eq!(count(&warm, "fresh_queries"), 0);
    let changed = agent(&dir, &["ws", "build", "app", "--target=wasm32"], 0);
    assert_eq!(count(&changed, "cache_hits"), 0, "{changed}");
    let uncached = agent(&dir, &["ws", "build", "app", "--no-cache"], 0);
    assert_eq!(count(&uncached, "cache_hits"), 0);
    assert_eq!(count(&uncached, "linked_cache_hits"), 0);
    write(&dir, "app/main.word", &source.replace("x -% 1", "x / 0"));
    assert!(agent(&dir, &build, 1).contains("E_DIV_BY_ZERO"));
    write(
        &dir,
        "app/main.word",
        "fn main() -> i64 ens ret == 1 { ret 0; }",
    );
    assert!(agent(&dir, &build, 1).contains("E_POSTCOND_FAIL"));
}

#[test]
fn lock_manifest_changes_and_preserve_output() {
    let targets = "targets = [\"macos-arm64\", \"linux-x64\", \"wasm32\"]\n";
    let link = "[link]\nsearch = [\"good\"]\nlibs = [\"m\"]\n";
    let base = format!("{APP}{targets}{link}");
    for (before, after, field) in [
        (base.clone(), base.replace("good", "evil"), "link.search"),
        (
            base.clone(),
            base.replace("\"m\"", "\"m\", \"c\""),
            "link.libs",
        ),
        (base.clone(), base.replace(link, ""), "link.libs"),
        (APP.into(), format!("{APP}{link}"), "link.search"),
        (base.clone(), base.replace(", \"wasm32\"", ""), "targets"),
        (APP.into(), format!("{APP}{targets}"), "targets"),
        (base.clone(), base.replace("\"bin\"", "\"lib\""), "kind"),
    ] {
        for changed in ["a", "b"] {
            let dir = Scratch::new();
            for root in ["base", "a", "b"] {
                project(&dir, root, if root == changed { &after } else { &before });
            }
            let verify = ["ws", "verify", changed, "--spec-lock=base"];
            for args in [&verify[..], MERGE] {
                let json = agent(&dir, args, 1);
                assert!(
                    json.contains("E_SPEC_WEAKENED") && json.contains(field),
                    "{json}"
                );
                if args == MERGE {
                    assert!(
                        json.contains("contract_weakenings")
                            && json.contains(&format!("agent_{changed}:app:{field}")),
                        "{json}"
                    );
                    assert_eq!(count(&json, "fresh_queries"), 0);
                }
                assert!(!dir.0.join("out").exists());
            }
            write(&dir, "out/marker", "original");
            agent(&dir, MERGE, 1);
            assert_eq!(
                fs::read_to_string(dir.0.join("out/marker")).unwrap(),
                "original"
            );
            for args in [&verify[..], MERGE] {
                agent(&dir, &[args, &[ALLOW]].concat(), 0);
            }
            assert_eq!(
                fs::read_to_string(dir.0.join("out/Word.toml")).unwrap(),
                after
            );
        }
    }
}

#[test]
fn target_widening_and_unchanged_relative_search_are_allowed() {
    let old = "targets = [\"macos-arm64\", \"linux-x64\"]\n";
    for targets in ["".to_string(), old.replace("\"]", "\", \"wasm32\"]")] {
        let dir = Scratch::new();
        for root in ["base", "a", "b"] {
            let targets = if root == "a" { targets.as_str() } else { old };
            project(
                &dir,
                root,
                &format!("{APP}{targets}[link]\nsearch = [\"local\"]\n"),
            );
        }
        agent(&dir, VERIFY, 0);
        let merged = agent(&dir, MERGE, 0);
        assert_eq!(
            count(&merged, "cache_hits"),
            count(&merged, "functions_verified")
        );
        assert_eq!(count(&merged, "fresh_queries"), 0);
    }
}

#[test]
fn formatted_prints_are_verified_and_failed_edits_are_atomic() {
    let dir = Scratch::new();
    let file = dir.0.join("a.word");
    let src = r#"fn main() eff { io } { let x = 7; println!("total={}", x); println!("{} and {}", x, x + 1); println!("literal"); }"#;
    write(&dir, "a.word", src);
    let json = agent(&dir, &["fix", "a.word"], 0);
    assert!(json.contains(r#""ok": true"#), "{json}");
    let fixed = fs::read_to_string(&file).unwrap();
    for expected in [
        "io.print(\"total=\");\n    io.println(x)",
        "io.print(x);\n    io.print(\" and \");\n    io.println(x + 1)",
        r#"io.println("literal")"#,
    ] {
        assert!(fixed.contains(expected), "{fixed}");
    }
    agent(&dir, &["verify", "a.word"], 0);
    assert_output(&dir, "a.word", "total=7\n7 and 8\nliteral\n");
    for broken in [
        r#"fn main() eff { io } { println!("{} {}", 1); }"#,
        r#"fn main() eff { io } { println!("x={}", missing); }"#,
        "fn main() { let xs = Vec::new(); xs.push(1); }",
    ] {
        write(&dir, "a.word", broken);
        agent(&dir, &["fix", "a.word"], 1);
        assert_eq!(fs::read_to_string(&file).unwrap(), broken);
    }
    for (broken, from, to) in [
        (
            r#"fn main() eff { io } { println!("ok"); let xs = Vec::new(); xs.push(1); }"#,
            "println!",
            "io.println",
        ),
        ("fn bad() -> i64 { return true; }", "return", "ret"),
    ] {
        write(&dir, "a.word", broken);
        let json = agent(&dir, &["fix", "a.word"], 1);
        assert!(json.contains(r#""status": "partial""#), "{json}");
        assert_eq!(fs::read_to_string(&file).unwrap(), broken.replace(from, to));
    }
}

#[test]
fn f_strings_require_collections_in_files_and_workspaces() {
    let dir = Scratch::new();
    let source = r#"fn main() eff { io } { let b: bool = true; io.println(f"b={b}"); }"#;
    write(&dir, "a.word", source);
    agent(&dir, &["verify", "a.word"], 1);
    write(&dir, "app/Word.toml", APP);
    write(&dir, "app/main.word", source);
    let result = agent(&dir, &["ws", "verify", "app"], 2);
    assert!(
        result.contains("E_DEP_MISSING") && result.contains("std_collections"),
        "{result}"
    );
}

fn assert_output(dir: &Scratch, file: &str, expected: &str) {
    let output = dir
        .wordc(&["run", file, "--interp"])
        .args(dir.0.join("kit").is_dir().then_some("--std=kit"))
        .env_remove("WORD_STD")
        .env("WORD_CACHE_DIR", dir.0.join("cache"))
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    assert_eq!(String::from_utf8(output.stdout).unwrap(), expected);
}

fn check_println_repairs(dir: &Scratch) {
    for (imports, deps, effects, expected) in [
        ("", "[]", "io", r#"io.print("total="); io.println(x)"#),
        (
            "use std_core::*; ",
            r#"["std-core"]"#,
            "io",
            r#"io.print("total="); io.println(x)"#,
        ),
        (
            "use std_collections::*; ",
            r#"["std-collections"]"#,
            "mem, io",
            r#"io.println(f"total={x}")"#,
        ),
    ] {
        let source = format!(
            r#"{imports}fn main() eff {{ {effects} }} {{ let x: i64 = 7; println!("total={{}}", x); }}"#
        );
        let manifest = format!("{APP}deps = {deps}\nallowed_effects = [\"io\", \"mem\"]\n");
        write(dir, "app/Word.toml", &manifest);
        for file in ["a.word", "app/main.word"] {
            write(dir, file, &source);
            agent(dir, &["fix", file, "--std=kit"], 0);
            let fixed = fs::read_to_string(dir.0.join(file)).unwrap();
            assert_eq!(
                fixed,
                formatted::expected(
                    &dir.0,
                    &source.replace(r#"println!("total={}", x)"#, expected)
                )
            );
            agent(dir, &["verify", file, "--std=kit"], 0);
            assert_output(dir, file, "total=7\n");
        }
        agent(dir, &["ws", "verify", "app", "--std=kit"], 0);
    }

    let source = r#"fn main() eff { io } { let b: bool = true; println!("b={}", b); }"#;
    for prefix in ["", "use std_core::*; ", "use std_collections::*; "] {
        write(dir, "a.word", &format!("{prefix}{source}"));
        agent(
            dir,
            &["fix", "a.word", "--std=kit", "--allow-safe-effects"],
            0,
        );
        agent(dir, &["verify", "a.word", "--std=kit"], 0);
        assert_output(dir, "a.word", "b=true\n");
    }
}

#[test]
fn plain_println_preserves_boolean_values_and_escaped_braces() {
    let dir = Scratch::new();
    write(
        &dir,
        "a.word",
        r#"fn show(b: bool) eff { io } { let c = !b; println!("{{{} {} {} {}}}", b, c, false, true); } fn main() eff { io } { show(false); }"#,
    );
    agent(&dir, &["fix", "a.word"], 0);
    assert_output(&dir, "a.word", "{false true false true}\n");
}

#[test]
fn help_is_accepted_before_argument_parsing() {
    let dir = Scratch::new();
    for flag in ["--help", "-h"] {
        for name in [
            "run",
            "verify",
            "build",
            "test",
            "fix",
            "fmt",
            "ir",
            "inspect",
            "parallel-check",
            "parallel-merge",
        ] {
            let output = dir.wordc(&[name, flag]).output().unwrap();
            assert!(
                output.status.success()
                    && output.stderr.is_empty()
                    && String::from_utf8_lossy(&output.stdout).contains(&format!("wordc {name}")),
                "{output:?}"
            );
        }
        for name in [
            "run",
            "verify",
            "build",
            "inspect",
            "audit",
            "parallel-merge",
        ] {
            let output = dir.wordc(&["ws", name, flag]).output().unwrap();
            assert!(
                output.status.success()
                    && output.stderr.is_empty()
                    && String::from_utf8_lossy(&output.stdout)
                        .contains(&format!("wordc ws {name}")),
                "{output:?}"
            );
        }
    }
}
