mod support;

use std::fs;
use std::path::Path;
use std::process::Command;
use support::Scratch;

const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/stability");
const STD: &str = concat!("--std=", env!("CARGO_MANIFEST_DIR"), "/../../std/word-std");
const IMPORTING_PROGRAMS: [&str; 2] = ["cafe_orders.word", "listening_queue.word"];
const VERIFY_FRESH: &[&str] = &["verify", "--no-cache", "--format=agent"];

fn check(case: &Scratch, file: &Path, run: &[&str], expected: &[u8]) {
    for args in [VERIFY_FRESH, run] {
        let result = case
            .wordc(args)
            .arg(file)
            .args([STD, "--jobs=1"])
            .output()
            .unwrap();
        assert!(result.status.success(), "{file:?}: {args:?}: {result:?}");
        if args[0] == "verify" {
            let json = String::from_utf8(result.stdout).unwrap();
            assert!(json.contains(r#""status": "proven""#), "{file:?}: {json}");
            assert!(
                !json.contains("runtime_check") && !json.contains("solver_fallback"),
                "{json}"
            );
        } else {
            assert_eq!(result.stdout, expected, "{file:?}");
            if args.contains(&"--leak-check") {
                assert!(
                    String::from_utf8_lossy(&result.stderr).contains("live_heap_blocks=0"),
                    "{result:?}"
                );
            }
        }
    }
}

#[test]
fn everyday_programs_prove_and_execute() {
    let case = Scratch::new();
    let mut files: Vec<_> = fs::read_dir(Path::new(ROOT).join("everyday"))
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|p| p.extension().is_some_and(|e| e == "word"))
        .collect();
    files.sort();
    assert!(files.len() >= 32 + IMPORTING_PROGRAMS.len());
    for name in IMPORTING_PROGRAMS {
        assert!(files.iter().any(|file| file.ends_with(name)), "{name}");
    }
    for file in &files {
        check(&case, file, &["run", "--interp", "--leak-check"], b"");
    }
    eprintln!("{} everyday programs", files.len());
}

#[test]
fn handling_fees_survive_doubling_and_stronger_postconditions() {
    let case = Scratch::new();
    for count in [8, 16, 32, 64] {
        let steps: String = (0..count)
            .map(|i| format!("    if items[{i}] >= 5 {{ total += 3; }} else {{ total += 1; }}\n"))
            .collect();
        let mixed: Vec<_> = (0..count).map(|i| (i * 7 + 2) % 10).collect();
        let fee = 17 + count + 2 * mixed.iter().filter(|&&weight| weight >= 5).count();
        let maximum = 3 * count;
        let expected = format!("{fee}\n{}\n{count}\n", 1000 + maximum);
        let source = |contract: &str| {
            format!(
                r#"fn handling(view items: Slice<u8>, start: i64{{0..=1000}}) -> i64
    req items.len == {count}
    {contract}
{{
    let total = start;
{steps}    ret total;
}}
fn main() -> i64 eff {{ io }} {{
    let mixed: [u8; {count}] = {mixed:?};
    let heavy: [u8; {count}] = [5; {count}];
    let light: [u8; {count}] = [4; {count}];
    io.println(handling(slice.from_array(mixed, 0, {count}), 17));
    io.println(handling(slice.from_array(heavy, 0, {count}), 1000));
    io.println(handling(slice.from_array(light, 0, {count}), 0));
    ret 0;
}}
"#
            )
        };
        let lower = "ens ret >= start";
        let bounded =
            |limit| format!("{lower} ens start + {count} <= ret && ret <= start + {limit}");
        for (level, contract) in [("base", ""), ("lower", lower), ("tight", &bounded(maximum))] {
            let file = case.0.join(format!("handling_{count}_{level}.word"));
            fs::write(&file, source(contract)).unwrap();
            check(
                &case,
                &file,
                &["run", "--interp", "--leak-check"],
                expected.as_bytes(),
            );
        }
        let file = case.0.join(format!("handling_{count}_invalid.word"));
        fs::write(&file, source(&bounded(maximum - 1))).unwrap();
        let result = case
            .wordc(VERIFY_FRESH)
            .arg(&file)
            .args([STD, "--jobs=2"])
            .output()
            .unwrap();
        assert_eq!(result.status.code(), Some(1), "{file:?}: {result:?}");
        let report = String::from_utf8(result.stdout).unwrap();
        for field in [
            r#""status": "rejected""#,
            r#""code": "E_POSTCOND_FAIL""#,
            r#""cause": "real_counterexample""#,
            r#""fn": "handling""#,
        ] {
            assert!(report.contains(field), "{file:?}: {report}");
        }
    }
}

#[test]
fn chains_with_and_without_postconditions() {
    let case = Scratch::new();
    for count in [4, 7, 9, 20, 50] {
        let flags = (0..count)
            .map(|i| format!("c{i}: bool"))
            .collect::<Vec<_>>()
            .join(", ");
        let input = vec!["true"; count].join(", ");
        let (args, call) = if count == 4 {
            ("view s: Slice<u8>", r#""aaaa""#)
        } else {
            (flags.as_str(), input.as_str())
        };
        for bound in [false, true] {
            let ens = if bound {
                format!("ens 0 <= ret && ret <= {count}")
            } else {
                String::new()
            };
            let mut source = format!("fn count({args}) -> i64 {ens} {{ let n = 0;\n");
            for i in 0..count {
                let cond = if count == 4 {
                    format!("s.len > {i} && s[{i}] == 97")
                } else {
                    format!("c{i}")
                };
                source.push_str(&format!("if {cond} {{ n = n + 1; }}\n"));
            }
            source.push_str(&format!(
                "ret n; }} fn main() -> i64 {{ if count({call}) != {count} {{ ret 1; }} ret 0; }}"
            ));
            let file = case.0.join(format!("count_{count}_{bound}.word"));
            fs::write(&file, source).unwrap();
            check(&case, &file, &["run", "--interp", "--leak-check"], b"");
        }
    }
}

#[test]
fn strict_programs_survive_loading_and_lowering() {
    let case = Scratch::new();
    fs::write(case.0.join("notes.txt"), "milk\nbread\n").unwrap();
    for (name, output) in [
        ("alternatives", ""),
        ("correlated", ""),
        ("unsigned", "11831194018420276491\n18446744073709551615\n"),
        ("collections", ""),
        ("frames", ""),
        ("inline_tree", ""),
        ("signs", ""),
        ("calc", "calculator ok\n"),
        ("read_context", ""),
    ] {
        let path = Path::new(ROOT).join(format!("{name}.word"));
        let native = name == "read_context" || name == "unsigned";
        let args: &[_] = if native {
            &["run", "--release"]
        } else {
            &["run", "--interp", "--leak-check"]
        };
        check(&case, &path, args, output.as_bytes());
    }
}

#[test]
fn copied_compiler_builds_the_calculator_for_its_host() {
    let case = Scratch::new();
    let wordc = case
        .0
        .join(format!("wordc{}", std::env::consts::EXE_SUFFIX));
    fs::copy(env!("CARGO_BIN_EXE_wordc"), &wordc).unwrap();
    fs::copy(Path::new(ROOT).join("calc.word"), case.0.join("calc.word")).unwrap();
    let build = Command::new(wordc)
        .current_dir(&case.0)
        .args([
            "build",
            "calc.word",
            STD,
            "--no-cache",
            "--release",
            "-o",
            "calc.exe",
        ])
        .output()
        .unwrap();
    assert!(build.status.success(), "{build:?}");
    let result = Command::new(case.0.join("calc.exe"))
        .current_dir(&case.0)
        .output()
        .unwrap();
    assert!(result.status.success(), "{result:?}");
    assert_eq!(result.stdout, b"calculator ok\n");
}
