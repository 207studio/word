mod support;

use std::fs;
use std::process::{Command, Output};
use support::Scratch;

fn checked(case: &Scratch, action: &str) -> Command {
    let mut cmd = case.wordc(&[action, "main.word", "--runtime-checks"]);
    cmd.env("WORD_CACHE_DIR", case.0.join("cache"));
    cmd
}

fn report(cmd: &mut Command) -> String {
    let out = cmd.arg("--format=agent").output().unwrap();
    assert!(out.status.success(), "{out:?}");
    String::from_utf8(out.stdout).unwrap()
}

fn failed(out: Output, site: &str) {
    assert!(!out.status.success(), "{out:?}");
    assert!(
        String::from_utf8_lossy(&out.stderr).contains(site),
        "{out:?}"
    );
    assert!(out.stdout.is_empty(), "{out:?}");
}

#[test]
fn the_console_prefix_survives_a_guard_failure() {
    let case = Scratch::new();
    fs::write(
        case.0.join("main.word"),
        "fn inc(x:i64)->i64 {ret x+1;}\nfn main()->i64 eff { io } {io.print(\"start\"); ret inc(9223372036854775807);}",
    )
    .unwrap();
    for mode in ["--interp", "--release"] {
        let out = checked(&case, "run").arg(mode).output().unwrap();
        assert!(!out.status.success(), "{out:?}");
        assert_eq!(out.stdout, b"start", "{out:?}");
        assert!(String::from_utf8_lossy(&out.stderr)
            .contains("main.word:1: runtime check failed: arithmetic overflow"));
    }
}

#[test]
fn strict_hits_and_cached_guards_keep_separate_provenance() {
    let case = Scratch::new();
    let path = case.0.join("main.word");
    let main = "fn main() -> i64 ens ret == 0 { ret 0; }";
    let strict = || {
        let mut cmd = case.wordc(&["verify", "main.word"]);
        cmd.env("WORD_CACHE_DIR", case.0.join("cache"));
        cmd
    };
    fs::write(&path, main).unwrap();
    let cold = report(&mut strict());
    assert!(cold.contains(r#""cache_hits": 0"#), "{cold}");
    fs::write(&path, format!("{main} fn inc(x:i64) -> i64 {{ ret x+1; }}")).unwrap();
    for hits in [1, 2] {
        let mixed = report(&mut checked(&case, "verify"));
        assert!(
            mixed.contains(&format!(r#""cache_hits": {hits}"#)),
            "{mixed}"
        );
        assert!(mixed.contains(r#""runtime_checks": 1"#), "{mixed}");
        assert!(
            mixed.contains(r#""trust_assumptions": ["runtime_check"]"#),
            "{mixed}"
        );
    }
    for flags in [&["--solver=z3"][..], &[]] {
        let out = strict().args(flags).arg("--format=agent").output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{out:?}");
        assert!(String::from_utf8_lossy(&out.stdout).contains("E_INT_OVERFLOW"));
    }
}

#[test]
fn cached_checks_rebind_to_the_current_owner_and_line() {
    let case = Scratch::new();
    let path = case.0.join("main.word");
    let src = "fn inc(x:i64)->i64 {\nret x+1;\n}\nfn main()->i64 {ret inc(9223372036854775807);}";
    fs::write(&path, src).unwrap();
    let cold = report(&mut checked(&case, "verify"));
    assert!(cold.contains(r#""cache_hits": 0"#), "{cold}");
    fs::write(&path, format!("fn extra()->i64 {{ret 0;}}\n\n{src}")).unwrap();
    let moved = report(&mut checked(&case, "verify"));
    assert!(moved.contains(r#""cache_hits": 2"#), "{moved}");
    let strict = case
        .wordc(&["verify", "main.word", "--format=agent"])
        .env("WORD_CACHE_DIR", case.0.join("cache"))
        .output()
        .unwrap();
    assert_eq!(strict.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&strict.stdout).contains("E_INT_OVERFLOW"));
    let site = "main.word:4: runtime check failed: arithmetic overflow";
    failed(
        checked(&case, "run").arg("--interp").output().unwrap(),
        site,
    );
    for run in 0..2 {
        let built = report(checked(&case, "build").args(["--release", "-o", "app.exe"]));
        for field in [
            r#""cache_hits": 3"#,
            r#""runtime_checks": 1"#,
            r#""trust_assumptions": ["runtime_check"]"#,
        ] {
            assert!(built.contains(field), "{built}");
        }
        if run == 1 {
            for field in [r#""lower_hits": 2"#, r#""opt_hits": 2"#] {
                assert!(built.contains(field), "{built}");
            }
        }
        failed(Command::new(case.0.join("app.exe")).output().unwrap(), site);
    }
    let uncached = report(checked(&case, "verify").arg("--no-cache"));
    assert!(uncached.contains(r#""cache_hits": 0"#), "{uncached}");
}

#[test]
fn closure_sites_distinguish_siblings_and_reject_unrelated_contracts() {
    let case = Scratch::new();
    let path = case.0.join("main.word");
    let src = "fn read(n:i64, i:i64) -> i64 {
  let next = || n + 1;
  let twice = || i * 2;
  let x = next();
  ret twice();
}
fn main()->i64 {ret read(1,9223372036854775807);}";
    fs::write(&path, src).unwrap();
    let strict = case.wordc(&["verify", "main.word"]).output().unwrap();
    assert_eq!(strict.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&strict.stderr).contains("E_INT_OVERFLOW"));
    let verified = report(&mut checked(&case, "verify"));
    assert!(verified.contains(r#""runtime_checks": 2"#), "{verified}");
    for prefix in ["", "\n\n"] {
        fs::write(&path, format!("{prefix}{src}")).unwrap();
        let line = prefix.len() + 3;
        failed(
            checked(&case, "run").arg("--interp").output().unwrap(),
            &format!("main.word:{line}: runtime check failed: arithmetic overflow"),
        );
    }
    fs::write(
        path,
        "fn get(i:i64{0..2})->i64 {ret i;} fn main()->i64 {let f = || get(2); ret f();}",
    )
    .unwrap();
    failed(checked(&case, "verify").output().unwrap(), "E_PRECOND_FAIL");
}

#[test]
fn vec_access_checks_the_live_length_inside_closures() {
    let case = Scratch::new();
    let src = "use std_collections::*;
fn pick(w:i64, r:i64) -> i64 eff { mem } {
    let xs: Vec<i64> = vec_new();
    xs.push(17);
    let set = || { xs[w] = 5; };
    set();
    let read = || xs[r];
    ret read();
}
fn main() -> i64 eff { mem } { ret pick(0, 0); }";
    for (args, line) in [("0, 0", 0), ("0, 1", 7), ("-1, 0", 5)] {
        fs::write(case.0.join("main.word"), src.replace("0, 0", args)).unwrap();
        for mode in ["--interp", "--release"] {
            let out = checked(&case, "run")
                .args([
                    mode,
                    concat!("--std=", env!("CARGO_MANIFEST_DIR"), "/../../std/word-std"),
                ])
                .output()
                .unwrap();
            if line == 0 {
                assert_eq!(out.status.code(), Some(5), "{out:?}");
            } else {
                failed(
                    out,
                    &format!("main.word:{line}: runtime check failed: index bounds"),
                );
            }
        }
    }
}

#[test]
fn cached_failures_identify_the_operation_on_stderr() {
    let case = Scratch::new();
    for (body, input, kind) in [
        ("ret 1/x;", 0, "arithmetic (division)"),
        ("let y:u8 = x; ret y;", -1, "integer narrowing"),
        ("let a:[i64;1] = [0]; ret a[x];", -1, "index bounds"),
        (
            "let a:[i64;1] = [0]; let s = slice.from_array(a,x,1); ret 0;",
            -1,
            "slice range",
        ),
    ] {
        let src = format!("fn f(x:i64)->i64 eff {{ mem }} {{\n{body}\n}}\nfn main()->i64 eff {{ mem }} {{ret f({input});}}");
        fs::write(case.0.join("main.word"), src).unwrap();
        for _ in 0..2 {
            failed(
                checked(&case, "run").arg("--interp").output().unwrap(),
                &format!("main.word:2: runtime check failed: {kind}"),
            );
        }
    }
}
