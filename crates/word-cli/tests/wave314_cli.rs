mod support;

use std::fs;
use support::Scratch;

const MERGE: &[&str] = &["ws", "parallel-merge", "base", "a", "b", "-o", "out"];
const LOCK: &[&str] = &["ws", "verify", "a", "--spec-lock=base"];
const AUDIT: &[&str] = &["ws", "audit", "a"];
const APP: &str = "[package]\nname = \"app\"\nkind = \"bin\"\nentry = \"main.word\"\n";
const MAIN: &str = "fn main() -> i64 ens ret >= 1 { ret 2; }";
fn std_flag() -> String {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../std/word-std")
        .canonicalize()
        .unwrap();
    format!("--std={}", root.display())
}

fn workspace(manifest: &str, source: &str) -> Scratch {
    let dir = Scratch::new();
    for name in ["base", "a", "b"] {
        let root = dir.0.join(name);
        fs::create_dir(&root).unwrap();
        fs::write(root.join("Word.toml"), manifest).unwrap();
        fs::write(root.join("main.word"), source).unwrap();
    }
    dir
}

fn agent(dir: &Scratch, args: &[&str], exit: i32) -> String {
    let out = dir
        .wordc(args)
        .arg("--format=agent")
        .env_remove("WORD_STD")
        .env("WORD_CACHE_DIR", dir.0.join("cache"))
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(exit), "{args:?} {out:?}");
    String::from_utf8(out.stdout).unwrap()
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

fn warm(json: &str, functions: usize) {
    assert_eq!(count(json, "functions"), functions, "{json}");
    assert_eq!(count(json, "cache_hits"), functions, "{json}");
    assert_eq!(count(json, "fresh_queries"), 0, "{json}");
}

fn mutate(dir: &Scratch, file: &str, from: &str, to: &str) {
    let path = dir.0.join(file);
    let before = fs::read_to_string(&path).unwrap();
    let after = before.replacen(from, to, 1);
    assert_eq!(before.len(), after.len());
    assert_eq!(
        before
            .bytes()
            .zip(after.bytes())
            .filter(|(a, b)| a != b)
            .count(),
        1
    );
    let modified = fs::metadata(&path).unwrap().modified().unwrap();
    fs::write(&path, after).unwrap();
    fs::File::options()
        .write(true)
        .open(&path)
        .unwrap()
        .set_modified(modified)
        .unwrap();
    assert_eq!(fs::metadata(path).unwrap().modified().unwrap(), modified);
}

#[test]
fn locked_receipt_binds_both_trees_and_policy() {
    let dir = workspace(&format!("{APP}version = \"0.1.0\"\n#1\n"), MAIN);
    let check = || {
        let cold = agent(&dir, LOCK, 0);
        assert!(count(&cold, "verify_us") > 0, "{cold}");
        let hit = agent(&dir, LOCK, 0);
        warm(&hit, 1);
        assert_eq!(count(&hit, "functions_verified"), 1);
        assert_eq!(count(&hit, "verify_us"), 0);
    };
    check();
    for root in ["base", "a"] {
        mutate(&dir, &format!("{root}/Word.toml"), "#1", "#2");
        let hit = agent(&dir, LOCK, 0);
        warm(&hit, 1);
        assert_eq!(count(&hit, "verify_us"), 0, "{hit}");
        mutate(&dir, &format!("{root}/Word.toml"), "0.1.0", "0.2.0");
        check();
        mutate(&dir, &format!("{root}/main.word"), "ret 2", "ret 3");
        check();
    }
    let safe = [LOCK, &["--allow-safe-effects"]].concat();
    assert!(count(&agent(&dir, &safe, 0), "verify_us") > 0);
    mutate(&dir, "base/main.word", ">= 1", ">= 2");
    let allow = [LOCK, &["--allow-contract-weakening"]].concat();
    agent(&dir, &allow, 0);
    warm(&agent(&dir, &allow, 0), 1);
    assert!(agent(&dir, LOCK, 1).contains("E_SPEC_WEAKENED"));
    mutate(&dir, "a/main.word", ">= 1", ">= 2");
    check();
    mutate(&dir, "a/main.word", "ret 3", "ret 0");
    assert!(agent(&dir, LOCK, 1).contains("E_POSTCOND_FAIL"));
}

#[test]
fn cold_sort_by_reuses_seeded_helpers() {
    let dir = Scratch::new();
    let std = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../std/word-std");
    let copy = |path: &str| {
        let dest = dir.0.join("kit").join(path);
        fs::create_dir_all(dest.parent().unwrap()).unwrap();
        fs::copy(std.join(path), dest).unwrap();
    };
    copy("Word.toml");
    for name in ["std-core", "std-alloc", "std-collections"] {
        for file in ["Word.toml", "src/lib.word"] {
            copy(&format!("crates/{name}/{file}"));
        }
    }
    agent(
        &dir,
        &["ws", "verify", "--seed-std-cache", "kit", "--jobs=2"],
        0,
    );
    assert!(!dir.0.join("cache").exists());
    let src = "use std_core::*; use std_collections::*;
        struct Rec { a:i64, b:i64 }
        fn main() eff {mem} {
            let xs:Vec<Rec> = vec_new();
            xs.push(Rec {a:2,b:1});
            xs.push(Rec {a:1,b:2});
            xs.sort_by(|a,b| cmp_i64(a.a,b.a));
        }";
    let file = dir.0.join("app.word");
    fs::write(&file, src).unwrap();
    let args = ["verify", "app.word", "--std=kit", "--jobs=2"];
    let cold = agent(&dir, &args, 0);
    assert!(count(&cold, "fresh_queries") < 50, "{cold}");
    assert!(
        count(&cold, "cache_hits") + 3 >= count(&cold, "functions"),
        "{cold}"
    );
    fs::write(&file, src.replace("cmp_i64(a.a,b.a)", "cmp_i64(a.a+b.a,0)")).unwrap();
    assert!(agent(&dir, &args, 1).contains("E_INT_OVERFLOW"));
    let sort = "xs.sort_by(|a,b| cmp_i64(a.a,b.a));";
    let driver = "use std_core::*; use std_collections::*;
        struct Rec { a:i64, b:i64 }
        fn main() {}
        fn driver(inout xs:Vec<Rec>) eff {mem} {";
    for name in ["app", "zeta", "baseline"] {
        let app = dir.0.join(name);
        fs::create_dir(&app).unwrap();
        let manifest = APP.replace("\"app\"", &format!("\"{name}\""));
        fs::write(app.join("Word.toml"), format!("{manifest}deps = [\"std-core\", \"std-collections\"]\nallowed_effects = [\"mem\"]\n")).unwrap();
        let body = if name == "baseline" { "" } else { sort };
        fs::write(app.join("main.word"), format!("{driver}{body}}}")).unwrap();
    }
    let run = |name| agent(&dir, &["ws", "verify", name, "--std=kit", "--jobs=2"], 0);
    let reset = |name: String| fs::rename(dir.0.join("cache"), dir.0.join(name)).unwrap();
    reset("single-cache".into());
    for name in ["app", "zeta"] {
        let cold = run(name);
        assert!(count(&cold, "fresh_queries") < 20, "{cold}");
        reset(format!("{name}-cache"));
    }
    fs::rename(dir.0.join("kit/.wordcache"), dir.0.join("seed-cache")).unwrap();
    let first = run("app");
    let second = run("zeta");
    let baseline = run("baseline");
    let queries = |report: &str| count(report, "fresh_queries");
    assert!(queries(&first) > queries(&second));
    assert!(count(&second, "cache_hits") > count(&baseline, "cache_hits"));
    assert_eq!(queries(&second) - queries(&baseline), 0, "{second}");
}

#[test]
fn audit_no_cache_skips_receipt_reads_and_writes() {
    let dir = workspace(APP, MAIN);
    let uncached = [AUDIT, &["--no-cache"]].concat();
    assert_eq!(count(&agent(&dir, &uncached, 0), "cache_hits"), 0);
    assert!(!dir.0.join("cache").exists());
    assert_eq!(count(&agent(&dir, AUDIT, 0), "cache_hits"), 0);
    warm(&agent(&dir, AUDIT, 0), 1);
    for _ in 0..2 {
        assert_eq!(count(&agent(&dir, &uncached, 0), "cache_hits"), 0);
    }
    warm(&agent(&dir, AUDIT, 0), 1);
}

#[test]
fn audit_receipt_rechecks_source_and_manifest_bytes() {
    let dir = workspace(
        &format!("{APP}allowed_effects = [\"io\"]\n[link]\nlibs = [\"x\"]\n"),
        "fn main() eff { io } { io.println(1); }",
    );
    let check = || {
        let cold = agent(&dir, AUDIT, 0);
        assert_eq!(count(&cold, "cache_hits"), 0, "{cold}");
        let hit = agent(&dir, AUDIT, 0);
        warm(&hit, 1);
        assert_eq!(
            cold.split_once(r#""ok":"#).unwrap().1,
            hit.split_once(r#""ok":"#).unwrap().1
        );
    };
    check();
    mutate(&dir, "a/main.word", "(1)", "(2)");
    check();
    mutate(&dir, "a/Word.toml", "\"x\"", "\"y\"");
    check();
    mutate(&dir, "a/Word.toml", "\"io\"", "\"ix\"");
    assert!(agent(&dir, AUDIT, 3).contains("E_CAP_BUDGET_EXCEEDED"));
}

#[test]
fn merge_conflicts_identify_the_source_in_diagnostics() {
    let dir = workspace(APP, MAIN);
    mutate(&dir, "a/main.word", "ret 2", "ret 3");
    mutate(&dir, "b/main.word", "ret 2", "ret 4");
    let json = agent(&dir, MERGE, 1);
    let diagnostic = json
        .split_once(r#""diagnostics": [{"#)
        .unwrap()
        .1
        .split_once('}')
        .unwrap()
        .0;
    for field in [
        r#""code": "E_MERGE_CONFLICT""#,
        r#""file": "main.word""#,
        r#""message": "workspace parallel-merge conflict"#,
    ] {
        assert!(diagnostic.contains(field), "{json}");
    }
    assert!(json.contains(r#""conflicts": ["main.word:"#));
}

#[cfg(unix)]
#[test]
fn test_reports_verified_functions() {
    let dir = Scratch::new();
    fs::write(dir.0.join("a.word"), "fn test_ok() {} fn main() {}").unwrap();
    agent(&dir, &["verify", "a.word"], 0);
    let json = agent(&dir, &["test", "a.word"], 0);
    assert_eq!(count(&json, "passed"), 1);
    assert_eq!(count(&json, "functions"), 3);
    assert_eq!(count(&json, "cache_hits"), 2);
    assert_eq!(count(&json, "fresh_queries"), 0);
}

#[cfg(any(
    all(target_os = "macos", target_arch = "aarch64"),
    all(target_os = "linux", target_arch = "x86_64")
))]
#[test]
fn ffi_merge_primes_linked_proofs_and_audit_counts() {
    let dir = workspace(
        &format!("{APP}allowed_effects = [\"ffi\"]\n"),
        r#"extern "C" fn getpid() -> i32 ens ret >= 0; fn main() -> i64 eff { ffi } { let pid = getpid(); assert(pid >= 0); ret 0; }"#,
    );
    let merged = agent(&dir, MERGE, 0);
    assert_eq!(count(&merged, "functions"), 1);
    assert_eq!(count(&merged, "functions_verified"), 1);
    assert!(count(&merged, "fresh_queries") > 0);
    let build = agent(
        &dir,
        &["ws", "build", "out", "--linker=system", "-o", "app"],
        0,
    );
    warm(&build, 1);
    assert_eq!(count(&build, "linked_cache_hits"), 1);
    warm(&agent(&dir, &["ws", "verify", "out"], 0), 1);
    for _ in 0..2 {
        let audit = agent(&dir, &["ws", "audit", "out"], 0);
        warm(&audit, 1);
        assert!(
            audit.contains(r#""symbol": "getpid""#)
                && audit.contains(r#""trust_assumptions": ["ffi"]"#),
            "{audit}"
        );
    }
}

#[test]
fn missing_imports_are_verified_before_publication() {
    let dir = Scratch::new();
    let file = dir.0.join("app.word");
    let std = std_flag();
    for (source, import) in [
        (
            "fn main() { let n: Option<i64> = Option::Some(1); }",
            "std_core",
        ),
        ("fn main() { let n = clamp_i64(1, 0, 2); }", "std_core"),
        (
            "fn main() eff { mem } { let xs: Vec<i64> = vec_new(); }",
            "std_collections",
        ),
    ] {
        fs::write(&file, source).unwrap();
        agent(&dir, &["fix", "app.word"], 1);
        assert_eq!(fs::read_to_string(&file).unwrap(), source);
        let plan = agent(&dir, &["fix", "app.word", &std, "--check"], 1);
        let edits = plan
            .split_once(r#""edits": [{"#)
            .unwrap()
            .1
            .split_once(']')
            .unwrap()
            .0;
        assert!(
            edits.contains(r#""applicability":"certain""#)
                && edits.contains(&format!("use {import}::*;")),
            "{plan}"
        );
        assert_eq!(fs::read_to_string(&file).unwrap(), source);
        agent(&dir, &["fix", "app.word", &std], 0);
        assert_eq!(
            fs::read_to_string(&file).unwrap(),
            format!("use {import}::*;\n\n{source}\n")
        );
        assert!(agent(&dir, &["fix", "app.word", &std], 0).contains(r#""status": "clean""#));
    }
}

#[test]
fn empty_vector_plan_includes_import_effect_and_both_constructors() {
    let dir = Scratch::new();
    let file = dir.0.join("app.word");
    let std = std_flag();
    let source =
        "fn main() { let xs: Vec<i64> = vec![]; let ys = vec![]; let x = 1; ys.push(x + 1); }";
    fs::write(&file, source).unwrap();
    let args = &["fix", "app.word", &std, "--allow-safe-effects"];
    let plan = agent(&dir, &[&args[..], &["--check"]].concat(), 1);
    assert_eq!(fs::read_to_string(&file).unwrap(), source);
    let edits = plan
        .split_once(r#""edits": [{"#)
        .unwrap()
        .1
        .split_once(']')
        .unwrap()
        .0;
    for change in [
        "use std_collections::*;",
        "eff { mem }",
        "vec_new()",
        "vec_new::<i64>()",
    ] {
        assert!(edits.contains(change), "{plan}");
    }
    agent(&dir, args, 0);
    let fixed = fs::read_to_string(&file).unwrap();
    assert_eq!(fixed, "use std_collections::*;\n\nfn main() eff { mem } {\n    let xs: Vec<i64> = vec_new();\n    let ys = vec_new::<i64>();\n    let x = 1;\n    ys.push(x + 1);\n}\n");
    agent(&dir, &["verify", "app.word", &std], 0);
}
