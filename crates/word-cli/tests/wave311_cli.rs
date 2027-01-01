mod support;

use std::fs;
use std::path::Path;
use support::Scratch;

const LOCK: &str = "--spec-lock=base.word";
const ALLOW: &str = "--allow-contract-weakening";
const SAFE: &str = "--allow-safe-effects";
const STD: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/word-std");
const MERGE: &[&str] = &["ws", "parallel-merge", "base", "a", "b", "-o", "out"];
const VERIFY: &[&str] = &["ws", "verify", "a", "--spec-lock=base"];
const MANIFEST: &str = "[package]\nname = \"sample\"\nkind = \"lib\"\nentry = \"lib.word\"\n";
const BASE: &str = "pub fn value(n: i64) -> i64 ens ret >= 1 { ret 2; }";

fn write(dir: &Scratch, path: &str, source: &str) {
    let path = dir.0.join(path);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, source).unwrap();
}

fn run(dir: &Scratch, args: &[&str], expected: i32) -> String {
    let out = dir
        .wordc(args)
        .arg("--format=agent")
        .env_remove("WORD_STD")
        .env("WORD_CACHE_DIR", dir.0.join("cache"))
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(expected), "{args:?}: {out:?}");
    String::from_utf8(out.stdout).unwrap()
}

fn package(dir: &Scratch, name: &str, source: &str) {
    write(dir, &format!("{name}/Word.toml"), MANIFEST);
    write(dir, &format!("{name}/lib.word"), source);
}

#[test]
fn workspace_locks_and_atomic_overrides() {
    let dir = Scratch::new();
    package(&dir, "base", BASE);
    package(&dir, "b", BASE);
    for changed in [
        BASE.replace("ens ret >= 1", ""),
        BASE.replace(">= 1", ">= 0"),
        BASE.replace("ens", "req n > 0 ens"),
        BASE.replace("ret 2;", "if n == 0 { rt.trap(); } ret 2;"),
        BASE.replace("ens", "eff { raw_mem } ens"),
    ] {
        package(&dir, "a", &changed);
        for args in [MERGE, VERIFY] {
            let out = run(&dir, args, 1);
            assert!(out.contains("E_SPEC_WEAKENED"), "{out}");
            if args == MERGE {
                assert!(
                    out.contains(r#""contract_weakenings": ["agent_a:sample:value"]"#),
                    "{out}"
                );
            }
            assert!(!dir.0.join("out").exists());
        }
    }
    package(&dir, "a", &BASE.replace("ens ret >= 1", ""));
    for args in [MERGE, VERIFY] {
        run(&dir, &[args, &[ALLOW]].concat(), 0);
    }
    let original = fs::read(dir.0.join("out/lib.word")).unwrap();
    package(&dir, "a", &BASE.replace("ens", "eff { io } ens"));
    run(&dir, MERGE, 1);
    assert_eq!(fs::read(dir.0.join("out/lib.word")).unwrap(), original);
    for args in [MERGE, VERIFY] {
        run(&dir, &[args, &[SAFE]].concat(), 0);
    }
}

const MEMBERS: &str = "[workspace]\nmembers = [\"crates/keep\", \"crates/leaf\"]\n";
const LEAF_PATH: &str = "crates/leaf/Word.toml";
const LEAF: &str = "[package]\nname = \"leaf\"\nkind = \"lib\"\nentry = \"src/lib.word\"\n";
const WASM: &str = "targets = [\"wasm32\"]\n";

fn workspace_fixture(keep: &str, leaf: &str) -> Scratch {
    let dir = Scratch::new();
    for root in ["base", "a", "b"] {
        write(&dir, &format!("{root}/Word.toml"), MEMBERS);
        write(&dir, &format!("{root}/crates/keep/Word.toml"), keep);
        write(&dir, &format!("{root}/crates/keep/lib.word"), BASE);
        write(&dir, &format!("{root}/{LEAF_PATH}"), leaf);
        write(&dir, &format!("{root}/crates/leaf/src/lib.word"), BASE);
        write(&dir, &format!("{root}/crates/leaf/src/empty.word"), "");
    }
    dir
}

fn manifest_merge(keep: &str, leaf: &str, agent: &str, path: &str, manifest: &str) -> Scratch {
    let dir = workspace_fixture(keep, leaf);
    write(&dir, &format!("{agent}/{path}"), manifest);
    let expected = format!(r#"["agent_{agent}:leaf:value"]"#);
    for flags in [&[][..], &["--target=linux-x64,wasm32"]] {
        let json = run(&dir, &[MERGE, flags].concat(), 1);
        assert!(json.contains(r#""code": "E_SPEC_WEAKENED""#), "{json}");
        assert!(!json.contains(".staging."), "{json}");
        assert!(!dir.0.join("out").exists());
        for field in ["contract_weakenings", "contract_breaks", "contract_changes"] {
            assert!(
                json.contains(&format!(r#""{field}": {expected}"#)),
                "{json}"
            );
        }
    }
    let json = run(&dir, &[MERGE, &[ALLOW]].concat(), 0);
    assert!(json.contains("merged_and_proven"), "{json}");
    assert!(
        json.contains(&format!(r#""contract_weakenings": {expected}"#)),
        "{json}"
    );
    assert_eq!(
        fs::read_to_string(dir.0.join("out").join(path)).unwrap(),
        manifest
    );
    assert_eq!(
        fs::read_to_string(dir.0.join("out/crates/leaf/src/lib.word")).unwrap(),
        BASE
    );
    dir
}

fn check_manifest_lock(dir: &Scratch, flags: &[&str], expected: &[&str]) {
    write(dir, "out/Word.toml", "original");
    let labels = format!("{expected:?}");
    for args in [VERIFY, MERGE] {
        let json = run(dir, &[args, flags].concat(), 1);
        assert!(json.contains(r#""code": "E_SPEC_WEAKENED""#), "{json}");
        assert!(!json.contains(".staging."), "{json}");
        for label in expected {
            let field = label.rsplit(':').next().unwrap();
            assert!(json.contains(&format!("`{field}`")), "{json}");
        }
        if args == MERGE {
            for key in ["contract_weakenings", "contract_breaks", "contract_changes"] {
                assert!(json.contains(&format!(r#""{key}": {labels}"#)), "{json}");
            }
        }
    }
    assert_eq!(
        fs::read_to_string(dir.0.join("out/Word.toml")).unwrap(),
        "original"
    );
    assert_eq!(fs::read_dir(dir.0.join("out")).unwrap().count(), 1);
    run(dir, &[VERIFY, &[ALLOW]].concat(), 0);
    let json = run(dir, &[MERGE, &[ALLOW]].concat(), 0);
    assert!(
        json.contains(&format!(r#""contract_weakenings": {labels}"#)),
        "{json}"
    );
}

#[test]
fn workspace_locks_explicit_effect_budgets() {
    let mem = "allowed_effects = [\"mem\"]\n";
    for (before, after, flags) in [
        (
            mem,
            "allowed_effects = [\"mem\", \"io\", \"fs\"]\n",
            &[][..],
        ),
        (mem, "", &[]),
        (
            "allowed_effects = []\n",
            "allowed_effects = [\"io\"]\n",
            &[SAFE],
        ),
    ] {
        let dir = workspace_fixture(MANIFEST, &format!("{LEAF}{before}"));
        let manifest = format!("{LEAF}{after}");
        write(&dir, &format!("a/{LEAF_PATH}"), &manifest);
        check_manifest_lock(&dir, flags, &["agent_a:leaf:allowed_effects"]);
        assert_eq!(
            fs::read_to_string(dir.0.join("out").join(LEAF_PATH)).unwrap(),
            manifest
        );
    }
    for before in ["", "allowed_effects = [\"mem\", \"io\"]\n"] {
        let dir = workspace_fixture(MANIFEST, &format!("{LEAF}{before}"));
        write(&dir, &format!("a/{LEAF_PATH}"), &format!("{LEAF}{mem}"));
        for args in [VERIFY, MERGE] {
            run(&dir, args, 0);
        }
    }
}

#[test]
fn workspace_locks_trust_and_seals_independently() {
    let trusted = format!("{MEMBERS}trusted_seals = [\"leaf\"]\n");
    let budget = format!("{LEAF}allowed_effects = [\"raw_mem\", \"ffi\"]\n");
    let sealed = format!("{budget}sealed_effects = [\"raw_mem\"]\n");
    let dir = workspace_fixture(MANIFEST, &budget);
    write(&dir, "a/Word.toml", &trusted);
    check_manifest_lock(&dir, &[], &["agent_a:leaf:trusted_seals"]);
    let wider = format!("{budget}sealed_effects = [\"raw_mem\", \"ffi\"]\n");
    for (before, after) in [(&budget, &sealed), (&sealed, &wider)] {
        let dir = workspace_fixture(MANIFEST, before);
        for root in ["base", "a", "b"] {
            write(&dir, &format!("{root}/Word.toml"), &trusted);
        }
        write(&dir, &format!("a/{LEAF_PATH}"), after);
        check_manifest_lock(&dir, &[], &["agent_a:leaf:sealed_effects"]);
    }
    let dir = workspace_fixture(MANIFEST, &sealed);
    for root in ["base", "b"] {
        write(&dir, &format!("{root}/Word.toml"), &trusted);
    }
    write(&dir, &format!("a/{LEAF_PATH}"), &budget);
    for args in [VERIFY, MERGE] {
        run(&dir, args, 0);
    }
}

#[test]
fn workspace_locks_new_trusted_members_and_attributes_each_manifest() {
    let dir = workspace_fixture(MANIFEST, LEAF);
    let keep = "[workspace]\nmembers = [\"crates/keep\"]\n";
    for root in ["base", "b"] {
        write(&dir, &format!("{root}/Word.toml"), keep);
    }
    write(
        &dir,
        "a/Word.toml",
        &format!("{MEMBERS}trusted_seals = [\"leaf\"]\n"),
    );
    let sealed = format!("{LEAF}allowed_effects = [\"ffi\"]\nsealed_effects = [\"ffi\"]\n");
    write(&dir, &format!("a/{LEAF_PATH}"), &sealed);
    check_manifest_lock(
        &dir,
        &[],
        &["agent_a:leaf:trusted_seals", "agent_a:leaf:sealed_effects"],
    );
    write(&dir, &format!("a/{LEAF_PATH}"), LEAF);
    write(&dir, &format!("b/{LEAF_PATH}"), &sealed);
    let json = run(&dir, MERGE, 1);
    assert!(json.contains("agent_a:leaf:trusted_seals"), "{json}");
    assert!(json.contains("agent_b:leaf:sealed_effects"), "{json}");
}

#[test]
fn workspace_merge_locks_removed_member_on_fallback_target() {
    manifest_merge(
        MANIFEST,
        &format!("{LEAF}{WASM}"),
        "a",
        "Word.toml",
        "[workspace]\nmembers = [\"crates/keep\"]\n",
    );
}

#[test]
fn workspace_merge_locks_replaced_entry() {
    manifest_merge(
        MANIFEST,
        LEAF,
        "b",
        LEAF_PATH,
        &LEAF.replace("lib.word", "empty.word"),
    );
}

#[test]
fn workspace_merge_locks_dropped_host_target() {
    let dir = workspace_fixture(&format!("{MANIFEST}{WASM}"), LEAF);
    write(&dir, &format!("a/{LEAF_PATH}"), &format!("{LEAF}{WASM}"));
    for flags in [
        &[][..],
        &["--target=linux-x64,wasm32"],
        &["--target=wasm32"],
    ] {
        let json = run(&dir, &[MERGE, flags].concat(), 1);
        assert!(json.contains("E_SPEC_WEAKENED"), "{json}");
        assert!(json.contains("agent_a:leaf:targets"), "{json}");
        assert!(!dir.0.join("out").exists());
    }
    let json = run(&dir, &[MERGE, &[ALLOW]].concat(), 0);
    assert!(json.contains("agent_a:leaf:targets"), "{json}");
    assert!(json.contains("agent_a:leaf:value"), "{json}");
}

#[test]
fn workspace_reports_each_agents_contracts_and_accepts_refactoring() {
    let dir = Scratch::new();
    let source = format!("{BASE}\n{}\n", BASE.replace("value", "other"));
    package(&dir, "base", &source);
    package(&dir, "a", &source.replacen(">= 1", "== 2", 1));
    package(
        &dir,
        "b",
        &source.replace("other(n: i64) -> i64 ens ret >= 1", "other(n: i64) -> i64"),
    );
    let json = run(&dir, MERGE, 1);
    for field in [
        r#""contract_strengthenings": ["agent_a:sample:value"]"#,
        r#""contract_breaks": ["agent_b:sample:other"]"#,
        r#""contract_changes": ["#,
    ] {
        assert!(json.contains(field), "{json}");
    }
    run(&dir, VERIFY, 0);
    package(&dir, "b", &source);
    let out = run(&dir, MERGE, 0);
    assert!(
        out.contains(r#""contract_strengthenings": ["agent_a:sample:value"]"#),
        "{out}"
    );
    package(&dir, "a", &source.replace("ret 2;", "let x = 2; ret x;"));
    run(&dir, VERIFY, 0);
}

#[test]
fn workspace_uses_imported_fields() {
    let dir = Scratch::new();
    let base = "use helper::*; pub fn make() -> Meter ens ret.x >= 0.0 { ret Meter { x: 1.0 }; }";
    for name in ["base", "a", "b"] {
        write(
            &dir,
            &format!("{name}/Word.toml"),
            "[workspace]\nmembers = [\"helper\",\"app\"]\n",
        );
        write(
            &dir,
            &format!("{name}/helper/Word.toml"),
            &MANIFEST.replace("sample", "helper"),
        );
        write(
            &dir,
            &format!("{name}/helper/lib.word"),
            "pub struct Meter { x: f64 }",
        );
        write(
            &dir,
            &format!("{name}/app/Word.toml"),
            &format!("{MANIFEST}deps = [\"helper\"]\n"),
        );
        write(&dir, &format!("{name}/app/lib.word"), base);
    }
    write(&dir, "a/app/lib.word", &base.replace(">= 0.0", ">= 1.0"));
    for args in [MERGE, VERIFY] {
        run(&dir, args, 0);
    }
    write(
        &dir,
        "a/app/lib.word",
        &base.replace("ens ret.x >= 0.0", ""),
    );
    for args in [MERGE, VERIFY] {
        assert!(run(&dir, args, 1).contains("E_SPEC_WEAKENED"));
    }
}

#[test]
fn trap_slices_preserve_inputs_and_allow_unrelated_edits() {
    let dir = Scratch::new();
    let base = "fn helper(n: i64) -> i64 { ret n; }
fn nonneg(n: i64) -> i64 req n >= -100 ens ret >= 0 {
    let i = 2; while i > 0 inv i >= 0 dec i { i -= 1; }
    if n < 0 { rt.trap(); } ret 2;
}
fn main() -> i64 { let a = helper(3); ret nonneg(3) +% helper(a); }";
    write(&dir, "base.word", base);
    let verify = ["verify", "a.word", LOCK];
    for ok in [
        base.replace("ret n;", "ret 5;"),
        base.replace("ens ret >= 0", "ens ret == 2")
            .replace("req n >= -100", ""),
        base.replace("inv i >= 0", "inv i >= -1"),
        base.replace("n < 0", "0 > n"),
        base.replace("helper(a)", "helper(2)"),
    ] {
        write(&dir, "a.word", &ok);
        run(&dir, &verify, 0);
    }
    for bad in [
        base.replace("n < 0", "n < -1"),
        base.replace("n < 0", "n <= 0"),
        base.replace("n < 0", "n == 1"),
        base.replace("ret 2;", "rt.trap();"),
        base.replace("nonneg(3)", "nonneg(2)"),
    ] {
        write(&dir, "a.word", &bad);
        assert!(run(&dir, &verify, 1).contains("E_SPEC_WEAKENED"));
    }
    write(
        &dir,
        "base.word",
        "fn f() -> i64 ens ret >= 0 ens ret <= 2 { ret 1; }",
    );
    write(&dir, "a.word", "fn f() -> i64 { ret 1; }");
    assert_eq!(run(&dir, &verify, 1).matches("E_SPEC_WEAKENED").count(), 1);
}

#[test]
fn typed_projections_handle_floats_unsigned_ranges_and_booleans() {
    let dir = Scratch::new();
    write(
        &dir,
        "kit/Word.toml",
        "[workspace]\nmembers = [\"crates/*\"]\n",
    );
    write(
        &dir,
        "kit/crates/helper/Word.toml",
        &MANIFEST.replace("sample", "helper"),
    );
    let data = "pub struct Meter { x: f64 } pub struct F32Box { x: f32 } pub struct Counter { val: u64 } pub struct Flag { ok: bool }";
    write(&dir, "kit/crates/helper/lib.word", data);
    write(&dir, "data.word", data);
    let check = |base: &str, candidate: &str, exit| {
        write(&dir, "base.word", base);
        write(&dir, "a.word", candidate);
        let out = run(&dir, &["verify", "a.word", LOCK, "--std=kit"], exit);
        assert_eq!(out.contains("E_SPEC_WEAKENED"), exit == 1, "{out}");
    };
    for ty in ["Meter", "F32Box"] {
        for import in ["use helper::*;", r#"import "data.word";"#] {
            let base = format!(
                "{import}\npub fn make() -> {ty} ens ret.x >= 0.0 {{ ret {ty} {{ x: 1.0 }}; }}"
            );
            check(&base, &base.replace(">= 0.0", ">= 1.0"), 0);
            check(
                &base,
                &base.replace(">= 0.0", ">= 0.0 || ret.x != ret.x"),
                1,
            );
        }
    }
    let base = "use helper::*; pub fn read(view v: Counter) req v.val <= 100 {}";
    check(base, &base.replace("100", "50"), 1);
    let base = "use helper::*; pub fn read(view v: Flag) req v.ok {}";
    check(base, &base.replace("req v.ok", "req !v.ok"), 1);
}

fn count(json: &str, field: &str) -> usize {
    json.split_once(&format!("\"{field}\": "))
        .unwrap()
        .1
        .split(',')
        .next()
        .unwrap()
        .parse()
        .unwrap()
}

#[test]
fn cold_seed_reuses_std_proofs_and_exact_length_models() {
    let dir = Scratch::new();
    let copy = |name: &str| {
        write(
            &dir,
            &format!("kit/{name}"),
            &fs::read_to_string(Path::new(STD).join(name)).unwrap(),
        )
    };
    copy("Word.toml");
    for name in ["std-core", "std-alloc", "std-collections", "std-os"] {
        let root = format!("crates/{name}");
        copy(&format!("{root}/Word.toml"));
        for file in fs::read_dir(Path::new(STD).join(&root).join("src")).unwrap() {
            let file = file.unwrap();
            if file.path().extension().is_some_and(|e| e == "word") {
                copy(&format!(
                    "{root}/src/{}",
                    file.file_name().to_str().unwrap()
                ));
            }
        }
    }
    run(
        &dir,
        &["ws", "verify", "kit", "--seed-std-cache", "--jobs=2"],
        0,
    );
    write(
        &dir,
        "ws/Word.toml",
        &format!("{MANIFEST}deps = [\"std-core\",\"std-collections\"]\n"),
    );
    write(
        &dir,
        "ws/lib.word",
        "use std_collections::*; pub fn size(view v: Vec<i64>) -> i64 { ret v.len(); }",
    );
    write(&dir,"args.word","use std_collections::*; use std_os::*; fn main() -> i64 eff { os, mem } { let v = args(); ret v.len(); }");
    for (i, args) in [&["ws", "verify", "ws"][..], &["verify", "args.word"]]
        .into_iter()
        .enumerate()
    {
        let out = dir
            .wordc(args)
            .args(["--std=kit", "--format=agent", "--jobs=2"])
            .env_remove("WORD_STD")
            .env("WORD_CACHE_DIR", dir.0.join(format!("cold{i}")))
            .output()
            .unwrap();
        assert!(out.status.success(), "{out:?}");
        let json = String::from_utf8(out.stdout).unwrap();
        let hits = count(&json, "cache_hits");
        let total = count(
            &json,
            if i == 0 {
                "functions_verified"
            } else {
                "functions"
            },
        );
        let queries = count(&json, "fresh_queries");
        eprintln!("{args:?} {hits}/{total} cached, {queries} fresh queries");
        assert!(
            total > 100 && hits * 100 > total * 98 && queries < 100,
            "{json}"
        );
    }
    for ty in ["String", "Vec<i64>"] {
        let base = format!("use std_collections::*; pub fn size(view v: {ty}) -> i64 ens ret >= v.len {{ ret v.len(); }}");
        write(&dir, "base.word", &base);
        write(&dir, "a.word", &base.replace(">=", "=="));
        run(&dir, &["verify", "a.word", LOCK, "--std=kit"], 0);
    }
    write(&dir,"a.word","use std_collections::*; fn main() eff { mem } { let v: Vec<i64> = Vec::new(); println!(1); }");
    run(&dir, &["fix", "a.word", SAFE, "--std=kit"], 0);
    let fixed = fs::read_to_string(dir.0.join("a.word")).unwrap();
    assert!(
        fixed.contains("vec_new()") && fixed.contains("io.println(1)") && fixed.contains("mem, io"),
        "{fixed}"
    );
}

#[test]
fn fmt_and_locked_fix_preserve_contracts() {
    let dir = Scratch::new();
    write(&dir, "a.word", r#"fn main(){let x=f"hello".as_slice();}"#);
    for args in [&["fmt", "a.word"][..], &["fmt", "--check", "a.word"]] {
        assert!(dir.wordc(args).output().unwrap().status.success());
    }
    assert!(fs::read_to_string(dir.0.join("a.word"))
        .unwrap()
        .contains(r#"f"hello".as_slice()"#));
    write(&dir, "base.word", "fn main() {}");
    write(&dir, "a.word", "fn main() { println!(1); }");
    run(&dir, &["fix", "a.word", LOCK, SAFE], 0);
    assert_eq!(
        fs::read_to_string(dir.0.join("a.word")).unwrap(),
        "fn main() eff { io } { io.println(1); }\n"
    );
    let source = "fn divide(x: i64) -> i64 { ret 5 / x; }";
    for name in ["base.word", "a.word"] {
        write(&dir, name, source);
    }
    let out = run(&dir, &["fix", "a.word", LOCK], 1);
    assert!(
        !out.contains("add precondition") && !out.contains("add `req"),
        "{out}"
    );
    assert_eq!(fs::read_to_string(dir.0.join("a.word")).unwrap(), source);
}
