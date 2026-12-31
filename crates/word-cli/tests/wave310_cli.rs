mod support;

use std::fs;
use std::path::Path;
use std::time::{Duration, Instant};
use support::Scratch;

const STD: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/word-std");
const SAFE: &str = "--allow-safe-effects";
const LOCK: &str = "--spec-lock=base.word";

fn write(dir: &Scratch, path: &str, source: &str) {
    let file = dir.0.join(path);
    fs::create_dir_all(file.parent().unwrap()).unwrap();
    fs::write(file, source).unwrap();
}

fn run(dir: &Scratch, args: &[&str], exit: i32) -> String {
    let out = dir
        .wordc(args)
        .arg("--format=agent")
        .env_remove("WORD_STD")
        .env("WORD_CACHE_DIR", dir.0.join("cache"))
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(exit), "{args:?}: {out:?}");
    String::from_utf8(out.stdout).unwrap()
}

fn std_flag() -> String {
    format!("--std={}", Path::new(STD).canonicalize().unwrap().display())
}

#[test]
fn seeded_workspace_merge_checks_host_and_changed_dependencies() {
    let dir = Scratch::new();
    let copy = |path: &str| {
        write(
            &dir,
            &format!("kit/{path}"),
            &fs::read_to_string(Path::new(STD).join(path)).unwrap(),
        )
    };
    copy("Word.toml");
    for name in ["std-core", "std-alloc", "std-collections"] {
        for file in ["Word.toml", "src/lib.word"] {
            copy(&format!("crates/{name}/{file}"));
        }
    }
    let seed = run(
        &dir,
        &["ws", "verify", "--seed-std-cache", "kit", "--jobs=2"],
        0,
    );
    assert!(dir.0.join("kit/.wordcache").is_dir());
    let target = seed
        .split_once("\"target\": \"")
        .unwrap()
        .1
        .split('"')
        .next()
        .unwrap();
    let helper = "pub fn value() -> i64 ens ret == 1 { ret 1; }";
    write(
        &dir,
        "ws/Word.toml",
        "[workspace]\nmembers = [\"helper\", \"app\"]\n",
    );
    write(
        &dir,
        "ws/helper/Word.toml",
        "[package]\nname = \"helper\"\nkind = \"lib\"\nentry = \"lib.word\"\n",
    );
    write(&dir, "ws/helper/lib.word", helper);
    write(&dir, "ws/app/Word.toml", "[package]\nname = \"app\"\nkind = \"bin\"\nentry = \"main.word\"\ndeps = [\"helper\", \"std-collections\"]\n");
    write(&dir, "ws/app/main.word", "use std_collections::*;\nuse helper::*;\nfn main() -> i64 eff { mem } { let v: Vec<i64> = vec_new(); v.push(value()); ret v.get(0); }");
    let merge = [
        "ws",
        "parallel-merge",
        "ws",
        "ws",
        "ws",
        "-o",
        "merged",
        "--std=kit",
    ];
    let start = Instant::now();
    let default = run(&dir, &merge, 0);
    let elapsed = start.elapsed();
    assert!(elapsed < Duration::from_secs(10), "{elapsed:?}: {default}");
    assert!(default.contains("merged_and_proven"), "{default}");
    assert!(dir.0.join("cache").is_dir());
    let flag = format!("--target={target}");
    let explicit = run(&dir, &[&merge[..], &[flag.as_str()]].concat(), 0);
    let count = |report: &str| {
        report
            .split_once("\"functions_verified\": ")
            .unwrap()
            .1
            .split(',')
            .next()
            .unwrap()
            .parse::<usize>()
            .unwrap()
    };
    assert_eq!(count(&default), count(&explicit));
    let app = fs::read_to_string(dir.0.join("ws/app/main.word")).unwrap();
    write(
        &dir,
        "ws/app/main.word",
        &format!("{app}\nfn unused() -> i64 ens ret > 0 {{ ret 0; }}"),
    );
    assert!(run(&dir, &merge, 1).contains("E_POSTCOND_FAIL"));
    assert_eq!(
        fs::read_to_string(dir.0.join("merged/app/main.word")).unwrap(),
        app
    );
    write(&dir, "ws/app/main.word", &app);
    write(
        &dir,
        "ws/helper/lib.word",
        &helper.replace("ret 1;", "ret 0;"),
    );
    assert!(run(&dir, &merge, 1).contains("E_POSTCOND_FAIL"));
    assert_eq!(
        fs::read_to_string(dir.0.join("merged/helper/lib.word")).unwrap(),
        helper
    );
}

#[test]
fn merge_target_lists_and_host_fallback() {
    let dir = Scratch::new();
    write(
        &dir,
        "ws/Word.toml",
        "[package]\nname = \"sample\"\nkind = \"lib\"\ntargets = [\"wasm32\"]\n",
    );
    write(&dir, "ws/src/lib.word", "pub fn value() -> i64 { ret 1; }");
    let merge = ["ws", "parallel-merge", "ws", "ws", "ws", "-o", "out"];
    for flags in [&[][..], &["--target=linux-x64,wasm32"], &["--target=all"]] {
        assert!(run(&dir, &[&merge[..], flags].concat(), 0).contains("merged_and_proven"));
    }
    for flag in ["--target=linux-x64", "--target=wasm32,missing"] {
        run(&dir, &[&merge[..], &[flag]].concat(), 2);
    }
    let help = dir
        .wordc(&["ws", "parallel-merge", "--help"])
        .output()
        .unwrap();
    assert!(help.status.success());
    let text = String::from_utf8(help.stdout).unwrap();
    assert!(text.contains("--target=all") && text.contains("--std=DIR"));
}

#[test]
fn opaque_lengths_are_directional_in_all_contract_checks() {
    let dir = Scratch::new();
    let std = std_flag();
    for (ty, body) in [
        ("String", "ret string_from_str(\"abc\");"),
        (
            "Vec<i64>",
            "let v: Vec<i64> = vec_new(); v.push(1); v.push(2); v.push(3); ret v;",
        ),
    ] {
        let weak = format!("use std_collections::*;\npub fn label() -> {ty} eff {{ mem }} ens ret.len >= 1 {{ {body} }}\n");
        let strong = weak.replace(">= 1", ">= 3");
        for (base, candidate, exit) in [(&weak, &strong, 0), (&strong, &weak, 1)] {
            write(&dir, "base.word", base);
            write(&dir, "b.word", base);
            write(&dir, "a.word", candidate);
            for args in [
                &["verify", "a.word", LOCK][..],
                &["parallel-check", "base.word", "a.word", "b.word"],
                &[
                    "parallel-merge",
                    "base.word",
                    "a.word",
                    "b.word",
                    "-o",
                    "out.word",
                ],
            ] {
                let json = run(&dir, &[args, &[std.as_str()]].concat(), exit);
                assert_eq!(json.contains("E_SPEC_WEAKENED"), exit == 1, "{json}");
            }
        }
    }
}

#[test]
fn opaque_parameters_do_not_share_fields() {
    let dir = Scratch::new();
    let base =
        "use std_collections::*;\npub fn f(view x: Vec<i64>, view y: Vec<i64>) req x.len >= 3 {}";
    write(&dir, "base.word", base);
    for (req, exit) in [("x.len >= 1", 0), ("y.len >= 1", 1), ("x.cap >= 1", 1)] {
        write(&dir, "a.word", &base.replace("x.len >= 3", req));
        let json = run(&dir, &["verify", "a.word", LOCK, &std_flag()], exit);
        assert_eq!(json.contains("E_SPEC_WEAKENED"), exit == 1, "{json}");
    }
}

fn imported_structs(declarations: &str) -> Scratch {
    let dir = Scratch::new();
    write(
        &dir,
        "kit/Word.toml",
        "[workspace]\nmembers = [\"crates/*\"]\n",
    );
    write(
        &dir,
        "kit/crates/helper/Word.toml",
        "[package]\nname = \"helper\"\nkind = \"lib\"\nentry = \"lib.word\"\n",
    );
    write(&dir, "kit/crates/helper/lib.word", declarations);
    dir
}

#[test]
fn imported_integer_fields_preserve_contract_bounds() {
    let dir =
        imported_structs("pub struct Counter { val: u64 }\npub struct Mixed { a: i64, b: u64 }");
    let counter = |ens: &str| {
        format!("use helper::*;\npub fn make() -> Counter {ens} {{ ret Counter {{ val: 1 }}; }}")
    };
    let check = |base: &str, candidate: &str, exit| {
        write(&dir, "base.word", base);
        write(&dir, "a.word", candidate);
        let json = run(&dir, &["verify", "a.word", LOCK, "--std=kit"], exit);
        assert_eq!(json.contains("E_SPEC_WEAKENED"), exit == 1, "{json}");
    };
    let bounded = counter("ens ret.val <= 100");
    check(&bounded, &counter("ens ret.val <= 50"), 0);
    check(
        &bounded,
        &counter("ens ret.val <= 100 || ret.val > 9223372036854775807"),
        1,
    );
    let upper = counter("ens ret.val <= 9223372036854775807");
    reject_imported_weakening(&dir, &upper, &counter(""));
    check(&counter("ens ret.val >= 0"), &counter(""), 1);
    for (ty, req) in [
        ("Counter", "c.val <= 9223372036854775807"),
        ("Counter", "c.val >= 0"),
        ("Mixed", "c.a >= 0 || c.b <= 9223372036854775807"),
    ] {
        let signature = format!("use helper::*;\npub fn read(view c: {ty})");
        check(
            &format!("{signature} {{}}"),
            &format!("{signature} req {req} {{}}"),
            1,
        );
    }
}

#[test]
fn imported_float_fields_reject_nan_disjunctions() {
    let dir = imported_structs("pub struct Report { x: f64, ok: i64 }");
    let signature = "use helper::*;\npub fn make() -> Report ens ret.ok == 1";
    let base = format!("{signature} {{ ret Report {{ x: 0.0, ok: 1 }}; }}");
    for extra in ["ret.x != ret.x", "!(ret.x <= ret.x)"] {
        let candidate =
            format!("{signature} || {extra} {{ ret Report {{ x: 0.0 / 0.0, ok: 0 }}; }}");
        reject_imported_weakening(&dir, &base, &candidate);
    }
}

#[test]
fn imported_float_fields_cannot_drop_reflexivity_guarantees() {
    let dir = imported_structs("pub struct Meter { x: f64 }\npub struct F32Box { x: f32 }");
    for ty in ["Meter", "F32Box"] {
        let signature = format!("use helper::*;\npub fn make() -> {ty}");
        let candidate = format!("{signature} {{ ret {ty} {{ x: 0.0 / 0.0 }}; }}");
        for op in ["==", "<="] {
            let base = format!("{signature} ens ret.x {op} ret.x {{ ret {ty} {{ x: 0.0 }}; }}");
            reject_imported_weakening(&dir, &base, &candidate);
        }
    }
}

#[test]
fn imported_float_fields_cannot_require_reflexivity() {
    let dir = imported_structs("pub struct Meter { x: f64 }");
    let signature = "use helper::*;\npub fn read(view m: Meter)";
    reject_imported_weakening(
        &dir,
        &format!("{signature} {{}}"),
        &format!("{signature} req m.x == m.x {{}}"),
    );
}

fn reject_imported_weakening(dir: &Scratch, base: &str, candidate: &str) {
    write(dir, "base.word", base);
    write(dir, "b.word", base);
    write(dir, "a.word", candidate);
    for args in [
        &["verify", "a.word", LOCK, "--std=kit"][..],
        &[
            "parallel-check",
            "base.word",
            "a.word",
            "b.word",
            "--std=kit",
        ],
    ] {
        let json = run(dir, args, 1);
        assert!(
            json.contains("E_SPEC_WEAKENED"),
            "{args:?}: {base} -> {candidate}: {json}"
        );
    }
}

#[test]
fn opaque_implication_checks_at_most_three_distinct_fields() {
    let dir = Scratch::new();
    for (extra, exit) in [("", 0), (" && y.cap >= 1", 1)] {
        let base = format!(
            "use std_collections::*;\npub fn f(view x: Vec<i64>, view y: Vec<i64>) req x.len >= 3 && x.cap >= 1 && y.len >= 1{extra} {{}}"
        );
        write(&dir, "base.word", &base);
        write(&dir, "a.word", &base.replace("x.len >= 3", "x.len >= 2"));
        let json = run(&dir, &["verify", "a.word", LOCK, &std_flag()], exit);
        assert_eq!(json.contains("E_SPEC_WEAKENED"), exit == 1, "{json}");
    }
}

#[test]
fn safe_effects_repair_impl_method() {
    let dir = Scratch::new();
    let source = "struct S { x: i64 }\nimpl S { fn show(view self) { io.println(self.x); } }";
    write(&dir, "a.word", source);
    let preview = run(&dir, &["fix", "a.word", SAFE, "--check"], 1);
    assert!(
        preview.contains(r#""status": "planned""#)
            && preview.contains(r#""replacement":"eff { io } ""#),
        "{preview}"
    );
    let file = dir.0.join("a.word");
    assert_eq!(fs::read_to_string(&file).unwrap(), source);
    let fixed = run(&dir, &["fix", "a.word", SAFE], 0);
    assert!(fixed.contains(r#""status": "fixed""#), "{fixed}");
    assert_eq!(
        fs::read_to_string(file).unwrap(),
        "struct S { x: i64 }\n\nimpl S { fn show(view self) eff { io } { io.println(self.x); } }\n"
    );
    let verified = run(&dir, &["verify", "a.word", "--no-cache"], 0);
    assert!(verified.contains(r#""ok": true"#), "{verified}");
}

#[test]
fn safe_effects_repair_leaf_and_caller_with_or_without_lock() {
    let dir = Scratch::new();
    let std = std_flag();
    let source = "use std_collections::*;\nfn mk() -> String { io.println(1); ret string_from_str(\"abc\"); }\nfn main() { let s = mk(); }";
    write(&dir, "base.word", source);
    for lock in [&[][..], &[LOCK]] {
        write(&dir, "a.word", source);
        let args = [&["fix", "a.word", SAFE, &std][..], lock].concat();
        let limited = run(&dir, &[&args[..], &["--budget-ms=0"]].concat(), 1);
        assert!(limited.contains("E_FIX_BUDGET"), "{limited}");
        let check = run(&dir, &[&args[..], &["--check"]].concat(), 1);
        assert!(
            check.contains("planned") && check.matches("certain").count() >= 2,
            "{check}"
        );
        assert_eq!(fs::read_to_string(dir.0.join("a.word")).unwrap(), source);
        let fixed = run(&dir, &args, 0);
        assert!(fixed.contains("\"fixed\""), "{fixed}");
        let text = fs::read_to_string(dir.0.join("a.word")).unwrap();
        assert_eq!(text.matches("eff { io, mem }").count(), 2, "{text}");
        let verified = run(&dir, &["verify", "a.word", &std], 0);
        assert!(verified.contains("\"proven\""), "{verified}");
    }
}

#[test]
fn unsafe_effects_are_never_inserted() {
    let dir = Scratch::new();
    for effect in ["fs", "raw_mem", "ffi", "net", "os", "diverge"] {
        let source = format!("fn op() eff {{ {effect} }} {{}} fn main() {{ op(); }}");
        write(&dir, "a.word", &source);
        let json = run(&dir, &["fix", "a.word", SAFE], 1);
        assert!(json.contains("E_EFFECT_DENIED"), "{json}");
        assert_eq!(fs::read_to_string(dir.0.join("a.word")).unwrap(), source);
    }
}

#[test]
fn invalid_hash_reports_only_the_user_signature() {
    let dir = Scratch::new();
    write(
        &dir,
        "a.word",
        "use std_collections::*;
struct Key { n: i64 }
impl Hash for Key { fn hash(view self) -> u64 { ret 0; } }
impl Eq for Key { fn eq(view self, view other: Key) -> bool { ret self.n == other.n; } }
fn main() eff { mem } { let m = map_new::<Key, i64>(); m.insert(Key { n: 1 }, 1); }",
    );
    let json = run(&dir, &["verify", "a.word", &std_flag()], 1);
    assert!(
        json.contains("E_IFACE_SIG_MISMATCH") && json.contains("i64") && json.contains("u64"),
        "{json}"
    );
    assert_eq!(json.matches("\"code\": \"E_").count(), 1, "{json}");
}

#[test]
fn assert_closure_hint_is_reported_once_per_call() {
    let dir = Scratch::new();
    write(
        &dir,
        "a.word",
        "fn main() { let f = |x: i64| x +% 1; assert(f(1) == 2); }",
    );
    let json = run(&dir, &["verify", "a.word"], 1);
    assert_eq!(json.matches("\"E_MONO\"").count(), 1, "{json}");
    assert!(
        json.contains("let r = f(...); assert(r == ...);")
            && !json.contains("fix the generic declaration"),
        "{json}"
    );
}
