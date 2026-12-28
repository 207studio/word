mod support;

use std::fs;
use support::Scratch;

fn workspace() -> Scratch {
    let ws = Scratch::new();
    fs::write(
        ws.0.join("Word.toml"),
        "[workspace]\nmembers = [\"crates/*\"]\n",
    )
    .unwrap();
    for (name, kind, deps) in [
        ("storage", "lib", ""),
        ("reader", "lib", ""),
        ("bridge", "lib", "\"reader\""),
        ("app", "bin", "\"storage\", \"reader\", \"bridge\""),
    ] {
        let dir = ws.0.join("crates").join(name);
        fs::create_dir_all(&dir).unwrap();
        fs::write(
            dir.join("Word.toml"),
            format!("[package]\nname = \"{name}\"\nkind = \"{kind}\"\nentry = \"entry.word\"\ndeps = [{deps}]\nallowed_effects = [\"mem\", \"raw_mem\"]\n"),
        )
        .unwrap();
    }
    fs::write(
        ws.0.join("crates/storage/entry.word"),
        "pub fn rel(p: i64) eff { mem, raw_mem } { mem.free(p, 16); }",
    )
    .unwrap();
    fs::write(ws.0.join("crates/bridge/entry.word"),
        "use reader::*; pub fn relay(p:i64) -> i64 eff { mem, raw_mem } { let q = p; ret peek(q); }").unwrap();
    ws
}

fn reader(ws: &Scratch, expression: &str) {
    fs::write(
        ws.0.join("crates/reader/entry.word"),
        format!(
            "
        pub struct Pair {{ left:i64, right:i64 }}
        pub fn peek(p:i64) -> i64 eff {{ mem, raw_mem }} {{ ret {expression}; }}
        pub fn nested(p:i64) -> i64 eff {{ mem, raw_mem }} {{ ret peek(peek(p)); }}
        pub fn adjacent(p:i64) -> i64 eff {{ mem, raw_mem }} {{ ret peek(mem.load_i64(p, 8)); }}
        pub fn release_left(r:Pair) eff {{ mem, raw_mem }} {{ mem.free(r.left, 16); }}
        pub fn write(p:i64, x:i64) eff {{ mem, raw_mem }} {{ mem.store_i64(p, 0, x); }}
        pub fn project(view r:Pair) -> i64 eff {{ mem, raw_mem }} {{ ret peek(r.left); }}"
        ),
    )
    .unwrap();
}

fn verify(ws: &Scratch, body: &str, valid: bool) -> String {
    fs::write(
        ws.0.join("crates/app/entry.word"),
        format!(
            "
        use storage::*; use reader::*; use bridge::*;
        fn main() -> i64 eff {{ mem, raw_mem }} {{ let p = mem.alloc(16); {body} }}"
        ),
    )
    .unwrap();
    let output = ws
        .wordc(&["ws", "verify", ".", "--format=agent"])
        .env("WORD_CACHE_DIR", ws.0.join("cache"))
        .output()
        .unwrap();
    let report = String::from_utf8(output.stdout).unwrap();
    assert_eq!(output.status.code(), Some(i32::from(!valid)), "{report}");
    if valid {
        assert!(report.contains(r#""status": "proven""#), "{report}");
    } else {
        assert!(report.contains("E_USE_AFTER_FREE"), "{report}");
    }
    report
}

#[test]
fn resource_arguments_follow_integer_transforms_and_require_distinct_storage() {
    let helpers = "
        pub struct Inputs { left:i64, right:i64 }
        pub fn projected(pair:Inputs) -> i64 eff { mem, raw_mem } {
            mem.free(pair.left, 16);
            ret mem.load_i64(pair.right, 0);
        }
        pub fn derived(p:i64) -> i64 {
            ret bits_u64_to_i64(bits_i64_to_u64(wrapping_add(0, p)));
        }
        pub fn release_read(a:i64, b:i64) -> i64 eff { mem, raw_mem } {
            mem.free(a, 16);
            ret mem.load_i64(b, 0);
        }
        pub fn release_both(a:i64, b:i64) eff { mem, raw_mem } {
            mem.free(a, 16);
            mem.free(b, 16);
        }";
    let ws = workspace();
    reader(&ws, "mem.load_i64(p, 0)");
    fs::write(ws.0.join("crates/storage/entry.word"), helpers).unwrap();
    let both = |body: &str, valid: bool| {
        let imported = verify(&ws, body, valid);
        let source = format!(
            "{helpers}
            fn main() -> i64 eff {{ mem, raw_mem }} {{ let p = mem.alloc(16); {body} }}"
        );
        fs::write(ws.0.join("single.word"), source).unwrap();
        let out = ws
            .wordc(&["verify", "single.word", "--format=agent", "--no-cache"])
            .output()
            .unwrap();
        assert_eq!(
            out.status.code(),
            Some(i32::from(!valid)),
            "{body}: {out:?}"
        );
        let local = String::from_utf8(out.stdout).unwrap();
        if !valid {
            assert!(local.contains("E_USE_AFTER_FREE"), "{body}: {local}");
        }
        [local, imported]
    };
    for value in [
        "derived(p)",
        "wrapping_add(p, 0)",
        "wrapping_sub(p, 0)",
        "wrapping_mul(1, p)",
        "min(p, p)",
        "max(0, p)",
        "sat_sub(p, 0)",
        "p << 0",
        "p >> 0",
        "bits_u64_to_i64(bits_i64_to_u64(p))",
    ] {
        both(
            &format!("let q = {value}; mem.free(p, 16); ret mem.load_i64(q, 0);"),
            false,
        );
    }
    for body in [
        "ret release_read(p, p);",
        "let q = derived(p); ret release_read(q, p);",
        "release_both(p, derived(p)); ret 0;",
        "ret projected(Inputs { left:p, right:wrapping_add(p, 0) });",
    ] {
        for report in both(body, false) {
            assert!(report.contains("same allocation"), "{body}: {report}");
        }
    }
    both(
        "let q = mem.alloc(16); release_both(p, derived(q)); ret 0;",
        true,
    );
    both(
        "let q = mem.alloc(16); let x = release_read(p, q); mem.free(q, 16); ret x;",
        true,
    );
    for call in [
        "let x = projected(Inputs { left:p, right:q });",
        "let args = Inputs { left:p, right:q }; let x = projected(args);",
    ] {
        let prefix = format!("let q = mem.alloc(16); {call}");
        both(&format!("{prefix} mem.free(q, 16); ret x;"), true);
        both(&format!("{prefix} mem.free(p, 16); ret x;"), false);
    }
}

#[test]
fn imported_accesses_observe_reclamation_and_field_identity() {
    let ws = workspace();
    reader(&ws, "mem.load_i64(p, 0)");
    verify(&ws, "let x = peek(p); rel(p); ret x;", true);
    verify(&ws, "rel(p); ret peek(p);", false);
    verify(&ws, "let alias = p; rel(p); ret relay(alias);", false);
    verify(&ws, "write(p, 42); rel(p); ret 0;", true);
    verify(&ws, "rel(p); write(p, 42); ret 0;", false);
    for (field, valid) in [("left", false), ("right", true)] {
        verify(&ws, &format!("let q = mem.alloc(16); let r = Pair {{ left:p, right:q }}; rel(r.{field}); ret project(r);"), valid);
    }
}

#[test]
fn imported_accesses_follow_stored_values_and_strong_updates() {
    let ws = workspace();
    reader(&ws, "mem.load_i64(p, 0)");
    let setup = "let q = mem.alloc(16); let t = mem.alloc(16);
                 mem.store_i64(t, 0, p); mem.store_i64(t, 8, q);";
    for (body, valid) in [
        ("rel(p); ret nested(t);", false),
        ("rel(p); ret peek(peek(t));", false),
        ("rel(p); ret adjacent(t);", true),
        ("mem.store_i64(t, 0, q); rel(p); ret nested(t);", true),
    ] {
        verify(&ws, &format!("{setup} {body}"), valid);
    }
    verify(
        &ws,
        "let t = mem.alloc(16); write(t, p); rel(p); ret nested(t);",
        false,
    );
    let pair = "let q = mem.alloc(16); let r = Pair { left:p, right:q }; release_left(r);";
    verify(&ws, &format!("{pair} ret project(r);"), false);
    verify(&ws, &format!("{pair} ret peek(q);"), true);
}

#[test]
fn changing_only_imported_memory_behavior_invalidates_callers() {
    let ws = workspace();
    let body = "rel(p); ret relay(p);";
    reader(&ws, "0");
    let first = verify(&ws, body, true);
    reader(&ws, "mem.load_i64(p, 0)");
    let next = verify(&ws, body, false);
    let abi = |json: &str| {
        json.split(r#""crate": "reader", "abi_hash": ""#)
            .nth(1)
            .unwrap()[..64]
            .to_string()
    };
    assert_ne!(abi(&first), abi(&next));
    verify(&ws, body, false);
    reader(&ws, "0");
    verify(&ws, body, true);
}
