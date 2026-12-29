mod support;

use std::fs;
use support::Scratch;

fn agent(case: &Scratch, args: &[&str]) -> std::process::Output {
    case.wordc(args)
        .args(["--format=agent", "--target=wasm32"])
        .arg(concat!(
            "--std=",
            env!("CARGO_MANIFEST_DIR"),
            "/../../std/word-std"
        ))
        .env("WORD_CACHE_DIR", case.0.join("cache"))
        .output()
        .unwrap()
}

fn report(case: &Scratch, args: &[&str], reachable: bool, assumed: bool) -> String {
    let output = agent(case, args);
    let out = String::from_utf8(output.stdout).unwrap();
    assert!(output.status.success(), "{out} {:?}", output.stderr);
    let assumptions = out
        .split_once(r#""trust_assumptions": ["#)
        .unwrap()
        .1
        .split(']')
        .next()
        .unwrap();
    assert_eq!(out.contains(r#""trap_sites": ["#), reachable, "{out}");
    assert_eq!(assumptions.contains(r#""rt.trap""#), assumed, "{out}");
    out
}

fn verify(source: &str, reachable: bool) -> String {
    let case = Scratch::new();
    fs::write(case.0.join("main.word"), source).unwrap();
    report(
        &case,
        &["verify", "main.word", "--no-cache"],
        reachable,
        true,
    )
}

#[test]
fn program_roots_and_library_scope() {
    let dead = "fn unused() { rt.trap(); }";
    verify(&format!("{dead} fn main() -> i64 {{ ret 0; }}"), false);
    verify(dead, true);
    verify(
        "pub fn api() { rt.trap(); } fn main() -> i64 { ret 0; }",
        true,
    );
    let out = verify("fn main() -> i64 { rt.trap(); }", true);
    assert!(
        out.contains(r#""path": ["main"], "file_id": 0, "line": 1, "col": 20"#),
        "{out}"
    );
}

#[test]
fn conditional_sites_survive_transitive_calls_and_cache_hits() {
    let case = Scratch::new();
    fs::write(
        case.0.join("main.word"),
        "fn leaf(n: i64) { if n == 0 { rt.trap(); } else { rt.trap(); } }
fn other() { rt.trap(); }
fn root() { leaf(1); }
fn main() -> i64 { root(); ret 0; }",
    )
    .unwrap();
    let uncached = report(&case, &["verify", "main.word", "--no-cache"], true, true);
    report(&case, &["verify", "main.word"], true, true);
    let warm = report(&case, &["verify", "main.word"], true, true);
    let hits = warm
        .split_once(r#""cache_hits": "#)
        .unwrap()
        .1
        .split(',')
        .next()
        .unwrap();
    assert!(hits.parse::<usize>().unwrap() > 0, "{warm}");
    let built = report(&case, &["build", "main.word", "-o", "out.wasm"], true, true);
    for out in [&uncached, &warm, &built] {
        assert_eq!(
            out.matches(r#""path": ["main", "root", "leaf"]"#).count(),
            2,
            "{out}"
        );
        assert!(!out.contains("other"), "{out}");
    }
}

#[test]
fn resolves_methods_before_following_generic_calls() {
    let source = "struct Bad { n: i64 }
struct Good { n: i64 }
fn check<T>(view v: T, n: i64) { if n == 0 { rt.trap(); } }
impl Good { fn read(view self) -> i64 { ret self.n; } }
impl Bad { fn read(view self) -> i64 { check(self, self.n); ret self.n; } }
fn main() -> i64 { let b = Bad { n: 0 }; ret b.read(); }";
    verify(&source.replace("= Bad", "= Good"), false);
    let out = verify(source, true);
    assert!(out.contains("check") && out.contains("read"), "{out}");
}

#[test]
fn size_query_does_not_run_cleanup() {
    let source = "struct Owned { n: i64 } drop Owned(self) { rt.trap(); } fn main() -> i64 { ret mem.size_of::<Owned>(); }";
    verify(source, false);
    let case = Scratch::new();
    let layout = "struct Owned { n: i64 }
fn destroy() { rt.trap(); }
drop Owned(self) eff { mem } { destroy(); }
fn main() -> i64 { ret mem.size_of::<Owned>(); }";
    let local = layout.replace("ret mem", "let x = Owned { n: 1 }; ret mem");
    let file = case.0.join("main.word");
    fs::write(&file, &local).unwrap();
    let denied = agent(&case, &["verify", "main.word"]);
    assert!(!denied.status.success());
    let diagnostic = String::from_utf8(denied.stdout).unwrap();
    assert!(diagnostic.contains("E_EFFECT_DENIED"), "{diagnostic}");
    let permitted = local.replace("-> i64", "-> i64 eff { mem }");
    for (program, trap) in [(layout, false), (&permitted, true), (layout, false)] {
        fs::write(&file, program).unwrap();
        for args in [
            &["verify", "main.word"][..],
            &["build", "main.word", "-o", "out.wasm"],
        ] {
            let out = report(&case, args, trap, true);
            if trap {
                assert!(out.contains(r#""drop Owned", "destroy""#), "{out}");
            }
        }
    }
}

#[test]
fn implicit_drop_reaches_its_helper_only_for_live_types() {
    let source = "struct Owned { n: i64 }
fn destroy() { rt.trap(); }
drop Owned(self) { destroy(); }
fn main() -> i64 { let x = Owned { n: 1 }; ret 0; }";
    verify(&source.replace("let x = Owned { n: 1 };", ""), false);
    verify(&source.replace("destroy();", "rt.trap();"), true);
    let out = verify(source, true);
    assert!(out.contains(r#""drop Owned", "destroy""#), "{out}");
}

#[test]
fn std_alloc_traps_belong_to_the_called_operation() {
    let case = Scratch::new();
    fs::write(
        case.0.join("main.word"),
        "use std_alloc::*;
fn main() -> i64 eff { mem } { let b = box_new(7); ret box_into(b); }",
    )
    .unwrap();
    let safe = report(&case, &["verify", "main.word", "--no-cache"], false, false);
    assert!(safe.contains("raw_mem"), "{safe}");
    let push = verify(
        "use std_alloc::*;
fn main() -> i64 eff { mem } { let b: RawBuf<i64> = rawbuf_new(); rawbuf_push(b, 7); ret 0; }",
        true,
    );
    assert!(
        push.contains("rawbuf_reserve") && !push.contains("tablebuf_swap_remove"),
        "{push}"
    );
}

#[test]
fn workspace_binary_uses_its_own_roots_and_library_keeps_all_declarations() {
    let case = Scratch::new();
    let write = |path: &str, contents: &str| {
        let file = case.0.join(path);
        fs::create_dir_all(file.parent().unwrap()).unwrap();
        fs::write(file, contents).unwrap();
    };
    write("Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    write(
        "crates/app/Word.toml",
        "[package]\nname = \"app\"\nkind = \"bin\"\ndeps = [\"util\"]\n",
    );
    write(
        "crates/util/Word.toml",
        "[package]\nname = \"util\"\nkind = \"lib\"\n",
    );
    write(
        "crates/util/src/lib.word",
        "pub fn fail() { rt.trap(); }\npub fn safe() {}\n",
    );
    for (callee, trap) in [("safe", false), ("fail", true), ("safe", false)] {
        write(
            "crates/app/src/main.word",
            &format!("use util::*;\nfn main() -> i64 {{ {callee}(); ret 0; }}\n"),
        );
        for action in ["verify", "build"] {
            report(&case, &["ws", action, ".", "--crate=app"], trap, true);
        }
    }
    report(&case, &["ws", "verify", ".", "--crate=util"], true, true);
    report(&case, &["ws", "verify", "."], true, true);
}
