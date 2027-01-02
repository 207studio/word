mod support;

use std::fs;
use support::Scratch;

const SINGLE: &[&str] = &["verify", "a/lib.word", "--spec-lock=base/lib.word"];
const WORKSPACE: &[&str] = &["ws", "verify", "a", "--spec-lock=base"];
const MERGE: &[&str] = &["ws", "parallel-merge", "base", "a", "b", "-o", "out"];
const ALLOW: &str = "--allow-contract-weakening";

fn invoke(dir: &Scratch, args: &[&str], exit: i32) -> String {
    let mut command = dir.wordc(args);
    command
        .env_remove("WORD_STD")
        .env("WORD_CACHE_DIR", dir.0.join("cache"));
    if args[0] != "run" {
        command.arg("--format=agent");
    }
    let output = command.output().unwrap();
    assert_eq!(output.status.code(), Some(exit), "{args:?} {output:?}");
    String::from_utf8(output.stdout).unwrap()
}

fn fixtures(base: &str, candidate: &str) -> Scratch {
    let dir = Scratch::new();
    for (name, source) in [("base", base), ("a", candidate), ("b", base)] {
        let root = dir.0.join(name);
        fs::create_dir(&root).unwrap();
        fs::write(
            root.join("Word.toml"),
            "[package]\nname = \"sample\"\nkind = \"lib\"\nentry = \"lib.word\"\n",
        )
        .unwrap();
        fs::write(root.join("lib.word"), source).unwrap();
    }
    dir
}

fn rejected(dir: &Scratch, args: &[&str], reason: &str) -> String {
    let report = invoke(dir, args, 1);
    assert!(
        report.contains("E_SPEC_WEAKENED") && report.contains(reason),
        "{report}"
    );
    assert!(!dir.0.join("out").exists());
    report
}

#[test]
fn struct_invariants_protect_constructors_and_consumers() {
    let plain = "pub struct Span { lo: i64, hi: i64 }";
    let base = format!("{plain} inv lo <= hi");
    let strict = format!("{base} && lo == 3 && hi == 7");
    for (old, new) in [(plain, &base), (base.as_str(), &strict)] {
        let dir = fixtures(old, new);
        for args in [SINGLE, WORKSPACE, MERGE] {
            let report = rejected(&dir, args, "strengthened struct");
            if args == MERGE {
                for field in [
                    "contract_changes",
                    "contract_strengthenings",
                    "contract_breaks",
                ] {
                    assert!(
                        report.contains(&format!(r#""{field}": ["agent_a:sample:Span"]"#)),
                        "{report}"
                    );
                }
            }
        }
        for args in [WORKSPACE, MERGE] {
            invoke(&dir, &[args, &[ALLOW]].concat(), 0);
        }
    }
    let dir = fixtures(&base, plain);
    for args in [SINGLE, WORKSPACE, MERGE] {
        rejected(&dir, args, "removed struct");
    }
    let dir = fixtures(&base, &format!("{plain} inv hi >= lo"));
    for args in [SINGLE, WORKSPACE, MERGE] {
        invoke(&dir, args, 0);
    }
}

#[test]
fn baseline_traps_cannot_disappear_or_become_unreachable() {
    let nz = "fn nz(x: i64) -> i64 { if x == 0 { rt.trap(); } ret 10 / x; }";
    let guard = "fn guard(c: bool) { if c { rt.trap(); } }";
    let caller = "fn stop() { rt.trap(); } fn guard(c: bool) { if c { stop(); } }";
    for (base, candidate) in [
        (nz, nz.replace("rt.trap();", "ret 0;")),
        (guard, guard.replace("if c", "if !c && c")),
        (guard, guard.replace("if c { rt.trap(); }", "")),
        (caller, caller.replace("if c { stop(); }", "")),
        (
            "fn guard(x: i64) { if x <= 0 { rt.trap(); } }",
            "fn guard(x: i64) { if x < 0 { rt.trap(); } }".into(),
        ),
    ] {
        let dir = fixtures(base, &candidate);
        for args in [SINGLE, WORKSPACE, MERGE] {
            rejected(&dir, args, "rt.trap");
        }
    }
    let dir = fixtures(nz, &nz.replace("x == 0", "0 == x"));
    for args in [SINGLE, WORKSPACE, MERGE] {
        invoke(&dir, args, 0);
    }
}

#[test]
fn test_helpers_are_locked_transitively_even_when_shared() {
    let base = "fn expect_eq(a: i64, b: i64) -> i64 { if a != b { ret 1; } ret 0; }
        fn check(a: i64) -> i64 { ret expect_eq(a, 3); }
        fn parse(a: i64) -> i64 ens ret == 3 { ret 3; }
        pub fn value() -> i64 ens ret == 1 { ret 1; }
        fn test_parse() -> i64 { ret check(parse(value())); }
        fn main() -> i64 { ret expect_eq(3, 3); }";
    let dir = fixtures(base, &base.replace("if a != b { ret 1; } ", ""));
    for args in [SINGLE, WORKSPACE] {
        invoke(&dir, args, 0);
        rejected(
            &dir,
            &[args, &["--lock-tests"]].concat(),
            "locked test helper body",
        );
    }
    let allowed = base
        .replace("ret 3;", "ret 1 + 2;")
        .replace("ret == 1 { ret 1;", "ret == 1 { ret 2 - 1;")
        .replace("a != b", "a!=b");
    let dir = fixtures(base, &allowed);
    for args in [SINGLE, WORKSPACE] {
        invoke(&dir, &[args, &["--lock-tests"]].concat(), 0);
    }
}

#[test]
fn test_lock_follows_imported_private_helpers() {
    let entry = "import \"helper.word\"\nfn test_check() -> i64 { ret check(1); }";
    let dir = Scratch::new();
    for (name, body) in [("base", "ret x;"), ("a", "ret 0;")] {
        let root = dir.0.join(name);
        fs::create_dir_all(root.join("src")).unwrap();
        fs::write(
            root.join("Word.toml"),
            "[package]\nname = \"sample\"\nkind = \"lib\"\n",
        )
        .unwrap();
        fs::write(root.join("src/lib.word"), entry).unwrap();
        fs::write(
            root.join("src/helper.word"),
            format!("fn check(x: i64) -> i64 {{ {body} }}"),
        )
        .unwrap();
    }
    let single = ["verify", "a/src/lib.word", "--spec-lock=base/src/lib.word"];
    for args in [single.as_slice(), WORKSPACE] {
        invoke(&dir, args, 0);
        let report = rejected(
            &dir,
            &[args, &["--lock-tests"]].concat(),
            "locked test helper body",
        );
        assert!(report.contains("a/src/helper.word"), "{report}");
    }
}

#[test]
fn inferred_byte_addition_requires_overflow_proof() {
    let dir = Scratch::new();
    let source = "fn next(a: u8) -> i64 { let g = a; let s = g + 1; ret s as i64; }";
    let file = dir.0.join("next.word");
    fs::write(&file, source).unwrap();
    let args = ["verify", "next.word", "--no-cache"];
    let report = invoke(&dir, &args, 1);
    assert!(
        report.contains("E_INT_OVERFLOW") && report.contains("u8"),
        "{report}"
    );
    fs::write(file, source.replace("g + 1", "(g as i64) + 1")).unwrap();
    invoke(&dir, &args, 0);
}

#[test]
fn reconstructed_tuple_preserves_inferred_byte_width() {
    let dir = Scratch::new();
    let source = "fn sum() -> i64 {
    let a: [u8; 2] = [200, 56];
    let x = a[0];
    let y = a[1];
    let (p, q) = (x, y);
    ret (p +% q) as i64;
}
fn main() -> i64 eff { io } { io.println(sum()); ret 0; }";
    fs::write(dir.0.join("tuple.word"), source).unwrap();
    for args in [
        &["run", "tuple.word"][..],
        &["run", "tuple.word", "--interp"],
    ] {
        assert_eq!(invoke(&dir, args, 0), "0\n", "{args:?}");
    }
}

#[test]
fn inferred_bytes_wrap_identically_in_native_and_interpreter() {
    let dir = Scratch::new();
    let source = "struct Byte { value: u8 }
fn identity(a: u8) -> u8 { ret a; }
fn sum(view s: Slice<u8>) -> i64 req s.len == 2 {
    let x = s[0];
    let y = s[1];
    ret (x +% y) as i64;
}
fn main() -> i64 eff { io, mem } {
    let a: [u8; 2] = [200, 56];
    io.println(sum(slice.from_array(a, 0, 2)));
    let x = a[0];
    let y = a[1];
    io.println((x +% y) as i64);
    let b = Byte { value: x };
    let field = b.value;
    let call = identity(y);
    io.println((field +% call) as i64);
    let (first, second) = (a[0], a[1]);
    io.println((first +% second) as i64);
    for byte in a { io.println((byte +% 56) as i64); }
    ret 0;
}";
    fs::write(dir.0.join("bytes.word"), source).unwrap();
    invoke(&dir, &["verify", "bytes.word", "--no-cache"], 0);
    for args in [
        &["run", "bytes.word", "--interp"][..],
        &["run", "bytes.word"],
    ] {
        assert_eq!(invoke(&dir, args, 0), "0\n0\n0\n0\n0\n112\n", "{args:?}");
    }
}
