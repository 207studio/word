use std::fs;
use std::io::Write;
use std::os::unix::fs::{symlink, PermissionsExt};
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

struct Sandbox(PathBuf);

impl Sandbox {
    fn new() -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let dir = std::env::temp_dir().join(format!(
            "word_cli_gate_{}_{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::SeqCst)
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create sandbox");
        Self(dir)
    }

    fn write(&self, rel: &str, content: &str) {
        let path = self.0.join(rel);
        fs::create_dir_all(path.parent().expect("parent")).expect("create parent");
        fs::write(path, content).expect("write");
    }

    fn read(&self, rel: &str) -> String {
        fs::read_to_string(self.0.join(rel)).unwrap_or_default()
    }

    fn command(&self, args: &[&str]) -> Command {
        let mut command = Command::new(env!("CARGO_BIN_EXE_wordc"));
        command
            .args(args)
            .current_dir(&self.0)
            .env("WORD_CACHE_DIR", self.0.join("user-cache"))
            .env_remove("WORD_STD");
        command
    }

    fn run(&self, args: &[&str]) -> Output {
        self.command(args)
            .stdin(Stdio::null())
            .output()
            .expect("run wordc")
    }

    fn piped(&self, args: &[&str], input: &str) -> Output {
        let mut child = self
            .command(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn wordc");
        child
            .stdin
            .take()
            .expect("stdin")
            .write_all(input.as_bytes())
            .expect("feed stdin");
        child.wait_with_output().expect("wait")
    }

    fn workspace(&self, root: &str, crates: &[(&str, &str, &str)]) {
        self.write(
            &format!("{}/Word.toml", root),
            "[workspace]\nmembers = [\"crates/*\"]\n",
        );
        for (name, manifest, source) in crates {
            let dir = format!("{}/crates/{}", root, name);
            self.write(
                &format!("{}/Word.toml", dir),
                &format!(
                    "[package]\nname = \"{}\"\nentry = \"src/lib.word\"\n{}",
                    name, manifest
                ),
            );
            self.write(&format!("{}/src/lib.word", dir), source);
        }
    }
}

impl Drop for Sandbox {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn text(output: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
}

fn expect(output: &Output, code: i32, needle: &str) {
    let text = text(output);
    assert_eq!(output.status.code(), Some(code), "{}", text);
    assert!(text.contains(needle), "missing `{}` in: {}", needle, text);
}

fn contains_cache(dir: &Path) -> bool {
    fs::read_dir(dir)
        .expect("read dir")
        .flatten()
        .any(|e| e.file_name() == ".wordcache" || (e.path().is_dir() && contains_cache(&e.path())))
}

const MAIN: &str = "fn f(x: i64) -> i64 ens ret == x { ret x; }\nfn main() -> i64 { ret f(0); }\n";

#[test]
fn no_cache_neither_creates_nor_reads_a_cache() {
    let sandbox = Sandbox::new();
    sandbox.write("f.word", MAIN);
    sandbox.workspace("ws", &[("app", "kind = \"bin\"\n", MAIN)]);
    let mut commands: Vec<Vec<&str>> = vec![
        vec!["verify", "f.word", "--no-cache"],
        vec!["build", "f.word", "-o", "f.bin", "--no-cache"],
        vec!["ws", "verify", "ws", "--no-cache"],
        vec![
            "ws",
            "build",
            "ws",
            "--crate=app",
            "-o",
            "ws.bin",
            "--no-cache",
        ],
    ];
    if cfg!(any(
        all(target_os = "macos", target_arch = "aarch64"),
        all(target_os = "linux", target_arch = "x86_64")
    )) {
        commands.push(vec!["run", "f.word", "--no-cache"]);
        commands.push(vec!["ws", "run", "ws", "--crate=app", "--no-cache"]);
    }
    for args in commands {
        expect(&sandbox.run(&args), 0, "");
        assert!(!contains_cache(&sandbox.0), "{:?} wrote a cache", args);
        assert!(
            !sandbox.0.join("user-cache").exists(),
            "{args:?} wrote a user cache"
        );
    }
    expect(&sandbox.run(&["verify", "f.word"]), 0, "cached=0");
    expect(&sandbox.run(&["verify", "f.word"]), 0, "cached=2");
    expect(
        &sandbox.run(&["verify", "f.word", "--no-cache"]),
        0,
        "cached=0",
    );
}

#[test]
fn stdin_source_is_read_once_and_verified() {
    let sandbox = Sandbox::new();
    let args = ["verify", "/dev/stdin", "--no-cache"];
    expect(&sandbox.piped(&args, "][ not word\n"), 2, "E_PARSE");
    expect(&sandbox.piped(&args, MAIN), 0, "fns=2");
    let false_ens = MAIN.replace("ens ret == x {", "ens ret == x + 1 {");
    expect(&sandbox.piped(&args, &false_ens), 1, "E_POSTCOND_FAIL");
    sandbox.write("bad.word", &false_ens);
    let redirected = sandbox
        .command(&args)
        .stdin(fs::File::open(sandbox.0.join("bad.word")).expect("open"))
        .output()
        .expect("run wordc");
    expect(&redirected, 1, "E_POSTCOND_FAIL");
}

#[test]
fn imported_alias_refinement_is_bound_where_it_is_defined() {
    let sandbox = Sandbox::new();
    sandbox.write(
        "lib.word",
        "const LIMIT: i64 = 10\ntype Small = i64{v < LIMIT}\n",
    );
    sandbox.write(
        "capture.word",
        "import \"lib.word\"\nfn f(LIMIT: i64, x: Small) -> i64 ens ret < 10 { ret x; }\nfn main() -> i64 { ret f(1000, 500); }\n",
    );
    expect(
        &sandbox.run(&["verify", "capture.word", "--no-cache"]),
        1,
        "E_PRECOND_FAIL",
    );
    sandbox.write(
        "shadow.word",
        "import \"lib.word\"\nfn f(LIMIT: i64, x: Small) -> i64 { ret x; }\nfn main() -> i64 { ret f(1000, 5); }\n",
    );
    expect(
        &sandbox.run(&["verify", "shadow.word", "--no-cache"]),
        0,
        "PROVEN OK",
    );
}

#[test]
fn imported_consts_reach_local_alias_refinements() {
    let sandbox = Sandbox::new();
    sandbox.write("leaf.word", "const LIMIT: i64 = 10\n");
    sandbox.write("mid.word", "import \"leaf.word\"\n");
    let program = |argument: &str| {
        format!("import \"mid.word\"\ntype Small = i64{{v < LIMIT}}\nfn g(x: Small) -> i64 ens ret < 10 {{ ret x; }}\nfn main() -> i64 {{ ret g({}); }}\n", argument)
    };
    sandbox.write("ok.word", &program("5"));
    expect(
        &sandbox.run(&["verify", "ok.word", "--no-cache"]),
        0,
        "PROVEN OK",
    );
    sandbox.write("over.word", &program("500"));
    expect(
        &sandbox.run(&["verify", "over.word", "--no-cache"]),
        1,
        "E_PRECOND_FAIL",
    );
}

#[test]
fn audit_keeps_effects_when_the_target_omits_a_contract_definition() {
    let sandbox = Sandbox::new();
    let manifest = "kind = \"lib\"\ntargets = [\"macos-arm64\"]\nallowed_effects = []\n[target.macos-arm64]\nentry = \"src/platform.word\"\n";
    let source = "pub fn status() -> i64 ens ret == CODE { ret CODE; }\n";
    sandbox.workspace(
        "ws",
        &[
            ("native", manifest, source),
            ("common", "kind = \"lib\"\nallowed_effects = []\n",
             "pub fn apply<F: Fn(i64) -> i64>(f: F) -> i64 { ret f(0); }\npub fn zero() -> i64 { ret apply(|x| x); }\n"),
        ],
    );
    sandbox.write(
        "ws/crates/native/src/platform.word",
        "pub const CODE: i64 = 7;\n",
    );
    let audit = |target| sandbox.run(&["ws", "audit", "ws", target]);
    expect(&audit("--target=macos-arm64"), 0, "CLEAN");
    expect(&audit("--target=wasm32"), 0, "native");
    sandbox.write(
        "ws/crates/native/src/lib.word",
        &format!("{source}pub fn notify() eff {{io}} {{io.println(7);}}\n"),
    );
    expect(&audit("--target=wasm32"), 3, "io");
    sandbox.write(
        "ws/crates/native/src/lib.word",
        &source.replace("== CODE", "== OTHER"),
    );
    expect(&audit("--target=macos-arm64"), 2, "OTHER");
}

#[test]
fn audit_follows_each_crates_own_dispatch() {
    let sandbox = Sandbox::new();
    sandbox.workspace(
        "ws",
        &[
            ("core", "kind = \"lib\"\n", "pub struct Tok { v: i64 }\n"),
            (
                "ext",
                "kind = \"lib\"\ndeps = [\"core\"]\n",
                "use core::Tok\nimpl Tok { pub fn size(view self) -> i64 eff { io } { io.println(\"x\"); ret 42; } }\n",
            ),
            (
                "lib",
                "kind = \"lib\"\ndeps = [\"core\"]\nallowed_effects = []\n",
                "use core::Tok\nfn size(view t: Tok) -> i64 ens ret == 1 { ret 1; }\npub fn go(view t: Tok) -> i64 ens ret == 1 { ret t.size(); }\n",
            ),
        ],
    );
    expect(
        &sandbox.run(&["ws", "audit", "ws", "--format=agent"]),
        0,
        "audit_ok",
    );
}

#[test]
fn audit_covers_uninstantiated_generic_drops() {
    let denied = "kind = \"lib\"\ndeps = [\"lib\"]\nallowed_effects = []\n";
    let io_drop = "pub struct G<T> { v: T }\ndrop G<T>(self) eff { io } { io.println(\"d\"); }\n";
    let cases = [
        ("struct S<T> { v: T }\ndrop S<T>(self) eff { io } { io.println(\"d\"); }\n", "pub fn q() -> i64 { ret 1; }\n"),
        ("use lib::G;\nfn f<T>(own t: T) -> i64 { let g: G<T> = G { v: t }; ret 1; }\n", io_drop),
        ("use lib::G;\nfn f<T>(own t: T) -> i64 { let g: G<T> = G { v: t }; ret 1; }\npub fn h() -> i64 { let g: G<i64> = G { v: 1 }; ret 1; }\n", io_drop),
    ];
    for (app, lib) in cases {
        let sandbox = Sandbox::new();
        sandbox.workspace(
            "ws",
            &[("app", denied, app), ("lib", "kind = \"lib\"\n", lib)],
        );
        expect(
            &sandbox.run(&["ws", "audit", "ws", "--format=agent"]),
            3,
            "E_CAP_BUDGET_EXCEEDED",
        );
    }
}

#[test]
fn a_closed_stdout_pipe_never_panics() {
    let sandbox = Sandbox::new();
    let mut big: String = (0..3000)
        .map(|i| format!("fn f{}(x: i64) -> i64 {{ ret x; }}\n", i))
        .collect();
    big.push_str("fn main() -> i64 { ret 0; }\n");
    sandbox.write("big.word", &big);
    sandbox.write("small.word", MAIN);
    for file in ["small.word", "big.word"] {
        let mut child = sandbox
            .command(&["inspect", file, "--format=agent"])
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn");
        drop(child.stdout.take());
        let output = child.wait_with_output().expect("wait");
        assert!(
            !matches!(output.status.code(), Some(101 | 134)),
            "{:?}",
            output.status
        );
        assert!(!text(&output).contains("panicked"), "{}", text(&output));
    }
}

#[test]
fn fmt_fails_on_missing_or_unreadable_paths() {
    let sandbox = Sandbox::new();
    sandbox.write("locked/a.word", MAIN);
    for args in [&["fmt", "--check", "nope.word"][..], &["fmt", "nope.word"]] {
        expect(&sandbox.run(args), 2, "nope.word");
    }
    let locked = sandbox.0.join("locked");
    fs::set_permissions(&locked, fs::Permissions::from_mode(0o000)).expect("chmod");
    let readable = fs::read_dir(&locked).is_ok();
    let outputs = [
        sandbox.run(&["fmt", "--check", "locked"]),
        sandbox.run(&["fmt", "."]),
    ];
    fs::set_permissions(&locked, fs::Permissions::from_mode(0o755)).expect("chmod");
    if !readable {
        outputs.iter().for_each(|o| expect(o, 2, "locked"));
    }
}

#[test]
fn fmt_does_not_follow_symlinks() {
    let sandbox = Sandbox::new();
    let ugly = "fn   h( )->i64{ret 1;}\n";
    for rel in ["outside/v.word", "outside/w.word", "proj/ok.word"] {
        sandbox.write(rel, ugly);
    }
    symlink("../outside", sandbox.0.join("proj/dir")).expect("symlink");
    symlink("../outside/w.word", sandbox.0.join("proj/w.word")).expect("symlink");
    symlink(".", sandbox.0.join("proj/a")).expect("symlink");
    symlink(".", sandbox.0.join("proj/b")).expect("symlink");
    let start = Instant::now();
    expect(&sandbox.run(&["fmt", "proj"]), 0, "");
    assert!(start.elapsed() < Duration::from_secs(30));
    assert_eq!(sandbox.read("outside/v.word"), ugly);
    assert_eq!(sandbox.read("outside/w.word"), ugly);
    assert_ne!(sandbox.read("proj/ok.word"), ugly);
    expect(&sandbox.run(&["fmt", "--check", "proj"]), 0, "");
}

fn two_crates(sandbox: &Sandbox, root: &str, with_second: bool) {
    let lib = ("x", "kind = \"lib\"\n", "pub fn a() -> i64 { ret 1; }\n");
    let other = ("y", "kind = \"lib\"\n", "pub fn b() -> i64 { ret 2; }\n");
    let crates: &[_] = if with_second { &[lib, other] } else { &[lib] };
    sandbox.workspace(root, crates);
}

#[test]
fn ws_merge_output_matches_the_merge_result() {
    let sandbox = Sandbox::new();
    two_crates(&sandbox, "inpl", true);
    two_crates(&sandbox, "without", false);
    two_crates(&sandbox, "stale", true);
    let refused = sandbox.run(&[
        "ws",
        "parallel-merge",
        "inpl",
        "without",
        "inpl",
        "--allow-contract-weakening",
        "-o",
        "stale",
    ]);
    expect(&refused, 4, "not part of the merge result");
    assert!(sandbox.0.join("stale/crates/y/src/lib.word").exists());
    let merged = sandbox.run(&[
        "ws",
        "parallel-merge",
        "inpl",
        "without",
        "inpl",
        "--allow-contract-weakening",
        "-o",
        "inpl",
    ]);
    expect(&merged, 0, "crates_verified=1");
    assert!(!sandbox.0.join("inpl/crates/y").exists());
    assert!(sandbox.0.join("inpl/crates/x/src/lib.word").exists());
}

fn merge(base: &str, a: &str, b: &str) -> (Output, String) {
    let sandbox = Sandbox::new();
    sandbox.write("base.word", base);
    sandbox.write("a.word", a);
    sandbox.write("b.word", b);
    let output = sandbox.run(&[
        "parallel-merge",
        "base.word",
        "a.word",
        "b.word",
        "--allow-contract-weakening",
        "-o",
        "out.word",
    ]);
    let merged = sandbox.read("out.word");
    (output, merged)
}

fn merged(base: &str, a: &str, b: &str) -> String {
    let (output, merged) = merge(base, a, b);
    expect(&output, 0, "merged_proven=true");
    merged
}

fn conflicts(base: &str, a: &str, b: &str) {
    let (output, merged) = merge(base, a, b);
    expect(&output, 1, "E_MERGE_CONFLICT");
    assert!(merged.is_empty(), "{}", merged);
}

#[test]
fn merge_keeps_edits_next_to_contextual_keyword_identifiers() {
    let base = "struct Bounds { impl: i64, drop: i64 }\n\nopaque struct Q { b: Bounds }\n    inv b.impl < 100\n    inv b.drop < 3\n\nfn h(x: i64) -> i64 {\n    ret 1;\n}\n";
    let a = base
        .replace("impl < 100", "impl < 50")
        .replace("drop < 3", "drop < 4");
    let b = base.replace("ret 1;", "ret 5;");
    let out = merged(base, &a, &b);
    for needle in ["inv b.impl < 50", "inv b.drop < 4", "ret 5;"] {
        assert!(out.contains(needle), "{}", out);
    }
}

#[test]
fn merge_rejects_bare_keywords_before_writing_output() {
    for src in [
        "const drop: i64 = 2;\nconst OK: bool = drop < 3;\n",
        "opaque struct Q { impl: i64 }\n    inv impl < 100\n",
    ] {
        let (out, result) = merge(src, src, src);
        expect(&out, 2, "E_PARSE");
        assert!(result.is_empty());
    }
}

const METHODS: &str = "struct P { x: i64 }\n\nimpl P {\n    fn alpha(view self) -> i64 { ret 1; }\n    fn beta(view self) -> i64 { ret 2; }\n}\n";

#[test]
fn merge_treats_impl_methods_as_units() {
    let without = |name: &str| {
        METHODS
            .lines()
            .filter(|l| !l.contains(name))
            .map(|l| format!("{}\n", l))
            .collect::<String>()
    };
    let out = merged(METHODS, &without("alpha"), &without("beta"));
    assert!(
        !out.contains("fn alpha") && !out.contains("fn beta"),
        "{}",
        out
    );
    let edited = without("alpha").replace("ret 2;", "ret 3;");
    conflicts(METHODS, &without("beta"), &edited);
    let add = |name: &str| {
        METHODS.replace(
            "ret 2; }\n",
            &format!(
                "ret 2; }}\n    fn {}(view self) -> i64 {{ ret 9; }}\n",
                name
            ),
        )
    };
    let out = merged(METHODS, &add("gamma"), &add("delta"));
    for needle in ["fn alpha", "fn beta", "fn gamma", "fn delta"] {
        assert_eq!(out.matches(needle).count(), 1, "{}", out);
    }
    conflicts(
        METHODS,
        &add("gamma"),
        &add("gamma").replace("ret 9;", "ret 8;"),
    );
    let fresh = "struct P { x: i64 }\n";
    let out = merged(
        fresh,
        &format!(
            "{}\nimpl P {{ fn a(view self) -> i64 {{ ret 1; }} }}\n",
            fresh
        ),
        &format!(
            "{}\nimpl P {{ fn b(view self) -> i64 {{ ret 2; }} }}\n",
            fresh
        ),
    );
    assert!(out.contains("fn a(") && out.contains("fn b("), "{}", out);
}

#[test]
fn merge_carries_comments_with_their_declarations() {
    let base = "// SAFETY: original\nfn g(x: i64) -> i64 {\n    ret 1;\n}\n";
    conflicts(
        base,
        &base.replace("original", "from a"),
        &base.replace("original", "from b"),
    );
    let out = merged(
        base,
        &base.replace("original", "rewritten"),
        &base.replace("ret 1;", "ret 2;"),
    );
    assert!(
        out.contains("rewritten") && out.contains("ret 2;") && !out.contains("original"),
        "{}",
        out
    );
    let added = format!(
        "{}\n// SAFETY: caller holds the lock\nfn k() -> i64 {{\n    ret 3;\n}}\n// end of file\n",
        base
    );
    let out = merged(base, &added, &base.replace("ret 1;", "ret 2;"));
    for needle in ["caller holds the lock\nfn k()", "ret 2;", "// end of file"] {
        assert!(out.contains(needle), "{}", out);
    }
}

#[test]
fn merge_keys_extern_declarations_by_symbol() {
    let base = "fn z() -> i64 { ret 0; }\n";
    let block = |body: &str| format!("extern \"C\" {{\n    {}\n}}\n\n{}", body, base);
    let abs = "fn abs(x: i64) -> i64 eff { io };";
    let put = "fn putchar(c: i64) -> i64 eff { io };";
    let out = merged(base, &block(abs), &block(put));
    assert!(
        out.contains("fn abs") && out.contains("fn putchar"),
        "{}",
        out
    );
    let both = block(&format!("{}\n    {}", abs, put));
    let out = merged(
        &both,
        &block(put),
        &both.replace("fn z() -> i64 { ret 0; }", "fn z() -> i64 { ret 4; }"),
    );
    assert!(
        !out.contains("fn abs") && out.contains("fn putchar") && out.contains("ret 4;"),
        "{}",
        out
    );
    conflicts(
        &both,
        &block(put),
        &both.replace("abs(x: i64)", "abs(y: i64)"),
    );
}
