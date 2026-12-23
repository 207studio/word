use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

struct Temp(PathBuf);

impl Temp {
    fn new(label: &str) -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let dir = std::env::temp_dir().join(format!(
            "word_cli_p3_{}_{}_{}",
            label,
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        Temp(fs::canonicalize(dir).unwrap())
    }

    fn write(&self, rel: &str, text: &str) {
        let path = self.0.join(rel);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, text).unwrap();
    }

    fn crate_files(&self, prefix: &str, name: &str, manifest: &str, source: &str) {
        self.write(
            &format!("{}crates/{}/Word.toml", prefix, name),
            &format!("[package]\nname = \"{}\"\n{}", name, manifest),
        );
        self.write(&format!("{}crates/{}/src/lib.word", prefix, name), source);
    }

    fn path(&self, rel: &str) -> String {
        self.0.join(rel).to_string_lossy().into_owned()
    }
}

impl Drop for Temp {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

struct Run {
    code: Option<i32>,
    out: String,
    err: String,
}

impl Run {
    fn assert(&self, code: i32) -> &Self {
        assert_eq!(self.code, Some(code), "stdout: {}\nstderr: {}", self.out, self.err);
        self
    }

    fn has(&self, needle: &str) -> &Self {
        assert!(
            self.out.contains(needle) || self.err.contains(needle),
            "missing `{}`\nstdout: {}\nstderr: {}",
            needle,
            self.out,
            self.err
        );
        self
    }
}

fn wordc_env(cwd: &Path, args: &[&str], std_env: Option<&str>) -> Run {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_wordc"));
    cmd.args(args).current_dir(cwd).env_remove("WORD_STD");
    if let Some(v) = std_env {
        cmd.env("WORD_STD", v);
    }
    let out = cmd.output().expect("run wordc");
    Run {
        code: out.status.code(),
        out: String::from_utf8_lossy(&out.stdout).into_owned(),
        err: String::from_utf8_lossy(&out.stderr).into_owned(),
    }
}

fn wordc(cwd: &Path, args: &[&str]) -> Run {
    wordc_env(cwd, args, None)
}

const ROUNDTRIP: &str = "pub fn roundtrip(x: i64) -> i64\n  eff { mem, raw_mem }\n{\n  let p = mem.alloc(8)\n  mem.put::<i64>(p, 0, x)\n  let v = mem.take::<i64>(p, 0)\n  mem.free(p, 8)\n  ret v\n}\n";

const MAIN: &str = "use std_util::twice\nuse std_raw::roundtrip\n\nfn main() -> i64\n  eff { mem, io }\n{\n  let a = twice(21)\n  let b = roundtrip(a)\n  io.println(b)\n  ret a\n}\n";

fn fake_std(t: &Temp) {
    t.write(
        "std/word-std/Word.toml",
        "[workspace]\nmembers = [\"crates/*\"]\ntrusted_seals = [\"std-raw\"]\n",
    );
    t.crate_files(
        "std/word-std/",
        "std-util",
        "kind = \"lib\"\nallowed_effects = []\n",
        "pub fn twice(x: i64) -> i64\n  req x >= 0 && x <= 100\n  ens ret == x + x\n{\n  ret x + x\n}\n",
    );
    t.crate_files(
        "std/word-std/",
        "std-raw",
        "kind = \"lib\"\nallowed_effects = [\"mem\", \"raw_mem\"]\nsealed_effects = [\"raw_mem\"]\n",
        ROUNDTRIP,
    );
}

#[test]
fn single_file_std_use_is_found_by_walk_up_and_names_the_std_root() {
    let t = Temp::new("single");
    fake_std(&t);
    t.write("app/main.word", MAIN);
    let app = t.0.join("app");
    let root = t.path("std/word-std");

    wordc(&app, &["verify", "main.word"])
        .assert(0)
        .has(&format!("std_root: {}", root))
        .has("PROVEN OK");
    wordc(&app, &["verify", "main.word", "--format=agent"])
        .assert(0)
        .has(&format!("\"std_root\": \"{}\"", root));

    let elsewhere = Temp::new("elsewhere");
    elsewhere.write("main.word", MAIN);
    wordc(&elsewhere.0, &["verify", "main.word"])
        .assert(2)
        .has("E_DEP_MISSING")
        .has("--std=DIR");
    wordc(&elsewhere.0, &["verify", "main.word", &format!("--std={}", root)]).assert(0);
    wordc_env(&elsewhere.0, &["verify", "main.word"], Some(&root)).assert(0);
    wordc(&elsewhere.0, &["verify", "main.word", "--std=nowhere"])
        .assert(2)
        .has("has no Word.toml");

    t.write("app/plain.word", "fn main() -> i64 {\n  ret 0\n}\n");
    let plain = wordc(&app, &["verify", "plain.word", "--format=agent"]);
    plain.assert(0);
    assert!(!plain.out.contains("std_root"), "{}", plain.out);

    t.write("app/imp.word", "import \"plain.word\"\nuse std_util::twice\n");
    wordc(&app, &["verify", "imp.word"]).assert(2).has("import");
}

#[test]
fn interpreter_runs_std_programs_with_step_and_leak_limits() {
    let t = Temp::new("interp");
    fake_std(&t);
    t.write("app/main.word", MAIN);
    let app = t.0.join("app");

    let run = wordc(&app, &["run", "--interp", "--leak-check", "main.word"]);
    run.assert(42).has("live_heap_blocks=0");
    assert_eq!(run.out, "42\n");
    wordc(&app, &["run", "--interp", "--steps=3", "main.word"])
        .assert(4)
        .has("E_INTERP")
        .has("step budget");
    wordc(&app, &["run", "--steps=3", "main.word"])
        .assert(2)
        .has("require `--interp`");

    t.write(
        "app/leak.word",
        "fn main() -> i64\n  eff { mem }\n{\n  let p = mem.alloc(8)\n  ret 0\n}\n",
    );
    wordc(&app, &["run", "--interp", "--leak-check", "leak.word"])
        .assert(97)
        .has("live_heap_blocks=1");
    wordc(&app, &["run", "--interp", "leak.word"]).assert(0);

    wordc(&app, &["ir", "main.word"])
        .assert(0)
        .has("std_raw__roundtrip");
}

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
#[test]
fn host_builds_link_executables_and_ws_run_propagates_the_exit_code() {
    let t = Temp::new("link");
    fake_std(&t);
    t.write("app/main.word", MAIN);
    let app = t.0.join("app");

    wordc(&app, &["run", "main.word"]).assert(42).has("42\n");
    wordc(&app, &["build", "main.word", "--target=macos-arm64", "-o", "prog"]).assert(0);
    let status = Command::new(app.join("prog")).output().unwrap().status;
    assert_eq!(status.code(), Some(42));
    for args in [&["-o", "a.o"][..], &["-o", "raw", "--linker=none"][..]] {
        let mut full = vec!["build", "main.word", "--target=macos-arm64"];
        full.extend_from_slice(args);
        wordc(&app, &full).assert(0);
        assert!(fs::read(app.join(args[1])).unwrap().starts_with(&[0xcf, 0xfa, 0xed, 0xfe]));
        assert!(Command::new(app.join(args[1])).status().is_err());
    }

    t.write("ws/Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    t.write(
        "ws/crates/app/Word.toml",
        "[package]\nname = \"app\"\nkind = \"bin\"\nallowed_effects = [\"mem\", \"io\"]\n[dependencies]\nstd-raw = {}\nstd-util = {}\n",
    );
    t.write("ws/crates/app/src/main.word", MAIN);
    let std_flag = format!("--std={}", t.path("std/word-std"));
    let ws = t.0.join("ws");
    let run = wordc(&ws, &["ws", "run", ".", "--crate=app", &std_flag, "--", "x"]);
    run.assert(42);
    assert_eq!(run.out, "42\n");
    wordc(&ws, &["ws", "run", ".", "--crate=std-util", &std_flag])
        .assert(2)
        .has("E_UNKNOWN_CRATE");

    wordc(&ws, &["ws", "build", ".", "--target=macos-arm64", "--linker=system", &std_flag])
        .assert(0);
    let exe = ws.join("target/debug/macos-arm64/app.macos.arm64");
    assert_eq!(Command::new(exe).output().unwrap().status.code(), Some(42));
}

#[test]
fn linker_requests_that_cannot_be_honoured_fail_closed() {
    let t = Temp::new("linker");
    t.write("m.word", "fn main() -> i64 {\n  ret 0\n}\n");
    wordc(&t.0, &["build", "m.word", "--target=wasm32", "--linker=system"])
        .assert(2)
        .has("E_LINKER");
    wordc(&t.0, &["build", "m.word", "--linker=gold"])
        .assert(2)
        .has("E_CLI_USAGE");
    wordc(&t.0, &["build", "m.word", "--linker=system", "--emit=obj"])
        .assert(2)
        .has("E_CLI_USAGE");
    t.write(
        "x.word",
        "extern \"C\" {\n    fn abs(x: i32) -> i32 eff {ffi};\n}\n\nfn main() -> i64\n  eff { ffi }\n{\n  let r = abs(1)\n  ret 0\n}\n",
    );
    wordc(&t.0, &["build", "x.word", "--target=linux-x64", "--linker=system"])
        .assert(2)
        .has("E_LINKER")
        .has("--emit=obj");
}

#[test]
fn audit_reports_sealed_effects_and_raw_mem_crates() {
    let t = Temp::new("audit");
    fake_std(&t);
    t.write("ws/Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    t.crate_files(
        "ws/",
        "app",
        "kind = \"lib\"\nallowed_effects = [\"mem\"]\n[dependencies]\nstd-raw = {}\n",
        "use std_raw::roundtrip\n\npub fn f() -> i64\n  eff { mem }\n{\n  ret roundtrip(1)\n}\n",
    );
    let ws = t.0.join("ws");
    let root = t.path("std/word-std");

    wordc(&ws, &["ws", "verify", "."]).assert(0).has("std_root: ");
    wordc(&ws, &["ws", "audit", "."])
        .assert(0)
        .has(&format!("std_root: {}", root))
        .has("raw_mem crates: std-raw")
        .has("sealed=[raw_mem]");
    wordc(&ws, &["ws", "audit", ".", "--format=agent"])
        .assert(0)
        .has(&format!("\"std_root\": \"{}\"", root))
        .has("\"raw_mem_crates\": [\"std-raw\"]")
        .has("\"sealed\": [\"raw_mem\"]");
}

fn expect_code(t: &Temp, args: &[&str], exit: i32, code: &str) {
    wordc(&t.0, args).assert(exit).has(&format!("[{}]", code));
    let mut agent = args.to_vec();
    agent.push("--format=agent");
    wordc(&t.0, &agent)
        .assert(exit)
        .has(&format!("\"code\": \"{}\"", code));
}

#[test]
fn seal_opaque_and_invariant_errors_render_in_both_formats() {
    let workspace = "[workspace]\nmembers = [\"crates/*\"]\n";
    let lib = "kind = \"lib\"\n";

    let t = Temp::new("untrusted");
    t.write("Word.toml", workspace);
    t.crate_files(
        "",
        "raw",
        "kind = \"lib\"\nallowed_effects = [\"mem\", \"raw_mem\"]\nsealed_effects = [\"raw_mem\"]\n",
        ROUNDTRIP,
    );
    expect_code(&t, &["ws", "verify", "."], 2, "E_SEAL_UNTRUSTED");

    t.write("Word.toml", &format!("{}trusted_seals = [\"raw\"]\n", workspace));
    wordc(&t.0, &["ws", "verify", "."]).assert(0);
    t.write(
        "crates/raw/src/lib.word",
        "pub fn peek(p: i64) -> i64\n  req p >= 0\n  eff { raw_mem }\n{\n  ret mem.take::<i64>(p, 0)\n}\n",
    );
    wordc(&t.0, &["ws", "verify", "."]).assert(1).has("E_SEAL_PURE");

    let t = Temp::new("opaque");
    t.write("Word.toml", workspace);
    t.crate_files("", "owner", lib, "pub opaque struct C {\n  n: i64,\n}\ninv n >= 0\n");
    t.crate_files(
        "",
        "user",
        "kind = \"lib\"\n[dependencies]\nowner = {}\n",
        "use owner::C\n\npub fn forge() -> i64 {\n  let c = C { n: 1 }\n  ret c.n\n}\n",
    );
    expect_code(&t, &["ws", "verify", "."], 2, "E_OPAQUE");

    let t = Temp::new("thread");
    t.write(
        "m.word",
        "fn w(own s: Slice<u8>) -> i64 {\n  ret 0\n}\n\nfn main() -> i64\n  eff { thread, mem }\n{\n  let t = thread.spawn(w, \"abc\")\n  ret thread.join(t)\n}\n",
    );
    expect_code(&t, &["verify", "m.word", "--no-cache"], 1, "E_THREAD_BORROW");

    let t = Temp::new("inv");
    t.write(
        "m.word",
        "opaque struct C {\n  n: i64,\n}\ninv n >= 0\n\nfn main() -> i64 {\n  let c = C { n: -1 }\n  ret 0\n}\n",
    );
    expect_code(&t, &["verify", "m.word", "--no-cache"], 1, "E_TYPE_INV");
}

#[test]
fn proofs_and_sources_are_isolated_per_target() {
    let t = Temp::new("targets");
    t.write("Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    t.crate_files(
        "",
        "multi",
        "kind = \"lib\"\n[target.linux-x64]\nentry = \"src/linux.word\"\n[target.macos-arm64]\nentry = \"src/mac.word\"\n",
        "pub fn answer() -> i64\n  ens ret == 1\n{\n  ret pick()\n}\n",
    );
    let pick = |v: u8| format!("fn pick() -> i64\n  ens ret == {v}\n{{\n  ret {v}\n}}\n");
    t.write("crates/multi/src/linux.word", &pick(1));
    t.write("crates/multi/src/mac.word", &pick(2));

    let verify = |target: &str| {
        wordc(&t.0, &["ws", "verify", ".", &format!("--target={}", target), "--format=agent"])
    };
    verify("linux-x64").assert(0);
    verify("linux-x64").assert(0).has("\"cache_hits\": 2");
    verify("macos-arm64").assert(1).has("E_POSTCOND");
    wordc(&t.0, &["ws", "build", ".", "--target=macos-arm64"])
        .assert(1)
        .has("E_POSTCOND");

    t.write("crates/multi/src/linux.word", &pick(3));
    verify("linux-x64").assert(1).has("E_POSTCOND");
}
