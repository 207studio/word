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
        assert_eq!(
            self.code,
            Some(code),
            "stdout: {}\nstderr: {}",
            self.out,
            self.err
        );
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
    cmd.args(args)
        .current_dir(cwd)
        .env_remove("WORD_STD")
        .env("WORD_CACHE_DIR", cwd.join("user-cache"));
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
fn closure_inference_identifies_the_imported_parameter_before_any_application() {
    let t = Temp::new("closure_infer");
    t.write(
        "main.word",
        "import \"lib.word\";\nfn main() -> i64 { ret test(); }\n",
    );
    for argument in ["3", "true"] {
        t.write(
            "lib.word",
            &format!(
                "fn test() -> i64 {{\n    let f = |x| x;\n    f({argument});\n    ret 0;\n}}\n"
            ),
        );
        wordc(
            &t.0,
            &["verify", "main.word", "--format=agent", "--no-cache"],
        )
        .assert(1)
        .has(r#""code": "E_CLOSURE_INFER""#)
        .has("lib.word")
        .has(r#""line": 2, "col": 14"#);
    }
}

#[test]
fn closure_return_and_try_keep_the_inner_owner_across_formatting() {
    let t = Temp::new("closure_inner_exit");
    t.write(
        "main.word",
        r#"
enum Option<T> { None, Some(T) }
fn find(x: i64) -> Option<i64> {
    if x == 0 { ret .None; }
    ret .Some(x);
}
fn main() -> i64 eff { io } {
    let mask = 3;
    let f = |x: i64| -> Option<i64> {
        let found = find(x)?;
        ret .Some(found & mask);
    };
    mask = 0;
    match f(0) { .Some(v) => { ret 1; }, .None => { io.println(10); }, }
    match f(6) { .Some(v) => { io.println(v); }, .None => { ret 2; }, }
    io.println(mask);
    ret 0;
}
"#,
    );
    for format in [false, true] {
        if format {
            wordc(&t.0, &["fmt", "main.word"]).assert(0);
            wordc(&t.0, &["fmt", "--check", "main.word"]).assert(0);
        }
        let result = wordc(&t.0, &["run", "main.word", "--interp", "--no-cache"]);
        result.assert(0);
        assert_eq!(result.out.lines().collect::<Vec<_>>(), ["10", "2", "0"]);
    }
}

#[test]
fn callback_dependencies_are_resolved_before_method_and_variant_lookup() {
    let t = Temp::new("closure_dependencies");
    t.write(
        "main.word",
        r#"
enum Answer { Yes, No }
fn chain<T, F: Fn(T) -> bool, G: Fn() -> T>(f: F, g: G) -> bool { ret f(g()); }
fn apply<F: Fn(i64) -> i64>(v: i64, f: F) -> i64 { ret f(v); }
fn run(move: i64, mask: i64, bytes: Slice<u8>) -> i64 {
    let outer = || {
        let inner = || { ret Answer::Yes };
        ret match inner() { .Yes => true, .No => false }
    };
    if !outer() { ret 1; }
    if !chain(|x| x.is_empty(), || bytes) { ret 2; }
    ret apply(move | mask, |x| x);
}
fn main() -> i64 {
    let bytes: [u8; 1] = [0];
    ret run(40, 2, slice.from_array(bytes, 0, 0));
}
"#,
    );
    wordc(&t.0, &["run", "--interp", "main.word", "--no-cache"]).assert(42);
}

#[test]
fn nested_fn_once_drops_the_owner_at_the_uninvoked_callback_exit() {
    let t = Temp::new("closure_drop");
    t.write(
        "main.word",
        r#"
struct Tag { n: i64 }
drop Tag(self) eff { io } { io.println(self.n); }
fn read(view t: Tag) -> i64 { ret t.n; }
fn maybe<G: FnOnce() -> i64 eff { io }>(g: G, run: bool) -> i64 eff { io } {
    if run { ret g(); }
    ret 0;
}
fn relay<F: FnOnce() -> i64 eff { io }>(f: F, run: bool) -> i64 eff { io } {
    let v = maybe(move || f(), run);
    io.println(9);
    ret v;
}
fn main() -> i64 eff { io } {
    let a = Tag { n: 7 };
    let b = Tag { n: 8 };
    let x = relay(move || read(a), false);
    let y = relay(move || read(b), true);
    ret x ^ y;
}
"#,
    );
    let output = wordc(
        &t.0,
        &["run", "--interp", "--leak-check", "main.word", "--no-cache"],
    );
    output.assert(8).has("live_heap_blocks=0");
    assert_eq!(output.out.lines().collect::<Vec<_>>(), ["7", "9", "8", "9"]);
}

#[test]
fn inline_callback_snapshots_before_a_mutating_sibling_argument() {
    let t = Temp::new("closure_order");
    t.write(
        "main.word",
        "fn reset(inout n: i64) -> i64 { n = 0; ret 63; }\n\
         fn apply<F: Fn(i64) -> i64>(f: F, n: i64) -> i64 { ret f(n); }\n\
         fn main() -> i64 { let n = 42; ret apply(|v| v & n, reset(n)); }\n",
    );
    wordc(&t.0, &["run", "--interp", "main.word", "--no-cache"]).assert(42);
}

#[test]
fn imported_callable_template_links_its_private_callback_without_exporting_it() {
    let t = Temp::new("closure_link");
    t.write("Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    t.crate_files(
        "",
        "dep",
        "kind = \"lib\"\nallowed_effects = []\n",
        "pub fn apply<F: Fn(i64) -> i64>(callback: F, n: i64) -> i64 { ret callback(n); }\n",
    );
    t.crate_files(
        "",
        "app",
        "kind = \"bin\"\nentry = \"src/lib.word\"\nallowed_effects = []\n[dependencies]\ndep = { path = \"../dep\" }\n",
        "use dep::apply;\nfn helper(x: i64) -> i64 { ret x ^ 1; }\n\
         fn main() -> i64 { let mask = 63; ret apply(|v| helper(v & mask), 43); }\n",
    );
    wordc(
        &t.0,
        &["ws", "verify", ".", "--target=wasm32", "--no-cache"],
    )
    .assert(0);
    wordc(&t.0, &["ws", "audit", ".", "--target=wasm32"]).assert(0);
    wordc(
        &t.0,
        &[
            "ws",
            "build",
            ".",
            "--target=wasm32",
            "--release",
            "--no-cache",
            "-o",
            "app.wasm",
        ],
    )
    .assert(0);
    let probe = Command::new("node")
        .current_dir(&t.0)
        .args([
            "-e",
            r#"
const moduleBytes = require('fs').readFileSync('app.wasm')
const wasm = new WebAssembly.Module(moduleBytes)
const functions = WebAssembly.Module.exports(wasm).filter(item => item.kind === 'function')
if (functions.length !== 1 || functions[0].name !== 'main') throw Error(JSON.stringify(functions))
if (new WebAssembly.Instance(wasm).exports.main() !== 42n) throw Error('unexpected callback result')
"#,
        ])
        .output()
        .unwrap();
    assert!(probe.status.success(), "{probe:?}");
}

#[test]
fn callback_ranges_apply_to_the_body_and_each_call_even_with_a_warm_cache() {
    let t = Temp::new("closure_ranges");
    let source = |input: &str, value: i64, body: &str| {
        format!(
            "fn apply<F: Fn(i64{input}) -> i64{{1..=100}}>(f: F) -> i64 {{ ret f({value}); }}\n\
         fn main() -> i64 {{ ret apply({body}); }}\n"
        )
    };
    let verify = |text: String| {
        t.write("main.word", &text);
        wordc(&t.0, &["verify", "main.word", "--format=agent"])
    };
    verify(source("{0..100}", 99, "|x| x + 1")).assert(0);
    verify(source("{0..100}", 99, "|x| x + 1")).assert(0);
    for rejected in [
        source("{0..100}", 100, "|x| x + 1"),
        source("{0..100}", 99, "|x| x"),
        source("{0..100}", 99, "|x: i64{1..100}| x + 1"),
        source("", 99, "|x| x + 1"),
    ] {
        let outcome = verify(rejected);
        outcome.assert(1);
        assert!(!outcome.out.contains("E_PARSE"), "{}", outcome.out);
    }
}

#[test]
fn distinguishes_weak_contracts_from_direct_input_counterexamples() {
    let t = Temp::new("causes");
    t.write("callee.word",
        "fn pick() -> i64 ens ret >= 0 { ret 1; }\nfn caller() -> i64 ens ret > 0 { let value = pick(); ret value; }\n");
    t.write(
        "input.word",
        "fn bad(x: i64) -> i64 ens ret >= 0 { ret x; }\n",
    );
    let verify = |file| wordc(&t.0, &["verify", file, "--format=agent", "--no-cache"]);
    verify("callee.word")
        .assert(1)
        .has(r#""cause": "contract_counterexample""#)
        .has(r#""value": 0"#);
    wordc(&t.0, &["verify", "callee.word", "--no-cache"])
        .assert(1)
        .has("contract_counterexample");
    verify("input.word")
        .assert(1)
        .has(r#""cause": "real_counterexample""#)
        .has(r#""x": -"#);
}

#[test]
fn table_capacity_rejects_bad_alignment_and_preserves_data_on_oversize() {
    let t = Temp::new("table");
    let std = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../std/word-std");
    let sdk = std.to_str().unwrap();
    t.write(
        "bad.word",
        "use std_alloc::*;\nfn main() -> i64 eff { mem, raw_mem } {
        let b: TableBuf<i64, i64> = tablebuf_new();
        tablebuf_reset_slots(b, 15);
        ret 0;
    }",
    );
    wordc(&t.0, &["verify", "bad.word", "--std", sdk, "--no-cache"])
        .assert(1)
        .has("E_PRECOND_FAIL");
    t.write(
        "wide.word",
        "use std_alloc::*;
    struct Wide { a: i64, b: i64 }
    fn main() -> i64 eff { mem, raw_mem } {
        let b: TableBuf<i64, Wide> = tablebuf_new();
        if tablebuf_reset_slots(b, 8) == false { ret 1; }
        tablebuf_push(b, 1, 128, 7, Wide { a: 9, b: 12 });
        if tablebuf_reset_slots(b, 16777216) { ret 2; }
        if tablebuf_ctrl(b, 1) != 128 { ret 3; }
        let got = tablebuf_get(b, 0);
        if got.a != 9 || got.b != 12 { ret 4; }
        ret 0;
    }",
    );
    wordc(
        &t.0,
        &[
            "run",
            "wide.word",
            "--interp",
            "--leak-check",
            "--std",
            sdk,
            "--no-cache",
        ],
    )
    .assert(0)
    .has("live_heap_blocks=0");
}

#[test]
fn inspect_std_keeps_private_and_unreferenced_contracts() {
    let t = Temp::new("inspect_std");
    fake_std(&t);
    let main = format!("{MAIN}\nfn unused(x: i64) -> i64 req x >= 0 ens ret == x {{ ret x }}\n");
    t.write("app/main.word", &main);
    let outside = Temp::new("inspect_explicit");
    outside.write("app/main.word", &main);
    let flag = format!("--std={}", t.path("std/word-std"));
    for result in [
        wordc(&t.0, &["inspect", "app/main.word", "--format=agent"]),
        wordc(&outside.0, &["inspect", "app/main.word", &flag]),
        wordc(&outside.0, &["inspect", "app", &flag]),
    ] {
        result
            .assert(0)
            .has("\"name\": \"unused\"")
            .has("\"name\": \"main\"");
        assert_eq!(
            result.out.matches("\"contract_hash\"").count(),
            2,
            "{}",
            result.out
        );
    }
    wordc(&outside.0, &["inspect", "app/main.word", "--std=missing"])
        .assert(2)
        .has("has no Word.toml");
}

#[test]
fn rejected_single_file_merge_preserves_destination() {
    let t = Temp::new("atomic_merge");
    let base =
        "fn answer() -> i64 ens ret == 1 { ret 1 }\nfn main() -> i64 ens ret == 1 { ret 1 }\n";
    t.write("base.word", base);
    t.write("a.word", &base.replacen('1', "2", 2));
    t.write(
        "b.word",
        &base.replace(
            "fn main() -> i64 ens ret == 1 { ret 1 }",
            "fn main() -> i64 ens ret == 1 { ret answer() }",
        ),
    );
    for input in ["a.word", "b.word"] {
        wordc(&t.0, &["verify", input, "--no-cache"]).assert(0);
    }
    let original = "fn main() -> i64 { ret 77 }\n";
    t.write("out.word", original);
    for dest in ["out.word", "new.word"] {
        wordc(
            &t.0,
            &[
                "parallel-merge",
                "base.word",
                "a.word",
                "b.word",
                "-o",
                dest,
                "--format=agent",
            ],
        )
        .assert(1)
        .has("contract_weakened");
        assert_eq!(fs::read_to_string(t.path("out.word")).unwrap(), original);
        assert!(!Path::new(&t.path("new.word")).exists());

        wordc(
            &t.0,
            &[
                "parallel-merge",
                "base.word",
                "a.word",
                "b.word",
                "-o",
                dest,
                "--allow-contract-weakening",
                "--format=agent",
            ],
        )
        .assert(1)
        .has("merge_verify_failed")
        .has(dest);
        assert_eq!(fs::read_to_string(t.path("out.word")).unwrap(), original);
        assert!(!Path::new(&t.path("new.word")).exists());
    }
}

#[test]
fn merge_checks_recursive_imports_against_the_prospective_output() {
    let t = Temp::new("merge_import_identity");
    let original = "fn prior() -> i64 { ret 42; }\n";
    t.write("out.word", original);
    t.write("helper.word", "import \"./out.word\";\n");
    t.write(
        "input.word",
        "import \"helper.word\";\nfn main() -> i64 { ret prior(); }\n",
    );
    let merge = [
        "parallel-merge",
        "input.word",
        "input.word",
        "input.word",
        "-o",
        "out.word",
        "--format=agent",
    ];
    wordc(&t.0, &merge)
        .assert(1)
        .has("merge_verify_failed")
        .has("E_UNKNOWN_FN");
    assert_eq!(fs::read_to_string(t.path("out.word")).unwrap(), original);
    t.write(
        "input.word",
        "import \"helper.word\";\nfn main() -> i64 { ret 43; }\n",
    );
    wordc(&t.0, &merge).assert(0).has("merged_and_proven");
    wordc(&t.0, &["verify", "out.word", "--no-cache"]).assert(0);
}

#[test]
fn verified_single_file_uses_the_linked_c_definition() {
    let t = Temp::new("linked_symbol");
    fake_std(&t);
    t.write("std/word-std/crates/std-util/src/lib.word",
        "pub extern \"C\" fn word_probe(x: i64) -> i64 { ret x ^ 1; }\npub fn useful() -> i64 { ret 41; }\n");
    t.write("main.word",
        "use std_util::useful;\nextern \"C\" { fn word_probe(x: i64) -> i64 eff {ffi}; }\nfn main() -> i64 eff {ffi} { ret word_probe(useful()); }\n");
    let build = [
        "build",
        "main.word",
        "--no-cache",
        "--target=linux-x64",
        "--format=agent",
        "-o",
        "app",
    ];
    wordc(&t.0, &build).assert(0).has("\"hir_fallbacks\": 0");
    assert_eq!(&fs::read(t.path("app")).unwrap()[..4], b"\x7fELF");
    t.write("std/word-std/crates/std-util/src/lib.word",
        "pub extern \"C\" fn word_probe(x: i64) -> bool { ret x == 1; }\npub fn useful() -> i64 { ret 41; }\n");
    wordc(&t.0, &build)
        .assert(2)
        .has("does not match its export");
    for args in [&["verify"][..], &["run", "--interp"]] {
        for cached in [false, true, true] {
            let mut command = args.to_vec();
            command.extend(["main.word", "--target=linux-x64", "--format=agent"]);
            if !cached {
                command.push("--no-cache");
            }
            wordc(&t.0, &command)
                .assert(2)
                .has("does not match its export");
        }
    }
}

#[test]
fn a_call_cycle_visible_only_after_linking_rejects_every_single_file_command() {
    let t = Temp::new("linked_cycle");
    t.write(
        "std/word-std/Word.toml",
        "[workspace]\nmembers = [\"crates/*\"]\n",
    );
    let manifest = "kind = \"lib\"\nallowed_effects = [\"ffi\"]\n";
    t.crate_files(
        "std/word-std/",
        "std-util",
        manifest,
        r#"extern "C" { fn step(n: i64) -> i64 eff {ffi}; }
           pub extern "C" fn next(n: i64) -> i64 eff {ffi} { ret step(n); }
           pub fn start() -> i64 eff {ffi} { ret next(1); }"#,
    );
    t.crate_files(
        "std/word-std/",
        "std-other",
        manifest,
        r#"extern "C" { fn next(n: i64) -> i64 eff {ffi}; }
           pub extern "C" fn step(n: i64) -> i64 eff {ffi} {
               if n == 0 { ret 42; }
               ret next(0);
           }
           pub fn finish() -> i64 { ret 0; }"#,
    );
    t.write(
        "main.word",
        "use std_util::start;
         use std_other::finish;
         fn main() -> i64 eff {ffi} { ret start() ^ finish(); }",
    );
    let mut expected = None;
    for args in [
        &["verify"][..],
        &["run", "--interp"],
        &["build", "--release"],
    ] {
        let mut cmd = args.to_vec();
        cmd.extend(["main.word", "--target=macos-arm64", "--format=agent"]);
        let result = wordc(&t.0, &cmd);
        result
            .assert(1)
            .has("E_RECURSION_NON_TOTAL")
            .has("\"fn\": \"step\"")
            .has("\"fn\": \"next\"");
        let (_, diagnostics) = result.out.split_once("\"diagnostics\": ").unwrap();
        assert_eq!(
            expected.get_or_insert_with(|| diagnostics.to_owned()),
            diagnostics
        );
    }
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
        .has("PROVEN (with trusted assumptions: raw_mem)");
    wordc(&app, &["verify", "main.word", "--format=agent"])
        .assert(0)
        .has(&format!("\"std_root\": \"{}\"", root));

    let elsewhere = Temp::new("elsewhere");
    elsewhere.write("main.word", MAIN);
    wordc(&elsewhere.0, &["verify", "main.word"])
        .assert(2)
        .has("E_DEP_MISSING")
        .has("--std=DIR");
    wordc(
        &elsewhere.0,
        &["verify", "main.word", &format!("--std={}", root)],
    )
    .assert(0);
    wordc_env(&elsewhere.0, &["verify", "main.word"], Some(&root)).assert(0);
    wordc(&elsewhere.0, &["verify", "main.word", "--std=nowhere"])
        .assert(2)
        .has("has no Word.toml");

    t.write("app/plain.word", "fn main() -> i64 {\n  ret 0\n}\n");
    let plain = wordc(&app, &["verify", "plain.word", "--format=agent"]);
    plain.assert(0);
    assert!(!plain.out.contains("std_root"), "{}", plain.out);

    t.write(
        "app/imp.word",
        "import \"plain.word\"\nuse std_util::twice\n",
    );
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
        "fn main() -> i64\n  eff { mem, raw_mem }\n{\n  let p = mem.alloc(8)\n  ret 0\n}\n",
    );
    wordc(&app, &["run", "--interp", "--leak-check", "leak.word"])
        .assert(97)
        .has("live_heap_blocks=1");
    wordc(&app, &["run", "--interp", "leak.word"]).assert(0);

    wordc(&app, &["ir", "main.word", "--no-opt"])
        .assert(0)
        .has("std_raw__roundtrip");
    let optimized = wordc(&app, &["ir", "main.word"]);
    optimized.assert(0).has("intrinsic mem_alloc");
    assert!(!optimized.out.contains("std_raw__roundtrip"));
}

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
#[test]
fn linked_executables_keep_their_abi_without_exporting_unused_dependencies() {
    let t = Temp::new("executable_exports");
    fake_std(&t);
    t.write(
        "std/word-std/crates/std-util/src/lib.word",
        "pub fn twice(x: i64) -> i64 { ret wrapping_add(x, x); }
         pub fn unused_dependency() -> i64 { ret 7; }
         pub extern \"C\" fn explicit_boundary() -> i64 { ret 8; }",
    );
    t.write(
        "app/main.word",
        "use std_util::twice;
         pub fn owner_api() -> i64 { ret 11; }
         fn main() -> i64 { ret twice(21); }",
    );
    let app = t.0.join("app");
    for (name, flags, object) in [
        ("linked", &[][..], false),
        ("system", &["--linker=system"][..], false),
        ("plain.o", &[][..], true),
        ("object", &["--emit=obj"][..], true),
        ("unlinked", &["--linker=none"][..], true),
    ] {
        let mut args = vec![
            "build",
            "main.word",
            "--target=macos-arm64",
            "--release",
            "-o",
            name,
        ];
        args.extend_from_slice(flags);
        wordc(&app, &args).assert(0);
        let artifact = app.join(name);
        let nm = Command::new("nm")
            .arg("-gU")
            .arg(&artifact)
            .output()
            .unwrap();
        assert!(nm.status.success());
        let symbols = String::from_utf8(nm.stdout).unwrap();
        let header = fs::read_to_string(artifact.with_extension("h")).unwrap();
        for listing in [&symbols, &header] {
            assert!(listing.contains("explicit_boundary"), "{name}: {listing}");
            assert_eq!(listing.contains("owner_api"), object, "{name}: {listing}");
            assert_eq!(
                listing.contains("std_util__twice"),
                object,
                "{name}: {listing}"
            );
            assert_eq!(
                listing.contains("unused_dependency"),
                object,
                "{name}: {listing}"
            );
        }
        if !object {
            assert_eq!(Command::new(artifact).status().unwrap().code(), Some(42));
        }
    }
}

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
#[test]
fn host_builds_link_executables_and_ws_run_propagates_the_exit_code() {
    let t = Temp::new("link");
    fake_std(&t);
    t.write("app/main.word", MAIN);
    let app = t.0.join("app");

    wordc(&app, &["run", "main.word"]).assert(42).has("42\n");
    wordc(
        &app,
        &["build", "main.word", "--target=macos-arm64", "-o", "prog"],
    )
    .assert(0);
    let status = Command::new(app.join("prog")).output().unwrap().status;
    assert_eq!(status.code(), Some(42));
    for args in [&["-o", "a.o"][..], &["-o", "raw", "--linker=none"][..]] {
        let mut full = vec!["build", "main.word", "--target=macos-arm64"];
        full.extend_from_slice(args);
        wordc(&app, &full).assert(0);
        assert!(fs::read(app.join(args[1]))
            .unwrap()
            .starts_with(&[0xcf, 0xfa, 0xed, 0xfe]));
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
    let run = wordc(
        &ws,
        &["ws", "run", ".", "--crate=app", &std_flag, "--", "x"],
    );
    run.assert(42);
    assert_eq!(run.out, "42\n");
    wordc(&ws, &["ws", "run", ".", "--crate=std-util", &std_flag])
        .assert(2)
        .has("E_UNKNOWN_CRATE");

    wordc(
        &ws,
        &[
            "ws",
            "build",
            ".",
            "--target=macos-arm64",
            "--linker=system",
            &std_flag,
        ],
    )
    .assert(0);
    let exe = ws.join("target/debug/macos-arm64/app.macos.arm64");
    assert_eq!(Command::new(exe).output().unwrap().status.code(), Some(42));
}

#[test]
fn unused_interface_sibling_is_checked_without_linking_its_extern() {
    let t = Temp::new("sibling");
    t.write("Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    t.crate_files(
        "",
        "dep",
        "kind = \"lib\"\n",
        "pub iface Tag { fn tag(view self) -> i64; fn other(view self) -> i64 eff { ffi }; }
         pub fn helper(x: i64) -> i64 { ret x; }",
    );
    let source = r#"use dep::{Tag, helper}
extern "C" fn unused_call(x: i64) -> i64 eff { ffi };
pub struct Item { n: i64 }
impl Tag for Item {
    fn tag(view self) -> i64 { ret self.n }
    fn other(view self) -> i64 eff { ffi } { ret unused_call(helper(self.n)) }
}
fn main() -> i64 { let x = Item { n: 7 } ret x.tag() }
"#;
    t.crate_files(
        "",
        "app",
        "kind = \"bin\"\nentry = \"src/lib.word\"\nallowed_effects = [\"ffi\"]\n[dependencies]\ndep = { path = \"../dep\" }\n",
        source,
    );
    let link = [
        "ws",
        "build",
        ".",
        "--target=linux-x64",
        "--linker=system",
        "--no-cache",
        "--format=agent",
        "-o",
        "app.elf",
    ];
    wordc(&t.0, &link).assert(0).has("\"dce_removed_fns\": 2");
    wordc(
        &t.0,
        &[
            "ws",
            "build",
            ".",
            "--target=wasm32",
            "--no-cache",
            "-o",
            "app.wasm",
        ],
    )
    .assert(0);
    let wasm = fs::read(t.0.join("app.wasm")).unwrap();
    let contains = |s: &[u8]| wasm.windows(s.len()).any(|part| part == s);
    assert!(contains(b"__m_tag"));
    assert!(!contains(b"__m_other") && !contains(b"unused_call") && !contains(b"dep__helper"));
    t.write(
        "crates/app/src/lib.word",
        &source
            .replace("x.tag()", "x.other()")
            .replace("main() -> i64 {", "main() -> i64 eff { ffi } {"),
    );
    if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        wordc(&t.0, &link)
            .assert(4)
            .has("E_LINK")
            .has("unused_call");
    } else {
        wordc(&t.0, &link).assert(2).has("E_LINKER");
    }
}

#[test]
fn linker_requests_that_cannot_be_honoured_fail_closed() {
    let t = Temp::new("linker");
    t.write("m.word", "fn main() -> i64 {\n  ret 0\n}\n");
    wordc(
        &t.0,
        &["build", "m.word", "--target=wasm32", "--linker=system"],
    )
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
    wordc(
        &t.0,
        &["build", "x.word", "--target=linux-arm64", "--linker=system"],
    )
    .assert(2)
    .has("E_LINKER")
    .has("--emit=obj");
}

#[test]
fn callback_effects_respect_the_seal_at_the_call_boundary() {
    let t = Temp::new("sealed_callback");
    fake_std(&t);
    let prelude = "use std_raw::roundtrip;
        fn invoke<F: Fn(i64) -> i64 eff { mem }>(f: F) -> i64 eff { mem } { ret f(42); }";
    for (body, status, message) in [
        ("roundtrip(x)", 0, "PROVEN"),
        ("unsealed(x)", 1, "E_CLOSURE_EFFECT"),
    ] {
        let local = ROUNDTRIP.replace("roundtrip", "unsealed");
        t.write(
            "callback.word",
            &format!("{prelude}\n{local}\nfn main() -> i64 eff {{ mem, raw_mem }} {{ ret invoke(|x| {body}); }}"),
        );
        wordc(
            &t.0,
            &[
                "verify",
                "callback.word",
                "--std=std/word-std",
                "--no-cache",
            ],
        )
        .assert(status)
        .has(message);
    }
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

    wordc(&ws, &["ws", "verify", "."])
        .assert(0)
        .has("std_root: ");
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

    t.write(
        "Word.toml",
        &format!("{}trusted_seals = [\"raw\"]\n", workspace),
    );
    wordc(&t.0, &["ws", "verify", "."]).assert(0);
    t.write(
        "crates/raw/src/lib.word",
        "pub fn peek(p: i64) -> i64\n  req p >= 0\n  eff { raw_mem }\n{\n  ret mem.take::<i64>(p, 0)\n}\n",
    );
    wordc(&t.0, &["ws", "verify", "."])
        .assert(1)
        .has("E_SEAL_PURE");

    let t = Temp::new("opaque");
    t.write("Word.toml", workspace);
    t.crate_files(
        "",
        "owner",
        lib,
        "pub opaque struct C {\n  n: i64,\n}\ninv n >= 0\n",
    );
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
    expect_code(
        &t,
        &["verify", "m.word", "--no-cache"],
        1,
        "E_THREAD_BORROW",
    );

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
        wordc(
            &t.0,
            &[
                "ws",
                "verify",
                ".",
                &format!("--target={}", target),
                "--format=agent",
            ],
        )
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

#[test]
fn imported_range_changes_invalidate_cached_write_proofs() {
    let t = Temp::new("range_cache");
    t.write("Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    let limits = |range: &str| {
        t.crate_files(
            "",
            "limits",
            "kind = \"lib\"\n",
            &format!(
                "pub type Digit = i64{{{range}}}\npub fn keep(x: Digit) -> Digit {{ ret x }}\n"
            ),
        );
    };
    t.crate_files(
        "",
        "app",
        "kind = \"lib\"\ndeps = [\"limits\"]\n",
        "use limits::{Digit, keep}\npub fn check() -> i64 { let i: Digit = keep(0); i = 9; ret i }\n",
    );
    let verify = || {
        wordc(
            &t.0,
            &[
                "ws",
                "verify",
                ".",
                "--jobs=1",
                "--target=linux-x64",
                "--format=agent",
            ],
        )
    };
    limits("0..=9");
    verify().assert(0).has("\"cache_hits\": 0");
    limits("0 ..= 9");
    verify().assert(0).has("\"cache_hits\": 2");
    limits("0..9");
    verify().assert(1).has("E_RANGE_WRITE");
    verify().assert(1).has("E_RANGE_WRITE");
}

const PURE_MAIN: &str = "fn main() -> i64 {\n  ret 0\n}\n";

fn assert_trust(t: &Temp, source: &str, names: &[&str]) {
    t.write("t.word", source);
    let list = names
        .iter()
        .map(|n| format!("\"{n}\""))
        .collect::<Vec<_>>()
        .join(", ");
    let verdict = if names.is_empty() {
        "PROVEN OK".to_string()
    } else {
        format!("PROVEN (with trusted assumptions: {})", names.join(", "))
    };
    let build_verdict = if names.is_empty() {
        "PROVEN".to_string()
    } else {
        verdict.clone()
    };
    let verify = ["verify", "t.word", "--no-cache"];
    let build = [
        "build",
        "t.word",
        "--target=linux-x64",
        "--emit=obj",
        "-o",
        "t.o",
        "--no-cache",
    ];
    for (args, status, banner) in [
        (&verify[..], "proven", format!("{verdict} | fns=")),
        (
            &build[..],
            "built",
            format!("| {build_verdict} | bounds_eliminated="),
        ),
    ] {
        let human = wordc(&t.0, args);
        human.assert(0).has(&banner);
        assert!(
            !human.out.contains("tests needed") && !human.out.contains("0 tests"),
            "{}",
            human.out
        );
        assert_eq!(
            human.out.contains("PROVEN OK"),
            banner.contains("PROVEN OK"),
            "{}",
            human.out
        );
        let mut agent = args.to_vec();
        agent.push("--format=agent");
        wordc(&t.0, &agent)
            .assert(0)
            .has(&format!("\"status\": \"{status}\""))
            .has(&format!("\"trust_assumptions\": [{list}]}}"));
    }
}

#[test]
fn proof_banners_name_exactly_what_the_proof_trusts() {
    let t = Temp::new("trust");
    assert_trust(&t, PURE_MAIN, &[]);
    assert_trust(
        &t,
        "fn count(n: i64) -> i64 req n >= 0 dec n { if n == 0 { ret 0; } ret count(n - 1); }
         fn main() -> i64 { ret count(12); }",
        &["stack_bound"],
    );
    assert_trust(
        &t,
        "fn left(n: i64) -> i64 req n >= 0 dec n { if n == 0 { ret 0; } ret right(n - 1); }
         fn right(n: i64) -> i64 req n >= 0 dec n { if n == 0 { ret 0; } ret left(n - 1); }
         fn main() -> i64 { ret left(12); }",
        &["stack_bound"],
    );
    assert_trust(&t, &format!("{ROUNDTRIP}\n{PURE_MAIN}"), &["raw_mem"]);
    assert_trust(&t, "fn main() -> i64 {\n  rt.trap()\n}\n", &["rt.trap"]);
    assert_trust(
        &t,
        &format!("fn spin()\n  eff {{ diverge }}\n{{\n  while true {{\n  }}\n}}\n\n{PURE_MAIN}"),
        &["diverge"],
    );
    assert_trust(
        &t,
        "extern \"C\" {\n    fn abs(x: i32) -> i32 eff {ffi};\n}\n\nfn main() -> i64\n  eff { ffi }\n{\n  let r = abs(1)\n  ret 0\n}\n",
        &["ffi"],
    );
    let modular = format!("fn id<T>(x: T) -> T {{\n  ret x\n}}\n\n{PURE_MAIN}");
    assert_trust(&t, &modular, &[]);
    let generic = format!("struct Unused<T> {{\n  v: T\n}}\n\n{PURE_MAIN}");
    assert_trust(&t, &generic, &["unverified_generic"]);
    wordc(&t.0, &["verify", "t.word", "--no-cache"])
        .assert(0)
        .has("warning[W_UNVERIFIED_GENERIC]");
    wordc(&t.0, &["verify", "t.word", "--format=agent", "--no-cache"])
        .assert(0)
        .has("\"code\": \"W_UNVERIFIED_GENERIC\"");
}

#[test]
fn verifying_a_std_file_checks_the_same_linked_tuples_as_build_and_run() {
    let t = Temp::new("linked_tuples");
    fake_std(&t);
    t.write(
        "app/main.word",
        "use std_util::twice
         enum Update { Put(i64, i64), Clear }
         struct Point { x: i64, y: i64 }
         struct State { point: Point }
         fn set(inout p: Point, own change: Update) {
             match change {
                 Update::Put(x, y) => { p.x = x; p.y = y; }
                 Update::Clear => { p.x = 0; p.y = 0; }
             }
         }
         fn values() -> (i64, i64, i64) { ret (twice(21), 7, 9); }
         fn main() -> i64 {
             let state = State { point: Point { x: 0, y: 0 } };
             let (n, x, y) = values();
             set(state.point, Update::Put(x, y));
             if state.point.x != 7 || state.point.y != 9 { ret 1; }
             ret n;
         }",
    );
    let app = t.0.join("app");
    wordc(&app, &["verify", "main.word", "--target=wasm32"]).assert(0);
    wordc(
        &app,
        &[
            "build",
            "main.word",
            "--target=wasm32",
            "--release",
            "--format=agent",
            "-o",
            "out.wasm",
        ],
    )
    .assert(0)
    .has("\"fresh_queries\": 0")
    .has("\"hir_fallbacks\": 0");
    wordc(&app, &["run", "--interp", "main.word", "--no-cache"]).assert(42);
}

#[test]
fn std_linked_code_counts_towards_single_file_trust_assumptions() {
    let t = Temp::new("trust_std");
    fake_std(&t);
    t.write("app/main.word", MAIN);
    let app = t.0.join("app");

    wordc(&app, &["verify", "main.word"])
        .assert(0)
        .has("PROVEN (with trusted assumptions: raw_mem) | fns=");
    wordc(&app, &["verify", "main.word", "--format=agent"])
        .assert(0)
        .has("\"trust_assumptions\": [\"raw_mem\"]}");
}

fn trust_workspace(t: &Temp, dir: &str, source: &str, effects: &str) {
    t.write(
        &format!("{dir}/Word.toml"),
        "[workspace]\nmembers = [\"crates/*\"]\n",
    );
    t.write(
        &format!("{dir}/crates/app/Word.toml"),
        &format!("[package]\nname = \"app\"\nkind = \"bin\"\ntargets = [\"linux-x64\"]\nallowed_effects = [{effects}]\n"),
    );
    t.write(&format!("{dir}/crates/app/src/main.word"), source);
}

#[test]
fn workspace_verify_build_and_merge_report_trust_assumptions() {
    let t = Temp::new("trust_ws");
    let raw = format!(
        "{ROUNDTRIP}\nfn main() -> i64\n  eff {{ mem, raw_mem }}\n{{\n  ret roundtrip(0)\n}}\n"
    );
    trust_workspace(&t, "pure", PURE_MAIN, "");
    trust_workspace(&t, "raw", &raw, "\"mem\", \"raw_mem\"");

    for (dir, list, verified, built, merged) in [
        (
            "pure",
            "",
            "WS PROVEN OK [linux-x64]",
            "(PROVEN):",
            "WS PARALLEL MERGE PROVEN (",
        ),
        (
            "raw",
            "\"raw_mem\"",
            "WS PROVEN (with trusted assumptions: raw_mem) [linux-x64]",
            "(PROVEN with trusted assumptions: raw_mem):",
            "WS PARALLEL MERGE PROVEN (with trusted assumptions: raw_mem) (",
        ),
    ] {
        let field = format!("\"trust_assumptions\": [{list}]}}");
        let out = format!("{dir}_merged");
        let verify = ["ws", "verify", dir, "--target=linux-x64", "--no-cache"];
        let build = ["ws", "build", dir, "--target=linux-x64", "--no-cache"];
        let merge = ["ws", "parallel-merge", dir, dir, dir, "-o", &out];
        for (args, status, banner) in [
            (&verify[..], "proven", verified),
            (&build[..], "built", built),
            (&merge[..], "merged_and_proven", merged),
        ] {
            let human = wordc(&t.0, args);
            human.assert(0).has(banner);
            assert!(!human.out.contains("tests needed"), "{}", human.out);
            assert_eq!(
                human.out.contains("PROVEN OK"),
                banner.contains("PROVEN OK"),
                "{}",
                human.out
            );
            let mut agent = args.to_vec();
            agent.push("--format=agent");
            wordc(&t.0, &agent)
                .assert(0)
                .has(&format!("\"status\": \"{status}\""))
                .has(&field);
        }
    }
}

#[test]
fn single_file_merge_reports_trust_only_when_it_proves_the_result() {
    let t = Temp::new("trust_merge");
    t.write("m.word", &format!("{ROUNDTRIP}\n{PURE_MAIN}"));
    let merge = [
        "parallel-merge",
        "m.word",
        "m.word",
        "m.word",
        "-o",
        "out.word",
    ];

    wordc(&t.0, &merge)
        .assert(0)
        .has("| PROVEN (with trusted assumptions: raw_mem)");
    wordc(&t.0, &[&merge[..], &["--format=agent"]].concat())
        .assert(0)
        .has("\"status\": \"merged_and_proven\"")
        .has("\"trust_assumptions\": [\"raw_mem\"]}");
    let check = wordc(
        &t.0,
        &[
            "parallel-check",
            "m.word",
            "m.word",
            "m.word",
            "--format=agent",
        ],
    );
    check
        .assert(0)
        .has("\"merged_verified\": false")
        .has("\"user_trust_assumptions\": [\"raw_mem\"]")
        .has("\"trust_assumptions\": [\"raw_mem\"]");
}

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
#[test]
fn run_banner_names_trust_assumptions() {
    let t = Temp::new("trust_run");
    fake_std(&t);
    t.write("app/main.word", MAIN);
    t.write("app/plain.word", PURE_MAIN);
    let app = t.0.join("app");

    wordc(&app, &["run", "main.word"])
        .assert(42)
        .has("verified+compiled (with trusted assumptions: raw_mem) [macos-arm64]");
    wordc(&app, &["run", "plain.word"])
        .assert(0)
        .has("verified+compiled [macos-arm64]");
}
