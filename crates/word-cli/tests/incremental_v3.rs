use std::fs;
use std::path::PathBuf;
use std::process::{Command, Output, Stdio};
use std::time::{Duration, Instant};

const GRAPH: &str = "fn a() -> i64 ens ret > 0 { ret 1; }
fn b() -> i64 ens ret > 0 { ret a(); }
fn c() -> i64 { ret 7; }";
const PROGRAM: &str = "fn a() -> i64 ens ret > 0 { ret 1; }
fn b() -> i64 ens ret > 0 { ret a(); }
fn c() -> i64 { ret 7; }
fn main() -> i64 { ret b(); }";
const BUILD: &[&str] = &[
    "build",
    "app.word",
    "--target=wasm32",
    "--release",
    "-o",
    "out.wasm",
];
const VERIFY: &[&str] = &["verify", "app.word"];
const PROOF: &str = "WORD_PROOF_3";
const LOWER: &str = "WORD_LOWER_3";
const OPT: &str = "WORD_OPT_3";

struct Case(PathBuf);

impl Case {
    fn new(name: &str) -> Self {
        let dir = std::env::temp_dir().join(format!("word_v3_{}_{name}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        Self(dir)
    }

    fn write(&self, name: &str, source: &str) {
        let path = self.0.join(name);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, source).unwrap();
    }

    fn command(&self, args: &[&str]) -> Command {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_wordc"));
        cmd.current_dir(&self.0)
            .env_remove("WORD_STD")
            .env("WORD_CACHE_DIR", self.0.join("cache"))
            .args(args)
            .arg("--format=agent");
        cmd
    }

    fn run(&self, args: &[&str], flags: &[&str], status: i32) -> String {
        checked(self.command(args).args(flags).output().unwrap(), status)
    }

    fn build(&self, args: &[&str], flags: &[&str]) -> (String, Vec<u8>) {
        let json = self.run(args, flags, 0);
        let bytes = fs::read(self.0.join("out.wasm")).unwrap();
        assert!(bytes.starts_with(b"\0asm"));
        assert!(json.contains(&word_hash::sha256_hex(&bytes)), "{json}");
        (json, bytes)
    }

    fn records(&self, domain: &str) -> Vec<PathBuf> {
        let files = fs::read_dir(self.0.join("cache").join(domain))
            .unwrap()
            .map(|entry| entry.unwrap().path())
            .filter(|path| path.extension().is_some_and(|ext| ext == "v3"))
            .collect::<Vec<_>>();
        assert!(!files.is_empty(), "{domain}");
        files
    }
}

impl Drop for Case {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn checked(output: Output, status: i32) -> String {
    assert_eq!(output.status.code(), Some(status), "{output:?}");
    String::from_utf8(output.stdout).unwrap()
}

fn count(json: &str, name: &str) -> usize {
    let (_, raw) = json
        .split_once(&format!("\"{name}\": "))
        .unwrap_or_else(|| panic!("missing {name}: {json}"));
    raw.split(|c: char| !c.is_ascii_digit())
        .next()
        .unwrap()
        .parse()
        .unwrap()
}

fn semantic(json: &str) -> String {
    let mut value = json.to_owned();
    for key in [
        "parse_us",
        "verify_us",
        "codegen_us",
        "total_us",
        "jobs",
        "cache_hits",
        "linked_cache_hits",
        "fresh_queries",
        "lower_runs",
        "lower_hits",
        "opt_runs",
        "opt_hits",
    ] {
        let prefix = format!("\"{key}\": ");
        let mut offset = 0;
        while let Some(pos) = value[offset..].find(&prefix) {
            offset += pos + prefix.len();
            let len = value[offset..]
                .bytes()
                .take_while(u8::is_ascii_digit)
                .count();
            assert!(len > 0);
            value.replace_range(offset..offset + len, "0");
            offset += 1;
        }
    }
    value
}

fn equivalent_builds(case: &Case, args: &[&str]) -> Vec<u8> {
    let (cold, bytes) = case.build(args, &["--jobs=1"]);
    assert!(count(&cold, "fresh_queries") > 0, "{cold}");
    assert!(
        count(&cold, "lower_runs") > 0 && count(&cold, "opt_runs") > 0,
        "{cold}"
    );
    assert!(cold.contains("\"trust_assumptions\""), "{cold}");
    let (warm, cached) = case.build(args, &["--jobs", "2"]);
    assert_eq!(bytes, cached);
    assert_eq!(semantic(&cold), semantic(&warm));
    for key in ["fresh_queries", "lower_runs", "opt_runs"] {
        assert_eq!(count(&warm, key), 0, "{warm}");
    }
    for key in ["cache_hits", "lower_hits", "opt_hits"] {
        assert!(count(&warm, key) > 0, "{warm}");
    }
    for jobs in ["--jobs=1", "--jobs=2"] {
        let (forced, rebuilt) = case.build(args, &[jobs, "--no-cache"]);
        assert_eq!(bytes, rebuilt);
        assert_eq!(semantic(&cold), semantic(&forced));
        for key in ["cache_hits", "lower_hits", "opt_hits"] {
            assert_eq!(count(&forced, key), 0, "{forced}");
        }
    }
    bytes
}

#[test]
fn failed_checks_keep_successful_units_in_individual_and_batch_records() {
    for n in [2, 40] {
        let case = Case::new(&format!("partial-{n}"));
        let unchanged: String = (0..n)
            .map(|i| format!("fn keep{i}() -> i64 ens ret == {i} {{ ret {i}; }}\n"))
            .collect();
        let app = |result| format!("{unchanged}fn main() -> i64 ens ret == 1 {{ ret {result}; }}");
        case.write("app.word", &app(0));
        for jobs in ["--jobs=1", "--jobs=2"] {
            let failed = case.run(VERIFY, &[jobs], 1);
            assert!(failed.contains("E_POSTCOND_FAIL"), "{failed}");
        }
        case.write("app.word", &app(1));
        let fixed = case.run(VERIFY, &[], 0);
        assert_eq!(count(&fixed, "cache_hits"), n, "{fixed}");
        assert!(count(&fixed, "fresh_queries") > 0, "{fixed}");
        assert_eq!(
            semantic(&fixed),
            semantic(&case.run(VERIFY, &["--no-cache"], 0))
        );
    }
}

#[test]
fn stable_summary_invalidates_only_the_leaf_and_contract_invalidates_its_reader() {
    let case = Case::new("graph");
    let edit = GRAPH.replace("ret 1;", "ret 2;");
    let contract = edit.replacen("ret > 0", "ret >= 1", 1);
    for (source, expected) in [
        (GRAPH, 0),
        (edit.as_str(), 2),
        (contract.as_str(), 1),
        (GRAPH, 3),
    ] {
        case.write("app.word", source);
        let changed = case.run(VERIFY, &["--jobs=1"], 0);
        assert_eq!(count(&changed, "cache_hits"), expected, "{changed}");
        assert_eq!(count(&changed, "proven_obligations"), 2);
        let warm = case.run(VERIFY, &["--jobs=2"], 0);
        assert_eq!(count(&warm, "cache_hits"), 3);
        assert_eq!(count(&warm, "fresh_queries"), 0);
        for jobs in ["--jobs=1", "--jobs=2"] {
            let forced = case.run(VERIFY, &[jobs, "--no-cache"], 0);
            assert_eq!(semantic(&changed), semantic(&forced));
            assert_eq!(semantic(&warm), semantic(&forced));
        }
    }
}

#[test]
fn changed_ghost_body_invalidates_transitive_postcondition() {
    let case = Case::new("ghost");
    let source = "ghost fn base() -> i64 { ret 1; }
ghost fn read() -> i64 { ret base(); }
fn main() -> i64 ens ret == read() { ret 1; }";
    case.write("app.word", source);
    let cold = case.run(VERIFY, &[], 0);
    assert_eq!(count(&cold, "cache_hits"), 0);
    let warm = case.run(VERIFY, &[], 0);
    assert_eq!(count(&warm, "cache_hits"), 3);
    case.write("app.word", &source.replacen("ret 1;", "ret 2;", 1));
    let rejected = case.run(VERIFY, &[], 1);
    assert!(rejected.contains("E_POSTCOND_FAIL"), "{rejected}");
    assert_eq!(
        semantic(&rejected),
        semantic(&case.run(VERIFY, &["--no-cache"], 1))
    );
    case.write("app.word", source);
    assert_eq!(count(&case.run(VERIFY, &[], 0), "cache_hits"), 3);
}

#[test]
fn binary_diagnostics_and_proof_gate_survive_rescheduling() {
    let case = Case::new("gate");
    case.write("app.word", PROGRAM);
    let bytes = equivalent_builds(&case, BUILD);
    case.write("app.word", &PROGRAM.replace("ret 1;", "ret 0;"));
    fs::remove_file(case.0.join("out.wasm")).unwrap();
    let reject = case.run(BUILD, &["--jobs=2"], 1);
    assert!(reject.contains("E_POSTCOND"), "{reject}");
    assert_eq!(
        semantic(&reject),
        semantic(&case.run(BUILD, &["--jobs=1", "--no-cache"], 1))
    );
    assert!(!case.0.join("out.wasm").exists());
    case.write(
        "app.word",
        &format!(
            "{}\n{}",
            PROGRAM.replace("ret 1;", "ret 0;"),
            "fn unknown(x: f64) -> f64 req 0.0 <= x && x <= 10.0 ens ret >= 0.0 { ret x * x - 2.0 * x + 1.0 }"
        ),
    );
    let serial = case.run(BUILD, &["--jobs=1"], 1);
    assert!(
        serial.contains("E_PROOF_UNKNOWN") && serial.contains("E_POSTCOND"),
        "{serial}"
    );
    for flags in [&["--jobs=2"][..], &["--jobs=2", "--no-cache"]] {
        assert_eq!(semantic(&serial), semantic(&case.run(BUILD, flags, 1)));
    }
    assert!(!case.0.join("out.wasm").exists());
    case.write("app.word", PROGRAM);
    assert_eq!(bytes, case.build(BUILD, &["--jobs=2"]).1);
}

#[test]
fn corrupt_records_are_misses_even_with_stale_success_markers() {
    let case = Case::new("damage");
    case.write("app.word", PROGRAM);
    let (original, bytes) = case.build(BUILD, &["--jobs=1"]);
    for (domain, metric) in [
        (PROOF, "cache_hits"),
        (LOWER, "lower_runs"),
        (OPT, "opt_runs"),
    ] {
        let paths = case.records(domain);
        let path = &paths[0];
        let key = path.file_stem().unwrap().to_str().unwrap();
        case.write(".wordcache/proofs.db", key);
        case.write(&format!(".wordcache/crates/root/{key}.ok"), "ok");
        let good = fs::read(path).unwrap();
        let mut foreign = good.clone();
        let mut header = b"WORD-CACHE\x03".to_vec();
        header.push(u8::try_from(domain.len()).unwrap());
        header.extend_from_slice(domain.as_bytes());
        header.extend_from_slice(key.as_bytes());
        let id = &good.strip_prefix(header.as_slice()).unwrap()[..env!("WORD_BUILD_ID").len()];
        assert_eq!(id, env!("WORD_BUILD_ID").as_bytes());
        let offset = header.len();
        foreign[offset] = if foreign[offset] == b'a' { b'b' } else { b'a' };
        let (data, checksum) = foreign.split_at_mut(good.len() - 32);
        checksum.copy_from_slice(&word_hash::sha256_bytes(data));
        let mut bad = good.clone();
        *bad.last_mut().unwrap() ^= 1;
        for damage in [good[..good.len() / 2].to_vec(), foreign, bad] {
            fs::write(path, &damage).unwrap();
            assert_eq!(case.build(BUILD, &["--no-cache", "--jobs=2"]).1, bytes);
            assert_eq!(fs::read(path).unwrap(), damage);
            let (repaired, rebuilt) = case.build(BUILD, &["--jobs=2"]);
            assert_eq!(rebuilt, bytes);
            assert_eq!(semantic(&repaired), semantic(&original));
            if domain == PROOF {
                assert_eq!(
                    count(&repaired, metric) + 1,
                    count(&original, "functions"),
                    "{repaired}"
                );
            } else {
                assert!(count(&repaired, metric) > 0, "{repaired}");
            }
            assert_eq!(fs::read(path).unwrap(), good);
            let (warm, rebuilt) = case.build(BUILD, &["--jobs=1"]);
            assert_eq!(rebuilt, bytes);
            assert_eq!(
                count(&warm, "fresh_queries")
                    + count(&warm, "lower_runs")
                    + count(&warm, "opt_runs"),
                0
            );
        }
    }
}

#[test]
fn workspace_linked_and_crate_results_match_under_pressure() {
    let case = Case::new("workspace");
    case.write("Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    for name in ["one", "two", "three", "app"] {
        let (kind, source) = if name == "app" {
            (
                "kind = \"bin\"\ndeps = [\"one\", \"two\", \"three\"]",
                "use one::answer\nfn main() -> i64 { ret answer() }",
            )
        } else {
            (
                "kind = \"lib\"",
                "pub fn answer() -> i64 ens ret > 0 { ret 7 }",
            )
        };
        case.write(
            &format!("crates/{name}/Word.toml"),
            &format!("[package]\nname = \"{name}\"\nentry = \"entry.word\"\n{kind}\n"),
        );
        case.write(&format!("crates/{name}/entry.word"), source);
    }
    let args = [
        "ws",
        "build",
        ".",
        "--crate=app",
        "--release",
        "--target=wasm32",
        "-o",
        "out.wasm",
    ];
    let bypassed = checked(
        case.command(&args)
            .args(["--jobs=2", "--no-cache"])
            .env("TMPDIR", case.0.join("missing"))
            .output()
            .unwrap(),
        0,
    );
    assert!(!case.0.join("cache").exists());
    equivalent_builds(&case, &args);
    let pressured = checked(
        case.command(&args)
            .arg("--jobs=8")
            .env("WORD_MEMORY_BUDGET_MB", "1")
            .output()
            .unwrap(),
        0,
    );
    assert_eq!(semantic(&bypassed), semantic(&pressured));
    assert_eq!(count(&bypassed, "linked_cache_hits"), 0);
    assert_eq!(
        count(&pressured, "linked_cache_hits"),
        count(&pressured, "linked_functions")
    );
    let verify = ["ws", "verify", ".", "--target=wasm32"];
    let warm = case.run(&verify, &["--jobs=2"], 0);
    assert_eq!(count(&warm, "fresh_queries"), 0);
    assert_eq!(
        semantic(&warm),
        semantic(&case.run(&verify, &["--no-cache", "--jobs=1"], 0))
    );
    for name in ["two", "three"] {
        case.write(
            &format!("crates/{name}/entry.word"),
            "pub fn answer() -> i64 ens ret > 0 { ret 0 }",
        );
    }
    let serial = case.run(&verify, &["--jobs=1"], 1);
    assert_eq!(
        semantic(&serial),
        semantic(&case.run(&verify, &["--jobs=2"], 1))
    );
}

#[test]
fn forced_unknown_cannot_publish_a_success() {
    let case = Case::new("unknown");
    case.write(
        "app.word",
        "fn step(n: i64) -> i64 req n >= 0 {\n let i = 0\n while i < n { i = i + 1 }\n ret i\n}",
    );
    case.write("replay", "");
    let force = |jobs| {
        checked(
            case.command(VERIFY)
                .args(["--no-cache", jobs])
                .env("WORD_LOOP_REPLAY", case.0.join("replay"))
                .env("WORD_LOOP_FORCE_UNKNOWN", "1")
                .output()
                .unwrap(),
            1,
        )
    };
    let rejection = force("--jobs=1");
    assert!(rejection.contains("E_PROOF_UNKNOWN"), "{rejection}");
    assert_eq!(semantic(&rejection), semantic(&force("--jobs=2")));
    assert!(!case.0.join("cache").exists());
    let cold = case.run(VERIFY, &[], 0);
    assert_eq!(count(&cold, "cache_hits"), 0);
    assert_eq!(count(&case.run(VERIFY, &[], 0), "cache_hits"), 1);
    assert_eq!(semantic(&rejection), semantic(&force("--jobs=2")));
}

#[test]
fn cancellation_and_concurrent_writers_leave_reusable_records() {
    let case = Case::new("writers");
    let mut source = PROGRAM.to_owned();
    for i in 0..256 {
        source.push_str(&format!(
            "\npub fn extra{i}() -> i64 ens ret >= 0 {{ ret {i} }}"
        ));
    }
    case.write("app.word", &source);
    let mut cancelled = case
        .command(BUILD)
        .arg("--jobs=2")
        .stdout(Stdio::null())
        .spawn()
        .unwrap();
    let start = Instant::now();
    while !case.0.join("cache").join(PROOF).is_dir() {
        assert!(cancelled.try_wait().unwrap().is_none());
        if start.elapsed() > Duration::from_secs(30) {
            cancelled.kill().unwrap();
            cancelled.wait().unwrap();
            panic!("no proof publication");
        }
        std::thread::sleep(Duration::from_millis(1));
    }
    cancelled.kill().unwrap();
    assert!(!cancelled.wait().unwrap().success());
    assert!(!case.0.join("out.wasm").exists());
    let writer = |jobs, dest| {
        case.command(&[
            "build",
            "app.word",
            "--target=wasm32",
            "--release",
            "-o",
            dest,
        ])
        .arg(jobs)
        .stdout(Stdio::piped())
        .spawn()
        .unwrap()
    };
    let left = writer("--jobs=1", "left.wasm");
    let right = writer("--jobs=2", "right.wasm");
    let left = checked(left.wait_with_output().unwrap(), 0);
    let right = checked(right.wait_with_output().unwrap(), 0);
    assert_eq!(
        semantic(&left).replace("left.wasm", "out.wasm"),
        semantic(&right).replace("right.wasm", "out.wasm")
    );
    let (warm, bytes) = case.build(BUILD, &["--jobs=2"]);
    assert_eq!(count(&warm, "cache_hits"), count(&warm, "functions"));
    assert_eq!(
        count(&warm, "fresh_queries") + count(&warm, "lower_runs") + count(&warm, "opt_runs"),
        0
    );
    for name in ["left.wasm", "right.wasm"] {
        assert_eq!(fs::read(case.0.join(name)).unwrap(), bytes);
    }
    assert_eq!(bytes, case.build(BUILD, &["--no-cache", "--jobs=1"]).1);
}

#[test]
fn std_dependency_proofs_track_sources_policies_and_targets() {
    let case = Case::new("std-dependencies");
    let manifest = "[package]\nname = \"std-example\"\nkind = \"lib\"\nentry = \"src/lib.word\"\n";
    let package = "std/crates/std-example/Word.toml";
    let source = "std/crates/std-example/src/lib.word";
    let good = "fn local() -> i64 ens ret == 7 { ret 7; }\n\
                pub fn answer() -> i64 ens ret == 7 { ret local(); }";
    case.write("std/Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    case.write(package, manifest);
    case.write(source, good);
    case.write(
        "app.word",
        "use std_example::*; fn main() -> i64 { ret answer(); }",
    );
    let flags = ["--std=std", "--target=wasm32"];
    let cold = case.run(VERIFY, &flags, 0);
    let warm = case.run(VERIFY, &flags, 0);
    assert_eq!(count(&cold, "cache_hits"), 0);
    assert_eq!(count(&warm, "cache_hits"), count(&warm, "functions"));
    assert_eq!(count(&warm, "fresh_queries"), 0);
    assert_eq!(semantic(&warm), semantic(&cold));
    for path in case.records(PROOF) {
        fs::write(path, b"truncated").unwrap();
    }
    let recovered = case.run(VERIFY, &flags, 0);
    assert_eq!(count(&recovered, "cache_hits"), 0);
    assert_eq!(semantic(&recovered), semantic(&cold));
    let other = case.run(VERIFY, &["--std=std", "--target=linux-arm64"], 0);
    assert_eq!(count(&other, "cache_hits"), 0);
    case.write(source, &good.replace("ret 7;", "ret 8;"));
    let invalid = case.run(VERIFY, &flags, 1);
    assert!(invalid.contains("E_POSTCOND_FAIL"), "{invalid}");
    assert_eq!(
        semantic(&invalid),
        semantic(&case.run(VERIFY, &["--std=std", "--target=wasm32", "--no-cache"], 1))
    );
    case.write(source, good);
    case.write(
        "app.word",
        "use std_example::*; fn main() -> i64 ens ret == 8 { ret answer(); }",
    );
    assert!(case.run(VERIFY, &flags, 1).contains("E_POSTCOND_FAIL"));
    case.write(
        "app.word",
        "use std_example::*; fn main() -> i64 { ret answer(); }",
    );
    case.write(
        source,
        &format!("{good}\nfn log() eff {{ io }} {{ io.println(1); }}"),
    );
    let native = ["--std=std", "--target=linux-arm64"];
    case.run(VERIFY, &native, 0);
    assert!(case.run(VERIFY, &flags, 1).contains("E_TARGET_UNSUPPORTED"));
    case.write(package, &format!("{manifest}allowed_effects = []\n"));
    let denied = case.run(VERIFY, &native, 3);
    assert!(denied.contains("E_CAP_BUDGET_EXCEEDED"), "{denied}");
}

#[test]
fn changed_range_rechecks_its_users_and_preserves_trust() {
    let case = Case::new("range");
    let write = |bound| {
        case.write(
            "app.word",
            &format!(
                "type Digit = i64{{0..={bound}}}
         struct Unused<T> {{ value: T }}
         fn pick() -> Digit {{ ret 9 }}
         fn c() -> i64 {{ ret 7 }}
         fn main() -> i64 {{ ret pick() }}"
            ),
        )
    };
    write(9);
    let bytes = equivalent_builds(&case, BUILD);
    write(10);
    let (changed, rebuilt) = case.build(BUILD, &["--jobs=2"]);
    assert_eq!(count(&changed, "cache_hits"), 1);
    assert!(changed.contains("\"unverified_generic\""), "{changed}");
    assert_eq!(bytes, rebuilt);
    for flags in [
        &["--jobs=1"][..],
        &["--jobs=1", "--no-cache"],
        &["--jobs=2", "--no-cache"],
    ] {
        let (report, rebuilt) = case.build(BUILD, flags);
        assert_eq!(semantic(&report), semantic(&changed));
        assert_eq!(rebuilt, bytes);
    }
    write(8);
    let reject = case.run(BUILD, &["--jobs=2"], 1);
    assert!(reject.contains("E_POSTCOND_FAIL"), "{reject}");
    assert_eq!(
        semantic(&reject),
        semantic(&case.run(BUILD, &["--jobs=1", "--no-cache"], 1))
    );
    write(9);
    let (reverted, original) = case.build(BUILD, &["--jobs=2"]);
    assert_eq!(count(&reverted, "cache_hits"), 3);
    assert_eq!(original, bytes);
}

fn standard_case(name: &str, functions: usize) -> Case {
    let case = Case::new(name);
    case.write("std/Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    case.write(
        "std/crates/std-example/Word.toml",
        "[package]\nname = \"std-example\"\nkind = \"lib\"\nentry = \"entry.word\"\n",
    );
    let mut source = String::from("pub fn answer() -> i64 ens ret == 7 { ret 7; }\n");
    for i in 1..functions {
        source.push_str(&format!(
            "fn lib{i}() -> i64 ens ret == {i} {{ ret {i}; }}\n"
        ));
    }
    case.write("std/crates/std-example/entry.word", &source);
    case.write(
        "app.word",
        "use std_example::*; fn main() -> i64 { ret answer(); }",
    );
    case
}

#[test]
fn cache_layers_preserve_alternating_imports() {
    let case = standard_case("alternating", 1);
    for name in ["left", "right"] {
        let mut source = String::from("use std_example::*; fn main() -> i64 { ret answer(); }\n");
        for i in 0..40 {
            source.push_str(&format!(
                "fn {name}{i}() -> i64 ens ret == {i} {{ ret {i}; }}\n"
            ));
        }
        case.write(&format!("{name}.word"), &source);
    }
    for (file, hits) in [
        ("left.word", 0),
        ("left.word", 42),
        ("right.word", 2),
        ("left.word", 42),
        ("right.word", 42),
    ] {
        let report = case.run(&["verify", file], &["--std=std"], 0);
        assert_eq!(count(&report, "cache_hits"), hits, "{report}");
        if hits == 42 {
            assert_eq!(count(&report, "fresh_queries"), 0, "{report}");
        }
    }
}

#[test]
fn cache_layers_interp_shares_strict_proofs_and_respects_bypass() {
    let case = Case::new("interp-cache");
    let run = &["run", "--interp", "app.word"];
    case.write("app.word", "fn main() -> i64 ens ret == 7 { ret 7; }");
    case.run(run, &["--no-cache"], 7);
    assert!(!case.0.join("cache").exists());
    case.run(run, &[], 7);
    let warm = case.run(VERIFY, &[], 0);
    assert_eq!(count(&warm, "cache_hits"), 1, "{warm}");
    assert_eq!(count(&warm, "fresh_queries"), 0, "{warm}");
    let path = case.records(PROOF).pop().unwrap();
    let before = fs::metadata(&path).unwrap().modified().unwrap();
    case.run(run, &[], 7);
    assert_eq!(fs::metadata(&path).unwrap().modified().unwrap(), before);
    fs::write(&path, b"invalid").unwrap();
    case.run(run, &["--no-cache"], 7);
    assert_eq!(fs::read(&path).unwrap(), b"invalid");
    case.write(
        "app.word",
        "fn inc(x:i64) -> i64 { ret x+1; } fn main() -> i64 { ret inc(6); }",
    );
    case.run(run, &["--runtime-checks"], 7);
    assert!(case.run(run, &[], 1).contains("E_INT_OVERFLOW"));
}

#[test]
fn cache_layers_resolve_relative_directories_and_report_errors() {
    let case = Case::new("relative-cache");
    case.write("app.word", PROGRAM);
    let verify = |dir: &str, flags: &[&str]| {
        case.command(VERIFY)
            .env("WORD_CACHE_DIR", dir)
            .args(flags)
            .output()
            .unwrap()
    };
    let cold = checked(verify("./missing/../cache", &[]), 0);
    assert!(!case.0.join("missing").exists());
    assert_eq!(count(&cold, "cache_hits"), 0);
    assert!(case.0.join("cache").join(PROOF).is_dir());
    assert_eq!(
        count(&checked(verify("cache/../cache", &[]), 0), "cache_hits"),
        4
    );
    let warm = case.run(VERIFY, &[], 0);
    assert_eq!(count(&warm, "cache_hits"), 4);
    case.write("blocked/WORD_PROOF_3", "file");
    for dir in ["app.word/cache", "blocked", ".wordcache", ""] {
        let invalid = verify(dir, &[]);
        assert!(
            String::from_utf8_lossy(&invalid.stderr).contains("WORD_CACHE_DIR"),
            "{invalid:?}"
        );
        assert_eq!(count(&checked(invalid, 0), "cache_hits"), 0);
        let bypassed = verify(dir, &["--no-cache"]);
        assert!(bypassed.stderr.is_empty(), "{bypassed:?}");
        checked(bypassed, 0);
    }
}

#[test]
fn cache_layers_only_reuse_matching_standard_records_read_only() {
    let case = standard_case("standard-cache", 40);
    let flags = ["--std=std"];
    assert_eq!(count(&case.run(VERIFY, &flags, 0), "cache_hits"), 0);
    let seed = case.0.join("std/.wordcache");
    fs::rename(case.0.join("cache"), &seed).unwrap();
    let snapshot = || {
        fs::read_dir(seed.join(PROOF))
            .unwrap()
            .map(|entry| {
                let path = entry.unwrap().path();
                (path.clone(), fs::read(path).unwrap())
            })
            .collect::<std::collections::BTreeMap<_, _>>()
    };
    let valid = snapshot();
    let run = |name: &str, flags: &[&str]| {
        let mut cmd = case.command(VERIFY);
        cmd.arg("--std=std").args(flags);
        if name == "default" {
            cmd.env_remove("WORD_CACHE_DIR")
                .env("HOME", &case.0)
                .env("LOCALAPPDATA", &case.0);
        } else {
            cmd.env("WORD_CACHE_DIR", case.0.join(name));
        }
        count(&checked(cmd.output().unwrap(), 0), "cache_hits")
    };
    assert_eq!(run("bypass", &["--no-cache"]), 0);
    assert!(!case.0.join("bypass").exists());
    assert_eq!(run("default", &[]), 40);
    assert_eq!(run("cold", &[]), 40);
    assert_eq!(run("cold", &[]), 41);
    assert_eq!(run("relaxed", &["--runtime-checks"]), 40);
    assert_eq!(run("target", &["--target=wasm32"]), 0);
    assert_eq!(snapshot(), valid);
    let offset = b"WORD-CACHE\x03".len() + 1 + PROOF.len() + 64;
    for mode in ["foreign", "corrupt"] {
        for (path, bytes) in &valid {
            let mut record = bytes.clone();
            match mode {
                "foreign" => {
                    record[offset] = if record[offset] == b'a' { b'b' } else { b'a' };
                    let (body, checksum) = record.split_at_mut(bytes.len() - 32);
                    checksum.copy_from_slice(&word_hash::sha256_bytes(body));
                }
                _ => *record.last_mut().unwrap() ^= 1,
            }
            fs::write(path, record).unwrap();
        }
        let before = snapshot();
        assert_eq!(run(mode, &[]), 0);
        assert_eq!(snapshot(), before);
    }
}

#[test]
fn cache_layers_read_standard_crate_proofs_without_a_summary() {
    for functions in [2, 40] {
        let case = standard_case(&format!("standard-crate-{functions}"), functions);
        let cold = case.run(&["ws", "verify", "std"], &[], 0);
        assert_eq!(count(&cold, "cache_hits"), 0);
        let seed = case.0.join("std/.wordcache");
        fs::rename(case.0.join("cache"), &seed).unwrap();
        let warm = case.run(VERIFY, &["--std=std"], 0);
        assert_eq!(count(&warm, "cache_hits"), functions, "{warm}");
    }
}
