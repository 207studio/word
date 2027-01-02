use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

const SEED: &[&str] = &["ws", "verify", "--seed-std-cache", "std"];
const VERIFY: &[&str] = &["verify", "app.word", "--std=std"];
const GOOD: &str = "pub fn number() -> i64 ens ret == 7 { ret 7; }";

struct Case(PathBuf);

impl Case {
    fn new(name: &str) -> Self {
        let root = std::env::temp_dir().join(format!("word_seed_{}_{name}", std::process::id()));
        fs::create_dir(&root).unwrap();
        let case = Self(root);
        case.write("std/Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
        case.library("std-base", "", GOOD);
        case.library(
            "std-left",
            "deps = [\"std-base\"]",
            "use std_base::*; pub fn left() -> i64 { ret number(); }",
        );
        case.library("std-right", "", "pub fn right() -> i64 { ret 3; }");
        case.write(
            "app.word",
            "use std_left::*; fn main() -> i64 { ret left(); }",
        );
        case
    }

    fn write(&self, file: &str, contents: &str) {
        let path = self.0.join(file);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, contents).unwrap();
    }

    fn library(&self, name: &str, extra: &str, contents: &str) {
        self.write(
            &format!("std/crates/{name}/Word.toml"),
            &format!(
                "[package]\nname = \"{name}\"\nkind = \"lib\"\nentry = \"lib.word\"\n{extra}\n"
            ),
        );
        self.write(&format!("std/crates/{name}/lib.word"), contents);
    }

    fn run(&self, cache: &str, args: &[&str], flags: &[&str], exit: i32) -> String {
        self.run_with_stderr(cache, args, flags, exit).0
    }

    fn run_with_stderr(
        &self,
        cache: &str,
        args: &[&str],
        flags: &[&str],
        exit: i32,
    ) -> (String, String) {
        let output = Command::new(env!("CARGO_BIN_EXE_wordc"))
            .current_dir(&self.0)
            .env_remove("WORD_STD")
            .env("WORD_CACHE_DIR", self.0.join(cache))
            .args(args)
            .args(flags)
            .args(["--format=agent", "--jobs=2"])
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(exit), "{output:?}");
        (
            String::from_utf8(output.stdout).unwrap(),
            String::from_utf8(output.stderr).unwrap(),
        )
    }

    fn seed(&self) -> BTreeMap<PathBuf, Vec<u8>> {
        fs::read_dir(self.0.join("std/.wordcache").join(word_hash::DOMAIN_PROOF))
            .unwrap()
            .map(|e| {
                let path = e.unwrap().path();
                (path.clone(), fs::read(path).unwrap())
            })
            .collect()
    }
}

impl Drop for Case {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

fn hits(json: &str, n: usize) {
    assert!(json.contains(&format!("\"cache_hits\": {n},")), "{json}");
}

#[test]
fn cold_subsets_reuse_only_library_proofs() {
    let case = Case::new("subset");
    let report = case.run("user", SEED, &[], 0);
    assert!(report.contains("\"crates_verified\": 3"), "{report}");
    assert!(!case.0.join("user").exists());
    let snapshot = case.seed();
    assert!(!snapshot.is_empty());
    hits(
        &case.run("workspace", &["ws", "verify", "std", "--std=std"], &[], 0),
        3,
    );
    hits(&case.run("first", VERIFY, &[], 0), 2);
    hits(&case.run("relaxed", VERIFY, &["--runtime-checks"], 0), 2);
    hits(&case.run("second", VERIFY, &["--no-cache"], 0), 0);
    assert!(!case.0.join("second").exists());
    case.write("app.word", "use std_left::*; use std_right::*; fn main() -> i64 { ret wrapping_add(left(), right()); }");
    let build = [
        "build",
        "app.word",
        "--std=std",
        "--release",
        "-o",
        "app.wasm",
        "--target=wasm32",
    ];
    hits(&case.run("other", &build, &[], 0), 0);
    hits(&case.run("both", VERIFY, &[], 0), 3);
    assert_eq!(case.seed(), snapshot);
    let bytes = fs::read(case.0.join("app.wasm")).unwrap();
    assert!(bytes.starts_with(b"\0asm"));
    case.run("app.word", SEED, &["--target=wasm32"], 0);
    let seeded = case.run("wasm", &build, &[], 0);
    hits(&seeded, 3);
    assert!(seeded.contains(&word_hash::sha256_hex(&bytes)), "{seeded}");
    assert_eq!(fs::read(case.0.join("app.wasm")).unwrap(), bytes);
}

#[test]
fn relocated_std_directory_preserves_seeded_proof_hits() {
    fn copy_dir(src: &Path, dst: &Path) {
        fs::create_dir_all(dst).unwrap();
        for entry in fs::read_dir(src).unwrap() {
            let entry = entry.unwrap();
            let target = dst.join(entry.file_name());
            if entry.file_type().unwrap().is_dir() {
                copy_dir(&entry.path(), &target);
            } else {
                fs::copy(entry.path(), target).unwrap();
            }
        }
    }

    let case = Case::new("relocated");
    case.run("user", SEED, &[], 0);
    hits(&case.run("warm", VERIFY, &[], 0), 2);
    let original = case.0.join("std");
    copy_dir(&original, &case.0.join("relocated/std_copy"));
    fs::remove_dir_all(original).unwrap();

    let args = ["verify", "app.word", "--std=relocated/std_copy"];
    let (report, stderr) = case.run_with_stderr("fresh", &args, &[], 0);
    hits(&report, 2);
    assert!(report.contains("\"fresh_queries\": 0,"), "{report}");
    assert!(!stderr.contains("seeded stdlib cache"), "{stderr}");
    hits(&case.run("warm", &args, &[], 0), 3);
}

#[test]
fn reseeding_removes_only_legacy_markers() {
    let case = Case::new("legacy");
    for marker in ["stale.ok", "crates/std-left/old.ok", "WORD_PROOF_3/old.ok"] {
        case.write(&format!("std/.wordcache/{marker}"), "ok");
    }
    case.write("std/.wordcache/crates/std-left/keep", "data");
    #[cfg(unix)]
    {
        case.write("other/keep.ok", "other");
        std::os::unix::fs::symlink(case.0.join("other"), case.0.join("std/.wordcache/link"))
            .unwrap();
    }
    case.run("user", SEED, &[], 0);
    let root = case.0.join("std/.wordcache");
    assert!(!root.join("stale.ok").exists());
    assert!(!root.join("crates/std-left/old.ok").exists());
    assert_eq!(
        fs::read(root.join("crates/std-left/keep")).unwrap(),
        b"data"
    );
    #[cfg(unix)]
    assert!(case.0.join("other/keep.ok").exists());
    let files = case.seed();
    assert!(!files.is_empty());
    assert!(files.keys().all(|p| p.extension().unwrap() == "v3"));
}

#[test]
fn seed_requires_explicit_strict_library_verification_and_a_writable_destination() {
    let case = Case::new("errors");
    for flag in ["--runtime-checks", "--solver=z3", "--no-cache"] {
        let error = case.run("user", SEED, &[flag], 2);
        assert!(
            error.contains("E_CLI_USAGE") && error.contains("--seed-std-cache"),
            "{error}"
        );
    }
    case.run("user", &SEED[..3], &[], 2);
    case.run("user", SEED, &["--std=."], 2);
    case.write(
        "std/crates/app/Word.toml",
        "[package]\nname = \"app\"\nkind = \"bin\"\nentry = \"app.word\"\n",
    );
    case.write("std/crates/app/app.word", "fn main() -> i64 { ret 0; }");
    assert!(case.run("user", SEED, &[], 2).contains("only libraries"));
    assert!(!case.0.join("std/.wordcache").exists());
    assert!(!case.0.join("user").exists());

    let case = Case::new("blocked");
    case.write("std/.wordcache", "blocked");
    let report = case.run("user", SEED, &[], 4);
    assert!(
        report.contains("E_CACHE_IO") && report.contains(".wordcache"),
        "{report}"
    );
    assert_eq!(fs::read(case.0.join("std/.wordcache")).unwrap(), b"blocked");
}

#[test]
fn strict_records_track_policy_source_and_transitive_inputs() {
    let case = Case::new("edit");
    case.run("user", &["ws", "verify", "std"], &[], 0);
    hits(&case.run("user", SEED, &[], 0), 0);
    let snapshot = case.seed();
    case.library("std-base", "allowed_effects = []", GOOD);
    hits(&case.run("policy", VERIFY, &[], 0), 0);
    case.library(
        "std-base",
        "",
        &format!("{GOOD}\nfn helper() -> bool {{ ret true; }}"),
    );
    let private = case.run("private", VERIFY, &[], 0);
    assert!(private.contains("W_STD_SEED_MISMATCH"), "{private}");
    hits(&private, 2);
    case.library("std-base", "", &GOOD.replace("ret 7;", "ret 8;"));
    for args in [VERIFY, SEED] {
        let error = case.run("user", args, &[], 1);
        assert!(error.contains("E_POSTCOND_FAIL"), "{error}");
    }
    assert_eq!(case.seed(), snapshot);
    case.library("std-base", "", GOOD);
    case.write(
        "app.word",
        "use std_left::*; fn main() -> i64 ens ret == 0 { ret 1; }",
    );
    assert!(case.run("app", VERIFY, &[], 1).contains("E_POSTCOND_FAIL"));
}

#[test]
fn mismatched_build_or_corrupt_proofs_are_read_only_misses() {
    let case = Case::new("foreign");
    case.run("user", SEED, &[], 0);
    let original = case.seed();
    for (path, bytes) in &original {
        let mut bad = bytes.clone();
        let offset = bad
            .windows(env!("WORD_BUILD_ID").len())
            .position(|w| w == env!("WORD_BUILD_ID").as_bytes())
            .unwrap();
        bad[offset] ^= 1;
        let (contents, checksum) = bad.split_at_mut(bytes.len() - 32);
        checksum.copy_from_slice(&word_hash::sha256_bytes(contents));
        fs::write(path, bad).unwrap();
    }
    let foreign = case.seed();
    let (report, stderr) = case.run_with_stderr("foreign", VERIFY, &[], 0);
    hits(&report, 0);
    let warning =
        "warning[W_STD_SEED_MISMATCH]: seeded stdlib cache did not match current compiler/sources";
    assert_eq!(stderr.matches(warning).count(), 1, "{stderr}");
    assert!(!report.contains(warning), "{report}");
    assert_eq!(report.matches("W_STD_SEED_MISMATCH").count(), 1, "{report}");
    let (other, err) = case.run_with_stderr("foreign", VERIFY, &["--target=wasm32"], 0);
    assert!(
        other.contains("W_TARGET_SEED_MISS") && !other.contains("W_STD_SEED_MISMATCH"),
        "{other}"
    );
    assert!(err.starts_with("warning[W_TARGET_SEED_MISS]"), "{err}");
    assert_eq!(case.seed(), foreign);
    for path in original.keys() {
        fs::write(path, b"truncated").unwrap();
    }
    hits(&case.run("corrupt", VERIFY, &[], 0), 0);
    case.run("user", SEED, &[], 0);
    assert_eq!(case.seed(), original);
}

#[test]
fn runtime_checked_results_cannot_seed_strict_proofs() {
    let case = Case::new("strict");
    case.library(
        "std-base",
        "",
        &format!("{GOOD} fn inc(n:i64) -> i64 {{ ret n+1; }}"),
    );
    let relaxed = case.run("user", &["ws", "verify", "std"], &["--runtime-checks"], 0);
    assert!(relaxed.contains("runtime_checked"), "{relaxed}");
    let rejected = case.run("user", SEED, &[], 1);
    assert!(rejected.contains("E_INT_OVERFLOW"), "{rejected}");
    assert!(!case.0.join("std/.wordcache").exists());
}

#[test]
fn seeded_generic_instances_and_linked_proofs_stay_scoped_to_the_library() {
    let case = Case::new("instances");
    let source = "pub fn id<T>(x: T) -> T { ret x; }
                  pub fn value() -> i64 ens ret == 7 { ret 7; }
                  pub fn test() -> i64 { ret id(value()); }";
    case.library("std-right", "", source);
    case.write(
        "app.word",
        "use std_right::*; fn main() -> i64 { ret test(); }",
    );
    case.run("user", SEED, &[], 0);
    let before = case.seed();
    let cold = case.run("cold", VERIFY, &[], 0);
    hits(&cold, 5);
    assert!(
        cold.contains("\"functions\": 6,") && cold.contains("\"fresh_queries\": 0,"),
        "{cold}"
    );
    let forced = case.run("forced", VERIFY, &["--no-cache"], 0);
    hits(&forced, 0);
    assert!(
        forced.contains("\"functions\": 6,") && forced.contains("\"fresh_queries\": 2,"),
        "{forced}"
    );
    case.library("std-right", "", &source.replace("ret 7;", "ret 8;"));
    assert!(case.run("cold", VERIFY, &[], 1).contains("E_POSTCOND_FAIL"));
    assert_eq!(case.seed(), before);
}

#[test]
fn application_records_in_the_fallback_are_out_of_scope() {
    let case = Case::new("scope");
    hits(&case.run("user", VERIFY, &[], 0), 0);
    fs::rename(case.0.join("user"), case.0.join("std/.wordcache")).unwrap();
    let mixed = case.seed();
    hits(&case.run("cold", VERIFY, &[], 0), 2);
    hits(&case.run("cold", VERIFY, &[], 0), 3);
    assert_eq!(case.seed(), mixed);
}

#[cfg(unix)]
#[test]
fn seed_never_follows_a_cache_symlink() {
    let case = Case::new("symlink");
    fs::create_dir(case.0.join("elsewhere")).unwrap();
    std::os::unix::fs::symlink(case.0.join("elsewhere"), case.0.join("std/.wordcache")).unwrap();
    assert!(case.run("user", SEED, &[], 4).contains("E_CACHE_IO"));
    assert_eq!(fs::read_dir(case.0.join("elsewhere")).unwrap().count(), 0);
}
