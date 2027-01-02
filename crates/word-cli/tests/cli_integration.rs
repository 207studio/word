use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

static TEST_SEQ: AtomicU64 = AtomicU64::new(0);

fn wordc_bin() -> &'static str {
    env!("CARGO_BIN_EXE_wordc")
}

fn temp_dir(label: &str) -> PathBuf {
    let seq = TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "word_cli_it_{}_{}_{}",
        label,
        std::process::id(),
        seq
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn write_file(path: &Path, content: &str) {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).expect("create parent dirs");
    }
    fs::write(path, content).expect("write file");
}

fn create_sample_workspace(root: &Path) {
    write_file(
        &root.join("Word.toml"),
        r#"[workspace]
members = ["crates/*"]
"#,
    );

    // 1. pure core crate
    write_file(
        &root.join("crates/core-types/Word.toml"),
        r#"[package]
name = "core-types"
kind = "lib"
allowed_effects = []
"#,
    );
    write_file(
        &root.join("crates/core-types/src/lib.word"),
        r#"pub const BASE_OFFSET: i64 = 10

pub struct Pair {
    a: i64,
    b: i64,
}

pub enum Status {
    Ok = 0,
    Err = 1,
}

fn private_bump(x: i64) -> i64
  req x >= 0 && x <= 1000
  ens ret == x + 1
{
  ret x + 1
}

pub fn bump_sum(x: i64, y: i64) -> i64
  req x >= 0 && x <= 1000 && y >= 0 && y <= 1000
  ens ret == x + y + 1
{
  let px: i64 = private_bump(x)
  ret px + y
}
"#,
    );

    // 2. math lib depending on core-types (pure)
    write_file(
        &root.join("crates/math-lib/Word.toml"),
        r#"[package]
name = "math-lib"
kind = "lib"
allowed_effects = []
deps = ["core-types"]
"#,
    );
    write_file(
        &root.join("crates/math-lib/src/lib.word"),
        r#"use core_types::{BASE_OFFSET, Pair, bump_sum}

pub fn compute_score(x: i64, y: i64) -> i64
  req x >= 0 && x <= 100 && y >= 0 && y <= 100
  ens ret >= 10 && ret <= 220
{
  let p: Pair = Pair { a: x, b: y }
  let s: i64 = bump_sum(p.a, p.b)
  ret s + BASE_OFFSET
}

pub fn unused_dead_helper(z: i64) -> i64
  req z >= 0 && z <= 100
  ens ret == z + 1
{
  ret z + 1
}
"#,
    );

    // 3. io-svc lib depending on core-types (allowed io, linux-x64 only)
    write_file(
        &root.join("crates/io-svc/Word.toml"),
        r#"[package]
name = "io-svc"
kind = "lib"
targets = ["linux-x64"]
allowed_effects = ["io"]
deps = ["core-types"]
"#,
    );
    write_file(
        &root.join("crates/io-svc/src/lib.word"),
        r#"use core_types::BASE_OFFSET

pub fn log_value(x: i64) -> i64
  eff { io }
  req x >= 0 && x <= 1000
  ens ret == x + BASE_OFFSET
{
  io.println(x)
  ret x + BASE_OFFSET
}
"#,
    );

    // 4. universal binary crate (pure, supports all 3 targets!)
    write_file(
        &root.join("crates/uni-app/Word.toml"),
        r#"[package]
name = "uni-app"
kind = "bin"
targets = ["linux-x64", "wasm32", "baremetal-x64"]
allowed_effects = []
deps = ["core-types", "math-lib"]
"#,
    );
    write_file(
        &root.join("crates/uni-app/src/main.word"),
        r#"use math_lib::compute_score

pub fn main() -> i64
{
  let arr: [i64; 4] = [1, 2, 3, 4]
  let idx: i64 = 2
  let elem: i64 = arr[idx]
  if elem >= 0 && elem <= 100 {
    // compute_score(10, 18) = (10 + 18 + 1) + 10 = 39; 39 + elem(3) = 42!
    ret compute_score(10, 18) + elem
  }
  ret 0
}
"#,
    );
}

#[test]
fn test_version_and_unknown_flag_fail_closed_exit_2() {
    for flag in ["--version", "-V"] {
        let ver = Command::new(wordc_bin())
            .arg(flag)
            .output()
            .expect("run version");
        assert_eq!(ver.status.code(), Some(0));
        assert_eq!(ver.stdout, b"wordc 3.24.0 (WORD v3.24.0)\n");
        assert!(ver.stderr.is_empty());
    }
    let help = Command::new(wordc_bin()).arg("--help").output().unwrap();
    assert!(help.status.success());
    let help = String::from_utf8(help.stderr).unwrap();
    assert!(help.contains("WORD v3.24.0 Workspace Commands"));
    assert!(help.contains("--spec-lock=<baseline.word>"));
    assert!(help.contains("--link-lib=<name>"));
    assert!(help.contains("--link-search=<dir>"));

    // Unknown flag on single-file verify MUST exit 2 with RFC8259 JSON
    let bad = Command::new(wordc_bin())
        .args(["verify", "foo.word", "--bogus-flag", "--format=agent"])
        .output()
        .expect("run unknown flag");
    assert_eq!(bad.status.code(), Some(2));
    let out = String::from_utf8_lossy(&bad.stdout);
    assert!(out.contains("\"ok\": false"), "got: {}", out);
    assert!(out.contains("\"code\": \"E_CLI_USAGE\""), "got: {}", out);

    // Unknown flag on `ws verify` MUST exit 2 with valid JSON
    let bad_ws = Command::new(wordc_bin())
        .args(["ws", "verify", "--definitely-invalid", "--format=agent"])
        .output()
        .expect("run ws unknown flag");
    assert_eq!(bad_ws.status.code(), Some(2));
    let out_ws = String::from_utf8_lossy(&bad_ws.stdout);
    assert!(out_ws.contains("\"ok\": false"), "got: {}", out_ws);
    assert!(
        out_ws.contains("\"code\": \"E_CLI_USAGE\""),
        "got: {}",
        out_ws
    );
}

#[test]
fn test_single_file_compat_verify_build_run_and_inspect_fail_closed() {
    let dir = temp_dir("single_file");
    let valid = dir.join("ok.word");
    write_file(
        &valid,
        r#"const BONUS: i64 = 2
fn add_bonus(x: i64) -> i64
  req x >= 0 && x <= 100
  ens ret == x + 2
{
  ret x + BONUS
}
fn main() -> i64 {
  ret add_bonus(40)
}
"#,
    );

    // verify --format=agent
    let v = Command::new(wordc_bin())
        .args([
            "verify",
            valid.to_str().unwrap(),
            "--format=agent",
            "--no-cache",
        ])
        .output()
        .expect("run verify");
    assert_eq!(
        v.status.code(),
        Some(0),
        "stderr: {}",
        String::from_utf8_lossy(&v.stderr)
    );
    let v_out = String::from_utf8_lossy(&v.stdout);
    assert!(
        v_out.contains("\"ok\": true") && v_out.contains("\"status\": \"proven\""),
        "got: {}",
        v_out
    );

    // build --release --target=linux-x64 + execute
    let elf = dir.join("ok_bin");
    let b = Command::new(wordc_bin())
        .args([
            "build",
            valid.to_str().unwrap(),
            "-o",
            elf.to_str().unwrap(),
            "--target=linux-x64",
            "--release",
            "--format=agent",
            "--no-cache",
        ])
        .output()
        .expect("run build");
    assert_eq!(
        b.status.code(),
        Some(0),
        "stderr: {}",
        String::from_utf8_lossy(&b.stderr)
    );
    let b_out = String::from_utf8_lossy(&b.stdout);
    assert!(
        b_out.contains("\"status\": \"built\"") && b_out.contains("\"sha256\":"),
        "got: {}",
        b_out
    );
    let elf_bytes = fs::read(&elf).expect("read built elf");
    assert!(
        elf_bytes.starts_with(b"\x7fELF"),
        "expected ELF magic header"
    );
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        let run_elf = Command::new(&elf).status().expect("exec built elf");
        assert_eq!(run_elf.code(), Some(42));

        // run
        let r = Command::new(wordc_bin())
            .args(["run", valid.to_str().unwrap(), "--no-cache"])
            .output()
            .expect("run wordc run");
        assert_eq!(r.status.code(), Some(42));
    }

    // inspect on directory with a broken file MUST exit 2 (fail-closed!)
    let bad_file = dir.join("broken.word");
    write_file(&bad_file, "fn broken( { invalid syntax !!!");
    let ins = Command::new(wordc_bin())
        .args(["inspect", dir.to_str().unwrap(), "--format=agent"])
        .output()
        .expect("run inspect dir");
    assert_eq!(
        ins.status.code(),
        Some(2),
        "stdout: {}",
        String::from_utf8_lossy(&ins.stdout)
    );
    let ins_out = String::from_utf8_lossy(&ins.stdout);
    assert!(ins_out.contains("\"ok\": false"), "got: {}", ins_out);
    assert!(ins_out.contains("\"parse_errors\": [{"), "got: {}", ins_out);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_ws_verify_cache_reuse_and_abi_isolation() {
    let dir = temp_dir("ws_verify");
    create_sample_workspace(&dir);

    // Cold ws verify (jobs=2)
    let cold = Command::new(wordc_bin())
        .env("WORD_CACHE_DIR", dir.join("user-cache"))
        .args([
            "ws",
            "verify",
            dir.to_str().unwrap(),
            "--target=linux-x64",
            "--jobs=2",
            "--format=agent",
        ])
        .output()
        .expect("run cold ws verify");
    assert_eq!(
        cold.status.code(),
        Some(0),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&cold.stdout),
        String::from_utf8_lossy(&cold.stderr)
    );
    let cold_out = String::from_utf8_lossy(&cold.stdout);
    assert!(cold_out.contains("\"ok\": true"), "got: {}", cold_out);
    assert!(
        cold_out.contains("\"crates_verified\": 4"),
        "got: {}",
        cold_out
    );
    assert!(cold_out.contains("\"cache_hits\": 0"), "got: {}", cold_out);

    // Warm ws verify -> 100% cache hits!
    let warm = Command::new(wordc_bin())
        .env("WORD_CACHE_DIR", dir.join("user-cache"))
        .args([
            "ws",
            "verify",
            dir.to_str().unwrap(),
            "--target=linux-x64",
            "--jobs=2",
            "--format=agent",
        ])
        .output()
        .expect("run warm ws verify");
    assert_eq!(warm.status.code(), Some(0));
    let warm_out = String::from_utf8_lossy(&warm.stdout);
    assert!(
        warm_out.contains("\"functions_verified\": 6"),
        "got: {}",
        warm_out
    );
    assert!(warm_out.contains("\"cache_hits\": 6"), "got: {}", warm_out);

    // Edit private function body in core-types WITHOUT changing its public ABI!
    write_file(
        &dir.join("crates/core-types/src/lib.word"),
        r#"pub const BASE_OFFSET: i64 = 10

pub struct Pair {
    a: i64,
    b: i64,
}

pub enum Status {
    Ok = 0,
    Err = 1,
}

fn private_bump(x: i64) -> i64
  req x >= 0 && x <= 1000
  ens ret == x + 1
{
  let tmp: i64 = x + 2
  ret tmp - 1
}

pub fn bump_sum(x: i64, y: i64) -> i64
  req x >= 0 && x <= 1000 && y >= 0 && y <= 1000
  ens ret == x + y + 1
{
  let px: i64 = private_bump(x)
  ret px + y
}
"#,
    );

    // Only private_bump (1 fn) should miss cache; all 5 other fns across core-types/math-lib/io-svc/uni-app hit cache!
    let inc = Command::new(wordc_bin())
        .env("WORD_CACHE_DIR", dir.join("user-cache"))
        .args([
            "ws",
            "verify",
            dir.to_str().unwrap(),
            "--target=linux-x64",
            "--jobs=2",
            "--format=agent",
        ])
        .output()
        .expect("run incremental ws verify");
    assert_eq!(inc.status.code(), Some(0));
    let inc_out = String::from_utf8_lossy(&inc.stdout);
    assert!(
        inc_out.contains("\"functions_verified\": 6"),
        "got: {}",
        inc_out
    );
    assert!(
        inc_out.contains("\"cache_hits\": 5"),
        "expected 5/6 cache hits after private body edit, got: {}",
        inc_out
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_ws_build_multi_target_fanout_and_dce() {
    let dir = temp_dir("ws_build");
    create_sample_workspace(&dir);
    let out_dir = dir.join("dist");

    let build = Command::new(wordc_bin())
        .args([
            "ws",
            "build",
            dir.to_str().unwrap(),
            "--crate=uni-app",
            "--release",
            "--target=linux-x64,wasm32,baremetal-x64",
            "-o",
            out_dir.to_str().unwrap(),
            "--jobs=2",
            "--format=agent",
        ])
        .output()
        .expect("run ws build");
    assert_eq!(
        build.status.code(),
        Some(0),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&build.stdout),
        String::from_utf8_lossy(&build.stderr)
    );
    let out = String::from_utf8_lossy(&build.stdout);
    assert!(out.contains("\"ok\": true"), "got: {}", out);
    assert!(out.contains("\"target\": \"linux-x64\""), "got: {}", out);
    assert!(out.contains("\"target\": \"wasm32\""), "got: {}", out);
    assert!(
        out.contains("\"target\": \"baremetal-x64\""),
        "got: {}",
        out
    );
    assert!(
        out.contains("\"dce_removed_fns\": 1"),
        "expected unused_dead_helper removed by DCE, got: {}",
        out
    );
    assert!(out.contains("\"sha256\":"), "got: {}", out);

    let elf_path = out_dir.join("uni-app");
    let elf_bytes = fs::read(&elf_path).expect("read uni-app elf");
    assert!(
        elf_bytes.starts_with(b"\x7fELF"),
        "expected ELF magic header"
    );
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        let status = Command::new(&elf_path).status().expect("exec uni-app elf");
        assert_eq!(status.code(), Some(42));
    }

    // Verify WASM magic header
    let wasm_bytes = fs::read(out_dir.join("uni-app.wasm")).expect("read uni-app.wasm");
    assert!(wasm_bytes.starts_with(b"\0asm\x01\0\0\0"));

    // Verify bare-metal flat binary is non-empty
    let bm_bytes = fs::read(out_dir.join("uni-app.bin")).expect("read uni-app.bin");
    assert!(!bm_bytes.is_empty());

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_ws_inspect_compact_no_duplicated_imports() {
    let dir = temp_dir("ws_inspect");
    create_sample_workspace(&dir);

    let ins = Command::new(wordc_bin())
        .args([
            "ws",
            "inspect",
            dir.to_str().unwrap(),
            "--compact",
            "--format=agent",
        ])
        .output()
        .expect("run ws inspect --compact");
    assert_eq!(ins.status.code(), Some(0));
    let out = String::from_utf8_lossy(&ins.stdout);
    assert!(
        out.contains("\"mode\": \"workspace_dag_compact\""),
        "got: {}",
        out
    );
    assert!(out.contains("\"abi_hash\":"), "got: {}", out);
    // `private_bump` is private and MUST NOT appear in public inspect projection!
    assert!(
        !out.contains("private_bump"),
        "private fn leaked into ws inspect: {}",
        out
    );
    // `bump_sum` should appear ONLY ONCE (in core-types, NOT duplicated into math-lib or uni-app!)
    assert_eq!(out.matches("pub fn bump_sum").count(), 1, "got: {}", out);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_ws_audit_clean_and_violation_exit_3() {
    let dir = temp_dir("ws_audit");
    create_sample_workspace(&dir);

    // Clean audit -> exit 0
    let ok_audit = Command::new(wordc_bin())
        .args(["ws", "audit", dir.to_str().unwrap(), "--format=agent"])
        .output()
        .expect("run clean ws audit");
    assert_eq!(
        ok_audit.status.code(),
        Some(0),
        "stdout: {}",
        String::from_utf8_lossy(&ok_audit.stdout)
    );
    let ok_out = String::from_utf8_lossy(&ok_audit.stdout);
    assert!(
        ok_out.contains("\"ok\": true") && ok_out.contains("\"pure\": true"),
        "got: {}",
        ok_out
    );

    // Violate capability budget: pure `math-lib` calls `io.println`!
    write_file(
        &dir.join("crates/math-lib/src/lib.word"),
        r#"use core_types::{BASE_OFFSET, Pair, bump_sum}

pub fn compute_score(x: i64, y: i64) -> i64
  eff { io }
  req x >= 0 && x <= 100 && y >= 0 && y <= 100
  ens ret >= 10 && ret <= 220
{
  io.println(x)
  let p: Pair = Pair { a: x, b: y }
  let s: i64 = bump_sum(p.a, p.b)
  ret s + BASE_OFFSET
}
"#,
    );

    // `ws audit` MUST exit 3!
    let bad_audit = Command::new(wordc_bin())
        .args(["ws", "audit", dir.to_str().unwrap(), "--format=agent"])
        .output()
        .expect("run failing ws audit");
    assert_eq!(
        bad_audit.status.code(),
        Some(3),
        "stdout: {}",
        String::from_utf8_lossy(&bad_audit.stdout)
    );
    let bad_out = String::from_utf8_lossy(&bad_audit.stdout);
    assert!(
        bad_out.contains("\"ok\": false") && bad_out.contains("E_CAP_BUDGET_EXCEEDED"),
        "got: {}",
        bad_out
    );

    // `ws verify` MUST ALSO exit 3 on capability budget violation!
    let bad_ver = Command::new(wordc_bin())
        .args([
            "ws",
            "verify",
            dir.to_str().unwrap(),
            "--no-cache",
            "--format=agent",
        ])
        .output()
        .expect("run failing ws verify");
    assert_eq!(
        bad_ver.status.code(),
        Some(3),
        "stdout: {}",
        String::from_utf8_lossy(&bad_ver.stdout)
    );
    let ver_out = String::from_utf8_lossy(&bad_ver.stdout);
    assert!(
        ver_out.contains("E_CAP_BUDGET_EXCEEDED"),
        "got: {}",
        ver_out
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_ws_parallel_merge_clean_and_conflict() {
    let dir = temp_dir("ws_merge");
    let base = dir.join("base");
    let agent_a = dir.join("agent_a");
    let agent_b = dir.join("agent_b");
    let merged = dir.join("merged");

    for d in [&base, &agent_a, &agent_b] {
        create_sample_workspace(d);
    }

    // Agent A adds a new pub fn in math-lib/src/lib.word
    write_file(
        &agent_a.join("crates/math-lib/src/lib.word"),
        r#"use core_types::{BASE_OFFSET, Pair, bump_sum}

pub fn compute_score(x: i64, y: i64) -> i64
  req x >= 0 && x <= 100 && y >= 0 && y <= 100
  ens ret >= 10 && ret <= 220
{
  let p: Pair = Pair { a: x, b: y }
  let s: i64 = bump_sum(p.a, p.b)
  ret s + BASE_OFFSET
}

pub fn unused_dead_helper(z: i64) -> i64
  req z >= 0 && z <= 100
  ens ret == z + 1
{
  ret z + 1
}

pub fn agent_a_fn(k: i64) -> i64
  req k >= 0 && k <= 50
  ens ret == k + 5
{
  ret k + 5
}
"#,
    );

    // Agent B modifies a DIFFERENT fn in math-lib/src/lib.word AND adds a new source file in core-types!
    write_file(
        &agent_b.join("crates/math-lib/src/lib.word"),
        r#"use core_types::{BASE_OFFSET, Pair, bump_sum}

pub fn compute_score(x: i64, y: i64) -> i64
  req x >= 0 && x <= 100 && y >= 0 && y <= 100
  ens ret >= 10 && ret <= 220
{
  let p: Pair = Pair { a: x, b: y }
  let s: i64 = bump_sum(p.a, p.b)
  ret s + BASE_OFFSET
}

pub fn unused_dead_helper(z: i64) -> i64
  req z >= 0 && z <= 100
  ens ret == z + 2
{
  ret z + 2
}
"#,
    );
    write_file(
        &agent_b.join("crates/core-types/src/extra.word"),
        r#"pub fn extra_helper(x: i64) -> i64
  req x >= 0 && x <= 100
  ens ret == x + x
{
  ret x + x
}
"#,
    );

    let mut merge = Command::new(wordc_bin());
    merge.args([
        "ws",
        "parallel-merge",
        base.to_str().unwrap(),
        agent_a.to_str().unwrap(),
        agent_b.to_str().unwrap(),
        "-o",
        merged.to_str().unwrap(),
        "--format=agent",
    ]);
    let denied = merge.output().unwrap();
    assert_eq!(denied.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&denied.stdout).contains("E_SPEC_WEAKENED"));
    assert!(!merged.exists());
    let ok_merge = merge
        .arg("--allow-contract-weakening")
        .output()
        .expect("run ws parallel-merge");
    assert_eq!(
        ok_merge.status.code(),
        Some(0),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&ok_merge.stdout),
        String::from_utf8_lossy(&ok_merge.stderr)
    );
    let ok_out = String::from_utf8_lossy(&ok_merge.stdout);
    assert!(
        ok_out.contains("agent_b:math-lib:unused_dead_helper"),
        "{ok_out}"
    );
    assert!(
        ok_out.contains("\"status\": \"merged_and_proven\""),
        "got: {}",
        ok_out
    );
    assert!(merged.join("crates/core-types/src/extra.word").is_file());
    let merged_math = fs::read_to_string(merged.join("crates/math-lib/src/lib.word")).unwrap();
    assert!(merged_math.contains("agent_a_fn") && merged_math.contains("ret z + 2"));

    // Now test same-symbol conflict -> MUST exit 1 with E_MERGE_CONFLICT + file:symbol!
    write_file(
        &agent_a.join("crates/math-lib/src/lib.word"),
        r#"use core_types::{BASE_OFFSET, Pair, bump_sum}

pub fn compute_score(x: i64, y: i64) -> i64
  req x >= 0 && x <= 100 && y >= 0 && y <= 100
  ens ret >= 10 && ret <= 220
{
  let p: Pair = Pair { a: x, b: y }
  let s: i64 = bump_sum(p.a, p.b)
  ret s + BASE_OFFSET
}

pub fn unused_dead_helper(z: i64) -> i64
  req z >= 0 && z <= 100
  ens ret == z + 3
{
  ret z + 3
}
"#,
    );
    let merged_conflict = dir.join("merged_conflict");
    let conflict = Command::new(wordc_bin())
        .args([
            "ws",
            "parallel-merge",
            base.to_str().unwrap(),
            agent_a.to_str().unwrap(),
            agent_b.to_str().unwrap(),
            "-o",
            merged_conflict.to_str().unwrap(),
            "--format=agent",
        ])
        .output()
        .expect("run conflicting ws parallel-merge");
    assert_eq!(conflict.status.code(), Some(1));
    let c_out = String::from_utf8_lossy(&conflict.stdout);
    assert!(
        c_out.contains("\"code\": \"E_MERGE_CONFLICT\""),
        "got: {}",
        c_out
    );
    assert!(
        c_out.contains("crates/math-lib/src/lib.word:unused_dead_helper"),
        "expected file:symbol in conflicts, got: {}",
        c_out
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_single_file_parallel_merge_and_parse_vs_proof_exit_codes() {
    let dir = temp_dir("single_merge_codes");
    let base = dir.join("base.word");
    let a = dir.join("a.word");
    let b = dir.join("b.word");
    let out = dir.join("merged.word");

    write_file(
        &base,
        r#"fn f1(x: i64) -> i64
  req x >= 0 && x <= 10
  ens ret >= 0
{
  ret x
}

fn f2(y: i64) -> i64
  req y >= 0 && y <= 10
  ens ret >= 0
{
  ret y
}
"#,
    );
    write_file(
        &a,
        r#"fn f1(x: i64) -> i64
  req x >= 0 && x <= 10
  ens ret >= 1
{
  ret x + 1
}

fn f2(y: i64) -> i64
  req y >= 0 && y <= 10
  ens ret >= 0
{
  ret y
}
"#,
    );
    write_file(
        &b,
        r#"fn f1(x: i64) -> i64
  req x >= 0 && x <= 10
  ens ret >= 0
{
  ret x
}

fn f2(y: i64) -> i64
  req y >= 0 && y <= 10
  ens ret >= 2
{
  ret y + 2
}
"#,
    );

    let m = Command::new(wordc_bin())
        .current_dir(&dir)
        .args([
            "parallel-merge",
            base.to_str().unwrap(),
            a.to_str().unwrap(),
            b.to_str().unwrap(),
            "-o",
            out.to_str().unwrap(),
            "--format=agent",
        ])
        .output()
        .expect("run single-file parallel-merge");
    assert_eq!(
        m.status.code(),
        Some(0),
        "stdout: {}",
        String::from_utf8_lossy(&m.stdout)
    );
    let m_out = String::from_utf8_lossy(&m.stdout);
    assert!(
        m_out.contains("\"status\": \"merged_and_proven\""),
        "got: {}",
        m_out
    );

    // Parse error -> exit 2 with RFC 8259 escaped JSON
    let parse_bad = dir.join("bad_syntax.word");
    write_file(&parse_bad, "fn broken(\"unterminated");
    let p_res = Command::new(wordc_bin())
        .args(["verify", parse_bad.to_str().unwrap(), "--format=agent"])
        .output()
        .expect("run parse error verify");
    assert_eq!(p_res.status.code(), Some(2));
    let p_out = String::from_utf8_lossy(&p_res.stdout);
    assert!(
        p_out.contains("\"ok\": false") && p_out.contains("\"code\": \"E_PARSE\""),
        "got: {}",
        p_out
    );
    // Ensure zero raw unescaped control chars in single-line JSON output
    let trimmed = p_out.trim();
    assert!(
        !trimmed.chars().any(|c| (c as u32) < 0x20),
        "unescaped control char in JSON: {:?}",
        trimmed
    );

    // Proof error -> exit 1
    let proof_bad = dir.join("bad_proof.word");
    write_file(&proof_bad, "fn bad_div(x: i64) -> i64 { ret 10 / x }");
    let pr_res = Command::new(wordc_bin())
        .args([
            "verify",
            proof_bad.to_str().unwrap(),
            "--format=agent",
            "--no-cache",
        ])
        .output()
        .expect("run proof error verify");
    assert_eq!(pr_res.status.code(), Some(1));
    let pr_out = String::from_utf8_lossy(&pr_res.stdout);
    assert!(
        pr_out.contains("\"ok\": false") && pr_out.contains("E_DIV_BY_ZERO"),
        "got: {}",
        pr_out
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_ws_verify_single_crate_filter_and_transitive_audit_violation() {
    let dir = temp_dir("ws_filter_transitive");
    create_sample_workspace(&dir);

    // `ws verify --crate=math-lib` should verify only core-types + math-lib (2 crates)
    let sub = Command::new(wordc_bin())
        .args([
            "ws",
            "verify",
            dir.to_str().unwrap(),
            "--crate=math-lib",
            "--format=agent",
            "--no-cache",
        ])
        .output()
        .expect("run ws verify --crate=math-lib");
    assert_eq!(sub.status.code(), Some(0));
    let sub_out = String::from_utf8_lossy(&sub.stdout);
    assert!(
        sub_out.contains("\"crates_verified\": 2"),
        "got: {}",
        sub_out
    );

    // Now make pure `math-lib` depend on `io-svc` and call `log_value` -> transitive `io` violation!
    write_file(
        &dir.join("crates/math-lib/Word.toml"),
        r#"[package]
name = "math-lib"
kind = "lib"
targets = ["linux-x64"]
allowed_effects = []
deps = ["core-types", "io-svc"]
"#,
    );
    write_file(
        &dir.join("crates/math-lib/src/lib.word"),
        r#"use io_svc::log_value

pub fn compute_score(x: i64, y: i64) -> i64
  req x >= 0 && x <= 100 && y >= 0 && y <= 100
  ens ret >= 10 && ret <= 220
{
  ret log_value(x)
}
"#,
    );

    let audit = Command::new(wordc_bin())
        .args(["ws", "audit", dir.to_str().unwrap(), "--format=agent"])
        .output()
        .expect("run transitive ws audit");
    assert_eq!(
        audit.status.code(),
        Some(3),
        "stdout: {}",
        String::from_utf8_lossy(&audit.stdout)
    );
    let a_out = String::from_utf8_lossy(&audit.stdout);
    assert!(
        a_out.contains("\"code\": \"E_CAP_BUDGET_EXCEEDED\""),
        "got: {}",
        a_out
    );
    assert!(
        a_out.contains("\"via_callee\": \"io-svc::io_svc__log_value\""),
        "expected transitive callee provenance, got: {}",
        a_out
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_ws_build_apple_macos_arm64_preserves_uncalled_pub_fn_and_lib_crate() {
    let dir = temp_dir("ws_apple_pub_fn");
    write_file(
        &dir.join("Word.toml"),
        r#"[workspace]
members = ["crates/*"]
"#,
    );
    // Pure library crate with multiple pub fns + a private dead fn
    write_file(
        &dir.join("crates/apple-core/Word.toml"),
        r#"[package]
name = "apple-core"
kind = "lib"
targets = ["macos-arm64", "ios-arm64"]
allowed_effects = []
"#,
    );
    write_file(
        &dir.join("crates/apple-core/src/lib.word"),
        r#"pub const MAGIC_NUM: i64 = 7

fn dead_private_helper(x: i64) -> i64
  req x >= 0 && x <= 10
  ens ret == x + 1
{
  ret x + 1
}

pub fn exported_add(a: i64, b: i64) -> i64
  req a >= 0 && a <= 100 && b >= 0 && b <= 100
  ens ret == a + b + 7
{
  ret a + b + MAGIC_NUM
}

pub fn exported_uncalled_api(n: i64) -> i64
  req n >= 0 && n <= 100
  ens ret == n * 2
{
  ret n + n
}
"#,
    );

    // 1. Auto-fallback build for lib-only workspace on macos-arm64,ios-arm64
    let lib_out = dir.join("dist_lib");
    let lib_build = Command::new(wordc_bin())
        .args([
            "ws",
            "build",
            dir.to_str().unwrap(),
            "--target=macos-arm64,ios-arm64",
            "-o",
            lib_out.to_str().unwrap(),
            "--format=agent",
        ])
        .output()
        .expect("run ws build apple lib fallback");
    assert_eq!(
        lib_build.status.code(),
        Some(0),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&lib_build.stdout),
        String::from_utf8_lossy(&lib_build.stderr)
    );
    let lib_json = String::from_utf8_lossy(&lib_build.stdout);
    assert!(lib_json.contains("\"ok\": true"), "got: {}", lib_json);
    assert!(
        lib_json.contains("\"dce_removed_fns\": 1"),
        "expected only dead_private_helper removed, got: {}",
        lib_json
    );

    let mac_o = fs::read(lib_out.join("apple-core.macos.arm64.o")).expect("read macos .o");
    assert_eq!(
        &mac_o[0..4],
        &0xFEED_FACFu32.to_le_bytes(),
        "valid Mach-O 64 magic"
    );
    assert!(
        mac_o
            .windows(b"_apple_core__exported_add\0".len())
            .any(|w| w == b"_apple_core__exported_add\0"),
        "Mach-O .o must export _apple_core__exported_add"
    );
    assert!(
        mac_o
            .windows(b"_apple_core__exported_uncalled_api\0".len())
            .any(|w| w == b"_apple_core__exported_uncalled_api\0"),
        "Mach-O .o must preserve uncalled _apple_core__exported_uncalled_api"
    );
    assert!(
        !mac_o
            .windows(b"_apple_core__dead_private_helper\0".len())
            .any(|w| w == b"_apple_core__dead_private_helper\0"),
        "Mach-O .o must still DCE dead private helper"
    );

    let mac_h =
        fs::read_to_string(lib_out.join("apple-core.macos.arm64.h")).expect("read macos .h");
    assert!(
        mac_h.contains("apple_core__exported_add"),
        "header missing exported_add: {}",
        mac_h
    );
    assert!(
        mac_h.contains("apple_core__exported_uncalled_api"),
        "header missing exported_uncalled_api: {}",
        mac_h
    );
    assert!(
        mac_h.contains("apple_core__MAGIC_NUM"),
        "header missing MAGIC_NUM: {}",
        mac_h
    );

    let ios_o = fs::read(lib_out.join("apple-core.ios.arm64.o")).expect("read ios .o");
    assert_eq!(&ios_o[0..4], &0xFEED_FACFu32.to_le_bytes());

    // 2. Also add a `bin` crate with `main` AND an uncalled `pub fn`, verify BOTH are preserved in macos-arm64 .o & .h!
    write_file(
        &dir.join("crates/apple-app/Word.toml"),
        r#"[package]
name = "apple-app"
kind = "bin"
targets = ["macos-arm64"]
allowed_effects = []
deps = ["apple-core"]
"#,
    );
    write_file(
        &dir.join("crates/apple-app/src/main.word"),
        r#"use apple_core::exported_add

pub fn swift_bridge_callback(x: i64) -> i64
  req x >= 0 && x <= 50
  ens ret == x + 10
{
  ret x + 10
}

pub fn main() -> i64 {
  ret exported_add(10, 25)
}
"#,
    );

    let bin_out = dir.join("dist_bin");
    let bin_build = Command::new(wordc_bin())
        .args([
            "ws",
            "build",
            dir.to_str().unwrap(),
            "--crate=apple-app",
            "--target=macos-arm64",
            "-o",
            bin_out.to_str().unwrap(),
            "--format=agent",
        ])
        .output()
        .expect("run ws build apple bin");
    assert_eq!(
        bin_build.status.code(),
        Some(0),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&bin_build.stdout),
        String::from_utf8_lossy(&bin_build.stderr)
    );
    let bin_o = fs::read(&bin_out).expect("read bin macos .o");
    assert!(
        bin_o.windows(b"_main\0".len()).any(|w| w == b"_main\0"),
        "bin .o must export _main"
    );
    assert!(
        bin_o
            .windows(b"_apple_app__swift_bridge_callback\0".len())
            .any(|w| w == b"_apple_app__swift_bridge_callback\0"),
        "bin .o must preserve uncalled pub fn _apple_app__swift_bridge_callback"
    );
    assert!(
        bin_o
            .windows(b"_apple_core__exported_uncalled_api\0".len())
            .any(|w| w == b"_apple_core__exported_uncalled_api\0"),
        "bin .o must preserve dependency pub fn _apple_core__exported_uncalled_api"
    );
    let mut bin_h_path = bin_out.clone();
    bin_h_path.set_extension("h");
    let bin_h = fs::read_to_string(&bin_h_path).expect("read bin .h");
    assert!(
        bin_h.contains("apple_app__swift_bridge_callback"),
        "bin .h missing pub fn: {}",
        bin_h
    );
    assert!(
        bin_h.contains("main(void)"),
        "bin .h missing main: {}",
        bin_h
    );

    // 3. Explicit --crate=<lib> on macos-arm64 succeeds even when a bin crate exists!
    let explicit_lib_out = dir.join("dist_explicit_lib.o");
    let explicit_lib = Command::new(wordc_bin())
        .args([
            "ws",
            "build",
            dir.to_str().unwrap(),
            "--crate=apple-core",
            "--target=macos-arm64",
            "-o",
            explicit_lib_out.to_str().unwrap(),
            "--format=agent",
        ])
        .output()
        .expect("run explicit lib build");
    assert_eq!(
        explicit_lib.status.code(),
        Some(0),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&explicit_lib.stdout),
        String::from_utf8_lossy(&explicit_lib.stderr)
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_ws_parallel_merge_verifies_all_8_targets_and_eff_comments() {
    let dir = temp_dir("ws_merge_8targets");
    let base = dir.join("base");
    let agent_a = dir.join("agent_a");
    let agent_b = dir.join("agent_b");

    // 1. Multi-target crate declaring BOTH linux-x64 and macos-arm64 where Agent A introduces
    //    `hw.rdtsc` (valid on linux-x64, FORBIDDEN on macos-arm64!) -> MUST fail verification!
    for d in [&base, &agent_a, &agent_b] {
        write_file(
            &d.join("Word.toml"),
            r#"[workspace]
members = ["crates/*"]
"#,
        );
        write_file(
            &d.join("crates/multi/Word.toml"),
            r#"[package]
name = "multi"
kind = "lib"
targets = ["linux-x64", "macos-arm64"]
allowed_effects = ["io", "hw"]
"#,
        );
        write_file(
            &d.join("crates/multi/src/lib.word"),
            r#"pub fn f1(x: i64) -> i64
  req x >= 0 && x <= 100
  ens ret == x + 1
{
  ret x + 1
}

pub fn f2(y: i64) -> i64
  req y >= 0 && y <= 100
  ens ret == y + 2
{
  ret y + 2
}
"#,
        );
    }

    // Agent A modifies f1 to call io.println (with `//` line comments after `eff { io }` too!)
    write_file(
        &agent_a.join("crates/multi/src/lib.word"),
        r#"pub fn f1(x: i64) -> i64
  eff { io, hw } // line comment after eff
  // another comment before req
  req x >= 0 && x <= 100
  ens ret == x + 1
{
  io.println(x)
  let t = hw.rdtsc()
  ret x + 1
}

pub fn f2(y: i64) -> i64
  req y >= 0 && y <= 100
  ens ret == y + 2
{
  ret y + 2
}
"#,
    );
    // Agent B modifies f2 cleanly
    write_file(
        &agent_b.join("crates/multi/src/lib.word"),
        r#"pub fn f1(x: i64) -> i64
  req x >= 0 && x <= 100
  ens ret == x + 1
{
  ret x + 1
}

pub fn f2(y: i64) -> i64
  req y >= 0 && y <= 100
  ens ret == y + 3
{
  ret y + 3
}
"#,
    );

    let merged_fail = dir.join("merged_fail");
    let fail_res = Command::new(wordc_bin())
        .args([
            "ws",
            "parallel-merge",
            base.to_str().unwrap(),
            agent_a.to_str().unwrap(),
            agent_b.to_str().unwrap(),
            "-o",
            merged_fail.to_str().unwrap(),
            "--target=all",
            "--format=agent",
        ])
        .output()
        .expect("run ws parallel-merge secondary target fail");
    assert_eq!(
        fail_res.status.code(),
        Some(1),
        "expected failure on secondary target macos-arm64! stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&fail_res.stdout),
        String::from_utf8_lossy(&fail_res.stderr)
    );
    let fail_out = String::from_utf8_lossy(&fail_res.stdout);
    assert!(
        fail_out.contains("E_TARGET_UNSUPPORTED") && fail_out.contains("macos-arm64"),
        "expected E_TARGET_UNSUPPORTED on macos-arm64, got: {}",
        fail_out
    );
    assert!(!merged_fail.exists());
    for d in [&base, &agent_a, &agent_b] {
        let manifest = d.join("crates/multi/Word.toml");
        let linux = fs::read_to_string(&manifest)
            .unwrap()
            .replace(", \"macos-arm64\"", "");
        write_file(&manifest, &linux);
    }
    let linux_out = dir.join("merged_linux");
    let linux = Command::new(wordc_bin())
        .args(["ws", "parallel-merge"])
        .args([&base, &agent_a, &agent_b])
        .arg("-o")
        .arg(&linux_out)
        .arg("--allow-contract-weakening")
        .output()
        .unwrap();
    assert!(linux.status.success(), "{linux:?}");
    let merged_src = fs::read_to_string(linux_out.join("crates/multi/src/lib.word")).unwrap();
    assert!(
        merged_src.contains("io.println(x)") && merged_src.contains("ret y + 3"),
        "eff comment must not truncate merged fn body! got:\n{}",
        merged_src
    );

    // 2. Now restrict crate targets to `["windows-x64", "linux-arm64"]` (neither was in the old 3-target list!)
    //    and make Agent A's edit pure -> MUST verify on BOTH targets and return merged_and_proven!
    for d in [&base, &agent_a, &agent_b] {
        write_file(
            &d.join("crates/multi/Word.toml"),
            r#"[package]
name = "multi"
kind = "lib"
targets = ["windows-x64", "linux-arm64"]
allowed_effects = []
"#,
        );
    }
    write_file(
        &agent_a.join("crates/multi/src/lib.word"),
        r#"pub fn f1(x: i64) -> i64
  req x >= 0 && x <= 100
  ens ret == x + 5
{
  ret x + 5
}

pub fn f2(y: i64) -> i64
  req y >= 0 && y <= 100
  ens ret == y + 2
{
  ret y + 2
}
"#,
    );

    let merged_ok = dir.join("merged_ok");
    let ok_res = Command::new(wordc_bin())
        .args([
            "ws",
            "parallel-merge",
            base.to_str().unwrap(),
            agent_a.to_str().unwrap(),
            agent_b.to_str().unwrap(),
            "-o",
            merged_ok.to_str().unwrap(),
            "--allow-contract-weakening",
            "--format=agent",
        ])
        .output()
        .expect("run ws parallel-merge windows+arm64");
    assert_eq!(
        ok_res.status.code(),
        Some(0),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&ok_res.stdout),
        String::from_utf8_lossy(&ok_res.stderr)
    );
    let ok_out = String::from_utf8_lossy(&ok_res.stdout);
    assert!(
        ok_out.contains("\"status\": \"merged_and_proven\""),
        "got: {}",
        ok_out
    );
    assert!(ok_out.contains("\"crates_verified\": 1"), "got: {}", ok_out);

    for d in [&base, &agent_a, &agent_b] {
        write_file(
            &d.join("crates/multi/Word.toml"),
            r#"[package]
name = "multi"
kind = "lib"
targets = []
allowed_effects = []
"#,
        );
    }
    let merged_zero = dir.join("merged_zero");
    let zero_res = Command::new(wordc_bin())
        .args([
            "ws",
            "parallel-merge",
            base.to_str().unwrap(),
            agent_a.to_str().unwrap(),
            agent_b.to_str().unwrap(),
            "-o",
            merged_zero.to_str().unwrap(),
            "--format=agent",
        ])
        .output()
        .expect("run ws parallel-merge zero targets");
    assert_eq!(
        zero_res.status.code(),
        Some(2),
        "expected fail-closed exit 2 for 0-target crate! stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&zero_res.stdout),
        String::from_utf8_lossy(&zero_res.stderr)
    );
    let zero_out = String::from_utf8_lossy(&zero_res.stdout);
    assert!(
        zero_out.contains("E_MANIFEST_PARSE") && zero_out.contains("targets"),
        "got: {}",
        zero_out
    );
    assert!(zero_out.contains("\"ok\": false"), "got: {}", zero_out);
    assert!(!merged_zero.exists());

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_space_separated_format_agent_parse_line_col_and_inspect_human() {
    let dir = temp_dir("opus4_cli_polish");

    // 1. Space-separated `--format agent` on unknown flag (single-file AND ws) MUST emit valid JSON!
    let bad_single = Command::new(wordc_bin())
        .args(["verify", "foo.word", "--bogus-unknown", "--format", "agent"])
        .output()
        .expect("run single-file unknown flag with --format agent");
    assert_eq!(bad_single.status.code(), Some(2));
    let bs_out = String::from_utf8_lossy(&bad_single.stdout);
    assert!(
        bs_out.contains("\"ok\": false") && bs_out.contains("\"code\": \"E_CLI_USAGE\""),
        "got: {}",
        bs_out
    );

    let bad_ws = Command::new(wordc_bin())
        .args(["ws", "verify", "--bogus-ws-flag", "--format", "agent"])
        .output()
        .expect("run ws unknown flag with --format agent");
    assert_eq!(bad_ws.status.code(), Some(2));
    let bw_out = String::from_utf8_lossy(&bad_ws.stdout);
    assert!(
        bw_out.contains("\"ok\": false") && bw_out.contains("\"code\": \"E_CLI_USAGE\""),
        "got: {}",
        bw_out
    );

    // Unknown target error must mention all 8 targets (including macos-arm64 & windows-x64)
    let bad_target = Command::new(wordc_bin())
        .args(["ws", "verify", "--target=bogus-arch", "--format", "agent"])
        .output()
        .expect("run ws unknown target");
    assert_eq!(bad_target.status.code(), Some(2));
    let bt_out = String::from_utf8_lossy(&bad_target.stdout);
    assert!(
        bt_out.contains("macos-arm64")
            && bt_out.contains("windows-x64")
            && bt_out.contains("ios-arm64"),
        "expected 8-target hint, got: {}",
        bt_out
    );

    // 2. Parse error MUST populate non-null `line` and `col` + actionable `fix_hint` in JSON!
    let parse_bad = dir.join("syntax_err.word");
    write_file(
        &parse_bad,
        "fn ok_line() -> i64 {\n  ret 1\n}\nfn broken( { !!!\n",
    );
    let pe = Command::new(wordc_bin())
        .args(["verify", parse_bad.to_str().unwrap(), "--format", "agent"])
        .output()
        .expect("run parse error");
    assert_eq!(pe.status.code(), Some(2));
    let pe_out = String::from_utf8_lossy(&pe.stdout);
    assert!(pe_out.contains("\"code\": \"E_PARSE\""), "got: {}", pe_out);
    assert!(
        pe_out.contains("\"line\": 4"),
        "expected non-null line: 4, got: {}",
        pe_out
    );
    assert!(
        !pe_out.contains("\"col\": null"),
        "expected non-null col, got: {}",
        pe_out
    );
    assert!(
        !pe_out.contains("\"fix_hint\": null"),
        "expected non-null fix_hint, got: {}",
        pe_out
    );

    // 3. `inspect --format=human` prints human-readable contract summary (not raw JSON!)
    let good = dir.join("contract.word");
    write_file(
        &good,
        r#"pub const LIMIT: i64 = 100
pub struct Vec2 { x: i64, y: i64 }
pub fn clamp_add(a: i64, b: i64) -> i64
  req a >= 0 && a <= 50 && b >= 0 && b <= 50
  ens ret == a + b
{
  ret a + b
}
"#,
    );
    let hum = Command::new(wordc_bin())
        .args(["inspect", good.to_str().unwrap(), "--format=human"])
        .output()
        .expect("run inspect --format=human");
    assert_eq!(
        hum.status.code(),
        Some(0),
        "stderr: {}",
        String::from_utf8_lossy(&hum.stderr)
    );
    let hum_out = String::from_utf8_lossy(&hum.stdout);
    assert!(
        hum_out.contains("CONTRACT SUMMARY"),
        "expected human summary header, got: {}",
        hum_out
    );
    assert!(
        hum_out.contains("pub fn clamp_add("),
        "expected fn signature, got: {}",
        hum_out
    );
    assert!(
        hum_out.contains("pub const LIMIT: i64 = 100"),
        "expected const, got: {}",
        hum_out
    );
    assert!(
        hum_out.contains("pub struct Vec2"),
        "expected struct, got: {}",
        hum_out
    );
    assert!(
        !hum_out.trim_start().starts_with('{'),
        "human mode must not emit raw JSON: {}",
        hum_out
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_inspect_unreadable_dir_exits_4_and_ignores_symlink_loop() {
    use std::os::unix::fs::{symlink, PermissionsExt};

    let dir = temp_dir("inspect_unreadable_and_symlink");

    // 1. Unreadable directory (`chmod 000`) MUST fail-closed with E_IO and exit 4 (NEVER exit 0!)
    let unreadable = dir.join("no_read");
    fs::create_dir_all(&unreadable).expect("create unreadable dir");
    fs::set_permissions(&unreadable, fs::Permissions::from_mode(0o000)).expect("chmod 000");

    let res = Command::new(wordc_bin())
        .args(["inspect", unreadable.to_str().unwrap()])
        .output()
        .expect("run wordc inspect on unreadable dir");

    // Restore perms immediately so cleanup always succeeds even if assertions fail.
    let _ = fs::set_permissions(&unreadable, fs::Permissions::from_mode(0o755));

    assert_eq!(
        res.status.code(),
        Some(4),
        "unreadable dir must exit 4! stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&res.stdout),
        String::from_utf8_lossy(&res.stderr)
    );
    let out = String::from_utf8_lossy(&res.stdout);
    assert!(
        out.contains("\"ok\": false") && out.contains("\"code\": \"E_IO\""),
        "expected JSON E_IO error, got: {}",
        out
    );

    // 2. Self-referential symlink loop inside an inspectable directory MUST NOT hang!
    let loop_dir = dir.join("loop_dir");
    fs::create_dir_all(&loop_dir).expect("create loop_dir");
    write_file(
        &loop_dir.join("ok.word"),
        "pub fn one() -> i64\n  ens ret == 1\n{\n  ret 1\n}\n",
    );
    symlink(&loop_dir, loop_dir.join("self_link")).expect("create self symlink");

    let loop_res = Command::new(wordc_bin())
        .args(["inspect", loop_dir.to_str().unwrap()])
        .output()
        .expect("run wordc inspect with symlink loop");
    assert_eq!(
        loop_res.status.code(),
        Some(0),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&loop_res.stdout),
        String::from_utf8_lossy(&loop_res.stderr)
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_parallel_merge_header_deletion_does_not_corrupt_prefix_match() {
    let dir = temp_dir("merge_header_prefix");
    let base = dir.join("base.word");
    let a = dir.join("a.word");
    let b = dir.join("b.word");
    let merged = dir.join("merged.word");

    // `use math::foo_extra` appears BEFORE `use math::foo` so naive `replacen("use math::foo", "", 1)`
    // would corrupt `use math::foo_extra` into `_extra`!
    write_file(
        &base,
        r#"use math::foo_extra
use math::foo

pub fn f1(x: i64) -> i64
  req x >= 0 && x <= 10
  ens ret == x + 1
{
  ret x + 1
}

pub fn f2(y: i64) -> i64
  req y >= 0 && y <= 10
  ens ret == y + 2
{
  ret y + 2
}
"#,
    );
    // Agent A deletes `use math::foo` and edits f1
    write_file(
        &a,
        r#"use math::foo_extra

pub fn f1(x: i64) -> i64
  req x >= 0 && x <= 10
  ens ret == x + 3
{
  ret x + 3
}

pub fn f2(y: i64) -> i64
  req y >= 0 && y <= 10
  ens ret == y + 2
{
  ret y + 2
}
"#,
    );
    // Agent B keeps headers and edits f2
    write_file(
        &b,
        r#"use math::foo_extra
use math::foo

pub fn f1(x: i64) -> i64
  req x >= 0 && x <= 10
  ens ret == x + 1
{
  ret x + 1
}

pub fn f2(y: i64) -> i64
  req y >= 0 && y <= 10
  ens ret == y + 4
{
  ret y + 4
}
"#,
    );

    let res = Command::new(wordc_bin())
        .args([
            "parallel-merge",
            "--allow-contract-weakening",
            base.to_str().unwrap(),
            a.to_str().unwrap(),
            b.to_str().unwrap(),
            "-o",
            merged.to_str().unwrap(),
            "--format=agent",
        ])
        .output()
        .expect("run parallel-merge");
    assert_eq!(
        res.status.code(),
        Some(0),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&res.stdout),
        String::from_utf8_lossy(&res.stderr)
    );
    let merged_src = fs::read_to_string(&merged).expect("read merged.word");
    assert!(
        merged_src
            .lines()
            .any(|l| l.trim() == "use math::foo_extra"),
        "use math::foo_extra must remain intact! got:\n{}",
        merged_src
    );
    assert!(
        !merged_src.lines().any(|l| l.trim() == "use math::foo"),
        "use math::foo must be deleted! got:\n{}",
        merged_src
    );
    assert!(
        !merged_src.lines().any(|l| l.trim() == "_extra"),
        "prefix-matching line was corrupted! got:\n{}",
        merged_src
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_ws_parallel_merge_rejects_input_and_output_symlinks() {
    use std::os::unix::fs::symlink;

    let dir = temp_dir("ws_merge_symlinks");
    let base = dir.join("base");
    let agent_a = dir.join("agent_a");
    let agent_b = dir.join("agent_b");

    for d in [&base, &agent_a, &agent_b] {
        write_file(
            &d.join("Word.toml"),
            "[workspace]\nmembers = [\"crates/*\"]\n",
        );
        write_file(
            &d.join("crates/m/Word.toml"),
            "[package]\nname = \"m\"\nkind = \"lib\"\ntargets = [\"linux-x64\"]\n",
        );
        write_file(
            &d.join("crates/m/src/lib.word"),
            "pub fn f(x: i64) -> i64\n  req x >= 0 && x <= 10\n  ens ret == x + 1\n{\n  ret x + 1\n}\n",
        );
    }

    // 1. Symlink inside output destination (`dst`) MUST be rejected fail-closed (exit 4, E_IO)
    //    and MUST NOT overwrite the symlink target!
    let victim = dir.join("victim.txt");
    write_file(&victim, "DO_NOT_OVERWRITE");
    let out_symlink_dst = dir.join("out_symlink_dst");
    fs::create_dir_all(out_symlink_dst.join("crates/m/src")).expect("create out subdirs");
    symlink(&victim, out_symlink_dst.join("crates/m/src/lib.word")).expect("create dst symlink");

    let dst_res = Command::new(wordc_bin())
        .args([
            "ws",
            "parallel-merge",
            base.to_str().unwrap(),
            agent_a.to_str().unwrap(),
            agent_b.to_str().unwrap(),
            "-o",
            out_symlink_dst.to_str().unwrap(),
            "--format=agent",
        ])
        .output()
        .expect("run ws parallel-merge with symlink dst");
    assert_eq!(
        dst_res.status.code(),
        Some(4),
        "symlink dst must exit 4! stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&dst_res.stdout),
        String::from_utf8_lossy(&dst_res.stderr)
    );
    let dst_out = String::from_utf8_lossy(&dst_res.stdout);
    assert!(
        dst_out.contains("\"code\": \"E_IO\""),
        "expected E_IO, got: {}",
        dst_out
    );
    assert_eq!(
        fs::read_to_string(&victim).unwrap(),
        "DO_NOT_OVERWRITE",
        "symlink target file must not be overwritten!"
    );

    // 2. Symlink inside input tree MUST be rejected fail-closed (exit 4, E_IO)!
    let secret = dir.join("outside.word");
    write_file(&secret, "pub fn leak() -> i64 { ret 0 }\n");
    symlink(&secret, agent_a.join("crates/m/src/evil.word")).expect("create input symlink");

    let out_in_sym = dir.join("out_in_sym");
    let in_res = Command::new(wordc_bin())
        .args([
            "ws",
            "parallel-merge",
            base.to_str().unwrap(),
            agent_a.to_str().unwrap(),
            agent_b.to_str().unwrap(),
            "-o",
            out_in_sym.to_str().unwrap(),
            "--format=agent",
        ])
        .output()
        .expect("run ws parallel-merge with input symlink");
    assert_eq!(
        in_res.status.code(),
        Some(4),
        "input symlink must exit 4! stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&in_res.stdout),
        String::from_utf8_lossy(&in_res.stderr)
    );
    let in_out = String::from_utf8_lossy(&in_res.stdout);
    assert!(
        in_out.contains("\"code\": \"E_IO\""),
        "expected E_IO, got: {}",
        in_out
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_ws_inspect_human_resource_and_default_json_errors_and_header_collision() {
    let dir = temp_dir("inspect_res_json_header");

    // 1. `inspect --bogus` and `ws inspect --bogus` MUST emit JSON by default!
    let bad_ins = Command::new(wordc_bin())
        .args(["inspect", "--bogus"])
        .output()
        .expect("run inspect --bogus");
    assert_eq!(bad_ins.status.code(), Some(2));
    let bi_out = String::from_utf8_lossy(&bad_ins.stdout);
    assert!(
        bi_out.trim_start().starts_with('{')
            && bi_out.contains("\"ok\": false")
            && bi_out.contains("\"code\": \"E_CLI_USAGE\""),
        "inspect --bogus must emit JSON by default! got stdout: {}\nstderr: {}",
        bi_out,
        String::from_utf8_lossy(&bad_ins.stderr)
    );

    let bad_ws_ins = Command::new(wordc_bin())
        .args(["ws", "inspect", "--bogus"])
        .output()
        .expect("run ws inspect --bogus");
    assert_eq!(bad_ws_ins.status.code(), Some(2));
    let bwi_out = String::from_utf8_lossy(&bad_ws_ins.stdout);
    assert!(
        bwi_out.trim_start().starts_with('{')
            && bwi_out.contains("\"ok\": false")
            && bwi_out.contains("\"code\": \"E_CLI_USAGE\""),
        "ws inspect --bogus must emit JSON by default! got stdout: {}\nstderr: {}",
        bwi_out,
        String::from_utf8_lossy(&bad_ws_ins.stderr)
    );

    // 2. `ws inspect --format=human` MUST print `pub resource <name> [<states>]`!
    let ws_dir = dir.join("ws_res");
    write_file(
        &ws_dir.join("Word.toml"),
        "[workspace]\nmembers = [\"crates/*\"]\n",
    );
    write_file(
        &ws_dir.join("crates/rlib/Word.toml"),
        "[package]\nname = \"rlib\"\nkind = \"lib\"\n",
    );
    write_file(
        &ws_dir.join("crates/rlib/src/lib.word"),
        r#"pub resource FileHandle [Closed, Open]
pub fn id(x: i64) -> i64
  ens ret == x
{
  ret x
}
"#,
    );
    let hum = Command::new(wordc_bin())
        .args(["ws", "inspect", ws_dir.to_str().unwrap(), "--format=human"])
        .output()
        .expect("run ws inspect --format=human");
    assert_eq!(
        hum.status.code(),
        Some(0),
        "stderr: {}",
        String::from_utf8_lossy(&hum.stderr)
    );
    let hum_out = String::from_utf8_lossy(&hum.stdout);
    assert!(
        hum_out.contains("pub resource FileHandle [Closed, Open]"),
        "expected pub resource in ws inspect --format=human, got:\n{}",
        hum_out
    );

    // 3. `build --target=macos-arm64 -o out.h` MUST write C header to `out.h.h`
    //    instead of overwriting the Mach-O `.o` file at `out.h`!
    let src = dir.join("apple_mod.word");
    write_file(
        &src,
        "pub fn answer() -> i64\n  ens ret == 42\n{\n  ret 42\n}\n",
    );
    let out_h = dir.join("out.h");
    let bld = Command::new(wordc_bin())
        .args([
            "build",
            src.to_str().unwrap(),
            "--target=macos-arm64",
            "-o",
            out_h.to_str().unwrap(),
            "--format=agent",
        ])
        .output()
        .expect("run macos-arm64 build -o out.h");
    assert_eq!(
        bld.status.code(),
        Some(0),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&bld.stdout),
        String::from_utf8_lossy(&bld.stderr)
    );
    let obj_bytes = fs::read(&out_h).expect("read out.h Mach-O");
    assert!(
        obj_bytes.starts_with(&[0xcf, 0xfa, 0xed, 0xfe]),
        "out.h must still be a Mach-O 64-bit object (not overwritten by C header!)"
    );
    let sibling_hh = dir.join("out.h.h");
    let hh_src = fs::read_to_string(&sibling_hh).expect("read out.h.h");
    assert!(
        hh_src.contains("answer(void)"),
        "expected C header in out.h.h, got:\n{}",
        hh_src
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_ir_subcommand_outputs_verified_ssa_ir() {
    let dir = temp_dir("ir_subcmd");
    let valid = dir.join("ir_sample.word");
    write_file(
        &valid,
        r#"pub fn add_pair(a: i64, b: i64) -> i64 {
  ret wrapping_add(a, b)
}

pub fn main() -> i64 {
  let x: i64 = 20 + 22
  ret x
}
"#,
    );

    let opt = Command::new(wordc_bin())
        .args(["ir", valid.to_str().unwrap()])
        .output()
        .expect("run wordc ir");
    assert_eq!(
        opt.status.code(),
        Some(0),
        "stderr: {}",
        String::from_utf8_lossy(&opt.stderr)
    );
    let opt_out = String::from_utf8_lossy(&opt.stdout);
    assert!(opt_out.contains("entry @main"), "got:\n{}", opt_out);
    assert!(opt_out.contains("pub fn @add_pair("), "got:\n{}", opt_out);
    assert!(
        opt_out.contains("pub fn @main() -> i64 [leaf_const_ret=42]"),
        "got:\n{}",
        opt_out
    );
    assert!(opt_out.contains("bb0:"), "got:\n{}", opt_out);

    let unopt = Command::new(wordc_bin())
        .args(["ir", valid.to_str().unwrap(), "--no-opt"])
        .output()
        .expect("run wordc ir --no-opt");
    assert_eq!(
        unopt.status.code(),
        Some(0),
        "stderr: {}",
        String::from_utf8_lossy(&unopt.stderr)
    );
    let unopt_out = String::from_utf8_lossy(&unopt.stdout);
    assert!(
        unopt_out.contains("pub fn @main() -> i64 {"),
        "got:\n{}",
        unopt_out
    );
    assert!(
        unopt_out.contains("add "),
        "expected unoptimized add inst, got:\n{}",
        unopt_out
    );

    let invalid = dir.join("ir_invalid.word");
    write_file(&invalid, "fn broken( { !!!");
    let bad = Command::new(wordc_bin())
        .args(["ir", invalid.to_str().unwrap()])
        .output()
        .expect("run wordc ir invalid");
    assert_eq!(bad.status.code(), Some(2));

    let _ = fs::remove_dir_all(&dir);
}

fn repo_example(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples")
        .join(name)
}

fn wordc_in(dir: &Path, args: &[&str]) -> (Option<i32>, String, String) {
    let out = Command::new(wordc_bin())
        .current_dir(dir)
        .args(args)
        .output()
        .expect("run wordc");
    (
        out.status.code(),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

#[test]
fn duplicate_loop_rank_has_its_own_diagnostic() {
    let dir = temp_dir("duplicate_dec");
    write_file(
        &dir.join("input.word"),
        "fn f() { let i = 0; while i < 1 dec 0\n    dec 1 - i { i = i + 1; } }",
    );
    let (code, out, _) = wordc_in(
        &dir,
        &["verify", "input.word", "--format=agent", "--no-cache"],
    );
    assert_eq!(code, Some(2), "{out}");
    assert!(out.contains("\"code\": \"E_DUPLICATE_DEC\""), "{out}");
    assert!(out.contains("\"line\": 2, \"col\": 5"), "{out}");
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn loop_replay_resolves_shadowed_bindings_and_requires_reachable_edges() {
    let dir = temp_dir("loop_replay");
    let check = |guard: &str, step: &str, property: &str, expected: i32| {
        let source = format!(
            "fn f(n: i64) req n >= 1 {{ let i = 0; if n > 0 {{ let i = 1;\n    while {guard} {{ {step} }} }} }}"
        );
        write_file(&dir.join("input.word"), &source);
        write_file(
            &dir.join("old.tsv"),
            &format!("input.word\t2\t5\t1\t{property}\n"),
        );
        let output = Command::new(wordc_bin())
            .current_dir(&dir)
            .env("WORD_LOOP_REPLAY", "old.tsv")
            .args(["verify", "input.word", "--format=agent", "--no-cache"])
            .output()
            .unwrap();
        let out = String::from_utf8(output.stdout).unwrap();
        let err = String::from_utf8(output.stderr).unwrap();
        assert_eq!(output.status.code(), Some(expected), "{out} {err}");
        assert_eq!(
            err.matches("word3-replay\t").count(),
            usize::from(expected == 0),
            "{err}"
        );
        assert_eq!(out.contains("E_SHADOW_REPLAY"), expected != 0, "{out}");
    };
    check("i < n", "i = i + 1", "inv\ti >= 1", 0);
    check("i < n", "i = i + 1", "inv\ti == 0", 1);
    check("i < n", "i = i + 1", "dec\tn - i", 0);
    check("i < 1", "i = i + 1", "dec\ti", 1);
    check("i < n", "if i < n { ret; } i = i + 1", "dec\ti", 1);
    fs::remove_dir_all(dir).unwrap();
}

fn showcase_path() -> String {
    repo_example("v3_phase2_showcase.word")
        .to_string_lossy()
        .into_owned()
}

#[test]
fn test_showcase_verifies_and_inspects_with_generics_drops_and_externs() {
    let dir = temp_dir("v3_verify");
    let src = showcase_path();
    let (code, out, err) = wordc_in(&dir, &["verify", &src, "--format=agent", "--no-cache"]);
    assert_eq!(code, Some(0), "{}{}", out, err);
    assert!(
        out.contains("\"status\": \"proven\"") && out.contains("\"warnings\": []"),
        "{}",
        out
    );

    let (code, out, _) = wordc_in(&dir, &["inspect", &src]);
    assert_eq!(code, Some(0));
    for needle in [
        "\"type_params\": [\"A\", \"B\"]",
        "\"drops\": [{\"type\": \"Tracer\"",
        "\"name\": \"sqrt\", \"pub\": false, \"abi\": \"C\"",
        "\"inout total: i64\"",
        "\"extern_c\": true",
    ] {
        assert!(out.contains(needle), "missing {} in {}", needle, out);
    }
    let (_, human, _) = wordc_in(&dir, &["inspect", &src, "--format=human"]);
    assert!(
        human.contains("fn pick<T>(") && human.contains("drop Tracer(self) eff {ffi}"),
        "{}",
        human
    );
    let _ = fs::remove_dir_all(&dir);
}

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
#[test]
fn test_showcase_run_links_libsystem_and_drops_in_order() {
    let dir = temp_dir("v3_run");
    let (code, out, err) = wordc_in(&dir, &["run", &showcase_path(), "--no-cache"]);
    assert_eq!(code, Some(42), "{}{}", out, err);
    assert_eq!(out, "CBDA\n");
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_showcase_build_targets_and_static_extern_failures() {
    let dir = temp_dir("v3_build");
    let src = showcase_path();
    for target in ["wasm32", "windows-x64", "macos-arm64", "ios-arm64"] {
        let out_path = dir.join(target);
        let (code, out, err) = wordc_in(
            &dir,
            &[
                "build",
                &src,
                "--target",
                target,
                "-o",
                out_path.to_str().unwrap(),
                "--no-cache",
            ],
        );
        assert_eq!(code, Some(0), "{}: {}{}", target, out, err);
        assert!(!fs::read(&out_path).unwrap().is_empty());
    }
    let header = fs::read_to_string(dir.join("macos-arm64.h")).expect("apple header");
    assert!(
        header.contains("int64_t showcase_add(int32_t a, int32_t b);"),
        "{}",
        header
    );

    let (code, out, err) = wordc_in(
        &dir,
        &[
            "build",
            &src,
            "--target=linux-x64",
            "--emit=obj",
            "--no-cache",
        ],
    );
    assert_eq!(code, Some(0), "{}{}", out, err);
    let object = fs::read(dir.join("a.word.o")).expect("elf object");
    assert!(object.starts_with(b"\x7fELF"));
    assert_eq!(u16::from_le_bytes([object[16], object[17]]), 1, "ET_REL");
    assert!(dir.join("a.word.h").exists());

    for target in ["linux-x64", "baremetal-x64", "linux-arm64", "android-arm64"] {
        let out_path = dir.join(format!("fail_{}", target));
        let flag = format!("--target={}", target);
        let (code, out, _) = wordc_in(
            &dir,
            &[
                "build",
                &src,
                &flag,
                "-o",
                out_path.to_str().unwrap(),
                "--format=agent",
                "--no-cache",
            ],
        );
        assert_eq!(code, Some(4), "{}: {}", target, out);
        assert!(
            out.contains("E_CODEGEN") && out.contains("putchar"),
            "{}",
            out
        );
        assert!(!out_path.exists());
    }

    let (code, out, _) = wordc_in(
        &dir,
        &[
            "build",
            &src,
            "--emit=obj",
            "--target=wasm32",
            "--format=agent",
            "--no-cache",
        ],
    );
    assert_eq!(code, Some(2), "{}", out);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_ffi_effect_denied_and_use_after_move_diagnostics() {
    let dir = temp_dir("v3_neg");
    write_file(
        &dir.join("ffi.word"),
        "extern \"C\" fn abs(x: i32) -> i32 eff {ffi};\nfn main() -> i64 {\n  let v: i32 = abs(1);\n  ret 0;\n}\n",
    );
    let (code, out, _) = wordc_in(
        &dir,
        &["verify", "ffi.word", "--format=agent", "--no-cache"],
    );
    assert_eq!(code, Some(1), "{}", out);
    assert!(
        out.contains("E_EFFECT_DENIED") && out.contains("ffi"),
        "{}",
        out
    );

    write_file(
        &dir.join("moved.word"),
        "struct R {\n  id: i64\n}\ndrop R(self) {}\nfn sink(own r: R) {}\nfn main() -> i64 {\n  let r = R { id: 1 };\n  sink(r);\n  ret r.id;\n}\n",
    );
    let (code, out, _) = wordc_in(
        &dir,
        &["verify", "moved.word", "--format=agent", "--no-cache"],
    );
    assert_eq!(code, Some(1), "{}", out);
    assert!(
        out.contains("E_USE_AFTER_MOVE") && out.contains("\"line\": 9"),
        "{}",
        out
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_mono_errors_and_uninstantiated_templates_are_reported() {
    let dir = temp_dir("v3_mono");
    write_file(
        &dir.join("unused_modular.word"),
        "fn id<T>(x: T) -> T {\n  ret x;\n}\nfn main() -> i64 {\n  ret 0;\n}\n",
    );
    let (code, out, _) = wordc_in(
        &dir,
        &[
            "verify",
            "unused_modular.word",
            "--format=agent",
            "--no-cache",
        ],
    );
    assert_eq!(code, Some(0), "{}", out);
    assert!(
        out.contains("\"warnings\": []"),
        "modular generic fn should verify without W_UNVERIFIED_GENERIC: {}",
        out
    );

    write_file(
        &dir.join("unused_buggy.word"),
        "fn dup_move<T>(own x: T) -> i64 {\n  let a = x;\n  let b = x;\n  ret 0;\n}\nfn main() -> i64 {\n  ret 0;\n}\n",
    );
    let (code, out, _) = wordc_in(
        &dir,
        &[
            "verify",
            "unused_buggy.word",
            "--format=agent",
            "--no-cache",
        ],
    );
    assert_eq!(
        code,
        Some(1),
        "buggy uninstantiated generic must fail modular verification: {}",
        out
    );
    assert!(out.contains("E_USE_AFTER_MOVE"), "{}", out);

    write_file(
        &dir.join("unused.word"),
        "struct UnusedBox<T> {\n  v: T\n}\nfn main() -> i64 {\n  ret 0;\n}\n",
    );
    let (code, out, _) = wordc_in(
        &dir,
        &["verify", "unused.word", "--format=agent", "--no-cache"],
    );
    assert_eq!(code, Some(0), "{}", out);
    assert!(
        out.contains("W_UNVERIFIED_GENERIC") && out.contains("\"struct UnusedBox\""),
        "{}",
        out
    );
    let (code, _, err) = wordc_in(&dir, &["verify", "unused.word", "--no-cache"]);
    assert_eq!(code, Some(0));
    assert!(
        err.contains("W_UNVERIFIED_GENERIC") && err.contains("struct UnusedBox"),
        "{}",
        err
    );

    write_file(
        &dir.join("arity.word"),
        "fn id<T>(x: T) -> T {\n  ret x;\n}\nfn main() -> i64 {\n  ret id::<i64, i64>(1);\n}\n",
    );
    let (code, out, _) = wordc_in(
        &dir,
        &["verify", "arity.word", "--format=agent", "--no-cache"],
    );
    assert_eq!(code, Some(1), "{}", out);
    assert!(
        out.contains("\"code\": \"E_MONO_ARITY\"")
            && out.contains("\"line\": 5")
            && out.contains("\"fix_hint\": \"pass exactly"),
        "{}",
        out
    );
    let (code, _, err) = wordc_in(&dir, &["verify", "arity.word", "--no-cache"]);
    assert_eq!(code, Some(1));
    assert!(
        err.contains("[E_MONO_ARITY] arity.word:5:") && err.contains("fix hint"),
        "{}",
        err
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_imported_generic_file_parses_and_verifies() {
    let dir = temp_dir("v3_import");
    write_file(
        &dir.join("lib.word"),
        "struct Pair<A, B> {\n  left: A,\n  right: B\n}\nstruct Tag {\n  n: i64\n}\ndrop Tag(self) {}\nfn first<T>(a: T, b: T) -> T {\n  ret a;\n}\n",
    );
    write_file(
        &dir.join("main.word"),
        "import \"lib.word\"\nfn main() -> i64 {\n  let t = Tag { n: 1 };\n  let p = Pair<i64, u8> { left: 40, right: 2 };\n  let q = first::<u8>(p.right, 9);\n  ret 0;\n}\n",
    );
    let (code, out, err) = wordc_in(
        &dir,
        &["verify", "main.word", "--format=agent", "--no-cache"],
    );
    assert_eq!(code, Some(0), "{}{}", out, err);
    let (code, out, err) = wordc_in(&dir, &["ir", "main.word", "--no-opt"]);
    assert_eq!(code, Some(0), "{}{}", out, err);
    assert!(out.contains("first__u8") && out.contains("drop"), "{}", out);
    let (code, out, err) = wordc_in(&dir, &["ir", "main.word"]);
    assert_eq!(code, Some(0), "{}{}", out, err);
    assert!(
        out.contains("entry @main") && !out.contains("first__u8") && !out.contains("drop"),
        "{out}"
    );
    let _ = fs::remove_dir_all(&dir);
}

fn generic_workspace(dir: &Path, lib_body: &str, main: &str) {
    write_file(
        &dir.join("Word.toml"),
        "[workspace]\nmembers = [\"crates/*\"]\n",
    );
    write_file(
        &dir.join("crates/gen-lib/Word.toml"),
        "[package]\nname = \"gen-lib\"\nkind = \"lib\"\nallowed_effects = []\n",
    );
    write_file(&dir.join("crates/gen-lib/src/lib.word"), lib_body);
    write_file(
        &dir.join("crates/app/Word.toml"),
        "[package]\nname = \"app\"\nkind = \"bin\"\ndeps = [\"gen-lib\"]\nallowed_effects = []\n",
    );
    write_file(&dir.join("crates/app/src/main.word"), main);
}

#[test]
fn test_ws_generic_across_crates_verifies_builds_and_reports_instance_errors() {
    let dir = temp_dir("v3_ws_generic");
    generic_workspace(
        &dir,
        "pub struct Cell<T> {\n  value: T\n}\npub struct UnusedBox<T> {\n  v: T\n}\npub fn keep<T>(x: T) -> T {\n  ret x\n}\npub fn never<T>(x: T) -> T {\n  ret x\n}\n",
        "use gen_lib::{Cell, keep}\nfn main() -> i64 {\n  let c = Cell<i64> { value: 42 }\n  ret keep::<i64>(c.value)\n}\n",
    );
    let (code, out, err) = wordc_in(&dir, &["ws", "verify", ".", "--format=agent", "--no-cache"]);
    assert_eq!(code, Some(0), "{}{}", out, err);
    assert!(
        out.contains("gen_lib__UnusedBox")
            && !out.contains("\"fn gen_lib__never\"")
            && !out.contains("\"fn gen_lib__keep\""),
        "{}",
        out
    );

    let (code, out, err) = wordc_in(
        &dir,
        &[
            "ws",
            "build",
            ".",
            "--target=linux-x64,wasm32,macos-arm64",
            "-o",
            "out",
            "--format=agent",
            "--no-cache",
        ],
    );
    assert_eq!(code, Some(0), "{}{}", out, err);
    assert!(
        out.contains("\"status\": \"built\"") && out.contains("W_UNVERIFIED_GENERIC"),
        "{}",
        out
    );

    generic_workspace(
        &dir,
        "pub fn bad_move<T>(own x: T) -> i64 {\n  let a = x\n  let b = x\n  ret 0\n}\n",
        "fn main() -> i64 {\n  ret 0\n}\n",
    );
    let (code, out, err) = wordc_in(&dir, &["ws", "verify", ".", "--format=agent", "--no-cache"]);
    assert_eq!(
        code,
        Some(1),
        "buggy uninstantiated generic in ws crate must fail modular verification: {}{}",
        out,
        err
    );
    assert!(
        out.contains("\"ok\": false") && out.contains("E_USE_AFTER_MOVE"),
        "{}",
        out
    );

    generic_workspace(
        &dir,
        "pub struct Boxed<T> {\n  value: T\n}\npub fn bump<T>(b: Boxed<T>) -> T {\n  ret b.value + 1\n}\n",
        "use gen_lib::{Boxed, bump}\nfn main() -> i64 {\n  let b = Boxed<u8> { value: 255 }\n  let v: u8 = bump::<u8>(b)\n  ret 0\n}\n",
    );
    let (code, out, err) = wordc_in(&dir, &["ws", "verify", ".", "--format=agent", "--no-cache"]);
    assert_eq!(code, Some(1), "{}{}", out, err);
    assert!(
        out.contains("\"ok\": false") && out.contains("E_INT_OVERFLOW"),
        "{}",
        out
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_ws_ffi_budget_is_enforced_and_drops_externs_are_audited() {
    let dir = temp_dir("v3_ws_ffi");
    generic_workspace(
        &dir,
        "extern \"C\" fn abs(x: i32) -> i32 eff {ffi};\npub struct G {\n  n: i32\n}\ndrop G(self) eff {ffi} {\n  let v: i32 = abs(self.n)\n}\npub fn use_it() eff {ffi} {\n  let g = G { n: 1 }\n}\n",
        "fn main() -> i64 {\n  ret 0\n}\n",
    );
    let (code, out, _) = wordc_in(&dir, &["ws", "verify", ".", "--format=agent", "--no-cache"]);
    assert_eq!(code, Some(3), "{}", out);
    assert!(
        out.contains("E_CAP_BUDGET_EXCEEDED") && out.contains("ffi"),
        "{}",
        out
    );
    let (code, out, _) = wordc_in(&dir, &["ws", "audit", ".", "--format=agent"]);
    assert_eq!(code, Some(3), "{}", out);
    let (code, out, _) = wordc_in(&dir, &["ws", "inspect", ".", "--format=agent"]);
    assert_eq!(code, Some(0), "{}", out);
    assert!(
        out.contains("drop G(self) eff {ffi}") && out.contains("extern \\\"C\\\" fn abs("),
        "{}",
        out
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_parallel_merge_keeps_drops_externs_and_generics() {
    let dir = temp_dir("v3_merge");
    let base = "struct R {\n  id: i64\n}\n\nfn keep<T>(x: T) -> T {\n  ret x;\n}\n\nfn main() -> i64 {\n  ret keep::<i64>(0);\n}\n";
    let a = format!(
        "{}\ndrop R(self) {{\n}}\n\nfn other<T>(x: T) -> T {{\n  ret x;\n}}\n",
        base
    );
    let b = format!(
        "extern \"C\" fn abs(x: i32) -> i32\n  eff {{ffi}};\n\nextern \"C\" {{\n  fn labs(x: i64) -> i64 eff {{ffi}};\n}}\n\n{}\npub extern \"C\" fn twice(x: u8) -> i64 {{\n  ret (x as i64) * 2;\n}}\n",
        base
    );
    write_file(&dir.join("base.word"), base);
    write_file(&dir.join("a.word"), &a);
    write_file(&dir.join("b.word"), &b);
    let (code, out, err) = wordc_in(
        &dir,
        &[
            "parallel-merge",
            "--allow-contract-weakening",
            "base.word",
            "a.word",
            "b.word",
            "-o",
            "m.word",
            "--format=agent",
        ],
    );
    assert_eq!(code, Some(0), "{}{}", out, err);
    assert!(
        out.contains("\"drop:R\"") && out.contains("\"extern:abs\""),
        "{}",
        out
    );
    let merged = fs::read_to_string(dir.join("m.word")).expect("merged");
    for needle in [
        "drop R(self)",
        "fn other<T>",
        "fn abs(x: i32) -> i32\n  eff {ffi};",
        "fn labs(",
        "pub extern \"C\" fn twice",
    ] {
        assert_eq!(
            merged.matches(needle).count(),
            1,
            "{} in {}",
            needle,
            merged
        );
    }

    write_file(
        &dir.join("a2.word"),
        &format!("{}\ndrop R(self) {{\n  let x = 1;\n}}\n", base),
    );
    write_file(
        &dir.join("b2.word"),
        &format!("{}\ndrop R(self) {{\n  let x = 2;\n}}\n", base),
    );
    let (code, out, _) = wordc_in(
        &dir,
        &[
            "parallel-merge",
            "base.word",
            "a2.word",
            "b2.word",
            "-o",
            "m2.word",
            "--format=agent",
        ],
    );
    assert_eq!(code, Some(1), "{}", out);
    assert!(
        out.contains("E_MERGE_CONFLICT") && out.contains("drop:R"),
        "{}",
        out
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_all_shipped_examples_still_verify() {
    let dir = temp_dir("v3_examples");
    for name in [
        "ergonomic_parallel.word",
        "http_loopback_demo.word",
        "universal_app.word",
        "universal_types.word",
        "v2_1_showcase.word",
        "v3_phase2_showcase.word",
        "verified_showcase.word",
    ] {
        let path = repo_example(name).to_string_lossy().into_owned();
        let (code, out, err) = wordc_in(&dir, &["verify", &path, "--format=agent", "--no-cache"]);
        assert_eq!(code, Some(0), "{}: {}{}", name, out, err);
    }

    // v1_soundness_regressions.word is a deliberate negative fixture (16 attacks):
    // it must be REJECTED, not verified. See word-verify::tests::test_all_16_v1_soundness_regressions_rejected
    // and .github/workflows/ci.yml's `! wordc verify examples/v1_soundness_regressions.word`.
    let path = repo_example("v1_soundness_regressions.word")
        .to_string_lossy()
        .into_owned();
    let (code, out, _err) = wordc_in(&dir, &["verify", &path, "--format=agent", "--no-cache"]);
    assert_ne!(
        code,
        Some(0),
        "v1_soundness_regressions.word must fail verification: {}",
        out
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_m2b_audit_single_file_and_import_enforce_iface_liskov() {
    let dir = temp_dir("m2b_cli_liskov");
    write_file(
        &dir.join("bad_liskov.word"),
        r#"
pub iface Pos {
    fn val(view self) -> i64 ens ret >= 1;
}
impl Pos for i64 {
    fn val(view self) -> i64 ens ret >= 0 {
        ret 0;
    }
}
fn main() -> i64 { ret 0; }
"#,
    );
    let (code, out, err) = wordc_in(
        &dir,
        &["verify", "bad_liskov.word", "--format=agent", "--no-cache"],
    );
    assert_eq!(
        code,
        Some(1),
        "single-file Liskov violation must fail: {}{}",
        out,
        err
    );
    assert!(out.contains("E_IFACE_LISKOV_ENS"), "{}", out);

    write_file(
        &dir.join("iface_def.word"),
        r#"
pub iface NonNeg {
    fn score(view self) -> i64 ens ret >= 0;
}
"#,
    );
    write_file(
        &dir.join("importer.word"),
        r#"
import "iface_def.word"
impl NonNeg for i64 {
    fn score(view self) -> i64 ens ret >= -5 {
        ret -1;
    }
}
fn main() -> i64 { ret 0; }
"#,
    );
    let (code, out, err) = wordc_in(
        &dir,
        &["verify", "importer.word", "--format=agent", "--no-cache"],
    );
    assert_eq!(
        code,
        Some(1),
        "imported iface Liskov violation must fail: {}{}",
        out,
        err
    );
    assert!(out.contains("E_IFACE_LISKOV_ENS"), "{}", out);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_m2b_reaudit_ws_iface_build_and_opaque_refinement_privacy() {
    let dir = temp_dir("m2b_ws_iface_build");
    write_file(
        &dir.join("Word.toml"),
        "[workspace]\nmembers = [\"crates/*\"]\n",
    );
    write_file(
        &dir.join("crates/dep/Word.toml"),
        "[package]\nname = \"dep\"\nkind = \"lib\"\n",
    );
    write_file(
        &dir.join("crates/dep/src/lib.word"),
        r#"
pub iface Show {
    fn show(view self) -> i64 ens ret >= 0;
}
pub opaque struct Secret { hidden: i64 }
model pub_v: i64 = hidden
inv pub_v >= 0
impl Secret {
    pub fn open() -> Self ens ret.pub_v == 5 { ret Self { hidden: 5 }; }
}
impl Show for Secret {
    fn show(view self) -> i64 ens ret >= 0 { ret self.hidden; }
}
"#,
    );
    write_file(
        &dir.join("crates/app/Word.toml"),
        "[package]\nname = \"app\"\nkind = \"bin\"\ndeps = [\"dep\"]\n",
    );
    write_file(
        &dir.join("crates/app/src/main.word"),
        r#"
use dep::{Show, Secret}
fn render<T: Show>(view t: T) -> i64 ens ret >= 0 {
    ret t.show();
}
fn main() -> i64 {
    let s = Secret::open();
    ret render(s);
}
"#,
    );
    let (code, out, err) = wordc_in(
        &dir,
        &[
            "ws",
            "build",
            ".",
            "--target=linux-x64",
            "-o",
            "out",
            "--format=agent",
            "--no-cache",
        ],
    );
    assert_eq!(
        code,
        Some(0),
        "workspace iface binary build must succeed: {}{}",
        out,
        err
    );

    write_file(
        &dir.join("crates/app/src/main.word"),
        r#"
use dep::Secret
fn leak_ret() -> Secret { v.hidden > 0 } {
    ret Secret::open();
}
fn main() -> i64 { let s = leak_ret(); ret 0; }
"#,
    );
    let (code, out, err) = wordc_in(&dir, &["ws", "verify", ".", "--format=agent", "--no-cache"]);
    assert_eq!(
        code,
        Some(1),
        "v.hidden in return refinement must fail: {}{}",
        out,
        err
    );
    assert!(out.contains("E_OPAQUE_FIELD_IN_CONTRACT"), "{}", out);

    write_file(
        &dir.join("crates/app/src/main.word"),
        r#"
use dep::Secret
fn leak_let(view s: Secret) -> i64 {
    let x: i64 { v <= s.hidden } = 0;
    ret x;
}
fn main() -> i64 { let s = Secret::open(); ret leak_let(s); }
"#,
    );
    let (code, out, err) = wordc_in(&dir, &["ws", "verify", ".", "--format=agent", "--no-cache"]);
    assert_eq!(
        code,
        Some(1),
        "s.hidden in let refinement must fail: {}{}",
        out,
        err
    );
    assert!(out.contains("E_OPAQUE_FIELD_IN_CONTRACT"), "{}", out);

    write_file(
        &dir.join("crates/app/src/main.word"),
        r#"
use dep::Secret
pub iface LeakI {
    fn go(view self) -> i64 ens ret == self.hidden;
}
impl LeakI for Secret {
    fn go(view self) -> i64 ens ret == self.hidden { ret self.hidden; }
}
fn main() -> i64 { ret 0; }
"#,
    );
    let (code, out, err) = wordc_in(&dir, &["ws", "verify", ".", "--format=agent", "--no-cache"]);
    assert_eq!(
        code,
        Some(1),
        "self.hidden in foreign iface impl must fail: {}{}",
        out,
        err
    );
    assert!(out.contains("E_OPAQUE_FIELD_IN_CONTRACT"), "{}", out);

    write_file(
        &dir.join("crates/app/src/main.word"),
        r#"
use dep::{Show, Secret}
impl Show for Secret {
    fn show(view self) -> i64 ens ret == 99 { ret 99; }
}
fn main() -> i64 { ret 0; }
"#,
    );
    let (code, out, err) = wordc_in(&dir, &["ws", "verify", ".", "--format=agent", "--no-cache"]);
    assert_eq!(
        code,
        Some(1),
        "cross-crate duplicate impl must fail: {}{}",
        out,
        err
    );
    assert!(out.contains("E_IFACE_DUPLICATE_IMPL"), "{}", out);

    write_file(
        &dir.join("bool_match_build.word"),
        r#"
fn pick(b: bool) -> i64 ens ret >= 1 && ret <= 2 {
    let y: i64 = match b { true => 1, false => 2, };
    ret y;
}
fn tail(b: bool) -> i64 ens ret >= 1 && ret <= 2 {
    match b {
        true => { ret 1; }
        false => { ret 2; }
    }
}
fn main() -> i64 { ret pick(true) + tail(false); }
"#,
    );
    let (code, out, err) = wordc_in(
        &dir,
        &[
            "build",
            "bool_match_build.word",
            "--target=linux-x64",
            "-o",
            "bm",
            "--format=agent",
            "--no-cache",
        ],
    );
    assert_eq!(
        code,
        Some(0),
        "exhaustive bool match must verify AND build: {}{}",
        out,
        err
    );

    write_file(
        &dir.join("crates/dep/src/lib.word"),
        r#"
pub opaque struct Secret<T> { raw: i64, val: T }
inv raw >= 0
pub opaque struct Outer { inner: Secret<i64> }
model sec: Secret<i64> = inner
"#,
    );
    write_file(
        &dir.join("crates/app/src/main.word"),
        r#"
use dep::Secret
pub iface LeakGen {
    fn f(view self, view s: Secret<i64>) -> i64 req s.raw >= 0;
}
fn main() -> i64 { ret 0; }
"#,
    );
    let (code, out, err) = wordc_in(&dir, &["ws", "verify", ".", "--format=agent", "--no-cache"]);
    assert_eq!(
        code,
        Some(1),
        "generic opaque field in iface req must fail: {}{}",
        out,
        err
    );
    assert!(out.contains("E_OPAQUE_FIELD_IN_CONTRACT"), "{}", out);

    write_file(
        &dir.join("crates/app/src/main.word"),
        r#"
use dep::Outer
fn leak_chain(view o: Outer) -> i64 req o.sec.raw >= 0 { ret 0; }
fn main() -> i64 { ret 0; }
"#,
    );
    let (code, out, err) = wordc_in(&dir, &["ws", "verify", ".", "--format=agent", "--no-cache"]);
    assert_eq!(
        code,
        Some(1),
        "model-chained opaque private field must fail: {}{}",
        out,
        err
    );
    assert!(out.contains("E_OPAQUE_FIELD_IN_CONTRACT"), "{}", out);

    write_file(
        &dir.join("crates/dep/src/lib.word"),
        r#"
pub opaque struct Plain { hid: i64 }
inv hid >= 0
pub fn sub(a: i64, b: i64) -> i64
    req a >= 0 && a < 100 && b >= 0 && b < 100
    ens ret == a - b
{
    ret a - b;
}
pub fn bump(inout x: i64) -> i64
    req x >= 0 && x < 100
    ens x == old(x) + 1 && ret == x
{
    x = x + 1;
    ret x;
}
"#,
    );
    write_file(
        &dir.join("crates/app/src/main.word"),
        r#"
use dep::{sub, bump}
pub struct Bx<T> { val: T }
impl Bx<i64> {
    pub fn tag(view self) -> i64 ens ret == 1 { ret 1; }
}
fn main() -> i64 ens ret == 0 {
    let y: i64 = 0;
    let b = Bx<i64> { val: 4 };
    ret sub(y, if true { bump(y) } else { 0 }) + b.tag();
}
"#,
    );
    let (code, out, err) = wordc_in(&dir, &["ws", "verify", ".", "--format=agent", "--no-cache"]);
    assert_eq!(
        code,
        Some(0),
        "workspace specialized impl + imported LTR order must verify: {}{}",
        out,
        err
    );

    write_file(
        &dir.join("crates/app/src/main.word"),
        r#"
use dep::Plain
pub struct Wrap<T> { inner: T }
pub iface LeakWrap {
    fn peek(view self, view w: Wrap<Plain>) -> i64 req w.inner.hid >= 0;
}
fn main() -> i64 { ret 0; }
"#,
    );
    let (code, out, err) = wordc_in(&dir, &["ws", "verify", ".", "--format=agent", "--no-cache"]);
    assert_eq!(
        code,
        Some(1),
        "Wrap<Plain>.inner.hid must fail: {}{}",
        out,
        err
    );
    assert!(out.contains("E_OPAQUE_FIELD_IN_CONTRACT"), "{}", out);

    write_file(
        &dir.join("crates/app/src/main.word"),
        r#"
use dep::Plain
pub iface LeakIdx {
    fn f(view self, view s: [Plain; 2]) -> i64 req s[0].hid >= 0;
}
fn main() -> i64 { ret 0; }
"#,
    );
    let (code, out, err) = wordc_in(&dir, &["ws", "verify", ".", "--format=agent", "--no-cache"]);
    assert_eq!(code, Some(1), "indexed s[0].hid must fail: {}{}", out, err);
    assert!(out.contains("E_OPAQUE_FIELD_IN_CONTRACT"), "{}", out);

    let ddir = temp_dir("m2b_diamond_coherence");
    write_file(
        &ddir.join("Word.toml"),
        "[workspace]\nmembers = [\"crates/*\"]\n",
    );
    write_file(
        &ddir.join("crates/base/Word.toml"),
        "[package]\nname = \"base\"\nkind = \"lib\"\n",
    );
    write_file(
        &ddir.join("crates/base/src/lib.word"),
        "pub iface Tag { fn tag(view self) -> i64 ens ret >= 0; }\n",
    );
    write_file(
        &ddir.join("crates/dep_a/Word.toml"),
        "[package]\nname = \"dep_a\"\nkind = \"lib\"\ndeps = [\"base\"]\n",
    );
    write_file(
        &ddir.join("crates/dep_a/src/lib.word"),
        "use base::Tag\nimpl Tag for i64 { fn tag(view self) -> i64 ens ret == 1 { ret 1; } }\n",
    );
    write_file(
        &ddir.join("crates/dep_b/Word.toml"),
        "[package]\nname = \"dep_b\"\nkind = \"lib\"\ndeps = [\"base\"]\n",
    );
    write_file(
        &ddir.join("crates/dep_b/src/lib.word"),
        "use base::Tag\nimpl Tag for i64 { fn tag(view self) -> i64 ens ret == 2 { ret 2; } }\n",
    );
    write_file(
        &ddir.join("crates/app/Word.toml"),
        "[package]\nname = \"app\"\nkind = \"bin\"\ndeps = [\"base\", \"dep_a\", \"dep_b\"]\n",
    );
    write_file(
        &ddir.join("crates/app/src/main.word"),
        "fn main() -> i64 { ret 0; }\n",
    );
    let (code, out, err) = wordc_in(
        &ddir,
        &["ws", "verify", ".", "--format=agent", "--no-cache"],
    );
    assert_eq!(
        code,
        Some(1),
        "diamond duplicate impl must fail: {}{}",
        out,
        err
    );
    assert!(out.contains("E_IFACE_DUPLICATE_IMPL"), "{}", out);
    let _ = fs::remove_dir_all(&ddir);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_m2b_gate_v4_ws_regressions() {
    let dir = temp_dir("m2b_gate_v4_ws");
    write_file(
        &dir.join("Word.toml"),
        "[workspace]\nmembers = [\"crates/*\"]\n",
    );
    write_file(
        &dir.join("crates/dep/Word.toml"),
        "[package]\nname = \"dep\"\nkind = \"lib\"\n",
    );
    write_file(
        &dir.join("crates/dep/src/lib.word"),
        r#"
pub struct Wr<T> { v: T }
pub enum Opt<T> { No, Yes(T) }
pub opaque struct Plain { hid: i64 }
inv hid >= 0
"#,
    );
    write_file(
        &dir.join("crates/app/Word.toml"),
        "[package]\nname = \"app\"\nkind = \"bin\"\ndeps = [\"dep\"]\n",
    );
    write_file(
        &dir.join("crates/app/src/main.word"),
        r#"
use dep::Wr
resource Handle [Open, Closed]
fn main() -> i64 {
    let own h: Handle@Open = new Handle@Open;
    let w = Wr<Handle@Open> { v: h };
    ret 0;
}
"#,
    );
    let (code, out, err) = wordc_in(&dir, &["ws", "verify", ".", "--format=agent", "--no-cache"]);
    assert_eq!(
        code,
        Some(1),
        "mono struct Wr<Handle@Open> leak must fail: {}{}",
        out,
        err
    );
    assert!(out.contains("E_RESOURCE_LEAK"), "{}", out);

    write_file(
        &dir.join("crates/app/src/main.word"),
        r#"
use dep::Opt
resource Handle [Open, Closed]
fn main() -> i64 {
    let own h: Handle@Open = new Handle@Open;
    let o = Opt<Handle@Open>::Yes(h);
    ret 0;
}
"#,
    );
    let (code, out, err) = wordc_in(&dir, &["ws", "verify", ".", "--format=agent", "--no-cache"]);
    assert_eq!(
        code,
        Some(1),
        "mono enum Opt<Handle@Open> leak must fail: {}{}",
        out,
        err
    );
    assert!(out.contains("E_UNSUPPORTED_DROP"), "{}", out);

    write_file(
        &dir.join("crates/app/src/main.word"),
        r#"
use dep::Plain
pub iface LeakIf {
    fn f(view self, view p: Plain) -> i64 req if true { p.hid >= 0 } else { true };
}
fn main() -> i64 { ret 0; }
"#,
    );
    let (code, out, err) = wordc_in(&dir, &["ws", "verify", ".", "--format=agent", "--no-cache"]);
    assert_eq!(
        code,
        Some(1),
        "IfExpr opaque privacy leak must fail: {}{}",
        out,
        err
    );
    assert!(out.contains("E_OPAQUE_FIELD_IN_CONTRACT"), "{}", out);

    write_file(
        &dir.join("crates/app/src/main.word"),
        r#"
use dep::Plain
pub iface LeakOld {
    fn f(view self, inout p: Plain) -> i64 ens old(p).hid >= 0;
}
fn main() -> i64 { ret 0; }
"#,
    );
    let (code, out, err) = wordc_in(&dir, &["ws", "verify", ".", "--format=agent", "--no-cache"]);
    assert_eq!(
        code,
        Some(1),
        "old(p).hid opaque privacy leak must fail: {}{}",
        out,
        err
    );
    assert!(out.contains("E_OPAQUE_FIELD_IN_CONTRACT"), "{}", out);

    write_file(
        &dir.join("crates/app/src/main.word"),
        r#"
use dep::Plain
pub opaque struct LeakArr<T> { items: [Plain; 2], tag: T }
model secret: i64 = items[0].hid
fn main() -> i64 { ret 0; }
"#,
    );
    let (code, out, err) = wordc_in(&dir, &["ws", "verify", ".", "--format=agent", "--no-cache"]);
    assert_eq!(
        code,
        Some(1),
        "generic struct items[0].hid model leak must fail: {}{}",
        out,
        err
    );
    assert!(out.contains("E_OPAQUE_FIELD_IN_CONTRACT"), "{}", out);

    write_file(
        &dir.join("crates/app/src/main.word"),
        r#"
struct Local { hid: i64 }
fn main() -> i64 ens ret == 3 {
    let x = if true { Local { hid: 1 } } else { Local { hid: 2 } };
    x.hid = 3;
    ret x.hid;
}
"#,
    );
    let (code, out, err) = wordc_in(&dir, &["ws", "verify", ".", "--format=agent", "--no-cache"]);
    assert_eq!(
        code,
        Some(0),
        "local non-opaque IfExpr mutation must pass: {}{}",
        out,
        err
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_m2b_gate_v5_ws_regressions() {
    let dir = temp_dir("m2b_gate_v5_ws");
    write_file(
        &dir.join("Word.toml"),
        "[workspace]\nmembers = [\"crates/*\"]\n",
    );
    write_file(
        &dir.join("crates/dep/Word.toml"),
        "[package]\nname = \"dep\"\nkind = \"lib\"\n",
    );
    write_file(
        &dir.join("crates/dep/src/lib.word"),
        r#"
pub iface Foo<A> { fn f(view self) -> i64 ens ret >= 0; }
pub struct Bar<T> { x: T }
impl<T: Foo<i64>> Bar<T> {
    pub fn g(view self) -> i64 ens ret == 0 { ret 0; }
}
pub fn exported_after() -> i64 ens ret == 1 { ret 1; }
pub enum Opt<T> { No, Yes(T) }
pub opaque struct Plain { hid: i64 }
inv hid >= 0
"#,
    );
    write_file(
        &dir.join("crates/app/Word.toml"),
        "[package]\nname = \"app\"\nkind = \"bin\"\ndeps = [\"dep\"]\n",
    );

    write_file(
        &dir.join("crates/app/src/main.word"),
        "use dep::exported_after\nfn main() -> i64 ens ret == 1 { ret exported_after(); }\n",
    );
    let (code, out, err) = wordc_in(&dir, &["ws", "verify", ".", "--format=agent", "--no-cache"]);
    assert_eq!(
        code,
        Some(0),
        ">> in impl header must not swallow subsequent exports: {}{}",
        out,
        err
    );

    for (label, src) in [
        (
            "if_let_opaque",
            "use dep::Plain\npub iface L { fn f(view self, view p: Plain) -> i64 req if true { let tmp = p; tmp.hid >= 0 } else { true }; }\nfn main() -> i64 { ret 0; }\n",
        ),
        (
            "match_arm_opaque",
            "use dep::{Plain, Opt}\npub iface L { fn f(view self, view o: Opt<Plain>) -> i64 req match o { Opt::Yes(p) => p.hid >= 0, Opt::No => true }; }\nfn main() -> i64 { ret 0; }\n",
        ),
        (
            "struct_lit_opaque",
            "use dep::Plain\npub struct LW { p: Plain }\npub iface L { fn f(view self, view p: Plain) -> i64 req (LW { p: p }).p.hid >= 0; }\nfn main() -> i64 { ret 0; }\n",
        ),
        (
            "arr_lit_model_opaque",
            "use dep::Plain\npub opaque struct LA<T> { p: Plain, tag: T }\nmodel s: i64 = [p][0].hid\nfn main() -> i64 { ret 0; }\n",
        ),
        (
            "renamed_self_if_opaque",
            "use dep::Plain\npub iface Peek { fn peek(view self) -> i64 req if true { self.hid >= 0 } else { true }; }\nimpl Peek for Plain { fn peek(view s: Plain) -> i64 { ret 0; } }\nfn main() -> i64 { ret 0; }\n",
        ),
    ] {
        write_file(&dir.join("crates/app/src/main.word"), src);
        let (code, out, err) = wordc_in(&dir, &["ws", "verify", ".", "--format=agent", "--no-cache"]);
        assert_eq!(code, Some(1), "{label} must fail: {}{}", out, err);
        assert!(out.contains("E_OPAQUE_FIELD_IN_CONTRACT"), "{label}: {}", out);
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_m2b_gate_v6_workspace_and_runtime() {
    let dir = temp_dir("ws_m2b_gate_v6");
    write_file(
        &dir.join("Word.toml"),
        "[workspace]\nmembers = [\"crates/dep\", \"crates/app\"]\n",
    );
    write_file(
        &dir.join("crates/dep/Word.toml"),
        "[package]\nname = \"dep\"\nkind = \"lib\"\n",
    );
    write_file(
        &dir.join("crates/dep/src/lib.word"),
        r#"
pub const N: i64 = 2
pub iface Tag {
    fn tag(view self) -> i64 ens ret >= 0;
}
pub iface A {
    fn add(view self, n: i64) -> i64;
    fn set(self) -> i64;
}
pub fn run_a<T: Copy + A>(p: T) -> i64 {
    ret p.add(if true { p.set() } else { 3 });
}
pub opaque struct Plain { hid: i64 }
inv hid >= 0
pub enum Opt<T> { No, Yes(T) }
"#,
    );
    write_file(
        &dir.join("crates/app/Word.toml"),
        "[package]\nname = \"app\"\nkind = \"bin\"\ndeps = [\"dep\"]\n",
    );
    write_file(
        &dir.join("crates/app/src/main.word"),
        r#"
use dep::{Tag, A, run_a, N}

struct PrivBox { v: i64 }
impl Tag for PrivBox {
    fn tag(view self) -> i64 ens ret >= 0 {
        if self.v >= 0 { ret self.v; } else { ret 0; }
    }
}

struct Counter { v: i64 }
impl A for Counter {
    fn add(view self, n: i64) -> i64 { ret wrapping_add(self.v, n); }
    fn set(self) -> i64 { self.v = 8; ret 1; }
}

impl [i64; N] {
    fn first(view self) -> i64 { ret self[0]; }
}

fn main() -> i64 {
    let pb = PrivBox { v: 4 };
    let t = pb.tag();
    let arr: [i64; N] = [2, 3];
    let f0 = arr.first();
    let c1 = Counter { v: 0 };
    let r_gen = run_a::<Counter>(c1);
    let c2 = Counter { v: 0 };
    let r_conc = c2.add(if true { c2.set() } else { 3 });
    if r_gen == r_conc && r_gen == 1 && t == 4 && f0 == 2 {
        ret 0;
    } else {
        ret 1;
    }
}
"#,
    );
    let (code, out, err) = wordc_in(&dir, &["ws", "verify", ".", "--format=agent", "--no-cache"]);
    assert_eq!(
        code,
        Some(0),
        "private struct impl foreign iface + Copy order + [i64; dep::N] must verify: {}{}",
        out,
        err
    );

    let (rcode, rout, rerr) = wordc_in(&dir, &["ws", "run", ".", "--crate=app", "--no-cache"]);
    assert_eq!(
        rcode,
        Some(0),
        "Copy + A generic eval order must match concrete natively: {}{}",
        rout,
        rerr
    );

    for (label, src) in [
        (
            "field_assign_lhs_contract",
            "use dep::Plain\npub iface L { fn f(view self, p: Plain) -> i64 req if true { p.hid = 1; true } else { true }; }\nfn main() -> i64 { ret 0; }\n",
        ),
        (
            "struct_model_enum_infer",
            "use dep::{Plain, Opt}\npub opaque struct M1<T> { p: Plain, tag: T }\nmodel m: i64 = match Opt::Yes(p) { Opt::Yes(q) => q.hid, Opt::No => 0 }\nfn main() -> i64 { ret 0; }\n",
        ),
        (
            "contract_block_letmatch",
            "use dep::{Plain, Opt}\npub iface L { fn f(view self, view o: Opt<Plain>) -> i64 req if true { let q = match o { Opt::Yes(p) => p, Opt::No => { ret 0; } }; q.hid >= 0 } else { true }; }\nfn main() -> i64 { ret 0; }\n",
        ),
        (
            "struct_model_let_v_refinement",
            "use dep::Plain\npub opaque struct M2<T> { p: Plain, tag: T }\nmodel m: i64 = if true { let q: Plain { v.hid >= 0 } = p; 1 } else { 0 }\nfn main() -> i64 { ret 0; }\n",
        ),
        (
            "iface_param_ref_method",
            "use dep::Plain\npub iface L { fn f(view self, view p: Plain { v.hid >= 0 }) -> i64; }\nfn main() -> i64 { ret 0; }\n",
        ),
    ] {
        write_file(&dir.join("crates/app/src/main.word"), src);
        let (code, out, err) = wordc_in(&dir, &["ws", "verify", ".", "--format=agent", "--no-cache"]);
        assert_eq!(code, Some(1), "{label} must fail: {}{}", out, err);
        assert!(out.contains("E_OPAQUE_FIELD_IN_CONTRACT"), "{label}: {}", out);
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_gate_v7_capability_default_and_cache_invalidation_regressions() {
    let dir = temp_dir("gate_v7_cap_default");
    write_file(
        &dir.join("Word.toml"),
        "[workspace]\nmembers = [\"crates/dep\", \"crates/app\"]\n",
    );
    write_file(
        &dir.join("crates/dep/Word.toml"),
        "[crate]\nname = \"dep\"\nkind = \"lib\"\n",
    );
    write_file(
        &dir.join("crates/dep/src/lib.word"),
        r#"
pub fn g() -> i64 eff { io } { io.println(777); ret 1; }
pub struct P { a: i64 = g(), b: i64 }
"#,
    );
    write_file(
        &dir.join("crates/app/Word.toml"),
        "[crate]\nname = \"app\"\nkind = \"bin\"\nallowed_effects = []\n\n[dependencies]\ndep = { path = \"../dep\" }\n",
    );
    write_file(
        &dir.join("crates/app/src/main.word"),
        r#"
use dep::P
fn main() -> i64 {
    let p = P { b: 5 };
    ret p.a;
}
"#,
    );
    let (code, out, err) = wordc_in(&dir, &["ws", "verify", ".", "--format=agent", "--no-cache"]);
    assert_ne!(
        code,
        Some(0),
        "dep struct field default with io effect MUST NOT escape app capability budget: {}{}",
        out,
        err
    );
    assert!(
        out.contains("E_EFFECT_DENIED") || out.contains("E_CAP_BUDGET_EXCEEDED"),
        "expected effect/cap diagnostic, got: {}{}",
        out,
        err
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_gate_v8_parallel_merge_impl_and_opaque_struct_regressions() {
    let dir = temp_dir("gate_v8_pm");
    let base = dir.join("base.word");
    let a = dir.join("a.word");
    let b = dir.join("b.word");
    let out_f = dir.join("merged.word");
    fs::write(
        &base,
        "opaque struct Box { x: i64 } inv x >= 0 && x <= 100\n\
         iface I { fn f(view self) -> i64 ens ret >= 0 && ret <= 200; }\n\
         impl I for Box { fn f(view self) -> i64 ens ret >= 0 && ret <= 200 { ret self.x; } }\n\
         fn helper() -> i64 ens ret >= 0 && ret <= 10 { ret 1; }\n\
         fn main() -> i64 { let b = Box { x: 1 }; ret b.f() + helper(); }\n",
    )
    .unwrap();
    fs::write(
        &a,
        "opaque struct Box { x: i64 } inv x >= 0 && x <= 100\n\
         iface I { fn f(view self) -> i64 ens ret >= 0 && ret <= 200; }\n\
         impl I for Box { fn f(view self) -> i64 ens ret >= 0 && ret <= 200 { ret self.x + 1; } }\n\
         fn helper() -> i64 ens ret >= 0 && ret <= 10 { ret 1; }\n\
         fn main() -> i64 { let b = Box { x: 1 }; ret b.f() + helper(); }\n",
    )
    .unwrap();
    fs::write(
        &b,
        "opaque struct Box { x: i64 } inv x >= 0 && x <= 100\n\
         iface I { fn f(view self) -> i64 ens ret >= 0 && ret <= 200; }\n\
         impl I for Box { fn f(view self) -> i64 ens ret >= 0 && ret <= 200 { ret self.x; } }\n\
         fn helper() -> i64 ens ret >= 0 && ret <= 10 { ret 2; }\n\
         fn main() -> i64 { let b = Box { x: 1 }; ret b.f() + helper(); }\n",
    )
    .unwrap();
    let (code, out, err) = wordc_in(
        &dir,
        &[
            "parallel-merge",
            base.to_str().unwrap(),
            a.to_str().unwrap(),
            b.to_str().unwrap(),
            "-o",
            out_f.to_str().unwrap(),
        ],
    );
    assert_eq!(
        code,
        Some(0),
        "clean impl+fn merge must succeed: {}{}",
        out,
        err
    );
    let merged = fs::read_to_string(&out_f).unwrap();
    assert!(
        merged.contains("self.x + 1") && merged.contains("ret 2;"),
        "got:\n{merged}"
    );

    let obase = dir.join("obase.word");
    let oa = dir.join("oa.word");
    let ob = dir.join("ob.word");
    let om = dir.join("om.word");
    fs::write(
        &obase,
        "opaque struct Box { x: i64 } inv x >= 0\nfn main() -> i64 { ret 0; }\n",
    )
    .unwrap();
    fs::write(
        &oa,
        "opaque struct Box { x: i64 } inv x >= 7\nfn main() -> i64 { ret 0; }\n",
    )
    .unwrap();
    fs::write(
        &ob,
        "opaque struct Box { x: i64 } inv x >= 9\nfn main() -> i64 { ret 0; }\n",
    )
    .unwrap();
    let args = [
        "parallel-merge",
        obase.to_str().unwrap(),
        oa.to_str().unwrap(),
        ob.to_str().unwrap(),
        "-o",
        om.to_str().unwrap(),
    ];
    for (flags, expected) in [
        (&[][..], "E_SPEC_WEAKENED"),
        (&["--allow-contract-weakening"][..], "E_MERGE_CONFLICT"),
    ] {
        let (code, out, err) = wordc_in(&dir, &[args.as_slice(), flags].concat());
        assert_eq!(code, Some(1), "{out}{err}");
        assert!(
            out.contains(expected) || err.contains(expected),
            "{out}{err}"
        );
        assert!(!om.exists());
    }
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn public_specializations_from_private_and_drop_bodies_are_abi_roots() {
    let dir = temp_dir("specialized_abi");
    write_file(
        &dir.join("app.word"),
        r#"
        pub fn identity<T>(x: T) -> T { ret x }
        struct Guard { v: i64 }
        drop Guard(self) { let a = identity(self.v); }
        fn unused() -> bool { ret identity(true); }
        fn main() -> i64 {
            ghost let proof: u8 = identity::<u8>(1);
            let g = Guard { v: 7 };
            ret 0
        }
    "#,
    );
    for args in [
        &["--emit=obj", "--target=linux-x64"][..],
        &["--target=wasm32"][..],
    ] {
        let mut build = vec![
            "build",
            "app.word",
            "--no-cache",
            "--size-report",
            "--release",
            "-o",
            "app.bin",
        ];
        build.extend_from_slice(args);
        let (code, out, err) = wordc_in(&dir, &build);
        assert_eq!(code, Some(0), "{out}{err}");
        assert!(
            out.contains("SIZE [") && out.contains("dead_runtime_bytes=0"),
            "{out}"
        );
        assert!(
            out.contains("identity__i64") && out.contains("identity__bool"),
            "{out}"
        );
        assert!(
            !out.contains("identity__u8") && !out.contains("unused"),
            "{out}"
        );
    }
    let _ = fs::remove_dir_all(dir);
}

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
#[test]
fn linked_size_report_distinguishes_private_functions_from_host_imports() {
    let dir = temp_dir("report_host");
    write_file(
        &dir.join("app.word"),
        r#"fn write() -> i64 eff { io } { io.println("abc") ret 0 }
fn main() -> i64 eff { io } { ret write() }"#,
    );
    let mut args = vec![
        "build",
        "app.word",
        "--target=macos-arm64",
        "--no-cache",
        "-o",
        "app",
    ];
    let (code, out, err) = wordc_in(&dir, &args);
    assert_eq!(code, Some(0), "{out}{err}");
    let binary = fs::read(dir.join("app")).unwrap();
    args.extend(["--size-report", "--format=agent"]);
    let (code, out, err) = wordc_in(&dir, &args);
    assert_eq!(code, Some(0), "{out}{err}");
    assert!(
        out.contains("$local.write") && out.contains(r#""target":"write""#),
        "{out}"
    );
    assert_eq!(binary, fs::read(dir.join("app")).unwrap());
    let _ = fs::remove_dir_all(dir);
}
