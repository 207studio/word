mod support;

use std::fs;
use std::io::Write;
use std::net::TcpListener;
use std::path::Path;
use std::process::{Command, Output, Stdio};
use support::Scratch;

fn compiler(dir: &Scratch, source: &str, args: &[&str]) -> Command {
    fs::write(dir.0.join("main.word"), source).unwrap();
    let mut cmd = dir.wordc(args);
    cmd.args(["main.word", "--jobs=2", "--std"])
        .arg(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../std/word-std"));
    cmd
}

fn success(output: Output) -> Vec<u8> {
    assert!(output.status.success(), "{output:?}");
    output.stdout
}

fn pipe(mut cmd: Command, data: &[u8]) -> Vec<u8> {
    let mut child = cmd
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(data).unwrap();
    success(child.wait_with_output().unwrap())
}

#[test]
fn stdin_stops_at_lf_capacity_and_eof_without_consuming_the_next_byte() {
    let dir = Scratch::new();
    let source = r#"fn main() -> i64 eff { io } {
        let data: [u8; 4] = [0; 4];
        let buf = slice.from_array(data, 0, 4);
        let input = io.stdin();
        if io.read_line(slice.sub(buf, 0, 0)) != 0 { ret 1; }
        let a = io.read_line(input, buf);
        if a < 0 { ret 2; }
        io.println(a);
        io.write_slice(slice.sub(buf, 0, a));
        let b = io.read_line(buf);
        if b < 0 { ret 3; }
        io.println(b);
        io.write_slice(slice.sub(buf, 0, b));
        let n = io.read(input, buf);
        if n < 0 { ret 4; }
        io.println(n);
        io.write_slice(slice.sub(buf, 0, n));
        io.println(io.read(buf));
        ret 0;
    }"#;
    for (input, expected) in [
        (
            b"abcdef\n\x00Z".as_slice(),
            b"4\nabcd3\nef\n2\n\x00Z0\n".as_slice(),
        ),
        (b"hi", b"2\nhi0\n0\n0\n"),
        (b"", b"0\n0\n0\n0\n"),
    ] {
        for args in [["run", "--interp"], ["run", "--release"]] {
            assert_eq!(pipe(compiler(&dir, source, &args), input), expected);
        }
    }
}

#[test]
fn runtime_calls_check_capabilities_borrows_and_mutated_elements() {
    let dir = Scratch::new();
    for (source, code) in [
        ("fn main() -> i64 { ret io.stdin(); }", "E_EFFECT_DENIED"),
        ("fn main() -> i64 eff { io } { ret io.read(slice.from_str(\"x\")); }", "E_VIEW_MUTATE"),
        ("fn f(view a: [u8; 4]) -> i64 eff { io } { ret io.read_line(slice.from_array(a, 0, 4)); }", "E_VIEW_MUTATE"),
        ("fn f(a: Slice<u8>) -> i64 eff { io } { ret io.read(1, a); }", "E_RANGE_VIOLATION"),
        ("fn f() -> i64 eff { io } ens ret == 0 { let a: [u8; 4] = [0; 4]; let out = slice.from_array(a, 0, 4); let n = io.read(out); ret a[0] as i64; }", "E_POSTCOND_FAIL"),
        ("fn f() -> i64 { ret time.sleep_ms(0); }", "E_EFFECT_DENIED"),
        ("fn f() -> i64 eff { clock } { ret time.sleep_ms(-1); }", "E_RANGE_VIOLATION"),
        ("fn f() -> i64 eff { net } { ret net.poll_readable(0, 3); }", "E_TYPE_MISMATCH"),
        ("fn f() -> i64 eff { mem } { ret mem.try_alloc(8); }", "E_EFFECT_DENIED"),
        ("fn f() -> i64 { ret fs.remove_file(\"test\"); }", "E_EFFECT_DENIED"),
        ("fn f(a: Slice<u8>) -> i64 eff { fs } { ret fs.stat(\"test\", a); }", "E_TYPE_MISMATCH"),
    ] {
        let output = compiler(&dir, source, &["verify", "--no-cache", "--format=human"]).output().unwrap();
        assert!(!output.status.success(), "{source}");
        assert!(String::from_utf8_lossy(&output.stderr).contains(code), "{source} {output:?}");
    }
    for op in [
        "io.stdin()",
        "io.read(a)",
        "io.read_line(a)",
        "time.sleep_ms(0)",
    ] {
        let source = format!("fn f(a: Slice<u8>) -> i64 eff {{ io, clock }} {{ ret {op}; }}");
        let output = compiler(&dir, &source, &["verify", "--target=wasm32"])
            .output()
            .unwrap();
        assert!(!output.status.success(), "{source}");
        assert!(
            String::from_utf8_lossy(&output.stderr).contains("E_TARGET_UNSUPPORTED"),
            "{output:?}"
        );
    }
}

#[test]
fn failed_growth_keeps_initialized_elements_and_can_be_retried() {
    let dir = Scratch::new();
    let source = include_str!("fixtures/fallible_growth.word");
    let interp = compiler(&dir, source, &["run", "--interp", "--leak-check"])
        .output()
        .unwrap();
    assert!(
        String::from_utf8_lossy(&interp.stderr).contains("live_heap_blocks=0"),
        "{interp:?}"
    );
    assert_eq!(success(interp), b"");
    let mut build = compiler(
        &dir,
        source,
        &["build", "--target=wasm32", "--release", "-o", "growth.wasm"],
    );
    let output = build.output().unwrap();
    assert!(!String::from_utf8_lossy(&output.stdout).contains("rt.trap"));
    success(output);
    let result = Command::new("node")
        .current_dir(&dir.0)
        .args([
            "--wasm-max-mem-pages=4",
            "-e",
            r#"
const moduleBytes = require("fs").readFileSync("growth.wasm");
const { main, root__fill } = new WebAssembly.Instance(new WebAssembly.Module(moduleBytes)).exports;
for (let i = 0; i < 32; i++) {
    if (main() !== 0n) throw Error("reserve failed to preserve contents");
    if (root__fill() !== 0n) throw Error("push failed to preserve contents");
}
"#,
        ])
        .output()
        .unwrap();
    assert_eq!(success(result), b"");
}

#[test]
fn cwd_accepts_an_exact_fit_without_writing_a_terminator() {
    let dir = Scratch::new();
    let source = r#"fn main() -> i64 eff { os } {
        let data: [u8; 4096] = [7; 4096];
        let buf = slice.from_array(data, 0, 4096);
        let n = os.cwd(buf);
        if n < 1 || n >= 4096 { ret 1; }
        if os.cwd(slice.sub(buf, 0, n)) != n { ret 2; }
        if data[n] != 7 { ret 3; }
        if os.cwd(slice.sub(buf, 0, n - 1)) >= 0 { ret 4; }
        ret 0;
    }"#;
    for mode in ["--interp", "--release"] {
        let out = compiler(&dir, source, &["run", mode]).output().unwrap();
        assert_eq!(success(out), b"");
    }
}

#[test]
fn directory_growth_metadata_seek_remove_and_process_state() {
    let dir = Scratch::new();
    fs::create_dir(dir.0.join("entries")).unwrap();
    for i in 0..160 {
        fs::write(
            dir.0
                .join(format!("entries/item-{i:03}-abcdefghijklmnopqrstuvwxyz")),
            [],
        )
        .unwrap();
    }
    let src = include_str!("fixtures/host_files.word");
    let mut build = compiler(&dir, src, &["build", "--release", "-o", "files.exe"]);
    success(build.output().unwrap());
    let result = Command::new(dir.0.join("files.exe"))
        .current_dir(&dir.0)
        .args(["two words", ""])
        .env("WORD_SURFACE_VAR", "present")
        .env("WORD_SURFACE_EMPTY", "")
        .env_remove("WORD_SURFACE_ABSENT")
        .output()
        .unwrap();
    assert_eq!(success(result), b"160\n");
    assert!(!dir.0.join("temporary.bin").exists());
}

#[test]
fn streams_reuse_a_caller_buffer_and_report_readiness() {
    use std::io::Read;

    let dir = Scratch::new();
    let listener = TcpListener::bind(("127.0.0.1", 0)).unwrap();
    let port = listener.local_addr().unwrap().port();
    let src = include_str!("fixtures/reuse_stream.word").replace("42989", &port.to_string());
    let mut cmd = compiler(&dir, &src, &["run", "--release"]);
    let echo = std::thread::spawn(move || {
        let (stream, _) = listener.accept().unwrap();
        std::io::copy(&mut (&stream).take(8), &mut &stream).unwrap()
    });
    assert_eq!(success(cmd.output().unwrap()), b"");
    assert_eq!(echo.join().unwrap(), 8);
}

#[test]
fn dropping_a_vector_joins_its_workers_on_normal_and_early_returns() {
    let dir = Scratch::new();
    let source = include_str!("../../../examples/scoped_workers.word");
    let out = compiler(&dir, source, &["run", "--interp", "--leak-check"])
        .output()
        .unwrap();
    assert!(
        String::from_utf8_lossy(&out.stderr).contains("live_heap_blocks=0"),
        "{out:?}"
    );
    assert_eq!(success(out), b"153\n15\n");
    let out = compiler(&dir, source, &["run", "--release"])
        .output()
        .unwrap();
    assert_eq!(success(out), b"153\n15\n");
}

#[test]
fn scoped_workers_remain_linear_and_charge_join_effects() {
    let dir = Scratch::new();
    let source = r#"use std_sync::*;
        use std_collections::*;
        fn twice(own t: ScopedThread) eff { thread } { scoped_join(t); scoped_join(t); }
        fn reuse_value(own t: ScopedThread) eff { thread } { let x = scoped_join_value(t); scoped_join(t); }
        fn borrow_value(view t: ScopedThread) -> i64 eff { thread } { ret scoped_join_value(t); }
        fn missing(own ts: Vec<ScopedThread>) eff { mem } {}
        fn borrowed(view t: Thread@Running) -> ScopedThread { ret scoped_thread(t); }
        fn reborrow(inout t: Thread@Running) -> ScopedThread { ret scoped_thread(t); }
        fn joined(own t: Thread@Running) eff { thread } { let h = scoped_thread(t); let n = thread.join(t); }
        fn worker(own a: AtomicI64) -> i64 eff { mem, sync } { ret atomic_load(a); }
        fn send(view a: AtomicI64) eff { thread, mem, sync } { let x = scoped_thread(thread.spawn(worker, a)); }
        fn main() -> i64 { ret 0; }"#;
    let out = compiler(&dir, source, &["verify", "--format=human"])
        .output()
        .unwrap();
    assert!(!out.status.success());
    let errors = String::from_utf8_lossy(&out.stderr);
    for (name, code) in [
        ("twice", "E_USE_AFTER_MOVE"),
        ("reuse_value", "E_USE_AFTER_MOVE"),
        ("borrow_value", "E_STACK_ESCAPE"),
        ("borrow_value", "E_VIEW_MUTATE"),
        ("missing", "E_EFFECT_DENIED"),
        ("borrowed", "E_VIEW_MOVE"),
        ("reborrow", "E_VIEW_MOVE"),
        ("joined", "E_USE_AFTER_CONSUME"),
        ("send", "E_THREAD_BORROW"),
    ] {
        assert!(
            errors.lines().any(|l| l.contains(name) && l.contains(code)),
            "{name} {code}\n{errors}"
        );
    }
}

#[test]
fn raw_thread_handles_require_an_owner_with_a_join_operation() {
    let dir = Scratch::new();
    let source = r#"use std_collections::*;
        fn work(i: i64) -> i64 { ret i; }
        fn main() -> i64 eff { thread, mem } {
            let workers: Vec<Thread@Running> = vec_new();
            workers.push(thread.spawn(work, 1));
            ret 0;
        }"#;
    let out = compiler(&dir, source, &["verify", "--format=human"])
        .output()
        .unwrap();
    assert!(!out.status.success());
    let errors = String::from_utf8_lossy(&out.stderr);
    assert!(
        errors.contains("E_RESOURCE_LEAK") && errors.contains("Thread@Running"),
        "{errors}"
    );
}

#[test]
fn scoped_join_values_and_pool_shutdown_release_all_jobs() {
    let dir = Scratch::new();
    let src = include_str!("fixtures/worker_pool.word");
    let interp = compiler(&dir, src, &["run", "--interp", "--leak-check"])
        .output()
        .unwrap();
    assert!(
        String::from_utf8_lossy(&interp.stderr).contains("live_heap_blocks=0"),
        "{interp:?}"
    );
    let expected = b"-1234567890123\n4950\n";
    assert_eq!(success(interp), expected);
    let native = compiler(&dir, src, &["run"]).output().unwrap();
    assert_eq!(success(native), expected);
}

#[test]
fn typed_scoped_returns_move_owned_results_and_join_on_early_return() {
    let dir = Scratch::new();
    let src = include_str!("fixtures/scoped_return.word");
    let interp = compiler(&dir, src, &["run", "--interp", "--leak-check"])
        .output()
        .unwrap();
    assert!(
        String::from_utf8_lossy(&interp.stderr).contains("live_heap_blocks=0"),
        "{interp:?}"
    );
    let expected = b"42\n0\n2\n";
    assert_eq!(success(interp), expected);
    let native = compiler(&dir, src, &["run"]).output().unwrap();
    assert_eq!(success(native), expected);
}

#[test]
fn typed_scoped_endpoints_require_ownership_and_the_thread_effect() {
    let dir = Scratch::new();
    let src = r#"use std_scoped::*;
        fn twice(own worker: ScopedThread<i64>) eff { mem, sync, thread, diverge } {
            let first = worker.join();
            let second = worker.join();
        }
        fn resend(own sender: Completion<i64>) eff { mem, sync, diverge } {
            sender.send(1);
            sender.send(2);
        }
        fn missing(own worker: ScopedThread<i64>) eff { mem, sync } {}
        fn work(own sender: Completion<i64>) -> i64 eff { mem, sync, diverge } {
            sender.send(42);
            ret 0;
        }
        fn borrowed(inout sender: Completion<i64>) eff { mem, sync, thread, diverge } {
            let handle = thread.spawn(work, sender);
            let code = thread.join(handle);
        }
        fn main() -> i64 { ret 0; }"#;
    let out = compiler(&dir, src, &["verify", "--format=human"])
        .output()
        .unwrap();
    assert!(!out.status.success());
    let errors = String::from_utf8_lossy(&out.stderr);
    for (name, code) in [
        ("twice", "E_USE_AFTER_MOVE"),
        ("resend", "E_USE_AFTER_MOVE"),
        ("missing", "E_EFFECT_DENIED"),
        ("borrowed", "E_THREAD_BORROW"),
    ] {
        assert!(
            errors.lines().any(|l| l.contains(name) && l.contains(code)),
            "{name} {code}\n{errors}"
        );
    }
}
