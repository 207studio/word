mod support;
use support::objdump;

use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

use word_ast::ast::Program;
use word_codegen_pe64::compile_ir_to_pe64_bytes;
use word_ir_lower::{compile_to_ir, LowerOptions};
use word_parse::lexer::tokenize;
use word_parse::parser::Parser;

static COUNTER: AtomicU64 = AtomicU64::new(0);

fn compile_to_pe64_bytes(program: &Program) -> Result<Vec<u8>, String> {
    let module = compile_to_ir(program, LowerOptions::default())?;
    compile_ir_to_pe64_bytes(&module)
}

fn parse(src: &str) -> Program {
    Parser::new(tokenize(src).expect("tokenize"))
        .parse_program()
        .unwrap_or_else(|e| panic!("parse: {:?}\n{}", e, src))
}

fn compile(src: &str) -> Vec<u8> {
    compile_to_pe64_bytes(&parse(src)).unwrap_or_else(|e| panic!("compile: {}\n{}", e, src))
}

struct TempDir(PathBuf);

impl TempDir {
    fn new() -> Self {
        let p = std::env::temp_dir().join(format!(
            "word_pe64_os_{}_{}",
            std::process::id(),
            COUNTER.fetch_add(1, Ordering::Relaxed)
        ));
        std::fs::create_dir_all(&p).expect("temp dir");
        TempDir(p)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

#[derive(Debug, PartialEq, Eq)]
struct Outcome {
    signal: i32,
    exit: Option<u32>,
    stdout: String,
}

fn exited(code: u32, stdout: &str) -> Outcome {
    Outcome {
        signal: 0,
        exit: Some(code),
        stdout: stdout.to_string(),
    }
}

fn docker_ready(image: &str) -> bool {
    Command::new("docker")
        .args(["image", "inspect", image])
        .output()
        .is_ok_and(|o| o.status.success())
}

fn run(src: &str, env: &str) -> Option<Outcome> {
    let pe = compile(src);
    let image = std::env::var("WORD_PE64_EXEC_IMAGE")
        .unwrap_or_else(|_| "debian:bookworm-slim".to_string());
    if !docker_ready(&image) {
        eprintln!("SKIPPED execution: docker image {image} is unavailable");
        return None;
    }
    let dir = TempDir::new();
    let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/support/win_shim.c");
    let built = Command::new("zig")
        .args([
            "cc",
            "-target",
            "x86_64-linux-musl",
            "-O1",
            "-fno-omit-frame-pointer",
            "-o",
        ])
        .arg(dir.0.join("win_shim"))
        .arg(source)
        .output();
    let Ok(built) = built else {
        eprintln!("SKIPPED execution: zig is unavailable");
        return None;
    };
    assert!(
        built.status.success(),
        "harness build failed: {}",
        String::from_utf8_lossy(&built.stderr)
    );
    std::fs::write(dir.0.join("app.exe"), pe).expect("write exe");

    let tar = Command::new("tar")
        .env("COPYFILE_DISABLE", "1")
        .args(["cf", "-", "-C"])
        .arg(&dir.0)
        .arg(".")
        .output()
        .expect("tar");
    let mut child = Command::new("docker")
        .args(["run", "--rm", "-i", "--network", "none", "--pull", "never"])
        .arg(&image)
        .args(["sh", "-c"])
        .arg(format!(
            "mkdir /w && cd /w && tar xf - && env {env} ./win_shim app.exe"
        ))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("docker run");
    child
        .stdin
        .take()
        .expect("stdin")
        .write_all(&tar.stdout)
        .expect("send files");
    let out = child.wait_with_output().expect("docker wait");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "harness failed: {stderr}");
    let line = String::from_utf8_lossy(&out.stdout).into_owned();
    let mut fields = line.trim_end_matches('\n').split(' ').skip(1);
    let signal: i32 = fields.next().and_then(|f| f.parse().ok()).expect("signal");
    let exit = fields.next().expect("exit").parse().ok();
    let hex = fields.next().unwrap_or("");
    let bytes: Vec<u8> = (0..hex.len() / 2)
        .map(|i| u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).expect("hex"))
        .collect();
    let outcome = Outcome {
        signal,
        exit,
        stdout: String::from_utf8_lossy(&bytes).into_owned(),
    };
    if signal != 0 && signal != 4 || signal == 0 && exit.is_none() {
        eprintln!("{stderr}");
    }
    Some(outcome)
}

fn check(src: &str, env: &str, expected: Outcome) {
    if let Some(actual) = run(src, env) {
        assert_eq!(actual, expected, "{src}");
    }
}

fn rd32(pe: &[u8], off: usize) -> u32 {
    u32::from_le_bytes(pe[off..off + 4].try_into().expect("u32"))
}

fn file_offset(pe: &[u8], rva: u32) -> usize {
    let coff = rd32(pe, 0x3c) as usize;
    let count = u16::from_le_bytes([pe[coff + 6], pe[coff + 7]]) as usize;
    let table = coff + 24 + 240;
    (0..count)
        .map(|i| table + i * 40)
        .find_map(|s| {
            let (size, va, raw) = (rd32(pe, s + 8), rd32(pe, s + 12), rd32(pe, s + 20));
            (rva >= va && rva < va + size).then(|| (raw + rva - va) as usize)
        })
        .expect("rva outside sections")
}

fn cstr(pe: &[u8], off: usize) -> String {
    pe[off..]
        .iter()
        .take_while(|&&b| b != 0)
        .map(|&b| b as char)
        .collect()
}

fn imports(pe: &[u8]) -> Vec<(String, Vec<String>)> {
    let opt = rd32(pe, 0x3c) as usize + 24;
    let mut desc = file_offset(pe, rd32(pe, opt + 120));
    let mut out = Vec::new();
    while rd32(pe, desc + 12) != 0 {
        let dll = cstr(pe, file_offset(pe, rd32(pe, desc + 12)));
        let mut thunk = file_offset(pe, rd32(pe, desc));
        let mut names = Vec::new();
        while rd32(pe, thunk) != 0 {
            names.push(cstr(pe, file_offset(pe, rd32(pe, thunk)) + 2));
            thunk += 8;
        }
        names.sort();
        out.push((dll, names));
        desc += 20;
    }
    out
}

fn dll(name: &str, symbols: &[&str]) -> (String, Vec<String>) {
    let mut symbols: Vec<String> = symbols.iter().map(|s| s.to_string()).collect();
    symbols.sort();
    (name.to_string(), symbols)
}

fn assert_disassembles(pe: &[u8]) {
    let dir = TempDir::new();
    let path = dir.0.join("app.exe");
    std::fs::write(&path, pe).expect("write exe");
    let asm = objdump::inspect(&path, "-d");
    assert!(
        !asm.contains("(bad)") && !asm.contains("<unknown>"),
        "{asm}"
    );
}

const FS: &str = r#"
fn put(path: Slice<u8>, flags: i64, data: Slice<u8>) -> i64 eff { fs } {
    ret match fs.open(path, flags, 420) {
        FileResult::Ok(f) => {
            let n: i64 = fs.write(f, data);
            let _ = fs.close(f);
            n
        },
        FileResult::Err(e) => e
    };
}

fn show(v: i64) eff { io } {
    let _ = io.print_i64(v);
    let _ = io.println("");
}

fn dump(path: Slice<u8>) eff { fs, io, mem } {
    let buf: [u8; 64] = [0; 64];
    let s: Slice<u8> = slice.from_array(buf, 0, 64);
    match fs.open(path, 0, 0) {
        FileResult::Ok(f) => {
            let n: i64 = fs.read(f, s);
            let again: i64 = fs.read(f, s);
            let _ = fs.close(f);
            show(n);
            show(again);
            if n >= 0 && n <= 64 {
                let _ = io.println(slice.sub(s, 0, n));
            }
        },
        FileResult::Err(e) => { show(e); }
    };
}

fn main() -> i64 eff { fs, io, mem } {
    show(put("a", 577, "hello"));
    show(put("a", 1025, " world"));
    dump("a");
    show(put("a", 65, "J"));
    dump("a");
    show(put("a", 2, "Y"));
    dump("a");
    show(put("a", 513, "new"));
    dump("a");
    show(put("a", 1537, "xy"));
    show(put("a", 1089, "z"));
    dump("a");
    show(put("b", 1601, "fresh"));
    dump("b");
    show(put("missing", 1, "x"));
    show(put("missing", 513, "x"));
    show(put("a", 193, "x"));
    show(put("a", 512, "x"));
    show(put("a", 3, "x"));
    dump("nope");
    ret 0;
}
"#;

#[test]
fn fs_maps_linux_flags_and_reports_negative_win32_errors() {
    check(
        FS,
        "",
        exited(
            0,
            "5\n6\n11\n0\nhello world\n1\n11\n0\nJello world\n1\n11\n0\nYello world\n\
             3\n3\n0\nnew\n2\n1\n3\n0\nxyz\n5\n5\n0\nfresh\n-2\n-2\n-87\n-87\n-87\n-2\n",
        ),
    );
    let pe = compile(FS);
    assert_eq!(
        imports(&pe),
        vec![dll(
            "KERNEL32.dll",
            &[
                "ExitProcess",
                "GetStdHandle",
                "GetConsoleMode",
                "WriteFile",
                "ReadFile",
                "CreateFileW",
                "MultiByteToWideChar",
                "CloseHandle",
                "GetLastError"
            ]
        )]
    );
    assert_disassembles(&pe);
}

#[test]
fn standard_descriptors_reach_the_standard_handles() {
    check(
        r#"
        fn emit(fd: i64) -> i64 eff { io, fs } {
            ret io.write(fd, str.ptr("via fd\n"), 7);
        }
        fn main() -> i64 eff { io, fs } {
            let a: i64 = emit(1);
            let bad: i64 = emit(1000);
            let _ = io.print_i64(a * 100 - bad);
            ret 0;
        }
        "#,
        "",
        exited(0, "via fd\n706"),
    );
}

const NET: &str = r#"
fn show(v: i64) eff { io } {
    let _ = io.print_i64(v);
    let _ = io.println("");
}

fn main() -> i64 eff { io, net, mem } {
    let buf: [u8; 16] = [0; 16];
    let data: Slice<u8> = slice.from_array(buf, 0, 16);
    match net.tcp_listen(40123) {
        TcpListenerResult::Ok(listener) => {
            match net.tcp_listen(40123) {
                TcpListenerResult::Ok(second) => { let _ = net.close(second); },
                TcpListenerResult::Err(e) => { show(e); }
            };
            match net.tcp_connect(2130706433, 40123) {
                TcpStreamResult::Ok(client) => {
                    match net.tcp_accept(listener) {
                        TcpStreamResult::Ok(server) => {
                            show(net.send(client, "PING"));
                            let n: i64 = net.recv(server, data);
                            show(n);
                            if n >= 0 && n <= 16 {
                                let _ = io.println(slice.sub(data, 0, n));
                            }
                            show(net.close(client));
                            show(net.recv(server, data));
                            let _ = net.close(server);
                        },
                        TcpStreamResult::Err(e) => { show(e); }
                    };
                },
                TcpStreamResult::Err(e) => { show(e); }
            };
            show(net.close(listener));
        },
        TcpListenerResult::Err(e) => { show(e); }
    };
    match net.tcp_connect(2130706433, 40999) {
        TcpStreamResult::Ok(c) => { let _ = net.close(c); },
        TcpStreamResult::Err(e) => { show(e); }
    };
    ret 0;
}
"#;

#[test]
fn net_round_trip_over_winsock_imports() {
    check(NET, "", exited(0, "-10048\n4\n4\nPING\n0\n0\n0\n-10061\n"));
    let pe = compile(NET);
    assert_eq!(
        imports(&pe)[1],
        dll(
            "WS2_32.dll",
            &[
                "WSAStartup",
                "WSAGetLastError",
                "socket",
                "setsockopt",
                "bind",
                "listen",
                "closesocket",
                "accept",
                "connect",
                "send",
                "recv"
            ]
        )
    );
    assert_disassembles(&pe);
}

#[test]
fn sync_wait_and_wake_exchange_signals_on_windows() {
    let pe = compile(
        r#"
        fn worker(p: i64) -> i64 eff { mem, sync, raw_mem, diverge } {
            for i in 0..64 {
                while atomic.load(p, 8) == 4294967297 { sync.wait(p, 8, 1); }
                atomic.store(p, 8, 4294967297);
                sync.wake_one(p, 8);
            }
            ret 42;
        }
        fn main() -> i64 eff { mem, thread, sync, raw_mem, diverge } {
            let p = mem.alloc(16);
            atomic.store(p, 8, 4294967297);
            sync.wake_one(p, 8);
            sync.wait(p, 8, 2);
            let h = thread.spawn(worker, p);
            for i in 0..64 {
                atomic.store(p, 8, 2);
                sync.wake_one(p, 8);
                while atomic.load(p, 8) == 2 { sync.wait(p, 8, 4294967298); }
            }
            let result = thread.join(h);
            mem.free(p, 16);
            ret result;
        }
    "#,
    );
    assert_disassembles(&pe);
    if cfg!(all(windows, target_arch = "x86_64")) {
        let dir = TempDir::new();
        let exe = dir.0.join("sync.exe");
        std::fs::write(&exe, pe).unwrap();
        let mut child = Command::new(exe).spawn().unwrap();
        let start = std::time::Instant::now();
        loop {
            if let Some(status) = child.try_wait().unwrap() {
                assert_eq!(status.code(), Some(42));
                break;
            }
            if start.elapsed().as_secs() >= 15 {
                child.kill().unwrap();
                child.wait().unwrap();
                panic!("sync handshake timed out");
            }
            std::thread::sleep(std::time::Duration::from_millis(10));
        }
    }
}

const THREADS: &str = r#"
fn worker(cell: i64) -> i64 eff { sync, raw_mem } {
    let i: i64 = 0;
    while i < 20000 {
        let _ = atomic.fetch_add(cell, 0, 1);
        i = i + 1;
    }
    ret 1099511627776 + i;
}

fn main() -> i64 eff { io, mem, thread, sync, raw_mem } {
    let cell: i64 = mem.alloc(8);
    atomic.store(cell, 0, 0);
    let a = thread.spawn(worker, cell);
    let b = thread.spawn(worker, cell);
    let c = thread.spawn(worker, cell);
    let d = thread.spawn(worker, cell);
    let sum: i64 = thread.join(a) + thread.join(b) + thread.join(c) + thread.join(d);
    let _ = io.print_i64(sum);
    let _ = io.println("");
    let _ = io.print_i64(atomic.load(cell, 0));
    mem.free(cell, 8);
    ret 0;
}
"#;

#[test]
fn threads_return_full_i64_results_and_share_atomics() {
    check(THREADS, "", exited(0, "4398046591104\n80000"));
    let pe = compile(THREADS);
    assert_eq!(
        imports(&pe),
        vec![dll(
            "KERNEL32.dll",
            &[
                "ExitProcess",
                "GetStdHandle",
                "GetConsoleMode",
                "WriteFile",
                "VirtualAlloc",
                "VirtualFree",
                "CreateThread",
                "GetLastError",
                "WaitForSingleObject",
                "CloseHandle"
            ]
        )]
    );
    assert_disassembles(&pe);
}

#[test]
fn concurrent_first_net_calls_start_winsock_once() {
    check(
        r#"
        fn serve(port: i64) -> i64 eff { net } {
            ret match net.tcp_listen(port) {
                TcpListenerResult::Ok(l) => { let _ = net.close(l); 1 },
                TcpListenerResult::Err(e) => 0
            };
        }
        fn main() -> i64 eff { net, mem, thread } {
            let a = thread.spawn(serve, 40201);
            let b = thread.spawn(serve, 40202);
            let c = thread.spawn(serve, 40203);
            let d = thread.spawn(serve, 40204);
            ret thread.join(a) + thread.join(b) + thread.join(c) + thread.join(d);
        }
        "#,
        "",
        exited(4, ""),
    );
}

const ENV: &str = r#"
fn show(v: i64) eff { io } {
    let _ = io.print_i64(v);
    let _ = io.println("");
}

fn first_bytes(a: Slice<u8>, b: Slice<u8>) -> i64 {
    if a.len > 0 && b.len > 0 {
        ret slice.load_u8(a, 0) * 1000 + slice.load_u8(b, 0);
    }
    ret -1;
}

fn main() -> i64 eff { io, os, mem } {
    show(os.env_len("WK"));
    show(os.env_len("NOPE"));
    show(os.env_len("WE"));
    show(os.env_len("A=B"));
    show(os.env_len("키🦀"));
    show(os.env_len("키🦀\0bad"));
    show(os.env_len(slice.sub("키🦀", 0, 1)));
    let _ = io.println(os.env("키🦀"));
    let _ = io.println(os.env("WK"));
    let _ = io.println(os.env("NOPE"));
    let _ = io.println(os.env("WE"));
    show(first_bytes(os.env("WK"), os.env("WL")));
    show(first_bytes(os.env("키🦀"), os.env("WL")));
    let i: i64 = 0;
    let total: i64 = 0;
    while i < 3000 {
        total = total + os.env_len("WK") + os.env_len("WL");
        i = i + 1;
    }
    show(total);
    ret 0;
}
"#;

#[test]
fn environment_lookups_keep_earlier_values_alive() {
    check(
        ENV,
        "WK=value WL=zz WE= 키🦀=한글🌍",
        exited(
            0,
            "5\n-1\n0\n-1\n10\n-1\n-1\n한글🌍\nvalue\n\n\n118122\n237122\n21000\n",
        ),
    );
    let pe = compile(ENV);
    assert_eq!(
        imports(&pe),
        vec![dll(
            "KERNEL32.dll",
            &[
                "ExitProcess",
                "GetStdHandle",
                "GetConsoleMode",
                "WriteFile",
                "VirtualAlloc",
                "VirtualFree",
                "MultiByteToWideChar",
                "GetEnvironmentVariableW",
                "WideCharToMultiByte",
            ]
        )]
    );
    assert_disassembles(&pe);
}

#[test]
fn memmove_handles_both_overlap_directions() {
    check(
        r#"
        fn show(p: i64) eff { io, raw_mem, mem } {
            let i: i64 = 0;
            while i < 8 {
                let _ = io.print_i64(mem.load_u8(p, i));
                i = i + 1;
            }
            let _ = io.println("");
        }
        fn fill(p: i64) eff { mem, raw_mem } {
            let i: i64 = 0;
            while i < 8 {
                mem.store_u8(p, i, i + 1);
                i = i + 1;
            }
        }
        fn main() -> i64 eff { io, mem, raw_mem } {
            let p: i64 = mem.alloc(16);
            fill(p);
            mem.move_bytes(p, 2, p, 0, 6);
            show(p);
            fill(p);
            mem.move_bytes(p, 0, p, 2, 6);
            show(p);
            fill(p);
            mem.move_bytes(p, 1, p, 0, 0);
            show(p);
            mem.free(p, 16);
            ret 0;
        }
        "#,
        "",
        exited(0, "12123456\n34567878\n12345678\n"),
    );
}

#[test]
fn atomics_return_previous_values_and_wrap() {
    check(
        r#"
        fn show(v: i64) eff { io } {
            let _ = io.print_i64(v);
            let _ = io.println("");
        }
        fn main() -> i64 eff { io, mem, sync, raw_mem } {
            let p: i64 = mem.alloc(16);
            atomic.store(p, 8, 5);
            show(atomic.load(p, 8));
            show(atomic.cas(p, 8, 4, 9));
            show(atomic.cas(p, 8, 5, 9223372036854775807));
            show(atomic.fetch_add(p, 8, 1));
            show(atomic.load(p, 8));
            show(atomic.load(p, 0));
            ret 0;
        }
        "#,
        "",
        exited(0, "5\n5\n5\n9223372036854775807\n-9223372036854775808\n0\n"),
    );
}

#[test]
fn trap_aborts_and_os_exit_ends_the_process_from_any_depth() {
    check(
        r#"fn main() -> i64 eff { io } { let _ = io.println("a"); rt.trap(); }"#,
        "",
        Outcome {
            signal: 4,
            exit: None,
            stdout: "a\n".to_string(),
        },
    );
    let exit = r#"
        fn leave(code: i64) -> i64 eff { os } { os.exit(code); }
        fn main() -> i64 eff { io, os } {
            let _ = io.println("b");
            let x: i64 = leave(1234567);
            let _ = io.println("unreachable");
            ret x;
        }
    "#;
    check(exit, "", exited(1234567, "b\n"));
    assert_eq!(
        imports(&compile(exit)),
        vec![dll(
            "KERNEL32.dll",
            &["ExitProcess", "GetStdHandle", "WriteFile", "GetConsoleMode"]
        )]
    );
}

#[test]
fn os_exit_flushes_the_c_runtime_first() {
    check(
        r#"
        extern "C" { fn t_identity(v: i64) -> i64; }
        fn main() -> i64 eff { os, ffi } { os.exit(t_identity(9)); }
        "#,
        "",
        exited(9, "[flush]"),
    );
}

#[test]
fn imports_follow_each_network_operation_and_builds_are_deterministic() {
    let close_only = "fn main() -> i64 eff { net } { ret net.close(5); }";
    let pe = compile(close_only);
    assert_eq!(
        imports(&pe),
        vec![
            dll("KERNEL32.dll", &["ExitProcess"]),
            dll(
                "WS2_32.dll",
                &["WSAStartup", "WSAGetLastError", "closesocket"]
            ),
        ]
    );
    assert_eq!(pe, compile(close_only));
    for src in [FS, NET, THREADS, ENV] {
        assert_eq!(compile(src), compile(src));
    }
    check(close_only, "", exited(-10038i32 as u32, ""));
}

#[test]
fn linux_only_facilities_still_fail_closed() {
    for (src, needle) in [
        (
            "fn main() -> i64 eff { os, raw_mem } { ret os.syscall6(39, 0, 0, 0, 0, 0, 0); }",
            "os.syscall6",
        ),
        (
            r#"fn main() -> i64 eff { os } { ret os.exec_sh("true"); }"#,
            "os.exec_sh",
        ),
    ] {
        let err = compile_to_pe64_bytes(&parse(src)).unwrap_err();
        assert!(err.contains(needle), "{needle}: {err}");
    }
}

fn checked_plan(src: &str) -> word_ir::live::RuntimePlan {
    use std::collections::{BTreeMap, BTreeSet};
    use word_ir::live::{capture, SpanKind};
    let (pe, plan) = capture(true, || compile(src));
    assert_eq!(pe, compile(src));
    let plan = plan.unwrap();
    let opt = rd32(&pe, 0x3c) as usize + 24;
    let text = opt + 240;
    let raw = rd32(&pe, text + 20) as usize;
    let va = rd32(&pe, text + 12);
    let mut slots = BTreeMap::new();
    let mut desc = file_offset(&pe, rd32(&pe, opt + 120));
    while rd32(&pe, desc + 12) != 0 {
        let dll = cstr(&pe, file_offset(&pe, rd32(&pe, desc + 12)));
        let mut slot = file_offset(&pe, rd32(&pe, desc + 16));
        while rd32(&pe, slot) != 0 {
            let name = cstr(&pe, file_offset(&pe, rd32(&pe, slot)) + 2);
            slots.insert(format!("{dll}!{name}"), slot);
            slot += 8;
        }
        desc += 20;
    }
    assert_eq!(plan.imports, slots.keys().cloned().collect());
    let mut reachable = plan.roots.clone();
    let mut pending: Vec<_> = reachable.iter().cloned().collect();
    while let Some(name) = pending.pop() {
        let span = plan.spans.iter().find(|s| s.owner == name).unwrap();
        for edge in &span.relocations {
            assert!(span.start <= edge.offset && edge.offset + 4 <= span.end);
            let rip = va + (edge.offset + 4 - raw) as u32;
            let target = file_offset(&pe, rip.wrapping_add(rd32(&pe, edge.offset)));
            if let Some(&slot) = slots.get(&edge.target) {
                assert_eq!(target, slot);
                assert_eq!(&pe[edge.offset - 2..edge.offset], &[0xff, 0x15]);
                reachable.insert(edge.target.clone());
            } else {
                assert_eq!(
                    target,
                    plan.spans
                        .iter()
                        .find(|s| s.owner == edge.target)
                        .unwrap()
                        .start
                );
                if reachable.insert(edge.target.clone()) {
                    pending.push(edge.target.clone());
                }
            }
        }
    }
    assert!(plan.imports.is_subset(&reachable));
    let mut cursor = raw;
    let mut helpers = BTreeSet::new();
    for span in plan.spans.iter().filter(|s| s.section == ".text") {
        assert_eq!(cursor, span.start);
        cursor = span.end;
        assert!(reachable.contains(&span.owner), "{}", span.owner);
        if span.kind == SpanKind::Helper {
            helpers.insert(span.owner.clone());
        }
    }
    assert_eq!(cursor, raw + rd32(&pe, text + 8) as usize);
    assert_eq!(helpers, plan.planned);
    plan
}

#[test]
fn actual_fixups_cover_runtime_dependencies_and_iat_slots() {
    for src in [FS, NET, THREADS, ENV] {
        checked_plan(src);
    }
    let plan = checked_plan("fn main() -> i64 eff { net } { ret net.close(5); }");
    assert_eq!(
        plan.planned,
        ["$win.NetClose", "$win.NetStartup", "$win.WsaError"]
            .map(String::from)
            .into()
    );
    let plan = checked_plan(
        r#"
        extern "C" fn resize(p: i64) -> i64 eff { mem, raw_mem } { ret mem.realloc(p, 16, 32); }
        fn main() -> i64 { ret 0; }
    "#,
    );
    assert_eq!(plan.exports, ["resize".into()].into());
    assert_eq!(
        plan.planned,
        ["$win.WinAlloc", "$win.WinFree", "$win.WinRealloc"]
            .map(String::from)
            .into()
    );
    assert_eq!(
        plan.imports,
        [
            "KERNEL32.dll!ExitProcess",
            "KERNEL32.dll!VirtualAlloc",
            "KERNEL32.dll!VirtualFree"
        ]
        .map(String::from)
        .into()
    );
}

#[test]
fn crt_flush_follows_calls_and_both_exit_paths() {
    let plan = checked_plan(r#"extern "C" fn labs(v: i64) -> i64; fn main() -> i64 { ret 0; }"#);
    assert_eq!(plan.imports, ["KERNEL32.dll!ExitProcess".into()].into());
    let plan = checked_plan(
        r#"
        extern "C" fn labs(v: i64) -> i64;
        fn main() -> i64 eff { os, ffi } { os.exit(labs(-1)); }
    "#,
    );
    assert_eq!(
        plan.imports,
        [
            "KERNEL32.dll!ExitProcess",
            "msvcrt.dll!labs",
            "msvcrt.dll!fflush"
        ]
        .map(String::from)
        .into()
    );
    for owner in ["$start", "main"] {
        let span = plan.spans.iter().find(|s| s.owner == owner).unwrap();
        let targets = span
            .relocations
            .iter()
            .map(|e| e.target.as_str())
            .collect::<Vec<_>>();
        assert!(targets.ends_with(&["msvcrt.dll!fflush", "KERNEL32.dll!ExitProcess"]));
    }
}

const PROCESS: &str = include_str!("support/process.word");
const FILES: &str = include_str!("support/files.word");
const POLL: &str = include_str!("support/poll.word");

#[test]
fn runtime_imports_follow_live_windows_operations() {
    for (src, required) in [
        (
            PROCESS,
            &[
                "GetCommandLineW",
                "LocalFree",
                "MultiByteToWideChar",
                "GetEnvironmentVariableW",
                "WideCharToMultiByte",
                "GetStdHandle",
                "ReadFile",
                "Sleep",
                "VirtualAlloc",
                "VirtualFree",
            ][..],
        ),
        (
            FILES,
            &[
                "GetCurrentDirectoryW",
                "SetFilePointerEx",
                "GetFileAttributesExW",
                "GetFileAttributesW",
                "GetLastError",
                "DeleteFileW",
                "FindFirstFileW",
                "FindNextFileW",
                "FindClose",
            ],
        ),
        (
            POLL,
            &["WSAStartup", "setsockopt", "select", "WSAGetLastError"],
        ),
    ] {
        let plan = checked_plan(src);
        let dll = if src == POLL {
            "WS2_32.dll"
        } else {
            "KERNEL32.dll"
        };
        for name in required {
            assert!(plan.imports.contains(&format!("{dll}!{name}")), "{name}");
        }
        assert_eq!(
            plan.imports.contains("SHELL32.dll!CommandLineToArgvW"),
            src == PROCESS
        );
        assert_disassembles(&compile(src));
    }
    let plan = checked_plan("fn main() -> i64 eff { mem } { ret mem.try_alloc(32); }");
    assert_eq!(plan.planned, ["$win.WinTryAlloc".into()].into());
    assert_eq!(
        plan.imports,
        [
            "KERNEL32.dll!ExitProcess".into(),
            "KERNEL32.dll!VirtualAlloc".into()
        ]
        .into()
    );
    let plan =
        checked_plan("fn dead() -> i64 eff { os } { ret os.argc(); } fn main() -> i64 { ret 0; }");
    assert_eq!(plan.imports, ["KERNEL32.dll!ExitProcess".into()].into());
}

#[cfg(all(windows, target_arch = "x86_64"))]
#[test]
fn native_process_arguments_stdin_and_environment() {
    let dir = TempDir::new();
    let exe = dir.0.join("quoted app.exe");
    std::fs::write(&exe, compile(PROCESS)).unwrap();
    let mut child = Command::new(exe)
        .args(["two words", "a\"b", "", "한글🦀"])
        .env("WK", "value")
        .env("WE", "")
        .env("키🦀", "한글🌍")
        .env("빈값", "")
        .env_remove("없는키")
        .env_remove("MISSING")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(b"hi\nZ").unwrap();
    let out = child.wait_with_output().unwrap();
    assert_eq!(out.status.code(), Some(0));
    assert_eq!(
        out.stdout,
        "two words\na\"b\n한글🦀\nvalue\n한글🌍\n".as_bytes()
    );
}

#[cfg(all(windows, target_arch = "x86_64"))]
#[test]
fn native_file_metadata_seek_and_complete_directory_retry() {
    let dir = TempDir::new();
    let cwd = dir.0.join("작업");
    std::fs::create_dir(&cwd).unwrap();
    let exe = dir.0.join("files.exe");
    std::fs::write(&exe, compile(FILES)).unwrap();
    let path = cwd.join("한 글");
    std::fs::write(&path, b"12345").unwrap();
    std::fs::File::options()
        .write(true)
        .open(&path)
        .unwrap()
        .set_modified(std::time::UNIX_EPOCH + std::time::Duration::from_secs(1700000000))
        .unwrap();
    std::fs::write(cwd.join("other"), b"").unwrap();
    let out = Command::new(exe).current_dir(&cwd).output().unwrap();
    assert_eq!(out.status.code(), Some(0));
    let stdout = String::from_utf8(out.stdout).unwrap();
    let (actual, entries) = stdout.split_once('\n').unwrap();
    assert_eq!(
        std::fs::canonicalize(actual).unwrap(),
        cwd.canonicalize().unwrap()
    );
    let mut names = entries
        .strip_suffix("\0\n")
        .unwrap()
        .split('\0')
        .filter(|s| !matches!(*s, "." | ".."))
        .collect::<Vec<_>>();
    names.sort_unstable();
    assert_eq!(names, ["other", "한 글"]);
    assert!(!path.exists());
    std::fs::remove_file(cwd.join("other")).unwrap();
    std::fs::remove_dir(cwd).unwrap();
}

#[cfg(all(windows, target_arch = "x86_64"))]
#[test]
fn native_socket_timeouts_poll_and_eof() {
    let listener = std::net::TcpListener::bind(("127.0.0.1", 0)).unwrap();
    let port = listener.local_addr().unwrap().port();
    let dir = TempDir::new();
    let exe = dir.0.join("poll.exe");
    std::fs::write(&exe, compile(&POLL.replace("40381", &port.to_string()))).unwrap();
    drop(listener);
    assert_eq!(Command::new(exe).status().unwrap().code(), Some(0));
}
