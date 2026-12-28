use std::io::Write;
use std::process::{Command, Stdio};
use std::sync::OnceLock;

use word_ast::ast::Program;
use word_codegen_x64::CodegenX64;
use word_ir::*;
use word_ir_lower::{compile_to_ir, LowerOptions};
use word_parse::lexer::tokenize;
use word_parse::parser::Parser;

const SIGILL_STATUS: i32 = 132;
const SIGSEGV_STATUS: i32 = 139;

fn compile_to_elf_bytes(program: &Program) -> Result<Vec<u8>, String> {
    let module = compile_to_ir(program, LowerOptions::default())?;
    CodegenX64::compile_ir_to_elf_bytes(&module)
}

fn parse(src: &str) -> Program {
    Parser::new(tokenize(src).expect("tokenize"))
        .parse_program()
        .unwrap_or_else(|e| panic!("parse: {:?}\n{}", e, src))
}

fn intrinsic_of(name: &str) -> Option<IntrinsicKind> {
    Some(match name {
        "t_memmove" => IntrinsicKind::MemMove,
        "t_trap" => IntrinsicKind::Trap,
        "t_load" => IntrinsicKind::AtomicLoad,
        "t_store" => IntrinsicKind::AtomicStore,
        "t_cas" => IntrinsicKind::AtomicCas,
        "t_add" => IntrinsicKind::AtomicFetchAdd,
        "t_spawn" => IntrinsicKind::ThreadSpawn,
        "t_join" => IntrinsicKind::ThreadJoin,
        "t_exit" => IntrinsicKind::OsExit,
        "t_env_len" => IntrinsicKind::OsEnvLen,
        "t_sleep" => IntrinsicKind::TimeSleepMs,
        "t_cwd" => IntrinsicKind::OsCwd,
        "t_seek" => IntrinsicKind::FsSeek,
        "t_remove" => IntrinsicKind::FsRemoveFile,
        "t_stat" => IntrinsicKind::FsStat,
        "t_dir" => IntrinsicKind::FsReadDir,
        "t_read_timeout" => IntrinsicKind::NetSetReadTimeout,
        "t_write_timeout" => IntrinsicKind::NetSetWriteTimeout,
        "t_poll" => IntrinsicKind::NetPollReadable,
        "t_try_alloc" => IntrinsicKind::MemTryAlloc,
        "t_read" => IntrinsicKind::FsRead,
        "t_syscall" => IntrinsicKind::OsSyscall6,
        _ => return None,
    })
}

fn module_of(body: &str) -> IrModule {
    let src = format!(
        r#"
        extern "C" {{
            fn t_memmove(d: i64, s: i64, n: i64);
            fn t_trap();
            fn t_load(p: i64) -> i64;
            fn t_store(p: i64, v: i64);
            fn t_cas(p: i64, e: i64, n: i64) -> i64;
            fn t_add(p: i64, d: i64) -> i64;
            fn t_spawn(f: i64, cell: i64) -> i64;
            fn t_join(h: i64) -> i64;
            fn t_exit(c: i64);
            fn t_env_len(p: i64, n: i64) -> i64;
            fn t_sleep(ms: i64) -> i64;
            fn t_cwd(p: i64, n: i64) -> i64;
            fn t_seek(fd: i64, off: i64, whence: i64) -> i64;
            fn t_remove(p: i64, n: i64) -> i64;
            fn t_stat(p: i64, n: i64, out: i64, cap: i64) -> i64;
            fn t_dir(p: i64, n: i64, out: i64, cap: i64) -> i64;
            fn t_read_timeout(fd: i64, ms: i64) -> i64;
            fn t_write_timeout(fd: i64, ms: i64) -> i64;
            fn t_poll(fd: i64, ms: i64) -> i64;
            fn t_try_alloc(n: i64) -> i64;
            fn t_read(fd: i64, p: i64, n: i64) -> i64;
            fn t_syscall(n: i64, a: i64, b: i64, c: i64, d: i64, e: i64, f: i64) -> i64;
            fn fn_worker() -> i64;
        }}
        {}"#,
        body
    );
    let mut module = compile_to_ir(
        &parse(&src),
        LowerOptions {
            keep_pub_exports: true,
        },
    )
    .unwrap_or_else(|e| panic!("lower: {}\n{}", e, src));
    let index = module.fn_index.clone();
    let mut used = Vec::new();
    for func in &mut module.functions {
        if func.name == "worker" {
            let [IrParam::Scalar { val, ty, .. }] = func.params.as_mut_slice() else {
                panic!("expected a single worker argument");
            };
            let ptr = ValueId(func.value_types.len() as u32);
            func.value_types.push(IrType::Ptr);
            func.blocks[0].insts.insert(
                0,
                Inst::Cast {
                    dst: *val,
                    val: ptr,
                    from: IrType::Ptr,
                    to: *ty,
                },
            );
            *val = ptr;
            *ty = IrType::Ptr;
        }
        for inst in func.blocks.iter_mut().flat_map(|b| b.insts.iter_mut()) {
            let Inst::ExternCall {
                dst, name, args, ..
            } = inst
            else {
                continue;
            };
            if let Some(kind) = intrinsic_of(name) {
                if kind == IntrinsicKind::MemTryAlloc {
                    func.value_types[dst.unwrap().0 as usize] = IrType::Ptr;
                }
                used.push(kind);
                *inst = Inst::Intrinsic {
                    dst: *dst,
                    dst_len: None,
                    kind,
                    args: args.clone(),
                };
            } else if let Some(target) = name.strip_prefix("fn_") {
                let dst = dst.expect("address result");
                func.value_types[dst.0 as usize] = IrType::Ptr;
                *inst = Inst::FuncAddr {
                    dst,
                    func: index[target],
                };
            }
        }
    }
    module.used_intrinsics.extend(used);
    module
        .externs
        .retain(|e| intrinsic_of(&e.name).is_none() && !e.name.starts_with("fn_"));
    module
}

fn run_elf(exe: &[u8], script: &str) -> Option<(i32, String)> {
    let mut child = Command::new("docker")
        .args([
            "run",
            "--rm",
            "-i",
            "--init",
            "--pull=never",
            "--network",
            "none",
            "alpine",
        ])
        .args(["sh", "-c"])
        .arg(format!("cat >/tmp/t && chmod +x /tmp/t && {}", script))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .ok()?;
    child.stdin.take()?.write_all(exe).ok()?;
    let out = child.wait_with_output().ok()?;
    Some((
        out.status.code()?,
        String::from_utf8_lossy(&out.stdout).into_owned(),
    ))
}

fn docker_ready() -> bool {
    static READY: OnceLock<bool> = OnceLock::new();
    let ready = *READY.get_or_init(|| {
        compile_to_elf_bytes(&parse("fn main() -> i64 { ret 42; }"))
            .ok()
            .and_then(|exe| run_elf(&exe, "/tmp/t"))
            .is_some_and(|r| r.0 == 42)
    });
    if !ready {
        let _ = writeln!(
            std::io::stderr(),
            "SKIPPED x86_64 execution test (no evidence produced): docker with x86_64 emulation unavailable"
        );
    }
    ready
}

fn run_module(module: &IrModule, script: &str) -> (i32, String) {
    let exe = CodegenX64::compile_ir_to_elf_bytes(module).expect("compile");
    run_elf(&exe, &format!("{{ {}; }}", script)).expect("run in docker")
}

fn check(body: &str, script: &str, status: i32, stdout: &str) {
    let module = module_of(body);
    CodegenX64::compile_ir_to_elf_bytes(&module).expect("compile");
    if !docker_ready() {
        return;
    }
    let (code, out) = run_module(&module, script);
    assert_eq!((code, out.as_str()), (status, stdout), "{}", body);
}

#[test]
fn memmove_handles_both_overlap_directions_and_empty_ranges() {
    check(
        r#"
        fn show(p: i64) eff { io, mem } {
            let i: i64 = 0;
            while i < 8 { let _ = io.print_i64(mem.load_u8(p, i)); i = i + 1; }
            let _ = io.println("");
        }
        fn fill(p: i64) eff { mem } {
            let i: i64 = 0;
            while i < 8 { mem.store_u8(p, i, i + 1); i = i + 1; }
        }
        fn main() -> i64 eff { io, mem, ffi } {
            let p: i64 = mem.alloc(16);
            fill(p); t_memmove(p + 2, p, 6); show(p);
            fill(p); t_memmove(p, p + 2, 6); show(p);
            fill(p); t_memmove(p + 1, p, 0); show(p);
            mem.free(p, 16);
            ret 0;
        }
        "#,
        "/tmp/t",
        0,
        "12123456\n34567878\n12345678\n",
    );
}

#[test]
fn trap_and_allocation_failure_abort_with_sigill() {
    check(
        r#"fn main() -> i64 eff { io, ffi } { let _ = io.println("a"); t_trap(); ret 0; }"#,
        "/tmp/t",
        SIGILL_STATUS,
        "a\n",
    );
    check(
        "fn main() -> i64 eff { mem } { let p: i64 = mem.alloc(1 << 60); ret 0; }",
        "/tmp/t",
        SIGILL_STATUS,
        "",
    );
    check(
        "fn main() -> i64 eff { mem } { let p: i64 = mem.alloc(0); mem.free(p, 0); ret 7; }",
        "/tmp/t",
        7,
        "",
    );
}

#[test]
fn atomics_return_previous_values_and_wrap() {
    check(
        r#"
        fn main() -> i64 eff { io, mem, ffi } {
            let p: i64 = mem.alloc(8);
            t_store(p, 5);
            let _ = io.print_i64(t_load(p)); let _ = io.println("");
            let _ = io.print_i64(t_cas(p, 4, 9)); let _ = io.println("");
            let _ = io.print_i64(t_cas(p, 5, 9223372036854775807)); let _ = io.println("");
            let _ = io.print_i64(t_add(p, 1)); let _ = io.println("");
            let _ = io.print_i64(t_load(p)); let _ = io.println("");
            ret 0;
        }
        "#,
        "/tmp/t",
        0,
        "5\n5\n5\n9223372036854775807\n-9223372036854775808\n",
    );
}

const COUNTER: &str = r#"
    pub fn worker(cell: i64) -> i64 eff { mem, ffi } {
        let i: i64 = 0;
        while i < 100000 { let _ = t_add(cell, 1); i = i + 1; }
        ret 100 + i / 100000;
    }
"#;

#[test]
fn four_threads_add_atomically_and_join_returns_each_result() {
    let body = format!(
        r#"{}
        fn main() -> i64 eff {{ io, mem, ffi }} {{
            let p: i64 = mem.alloc(8);
            let a: i64 = t_spawn(fn_worker(), p);
            let b: i64 = t_spawn(fn_worker(), p);
            let c: i64 = t_spawn(fn_worker(), p);
            let d: i64 = t_spawn(fn_worker(), p);
            let r: i64 = t_join(a) + t_join(b) + t_join(c) + t_join(d);
            let _ = io.print_i64(t_load(p)); let _ = io.println("");
            let _ = io.print_i64(r); let _ = io.println("");
            ret 0;
        }}"#,
        COUNTER
    );
    check(&body, "/tmp/t", 0, "400000\n404\n");
}

#[test]
fn joined_thread_stacks_are_unmapped() {
    check(
        r#"
        pub fn worker(cell: i64) -> i64 { ret cell + 1; }
        fn main() -> i64 eff { io, ffi } {
            let h: i64 = t_spawn(fn_worker(), 41);
            let page: i64 = h - h % 4096;
            let before: i64 = t_syscall(26, page, 4096, 1, 0, 0, 0);
            let r: i64 = t_join(h);
            let after: i64 = t_syscall(26, page, 4096, 1, 0, 0, 0);
            let _ = io.print_i64(before); let _ = io.println("");
            let _ = io.print_i64(r); let _ = io.println("");
            let _ = io.print_i64(after); let _ = io.println("");
            let i: i64 = 0;
            let sum: i64 = 0;
            while i < 200 { sum = sum + t_join(t_spawn(fn_worker(), i)); i = i + 1; }
            let _ = io.print_i64(sum); let _ = io.println("");
            ret 0;
        }
        "#,
        "/tmp/t",
        0,
        "0\n42\n-12\n20100\n",
    );
}

#[test]
fn main_exit_and_os_exit_terminate_every_thread() {
    let spin = r#"
        pub fn worker(cell: i64) -> i64 eff { ffi, diverge } {
            while t_load(cell) == 0 { }
            ret 0;
        }
    "#;
    let body = format!(
        "{} fn main() -> i64 eff {{ mem, ffi }} {{ let h: i64 = t_spawn(fn_worker(), mem.alloc(8)); ret 5; }}",
        spin
    );
    check(&body, "timeout 20 /tmp/t", 5, "");
    check(
        r#"
        pub fn worker(cell: i64) -> i64 eff { ffi } { t_exit(9); ret 0; }
        fn main() -> i64 eff { ffi } { ret t_join(t_spawn(fn_worker(), 0)); }
        "#,
        "timeout 20 /tmp/t",
        9,
        "",
    );
    check(
        r#"
        pub fn worker(cell: i64) -> i64 eff { ffi } { t_trap(); ret 0; }
        fn main() -> i64 eff { ffi } { ret t_join(t_spawn(fn_worker(), 0)); }
        "#,
        "timeout 20 /tmp/t",
        SIGILL_STATUS,
        "",
    );
}

#[test]
fn unbounded_recursion_in_a_thread_hits_the_guard_page() {
    check(
        r#"
        pub fn down(n: i64) -> i64 { if n == 0 { ret 0; } ret down(n - 1) + 1; }
        pub fn worker(cell: i64) -> i64 { ret down(cell); }
        fn main() -> i64 eff { ffi } { ret t_join(t_spawn(fn_worker(), 100000000)); }
        "#,
        "/tmp/t",
        SIGSEGV_STATUS,
        "",
    );
}

#[test]
fn env_lookup_matches_whole_keys_only() {
    let mut body = String::from(
        r#"fn show(k: Slice<u8>) eff { io, ffi } {
            let _ = io.print_i64(t_env_len(str.ptr(k), k.len)); let _ = io.println("");
        }
        fn main() -> i64 eff { io, ffi } {"#,
    );
    for key in ["WK", "WKEY", "W", "WEMPTY", "WK=a"] {
        body.push_str(&format!("show(\"{}\");", key));
    }
    body.push_str("ret 0; }");
    check(
        &body,
        "env -i WKEY=abc WK=a=b WEMPTY= /tmp/t",
        0,
        "3\n3\n-1\n0\n-1\n",
    );
}

#[test]
fn env_value_slice_is_returned_and_empty_when_missing() {
    let src = r#"
        fn main() -> i64 eff { io, os } {
            let _ = io.println(os.env("WK"));
            let _ = io.println(os.env("NOPE"));
            ret os.env_len("WK");
        }
    "#;
    let program = parse(src);
    let exe = compile_to_elf_bytes(&program).expect("compile");
    if !docker_ready() {
        return;
    }
    let (code, out) = run_elf(&exe, "env -i WK=hello /tmp/t").expect("run in docker");
    assert_eq!((code, out.as_str()), (5, "hello\n\n"));
}

#[test]
fn syscall6_passes_all_six_arguments() {
    check(
        r#"
        fn main() -> i64 eff { io, mem, ffi } {
            let buf: i64 = mem.alloc(16);
            mem.store_u8(buf, 0, 'Q');
            let fd: i64 = t_syscall(319, buf, 0, 0, 0, 0, 0);
            let w: i64 = t_syscall(18, fd, buf, 1, 4096, 0, 0);
            let map: i64 = t_syscall(9, 0, 4096, 1, 2, fd, 4096);
            ret mem.load_u8(map, 0) + w;
        }
        "#,
        "/tmp/t",
        82,
        "",
    );
}

#[test]
fn large_frames_are_probed_and_still_run() {
    check(
        r#"
        fn main() -> i64 {
            let a: [i64; 4000] = [7; 4000];
            ret a[0] + a[3999];
        }
        "#,
        "/tmp/t",
        14,
        "",
    );
}

#[test]
fn baremetal_accepts_atomics_and_memmove_but_rejects_os_facilities() {
    let ok = module_of(
        "fn main() -> i64 eff { ffi } { t_store(4096, 1); t_memmove(4096, 4104, 8); ret t_add(4096, 1); }",
    );
    CodegenX64::compile_ir_to_baremetal_bytes(&ok).expect("baremetal atomics");
    for body in [
        "fn main() -> i64 eff { mem, sync, raw_mem, diverge } { sync.wait(4096, 0, 1); ret 0; }",
        "fn main() -> i64 eff { mem, sync, raw_mem } { sync.wake_one(4096, 0); ret 0; }",
        "pub fn worker(c: i64) -> i64 { ret 0; } fn main() -> i64 eff { ffi } { ret t_join(t_spawn(fn_worker(), 0)); }",
        "fn main() -> i64 eff { ffi } { t_exit(1); ret 0; }",
        "fn main() -> i64 eff { ffi } { ret t_env_len(0, 1); }",
        "fn main() -> i64 eff { ffi } { ret t_syscall(0, 0, 0, 0, 0, 0, 0); }",
    ] {
        let err = CodegenX64::compile_ir_to_baremetal_bytes(&module_of(body)).unwrap_err();
        assert!(err.contains("E_TARGET_UNSUPPORTED"), "{}: {}", body, err);
    }
}

#[test]
fn objects_reject_initial_stack_use_and_threads_beside_c_calls() {
    let env = module_of("pub fn f() -> i64 eff { ffi } { ret t_env_len(0, 1); }");
    let err = CodegenX64::compile_ir_to_elf_object_bytes(&env).unwrap_err();
    assert!(err.contains("E_TARGET_UNSUPPORTED"), "{}", err);

    let spawn = "pub fn worker(c: i64) -> i64 { ret c; } pub fn f() -> i64 eff { ffi } { ret t_join(t_spawn(fn_worker(), 1)); }";
    CodegenX64::compile_ir_to_elf_object_bytes(&module_of(spawn)).expect("threads in object");
    let mixed = module_of(&format!(
        "{} extern \"C\" {{ fn puts(x: i64) -> i64; }} pub fn g() -> i64 eff {{ ffi }} {{ ret puts(0); }}",
        spawn
    ));
    let err = CodegenX64::compile_ir_to_elf_object_bytes(&mixed).unwrap_err();
    assert!(err.contains("thread-local storage"), "{}", err);
}

#[test]
fn wrong_intrinsic_arity_is_rejected() {
    let mut module = module_of("fn main() -> i64 eff { ffi } { ret t_load(8); }");
    for inst in module
        .functions
        .iter_mut()
        .flat_map(|f| f.blocks.iter_mut().flat_map(|b| b.insts.iter_mut()))
    {
        if let Inst::Intrinsic { args, .. } = inst {
            args.clear();
        }
    }
    let err = CodegenX64::compile_ir_to_elf_bytes(&module).unwrap_err();
    assert!(err.contains("AtomicLoad expects 1 args"), "{}", err);
}

#[test]
fn source_intrinsics_lower_and_run_with_four_threads() {
    let src = r#"
        fn worker(p: i64) -> i64 eff { sync, raw_mem } {
            let i: i64 = 0;
            while i < 100000 { let _ = atomic.fetch_add(p, 0, 1); i = i + 1; }
            ret 1;
        }
        fn line(v: i64) eff { io } { let _ = io.print_i64(v); let _ = io.println(""); }
        fn main() -> i64 eff { io, mem, os, sync, raw_mem, thread } {
            let p: i64 = mem.alloc(16);
            atomic.store(p, 0, 0);
            let a = thread.spawn(worker, p);
            let b = thread.spawn(worker, p);
            let c = thread.spawn(worker, p);
            let d = thread.spawn(worker, p);
            let r: i64 = thread.join(a) + thread.join(b) + thread.join(c) + thread.join(d);
            line(atomic.load(p, 0));
            line(atomic.cas(p, 0, 400000, 7));
            mem.move_bytes(p, 8, p, 0, 8);
            line(atomic.load(p, 8));
            line(os.env_len("NOPE"));
            line(os.syscall6(3, 999, 0, 0, 0, 0, 0));
            os.exit(r);
            ret 0;
        }
    "#;
    let exe = compile_to_elf_bytes(&parse(src)).expect("compile");
    let trap = compile_to_elf_bytes(&parse("fn main() -> i64 { rt.trap(); ret 0; }"))
        .expect("compile trap");
    if !docker_ready() {
        return;
    }
    let (code, out) = run_elf(&exe, "{ /tmp/t; }").expect("run in docker");
    assert_eq!((code, out.as_str()), (4, "400000\n400000\n7\n-1\n-9\n"));
    let (code, out) = run_elf(&trap, "{ /tmp/t; }").expect("run in docker");
    assert_eq!((code, out.as_str()), (SIGILL_STATUS, ""));
}

#[test]
fn fs_and_net_failures_return_negative_errno() {
    check(
        r#"
        fn line(v: i64) eff { io } { let _ = io.print_i64(v); let _ = io.println(""); }
        fn main() -> i64 eff { io, fs, net } {
            let a: i64 = match fs.open("/nope/x", 0, 0) { FileResult::Ok(h) => 0, FileResult::Err(e) => e };
            line(a);
            let b: i64 = match net.tcp_connect(2130706433, 9) { TcpStreamResult::Ok(h) => 0, TcpStreamResult::Err(e) => e };
            line(b);
            ret 0;
        }
        "#,
        "/tmp/t",
        0,
        "-2\n-111\n",
    );
}

#[test]
fn linux_runtime_emits_only_requested_services_and_rejects_baremetal() {
    for (call, syscall, helper) in [
        ("t_sleep(1)", 35, None),
        ("t_cwd(0, 1)", 79, Some("__word_os_cwd")),
        ("t_seek(0, 0, 1)", 8, None),
        ("t_remove(0, 1)", 87, Some("__word_fs_remove_file")),
        ("t_stat(0, 1, 0, 3)", 4, Some("__word_fs_stat")),
        ("t_dir(0, 1, 0, 3)", 217, Some("__word_fs_read_dir")),
        ("t_read_timeout(0, 1)", 54, None),
        ("t_write_timeout(0, 1)", 54, None),
        ("t_poll(0, 0)", 7, None),
        ("t_try_alloc(1)", 9, None),
    ] {
        let module = module_of(&format!("fn main() -> i64 eff {{ ffi }} {{ ret {call}; }}"));
        verify_module(&module).unwrap();
        let err = CodegenX64::compile_ir_to_baremetal_bytes(&module).unwrap_err();
        assert!(err.contains("E_TARGET_UNSUPPORTED"), "{call}: {err}");
        let (elf, plan) = live::capture(true, || {
            CodegenX64::compile_ir_to_elf_bytes(&module).unwrap()
        });
        assert_eq!(
            plan.unwrap().planned,
            helper.into_iter().map(str::to_owned).collect(),
            "{call}"
        );
        let object = CodegenX64::compile_ir_to_elf_object_bytes(&module).unwrap();
        for artifact in [elf, object] {
            assert!(
                artifact
                    .windows(7)
                    .any(|w| w == [0xb8, syscall, 0, 0, 0, 0x0f, 0x05]),
                "{call}"
            );
        }
    }
}

#[test]
fn linux_runtime_files_stdin_sockets_and_allocation() {
    let module = module_of(
        r#"
        fn files(file: Slice<u8>, dir: Slice<u8>, p: i64) -> i64 eff { ffi, mem } {
            let f: i64 = str.ptr(file);
            let d: i64 = str.ptr(dir);
            if t_cwd(0, 4096) != -22 { ret 9; }
            let n: i64 = t_cwd(p, 4096);
            if n <= 0 { ret 10; }
            if t_cwd(p, n - 1) >= 0 { ret 11; }
            if t_cwd(p, n) != n { ret 12; }
            if t_syscall(1, 1, p, n, 0, 0, 0) != n { ret 13; }
            if t_read(0, p, 8) != 3 { ret 14; }
            if mem.load_u8(p, 0) != 'a' { ret 15; }
            if t_read(0, p, 8) != 0 { ret 16; }
            if t_seek(0, -1, 2) != 2 { ret 17; }
            if t_seek(0, -1, 1) != 1 { ret 18; }
            if t_seek(0, 0, 0) != 0 { ret 19; }
            if t_seek(0, 0, 3) >= 0 { ret 20; }
            if t_stat(f, file.len, p, 2) >= 0 { ret 21; }
            if t_stat(d, dir.len, p, 3) != 0 { ret 22; }
            if t_load(p + 8) != 2 { ret 23; }
            if t_stat(f, file.len, p, 3) != 0 { ret 24; }
            if t_load(p) != 3 { ret 25; }
            if t_load(p + 8) != 1 { ret 26; }
            if t_syscall(1, 1, p + 16, 8, 0, 0, 0) != 8 { ret 27; }
            if t_dir(f, file.len, p, 16384) >= 0 { ret 28; }
            if t_dir(d, dir.len, p, 500) != -75 { ret 29; }
            let count: i64 = t_dir(d, dir.len, p, 16384);
            if count <= 0 { ret 30; }
            if t_dir(d, dir.len, p, count - 1) != -75 { ret 31; }
            if t_dir(d, dir.len, p, count) != count { ret 32; }
            if t_syscall(1, 1, p, count, 0, 0, 0) != count { ret 33; }
            if t_remove(d, dir.len) >= 0 { ret 34; }
            if t_remove(f, 4096) >= 0 { ret 35; }
            t_memmove(p, f, file.len);
            mem.store_u8(p, file.len, 0);
            mem.store_u8(p, file.len + 1, 'x');
            if t_remove(p, file.len + 2) >= 0 { ret 36; }
            if t_remove(f, file.len) != 0 { ret 37; }
            if t_stat(f, file.len, p, 3) >= 0 { ret 38; }
            ret 0;
        }
        fn timeout(fd: i64, opt: i64, p: i64) -> i64 eff { ffi } {
            t_store(p + 16, 16);
            if t_syscall(55, fd, 1, opt, p, p + 16, 0) != 0 { ret -1; }
            ret t_load(p) * 1000 + t_load(p + 8) / 1000;
        }
        fn sockets(p: i64) -> i64 eff { ffi } {
            if t_syscall(53, 1, 1, 0, p, 0, 0) != 0 { ret 40; }
            let a: i64 = t_load(p) & 4294967295;
            let b: i64 = t_load(p) >> 32;
            if t_poll(a, 0) != 0 { ret 41; }
            if t_read_timeout(a, 1500) != 0 { ret 42; }
            if t_write_timeout(a, 2147483647) != 0 { ret 43; }
            if timeout(a, 20, p) != 1500 { ret 55; }
            if timeout(a, 21, p) < 2147483647 { ret 56; }
            if t_read_timeout(a, 0) != 0 { ret 44; }
            if t_write_timeout(a, 0) != 0 { ret 45; }
            if timeout(a, 20, p) != 0 { ret 57; }
            if timeout(a, 21, p) != 0 { ret 58; }
            if t_syscall(1, b, p, 1, 0, 0, 0) != 1 { ret 46; }
            if t_poll(a, 50) != 1 { ret 47; }
            if t_read(a, p, 1) != 1 { ret 48; }
            if t_syscall(3, b, 0, 0, 0, 0, 0) != 0 { ret 49; }
            if t_poll(a, 0) != 1 { ret 50; }
            if t_read(a, p, 1) != 0 { ret 51; }
            if t_syscall(3, a, 0, 0, 0, 0, 0) != 0 { ret 52; }
            if t_poll(a, 0) >= 0 { ret 53; }
            if t_read_timeout(a, 1) >= 0 { ret 54; }
            ret 0;
        }
        fn main() -> i64 eff { mem, ffi } {
            if t_sleep(1) != 0 { ret 1; }
            if t_sleep(-1) >= 0 { ret 2; }
            let p: i64 = t_try_alloc(16384);
            if p == 0 { ret 3; }
            let status: i64 = files("file", "dir", p);
            if status != 0 { ret status; }
            status = sockets(p);
            if status != 0 { ret status; }
            t_store(p, 67108864);
            t_store(p + 8, 67108864);
            if t_syscall(160, 9, p, 0, 0, 0, 0) != 0 { ret 4; }
            mem.free(p, 16384);
            if t_try_alloc(268435456) != 0 { ret 5; }
            ret 0;
        }
    "#,
    );
    verify_module(&module).unwrap();
    let elf = CodegenX64::compile_ir_to_elf_bytes(&module).unwrap();
    assert_eq!(&elf[..4], b"\x7fELF");
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        use std::fs;
        use std::os::unix::ffi::OsStrExt;
        use std::os::unix::fs::{MetadataExt, PermissionsExt};
        let root = std::env::temp_dir().join(format!("word-x64-runtime-{}", std::process::id()));
        fs::create_dir(&root).unwrap();
        let exe = root.join("test");
        fs::write(&exe, elf).unwrap();
        fs::set_permissions(&exe, fs::Permissions::from_mode(0o700)).unwrap();
        let file = root.join("file");
        fs::write(&file, b"abc").unwrap();
        let mtime = fs::metadata(&file).unwrap().mtime();
        fs::create_dir(root.join("dir")).unwrap();
        let mut names = vec![b".".to_vec(), b"..".to_vec()];
        for i in 0..300 {
            let name = format!("entry-{i:03}");
            fs::write(root.join("dir").join(&name), []).unwrap();
            names.push(name.into_bytes());
        }
        let out = Command::new(&exe)
            .current_dir(&root)
            .stdin(fs::File::open(&file).unwrap())
            .output()
            .unwrap();
        assert!(out.status.success(), "{:?}", out.status);
        assert!(!file.exists());
        let cwd = root.canonicalize().unwrap();
        let tail = out.stdout.strip_prefix(cwd.as_os_str().as_bytes()).unwrap();
        let listing = tail
            .strip_prefix(&mtime.to_le_bytes())
            .unwrap()
            .strip_suffix(&[0])
            .unwrap();
        let mut got: Vec<_> = listing.split(|&c| c == 0).map(<[u8]>::to_vec).collect();
        got.sort();
        names.sort();
        assert_eq!(got, names);
        fs::remove_dir_all(root).unwrap();
    }
}
