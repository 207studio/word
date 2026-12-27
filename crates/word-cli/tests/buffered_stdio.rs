mod support;

use std::fs;
use std::io::{Read, Write};
use std::process::{Command, Output, Stdio};
use std::sync::mpsc;
use std::thread;
use std::time::Duration;
use support::Scratch;

fn success(output: Output) -> Vec<u8> {
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    output.stdout
}

fn programs(dir: &Scratch, source: &str) -> [Command; 2] {
    fs::write(dir.0.join("main.word"), source).unwrap();
    success(
        dir.wordc(&[
            "build",
            "main.word",
            "--no-cache",
            "--release",
            "-o",
            "app.exe",
        ])
        .output()
        .unwrap(),
    );
    [
        dir.wordc(&["run", "--interp", "--no-cache", "main.word"]),
        Command::new(dir.0.join("app.exe")),
    ]
}

#[test]
fn long_line_capacity_mixed_binary_reads_and_eof() {
    let dir = Scratch::new();
    let source = r#"fn main() -> i64 eff { io } {
        let data: [u8; 65537] = [0; 65537];
        let buf = slice.from_array(data, 0, 65537);
        if io.read_line(buf) != 65537 { ret 1; }
        io.write_slice(buf);
        if io.read_line(buf) != 2 { ret 2; }
        io.write_slice(slice.sub(buf, 0, 2));
        if io.read(slice.sub(buf, 0, 3)) != 3 { ret 3; }
        io.write_slice(slice.sub(buf, 0, 3));
        if io.read_line(buf) != 4 { ret 4; }
        io.write_slice(slice.sub(buf, 0, 4));
        io.println(io.read_line(buf));
        io.println(io.read(buf));
        ret 0;
    }"#;
    let mut input: Vec<_> = (0..65537).map(|i| b'a' + (i % 26) as u8).collect();
    input.extend_from_slice(b"\r\n\0Z\nlast");
    fs::write(dir.0.join("input"), &input).unwrap();
    input.extend_from_slice(b"0\n0\n");
    for mut cmd in programs(&dir, source) {
        let file = fs::File::open(dir.0.join("input")).unwrap();
        let out = success(cmd.stdin(file).output().unwrap());
        assert_eq!(out.len(), input.len());
        assert_eq!(out.iter().zip(&input).position(|(a, b)| a != b), None);
    }
}

#[test]
fn raw_stdout_completes_pipe_prompt_and_exit_drains_numbers() {
    let dir = Scratch::new();
    let source = r#"fn main() -> i64 eff { io, fs, os } {
        let data: [u8; 16] = [0; 16];
        let buf = slice.from_array(data, 0, 16);
        io.print("prompt");
        if io.write_slice(1, ">") != 1 { ret 3; }
        if io.read(buf) != 1 { ret 1; }
        io.print_i64(-123);
        io.println(456);
        io.print("done");
        os.exit(7);
        ret 2;
    }"#;
    for mut cmd in programs(&dir, source) {
        let mut child = cmd
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        let mut stdout = child.stdout.take().unwrap();
        let (tx, rx) = mpsc::channel();
        let reader = thread::spawn(move || {
            let mut prompt = [0; 7];
            stdout.read_exact(&mut prompt).unwrap();
            tx.send(prompt.to_vec()).unwrap();
            let mut tail = Vec::new();
            stdout.read_to_end(&mut tail).unwrap();
            tx.send(tail).unwrap();
        });
        let prompt = rx.recv_timeout(Duration::from_secs(10));
        let mut stdin = child.stdin.take().unwrap();
        let sent = stdin.write_all(b"x");
        let tail = rx.recv_timeout(Duration::from_secs(10));
        if tail.is_err() {
            let _ = child.kill();
        }
        drop(stdin);
        let code = child.wait().unwrap();
        assert_eq!(prompt.unwrap(), *b"prompt>");
        sent.unwrap();
        assert_eq!(code.code(), Some(7));
        reader.join().unwrap();
        assert_eq!(tail.unwrap(), b"-123456\ndone");
    }
}

#[cfg(any(target_os = "macos", target_os = "linux"))]
fn prompts(dir: &Scratch) -> Command {
    let source = r#"fn main() -> i64 eff { io, fs, mem } {
        let data: [u8; 1] = [0; 1];
        let buf = slice.from_array(data, 0, 1);
        let n = match fs.open("/dev/stdin", 0, 0) {
            FileResult::Ok(f) => {
                io.print("file>");
                let count = fs.read(f, buf);
                let _ = fs.close(f);
                count
            },
            FileResult::Err(_) => { ret 1; }
        };
        if n != 1 { ret 2; }
        io.print("text>");
        if io.read(buf) != 1 { ret 3; }
        if io.write_slice(2, "ready") != 5 { ret 4; }
        ret 0;
    }"#;
    let [_, native] = programs(dir, source);
    native
}

#[cfg(any(target_os = "macos", target_os = "linux"))]
#[test]
fn pipe_keeps_prompts_buffered_across_reads_and_other_descriptors() {
    let dir = Scratch::new();
    let (mut output, stdout) = std::io::pipe().unwrap();
    let mut child = prompts(&dir)
        .stdin(Stdio::piped())
        .stderr(stdout.try_clone().unwrap())
        .stdout(stdout)
        .spawn()
        .unwrap();
    let mut input = child.stdin.take().unwrap();
    input.write_all(b"xy").unwrap();
    assert!(child.wait().unwrap().success());
    let mut bytes = Vec::new();
    output.read_to_end(&mut bytes).unwrap();
    assert_eq!(bytes, b"readyfile>text>");
}

#[test]
fn redirected_console_order_agrees_between_execution_modes() {
    let dir = Scratch::new();
    let source = r#"fn main() -> i64 eff { io, fs } {
        let data: [u8; 1] = [0; 1];
        let buf = slice.from_array(data, 0, 1);
        io.println("pending");
        if io.read_line(buf) != 1 { ret 1; }
        if io.write_slice(2, "ready") != 5 { ret 2; }
        ret 0;
    }"#;
    for mut command in programs(&dir, source) {
        let (mut output, stdout) = std::io::pipe().unwrap();
        let mut child = command
            .stdin(Stdio::piped())
            .stderr(stdout.try_clone().unwrap())
            .stdout(stdout)
            .spawn()
            .unwrap();
        drop(command);
        child.stdin.take().unwrap().write_all(b"x").unwrap();
        assert!(child.wait().unwrap().success());
        let mut bytes = Vec::new();
        output.read_to_end(&mut bytes).unwrap();
        assert_eq!(bytes, b"readypending\n");
    }
}

#[cfg(any(target_os = "macos", target_os = "linux"))]
#[test]
fn terminal_shows_each_prompt_before_input() {
    use std::ffi::{c_char, c_int, c_void};
    use std::os::fd::FromRawFd;
    use std::ptr::null_mut;

    #[cfg_attr(target_os = "linux", link(name = "util"))]
    unsafe extern "C" {
        fn openpty(
            master: *mut c_int,
            slave: *mut c_int,
            name: *mut c_char,
            term: *mut c_void,
            size: *mut c_void,
        ) -> c_int;
    }
    let dir = Scratch::new();
    let mut command = prompts(&dir);
    let (mut master, mut slave) = (-1, -1);
    let (mut output, terminal) = unsafe {
        assert_eq!(
            openpty(&mut master, &mut slave, null_mut(), null_mut(), null_mut()),
            0
        );
        (fs::File::from_raw_fd(master), fs::File::from_raw_fd(slave))
    };
    let mut child = command
        .stdin(Stdio::piped())
        .stdout(terminal)
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    drop(command);
    let (tx, rx) = mpsc::channel();
    let reader = thread::spawn(move || {
        for _ in 0..2 {
            let mut prompt = [0; 5];
            output.read_exact(&mut prompt).unwrap();
            tx.send(prompt).unwrap();
        }
        output
    });
    for expected in [b"file>", b"text>"] {
        let prompt = rx.recv_timeout(Duration::from_secs(10));
        if prompt.is_err() {
            let _ = child.kill();
            let _ = child.wait();
        }
        assert_eq!(&prompt.unwrap(), expected);
        child.stdin.as_mut().unwrap().write_all(b"x").unwrap();
    }
    let result = child.wait_with_output().unwrap();
    assert!(result.status.success());
    assert_eq!(result.stderr, b"ready");
    reader.join().unwrap();
}

#[test]
fn mixed_numeric_output_preserves_order_and_flushes_on_return() {
    let dir = Scratch::new();
    let source = r#"fn main() -> i64 eff { io } {
        io.print("x");
        io.println(-9223372036854775807-1);
        io.print_i64(9223372036854775807);
        io.println();
        io.println(1.5);
        let hi: u64 = 18446744073709551615;
        io.print(hi);
        io.print("!");
        ret 0;
    }"#;
    for mut cmd in programs(&dir, source) {
        assert_eq!(
            success(cmd.output().unwrap()),
            b"x-9223372036854775808\n9223372036854775807\n1.5\n18446744073709551615!"
        );
    }
}

#[test]
fn raw_stdout_write_stays_between_console_writes() {
    let dir = Scratch::new();
    let source = r#"fn emit(fd: i64) -> i64 eff { io, fs } {
        ret io.write(fd, str.ptr("raw"), 3);
    }
    fn main() -> i64 eff { io, fs } {
        let data: [u8; 4096] = [97; 4096];
        data[0] = 10;
        io.print("before");
        if emit(1) != 3 { ret 1; }
        if io.write_slice(1, slice.from_array(data, 0, 4096)) != 4096 { ret 2; }
        io.print("after");
        ret 0;
    }"#;
    let mut expected = b"beforeraw\n".to_vec();
    expected.extend([b'a'; 4095]);
    expected.extend_from_slice(b"after");
    let path = dir.0.join("stdout");
    for mut command in programs(&dir, source) {
        let file = fs::File::create(&path).unwrap();
        success(command.stdout(file).output().unwrap());
        assert_eq!(fs::read(&path).unwrap(), expected);
    }
}

#[cfg(target_os = "macos")]
#[test]
fn foreign_output_follows_the_console_prefix() {
    let dir = Scratch::new();
    let source = r#"extern "C" { fn write(fd: i32, p: i64, n: i64) -> i64 eff { ffi }; }
    fn main() -> i64 eff { io, ffi } {
        io.print("a");
        if write(1, str.ptr("b"), 1) != 1 { ret 1; }
        io.print("c");
        ret 0;
    }"#;
    let [_, mut native] = programs(&dir, source);
    assert_eq!(success(native.output().unwrap()), b"abc");
}

#[cfg(unix)]
#[test]
fn output_errors_survive_buffering_until_exit() {
    let dir = Scratch::new();
    for body in [
        "io.println(7);",
        "io.print(\"X\");",
        "for i in 0..33000 { io.print(\"Z\"); }",
        "io.print(\"X\"); os.exit(0);",
        "io.print(\"X\"); io.write_slice(1, \"b\");",
    ] {
        let source = format!("fn main() -> i64 eff {{ io, os, fs }} {{ {body} ret 0; }}");
        for mut cmd in programs(&dir, &source) {
            let file = fs::File::open(dir.0.join("main.word")).unwrap();
            let out = cmd.stdout(file).output().unwrap();
            assert_eq!(out.status.code(), Some(4), "{body}: {out:?}");
        }
    }
    let source = r#"fn main() -> i64 eff { io, fs } {
        if io.write(1, str.ptr("a"), 1) >= 0 { ret 1; }
        if io.write_slice(1, "b") >= 0 { ret 2; }
        ret 0;
    }"#;
    for mut cmd in programs(&dir, source) {
        let file = fs::File::open(dir.0.join("main.word")).unwrap();
        success(cmd.stdout(file).output().unwrap());
    }
}

#[test]
fn integer_output_preserves_sign_counts_and_final_partial_line() {
    let dir = Scratch::new();
    let source = r#"fn main() -> i64 eff { io } {
        if io.print(-9223372036854775807-1) != 20 { ret 1; }
        io.println(0);
        io.println(-1);
        if io.print_i64(9223372036854775807) != 19 { ret 2; }
        ret 0;
    }"#;
    for mut cmd in programs(&dir, source) {
        assert_eq!(
            success(cmd.output().unwrap()),
            b"-92233720368547758080\n-1\n9223372036854775807"
        );
    }
}

#[test]
fn concurrent_numeric_lines_are_indivisible() {
    let dir = Scratch::new();
    let source = r#"fn work(n: i64) -> i64 eff { io } {
        for i in 0..4096 { io.println(n); }
        ret 0;
    }
    fn main() -> i64 eff { io, thread, mem } {
        let a = thread.spawn(work, 12345);
        let b = thread.spawn(work, 67890);
        let x = thread.join(a);
        ret thread.join(b);
    }"#;
    for mut cmd in programs(&dir, source) {
        let out = success(cmd.output().unwrap());
        assert_eq!(out.len(), 8192 * 6);
        let (records, rest) = out.as_chunks::<6>();
        assert!(rest.is_empty());
        for line in [b"12345\n", b"67890\n"] {
            assert_eq!(records.iter().filter(|s| *s == line).count(), 4096);
        }
    }
}

#[test]
fn console_cross_compiles_and_wasm_rejects_input() {
    let dir = Scratch::new();
    fs::write(
        dir.0.join("main.word"),
        r#"fn main() -> i64 eff { io } {
        let data: [u8; 16] = [0; 16];
        let buf = slice.from_array(data, 0, 16);
        io.print(">");
        io.println(io.read_line(buf));
        ret 0;
    }"#,
    )
    .unwrap();
    for target in ["linux-x64", "linux-arm64", "windows-x64", "wasm32"] {
        let out = dir
            .wordc(&[
                "build",
                "main.word",
                "--release",
                "--size-report",
                "--no-cache",
                &format!("--target={target}"),
                "-o",
                target,
            ])
            .output()
            .unwrap();
        if target == "wasm32" {
            assert!(!out.status.success());
            assert!(String::from_utf8_lossy(&out.stderr).contains("E_TARGET_UNSUPPORTED"));
        } else {
            success(out);
            let image = fs::read(dir.0.join(target)).unwrap();
            assert!(image.len() < 32768);
            if target == "windows-x64" {
                for name in ["ReadFile", "WriteFile", "GetConsoleMode"] {
                    assert!(image.windows(name.len()).any(|s| s == name.as_bytes()));
                }
            }
        }
    }
}
