use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

const STD: &str = concat!("--std=", env!("CARGO_MANIFEST_DIR"), "/../../std/word-std");

struct Scratch(PathBuf);

impl Scratch {
    fn new() -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let dir = std::env::temp_dir().join(format!(
            "word_w32a_p0_{}_{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        Self(dir)
    }

    fn run(&self, args: &[&str]) -> (i32, String, String) {
        let out = Command::new(env!("CARGO_BIN_EXE_wordc"))
            .current_dir(&self.0)
            .env("WORD_CACHE_DIR", self.0.join("cache"))
            .env_remove("WORD_STD")
            .args(args)
            .output()
            .expect("run wordc");
        (
            out.status.code().unwrap_or(-1),
            String::from_utf8_lossy(&out.stdout).into_owned(),
            String::from_utf8_lossy(&out.stderr).into_owned(),
        )
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn extern_unsatisfiable_postconditions_are_rejected_and_satisfiable_pass() {
    let dir = Scratch::new();
    for (name, src, expected_code) in [
        (
            "ens_false.word",
            r#"extern "C" fn getpid() -> i32 ens false eff { ffi };
fn main() -> i64 eff { ffi } {
    let p = getpid();
    let xs = [1, 2, 3, 4];
    ret xs[p as i64 + 100];
}"#,
            "E_EXTERN_ENS_UNSAT",
        ),
        (
            "ens_contra.word",
            r#"extern "C" fn bad() -> i64 ens ret >= 0 ens ret < 0 eff { ffi };
fn main() -> i64 eff { ffi } { ret bad(); }"#,
            "E_EXTERN_ENS_UNSAT",
        ),
        (
            "req_ens_contra.word",
            r#"extern "C" fn bad(x: i64) -> i64 req x > 0 ens ret > x && ret < 0 eff { ffi };
fn main() -> i64 eff { ffi } { ret bad(5); }"#,
            "E_EXTERN_ENS_UNSAT",
        ),
        (
            "req_unsat.word",
            r#"extern "C" fn bad(x: i64) -> i64 req x > 10 && x < 5 ens ret >= 0 eff { ffi };
fn main() -> i64 eff { ffi } { ret 0; }"#,
            "E_REQ_UNSAT",
        ),
    ] {
        fs::write(dir.0.join(name), src).unwrap();
        let (rc, out, err) = dir.run(&["verify", name, "--format=agent"]);
        assert_eq!(rc, 1, "{name}: stdout={out} stderr={err}");
        assert!(out.contains(expected_code), "{name}: {out}");
    }

    fs::write(
        dir.0.join("valid_extern.word"),
        r#"extern "C" fn bump(inout x: i64) -> i64
    req x >= 0 && x < 100
    ens x == old(x) + 1 && ret == x
    eff { ffi };
fn main() -> i64 eff { ffi } {
    let v = 10;
    let r = bump(v);
    if r == 11 { ret 0; }
    ret 1;
}"#,
    )
    .unwrap();
    let (rc, out, err) = dir.run(&["verify", "valid_extern.word", "--format=agent"]);
    assert_eq!(rc, 0, "stdout={out} stderr={err}");
}

#[test]
fn fstring_variants_in_vec_loops_and_inner_loop_enum_move_verify_and_run() {
    let dir = Scratch::new();
    let src = r#"use std_core::*;
use std_collections::*;

enum Token {
    Num(i64),
    Word(String),
    Sep
}

fn is_digit(b: u8) -> bool { ret b >= 48 && b <= 57; }
fn is_alpha(b: u8) -> bool { ret (b >= 97 && b <= 122) || (b >= 65 && b <= 90); }

fn tokenize(view src: Slice<u8>) -> Vec<Token> eff { mem } {
    let out = vec_new::<Token>();
    let i = 0;
    let n = src.len;
    while i < n inv 0 <= i && i <= n dec n - i {
        let b = src[i];
        let start = i;
        if is_digit(b) {
            let v = (b - 48) as i64;
            i += 1;
            while i < n && is_digit(src[i]) inv 0 <= start && start < i && i <= n dec n - i {
                v = v *% 10 +% ((src[i] - 48) as i64);
                i += 1;
            }
            out.push(Token::Num(v));
        } else if is_alpha(b) {
            let w = string_new();
            w.push_byte(b);
            i += 1;
            while i < n && is_alpha(src[i]) inv 0 <= start && start < i && i <= n dec n - i {
                w.push_byte(src[i]);
                i += 1;
            }
            out.push(Token::Word(w));
        } else {
            out.push(Token::Sep);
            i += 1;
        }
    }
    ret out;
}

fn check_fstrings() -> i64 eff { mem } {
    let a = vec_new::<String>();
    let b = vec_new::<String>();
    let c = vec_new::<String>();
    let d = vec_new::<String>();
    let e = vec_new::<String>();
    let g = vec_new::<String>();
    for i in 0..3 {
        a.push(f"{i}");
        b.push(f"{i}{i}");
        c.push(f"{i} {i}");
        d.push(f"{i} x");
        e.push(f"pre {i} post");
    }
    let j = 0;
    while j < 2 inv 0 <= j && j <= 2 dec 2 - j {
        g.push(f"{j}:{j + 1}");
        j += 1;
    }
    ret a.len() + b.len() + c.len() + d.len() + e.len() + g.len();
}

fn main() -> i64 eff { mem, io } {
    let toks = tokenize("ab 42 z");
    let count = check_fstrings();
    io.println(toks.len());
    io.println(count);
    ret 0;
}
"#;
    fs::write(dir.0.join("combined.word"), src).unwrap();
    let (rc, out, err) = dir.run(&["verify", "combined.word", STD, "--format=agent"]);
    assert_eq!(rc, 0, "stdout={out} stderr={err}");
    let (rc, out, err) = dir.run(&["run", "--interp", "combined.word", STD]);
    assert_eq!(rc, 0, "stdout={out} stderr={err}");
    assert_eq!(out, "5\n17\n");

    let branch_local = r#"use std_core::*;
use std_collections::*;

enum Tok { Word(String), Digit(u8), Mark(u8) }

fn scan_local(view src: Slice<u8>) -> Vec<Tok> eff { mem } {
    let tokens: Vec<Tok> = vec_new();
    let n = slice.len(src);
    let i = 0;
    while i < n inv 0 <= i && i <= n dec n - i {
        let c = slice.load_u8(src, i);
        if is_ascii_space(c) {
            i += 1;
        } else if is_ascii_alpha(c) {
            let start = i;
            let w = string_new();
            w.push_byte(c);
            i += 1;
            while i < n && is_ascii_alpha(slice.load_u8(src, i))
                inv 0 <= start && start < i && i <= n
                dec n - i
            {
                w.push_byte(slice.load_u8(src, i));
                i += 1;
            }
            tokens.push(Tok::Word(w));
        } else if is_ascii_digit(c) {
            tokens.push(Tok::Digit(c));
            i += 1;
        } else {
            tokens.push(Tok::Mark(c));
            i += 1;
        }
    }
    ret tokens;
}

fn main() -> i64 eff { mem, io } {
    let tokens = scan_local(slice.from_str(" Z7:Map  xy! 4end"));
    io.println(tokens.len());
    ret 0;
}
"#;
    fs::write(dir.0.join("branch_local.word"), branch_local).unwrap();
    let (rc, out, err) = dir.run(&["verify", "branch_local.word", STD, "--format=agent"]);
    assert_eq!(rc, 0, "stdout={out} stderr={err}");
    let (rc, out, err) = dir.run(&["run", "--interp", "branch_local.word", STD]);
    assert_eq!(rc, 0, "stdout={out} stderr={err}");
    assert_eq!(out, "8\n");

    let broken = branch_local.replace(
        "tokens.push(Tok::Mark(c));\n            i += 1;",
        "tokens.push(Tok::Mark(c));",
    );
    fs::write(dir.0.join("branch_local_bad.word"), broken).unwrap();
    let (rc, out, err) = dir.run(&["verify", "branch_local_bad.word", STD, "--format=agent"]);
    assert_eq!(
        rc, 1,
        "expected E_LOOP_NO_PROGRESS, stdout={out} stderr={err}"
    );
    assert!(out.contains("E_LOOP_NO_PROGRESS"), "stdout={out}");
}
