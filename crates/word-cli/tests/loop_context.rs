use std::fs;
use std::path::Path;
use std::process::Command;

fn verify(name: &str, source: &str) -> (i32, String) {
    let dir = std::env::temp_dir().join(format!("word_loop_{name}_{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    fs::write(dir.join("input.word"), source).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_wordc"))
        .current_dir(&dir)
        .args(["verify", "input.word", "--no-cache", "--std"])
        .arg(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../std/word-std"))
        .output()
        .unwrap();
    fs::remove_dir_all(dir).unwrap();
    (
        out.status.code().unwrap(),
        String::from_utf8(out.stderr).unwrap(),
    )
}

#[test]
fn loop_invariants_survive_changes_of_context() {
    let scan = r#"
    let counts = map_new::<String, i64>();
    let bytes = text.as_slice();
    let n = slice.len(bytes);
    let start = -1;
    for i in 0..n inv start >= -1 && start <= i {
        if is_ascii_alpha(slice.load_u8(bytes, i)) {
            if start < 0 { start = i; }
        } else {
            if start >= 0 {
                let w = string_from_str(slice.sub(bytes, start, i));
                counts.update(w, 0, |inout c| { c = wrapping_add_i64(c, 1); });
                start = -1;
            }
        }
    }
    if start >= 0 {
        let w = string_from_str(slice.sub(bytes, start, n));
        counts.update(w, 0, |inout c| { c = wrapping_add_i64(c, 1); });
    }
    ret counts.len();
"#;
    let count = r#"
    let lines = 0;
    let words = 0;
    let in_word = false;
    for i in 0..slice.len(s)
        inv lines >= 0 && lines <= i && words >= 0 && words <= i
    {
        let b = s[i];
        if b == 10 { lines = lines + 1; }
        if is_ascii_space(b) { in_word = false; }
        else {
            if in_word == false { words = words + 1; }
            in_word = true;
        }
    }
    ret words;
"#;
    let source = r#"use std_core::*;
use std_collections::*;
use std_fs::*;
use std_os::*;
fn count(view s: Slice<u8>) -> i64 { COUNT }
fn from_file() -> i64 eff { mem, fs } {
    match read_to_string("data.txt") {
        Result::Err(e) => { ret 1; }
        Result::Ok(text) => {
            let s = text.as_slice();
            COUNT
        }
    }
}
fn standalone() -> i64 eff { mem } {
    let text = string_from_str("a bb ccc");
    SCAN
}
fn dynamic(view path: Slice<u8>) -> i64 eff { mem, fs } {
    let text = match read_to_string(path) {
        Result::Ok(s) => s,
        Result::Err(e) => { ret 1; }
    };
    SCAN
}
fn main() -> i64 eff { mem, fs } {
    let text = match read_to_string("in.txt") {
        Result::Ok(s) => s,
        Result::Err(e) => { ret 1; }
    };
    SCAN
}
"#
    .replace("SCAN", scan)
    .replace("COUNT", count);
    let (code, diagnostics) = verify("read", &source);
    assert_eq!(code, 0, "{diagnostics}");
}

#[test]
fn vector_lengths_at_exit_and_across_read_only_accesses() {
    let (code, diagnostics) = verify(
        "frame",
        r#"use std_collections::*;
const N: i64 = 400;
fn need(n: i64) req n == N*N {}
fn main() -> i64 eff {mem} {
    let a: Vec<f64> = vec_with_capacity(N * N);
    let b: Vec<f64> = vec_with_capacity(N * N);
    let c: Vec<f64> = vec_with_capacity(N * N);
    for t in 0..N*N inv a.len() == t && b.len() == t && c.len() == t {
        a.push(0.0);
        b.push(0.0);
        c.push(0.0);
    }
    need(a.len()); need(b.len()); need(c.len());
    for i in 0..N*N inv c.len() == N*N {
        let x = a.get(i);
        let y = b.at(i);
        c.set(i, x);
    }
    need(a.len()); need(b.len());
    ret 0;
}
"#,
    );
    assert_eq!(code, 0, "{diagnostics}");
}

#[test]
fn early_exit_mutations_and_invalid_induction_stay_unproved() {
    let (code, diagnostics) = verify(
        "negative",
        r#"use std_collections::*;
fn empty(inout a: Vec<i64>) eff {mem} { a.clear(); }
fn last(view a: Vec<i64>) req a.len() == 4 {}
fn interrupted() eff {mem} {
    let a = vec_new::<i64>();
    for t in 0..4 inv a.len() == t { if t == 2 { break; } a.push(t); }
    last(a);
}
fn mutated(inout a: Vec<i64>) req a.len() == 4 eff {mem} {
    for t in 0..4 { empty(a); }
    last(a);
}
fn aliased(inout a: Vec<i64>) req a.len() == 4 eff {mem} {
    for t in 0..4 { let inout b = a; empty(b); }
    last(a);
}
fn wrong() eff {mem} {
    let a = vec_new::<i64>();
    for t in 0..4 inv a.len() == t { a.push(t); a.push(t); }
}
fn zero(x: i64) req x == 0 {}
fn alternatives(x: i64, y: i64) req x == 0 || y == 0 {
    for t in 0..4 { zero(y); }
}
fn main() -> i64 { ret 0; }
"#,
    );
    assert_eq!(code, 1, "{diagnostics}");
    for (name, error) in [
        ("interrupted", "E_PRECOND_FAIL"),
        ("mutated", "E_PRECOND_FAIL"),
        ("aliased", "E_PRECOND_FAIL"),
        ("wrong", "E_LOOP_INV_PRESERVE"),
        ("alternatives", "E_PRECOND_FAIL"),
    ] {
        assert!(
            diagnostics
                .lines()
                .any(|line| line.contains(name) && line.contains(error)),
            "{diagnostics}"
        );
    }
}
