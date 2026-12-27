mod support;

use support::Scratch;

fn check(args: &[&str], source: &str, expected: i32) -> (Vec<u8>, String) {
    check_in(&Scratch::new(), args, source, expected)
}

fn check_in(dir: &Scratch, args: &[&str], source: &str, expected: i32) -> (Vec<u8>, String) {
    std::fs::write(dir.0.join("input.word"), source).unwrap();
    let output = dir
        .wordc(args)
        .arg("input.word")
        .arg(concat!(
            "--std=",
            env!("CARGO_MANIFEST_DIR"),
            "/../../std/word-std"
        ))
        .env("WORD_CACHE_DIR", dir.0.join("cache"))
        .output()
        .unwrap();
    let errors = String::from_utf8(output.stderr).unwrap();
    assert_eq!(output.status.code(), Some(expected), "{errors}");
    (output.stdout, errors)
}

#[test]
fn dropping_a_local_vector_keeps_the_callers_capacity_live() {
    let source = r#"
use std_core::*;
use std_collections::*;
fn trial(n: i64) -> i64 req 0 <= n && n <= 4096 eff { mem } {
    let v: Vec<i64> = vec_with_capacity(n);
    ret n;
}
fn twice(n: i64) -> i64 req 0 <= n && n <= 4096 eff { mem } {
    let first = trial(n);
    ret trial(n);
}
fn main() -> i64 eff { mem } {
    for n in 0..50 {
        let value = trial(n);
    }
    ret twice(1);
}
"#;
    check(&["verify"], source, 0);
}

#[test]
fn runtime_capacity_and_recursive_growth_keep_the_vector_live() {
    let source = r#"use std_core::*;
use std_alloc::*;
use std_collections::*;
struct Node { key: i64, left: Option<Box<Node>>, right: Option<Box<Node>> }
fn gen(n: i64) -> Vec<i64> req n >= 0 eff { mem } {
    let xs: Vec<i64> = vec_with_capacity(n);
    xs.push(n);
    ret xs;
}
fn inorder(view tree: Option<Box<Node>>, inout out: Vec<i64>, inout names: Vec<String>)
    dec tree
    eff { mem }
{
    if let .Some(b) = tree {
        let view node = box_at(b);
        inorder(node.left, out, names);
        out.push(node.key);
        names.push(string_from_str("node"));
        let label = string_new();
        label.push_i64(node.key);
        names.push(label);
        inorder(node.right, out, names);
    }
}
fn main() -> i64 eff { io, mem } {
    let left = Option::Some(box_new(Node { key: 1, left: .None, right: .None }));
    let right = Option::Some(box_new(Node { key: 3, left: .None, right: .None }));
    let root = Option::Some(box_new(Node { key: 2, left: left, right: right }));
    let keys = gen(0);
    let names: Vec<String> = vec_new();
    inorder(root, keys, names);
    for i in 0..keys.len() { io.println(keys[i]); }
    for i in 0..names.len() { io.println(names.at(i)); }
    ret 0;
}
"#;
    let (stdout, errors) = check(&["run", "--interp", "--leak-check"], source, 0);
    assert_eq!(stdout, b"0\n1\n2\n3\nnode\n1\nnode\n2\nnode\n3\n");
    assert!(
        errors.lines().any(|l| l == "live_heap_blocks=0"),
        "{errors}"
    );
}

#[test]
fn recursive_directory_walk_retains_owned_paths_across_siblings() {
    let dir = Scratch::new();
    let expected = ["tree/a/b/one", "tree/a/two", "tree/c/three", "tree/four"];
    for file in expected {
        let path = dir.0.join(file);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, []).unwrap();
    }
    let source = r#"use std_core::*;
use std_collections::*;
use std_fs::*;
fn walk(view dir: String, inout files: Vec<String>, depth: i64) eff { fs, mem, diverge } {
    if depth > 3 { ret; }
    if let .Ok(names) = read_dir(dir.as_slice()) {
        for i in 0..names.len() {
            let path = dir.clone();
            path.push_str("/");
            path.push_str(names.at(i).as_slice());
            if let .Ok(info) = stat(path.as_slice()) {
                if info.is_dir { walk(path, files, depth + 1); }
                else { files.push(path); }
            }
        }
    }
}
fn main() -> i64 eff { fs, mem, io, diverge } {
    let files: Vec<String> = vec_new();
    let root = string_from_str("tree");
    walk(root, files, 0);
    for i in 0..files.len() { io.println(files.at(i)); }
    ret 0;
}
"#;
    let (stdout, _) = check_in(&dir, &["run", "--release"], source, 0);
    let paths = String::from_utf8(stdout).unwrap();
    let mut actual: Vec<_> = paths.lines().collect();
    actual.sort_unstable();
    assert_eq!(actual, expected);
}

#[test]
fn fresh_borrows_observe_the_live_owner_after_conditional_growth() {
    let dir = Scratch::new();
    let source = r#"use std_collections::*;
fn main() -> i64 eff { mem, io } {
    let text = string_from_str("abc");
    let previous = text.as_slice();
    text.push_str("de");
    text.push_byte(102);
    io.println(text.as_slice());
    ret 0;
}"#;
    let (stdout, _) = check_in(&dir, &["run", "--release"], source, 0);
    assert_eq!(stdout, b"abcdef\n");
    let stale = source.replace("io.println(text.as_slice())", "io.println(previous)");
    let (_, diagnostic) = check_in(&dir, &["verify"], &stale, 1);
    assert!(diagnostic.contains("E_ALIAS_CONFLICT"), "{diagnostic}");
}

#[test]
fn recursive_replacement_revokes_aliases_and_repeated_free_is_rejected() {
    let source = r#"struct Buf { ptr: i64 }
fn resize(inout b: Buf, n: i64) eff { mem, raw_mem, diverge } {
    if n > 0 { resize(b, n - 1); ret; }
    b.ptr = mem.realloc(b.ptr, 8, 16);
}
fn stale(inout b: Buf) -> i64 eff { mem, raw_mem, diverge } {
    let old_ptr = b.ptr;
    resize(b, 1);
    ret mem.load_i64(old_ptr, 0);
}
fn consume_ptr(inout b: Buf, n: i64) eff { mem, raw_mem, diverge } {
    if n > 0 { consume_ptr(b, n - 1); }
    mem.free(b.ptr, 8);
}
fn main() -> i64 { ret 0; }
"#;
    let (_, errors) = check(&["verify"], source, 1);
    for (name, place) in [("stale", "old_ptr"), ("consume_ptr", "b.ptr")] {
        assert!(
            errors
                .lines()
                .any(|line| line.contains("[E_USE_AFTER_FREE]")
                    && line.contains(&format!("in fn `{name}`"))
                    && line.contains(place)),
            "{errors}"
        );
    }
    assert!(!errors.contains("in fn `resize`"), "{errors}");
}
