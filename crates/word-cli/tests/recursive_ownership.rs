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
fn scalar_dispatch_preserves_structural_descent() {
    let source = r#"
use std_core::*;
use std_alloc::*;
struct Mode { play: fn(i64) -> i64 }
struct Queue { value: i64, next: Option<Box<Queue>> }
fn walk(view q: Option<Box<Queue>>, mode: Mode) -> i64 dec q eff { mem } {
    match q {
        .None => { ret 0; }
        .Some(entry) => {
            let view item = box_at(entry);
            let n = mode.play(item.value);
            ret wrapping_add(n, walk(item.next, mode));
        }
    }
}
fn double(n: i64) -> i64 { ret wrapping_mul(n, 2); }
fn main() -> i64 eff { mem } {
    let q: Option<Box<Queue>> = .Some(box_new(Queue { value: 5, next: .None }));
    if walk(q, Mode { play: double }) != 10 { ret 1; }
    ret 0;
}
"#;
    let dir = Scratch::new();
    let (_, err) = check_in(&dir, &["run", "--interp", "--leak-check"], source, 0);
    assert!(err.lines().any(|s| s == "live_heap_blocks=0"), "{err}");
    let same = source.replace("walk(item.next, mode)", "walk(q, mode)");
    let (_, err) = check_in(&dir, &["verify"], &same, 1);
    assert!(err.contains("E_RECURSION_DEC_FAIL"), "{err}");
}

#[test]
fn owned_field_copies_and_transfers_return_live_strings() {
    let source = r#"
use std_core::*;
use std_collections::*;
struct Pair { a: String, b: String }
fn pair() -> Pair eff { mem } {
    ret Pair { a: string_from_str("left"), b: string_from_str("right") };
}
fn label(own p: Pair) -> String eff { mem } {
    let out = string_clone(p.a);
    ret out;
}
fn concat(own p: Pair) -> String eff { mem } { ret string_concat(p.a, p.b); }
fn join(own p: Pair) -> String eff { mem } {
    let Pair { a, b } = p;
    let out = string_clone(a);
    out.push_str("-");
    out.push_str(b.as_slice());
    ret out;
}
fn glue(own a: String, own b: String) -> String eff { mem } {
    a.push_str("-");
    a.push_str(b.as_slice());
    ret a;
}
fn forward(own p: Pair) -> String eff { mem } {
    let Pair { a, b } = p;
    ret glue(a, b);
}
fn main() -> i64 eff { mem, io } {
    let p = pair();
    let a = label(p);
    let q = pair();
    let b = concat(q);
    let r = pair();
    let c = join(r);
    let s = pair();
    let d = forward(s);
    io.println(a);
    io.println(b);
    io.println(c);
    io.println(d);
    ret 0;
}
"#;
    let dir = Scratch::new();
    check_in(&dir, &["verify"], source, 0);
    let expected = b"left\nleftright\nleft-right\nleft-right\n";
    let (out, err) = check_in(&dir, &["run", "--interp", "--leak-check"], source, 0);
    assert_eq!(out, expected);
    assert!(err.lines().any(|s| s == "live_heap_blocks=0"), "{err}");
    assert_eq!(check_in(&dir, &["run", "--release"], source, 0).0, expected);
}

#[test]
fn copied_scalars_and_shared_handles_have_distinct_lifetimes() {
    let src = "struct Buf { ptr: i64, size: i64 }
        drop Buf(self) eff { mem, raw_mem } { mem.free(self.ptr, 8); }
        struct Wrapper { inner: Buf }
        fn fresh(view b: Buf) -> Buf eff { mem, raw_mem } {
            let p = mem.alloc(8);
            mem.move_bytes(p, 0, b.ptr, 0, 8);
            ret Buf { ptr: p, size: b.size };
        }
        fn wrap(own w: Wrapper) -> Buf eff { mem, raw_mem } { ret fresh(w.inner); }
        fn bytes(view b: Buf) -> Slice<u8> eff { mem, raw_mem } {
            ret mem.slice::<u8>(b.ptr, 0, 8);
        }
        fn main() -> i64 eff { mem, raw_mem, io } {
            let w = Wrapper { inner: Buf { ptr: mem.alloc(8), size: 8 } };
            let r = wrap(w);
            io.println(bytes(r));
            ret 0;
        }";
    check(&["verify"], src, 0);
    for invalid in [
        src.replace("ptr: p,", "ptr: b.ptr,"),
        src.replace("size: b.size", "size: b.ptr")
            .replace("(b.ptr, 0, 8)", "(b.size, 0, 8)"),
    ] {
        let (_, err) = check(&["verify"], &invalid, 1);
        assert!(err.contains("[E_USE_AFTER_FREE]"), "{err}");
    }
}

#[test]
fn owned_payloads_and_conditional_moves_drop_only_live_values() {
    let source = include_str!("fixtures/owned_fold.word");
    let dir = Scratch::new();
    let expected = b"42\n0\n21\n0\n";
    let (stdout, errors) = check_in(&dir, &["run", "--interp", "--leak-check"], source, 0);
    assert_eq!(stdout, expected);
    assert!(
        errors.lines().any(|s| s == "live_heap_blocks=0"),
        "{errors}"
    );
    assert_eq!(check_in(&dir, &["run", "--release"], source, 0).0, expected);
    for name in ["local", "b"] {
        let invalid = source.replace("ret result;", &format!("ret box_at({name});"));
        let (_, errors) = check_in(&dir, &["verify"], &invalid, 1);
        assert!(errors.contains("[E_USE_AFTER_MOVE]"), "{errors}");
    }
}

#[test]
fn recursive_arms_write_independent_buffers() {
    let source = include_str!("fixtures/recursive_output.word");
    let (stdout, errors) = check(&["run", "--interp", "--leak-check"], source, 0);
    assert_eq!(stdout, b"(-7+8)\n7\n8\n");
    assert!(
        errors.lines().any(|s| s == "live_heap_blocks=0"),
        "{errors}"
    );
}

#[test]
fn structural_siblings_survive_try_and_accumulator_writes() {
    let source = include_str!("fixtures/sibling_descent.word");
    let dir = Scratch::new();
    check_in(&dir, &["verify"], source, 0);
    let unchanged = source.replace("box_at(b)", "e").replace("box_at(r)", "e");
    let (_, errors) = check_in(&dir, &["verify"], &unchanged, 1);
    for name in ["eval", "show"] {
        assert!(
            errors.lines().any(|s| s.contains("[E_RECURSION_DEC_FAIL]")
                && s.contains(&format!("in fn `root__{name}`"))),
            "{errors}"
        );
    }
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

#[test]
fn recursive_replacements_keep_independent_outputs_and_revoke_old_aliases() {
    let source = include_str!("fixtures/recursive_origins.word");
    let dir = Scratch::new();
    check_in(&dir, &["verify", "--no-cache"], source, 0);
    let stale = source.replace("mem.load_i64(y.ptr", "mem.load_i64(old");
    let shared = source.replace("step(x); step(y);", "step(x); step(y); y.ptr = x.ptr;");
    for (program, place) in [(stale, "old"), (shared, "y.ptr")] {
        let (_, errors) = check_in(&dir, &["verify", "--no-cache"], &program, 1);
        assert!(
            errors
                .lines()
                .any(|line| line.contains("[E_USE_AFTER_FREE]")
                    && line.contains("in fn `check`")
                    && line.contains(place)),
            "{errors}"
        );
    }
}

#[test]
fn recursive_summary_reaches_every_argument_before_reuse() {
    let source = r#"struct Output { ptr: i64 }
fn shift(n: i64, inout out: Output, a:i64, b:i64, c:i64, d:i64, e:i64,
         f:i64, g:i64, h:i64, i:i64, j:i64) req n >= 0 dec n {
    if n > 0 {
        shift(n - 1, out, b, c, d, e, f, g, h, i, j, a);
        ret;
    }
    out.ptr = a;
}
fn check() -> i64 eff { mem, raw_mem } {
    let out = Output { ptr: 0 };
    let p = mem.alloc(8);
    shift(9, out, 0, 0, 0, 0, 0, 0, 0, 0, 0, p);
    mem.free(p, 8);
    ret mem.load_i64(out.ptr, 0);
}
fn main() -> i64 { ret 0; }
"#;
    let (_, errors) = check(&["verify"], source, 1);
    assert!(
        errors
            .lines()
            .any(|line| line.contains("[E_USE_AFTER_FREE]") && line.contains("out.ptr")),
        "{errors}"
    );
}

#[test]
fn exhausted_ownership_analysis_names_the_unfinished_function_and_source() {
    use std::fmt::Write;
    let mut source = String::from("fn heavy() -> i64 {\n");
    for i in 0..5900 {
        writeln!(source, "let v{i} = 0;").unwrap();
    }
    source.push_str("ret 0;\n}\nfn main() -> i64 { ret 0; }\n");
    let dir = Scratch::new();
    let mut previous = None;
    for flags in [
        &["verify", "--format=agent"][..],
        &["verify", "--format=agent", "--runtime-checks"],
    ] {
        let (out, _) = check_in(&dir, flags, &source, 1);
        let report = String::from_utf8(out).unwrap();
        for part in [
            "E_VERIFICATION_BUDGET",
            "solver_budget_exceeded",
            "input.word",
            r#""fn": "heavy""#,
            "ownership transfer",
        ] {
            assert!(report.contains(part), "{report}");
        }
        let line = report
            .split_once(r#""line": "#)
            .unwrap()
            .1
            .split(',')
            .next()
            .unwrap()
            .parse::<usize>()
            .unwrap();
        assert!((2..=5901).contains(&line), "{report}");
        if let Some(prior) = previous.replace(line) {
            assert_eq!(line, prior);
        }
    }
}

#[test]
fn owned_structural_recursion_unwraps_box_into_and_rejects_self_calls() {
    let valid = r#"use std_core::*;
use std_alloc::*;
enum Form { Digit(i64), Sum(Box<Form>, Box<Form>) }
fn fold(own e: Form) -> i64 dec e eff { mem } {
    match e {
        Form::Digit(n) => { ret n; }
        Form::Sum(l, r) => {
            let a = fold(box_into(l));
            let b = fold(box_into(r));
            ret wrapping_add(a, b);
        }
    }
}
fn main() -> i64 eff { mem } {
    let e = Form::Sum(
        box_new(Form::Digit(3)),
        box_new(Form::Sum(box_new(Form::Digit(4)), box_new(Form::Digit(8))))
    );
    if fold(e) != 15 { ret 1; }
    ret 0;
}
"#;
    check(&["verify"], valid, 0);
    let invalid = valid.replace(
        "Form::Digit(n) => { ret n; }",
        "Form::Digit(n) => { ret fold(Form::Digit(n)); }",
    );
    let (_, errors) = check(&["verify"], &invalid, 1);
    assert!(errors.contains("E_RECURSION_DEC_FAIL"), "{errors}");
}

#[test]
fn owned_struct_field_transfers_remain_live_while_raw_uaf_is_rejected() {
    let dir = Scratch::new();
    let j1 = r#"use std_core::*;
use std_collections::*;
struct Pair { a: String, b: String }
fn glue(own a: String, own b: String) -> String eff { mem } {
    a.push_str("-");
    a.push_str(b.as_slice());
    ret a;
}
fn join(own p: Pair) -> String eff { mem } {
    let Pair { a, b } = p;
    ret glue(a, b);
}
fn main() -> i64 eff { mem, io } {
    let p = Pair { a: string_from_str("left"), b: string_from_str("right") };
    let joined = join(p);
    io.println(joined);
    ret 0;
}
"#;
    let (stdout, errors) = check_in(&dir, &["run", "--interp", "--leak-check"], j1, 0);
    assert_eq!(stdout, b"left-right\n");
    assert!(
        errors.lines().any(|l| l == "live_heap_blocks=0"),
        "{errors}"
    );
    let (native_out, _) = check_in(&dir, &["run", "--release"], j1, 0);
    assert_eq!(native_out, b"left-right\n");

    let j3 = r#"use std_core::*;
use std_collections::*;
struct Pair { a: String, b: i64 }
fn label(own p: Pair) -> String eff { mem } {
    let out = string_clone(p.a);
    ret out;
}
fn main() -> i64 eff { mem, io } {
    let p = Pair { a: string_from_str("left"), b: 3 };
    let s = label(p);
    io.println(s);
    ret 0;
}
"#;
    let (out3, err3) = check_in(&dir, &["run", "--interp", "--leak-check"], j3, 0);
    assert_eq!(out3, b"left\n");
    assert!(err3.lines().any(|l| l == "live_heap_blocks=0"), "{err3}");

    let raw_uaf = r#"struct Cell { ptr: i64 }
drop Cell(self) eff { mem, raw_mem } {
    if self.ptr != 0 { mem.free(self.ptr, 8); }
}
struct RawPair { a: Cell, b: Cell }
fn bad_transfer(own p: RawPair) -> Cell eff { mem, raw_mem } {
    let copy = Cell { ptr: p.a.ptr };
    ret copy;
}
fn main() -> i64 eff { mem, raw_mem } {
    let p = RawPair { a: Cell { ptr: mem.alloc(8) }, b: Cell { ptr: mem.alloc(8) } };
    let c = bad_transfer(p);
    ret mem.load_i64(c.ptr, 0);
}
"#;
    let (_, bad_err) = check_in(&dir, &["verify"], raw_uaf, 1);
    assert!(bad_err.contains("E_USE_AFTER_FREE"), "{bad_err}");

    let non_freeing_drop_live = r#"struct Stamp { h: i64, tag: i64 }
drop Stamp(self) eff { mem, raw_mem } {
    let old = mem.load_i64(self.h, 0);
    mem.store_i64(self.h, 0, wrapping_add(old, self.tag));
}
fn issue(h: i64) -> Stamp eff { mem, raw_mem } {
    let first = Stamp { h: h, tag: 23 };
    ret Stamp { h: h, tag: 70 };
}
fn main() -> i64 eff { mem, raw_mem } {
    let h = mem.alloc(8);
    mem.store_i64(h, 0, 19);
    let out = 0;
    if true {
        let second = issue(h);
        out = mem.load_i64(h, 0);
    }
    let after = mem.load_i64(h, 0);
    mem.free(h, 8);
    if out != 42 || after != 112 { ret 1; }
    ret 0;
}
"#;
    check_in(&dir, &["run", "--release"], non_freeing_drop_live, 0);

    let non_freeing_drop_uaf = r#"struct Stamp { h: i64, tag: i64 }
drop Stamp(self) eff { mem, raw_mem } {
    let old = mem.load_i64(self.h, 0);
    mem.store_i64(self.h, 0, wrapping_add(old, self.tag));
}
fn issue(h: i64) -> Stamp eff { mem, raw_mem } {
    let first = Stamp { h: h, tag: 23 };
    ret Stamp { h: h, tag: 70 };
}
fn main() -> i64 eff { mem, raw_mem } {
    let h = mem.alloc(8);
    mem.store_i64(h, 0, 19);
    mem.free(h, 8);
    let second = issue(h);
    ret 0;
}
"#;
    let (_, uaf_err) = check_in(&dir, &["verify"], non_freeing_drop_uaf, 1);
    assert!(uaf_err.contains("E_USE_AFTER_FREE"), "{uaf_err}");

    let nested_slice_alias_header = r#"struct Entry { p: i64 }
struct Row { entries: [Entry; 4], buf: i64 }
struct Data { row: Row }
fn main() -> i64 eff { mem, raw_mem } {
    let original = mem.alloc(8);
    let sibling = mem.alloc(8);
    mem.store_i64(original, 0, 11);
    mem.store_i64(sibling, 0, 22);
    let data = Data {
        row: Row {
            entries: [Entry { p: 0 }, Entry { p: 0 }, Entry { p: 0 }, Entry { p: 0 }],
            buf: sibling,
        },
    };
    let window = slice.from_array(data.row.entries, 0, 4);
    let i = 0;
"#;
    let array_write_slice_free_uaf = format!(
        "{nested_slice_alias_header}    data.row.entries[i] = Entry {{ p: original }};\n    mem.free(window[0].p, 8);\n    let x = mem.load_i64(original, 0);\n    mem.free(sibling, 8);\n    ret x;\n}}\n"
    );
    let (_, e4) = check_in(&dir, &["verify"], &array_write_slice_free_uaf, 1);
    assert!(e4.contains("E_USE_AFTER_FREE"), "{e4}");

    let array_write_slice_free_sibling_ok = r#"struct Entry { p: i64 }
struct Row { entries: [Entry; 4], buf: i64 }
struct Data { row: Row }
fn main() -> i64 eff { mem, raw_mem } {
    let original = mem.alloc(8);
    let sibling = mem.alloc(8);
    mem.store_i64(original, 0, 11);
    mem.store_i64(sibling, 0, 22);
    let data = Data {
        row: Row {
            entries: [Entry { p: 0 }, Entry { p: 0 }, Entry { p: 0 }, Entry { p: 0 }],
            buf: sibling,
        },
    };
    let i = 0;
    data.row.entries[i] = Entry { p: original };
    let window = slice.from_array(data.row.entries, 0, 4);
    let victim = window[0].p;
    mem.free(victim, 8);
    let x = mem.load_i64(data.row.buf, 0);
    mem.free(sibling, 8);
    if x != 22 { ret 1; }
    ret 0;
}
"#;
    check_in(
        &dir,
        &["run", "--release"],
        array_write_slice_free_sibling_ok,
        0,
    );

    let slice_write_array_free_uaf = format!(
        "{nested_slice_alias_header}    window[i] = Entry {{ p: original }};\n    mem.free(data.row.entries[0].p, 8);\n    let x = mem.load_i64(original, 0);\n    mem.free(sibling, 8);\n    ret x;\n}}\n"
    );
    let (_, e4b) = check_in(&dir, &["verify"], &slice_write_array_free_uaf, 1);
    assert!(e4b.contains("E_USE_AFTER_FREE"), "{e4b}");

    let slice_write_array_free_sibling_ok = format!(
        "{nested_slice_alias_header}    window[i] = Entry {{ p: original }};\n    mem.free(data.row.entries[0].p, 8);\n    let x = mem.load_i64(data.row.buf, 0);\n    mem.free(sibling, 8);\n    if x != 22 {{ ret 1; }}\n    ret 0;\n}}\n"
    );
    check_in(
        &dir,
        &["run", "--release"],
        &slice_write_array_free_sibling_ok,
        0,
    );
}
