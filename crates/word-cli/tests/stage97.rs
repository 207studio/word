use std::fs;
use std::path::Path;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

const TOKENIZER: &str = include_str!("../../../examples/stage97_tokenizer.word");
const GROUP_BY: &str = include_str!("../../../examples/stage97_group_by.word");
const VALUES: &str = include_str!("../../../examples/stage97_values.word");
const BST: &str = include_str!("../../../examples/stage97_bst.word");

fn wordc(source: &str, args: &[&str]) -> Output {
    static SERIAL: AtomicUsize = AtomicUsize::new(0);
    let id = SERIAL.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("word_stage97_{}_{id}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    fs::write(dir.join("input.word"), source).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_wordc"))
        .current_dir(&dir)
        .args(args)
        .args(["input.word", "--jobs=1", "--no-cache", "--std"])
        .arg(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../std/word-std"))
        .output()
        .unwrap();
    fs::remove_dir_all(dir).unwrap();
    output
}

fn run_clean(source: &str) -> String {
    let out = wordc(source, &["run", "--interp", "--leak-check"]);
    assert!(out.status.success(), "{out:?}");
    assert!(
        String::from_utf8_lossy(&out.stderr)
            .lines()
            .any(|line| line == "live_heap_blocks=0"),
        "{out:?}"
    );
    String::from_utf8(out.stdout).unwrap()
}

fn check_tree(stdout: &str, count: &str) {
    let mut lines = stdout.lines();
    assert_eq!(lines.next(), Some(count));
    assert!(lines.next().unwrap().parse::<u64>().unwrap() > 0);
    assert_eq!(lines.next(), None);
}

fn rejects(source: &str, code: &str) {
    let out = wordc(source, &["verify"]);
    let diagnostics = String::from_utf8_lossy(&out.stderr);
    let status = if code == "E_PARSE" { 2 } else { 1 };
    assert_eq!(out.status.code(), Some(status), "{source}\n{out:?}");
    let marker = format!("[{code}]");
    assert!(
        diagnostics
            .lines()
            .any(|line| line.contains("input.word") && line.contains(&marker)),
        "{source}\n{out:?}"
    );
}

#[test]
fn slice_loops_respect_offsets_continue_and_empty_inputs() {
    let source = r#"fn sum(view xs: Slice<i64>) -> i64 eff { mem } {
    let total = 0;
    for x in xs {
        if x == 0 { continue; }
        total = wrapping_add(total, x);
    }
    ret total;
}
fn main() -> i64 eff { mem } {
    let a: [i64; 5] = [99, 3, 0, 5, 91];
    if sum(slice.from_array(a, 1, 3)) != 8 { ret 1; }
    if sum(slice.from_array(a, 1, 0)) != 0 { ret 2; }
    let total = 0;
    for n in a { total = wrapping_add(total, n); }
    if total != 198 { ret 3; }
    ret 0;
}"#;
    assert_eq!(run_clean(source), "");
}

#[test]
fn vector_iteration_borrows_owned_elements_until_loop_exit() {
    let source = r#"use std_collections::*;
fn main() -> i64 eff { mem } {
    let words = vec_new::<String>();
    words.push(string_from_str("hi"));
    words.push(string_from_str("world"));
    let total = 0;
    for word in words {
        total = wrapping_add(total, word.len());
    }
    if total != 7 || words.len() != 2 { ret 1; }
    words.clear();
    ret words.len();
}"#;
    assert_eq!(run_clean(source), "");
}

#[test]
fn tokenizer_borrows_an_argument_then_releases_the_vector() {
    assert_eq!(run_clean(TOKENIZER), "hello world!\n");
}

#[test]
fn groups_survive_growth_and_drop_unused_owned_fallbacks() {
    assert_eq!(run_clean(GROUP_BY), "");
}

#[test]
fn nested_writes_preserve_neighbors_and_high_bits_round_trip() {
    assert_eq!(run_clean(VALUES), "");
}

#[test]
fn boxed_tree_releases_each_node_after_scoped_matches() {
    let small = BST.replace("COUNT: i64 = 200000", "COUNT: i64 = 127");
    check_tree(&run_clean(&small), "127");
}

#[cfg(any(
    all(target_os = "macos", target_arch = "aarch64"),
    all(
        target_os = "linux",
        any(target_arch = "aarch64", target_arch = "x86_64")
    )
))]
#[test]
fn native_bst_inserts_and_checks_all_two_hundred_thousand_keys() {
    let out = wordc(BST, &["run", "--release"]);
    assert!(out.status.success(), "{out:?}");
    check_tree(&String::from_utf8(out.stdout).unwrap(), "200000");
}

#[test]
fn borrowed_storage_cannot_be_invalidated() {
    rejects(
        &TOKENIZER.replace("let input =", "argv.clear(); let input ="),
        "E_ALIAS_CONFLICT",
    );
    rejects(
        &GROUP_BY.replace(
            "bucket.push(k + 120);",
            "groups.clear(); bucket.push(k + 120);",
        ),
        "E_ALIAS_CONFLICT",
    );
    rejects(
        r#"use std_collections::*;
fn main() -> i64 eff { mem } {
    let s = string_from_str(slice.from_str("bytes"));
    let bytes = s.as_slice();
    s.clear();
    ret slice.len(bytes);
}"#,
        "E_ALIAS_CONFLICT",
    );
}

#[test]
fn tuple_payloads_are_mutable_only_while_the_parent_is_borrowed() {
    let source = r#"enum Event { Range(i64, i64), Empty }
fn shift(inout e: Event) {
    match inout e {
        Event::Range(a, b) => {
            a = wrapping_add(a, 1);
            b = wrapping_add(b, 2);
        }
        Event::Empty => {}
    }
}
fn main() -> i64 {
    let event = Event::Range(3, 5);
    shift(event);
    match event {
        Event::Range(lo, hi) => {
            if lo != 4 || hi != 7 { ret 1; }
            ret 0;
        }
        Event::Empty => { ret 2; }
    }
}"#;
    assert_eq!(run_clean(source), "");
    rejects(&source.replace("inout e:", "view e:"), "E_VIEW_MUTATE");
    rejects(
        &source.replace("a = wrapping_add", "e = Event::Empty; a = wrapping_add"),
        "E_ALIAS_CONFLICT",
    );
}

#[test]
fn slices_and_mutable_entries_cannot_escape_local_owners() {
    rejects(
        r#"use std_collections::*;
fn bad() -> Slice<u8> eff { mem } {
    let s = string_new();
    let bytes = s.as_slice();
    ret bytes;
}
fn main() -> i64 { ret 0; }"#,
        "E_STACK_ESCAPE",
    );
    rejects(
        r#"use std_collections::*;
fn bad() -> Vec<i64> eff { mem } {
    let groups = map_new::<i64, Vec<i64>>();
    let i = groups.get_or_insert(1, vec_new::<i64>());
    let row = map_val_at_mut(groups, i);
    ret row;
}
fn main() -> i64 { ret 0; }"#,
        "E_STACK_ESCAPE",
    );
}

#[test]
fn nested_writes_check_bounds_and_mutability() {
    rejects(
        &VALUES.replace("matrix[0][1] =", "matrix[0][2] ="),
        "E_BOUNDS_UNPROVEN",
    );
    rejects(
        &VALUES.replace("inout grid:", "view grid:"),
        "E_VIEW_MUTATE",
    );
    rejects(&VALUES.replace("LUT[3]", "LUT[4]"), "E_BOUNDS_UNPROVEN");
    rejects(
        &VALUES.replace("matrix[0][1] = LUT[3];", "LUT[3] = 8;"),
        "E_VIEW_MUTATE",
    );
    rejects(
        "const LUT: [i64; 2] = [1, true]; fn main() -> i64 { ret 0; }",
        "E_TYPE_MISMATCH",
    );
    rejects(
        r#"struct Lexer { src: view Slice<u8>, pos: i64 }
fn overwrite(inout lexer: Lexer) req lexer.src.len > 0 eff { mem } {
    lexer.src[0] = 90;
}
fn main() -> i64 { ret 0; }"#,
        "E_VIEW_MUTATE",
    );
}

#[test]
fn bit_conversions_are_explicit_and_integer_limits_are_strict() {
    rejects("fn main() -> i64 { ret 9223372036854775808; }", "E_PARSE");
    rejects("fn main() -> i64 { ret -9223372036854775809; }", "E_PARSE");
    rejects(
        "fn main() -> i64 { let n: u64 = 18446744073709551616; ret 0; }",
        "E_PARSE",
    );
    rejects(
        "fn main() -> i64 { let n: u64 = 18446744073709551615; ret n as i64; }",
        "E_CAST_RANGE",
    );
    rejects(
        "fn main() -> i64 { let x: i64 = -1; ret bits_u64_to_i64(x); }",
        "E_TYPE_MISMATCH",
    );
}
