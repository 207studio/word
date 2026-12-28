mod support;

use std::path::Path;
use support::Scratch;

fn check(source: &str, command: &str, status: i32) -> (Vec<u8>, String) {
    let dir = Scratch::new();
    std::fs::write(dir.0.join("input.word"), source).unwrap();
    let output = dir
        .wordc(&[command, "input.word", "--jobs=1", "--no-cache", "--std"])
        .arg(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../std/word-std"))
        .output()
        .unwrap();
    let errors = String::from_utf8(output.stderr).unwrap();
    assert_eq!(output.status.code(), Some(status), "{errors}");
    (output.stdout, errors)
}

#[test]
fn brackets_share_method_contents_and_evaluate_in_order() {
    let source = r#"use std_collections::*;

fn rhs() -> i64 ens ret == 40 eff { io } {
    io.println(4);
    ret 40;
}

fn mark(n: i64) -> i64 ens ret == 0 eff { io } {
    io.println(n);
    ret 0;
}

fn read<T: Copy>(view xs: Vec<T>, i: i64{0..xs.len}) -> T eff { mem } {
    ret xs[i];
}

fn update(inout xs: Vec<i64>, i: i64{0..xs.len})
    ens xs.len == old(xs.len) && xs[i] == old(xs[i]) + 2
    req xs.len > 0
    req i == 0
    req xs[i] == 40
    eff { mem, io }
{
    xs[mark(1)] += 2;
}

fn main() -> i64 eff { mem, io } {
    let xs: Vec<i64> = vec_new();
    xs.push(10);
    xs[mark(2)] = rhs();
    let before = xs.get(0);
    assert(before == 40);
    update(xs, 0);
    assert(xs[0] == 42);
    let after = read(xs, 0);
    io.println(after);
    xs.set(0, 9);
    io.println(xs[mark(3)]);
    ret 0;
}
"#;
    assert_eq!(check(source, "run", 0).0, b"2\n4\n1\n42\n3\n9\n");
}

#[test]
fn indexed_updates_accept_transient_reads_with_static_callbacks() {
    let source = r#"use std_collections::*;
fn apply(f: fn(i64) -> i64, x: i64) -> i64 { ret f(x); }
fn inc(x: i64) -> i64 { ret wrapping_add(x, 1); }
fn read_first(view xs: Vec<i64>) -> i64 eff { mem } {
    if xs.len() == 0 { ret -1; }
    ret inc(xs[0]);
}
fn update(inout xs: Vec<i64>, f: fn(view Vec<i64>) -> i64 eff { mem })
    req xs.len > 0
    ens xs.len == old(xs.len)
    eff { mem }
{
    xs[0] = f(xs);
}
fn main() -> i64 eff { mem, io } {
    let xs: Vec<i64> = vec_new();
    xs.push(39);
    let view first = xs.at(0);
    if first != 39 { ret 1; }
    xs[0] += 1;
    xs[0] = apply(inc, xs[0]);
    update(xs, read_first);
    io.println(xs[0]);
    ret 0;
}
"#;
    assert_eq!(check(source, "run", 0).0, b"42\n");
}

#[test]
fn rejects_move_only_read() {
    let source = r#"use std_collections::*;
fn read(view xs: Vec<String>) -> String req xs.len > 0 eff { mem } {
    ret xs[0];
}
"#;
    let errors = check(source, "verify", 1).1;
    assert!(
        errors.lines().any(|line| line.contains("input.word")
            && line.contains("Copy")
            && line.contains("String")),
        "{errors}"
    );
}

#[test]
fn explicit_get_returns_an_independent_string() {
    let source = r#"use std_collections::*;
fn main() eff { mem, io } {
    let xs: Vec<String> = vec_new();
    xs.push(string_from_str("ab"));
    let saved = xs.get(0);
    string_clear(saved);
    io.println(string_len(saved));
    io.println(string_len(xs.at(0)));
}
"#;
    assert_eq!(check(source, "run", 0).0, b"0\n2\n");
}

#[test]
fn bracket_access_only_uses_methods_declared_on_the_receiver() {
    let source = r#"pub struct Row<T> { first: T, second: T }
model items: Seq<T> = seq_push(seq_empty(), first)
impl<T: Copy> Row<T> {
    pub fn get(view self, i: i64) -> T
        ens same_value(ret, self.first)
    { ret self.first; }
}
pub fn index<T: Copy>(view x: Row<T>, i: i64) -> T
    ens same_value(ret, x.second)
{ ret x.second; }
fn read<T: Copy>(view x: Row<T>) -> T
    ens same_value(ret, x.first)
{ ret x[0]; }
fn call(view x: Row<i64>) -> i64 { ret read(x); }
"#;
    check(source, "verify", 0);
    let wrong = source.replace("ret, x.first", "ret, x.second");
    assert!(check(&wrong, "verify", 1).1.contains("E_POSTCOND_FAIL"));
}

#[test]
fn copy_reads_agree_in_direct_and_indirect_view_arguments() {
    let source = r#"pub struct Row<T> { first: T, second: T }
model items: Seq<T> = seq_push(seq_empty(), first)
impl<T: Copy> Row<T> {
    pub fn get(view self, i: i64) -> T { ret self.first; }
    pub fn at(view self, i: i64) -> view T { ret self.second; }
}
fn read(view n: i64) -> i64 { ret n; }
fn main() -> i64 eff { io } {
    let r = Row { first: 4, second: 9 };
    let f: fn(view i64) -> i64 = read;
    io.println(r[0]);
    io.println(read(r[0]));
    io.println(f(r[0]));
    ret 0;
}
"#;
    assert_eq!(check(source, "run", 0).0, b"4\n4\n4\n");
}

#[test]
fn unrelated_vec_with_matching_methods_is_not_indexable() {
    let source = r#"struct Vec<T> { x: T }
impl<T> Vec<T> {
    fn get(view self, i: i64) -> T { ret self.x; }
    fn set(inout self, i: i64, own x: T) { self.x = x; }
}
fn read(view xs: Vec<i64>) -> i64 { ret xs[0]; }
fn write(inout xs: Vec<i64>) { xs[0] = 1; }
"#;
    let errors = check(source, "verify", 1).1;
    assert_eq!(errors.matches("cannot be indexed").count(), 2, "{errors}");
}

#[test]
fn brackets_preserve_preconditions_effects_and_loans() {
    let source = r#"use std_collections::*;

fn bad_read(view xs: Vec<i64>, i: i64) -> i64 eff { mem } {
    ret xs[i];
}
fn bad_write(inout xs: Vec<i64>) eff { mem } {
    xs[xs.len()] = 7;
}
fn no_effect(view xs: Vec<i64>) -> i64 req xs.len > 0 {
    ret xs[0];
}
fn readonly(view xs: Vec<i64>) req xs.len > 0 eff { mem } {
    xs[0] = 7;
}
fn stale(inout xs: Vec<i64>) req xs.len > 0 eff { mem } {
    xs[0] = 1;
    xs.set(0, 2);
    assert(xs[0] == 1);
}
fn alias(inout xs: Vec<i64>) -> i64 req xs.len > 0 eff { mem } {
    let item = xs.at(0);
    xs[0] = 10;
    ret item;
}
fn wrong_index(view xs: Vec<i64>) -> i64 req xs.len > 0 eff { mem } {
    ret xs[false];
}
fn bump(inout n: i64) { n = 1; }
fn mutate(inout xs: Vec<i64>) req xs.len > 0 eff { mem } {
    bump(xs[0]);
}
fn shrink(inout xs: Vec<i64>) -> i64 eff { mem } {
    let gone = xs.pop();
    ret 5;
}
fn invalidated(inout xs: Vec<i64>) req xs.len > 0 eff { mem } {
    xs[0] = shrink(xs);
}
fn bad_index(inout xs: Vec<i64>) req xs.len > 0 eff { mem } {
    xs[true] = 5;
}
fn moved(inout xs: Vec<String>, own s: String) req xs.len > 0 eff { mem, io } {
    xs[0] = s;
    io.println(s);
}
fn invalid_proof(view xs: Vec<i64>) ens old(xs[xs.len]) == 1 {}
fn main() -> i64 { ret 0; }
"#;
    let errors = check(source, "verify", 1).1;
    for (name, code) in [
        ("bad_read", "E_PRECOND_FAIL"),
        ("bad_write", "E_PRECOND_FAIL"),
        ("no_effect", "E_EFFECT_DENIED"),
        ("readonly", "E_VIEW_MUTATE"),
        ("stale", "E_ASSERT_FAIL"),
        ("alias", "E_ALIAS_CONFLICT"),
        ("wrong_index", "E_TYPE_MISMATCH"),
        ("mutate", "E_TYPE_MISMATCH"),
        ("invalidated", "E_ALIAS_CONFLICT"),
        ("bad_index", "E_TYPE_MISMATCH"),
        ("moved", "E_USE_AFTER_MOVE"),
        ("invalid_proof", "E_CONTRACT_UNDECIDABLE"),
    ] {
        assert!(
            errors
                .lines()
                .any(|line| line.contains(&format!("in fn `root__{name}`")) && line.contains(code)),
            "{name}: {errors}"
        );
    }
}

#[test]
fn brackets_alone_link_both_accessors() {
    let source = r#"use std_core::*;
use std_collections::*;
fn main() -> i64 eff { mem, io } {
    let v = vec_new::<i64>();
    v.push(42);
    io.println(v[0]);
    v[0] = 7;
    v[0] -= 1;
    io.println(v[0]);
    let choices: Vec<Option<i64>> = vec_new();
    choices.push(Option::Some(0));
    choices[0] = .Some(17);
    let result = match choices[0] { .Some(n) if n > 0 => n, _ => 0 };
    io.println(result);
    ret 0;
}
"#;
    assert_eq!(check(source, "run", 0).0, b"42\n6\n17\n");
}

#[test]
fn rejects_incompatible_element() {
    let source = r#"use std_collections::*;
fn wrong_value(inout xs: Vec<i64>) req xs.len > 0 eff { mem } {
    xs[0] = false;
}
"#;
    let errors = check(source, "verify", 1).1;
    assert!(
        errors.lines().any(|line| line.contains("E_MONO_INFER")
            && line.contains("i64")
            && line.contains("bool")),
        "{errors}"
    );
}

#[test]
fn array_and_slice_access_in_guarded_matches() {
    let source = r#"enum Pick { At(i64), Empty }
fn read(view xs: Slice<i64>, i: i64) -> i64
    req 0 <= i && i < xs.len
    ens ret == old(xs[i])
    eff { mem }
{
    ret xs[i];
}
fn choose(p: Pick, view xs: Slice<i64>) -> i64 eff { mem } {
    ret match p {
        .At(i) if 0 <= i && i < xs.len => read(xs, i),
        .At(i) => i,
        .Empty => 0,
    };
}
fn main() -> i64 eff { io, mem } {
    let a = [7, 8];
    a[0] = a[1];
    let xs = slice.from_array(a, 0, 2);
    io.println(choose(Pick::At(0), xs));
    io.println(choose(Pick::At(3), xs));
    ret 0;
}
"#;
    assert_eq!(check(source, "run", 0).0, b"8\n3\n");
}

#[test]
fn nested_indices_evaluate_once_from_left_to_right() {
    let source = r#"use std_collections::*;
fn mark(n: i64) -> i64 ens ret == 0 eff { io } {
    io.println(n);
    ret 0;
}
fn main() -> i64 eff { mem, io } {
    let g: Vec<Vec<i64>> = vec_new();
    let row: Vec<i64> = vec_new();
    row.push(6);
    g.push(row);
    g[mark(1)][mark(2)] = mark(3);
    g[mark(4)][mark(5)] += 1;
    assert(g[0][0] == 1);
    io.println(g[mark(6)][mark(7)]);
    ret 0;
}
"#;
    assert_eq!(check(source, "run", 0).0, b"1\n2\n3\n4\n5\n6\n7\n1\n");
}

#[test]
fn nested_access_requires_live_disjoint_bounds_and_ownership() {
    let source = r#"
use std_core::*;
use std_collections::*;

fn invalid_cell(view g: Vec<Vec<i64>>) req g.len > 0 {
    assert(g[0][0] == 1);
}
fn changed_cell() eff { mem } {
    let row: Vec<i64> = vec_new();
    row.push(3);
    let g: Vec<Vec<i64>> = vec_new();
    g.push(row);
    g[0][0] = 4;
    assert(g[0][0] == 3);
}
fn missing_outer(view g: Vec<Vec<i64>>, i: i64) -> i64 eff { mem } {
    ret g[i][0];
}
fn missing_inner(inout g: Vec<Vec<i64>>, i: i64{0..g.len}, j: i64) eff { mem } {
    g[i][j] = 1;
}
fn wrong_row(view g: Vec<Vec<i64>>) -> i64 req g.len >= 2 eff { mem } {
    if g[0].len() > 0 { ret g[1][0]; }
    ret 0;
}
fn stale(inout g: Vec<Vec<i64>>) req g.len > 0 eff { mem } {
    if g[0].len() > 0 {
        g[0].clear();
        g[0][0] = 7;
    }
}
fn readonly(view g: Vec<Vec<i64>>) req g.len > 0 eff { mem } {
    if g[0].len() > 0 { g[0][0] = 1; }
}
fn held(inout g: Vec<Vec<i64>>) -> i64 req g.len > 0 eff { mem } {
    let view r = g.at(0);
    g[0].clear();
    ret r.len();
}
fn overflow(inout g: Vec<Vec<i64>>) req g.len > 0 eff { mem } {
    if g[0].len() > 0 { g[0][0] += 1; }
}
fn resize(inout g: Vec<Vec<i64>>) -> i64 eff { mem } {
    g.clear();
    ret 0;
}
fn overlap(inout g: Vec<Vec<i64>>) req g.len > 0 eff { mem } {
    if g[0].len() > 0 { g[0][0] = resize(g); }
}
fn empty_both(inout a: Vec<i64>, inout b: Vec<i64>) eff { mem } {
    a.clear();
    b.clear();
}
fn parallel_rows(inout g: Vec<Vec<i64>>) req g.len >= 2 eff { mem } {
    empty_both(g.at_mut(0), g.at_mut(1));
}
fn shortened() eff { mem } {
    let row: Vec<i64> = vec_new();
    row.push(7);
    let rows: Vec<Vec<i64>> = vec_new();
    rows.push(row);
    let previous = replace(rows.at_mut(0), vec_new::<i64>());
    let bad = rows[0][0];
}
fn stale_flag() eff { mem } {
    let row: Vec<bool> = vec_new();
    row.push(false);
    let bits: Vec<Vec<bool>> = vec_new();
    bits.push(row);
    let previous = replace(bits.at_mut(0).at_mut(0), true);
    assert(bits[0][0] == false);
}
fn main() -> i64 { ret 0; }
"#;
    let errors = check(source, "verify", 1).1;
    for (name, code) in [
        ("invalid_cell", "E_CONTRACT_UNDECIDABLE"),
        ("changed_cell", "E_ASSERT_FAIL"),
        ("missing_outer", "E_PRECOND_FAIL"),
        ("missing_inner", "E_PRECOND_FAIL"),
        ("wrong_row", "E_PRECOND_FAIL"),
        ("stale", "E_PRECOND_FAIL"),
        ("readonly", "E_VIEW_MUTATE"),
        ("held", "E_ALIAS_CONFLICT"),
        ("overflow", "E_INT_OVERFLOW"),
        ("overlap", "E_ALIAS_CONFLICT"),
        ("parallel_rows", "E_ALIAS_CONFLICT"),
        ("shortened", "E_PRECOND_FAIL"),
        ("stale_flag", "E_ASSERT_FAIL"),
    ] {
        assert!(
            errors
                .lines()
                .any(|line| line.contains(&format!("in fn `root__{name}`")) && line.contains(code)),
            "{name}: {errors}"
        );
    }
}
