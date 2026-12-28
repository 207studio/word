use std::path::Path;
use std::process::Command;

fn verify(name: &str, source: &str, code: i32) -> String {
    let file =
        std::env::temp_dir().join(format!("method_proofs_{}_{name}.word", std::process::id()));
    std::fs::write(&file, source).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_wordc"))
        .arg("verify")
        .arg(&file)
        .args(["--no-cache", "--target=wasm32", "--std"])
        .arg(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../std/word-std"))
        .output()
        .unwrap();
    std::fs::remove_file(file).unwrap();
    let errors = String::from_utf8(output.stderr).unwrap();
    assert_eq!(output.status.code(), Some(code), "{errors}");
    errors
}

#[test]
fn exchange_and_option_owners_run_without_leaks() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let output = Command::new(env!("CARGO_BIN_EXE_wordc"))
        .args(["run", "--interp", "--leak-check", "--no-cache"])
        .arg(root.join("examples/exchange_test.word"))
        .arg("--std")
        .arg(root.join("std/word-std"))
        .output()
        .unwrap();
    let errors = String::from_utf8(output.stderr).unwrap();
    assert_eq!(output.status.code(), Some(0), "{errors}");
    assert!(
        errors.lines().any(|l| l == "live_heap_blocks=0"),
        "{errors}"
    );
}

#[test]
fn exchange_and_option_contracts_preserve_values() {
    verify(
        "exchange",
        r#"
use std_core::*;

struct Item { id: i64 }
drop Item(self) {}

struct Buffer { id: i64, ghost values: Seq<i64> = seq_empty() }

fn exchange_contents(inout a: Buffer, inout b: Buffer) {
    ghost a.values = seq_push(seq_empty(), 9);
    ghost b.values = seq_push(seq_empty(), 5);
    swap(a, b);
    assert(seq_get(b.values, 0) == 9);
    assert(seq_get(a.values, 0) == 5);
}

fn rotate(inout a: Item, inout b: Item, own next: Item) -> Item
    ens same_value(ret, old(b))
    ens same_value(b, old(a))
    ens same_value(a, next)
{
    swap(a, b);
    ret replace(a, next);
}

fn payload(x: i64, y: i64) -> i64 ens ret == x {
    let o: Option<Item> = Option::Some(Item { id: x });
    let some = o.is_some();
    let absent = option_is_none(o);
    assert(some && !absent);
    let result = o.unwrap_or(Item { id: y });
    ret result.id;
}

fn fallback(y: i64) -> i64 ens ret == y {
    let o: Option<Item> = Option::None;
    let none = o.is_none();
    let present = option_is_some(o);
    assert(none && !present);
    let result = option_unwrap_or(o, Item { id: y });
    ret result.id;
}

fn nested(x: i64, y: i64) -> i64 ens ret == x {
    let inner: Option<i64> = Option::Some(x);
    let outer: Option<Option<i64>> = Option::Some(inner);
    let other: Option<i64> = Option::Some(y);
    let picked = outer.unwrap_or(other);
    ret picked.unwrap_or(y);
}

fn arrays(inout a: [i64; 2], inout b: [i64; 2], c: [i64; 2]) -> [i64; 2]
    ens same_value(ret, old(b))
    ens same_value(a, c)
    ens same_value(b, old(a))
{
    swap(a, b);
    ret replace(a, c);
}

fn array_option(x: [i64; 2], y: [i64; 2]) -> [i64; 2] {
    let some: Option<[i64; 2]> = Option::Some(x);
    ret some.unwrap_or(y);
}

fn main() -> i64 {
    let a = 7;
    let b = 4;
    swap(a, b);
    let previous = replace(a, 9);
    assert(previous == 4 && a == 9 && b == 7);
    ret 0;
}
"#,
        0,
    );
}

#[test]
fn exchange_and_option_contracts_reject_wrong_results() {
    let errors = verify(
        "wrong_exchange",
        r#"
use std_core::*;

fn wrong_return(inout x: i64, y: i64) -> i64 ens ret == y { ret replace(x, y); }
fn wrong_write(inout x: i64, y: i64) ens x == old(x) { let prior = replace(x, y); }
fn wrong_swap(inout x: i64, inout y: i64) ens x == old(x) { swap(x, y); }
struct Item { id: i64 }
drop Item(self) {}
fn wrong_record(x: i64, y: i64) -> i64 ens ret == y {
    let o: Option<Item> = Option::Some(Item { id: x });
    let picked = o.unwrap_or(Item { id: y });
    ret picked.id;
}
fn wrong_some(x: i64, y: i64) -> i64 ens ret == y {
    let o: Option<i64> = Option::Some(x);
    ret o.unwrap_or(y);
}
fn wrong_none(y: i64) -> i64 ens ret != y {
    let o: Option<i64> = Option::None;
    ret option_unwrap_or(o, y);
}
fn wrong_tag() -> bool ens ret {
    let o: Option<i64> = Option::None;
    ret o.is_some();
}
fn wrong_nested(x: i64, y: i64) -> i64 ens ret == y {
    let inner: Option<i64> = Option::Some(x);
    let outer: Option<Option<i64>> = Option::Some(inner);
    let other: Option<i64> = Option::Some(y);
    let picked = outer.unwrap_or(other);
    ret picked.unwrap_or(y);
}
fn wrong_array(inout a: [i64; 2], inout b: [i64; 2]) ens same_value(a, old(a)) {
    swap(a, b);
}
fn aliased(inout x: i64) { swap(x, x); }
fn main() -> i64 { ret 0; }
"#,
        1,
    );
    for owner in [
        "wrong_return",
        "wrong_write",
        "wrong_swap",
        "wrong_record",
        "wrong_some",
        "wrong_none",
        "wrong_tag",
        "wrong_nested",
        "wrong_array",
    ] {
        let function = format!("in fn `root__{owner}`");
        assert!(
            errors
                .lines()
                .any(|line| line.contains("E_POSTCOND_FAIL") && line.contains(&function)),
            "{errors}"
        );
    }
    assert!(errors.lines().any(|line| line.contains("E_ALIAS_CONFLICT") && line.contains("in fn `root__aliased`")), "{errors}");
}

#[test]
fn methods_and_functions_share_collection_contents() {
    verify(
        "shared",
        r#"
use std_core::*;
use std_collections::*;

fn append(inout xs: Vec<i64>, value: i64)
    ens vec_at(xs, old(xs.len)) == value
    ens forall i in 0..old(xs.len) => vec_at(xs, i) == old(vec_at(xs, i))
    eff { mem }
{
    xs.push(value);
}

fn read(view xs: Vec<i64>, i: i64{0..xs.len}) -> i64
    ens ret == vec_at(xs, i)
    eff { mem }
{
    ret xs.get(i);
}

fn stack(value: i64) -> i64 ens ret == value eff { mem } {
    let xs: Vec<i64> = vec_new();
    let empty = xs.pop();
    assert(empty == Option::None);
    xs.push(value);
    vec_push(xs, 9);
    let top = xs.pop();
    assert(top == Option::Some(9));
    assert(xs.len == 1);
    let first = vec_get(xs, 0);
    assert(first == value);
    let result = xs.get(0);
    let bottom = xs.pop();
    assert(bottom == Option::Some(value));
    assert(xs.len == 0);
    ret result;
}

fn entries(k: i64, other: i64, value: i64)
    req k != other
    eff { mem }
{
    let m: HashMap<i64, i64> = map_new();
    assert(!map_has(m, other));
    let first = m.insert(k, value);
    assert(first == Option::None);
    let absent = map_get(m, other);
    assert(absent == Option::None);
    let missing = m.get(other);
    assert(missing == Option::None);
    let second = map_insert(m, other, 40);
    assert(second == Option::None);
    let old_value = m.insert(k, 31);
    assert(old_value == Option::Some(value));
    assert(m.len == 2);
    let kept = m.get(other);
    assert(kept == Option::Some(40));
    let updated = map_get(m, k);
    assert(updated == Option::Some(31));
    assert(map_has(m, k) && map_value(m, k) == 31);
}

fn main() -> i64 { ret 0; }
"#,
        0,
    );
}

#[test]
fn rejects_stale_missing_and_unrelated_results() {
    let errors = verify(
        "negative",
        r#"
use std_core::*;
use std_collections::*;

fn stale() eff { mem } {
    let m: HashMap<i64, i64> = map_new();
    let a = m.insert(1, 10);
    let b = map_insert(m, 1, 12);
    let got = m.get(1);
    assert(got == Option::Some(10));
}

fn missing() eff { mem } {
    let m: HashMap<i64, i64> = map_new();
    let a = map_insert(m, 1, 10);
    let got = m.get(2);
    assert(got == Option::Some(10));
}

fn wrong_top() eff { mem } {
    let xs: Vec<i64> = vec_new();
    xs.push(7);
    xs.push(9);
    let top = xs.pop();
    assert(top == Option::Some(7));
}

fn wrong_previous() eff { mem } {
    let m: HashMap<i64, i64> = map_new();
    let a = map_insert(m, 1, 10);
    let b = m.insert(1, 12);
    assert(b == Option::Some(12));
}

fn stale_top() eff { mem } {
    let xs: Vec<i64> = vec_new();
    xs.push(7);
    xs.push(9);
    let top = xs.pop();
    let next = vec_pop(xs);
    assert(next == Option::Some(9));
}

fn possible_overwrite(k: i64, other: i64) eff { mem } {
    let m: HashMap<i64, i64> = map_new();
    let a = m.insert(k, 10);
    let b = m.insert(other, 12);
    let got = map_get(m, k);
    assert(got == Option::Some(10));
}

struct Storage { init: i64 }
struct Other { buf: Storage }
impl Other {
    fn push(inout self, x: i64) ens self.buf.init == 1 { self.buf.init = 1; }
    fn get(view self, i: i64) -> i64 { ret 0; }
}
fn unrelated() -> i64 ens ret == 7 {
    let xs = Other { buf: Storage { init: 0 } };
    xs.push(7);
    ret xs.get(0);
}

fn main() -> i64 { ret 0; }
"#,
        1,
    );
    for (owner, code) in [
        ("stale", "E_ASSERT_FAIL"),
        ("missing", "E_ASSERT_FAIL"),
        ("wrong_top", "E_ASSERT_FAIL"),
        ("stale_top", "E_ASSERT_FAIL"),
        ("wrong_previous", "E_ASSERT_FAIL"),
        ("possible_overwrite", "E_ASSERT_FAIL"),
        ("unrelated", "E_POSTCOND_FAIL"),
    ] {
        let function = format!("in fn `root__{owner}`");
        assert!(
            errors
                .lines()
                .any(|line| line.contains(code) && line.contains(&function)),
            "{errors}"
        );
    }
}
