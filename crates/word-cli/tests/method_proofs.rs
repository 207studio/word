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
