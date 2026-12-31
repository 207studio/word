use std::path::Path;
use std::process::Command;

fn verify(source: &str, status: i32) -> String {
    invoke(&["verify"], source, status)
}

fn invoke(args: &[&str], source: &str, status: i32) -> String {
    let file = std::env::temp_dir().join(format!(
        "bounds_{}_{}.word",
        std::process::id(),
        std::thread::current().name().unwrap()
    ));
    std::fs::write(&file, source).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_wordc"))
        .args(args)
        .arg(&file)
        .args(["--no-cache", "--target=macos-arm64", "--std"])
        .arg(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../std/word-std"))
        .output()
        .unwrap();
    std::fs::remove_file(&file).unwrap();
    let errors = String::from_utf8(output.stderr).unwrap();
    assert_eq!(output.status.code(), Some(status), "{errors}");
    errors
}

fn rejects(source: &str, line: usize, details: &[&str]) {
    let errors = verify(source, 1);
    let diagnostic = errors
        .lines()
        .find(|s| s.contains("[E_IFACE_NOT_IMPLEMENTED]"))
        .unwrap_or_else(|| panic!("{errors}"));
    let (path, message) = diagnostic.split_once(".word:").unwrap();
    assert!(path.contains("bounds_"), "{errors}");
    assert!(message.starts_with(&format!("{line}:")), "{errors}");
    for detail in details {
        assert!(message.contains(detail), "{errors}");
    }
}

#[test]
fn vec_read_requires_a_value_copy_implementation_at_the_call() {
    let source = r#"use std_collections::*;
struct Owned { n: i64 }
drop Owned(self) {}
fn main() -> i64 eff { mem } {
    let v: Vec<Owned> = vec_new();
    v.push(Owned { n: 3 });
    let x = v.get(0);
    ret 0;
}"#;
    for call in ["v.get(0)", "vec_try_get(v, 0)"] {
        rejects(&source.replace("v.get(0)", call), 7, &["Clone", "Owned"]);
    }
}

#[test]
fn implicit_copy_obligation_is_at_the_generic_use() {
    let source = r#"struct Owned { n: i64 }
drop Owned(self) {}
fn read<T>(p: i64) -> T eff { mem, raw_mem } {
    ret mem.copy::<T>(p, 0);
}
fn caller(p: i64) -> Owned eff { mem, raw_mem } {
    ret read::<Owned>(p);
}"#;
    rejects(source, 7, &["Copy", "Owned", "mem.copy"]);
}

#[test]
fn map_requires_both_key_interfaces() {
    let source = r#"use std_collections::*;
struct Key { n: i64 }
fn main() -> i64 eff { mem } {
    let m: HashMap<Key, i64> = map_new();
    ret 0;
}"#;
    rejects(source, 4, &["Key", "Hash"]);
    let hash = "impl Hash for Key { fn hash(view self) -> i64 { ret self.n; } }";
    rejects(&format!("{source}\n{hash}"), 4, &["Key", "Eq"]);
}

#[test]
fn map_value_copy_is_required_only_for_read_by_value() {
    let source = r#"use std_collections::*;
struct Owned { n: i64 }
drop Owned(self) {}
fn main() -> i64 eff { mem } {
    let m: HashMap<i64, Owned> = map_new();
    m.insert_i64(1, Owned { n: 3 });
    let value = m.get_i64(1);
    ret 0;
}"#;
    rejects(source, 7, &["Clone", "Owned"]);
    verify(&source.replace("get_i64", "remove_i64"), 0);
}

#[test]
fn map_reads_clone_vectors_and_copy_user_values() {
    let source = r#"use std_core::*;
use std_collections::*;
struct Pair { a: i64, b: i64 }
fn main() -> i64 eff { mem } {
    let xs: Vec<i64> = vec_new();
    xs.push(7);
    let ints: HashMap<i64, Vec<i64>> = map_new();
    ints.insert_i64(1, xs.clone());
    if let .Some(first) = ints.get_i64(1) {
        if first.len() != 1 { ret 1; }
        if first.get(0) != 7 { ret 2; }
    } else { ret 3; }
    let groups: HashMap<String, Vec<i64>> = map_new();
    groups.insert(string_new(), xs);
    if let .Some(group) = groups.get_str("") {
        if group.len() != 1 { ret 4; }
        group.set(0, 99);
    } else { ret 5; }
    if let .Some(group) = groups.get_str("") {
        if group.len() != 1 { ret 6; }
        if group.get(0) != 7 { ret 7; }
    } else { ret 8; }
    let pairs: HashMap<String, Pair> = map_new();
    pairs.insert(string_new(), Pair { a: 1, b: 2 });
    if let .Some(pair) = pairs.get_str("") {
        if pair.a != 1 || pair.b != 2 { ret 9; }
    } else { ret 10; }
    ret 0;
}"#;
    invoke(&["run", "--interp"], source, 0);
}

#[test]
fn forwarded_user_bound_preserves_the_instantiation_chain() {
    let source = r#"iface Mark { fn value(view self) -> i64; }
fn needed<T: Mark>(view x: T) -> i64 { ret x.value(); }
fn forward<T>(view x: T) -> i64 { ret needed(x); }
fn main() -> i64 {
    ret forward(3);
}"#;
    rejects(source, 5, &["Mark", "i64", "forward__i64 -> needed__i64"]);
    let implementation = "impl Mark for i64 { fn value(view self) -> i64 { ret self; } }";
    verify(&format!("{source}\n{implementation}"), 0);
}

#[test]
fn user_method_checks_the_receiver_bound() {
    let source = r#"iface Mark { fn value(view self) -> i64; }
struct Holder<T> { item: T }
impl<T: Mark> Holder<T> {
    fn read(view self) -> i64 { ret self.item.value(); }
}
fn main() -> i64 {
    let h = Holder<i64> { item: 2 };
    ret h.read();
}"#;
    rejects(source, 8, &["Mark", "i64", "read"]);
}

#[test]
fn copy_depends_on_stored_fields() {
    let source = r#"struct Owned { n: i64 }
drop Owned(self) {}
struct Tag<T> { n: i64 }
struct Wrapped { tag: Tag<Owned> }
fn read<T: Copy>(view x: T) -> i64 { ret 1; }
fn main() -> i64 {
    let x = Wrapped { tag: Tag<Owned> { n: 9 } };
    ret read(x);
}"#;
    verify(source, 0);
    let stored = source
        .replace("Tag<T> { n: i64 }", "Tag<T> { n: T }")
        .replace("n: 9", "n: Owned { n: 9 }");
    rejects(&stored, 8, &["Copy", "Wrapped"]);
}
