mod support;

use std::path::Path;
use support::Scratch;
use word_pkg::ResolvedWorkspace;
use word_verify::{CrateCapPolicy, Verifier};

const STD: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/word-std");

const MIXED: &str = r#"
use std_core::*;
use std_collections::*;

fn entries(k: i64, other: i64, value: i64)
    req k != other
    eff { mem }
{
    let m: HashMap<i64,i64> = map_new();
    let a = map_insert_i64(m, k, value);
    assert(a == Option::None);
    assert(map_has(m, k) && map_value(m, k) == value);
    let b = m.insert(other, 22);
    assert(b == Option::None);
    let c = m.insert_i64(k, 33);
    assert(c == Option::Some(value));
    let found = m.contains_i64(k);
    assert(found);
    let d = map_get_i64(m, k);
    assert(d == Option::Some(33));
    let e = m.remove(k);
    assert(e == Option::Some(33));
    assert(!map_has(m, k) && m.len == 1);
    let f = m.get_i64(other);
    assert(f == Option::Some(22));
    let g = map_remove_i64(m, k);
    assert(g == Option::None && m.len == 1);
    let miss = map_contains(m, k);
    assert(!miss);
    let h = map_insert(m, k, 44);
    assert(h == Option::None);
    let i = m.get(k);
    assert(i == Option::Some(44));
    let j = m.remove_i64(other);
    assert(j == Option::Some(22));
    let l = map_get(m, other);
    assert(l == Option::None);
    let r = map_remove(m, k);
    assert(r == Option::Some(44) && m.len == 0);
}

fn main() -> i64 eff { mem } {
    entries(4, 5, 9);
    ret 0;
}
"#;

#[derive(Clone)]
struct Fixture {
    program: word_ast::Program,
    policy: CrateCapPolicy,
}

fn program(source: &str) -> Fixture {
    let dir = Scratch::new();
    let file = dir.0.join("test.word");
    std::fs::write(&file, source).unwrap();
    let ws = ResolvedWorkspace::from_single_file(&file, "wasm32", Path::new(STD)).unwrap();
    let ast = ws.linked_program("root", "wasm32").unwrap();
    let mut program = word_mono::monomorphize_program(&ast).unwrap();
    word_pkg::eliminate_dead_code(&mut program, &["main"]);
    let policy = CrateCapPolicy {
        model_sources: ws.graph.model_sources.clone(),
        sealed: ws
            .graph
            .crates
            .values()
            .filter(|spec| !spec.sealed_effects.is_empty())
            .map(|spec| (spec.name.clone(), spec.sealed_effects.clone()))
            .collect(),
        ..CrateCapPolicy::default()
    };
    Fixture { program, policy }
}

fn failures(ast: &Fixture) -> Vec<(String, String, usize)> {
    Verifier::new_for_target(&ast.program, "wasm32")
        .with_cap_policy(ast.policy.clone())
        .verify_uncached()
        .diagnostics
        .into_iter()
        .map(|d| (d.code.into(), d.function, d.line))
        .collect()
}

#[test]
fn mixed_methods_preserve_membership_and_previous_values() {
    assert_eq!(failures(&program(MIXED)), vec![]);
}

#[test]
fn matching_inserts_join_membership_length_and_guarded_values() {
    let source = r#"use std_core::*;
use std_collections::*;
fn choose(b: bool) eff { mem } {
    let m: HashMap<i64,i64> = map_new();
    let a = m.insert(0, 5);
    if b { let x = m.insert(1, 7); } else { let y = m.insert_i64(1, 9); }
    assert(m.len == 2);
    assert(map_has(m, 0) && map_value(m, 0) == 5);
    assert(map_has(m, 1));
    let v = m.get(1);
    assert(!b || v == Option::Some(7));
    assert(b || v == Option::Some(9));
}
fn main() -> i64 eff { mem } { choose(true); ret 0; }
"#;
    assert_eq!(failures(&program(source)), vec![]);
    assert_eq!(
        failures(&program(&source.replace("insert_i64", "insert"))),
        vec![]
    );
    let overwrite = source.replace("if b {", "let c = m.insert(1, 17);\n    if b {");
    assert_eq!(failures(&program(&overwrite)), vec![]);
}

#[test]
fn symbolic_inserts_preserve_membership_and_guard_old_values() {
    let mut source = String::from("use std_core::*;\nuse std_collections::*;\n");
    let mut calls = String::new();
    for (name, claim) in [
        ("member", "map_has(m, j)"),
        ("length", "j == k || m.len == 2"),
        ("previous", "j == k || u == Option::Some(31)"),
        ("missing", "!map_has(m, j)"),
        ("too_long", "j == k || m.len == 3"),
        ("stale", "u == Option::Some(31)"),
    ] {
        source.push_str(&format!(
            "fn {name}(b: bool, j: i64, k: i64) eff {{ mem }} {{
    let m: HashMap<i64,i64> = map_new();
    let a = m.insert(j, 31);
    if b {{ let x = m.insert(k, 12); }} else {{ let y = m.insert(k, 45); }}
    let u = m.get(j);
    assert({claim});
}}\n"
        ));
        calls.push_str(&format!("{name}(true, 1, 1); "));
    }
    source.push_str(&format!(
        "fn main() -> i64 eff {{ mem }} {{ {calls}ret 0; }}"
    ));
    let errors = failures(&program(&source));
    assert_eq!(errors.len(), 3, "{errors:?}");
    for suffix in ["missing", "too_long", "stale"] {
        assert!(
            errors
                .iter()
                .any(|(code, name, _)| code == "E_ASSERT_FAIL" && name.ends_with(suffix)),
            "{errors:?}"
        );
    }
}

#[test]
fn symbolic_removal_and_reinsertion_preserve_prior_reads() {
    let ast = program(
        r#"
use std_core::*;
use std_collections::*;
fn check(k: i64, j: i64) eff { mem } {
    let m: HashMap<i64,i64> = map_new();
    let a = m.insert(k, 11);
    let b = m.insert(j, 23);
    let removed = m.remove(j);
    let prior = m.get(k);
    let replaced = m.insert(j, 37);
    let current = m.get(k);
    assert((k != j || prior == Option::None) && (k == j || prior == Option::Some(11)));
    assert((k != j || current == Option::Some(37)) && (k == j || current == Option::Some(11)));
    assert(removed == Option::Some(23) && replaced == Option::None);
}
fn main() -> i64 eff { mem } { check(1, 1); check(1, 2); ret 0; }
"#,
    );
    assert_eq!(failures(&ast), vec![]);
}

#[test]
fn one_arm_insert_preserves_membership_and_guarded_values() {
    for (branch, written, skipped) in [("if b", "b", "!b"), ("if b {} else", "!b", "b")] {
        let source = format!(
            r#"use std_core::*;
use std_collections::*;
fn choose(k: i64, j: i64, b: bool) eff {{ mem }} {{
    let m: HashMap<i64,i64> = map_new();
    let _ = map_insert(m, k, 11);
    {branch} {{ let _ = m.insert(j, 23); }}
    let r = map_get(m, k);
    assert(map_has(m, k));
    assert({written} || r == Option::Some(11));
    assert({skipped} || k != j || r == Option::Some(23));
    assert(k == j || r == Option::Some(11));
    assert({skipped} || map_value(m, j) == 23);
    assert({written} || k == j || !map_has(m, j));
}}
fn main() -> i64 eff {{ mem }} {{ choose(1, 1, true); ret 0; }}
"#
        );
        assert_eq!(failures(&program(&source)), vec![]);
        let errors = failures(&program(&source.replacen("Some(11)", "Some(23)", 1)));
        assert!(
            matches!(&errors[..], [(code, _, 9)] if code == "E_ASSERT_FAIL"),
            "{errors:?}"
        );
    }
}

#[test]
fn map_joins_reject_unjustified_membership_length_and_values() {
    let mut source = String::from("use std_core::*; use std_collections::*;\n");
    let mut calls = String::new();
    let insert = "m.insert_i64(1, 9)";
    let cases = [
        (insert, "m.len == 1"),
        (insert, "map_has(m, 2)"),
        (insert, "!b || v == Option::Some(9)"),
        (insert, "b || v == Option::Some(7)"),
        ("m.insert(2, 9)", "map_has(m, 1)"),
        ("m.get(1)", "map_has(m, 1)"),
        ("m.remove(0)", "map_has(m, 0)"),
    ];
    for (i, (other, claim)) in cases.iter().enumerate() {
        source.push_str(&format!(
            r#"
fn check{i}(b: bool) eff {{ mem }} {{
    let m: HashMap<i64,i64> = map_new();
    let a = m.insert(0, 5);
    if b {{ let x = m.insert(1, 7); }} else {{ let y = {other}; }}
    let v = m.get(1);
    assert({claim});
}}
"#
        ));
        calls.push_str(&format!("check{i}(true); "));
    }
    source.push_str(&format!(
        "fn main() -> i64 eff {{ mem }} {{ {calls}ret 0; }}"
    ));
    let errors = failures(&program(&source));
    assert_eq!(errors.len(), cases.len(), "{errors:?}");
    for i in 0..cases.len() {
        assert!(
            errors
                .iter()
                .any(|(code, name, _)| code == "E_ASSERT_FAIL"
                    && name.ends_with(&format!("check{i}"))),
            "{errors:?}"
        );
    }
}

#[test]
fn retained_results_and_current_membership_can_be_asserted_together() {
    let source = r#"use std_core::*;
use std_collections::*;
fn main() -> i64 eff { mem } {
    let m: HashMap<i64,u64> = map_new();
    let a = m.insert(0, 8);
    let b = m.insert_i64(5, 12);
    let saved = map_get(m, 5);
    let c = m.remove_i64(0);
    let d = map_insert_i64(m, 5, 91);
    let e = map_insert(m, 10, 40);
    let f = m.get_i64(5);
    let g = map_remove(m, 5);
    let h = m.contains_i64(10);
    assert(saved == Option::Some(12) && d == Option::Some(12));
    assert(f == Option::Some(91) && g == Option::Some(91));
    assert(c == Option::Some(8) && m.len == 1);
    assert(h && map_value(m, 10) == 40 && !map_has(m, 5));
    ret 0;
}
"#;
    assert_eq!(failures(&program(source)), vec![]);
}

#[test]
fn padded_integer_and_boolean_values_follow_the_same_model() {
    let source = r#"use std_core::*;
use std_collections::*;
fn integer(k: i64, x: i32) eff { mem } {
    let m: HashMap<i64, i32> = map_new();
    let a = m.insert(k, x);
    assert(map_has(m, k) && map_value(m, k) == x);
    let b = m.get_i64(k);
    assert(b == Option::Some(x));
    let c = m.insert_i64(k, 9);
    assert(c == Option::Some(x) && map_value(m, k) == 9);
    let d = m.remove(k);
    assert(d == Option::Some(9) && !map_has(m, k));
}
fn flag(k: u64, x: bool) eff { mem } {
    let m: HashMap<u64, bool> = map_new();
    let a = m.insert_u64(k, x);
    assert(map_has(m, k) && map_value(m, k) == x);
    let b = m.get(k);
    assert(b == Option::Some(x));
    let c = m.insert(k, true);
    assert(c == Option::Some(x) && map_value(m, k));
    let d = m.remove_u64(k);
    assert(d == Option::Some(true) && !map_has(m, k));
}
fn main() -> i64 eff { mem } {
    integer(-2, -5);
    flag(3, false);
    ret 0;
}
"#;
    assert_eq!(failures(&program(source)), vec![]);
    for (good, bad) in [
        ("map_value(m, k) == 9", "map_value(m, k) == 10"),
        ("&& map_value(m, k));", "&& !map_value(m, k));"),
    ] {
        let wrong = failures(&program(&source.replace(good, bad)));
        assert_eq!(wrong.len(), 1, "{wrong:?}");
        assert_eq!(wrong[0].0, "E_ASSERT_FAIL");
    }
}

#[test]
fn unsigned_keys_cross_the_signed_boundary() {
    let source = r#"use std_core::*;
use std_collections::*;

fn check(k: u64, v: u64) eff { mem } {
    let m: HashMap<u64, u64> = map_new();
    let a = m.insert(k, v);
    assert(a == Option::None);
    assert(map_has(m, k) && map_value(m, k) == v);
    let b = m.get_u64(k);
    assert(b == Option::Some(v));
    let c = m.insert_u64(k, 7);
    assert(c == Option::Some(v));
    let d = m.get(k);
    assert(d == Option::Some(7));
    let e = m.remove_u64(k);
    assert(e == Option::Some(7) && !map_has(m, k));
}
fn main() -> i64 eff { mem } {
    check(18446744073709551615, 18446744073709551614);
    ret 0;
}
"#;
    assert_eq!(failures(&program(source)), vec![]);
}

#[test]
fn proof_dependencies_follow_model_clauses_and_authority() {
    let original = program(MIXED);
    for (name, operation) in [
        ("map_insert__i64__i64", "map_put("),
        ("map_get__i64__i64", "map_value("),
        ("map_remove__i64__i64", "map_del("),
    ] {
        let mut ast = original.clone();
        let f = ast
            .program
            .functions
            .iter_mut()
            .find(|f| f.name.ends_with(&format!("__{name}")))
            .unwrap();
        let count = f.ensures.len();
        f.ensures.retain(|e| !e.to_source().contains(operation));
        assert_eq!(f.ensures.len() + 1, count, "{name}");
        let errors = failures(&ast);
        assert!(
            errors.iter().any(|(code, _, _)| matches!(
                code.as_str(),
                "E_ASSERT_FAIL" | "E_POSTCOND_FAIL" | "E_CONTRACT_UNDECIDABLE" | "E_PROOF_UNKNOWN"
            )),
            "{name}: {errors:?}"
        );
    }
    let mut unsealed = original;
    unsealed.policy.sealed.clear();
    let errors = failures(&unsealed);
    assert!(
        errors
            .iter()
            .any(|(code, _, _)| code == "E_MODEL_AUTHORITY"),
        "{errors:?}"
    );
}

#[test]
fn rejects_stale_membership_values_and_options() {
    let source = r#"
use std_core::*;
use std_collections::*;
fn reinsert() eff { mem } {
    let m: HashMap<i64,i64> = map_new();
    let a = map_insert(m, 4, 10);
    let b = m.remove_i64(4);
    let g = m.insert(4, 11);
    assert(g == Option::Some(10));
}

fn main() -> i64 eff { mem } {
    reinsert();
    let m: HashMap<i64,i64> = map_new();
    let a = map_insert_i64(m, 4, 8);
    let b = m.get_i64(4);
    assert(b == Option::Some(9));
    assert(map_value(m, 4) == 9);
    let c = m.insert_i64(4, 10);
    assert(c == Option::Some(10));
    let d = map_remove(m, 4);
    assert(d == Option::None);
    assert(map_has(m, 4));
    let e = m.contains(4);
    assert(e);
    let f = map_get_i64(m, 4);
    assert(f == Option::Some(10));
    ret 0;
}
"#;
    let failures = failures(&program(source));
    let expected: Vec<_> = source
        .lines()
        .enumerate()
        .filter_map(|(i, line)| line.trim().starts_with("assert(").then_some(i + 1))
        .collect();
    let mut actual: Vec<_> = failures
        .iter()
        .filter_map(|(code, _, line)| (code == "E_ASSERT_FAIL").then_some(*line))
        .collect();
    actual.sort_unstable();
    assert_eq!(actual, expected, "{failures:?}");
}

#[test]
fn projected_writes_and_clear_retire_previous_facts() {
    let source = r#"use std_core::*;
use std_collections::*;
fn main() -> i64 eff { mem } {
    let m: HashMap<i64,i64> = map_new();
    let prev = m.insert_i64(10, 5);
    assert(map_value(m, 10) == 5);
    let inout x = map_val_at_mut(m, 0);
    x = 6;
    assert(map_value(m, 10) == 5);
    let a = m.get(10);
    assert(a == Option::Some(5));
    m.clear();
    assert(map_has(m, 10));
    ret 0;
}
"#;
    let mut errors: Vec<_> = failures(&program(source))
        .into_iter()
        .map(|(code, _, line)| (code, line))
        .collect();
    errors.sort();
    assert_eq!(
        errors,
        [9, 11, 13].map(|line| ("E_ASSERT_FAIL".to_owned(), line))
    );
}

#[test]
fn rehash_and_swap_removal_keep_every_slot_reachable() {
    let dir = Scratch::new();
    let file = dir.0.join("churn.word");
    std::fs::write(
        &file,
        r#"use std_core::*;
use std_collections::*;
fn main() -> i64 eff { mem, io } {
    let m: HashMap<i64, i64> = map_new();
    for i in 0..512 {
        if m.insert(i, i + 1) != Option::None { ret 1; }
    }
    for i in 0..256 {
        let k = i * 2;
        if m.remove_i64(k) != Option::Some(k + 1) { ret 2; }
        if map_contains(m, k) { ret 3; }
        if m.get(k + 1) != Option::Some(k + 2) { ret 4; }
    }
    for i in 0..512 {
        let before = map_insert_i64(m, i, i + 3);
        if i % 2 == 0 {
            if before != Option::None { ret 5; }
        } else {
            if before != Option::Some(i + 1) { ret 6; }
        }
        if m.get_i64(i) != Option::Some(i + 3) { ret 7; }
    }
    for i in 0..512 {
        if m.remove(i) != Option::Some(i + 3) { ret 8; }
    }
    io.println(m.len());
    ret 0;
}
"#,
    )
    .unwrap();
    let output = dir
        .wordc(&[
            "run",
            "--interp",
            "--leak-check",
            "--no-cache",
            "--std",
            STD,
        ])
        .arg(file)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.stdout, b"0\n");
}

#[test]
fn key_equation_is_checked_against_every_return() {
    let source = r#"use std_core::*;
use std_collections::*;
impl Hash for i32 { fn hash(view self) -> i64 { ret self as i64; } }
impl Eq for i32 {
    fn eq(view self, view rhs: i32) -> bool { ret self == rhs; }
}
fn main() -> i64 eff { mem } {
    let k: i32 = 7;
    let m: HashMap<i32, i64> = map_new();
    m.insert(k, 42);
    assert(map_has(m, k));
    ret 0;
}
"#;
    assert_eq!(failures(&program(source)), vec![]);
    for body in [
        "{ ret false; }",
        "{ ret true; }",
        "{ ret self <= rhs; }",
        "ens ret == false { ret false; }",
        "ens ret == (self == rhs) { ret false; }",
        "ens true { if self == 0 { ret true; } ret self == rhs; }",
    ] {
        let invalid = source.replace("{ ret self == rhs; }", body);
        let errors = failures(&program(&invalid));
        assert!(
            errors.iter().any(|(code, _, _)| matches!(
                code.as_str(),
                "E_IFACE_LISKOV_ENS" | "E_POSTCOND_FAIL"
            )),
            "{body}: {errors:?}"
        );
    }
}

#[test]
fn projected_keys_ignore_non_key_state_for_both_methods() {
    let source = r#"use std_core::*;
use std_collections::*;
struct Entry { text: String, metadata: i64 }
model key units: Seq<u8> = text.units
impl Eq for Entry {
    fn eq(view self, view other: Entry) -> bool eff { mem } {
        ret string_eq(self.text, other.text);
    }
}
impl Hash for Entry {
    fn hash(view self) -> i64 { ret 17; }
}
fn main() -> i64 eff { mem } {
    let m: HashMap<Entry, i64> = map_new();
    let a = Entry { text: string_from_str(slice.from_str("abc")), metadata: 3 };
    let b = Entry { text: string_from_str(slice.from_str("abc")), metadata: 9 };
    m.insert(a, 42);
    let found = m.get(b);
    assert(found == Option::Some(42));
    ret 0;
}
"#;
    assert_eq!(failures(&program(source)), vec![]);
    for invalid in [
        source.replace("ret 17;", "ret self.metadata;"),
        source.replace(
            "ret string_eq",
            "ret self.metadata == other.metadata && string_eq",
        ),
        source.replace("ret 17;", "ret read(self);")
            + "fn read(view x: Entry) -> i64 { ret x.metadata; }",
    ] {
        let errors = failures(&program(&invalid));
        assert!(
            errors.iter().any(|(code, _, _)| matches!(
                code.as_str(),
                "E_IFACE_LISKOV_ENS" | "E_POSTCOND_FAIL"
            )),
            "{errors:?}"
        );
    }
}
