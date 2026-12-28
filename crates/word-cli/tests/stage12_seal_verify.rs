mod support;

use std::fs;
use std::path::Path;
use std::process::Command;
use std::time::{Duration, Instant};
use support::Scratch;
use word_pkg::ResolvedWorkspace;
use word_verify::{CrateCapPolicy, Verifier, VerifyReport};

fn verify(source: &str) -> (VerifyReport, Duration) {
    verify_for(source, "wasm32")
}

fn verify_for(source: &str, target: &str) -> (VerifyReport, Duration) {
    let dir = Scratch::new();
    let file = dir.0.join("main.word");
    fs::write(&file, source).unwrap();
    let std = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../std/word-std");
    let ws = ResolvedWorkspace::from_single_file(&file, target, &std).unwrap();
    let linked = ws.linked_program("root", target).unwrap();
    let mut program = word_mono::monomorphize_program(&linked).unwrap();
    word_pkg::eliminate_dead_code(&mut program, &["main"]);
    let policy = CrateCapPolicy {
        model_sources: ws.graph.model_sources,
        sealed: ws
            .graph
            .crates
            .values()
            .filter(|spec| !spec.sealed_effects.is_empty())
            .map(|spec| (spec.name.clone(), spec.sealed_effects.clone()))
            .collect(),
        ..CrateCapPolicy::default()
    };
    let start = Instant::now();
    let report = Verifier::new_for_target(&program, target)
        .with_cap_policy(policy)
        .verify_uncached();
    (report, start.elapsed())
}

fn clean(source: &str) -> (VerifyReport, Duration) {
    let (report, elapsed) = verify(source);
    assert!(report.diagnostics.is_empty(), "{:#?}", report.diagnostics);
    assert!(report.total_functions > 1 && report.cached_hits == 0);
    (report, elapsed)
}

fn rejects(source: &str, code: &str) {
    let (report, _) = verify(source);
    assert!(
        report.diagnostics.iter().any(|d| d.code == code),
        "expected {code}: {:#?}",
        report.diagnostics
    );
}

#[test]
fn recursive_enum_drops_stay_under_two_seconds() {
    for (count, payload, args) in [
        (
            10,
            "Box<Expr>, Box<Expr>",
            "box_new(Expr::Leaf), box_new(Expr::Leaf)",
        ),
        (20, "Box<Expr>", "box_new(Expr::Leaf)"),
    ] {
        let variants = (0..count)
            .map(|i| format!("Op{i}({payload})"))
            .collect::<Vec<_>>()
            .join(", ");
        let (report, elapsed) = clean(&format!(
            "use std_alloc::*;
            enum Expr {{ Leaf, {variants} }}
            fn main() -> i64 eff {{ mem }} {{
                let expr = Expr::Op0({args});
                ret 0;
            }}"
        ));
        assert!(report
            .proof_hashes
            .keys()
            .any(|key| key.contains("drop$") && key.ends_with("Expr")));
        assert!(
            elapsed < Duration::from_secs(2),
            "{count} recursive variants took {elapsed:?}"
        );
    }
}

#[test]
fn payload_key_compares_tags_and_values() {
    let source = r#"
use std_core::*;
use std_collections::*;
enum Key { Empty, Number(i64) }
impl Hash for Key {
    fn hash(view self) -> i64 {
        match self {
            Key::Empty => { ret 0; }
            Key::Number(n) => { ret n; }
        }
    }
}
impl Eq for Key {
    fn eq(view self, view other:Key) -> bool {
        match self {
            Key::Empty => { ret other == Key::Empty; }
            Key::Number(x) => {
                match other {
                    Key::Empty => { ret false; }
                    Key::Number(y) => { ret x == y; }
                }
            }
        }
    }
}
fn main() -> i64 eff { mem } {
    let key = Key::Number(9);
    let map:HashMap<Key,i64> = map_new();
    map.insert(key, 42);
    ret 0;
}
"#;
    clean(source);
    rejects(&source.replace("x == y", "true"), "E_POSTCOND_FAIL");
}

#[test]
fn vector_key_hashes_and_compares_elements() {
    let source = r#"
use std_core::*;
use std_collections::*;
struct Key { data:Vec<i64>, tag:i64 }
impl Hash for Key {
    fn hash(view self) -> i64 eff { mem } {
        let h:i64 = self.tag;
        for i in 0..vec_len(self.data) {
            h = wrapping_mul(h ^ self.data[i], 31);
        }
        ret h;
    }
}
impl Eq for Key {
    fn eq(view self, view other:Key) -> bool eff { mem } {
        if self.tag != other.tag { ret false; }
        let n = vec_len(self.data);
        if n != vec_len(other.data) { ret false; }
        let i:i64 = 0;
        while i < n
            inv forall j in 0..i => seq_get(self.data.items,j) == seq_get(other.data.items,j)
        {
            if self.data[i] != other.data[i] { ret false; }
            i = i + 1;
        }
        ret true;
    }
}
fn main() -> i64 eff { mem } {
    let data:Vec<i64> = vec_new();
    data.push(42);
    let key = Key { data:data, tag:1 };
    let map:HashMap<Key,i64> = map_new();
    map.insert(key, 42);
    ret 0;
}
"#;
    clean(source);
    rejects(
        &source.replace("self.tag != other.tag", "false"),
        "E_POSTCOND_FAIL",
    );
}

#[test]
fn scalar_model_key_ignores_metadata() {
    let source = r#"
use std_core::*;
use std_collections::*;
struct Key { id:i64, metadata:i64 }
model key identity:i64 = id
impl Hash for Key {
    fn hash(view self) -> i64 { ret self.id; }
}
impl Eq for Key {
    fn eq(view self, view other:Key) -> bool { ret self.id == other.id; }
}
fn main() -> i64 eff { mem } {
    let map:HashMap<Key,i64> = map_new();
    let a = Key { id:7, metadata:1 };
    let b = Key { id:7, metadata:2 };
    map.insert(a, 42);
    let hit = map.get(b);
    assert(hit == Option::Some(42));
    ret 0;
}
"#;
    clean(source);
    rejects(
        &source.replace("ret self.id;", "ret self.metadata;"),
        "E_IFACE_LISKOV_ENS",
    );
    rejects(
        &source.replace("other.id", "other.metadata"),
        "E_POSTCOND_FAIL",
    );
}

#[test]
fn tree_insert_descends_through_inout_after_early_return() {
    let source = r#"
use std_core::*;
use std_alloc::*;
struct Node { key:i64, left:Option<Box<Node>>, right:Option<Box<Node>> }
fn insert(inout tree:Option<Box<Node>>, k:i64) -> bool dec tree eff { mem } {
    match inout tree {
        Option::Some(child) => {
            let inout node = box_at_mut(child);
            if k < node.key { ret insert(node.left, k); }
            if k > node.key { ret insert(node.right, k); }
            ret false;
        }
        _ => {
            tree = Option::Some(box_new(Node { key:k, left:Option::None, right:Option::None }));
            ret true;
        }
    }
}
fn main() -> i64 eff { mem } {
    let root:Option<Box<Node>> = Option::None;
    insert(root, 2);
    insert(root, 1);
    insert(root, 3);
    ret 0;
}
"#;
    clean(source);
    rejects(
        &source.replace("insert(node.right, k)", "insert(tree, k)"),
        "E_RECURSION_DEC_FAIL",
    );
}

#[test]
fn every_loop_branch_pushes_before_indexing() {
    let arms = (0..24)
        .map(|i| format!("if i == {i} {{ out.push({i}); }} else "))
        .collect::<String>();
    let source = format!(
        "use std_core::*; use std_collections::*;
        fn main() -> i64 eff {{ mem }} {{
            let out:Vec<i64> = vec_new();
            for i in 0..32 {{
                {arms}{{ out.push(24); }}
            }}
            ret out[0];
        }}"
    );
    clean(&source);
    rejects(&source.replace("out[0]", "out[32]"), "E_PRECOND_FAIL");
}

fn agent(dir: &Scratch, source: &str) -> Command {
    fs::write(dir.0.join("main.word"), source).unwrap();
    dir.wordc(&["verify", "--no-cache", "--format=agent", "main.word"])
}

fn report(command: &mut Command, exit: i32) -> String {
    let output = command.output().unwrap();
    assert_eq!(output.status.code(), Some(exit), "{output:?}");
    String::from_utf8(output.stdout).unwrap()
}

#[test]
fn agent_distinguishes_witnesses_unknown_proofs_and_semantic_errors() {
    let dir = Scratch::new();
    for (source, exit, code, class) in [
        (
            "fn main() -> i64 ens ret == 1 { ret 0; }",
            1,
            "E_POSTCOND_FAIL",
            "counterexample",
        ),
        (
            "fn sq(x:i64) -> i64 req -1000 <= x && x <= 1000 ens ret >= x { ret x*x; }
          fn main() -> i64 { ret sq(2); }",
            1,
            "E_POSTCOND_FAIL",
            "solver_incomplete",
        ),
        (
            "fn main() -> i64 { io.println(1); ret 0; }",
            1,
            "E_EFFECT_DENIED",
            "semantic",
        ),
        ("fn broken(", 2, "E_PARSE", "semantic"),
    ] {
        let json = report(&mut agent(&dir, source), exit);
        assert!(
            json.split(r#""schema": "word.diagnostic.v3""#)
                .skip(1)
                .any(|d| d.contains(&format!(r#""code": "{code}""#))
                    && d.contains(&format!(r#""classification": "{class}""#))),
            "{json}"
        );
    }
}

#[cfg(unix)]
#[test]
fn word_z3_selects_the_solver_for_version_and_fallback() {
    use std::os::unix::fs::PermissionsExt;
    let dir = Scratch::new();
    let solver = dir.0.join("custom solver");
    fs::write(
        &solver,
        r#"#!/bin/sh
if [ "$1" = "--version" ]; then
    echo "Z3 version 4.12.0"
    echo "$1" > version
else
    /bin/cat > query
    echo unknown
fi
"#,
    )
    .unwrap();
    fs::set_permissions(&solver, fs::Permissions::from_mode(0o700)).unwrap();
    let vars = (0..10).map(|i| format!("x{i}")).collect::<Vec<_>>();
    let params = vars.join(":i64, ") + ":i64";
    let bounds = vars
        .iter()
        .map(|x| format!("({x} == 0 || {x} == 1)"))
        .collect::<Vec<_>>()
        .join(" && ");
    let sum = vars.join(" + ");
    let source = format!(
        "fn pack({params}) -> i64 req {bounds} ens {sum} <= 10 {{ ret 0; }}
        fn main() -> i64 {{ ret 0; }}"
    );
    let json = report(
        agent(&dir, &source)
            .arg("--solver=z3")
            .env("PATH", &dir.0)
            .env("WORD_Z3", solver),
        1,
    );
    assert_eq!(
        fs::read_to_string(dir.0.join("version")).unwrap(),
        "--version\n"
    );
    assert!(fs::read_to_string(dir.0.join("query"))
        .unwrap()
        .contains("(check-sat)"));
    assert!(json.contains(r#""unknown": 1"#), "{json}");
    assert!(
        json.contains(r#""classification": "budget_exceeded""#),
        "{json}"
    );
}

#[test]
fn signed_division_and_wrapping_add_are_exact() {
    let dir = Scratch::new();
    let source = "fn main() -> i64 {
        assert(7 / -2 == -3);
        assert(wrapping_add(9223372036854775807, 1) == -9223372036854775808);
        ret 0;
    }";
    report(&mut agent(&dir, source), 0);
    for wrong in [
        source.replace("== -3", "== -4"),
        source.replace("== -9223372036854775808", "== 0"),
    ] {
        let json = report(&mut agent(&dir, &wrong), 1);
        assert!(json.contains("E_ASSERT_FAIL"), "{json}");
    }
}

#[test]
fn non_releasing_drop_keeps_backing_buffer_live_and_rejects_releasing_drop() {
    let dir = Scratch::new();
    let live = r#"
struct Note { slot: i64 }
drop Note(self) eff { mem, raw_mem } {
    let _x = mem.load_i64(self.slot, 0);
}
fn finish(own n: Note) eff { mem, raw_mem } {}
fn main() -> i64 eff { mem, raw_mem } {
    let p = mem.alloc(8);
    mem.store_i64(p, 0, 3);
    let n = Note { slot: p };
    finish(n);
    let v = mem.load_i64(p, 0);
    mem.free(p, 8);
    ret v;
}
"#;
    report(&mut agent(&dir, live), 0);

    let empty_mem_effect = r#"
struct Note { slot: i64 }
drop Note(self) eff { mem } {}
fn finish(own n: Note) eff { mem, raw_mem } {}
fn main() -> i64 eff { mem, raw_mem } {
    let p = mem.alloc(8);
    mem.store_i64(p, 0, 3);
    let n = Note { slot: p };
    finish(n);
    mem.free(p, 8);
    ret 0;
}
"#;
    report(&mut agent(&dir, empty_mem_effect), 0);

    let releasing_drop = r#"
struct Owner { slot: i64 }
drop Owner(self) eff { mem, raw_mem } {
    mem.free(self.slot, 8);
}
fn finish(own o: Owner) eff { mem, raw_mem } {}
fn main() -> i64 eff { mem, raw_mem } {
    let p = mem.alloc(8);
    mem.store_i64(p, 0, 3);
    let o = Owner { slot: p };
    finish(o);
    let v = mem.load_i64(p, 0);
    ret v;
}
"#;
    let json = report(&mut agent(&dir, releasing_drop), 1);
    assert!(json.contains("E_USE_AFTER_FREE"), "{json}");

    let pre_release_non_freeing = r#"
struct Note { slot: i64 }
drop Note(self) eff { mem, raw_mem } {
    let _x = mem.load_i64(self.slot, 0);
}
fn main() -> i64 eff { mem, raw_mem } {
    let p = mem.alloc(8);
    mem.store_i64(p, 0, 3);
    let n = Note { slot: p };
    mem.free(p, 8);
    ret 0;
}
"#;
    let json = report(&mut agent(&dir, pre_release_non_freeing), 1);
    assert!(json.contains("E_USE_AFTER_FREE"), "{json}");
}

#[test]
fn raw_mem_container_handle_provenance_rejects_post_release_reads() {
    let cases = [
        r#"
use std_core::*;
use std_alloc::*;
fn main() -> i64 eff { mem, raw_mem } {
    let p = mem.alloc(8);
    mem.store_i64(p, 0, 3);
    let b = box_new(p);
    mem.free(p, 8);
    let q = box_into(b);
    let v = mem.load_i64(q, 0);
    ret v;
}
"#,
        r#"
use std_core::*;
use std_collections::*;
fn main() -> i64 eff { mem, raw_mem } {
    let p = mem.alloc(8);
    mem.store_i64(p, 0, 3);
    let xs: Vec<i64> = vec_new();
    xs.push(p);
    mem.free(p, 8);
    if xs.len() == 1 {
        let v = mem.load_i64(xs[0], 0);
    }
    ret 0;
}
"#,
        r#"
use std_core::*;
use std_sync::*;
fn main() -> i64 eff { mem, raw_mem, sync } {
    let p = mem.alloc(8);
    mem.store_i64(p, 0, 3);
    let a = atomic_new(p);
    mem.free(p, 8);
    let q = atomic_load(a);
    let v = mem.load_i64(q, 0);
    ret v;
}
"#,
        r#"
use std_core::*;
use std_collections::*;
struct Holder { ptr: i64 }
fn main() -> i64 eff { mem, raw_mem } {
    let p = mem.alloc(8);
    mem.store_i64(p, 0, 3);
    let xs: Vec<Holder> = vec_new();
    xs.push(Holder { ptr: p });
    mem.free(p, 8);
    if xs.len() == 1 {
        let h = xs[0];
        let v = mem.load_i64(h.ptr, 0);
    }
    ret 0;
}
"#,
    ];
    for source in cases {
        let (report, _) = verify_for(source, "linux-x64");
        assert!(
            report
                .diagnostics
                .iter()
                .any(|d| d.code == "E_USE_AFTER_FREE"),
            "expected E_USE_AFTER_FREE: {:#?}",
            report.diagnostics
        );
    }
}
