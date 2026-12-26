use crate::{CrateCapPolicy, Diagnostic, Verifier};
use word_hash::ProofCache;
use word_parse::{lexer::tokenize, parser::Parser};

const BOX: &str = r#"
pub opaque struct std_alloc__Box<T> { ptr: i64 }
drop std_alloc__Box<T>(self) eff { mem, raw_mem } {
    if self.ptr != 0 {
        if true {
            let value = mem.take::<T>(self.ptr, 0);
        }
        mem.free(self.ptr, mem.size_of::<T>());
    }
}
"#;

const RAW_BUF: &str = r#"
pub opaque struct std_alloc__RawBuf<T> { ptr: i64, cap: i64, init: i64 }
inv init >= 0 && init <= cap && cap <= 268435456
drop std_alloc__RawBuf<T>(self) eff { mem, raw_mem } {
    let i = self.init;
    while i > 0 inv i >= 0 && i <= self.init dec i {
        i = i - 1;
        let element = mem.take::<T>(self.ptr, i * mem.size_of::<T>());
    }
    if self.cap > 0 {
        mem.free(self.ptr, self.cap * mem.size_of::<T>());
    }
}
"#;

const NODE: &str = "enum Option<T> { Some(T), None }
struct Node { next: Option<std_alloc__Box<Node>> }
fn release(own n: Node) eff { mem } {}";

const TREE: &str = "struct Vec<T> { buf: std_alloc__RawBuf<T> }
struct Tree { children: Vec<Tree> }
fn release(own t: Tree) eff { mem } {}";

const AST: &str = "struct Vec<T> { buf: std_alloc__RawBuf<T> }
enum Ast { Leaf(i64), List(Vec<Ast>) }
fn release(own t: Ast) eff { mem } {}";

fn verify(alloc: &str, owner: &str, sealed: bool, app: &str) -> Vec<Diagnostic> {
    let source = format!("{alloc}\n{app}");
    let mut program = Parser::new(tokenize(&source).unwrap())
        .parse_program()
        .unwrap();
    let crate_at = |line| {
        if line <= alloc.lines().count() {
            owner
        } else {
            "app"
        }
        .to_owned()
    };
    for s in &mut program.structs {
        s.crate_name = crate_at(s.span.line);
    }
    for d in &mut program.drops {
        d.crate_name = crate_at(d.span.line);
    }
    for f in &mut program.functions {
        f.crate_name = crate_at(f.span.line);
    }
    for e in &mut program.enums {
        e.crate_name = crate_at(e.span.line);
    }
    let program = word_mono::monomorphize_program(&program).unwrap();
    let mut policy = CrateCapPolicy::default();
    if sealed {
        policy
            .sealed
            .insert(owner.into(), ["raw_mem".into()].into());
    }
    Verifier::new(&program)
        .with_cap_policy(policy)
        .verify_program(&mut ProofCache::load(""), false)
        .diagnostics
}

#[test]
fn sealed_buffer_sweeps_nested_owner_contents_per_element() {
    let alloc = format!("{BOX}\n{RAW_BUF}");
    let app = "enum Option<T> { Some(T), None }
    struct Vec<T> { buf: std_alloc__RawBuf<T> }
    struct Node { next: Option<std_alloc__Box<Node>>, children: Vec<Node> }
    fn release(own n: Node) eff { mem } {}";
    let diagnostics = verify(&alloc, "std-alloc", true, app);
    assert!(diagnostics.is_empty(), "{diagnostics:#?}");
    let repeated = alloc.replace("i * mem.size_of::<T>()", "0");
    let diagnostics = verify(&repeated, "std-alloc", true, app);
    for code in ["E_USE_AFTER_FREE", "E_RECURSION_NON_TOTAL"] {
        expect_error(&diagnostics, code, "drop$std-alloc$std_alloc__RawBuf__Node");
    }
}

#[test]
fn sealed_owned_elements_are_strict_subterms() {
    for (alloc, app) in [(BOX, NODE), (RAW_BUF, TREE), (RAW_BUF, AST)] {
        let diagnostics = verify(alloc, "std-alloc", true, app);
        assert!(diagnostics.is_empty(), "{app}: {diagnostics:#?}");
    }
}

fn expect_error(diagnostics: &[Diagnostic], code: &str, function: &str) {
    assert!(
        diagnostics
            .iter()
            .any(|d| d.code == code && d.function == function),
        "expected {code} in {function}: {diagnostics:?}"
    );
}

#[test]
fn a_container_name_does_not_prove_ownership() {
    for (owner, sealed, name) in [
        ("user", true, "std_alloc__Box"),
        ("std-alloc", false, "std_alloc__Box"),
        ("std-alloc", true, "std_alloc__FakeBox"),
    ] {
        let diagnostics = verify(
            &BOX.replace("std_alloc__Box", name),
            owner,
            sealed,
            &NODE.replace("std_alloc__Box", name),
        );
        expect_error(
            &diagnostics,
            "E_RECURSION_NON_TOTAL",
            &format!("drop${owner}${name}__Node"),
        );
    }
}

#[test]
fn the_cleanup_must_consume_the_receivers_own_element() {
    for alloc in [
        BOX.replace("opaque ", ""),
        BOX.replace("mem.take", "mem.copy"),
        BOX.replace("self.ptr, 0", "8, 0"),
        BOX.replace("self.ptr, 0", "self.ptr, 8"),
        BOX.replace(
            "let value =",
            "let other = mem.take::<T>(8, 0); let value =",
        ),
        BOX.replace("let value =", "let other =")
            .replace("ptr, 0);", "ptr, 0); other = mem.take::<T>(8, 0);"),
    ] {
        let diagnostics = verify(&alloc, "std-alloc", true, NODE);
        expect_error(
            &diagnostics,
            "E_RECURSION_NON_TOTAL",
            "drop$std-alloc$std_alloc__Box__Node",
        );
    }
    for alloc in [
        RAW_BUF.replace("i * mem.size_of", "self.init * mem.size_of"),
        RAW_BUF.replace("i * mem.size_of::<T>", "i * mem.size_of::<i64>"),
        RAW_BUF.replace("let i = self.init", "let i = self.cap"),
    ] {
        let diagnostics = verify(&alloc, "std-alloc", true, TREE);
        expect_error(
            &diagnostics,
            "E_RECURSION_NON_TOTAL",
            "drop$std-alloc$std_alloc__RawBuf__Tree",
        );
    }
}

#[test]
fn a_take_of_an_unrelated_type_is_not_a_subterm() {
    let alloc = BOX.replace("mem.take::<T>", "mem.take::<Node>");
    let app = NODE.replace("std_alloc__Box<Node>", "std_alloc__Box<i64>");
    let diagnostics = verify(&alloc, "std-alloc", true, &app);
    expect_error(
        &diagnostics,
        "E_RECURSION_NON_TOTAL",
        "drop$std-alloc$std_alloc__Box__i64",
    );
}

#[test]
fn user_code_still_requires_termination_proofs() {
    let app = format!(
        "{NODE}
        drop Node(self) eff {{ mem }} {{ direct(); while true {{}} }}
        fn direct() {{ direct(); }}
        fn left() {{ right(); }}
        fn right() {{ left(); }}"
    );
    let diagnostics = verify(BOX, "std-alloc", true, &app);
    for name in ["direct", "left", "right"] {
        expect_error(&diagnostics, "E_RECURSION_NON_TOTAL", name);
    }
    expect_error(&diagnostics, "E_LOOP_NON_TOTAL", "drop$app$Node");
}

#[test]
fn element_descent_does_not_prove_a_loop_in_the_same_drop() {
    let alloc = BOX.replace("mem.free", "while true {} mem.free");
    let diagnostics = verify(&alloc, "std-alloc", true, NODE);
    expect_error(
        &diagnostics,
        "E_LOOP_NON_TOTAL",
        "drop$std-alloc$std_alloc__Box__Node",
    );
    assert!(!diagnostics
        .iter()
        .any(|d| d.code == "E_RECURSION_NON_TOTAL"));
}

#[test]
fn explicit_calls_can_reset_the_measure_across_a_sealed_drop() {
    let alloc = format!(
        "{BOX}
        pub fn wrap<T>(own v: T) -> std_alloc__Box<T> eff {{ mem, raw_mem }} {{
            let ptr = mem.alloc(mem.size_of::<T>());
            mem.put::<T>(ptr, 0, v);
            ret std_alloc__Box {{ ptr: ptr }};
        }}"
    );
    let app = format!(
        "{NODE}
        drop Node(self) eff {{ mem }} {{ rebuild(); }}
        fn rebuild() eff {{ mem }} dec 0 {{
            let b = wrap(Node {{ next: Option::None }});
        }}"
    );
    let diagnostics = verify(&alloc, "std-alloc", true, &app);
    for name in ["drop$app$Node", "rebuild"] {
        expect_error(&diagnostics, "E_RECURSION_NON_TOTAL", name);
    }
}
