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
    let program = Parser::new(tokenize(&source).unwrap())
        .parse_program()
        .unwrap();
    verify_program(alloc, owner, sealed, program)
}

fn verify_program(
    alloc: &str,
    owner: &str,
    sealed: bool,
    mut program: word_ast::Program,
) -> Vec<Diagnostic> {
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
fn ownership_follows_the_sealed_receiver_and_cleanup() {
    for (owner, name) in [
        ("user", "std_alloc__Box"),
        ("std-alloc", "std_alloc__FakeBox"),
        ("arena", "Slot"),
    ] {
        let source = BOX.replace("std_alloc__Box", name);
        let app = NODE.replace("std_alloc__Box", name);
        let diagnostics = verify(&source, owner, true, &app);
        assert!(diagnostics.is_empty(), "{diagnostics:#?}");
        expect_error(
            &verify(&source, owner, false, &app),
            "E_RECURSION_NON_TOTAL",
            &format!("drop${owner}${name}__Node"),
        );
    }
}

#[test]
fn renamed_owner_and_accessor_follow_typed_aliases() {
    let rename = |s: &str| {
        s.replace("std_alloc__Box", "Cell")
            .replace("ptr", "address")
            .replace("see", "read_child")
    };
    let source = rename(&format!("{BOX}{BORROW}"))
        .replace(
            "if self.address != 0",
            "let base = self.address; if 0 != base",
        )
        .replace("if true {", "let offset = 0;")
        .replace("self.address, 0);\n        }", "base, offset);")
        .replace(
            "ret mem.place::<T>(b.address, 0);",
            "let loc = 0; ret mem.place::<T>(b.address, loc);",
        );
    let app = rename(TRAVERSE);
    let diagnostics = verify(&source, "arena", true, &app);
    assert!(diagnostics.is_empty(), "{diagnostics:#?}");
    for invalid in [
        source.replace("0 != base", "0 == base"),
        source.replace("let offset = 0", "let offset = 1"),
        source.replace("let loc = 0", "let loc = 1"),
        source.replace("let loc =", "b.address = 0; let loc ="),
    ] {
        expect_error(
            &verify(&invalid, "arena", true, &app),
            "E_RECURSION_DEC_FAIL",
            "visit",
        );
    }
}

#[test]
fn indexed_cleanup_tracks_the_live_prefix_and_element_stride() {
    let source = RAW_BUF
        .replace("std_alloc__RawBuf", "Storage")
        .replace("ptr", "base")
        .replace("init", "used")
        .replace("cap", "limit")
        .replace("let i =", "let width = mem.size_of::<T>(); let i =")
        .replace("let element =", "let offset = width * i; let element =")
        .replace("i * mem.size_of::<T>()", "offset");
    let app = TREE.replace("std_alloc__RawBuf", "Storage");
    let diagnostics = verify(&source, "arena", true, &app);
    assert!(diagnostics.is_empty(), "{diagnostics:#?}");
    let modeled = source.replace(
        "inv used >= 0 && used <= limit",
        "model live: i64 = used\nmodel bound: i64 = limit\ninv live >= 0 && live <= bound",
    );
    let diagnostics = verify(&modeled, "arena", true, &app);
    assert!(diagnostics.is_empty(), "{diagnostics:#?}");
    for invalid in [
        source.replace("dec i", "dec self.used"),
        source.replace("i > 0", "i >= 0"),
        source.replace("i - 1", "i - 2"),
        source.replace("width * i", "width * self.used"),
        source.replace("i = self.used", "i = self.limit"),
        source.replace("self.base, offset", "self.limit, offset"),
        source.replace("let element =", "i = self.used; let element ="),
        source.replace(
            "self.limit * mem.size_of::<T>()",
            "self.used * mem.size_of::<T>()",
        ),
        source.replace("used <= limit", "limit <= used"),
        source.replace("let element =", "mem.free(self.base, width); let element ="),
    ] {
        expect_error(
            &verify(&invalid, "arena", true, &app),
            "E_RECURSION_NON_TOTAL",
            "drop$arena$Storage__Tree",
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
fn ambiguous_instance_encodings_do_not_identify_owned_elements() {
    let qualified = NODE.replace("Node", "app__Node");
    let diagnostics = verify(BOX, "arena", true, &qualified);
    assert!(diagnostics.is_empty(), "{diagnostics:#?}");
    let source = BOX
        .replace("std_alloc__Box<T>", "Pair<A, B>")
        .replace("::<T>", "::<i64__bool>");
    let app = "struct i64__bool { value: Pair<i64, bool> }
        fn release(own t: i64__bool) eff { mem } {}";
    let diagnostics = verify(&source, "arena", true, app);
    expect_error(
        &diagnostics,
        "E_RECURSION_NON_TOTAL",
        "drop$arena$Pair__i64__bool",
    );
    for (ty, name) in [("[i64; 3]", "arr_i64_3"), ("Slice<i64>", "slice_i64")] {
        let source = BOX
            .replace("std_alloc__Box", "Cell")
            .replace("::<T>", &format!("::<{name}>"));
        let app = format!(
            "struct {name} {{ value: Cell<{ty}> }} fn release(own t: {name}) eff {{ mem }} {{}}"
        );
        let diagnostics = verify(&source, "arena", true, &app);
        expect_error(
            &diagnostics,
            "E_RECURSION_NON_TOTAL",
            &format!("drop$arena$Cell__{name}"),
        );
    }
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

const WRAP: &str = "
pub fn wrap<T>(own v: T) -> std_alloc__Box<T> eff { mem, raw_mem } {
    let ptr = mem.alloc(mem.size_of::<T>());
    mem.put::<T>(ptr, 0, v);
    ret std_alloc__Box { ptr: ptr };
}";

#[test]
fn explicit_calls_can_reset_the_measure_across_a_sealed_drop() {
    let alloc = format!("{BOX}{WRAP}");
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

fn proves(app: &str) {
    let diagnostics = verify("", "", false, app);
    assert!(diagnostics.is_empty(), "{app}: {diagnostics:#?}");
}

const SERIES: &str = "fn total(n: i64) -> i64
    req 0 <= n && n <= 1000000
    ens 2 * ret == n * (n - 1)
{
    let acc = 0;
    let i = 0;
    while i < n
        inv i >= 0 && i <= n
        inv 2 * acc == i * (i - 1)
        dec n - i
    {
        acc = acc + i;
        i = i + 1;
    }
    ret acc;
}";

#[test]
fn quadratic_loop_obligations() {
    proves(SERIES);
    proves(
        &SERIES
            .replace("n\n        inv 2", "n && 2")
            .replace("2 * ret == n * (n - 1)", "ret == n * (n - 1) / 2"),
    );
    proves(&SERIES.replace("dec n - i", ""));
    for (source, code) in [
        (
            SERIES.replace("acc + i", "acc + i + 1"),
            "E_LOOP_INV_PRESERVE",
        ),
        (
            SERIES.replace("n * (n - 1)", "n * (n + 1)"),
            "E_POSTCOND_FAIL",
        ),
        (SERIES.replace("acc = 0", "acc = 1"), "E_LOOP_INV_ENTRY"),
    ] {
        expect_error(&verify("", "", false, &source), code, "total");
    }
}

#[test]
fn signed_and_unsigned_high_bits() {
    proves(
        "fn high(h: i64) -> i64 ens ret >= -16388608 && ret <= 388607 { ret (h >> 40) - 8000000; }",
    );
    proves("fn high(h: u64) -> i64 ens ret >= -8000000 && ret <= 8777215 { ret ((h >> 40) as i64) - 8000000; }");
    for source in [
        "fn high(h: i64) -> i64 ens ret >= -8000000 { ret (h >> 40) - 8000000; }",
        "fn high(h: u64) -> u64 ens ret < 16777215 { ret h >> 40; }",
    ] {
        expect_error(&verify("", "", false, source), "E_POSTCOND_FAIL", "high");
    }
}

#[test]
fn inferred_inclusive_strides() {
    proves("fn walk(n: i64) -> i64 req n >= 1 && n <= 1000000 ens ret == n + 1 { let p = 2; while p <= n { p = p + 1; } ret p; }");
    let walk = "fn walk(n: i64, p: i64) -> i64 req n >= 0 && n <= 1000000 && p >= 2 && p <= 10000 ens ret > n && ret <= n + p { let m = 0; while m <= n { m = m + p; } ret m; }";
    proves(walk);
    for source in [
        walk.replace("p >= 2", "p >= 0"),
        walk.replace("m + p", "m + 0"),
    ] {
        expect_error(
            &verify("", "", false, &source),
            "E_LOOP_NO_PROGRESS",
            "walk",
        );
    }
}

const BORROW: &str = "
pub fn see<T>(view b: std_alloc__Box<T>) -> view T eff { mem, raw_mem } {
    ret mem.place::<T>(b.ptr, 0);
}
pub fn edit<T>(inout b: std_alloc__Box<T>) -> inout T eff { mem, raw_mem } {
    ret mem.place::<T>(b.ptr, 0);
}";

const TRAVERSE: &str = "
enum Option<T> { Some(T), None }
struct Node { left: Option<std_alloc__Box<Node>>, right: Option<std_alloc__Box<Node>> }
fn visit(view t: Option<std_alloc__Box<Node>>) -> i64 dec t eff { mem } {
    match t {
        Option::None => { ret 0; }
        Option::Some(boxed) => {
            let view node = see(boxed);
            let left = visit(node.left);
            ret wrapping_add(left, visit(node.right));
        }
    }
}";

#[test]
fn owned_pair_descent_checks_both_recursive_operands() {
    let alloc = format!(
        "{BOX}{WRAP}{}",
        r#"
        pub fn take_child<T>(own b: std_alloc__Box<T>) -> T eff { mem, raw_mem } {
            let p = b.ptr;
            let value = mem.take::<T>(p, 0);
            mem.free(p, mem.size_of::<T>());
            b.ptr = 0;
            ret value;
        }
    "#
    );
    let src = "enum Tree { Leaf(i64), Node(std_alloc__Box<Tree>, std_alloc__Box<Tree>) }
        fn sum(t: Tree) -> i64 eff { mem } {
            match t {
                Tree::Leaf(v) => { ret v; }
                Tree::Node(l, r) => { ret wrapping_add(sum(take_child(l)), sum(take_child(r))); }
            }
        }";
    let check = |app: &str| verify(&alloc, "arena", true, app);
    let pair = "wrapping_add(sum(take_child(l)), sum(take_child(r)))";
    let wrapped = src.replace(pair, "sum(take_child(l)) +% sum(take_child(r))");
    for valid in [
        src.to_owned(),
        wrapped.clone(),
        wrapped.replace("sum(t:", "sum(own t:"),
        wrapped
            .replace("+%", "+")
            .replace("ret v;", "ret 0;")
            .replace("-> i64", "-> i64 ens ret == 0"),
    ] {
        let errors = check(&valid);
        assert!(errors.is_empty(), "{valid}\n{errors:#?}");
    }
    for bad in [
        src.replace("ret v;", "ret sum(t);"),
        src.replace(pair, "sum(Tree::Node(l, r))"),
        src.replace("take_child(r)", "Tree::Leaf(0)"),
        src.replace("take_child(l)", "Tree::Leaf(0)"),
        src.replace("ret v;", "ret sum(take_child(wrap(Tree::Leaf(v))));"),
    ] {
        expect_error(&check(&bad), "E_RECURSION_NON_TOTAL", "sum");
    }
}

#[test]
fn descends_through_owned_fields_and_enum_payloads() {
    let alloc = format!("{BOX}{BORROW}");
    let tree = "enum Tree { Leaf, Branch(std_alloc__Box<Tree>) }
    fn follow(view t: std_alloc__Box<Tree>) -> i64 dec t eff { mem } {
        let view tree = see(t);
        match tree {
            Tree::Leaf => { ret 0; }
            Tree::Branch(next) => { ret follow(next); }
        }
    }";
    for app in [TRAVERSE, tree] {
        let diagnostics = verify(&alloc, "std-alloc", true, app);
        assert!(diagnostics.is_empty(), "{app}: {diagnostics:#?}");
    }
    for app in [
        TRAVERSE.replace("visit(node.right)", "visit(t)"),
        TRAVERSE.replace("let left = visit(node.left);", "let left = visit(t);"),
        TRAVERSE.replace("visit(node.right)", "visit(Option::None)"),
    ] {
        expect_error(
            &verify(&alloc, "std-alloc", true, &app),
            "E_RECURSION_DEC_FAIL",
            "visit",
        );
    }
}

#[test]
fn updating_a_separate_accumulator_preserves_sibling_descent() {
    let alloc = format!("{BOX}{BORROW}");
    let app = TRAVERSE
        .replace("Node>>) -> i64", "Node>>, inout count: i64) -> i64")
        .replace(
            "visit(node.left);",
            "visit(node.left, count); count = wrapping_add(count, 1);",
        )
        .replace("visit(node.right)", "visit(node.right, count)");
    let diagnostics = verify(&alloc, "std-alloc", true, &app);
    assert!(diagnostics.is_empty(), "{diagnostics:#?}");
    let same = app.replace("visit(node.right, count)", "visit(t, count)");
    expect_error(
        &verify(&alloc, "std-alloc", true, &same),
        "E_RECURSION_DEC_FAIL",
        "visit",
    );
}

#[test]
fn mutable_tree_insertion_keeps_descent_after_early_return() {
    let alloc = format!("{BOX}{BORROW}{WRAP}");
    let app = "enum Option<T> { Some(T), None }
    struct Node { key: i64, left: Option<std_alloc__Box<Node>>, right: Option<std_alloc__Box<Node>> }
    fn insert(inout t: Option<std_alloc__Box<Node>>, k: i64) -> bool dec t eff { mem } {
        match inout t {
            Option::Some(child) => {
                let inout n = edit(child);
                if k < n.key { ret insert(n.left, k); }
                if k > n.key { ret insert(n.right, k); }
                ret false;
            }
            _ => {
                t = Option::Some(wrap(Node { key: k, left: Option::None, right: Option::None }));
                ret true;
            }
        }
    }
    fn main() -> i64 eff { mem } {
        let root: Option<std_alloc__Box<Node>> = Option::None;
        insert(root, 2);
        insert(root, 1);
        insert(root, 3);
        ret 0;
    }";
    let check = |s: &str| verify(&alloc, "arena", true, s);
    for valid in [
        app.replace("_ =>", "Option::None =>"),
        app.replace("if k >", "else if k >"),
        app.replace("ret insert(n.left, k);", "insert(n.left, k); ret true;"),
        app.to_owned(),
    ] {
        let diagnostics = check(&valid);
        assert!(diagnostics.is_empty(), "{diagnostics:#?}");
    }
    for invalid in [
        app.replace("insert(n.left, k)", "insert(t, k)"),
        app.replace("insert(n.right, k)", "insert(t, k)"),
        app.replace("ret insert(n.left, k);", "n.right = Option::None;"),
    ] {
        expect_error(&check(&invalid), "E_RECURSION_DEC_FAIL", "insert");
    }
}

#[test]
fn synthesized_drop_exit_uses_the_enum_declaration() {
    let source = "struct Buffer { ptr:i64 }
        drop Buffer(self) eff { mem, raw_mem } { mem.free(self.ptr, 8); }
        enum Choice { First(Buffer), Second(Buffer), Empty }";
    let program = Parser::new(tokenize(source).unwrap())
        .parse_program()
        .unwrap();
    let mut verifier = Verifier::new(&program);
    let report = verifier.verify_uncached();
    assert!(report.diagnostics.is_empty(), "{:#?}", report.diagnostics);
    let (_, plans) = verifier.into_checked_parts();
    let exits = &plans["drop$Choice"];
    assert_eq!(exits.len(), 1);
    assert_eq!(exits.values().next().unwrap().span, program.enums[0].span);
}

#[test]
fn inout_wildcard_drops_only_unmatched_payloads() {
    let app = "struct Buffer { ptr: i64 }
    drop Buffer(self) eff { mem, raw_mem } { mem.free(self.ptr, 8); }
    enum Choice { Keep(Buffer), Clear(Buffer), Empty }
    fn clear(inout choice: Choice) eff { mem, raw_mem } {
        match inout choice {
            Choice::Keep(item) => { ret; }
            _ => { choice = Choice::Empty; }
        }
    }
    fn main() -> i64 eff { mem, raw_mem } {
        let p = mem.alloc(8);
        let choice = Choice::Keep(Buffer { ptr: p });
        clear(choice);
        ret 0;
    }";
    let diagnostics = verify("", "", false, app);
    assert!(diagnostics.is_empty(), "{diagnostics:#?}");
    let invalid = app
        .replace("Choice::Keep(Buffer", "Choice::Clear(Buffer")
        .replace(
            "clear(choice);",
            "let alias = Buffer { ptr: p }; clear(choice);",
        );
    expect_error(&verify("", "", false, &invalid), "E_USE_AFTER_FREE", "main");
}

#[test]
fn mutable_siblings_must_be_disjoint_entry_subterms() {
    let source = format!("{BOX}{BORROW}");
    let app = "enum Option<T> { Some(T), None }
    struct Node { left: Option<std_alloc__Box<Node>>, right: Option<std_alloc__Box<Node>> }
    fn walk(inout t: Option<std_alloc__Box<Node>>) dec t eff { mem } {
        match inout t {
            Option::None => {}
            Option::Some(child) => {
                let inout n = edit(child);
                walk(n.left);
                walk(n.right);
            }
        }
    }";
    let diagnostics = verify(&source, "arena", true, app);
    assert!(diagnostics.is_empty(), "{diagnostics:#?}");
    for invalid in [
        app.replace("walk(n.right)", "walk(n.left)"),
        app.replace("walk(n.left);", "n.right = Option::None;"),
        app.replace("walk(n.right)", "walk(t)"),
    ] {
        expect_error(
            &verify(&source, "arena", true, &invalid),
            "E_RECURSION_DEC_FAIL",
            "walk",
        );
    }
}

#[test]
fn replacing_or_shadowing_a_subterm_breaks_descent() {
    let alloc = format!("{BOX}{BORROW}");
    let app = "enum Option<T> { Some(T), None }
    struct Node { next: Option<std_alloc__Box<Node>> }
    fn walk(inout t: Option<std_alloc__Box<Node>>) dec t eff { mem } {
        match inout t {
            Option::None => {}
            Option::Some(child) => {
                let inout n = edit(child);
                walk(n.next);
            }
        }
    }";
    let diagnostics = verify(&alloc, "std-alloc", true, app);
    assert!(diagnostics.is_empty(), "{diagnostics:#?}");
    let changed = app.replace("walk(n.next);", "n.next = Option::None; walk(n.next);");
    expect_error(
        &verify(&alloc, "std-alloc", true, &changed),
        "E_RECURSION_DEC_FAIL",
        "walk",
    );
    let shadow = TRAVERSE
        .replace("view t:", "view spare: std_alloc__Box<Node>, view t:")
        .replace("visit(node.left)", "visit(spare, node.left)")
        .replace(
            "ret wrapping_add(left, visit(node.right));",
            "if true { let view node = see(spare); ret visit(spare, node.right); } ret left;",
        );
    let diagnostics = verify(&alloc, "std-alloc", true, &shadow);
    expect_error(&diagnostics, "E_RECURSION_DEC_FAIL", "visit");
    assert_eq!(diagnostics.len(), 1, "{diagnostics:#?}");
}

#[test]
fn nested_inclusive_strides() {
    proves(
        "fn f(n: i64) -> i64 req n >= 1 && n <= 1000000 ens ret == n + 1 {
        let p = 2;
        while p <= n {
            let m = p;
            while m <= n { m = m + p; }
            p = p + 1;
        }
        ret p;
    }",
    );
}

#[test]
fn a_conditional_counter_can_start_above_the_inclusive_limit() {
    proves(
        "fn scan(n: i64) -> i64 req n >= 0 && n <= 1000 ens ret >= 0 && ret <= n {
        let mark: [i64; 1001] = [0; 1001];
        let p = 2;
        let count = 0;
        while p <= n {
            if mark[p] == 0 {
                count = count + 1;
                let m = p * p;
                while m <= n { mark[m] = 1; m = m + p; }
            }
            p = p + 1;
        }
        ret count;
    }",
    );
}

#[test]
fn descent_requires_the_certified_owned_element_projection() {
    let alloc = format!("{BOX}{BORROW}");
    let extended = alloc.replace("ptr: i64", "ptr: i64, other: i64");
    let diagnostics = verify(&extended, "arena", true, TRAVERSE);
    assert!(diagnostics.is_empty(), "{diagnostics:#?}");
    for (source, sealed) in [
        (extended.replace("b.ptr, 0", "b.other, 0"), true),
        (extended.replace("self.ptr !=", "self.other !="), true),
        (
            extended.replace("mem.free(self.ptr", "mem.free(self.other"),
            true,
        ),
        (
            extended.replace("let value =", "self.ptr = self.other; let value ="),
            true,
        ),
        (alloc.replace("b.ptr, 0", "b.ptr, 8"), true),
        (alloc.replace("self.ptr, 0", "self.ptr, 8"), true),
        (alloc, false),
    ] {
        let diagnostics = verify(&source, "std-alloc", sealed, TRAVERSE);
        expect_error(&diagnostics, "E_RECURSION_DEC_FAIL", "visit");
    }
}

#[test]
fn an_unbounded_step_still_needs_an_overflow_proof() {
    let walk = "fn f(n: i64, p: i64) req n >= 0 && n <= 100 && p >= 2 { let m = 0; while m <= n { m = m + p; } }";
    expect_error(&verify("", "", false, walk), "E_INT_OVERFLOW", "f");
    let shift = "fn f(h: u64) -> u64 { ret (h >> 40) - 8000000; }";
    expect_error(&verify("", "", false, shift), "E_INT_OVERFLOW", "f");
}

#[test]
fn existing_products_learn_new_equalities_at_the_loop_exit() {
    proves(&SERIES.replace("ens 2", "req n * (n - 1) >= 0 ens 2"));
}

#[test]
fn a_shift_of_a_checked_linear_expression_respects_the_operand_width() {
    proves(
        "fn f(x: i64, y: i64) -> i64 req x == y * 2 ens ret >= 0 && ret <= 268586472177664 {
        let h = ((x - y) >> 40) - 8000000;
        ret h * h;
    }",
    );
}

const INDEXED: &str = "
pub fn slot<T>(view storage: std_alloc__RawBuf<T>, k: i64) -> view T
    req k >= 0 && k < storage.init
    eff { mem, raw_mem }
{
    let offset = mem.size_of::<T>() * k;
    ret mem.place::<T>(storage.ptr, offset);
}";

const CONTAINER: &str = "
struct Vec<T> { buf: std_alloc__RawBuf<T> }
fn vec_len<T>(view xs: Vec<T>) -> i64
    ens ret == xs.buf.used && ret >= 0 && ret <= 268435456
{ ret xs.buf.init; }
fn vec_at<T>(view xs: Vec<T>, i: i64) -> view T
    req i >= 0 && i < xs.buf.used
    eff { mem }
{ ret slot(xs.buf, i); }
";

const WALK: &str = "
struct Node { children: Vec<Node> }
fn walk(view tree: Node) dec tree eff { mem } {
    let view xs = tree.children;
    let n = vec_len(xs);
    for i in 0..n {
        let view child = vec_at(xs, i);
        walk(child);
    }
    if n > 0 { walk(vec_at(xs, 0)); }
}";

fn indexed_storage() -> String {
    format!("{RAW_BUF}{INDEXED}").replace("inv init", "model used: i64 = init\ninv init")
}

#[test]
fn two_mut_preserves_storage_extent_but_invalidates_contents() {
    let alloc = indexed_storage()
        .replace(
            "model used",
            "model items: Seq<T> = trusted_model(init)\nmodel used",
        )
        .replace("view storage", "inout storage")
        .replace("-> view T", "-> inout T");
    let app = "struct Item { f:i64 }
        struct Items { buf: std_alloc__RawBuf<Item> }
        model len:i64 = buf.used
        fn vec_at_mut(inout xs:Items, i:i64) -> inout Item
            req i >= 0 && i < xs.len
            ens xs.len == old(xs.len)
            eff { mem }
        { ret slot(xs.buf, i); }
        fn two_mut(inout xs:Items) req xs.len == 2 ens xs.len == old(xs.len) eff { mem } {
            let inout a = vec_at_mut(xs, 0);
            a.f = 99;
            let inout b = vec_at_mut(xs, 1);
            b.f = 42;
        }";
    let errors = verify(&alloc, "arena", true, app);
    assert!(errors.is_empty(), "{errors:#?}");
    let stale = app
        .replace(
            "req xs.len == 2",
            "req xs.len == 2 req seq_get(xs.buf.items, 0).f == 1",
        )
        .replace(
            "b.f = 42;",
            "b.f = 42; assert(seq_get(xs.buf.items, 0).f == 1);",
        );
    expect_error(
        &verify(&alloc, "arena", true, &stale),
        "E_ASSERT_FAIL",
        "two_mut",
    );
}

#[test]
fn indexed_descent_follows_owned_storage_across_scopes() {
    let alloc = indexed_storage();
    let expr = "
    enum Expr { Lit(i64), Terms(Vec<Expr>) }
    fn visit(view expr: Expr) dec expr eff { mem } {
        match expr {
            Expr::Lit(value) => {}
            Expr::Terms(items) => {
                let i = 0;
                while i < vec_len(items) inv i >= 0 dec vec_len(items) - i {
                    visit(vec_at(items, i));
                    i = i + 1;
                }
            }
        }
    }";
    for traversal in [WALK, expr] {
        let app = format!("{CONTAINER}{traversal}");
        let diagnostics = verify(&alloc, "arena", true, &app);
        assert!(diagnostics.is_empty(), "{diagnostics:#?}");
    }
}

#[test]
fn indexed_projections_depend_on_the_live_prefix() {
    let alloc = indexed_storage();
    let app = format!("{CONTAINER}{WALK}");
    for invalid in [
        alloc.replace("k >= 0 && ", ""),
        alloc.replace("k < storage.init", "k <= storage.init"),
        alloc.replace("k < storage.init", "k < storage.cap"),
        alloc.replace("storage.ptr, offset", "storage.cap, offset"),
        alloc.replace("storage.ptr, offset", "storage.ptr, 0"),
        alloc.replace("::<T>() * k", "::<i64>() * k"),
        alloc.replace("::<T>() * k", "::<T>() * storage.init"),
    ] {
        expect_error(
            &verify(&invalid, "arena", true, &app),
            "E_RECURSION_DEC_FAIL",
            "walk",
        );
    }
    expect_error(
        &verify(&alloc, "arena", false, &app),
        "E_RECURSION_DEC_FAIL",
        "walk",
    );
}

#[test]
fn renamed_indexed_accessors_can_forward_local_borrows() {
    let rename = |s: &str| {
        s.replace("std_alloc__RawBuf", "Region")
            .replace("Vec", "Forest")
            .replace("vec_at", "read")
            .replace("vec_len", "size")
            .replace("children", "branches")
            .replace("slot", "select")
            .replace("ptr", "address")
            .replace("init", "live")
            .replace("buf", "entries")
    };
    let app = format!("{CONTAINER}{WALK}").replace(
        "ret slot(xs.buf, i);",
        "let view b = xs.buf; let at = i; let view item = slot(b, at); ret item;",
    );
    let diagnostics = verify(&rename(&indexed_storage()), "pool", true, &rename(&app));
    assert!(diagnostics.is_empty(), "{diagnostics:#?}");
}

#[test]
fn implicit_measure_requires_every_call_to_descend() {
    for (alloc, app) in [
        (
            indexed_storage(),
            format!("{CONTAINER}{WALK}").replace("dec tree", ""),
        ),
        (format!("{BOX}{BORROW}"), TRAVERSE.replace("dec t", "")),
    ] {
        let diagnostics = verify(&alloc, "arena", true, &app);
        assert!(diagnostics.is_empty(), "{diagnostics:#?}");
    }
    let app = format!("{CONTAINER}{WALK}")
        .replace("dec tree", "")
        .replace("walk(child)", "walk(tree)");
    expect_error(
        &verify(&indexed_storage(), "arena", true, &app),
        "E_RECURSION_NON_TOTAL",
        "walk",
    );
    let cycle = "struct Item { k:i64 }
        fn first(view x: Item) { second(x); }
        fn second(view x: Item) { first(x); }";
    for f in ["first", "second"] {
        expect_error(&verify("", "", false, cycle), "E_RECURSION_NON_TOTAL", f);
    }
}

#[test]
fn entry_subterms_must_survive_loop_back_edges() {
    let alloc = format!("{BOX}{BORROW}");
    let app = "enum Option<T> { Some(T), None }
    struct Node { next: Option<std_alloc__Box<Node>> }
    fn walk(inout t: Option<std_alloc__Box<Node>>) dec t eff { mem } {
        match inout t {
            Option::None => {}
            Option::Some(child) => {
                let inout n = edit(child);
                for i in 0..2 { n.next = Option::None; }
                walk(n.next);
            }
        }
    }";
    for invalid in [
        app.to_owned(),
        app.replace(
            "n.next = Option::None; }\n                walk(n.next);",
            "walk(n.next); n.next = Option::None; }",
        ),
    ] {
        expect_error(
            &verify(&alloc, "arena", true, &invalid),
            "E_RECURSION_DEC_FAIL",
            "walk",
        );
    }
}

#[test]
fn borrowed_index_and_iteration_retain_the_same_provenance() {
    let alloc = indexed_storage();
    let collection = CONTAINER.replace(
        "RawBuf<T> }",
        "RawBuf<T>, ghost data: Seq<T> = seq_empty() }",
    );
    let source = format!(
        "{alloc}\n{collection}
        impl<T> Vec<T> {{
            pub fn len(view self) -> i64
                ens ret == self.buf.used && ret >= 0 && ret <= 268435456
            {{ ret vec_len(self); }}
            pub fn at(view self, i: i64) -> view T
                req i >= 0 && i < self.buf.used eff {{ mem }}
            {{ ret vec_at(self, i); }}
            pub fn index(view self, i: i64) -> view T
                req i >= 0 && i < self.buf.used eff {{ mem }}
            {{ ret self.at(i); }}
        }}
        struct Node {{ children: Vec<Node> }}
        fn visit(view n: Node) eff {{ mem }} {{
            for child in n.children {{ visit(child); }}
            let view xs = n.children;
            for i in 0..xs.len() {{ visit(xs[i]); }}
        }}"
    );
    let check = |s: &str| {
        let mut p = Parser::new(tokenize(s).unwrap()).parse_program().unwrap();
        word_surface::resolve_surface(&mut p).unwrap();
        verify_program(&alloc, "arena", true, p)
    };
    let diagnostics = check(&source);
    assert!(diagnostics.is_empty(), "{diagnostics:#?}");
    let renamed = check(&source.replace("Vec", "Forest"));
    assert!(renamed.is_empty(), "{renamed:#?}");
    for invalid in [
        source.replace("visit(child)", "visit(n)"),
        source.replace("visit(xs[i])", "visit(n)"),
    ] {
        expect_error(&check(&invalid), "E_RECURSION_DEC_FAIL", "visit");
    }
}
