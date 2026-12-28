use super::*;
use word_parse::lexer::tokenize;
use word_parse::parser::Parser;

fn parse(src: &str) -> Program {
    let tokens = tokenize(src).expect("tokenize");
    Parser::new(tokens).parse_program().expect("parse")
}

fn diags(program: &Program) -> Vec<Diagnostic> {
    let dir = std::env::temp_dir().join(format!("word_verify_arr_unused_{}", std::process::id()));
    let mut cache = ProofCache::load(&dir.to_string_lossy());
    Verifier::new(program)
        .verify_program(&mut cache, false)
        .diagnostics
}

fn ok(src: &str) {
    let d = diags(&parse(src));
    assert!(d.is_empty(), "expected a proof for:\n{}\ngot {:#?}", src, d);
}

fn rejects(src: &str, code: &str) {
    let d = diags(&parse(src));
    assert!(
        d.iter().any(|x| x.code == code),
        "expected {} for:\n{}\ngot {:?}",
        code,
        src,
        d.iter()
            .map(|x| (x.code, x.message.clone()))
            .collect::<Vec<_>>()
    );
}

fn postfail(src: &str) {
    rejects(src, "E_POSTCOND_FAIL");
}

const IDX2: &str = "req i >= 0 && i < 4 && j >= 0 && j < 4";

#[test]
fn writes_to_separate_scalars_preserve_array_fields() {
    let source = r#"
        struct Node { n: i64, keys: [i64; 2] }
        fn step(inout i: i64) { i = 2; }
        fn keep(view node: Node, inout i: i64)
            req node.keys[0] < node.keys[1]
        {
            step(i);
            assert(node.keys[0] < node.keys[1]);
        }
    "#;
    ok(source);
    ok(&source
        .replace("req node.keys[0] < node.keys[1]", "")
        .replace("fn step", "inv n == 1 || keys[0] < keys[1]\nfn step")
        .replace("assert(node.keys", "assert(node.n == 1 || node.keys"));
    rejects(
        &source
            .replace("view node", "inout node")
            .replace("step(i)", "step(node.keys[0])"),
        "E_ASSERT_FAIL",
    );
    rejects(
        &format!(
            "{source} fn call() {{ let a = Node {{ n: 2, keys: [1, 2] }}; keep(a, a.keys[0]); }}"
        ),
        "E_ALIAS_CONFLICT",
    );
}

#[test]
fn returned_struct_arrays_keep_separate_snapshots() {
    let split = r#"
        struct Node { keys: [i64; 2] }
        struct Split { left: Node, right: Node }
        fn single(x: i64) -> Node ens ret.keys[0] == x {
            ret Node { keys: [x, 0] };
        }
        fn split(x: i64, y: i64) -> Split
            ens ret.left.keys[0] == x && ret.right.keys[0] == y
        {
            ret Split { left: single(x), right: single(y) };
        }
        fn check() -> i64 ens ret == 3 {
            let pair = split(3, 7);
            ret pair.left.keys[0];
        }
    "#;
    ok(split);
    postfail(&split.replace("single(y)", "single(x)"));
    postfail(&split.replace("pair.left", "pair.right"));
    postfail(&split.replace("ret pair.left", "pair.left.keys[0] = 8; ret pair.left"));
}

#[test]
fn array_fields_accept_places_and_array_results() {
    let source = r#"
        struct Node { keys: [i64; 32] }
        fn pack(view a: [i64; 32]) -> Node ens ret.keys[15] == a[15] {
            ret Node { keys: a };
        }
        fn keys(x: i64) -> [i64; 32] ens ret[0] == x {
            let a: [i64; 32] = [x; 32];
            ret a;
        }
        fn make(x: i64) -> Node ens ret.keys[0] == x { ret Node { keys: keys(x) }; }
    "#;
    ok(source);
    postfail(&source.replace("== a[15]", "== a[14]"));
    postfail(&source.replace("keys: keys(x)", "keys: keys(0)"));
}

#[test]
fn literal_and_constant_writes_prove_reads() {
    ok("fn f() -> i64 ens ret == 7 { let a: [i64; 4] = [0, 0, 0, 0]; a[2] = 7; ret a[2] }");
    ok("fn f() -> i64 ens ret == 3 { let a: [i64; 4] = [0, 3, 0, 0]; ret a[1] }");
    ok("fn f() -> i64 ens ret == 7 { let a: [i64; 4] = [0; 4]; a[2] = 7; a[3] = 9; ret a[2] }");
}

#[test]
fn constant_reads_do_not_borrow_other_elements_or_old_values() {
    postfail("fn f() -> i64 ens ret == 7 { let a: [i64; 4] = [0, 0, 0, 0]; a[2] = 7; ret a[3] }");
    postfail("fn f() -> i64 ens ret == 7 { let a: [i64; 4] = [0, 0, 0, 0]; a[2] = 7; a[2] = 8; ret a[2] }");
    postfail("fn f() -> i64 ens ret == 3 { let a: [i64; 4] = [0, 3, 0, 0]; ret a[2] }");
    postfail("fn f(x: i64) -> i64 ens ret == 0 { let a: [i64; 2] = [x, 0]; ret a[0] }");
}

#[test]
fn inout_array_contract_is_proved_and_learned_by_the_caller() {
    ok("fn set_first(inout a: [i64; 4]) ens a[0] == 1 { a[0] = 1; }");
    ok(
        "fn set_first(inout a: [i64; 4]) ens a[0] == 1 { a[0] = 1; } \
        fn g() -> i64 ens ret == 1 { let a: [i64; 4] = [0, 0, 0, 0]; set_first(a); ret a[0] }",
    );
    rejects(
        "fn bad(inout a: [i64; 4]) ens a[0] == 1 { a[1] = 1; }",
        "E_POSTCOND_FAIL",
    );
}

#[test]
fn contracts_over_by_value_array_parameters() {
    ok("fn f(a: [i64; 4]) -> i64 req a[0] == 1 ens ret == 1 { ret a[0] }");
    ok("fn f(a: [i64; 4]) -> i64 ens ret == a[1] { ret a[1] }");
    ok("fn need(a: [i64; 4]) req a[0] == 1 {} fn g() { let a: [i64; 4] = [1, 0, 0, 0]; need(a) }");
    ok("fn need(a: [i64; 2]) req a[1] == 5 {} fn g() { need([4, 5]) }");
    rejects(
        "fn need(a: [i64; 4]) req a[0] == 1 {} fn g() { let a: [i64; 4] = [2, 0, 0, 0]; need(a) }",
        "E_PRECOND_FAIL",
    );
    postfail("fn f(a: [i64; 4]) -> i64 ens ret == a[1] { ret a[2] }");
}

#[test]
fn contract_indices_outside_the_model_stay_undecidable() {
    rejects(
        "fn f(a: [i64; 4]) req a[4] == 1 {}",
        "E_CONTRACT_UNDECIDABLE",
    );
    ok("fn f(a: [i64; 4], i: i64) req i >= 0 && i < 4 && a[i] == 1 {}");
    rejects(
        "fn f(a: [i64; 4], i: i64) req i >= 0 && i <= 4 && a[i] == 1 {}",
        "E_CONTRACT_UNDECIDABLE",
    );
    ok("fn f(a: [i64; 65]) req a[0] == 1 {}");
    rejects(
        "fn f(a: [i64; 65]) req a[65] == 1 {}",
        "E_CONTRACT_UNDECIDABLE",
    );
}

#[test]
fn a_callee_parameter_name_never_reads_the_callers_array() {
    rejects(
        "fn need(a: [i64; 2]) req a[0] == 1 {} \
         fn g(b: [f64; 2]) { let a: [i64; 2] = [1, 0]; need(b) }",
        "E_CONTRACT_UNDECIDABLE",
    );
    rejects(
        "fn need(a: [i64; 2]) req a[0] == 1 {} \
         fn g(b: [i64; 2]) { let a: [i64; 2] = [1, 0]; need(b) }",
        "E_PRECOND_FAIL",
    );
}

#[test]
fn symbolic_store_is_read_back_at_the_same_index() {
    ok("fn f(i: i64) -> i64 req i >= 0 && i < 4 ens ret == 9 { let a: [i64; 4] = [5, 5, 5, 5]; a[i] = 9; ret a[i] }");
    let long = "fn f(i: i64) -> i64 req i >= 0 && i < 64 ens ret == 9 { let a: [i64; 64] = [5; 64]; a[i] = 9; ret a[i] }";
    ok(long);
    postfail(&long.replace("ret a[i] }", "ret a[0] }"));
}

#[test]
fn symbolic_and_constant_indices_that_differ_keep_old_values() {
    ok(&format!(
        "fn f(i: i64, j: i64) -> i64 {IDX2} && i != j ens ret == 5 {{ let a: [i64; 4] = [5, 5, 5, 5]; a[i] = 9; ret a[j] }}"
    ));
    ok("fn f(i: i64) -> i64 req i >= 1 && i < 4 ens ret == 5 { let a: [i64; 4] = [5, 5, 5, 5]; a[i] = 9; ret a[0] }");
    ok("fn f(j: i64) -> i64 req j >= 1 && j < 4 ens ret == 5 { let a: [i64; 4] = [5, 5, 5, 5]; a[0] = 9; ret a[j] }");
}

#[test]
fn may_aliasing_symbolic_store_proves_neither_value() {
    for want in ["5", "9"] {
        postfail(&format!(
            "fn f(i: i64, j: i64) -> i64 {IDX2} ens ret == {want} {{ let a: [i64; 4] = [5, 5, 5, 5]; a[i] = 9; ret a[j] }}"
        ));
    }
    postfail("fn f(i: i64) -> i64 req i >= 0 && i < 4 ens ret == 5 { let a: [i64; 4] = [5, 5, 5, 5]; a[i] = 9; ret a[0] }");
    postfail("fn f(j: i64) -> i64 req j >= 0 && j < 4 ens ret == 5 { let a: [i64; 4] = [5, 5, 5, 5]; a[0] = 9; ret a[j] }");
}

#[test]
fn symbolic_record_dies_with_a_possibly_aliasing_write() {
    postfail(&format!(
        "fn f(i: i64, j: i64) -> i64 {IDX2} ens ret == 9 {{ let a: [i64; 4] = [0; 4]; a[i] = 9; a[j] = 1; ret a[i] }}"
    ));
    ok(&format!(
        "fn f(i: i64, j: i64) -> i64 {IDX2} && i != j ens ret == 9 {{ let a: [i64; 4] = [0; 4]; a[i] = 9; a[j] = 1; ret a[i] }}"
    ));
    postfail("fn f(i: i64) -> i64 req i >= 0 && i < 4 ens ret == 9 { let a: [i64; 4] = [0; 4]; a[i] = 9; a[1] = 2; ret a[i] }");
    ok("fn f(i: i64) -> i64 req i >= 2 && i < 4 ens ret == 9 { let a: [i64; 4] = [0; 4]; a[i] = 9; a[1] = 2; ret a[i] }");
}

#[test]
fn symbolic_record_dies_when_the_index_variable_changes() {
    postfail("fn f() -> i64 ens ret == 9 { let a: [i64; 4] = [0; 4]; let i: i64 = 0; a[i] = 9; i = i + 1; ret a[i] }");
    postfail("fn f(k: i64) -> i64 req k >= 0 && k < 3 ens ret == 9 { let a: [i64; 4] = [0; 4]; let i: i64 = k; a[i] = 9; i = i + 1; ret a[i] }");
}

#[test]
fn loop_invariant_over_an_untouched_element_survives() {
    ok("fn f(n: i64) -> i64 req n >= 0 ens ret == 1 { let a: [i64; 4] = [1, 0, 0, 0]; let i: i64 = 0; \
        while i < n inv i >= 0 && a[0] == 1 dec n - i { a[1] = i; i = i + 1; } ret a[0] }");
}

#[test]
fn loop_writes_lose_facts_the_invariant_does_not_restate() {
    postfail("fn f(n: i64) -> i64 req n >= 0 ens ret == 1 { let a: [i64; 4] = [1, 0, 0, 0]; let i: i64 = 0; \
        while i < n inv i >= 0 dec n - i { a[0] = i; i = i + 1; } ret a[0] }");
    postfail("fn f(n: i64) -> i64 req n >= 0 ens ret == 1 { let a: [i64; 4] = [1, 0, 0, 0]; let i: i64 = 0; \
        while i < n && i < 4 inv i >= 0 dec n - i { a[i] = 0; i = i + 1; } ret a[0] }");
    rejects(
        "fn f(n: i64) -> i64 req n >= 0 ens ret == 1 { let a: [i64; 4] = [1, 0, 0, 0]; let i: i64 = 0; \
         while i < n inv i >= 0 && a[0] == 1 dec n - i { a[0] = i; i = i + 1; } ret a[0] }",
        "E_LOOP_INV_PRESERVE",
    );
}

#[test]
fn loop_that_never_writes_the_array_keeps_its_facts() {
    ok("fn f(n: i64) -> i64 req n >= 0 ens ret == 3 { let a: [i64; 4] = [0, 3, 0, 0]; let i: i64 = 0; \
        while i < n inv i >= 0 dec n - i { i = i + a[0] + 1; } ret a[1] }");
}

#[test]
fn writes_nested_inside_loop_statements_are_havocked() {
    for body in [
        "if i == 0 { a[0] = 2; }",
        "match i { 0 => { a[0] = 2; }, _ => {} }",
        "let x: i64 = match i { 0 => { a[0] = 2; 1 }, _ => { 0 } };",
        "set_two(a);",
        "let x: i64 = two_after(a);",
    ] {
        postfail(&format!(
            "fn set_two(inout a: [i64; 2]) {{ a[0] = 2; }} fn two_after(inout a: [i64; 2]) -> i64 {{ a[0] = 2; ret 0 }} \
             fn f(n: i64) -> i64 req n >= 0 ens ret == 1 {{ let a: [i64; 2] = [1, 0]; let i: i64 = 0; \
             while i < n inv i >= 0 dec n - i {{ {body} i = i + 1; }} ret a[0] }}"
        ));
    }
}

#[test]
fn whole_array_copy_and_assignment_carry_elements() {
    ok("fn f() -> i64 ens ret == 2 { let a: [i64; 2] = [1, 2]; let b: [i64; 2] = a; ret b[1] }");
    ok("fn f() -> i64 ens ret == 2 { let a: [i64; 2] = [1, 2]; let b: [i64; 2] = a; a[1] = 3; ret b[1] }");
    ok("fn f() -> i64 ens ret == 4 { let a: [i64; 2] = [1, 2]; let b: [i64; 2] = [3, 4]; a = b; b[1] = 0; ret a[1] }");
    ok("fn f() -> i64 ens ret == 6 { let a: [i64; 2] = [1, 2]; a = [6; 2]; ret a[1] }");
    postfail("fn f() -> i64 ens ret == 2 { let a: [i64; 2] = [1, 2]; let b: [i64; 2] = [3, 4]; a = b; ret a[1] }");
    postfail(
        "fn mk() -> [i64; 2] { ret [8, 8] } \
         fn f() -> i64 ens ret == 2 { let a: [i64; 2] = [1, 2]; a = mk(); ret a[1] }",
    );
}

#[test]
fn branches_merge_element_values() {
    ok("fn f(c: bool) -> i64 ens ret == 7 { let a: [i64; 2] = [0, 0]; if c { a[0] = 7; } else { a[0] = 7; } ret a[0] }");
    ok("fn f(c: bool) -> i64 ens ret >= 7 { let a: [i64; 2] = [0, 0]; if c { a[0] = 7; } else { a[0] = 8; } ret a[0] }");
    ok("fn f(c: bool) -> i64 ens ret == 0 || ret == 7 { let a: [i64; 2] = [0, 0]; if c { a[0] = 7; } ret a[0] }");
    postfail("fn f(c: bool) -> i64 ens ret == 7 { let a: [i64; 2] = [0, 0]; if c { a[0] = 7; } ret a[0] }");
    postfail("fn f(c: bool) -> i64 ens ret == 7 { let a: [i64; 2] = [0, 0]; if c { a[0] = 7; } else { a[0] = 8; } ret a[0] }");
}

#[test]
fn early_return_match_arms_and_nested_blocks() {
    ok("fn f(c: bool) -> i64 ens ret >= 1 { let a: [i64; 2] = [1, 0]; if c { a[0] = 2; ret a[0] } ret a[0] }");
    postfail("fn f(c: bool) -> i64 ens ret == 2 { let a: [i64; 2] = [1, 0]; if c { a[0] = 2; ret a[0] } ret a[0] }");
    ok("fn f(x: i64) -> i64 ens ret >= 1 { let a: [i64; 2] = [0, 0]; match x { 0 => { a[0] = 1; }, _ => { a[0] = 2; } } ret a[0] }");
    postfail("fn f(x: i64) -> i64 ens ret == 1 { let a: [i64; 2] = [0, 0]; match x { 0 => { a[0] = 1; }, _ => {} } ret a[0] }");
    postfail("fn f(c: bool, d: bool) -> i64 ens ret == 0 { let a: [i64; 2] = [0, 0]; if c { if d { a[0] = 1; } } ret a[0] }");
}

#[test]
fn shadowed_and_sibling_arrays_do_not_share_elements() {
    ok("fn f(c: bool) -> i64 ens ret == 1 { let a: [i64; 2] = [1, 0]; if c { let a: [i64; 2] = [2, 0]; a[0] = 3; } ret a[0] }");
    postfail("fn f(c: bool) -> i64 ens ret == 3 { let a: [i64; 2] = [1, 0]; if c { let a: [i64; 2] = [3, 0]; } ret a[0] }");
    postfail(
        "fn mk() -> [i64; 2] { ret [8, 8] } \
         fn f(c: bool) -> i64 ens ret == 5 { if c { let v: [i64; 2] = [5, 5]; } let v: [i64; 2] = mk(); ret v[0] }",
    );
    postfail(
        "struct P { x: i64 } fn f(c: bool) -> i64 ens ret == 5 { if c { let v: [i64; 2] = [5, 5]; } \
         let v: P = P { x: 1 }; ret v.x }",
    );
}

#[test]
fn call_with_inout_array_forgets_every_element() {
    let clobber = "fn clobber(inout a: [i64; 4]) { a[0] = 9; }";
    for at in [0, 1] {
        postfail(&format!(
            "{clobber} fn g() -> i64 ens ret == 1 {{ let a: [i64; 4] = [1, 1, 1, 1]; clobber(a); ret a[{at}] }}"
        ));
    }
}

#[test]
fn callee_ens_gives_exactly_what_it_states() {
    let set = "fn set_first(inout a: [i64; 4]) ens a[0] == 1 { a[0] = 1; }";
    ok(&format!(
        "{set} fn g() -> i64 ens ret == 1 {{ let a: [i64; 4] = [0; 4]; set_first(a); ret a[0] }}"
    ));
    postfail(&format!(
        "{set} fn g() -> i64 ens ret == 0 {{ let a: [i64; 4] = [0; 4]; set_first(a); ret a[1] }}"
    ));
}

#[test]
fn by_value_array_writes_preserve_the_caller() {
    let mutate = "fn mutate(a: [i64; 2]) { a[0] = 9; }";
    ok(&format!(
        "{mutate} fn g() -> i64 ens ret == 1 {{ let a: [i64; 2] = [1, 2]; mutate(a); ret a[0] }}"
    ));
    ok(&format!(
        "{mutate} fn mid(b: [i64; 2]) {{ mutate(b) }} fn g() -> i64 ens ret == 1 {{ let a: [i64; 2] = [1, 2]; mid(a); ret a[0] }}"
    ));
    ok(
        "fn mutate(a: [i64; 2]) { a = [7, 7]; } fn g() -> i64 ens ret == 1 { let a: [i64; 2] = [1, 2]; mutate(a); ret a[0] }",
    );
    ok(
        "fn read(a: [i64; 2]) -> i64 { let b: [i64; 2] = a; b[0] = 9; ret b[0] } \
        fn g() -> i64 ens ret == 1 { let a: [i64; 2] = [1, 2]; let x: i64 = read(a); ret a[0] }",
    );
}

#[test]
fn callee_facts_about_its_written_parameter_do_not_leak() {
    postfail("fn bump(a: [i64; 2]) ens a[0] == 1 { a[0] = 5; }");
    let keep = "fn keep(a: [i64; 2]) req a[0] == 1 ens a[0] == 1 { a[0] = 5; }";
    ok(keep);
    let caller = format!(
        "{keep} fn g() -> i64 ens ret == 1 {{ let a: [i64; 2] = [1, 2]; keep(a); ret a[0] }}"
    );
    ok(&caller);
    postfail(&caller.replace("ret == 1", "ret == 5"));
}

#[test]
fn aggregate_copies_keep_entry_contracts_when_written_and_forwarded() {
    let src = "struct Point { x: i64 }
        fn set(inout p: Point) ens p.x == 66 { p.x = 66; }
        fn touch(a: [i64; 4], p: Point) -> i64
            req a[0] == 11 && p.x == 31
            ens a[0] == 11 && p.x == 31 && ret == 165
        { a[0] = 99; set(p); ret a[0] + p.x }
        fn g() -> i64 ens ret == 42 {
            let a: [i64; 4] = [11; 4]; let p = Point { x: 31 };
            let r = touch(a, p); ret a[0] + p.x
        }";
    ok(src);
    postfail(&src.replace("ens a[0] == 11", "ens a[0] == 99"));
    postfail(&src.replace("p.x == 31 && ret", "p.x == 66 && ret"));
    postfail(&src.replace("ret == 42", "ret == 165"));
    let pair = "struct Point { x: i64 }
        fn pair(p: Point, q: Point) -> i64 ens ret == q.x { p.x = 9; ret q.x }
        fn g() -> i64 ens ret == 1 { let p = Point { x: 1 }; ret pair(p, p) }";
    ok(pair);
    ok(&pair.replace("pair(p: Point, q:", "pair(inout p: Point, q:"));
    rejects(
        &pair.replace("pair(p: Point, q:", "pair(inout p: Point, view q:"),
        "E_ALIAS_CONFLICT",
    );
}

#[test]
fn aliased_array_arguments_are_independent_copies() {
    ok("fn pair(inout x: [i64; 4], y: [i64; 4]) -> i64 ens x[0] == 9 && ret == y[0] { x[0] = 9; ret y[0] }
        fn g() -> i64 ens ret == 10 { let a: [i64; 4] = [1; 4]; let r = pair(a, a); ret r + a[0] }");
    let pair = "fn pair(x: [i64; 2], y: [i64; 2]) -> i64 ens ret == y[0] { x[0] = 9; ret y[0] }";
    ok(&format!(
        "{pair} fn g() {{ let a: [i64; 2] = [1, 2]; let r: i64 = pair(a, a); }}"
    ));
    ok(&format!("{pair} fn g() {{ let a: [i64; 2] = [1, 2]; let b: [i64; 2] = a; let r: i64 = pair(a, b); }}"));
    ok(
        "fn pair(x: [i64; 2], y: [i64; 2]) -> i64 ens ret == y[0] { ret y[0] + 0 * x[0] } \
        fn g() { let a: [i64; 2] = [1, 2]; let r: i64 = pair(a, a); }",
    );
    ok(
        "struct S { v: [i64; 2] } fn w(x: [i64; 2], s: S) { x[0] = 9; } \
         fn g() { let s: S = S { v: [1, 2] }; w(s.v, s) }",
    );
}

#[test]
fn array_copies_are_independent_of_incoming_slice_storage() {
    let through =
        "fn through(a: [i64; 2], p: Slice<i64>) -> i64 eff { mem } req p.len > 0 ens ret == 1 \
                   { let z: [i64; 2] = a; a[0] = 1; slice.store_i64(p, 0, 9); ret a[0] }";
    ok(through);
    let via_copy = "fn through(a: [i64; 2], p: Slice<i64>) -> i64 eff { mem } req a[0] == 1 && p.len > 0 ens ret == 1 \
                    { let q: Slice<i64> = p; slice.store_i64(q, 0, 9); ret a[0] }";
    ok(via_copy);
    rejects(
        &via_copy.replace("through(a:", "through(inout a:"),
        "E_CONTRACT_UNDECIDABLE",
    );
    ok("fn read(a: [i64; 2], p: Slice<i64>) -> i64 req a[0] == 1 && p.len > 0 ens ret == 1 { let x: i64 = p[0]; ret a[0] }");
}

#[test]
fn a_slice_of_the_array_ends_tracking() {
    let src = "fn f() -> i64 eff { mem } ens ret == 1 { let a: [u8; 4] = [1, 1, 1, 1]; \
               let s: Slice<u8> = slice.from_array(a, 0, 4); slice.store_u8(s, 0, 9); ret a[0] }";
    postfail(src);
    postfail(
        "fn f() -> i64 eff { mem } ens ret == 1 { let a: [u8; 4] = [1, 1, 1, 1]; \
         let s: Slice<u8> = slice.from_array(a, 0, 4); s[0] = 9; ret a[0] }",
    );
    postfail(
        "fn poke(s: Slice<u8>) eff { mem } req s.len > 0 { s[0] = 9; } \
         fn f() -> i64 eff { mem } ens ret == 1 { let a: [u8; 4] = [1, 1, 1, 1]; \
         let s: Slice<u8> = slice.from_array(a, 0, 4); poke(s); ret a[0] }",
    );
}

#[test]
fn projections_of_the_array_end_tracking() {
    postfail(
        "fn keep(a: [i64; 2]) -> view [i64; 2] { ret a } \
         fn f() -> i64 ens ret == 1 { let a: [i64; 2] = [1, 2]; let k: [i64; 2] = keep(a); ret a[0] }",
    );
}

#[test]
fn inout_element_arguments_forget_the_array() {
    let bump = "fn bump(inout x: i64) { x = 9; }";
    postfail(&format!(
        "{bump} fn f() -> i64 ens ret == 1 {{ let a: [i64; 2] = [1, 2]; bump(a[0]); ret a[0] }}"
    ));
    postfail(&format!(
        "{bump} fn f(n: i64) -> i64 req n >= 0 ens ret == 1 {{ let a: [i64; 2] = [1, 2]; let i: i64 = 0; \
         while i < n inv i >= 0 dec n - i {{ bump(a[0]); i = i + 1; }} ret a[0] }}"
    ));
}

#[test]
fn short_circuit_calls_forget_the_array() {
    postfail(
        "fn set(inout a: [i64; 2]) -> bool { a[0] = 9; ret true } \
         fn f(c: bool) -> i64 ens ret == 1 { let a: [i64; 2] = [1, 2]; let d: bool = c && set(a); ret a[0] }",
    );
}

#[test]
fn element_ranges_come_from_the_element_type() {
    ok("fn f(a: [u8; 4]) -> i64 ens ret >= 0 && ret <= 255 { ret a[0] as i64 }");
    ok("fn f(a: [u8; 4], i: i64) -> i64 req i >= 0 && i < 4 ens ret >= 0 && ret <= 255 { ret a[i] as i64 }");
    postfail("fn f(a: [u8; 4]) -> i64 ens ret <= 254 { ret a[0] as i64 }");
    postfail("fn f(a: [i64; 4]) -> i64 ens ret >= 0 { ret a[0] }");
    ok(
        "fn set(inout a: [u8; 2]) { a[0] = 200; } fn f() -> i64 ens ret >= 0 && ret <= 255 \
        { let a: [u8; 2] = [1, 2]; set(a); ret a[0] as i64 }",
    );
}

#[test]
fn bool_arrays_keep_the_bool_encoding() {
    ok("fn f() -> bool ens ret { let a: [bool; 2] = [false, false]; a[1] = true; ret a[1] }");
    ok("fn need(a: [bool; 2]) req a[0] && !a[1] {} fn g() { need([true, false]) }");
    rejects(
        "fn need(a: [bool; 2]) req a[0] {} fn g() { let a: [bool; 2] = [false, true]; need(a) }",
        "E_PRECOND_FAIL",
    );
    postfail(
        "fn f(c: bool) -> bool ens ret { let a: [bool; 2] = [true, true]; a[0] = c; ret a[0] }",
    );
}

#[test]
fn narrow_index_types_and_out_of_bounds_writes() {
    ok("fn f(i: u8) -> i64 req i < 4 ens ret == 9 { let a: [i64; 4] = [0; 4]; a[i] = 9; ret a[i] }");
    rejects(
        "fn f() { let a: [i64; 4] = [0; 4]; a[4] = 1; }",
        "E_BOUNDS_UNPROVEN",
    );
    rejects(
        "fn f() -> i64 { let a: [i64; 4] = [0; 4]; ret a[4] }",
        "E_BOUNDS_UNPROVEN",
    );
}

#[test]
fn repetitions_preserve_values_across_lengths() {
    ok("fn f() -> i64 ens ret == 5 { let a: [i64; 65] = [5; 65]; ret a[0] }");
    postfail("fn f() -> i64 ens ret == 6 { let a: [i64; 65] = [5; 65]; ret a[0] }");
    ok("fn f() -> i64 ens ret == 5 { let a: [i64; 64] = [5; 64]; ret a[63] }");
}

fn surfaced(src: &str) -> Vec<Diagnostic> {
    let mut program = parse(src);
    word_surface::resolve_surface(&mut program).expect("surface");
    diags(&program)
}

#[test]
fn interface_dispatch_preserves_array_copies() {
    let src = "iface Poke { fn poke(view self, a: [i64; 2]); } \
               impl Poke for i64 { fn poke(view self, a: [i64; 2]) { a[0] = 9; } } \
               fn use_it<T: Poke>(x: T) -> i64 ens ret == 1 { let a: [i64; 2] = [1, 2]; x.poke(a); ret a[0] }";
    assert!(surfaced(src).is_empty());
}

#[test]
fn a_view_can_alias_a_copy_but_not_an_inout_array() {
    let src = "fn w(view x: [i64; 2], y: [i64; 2]) ens x[0] == x[0] { y[0] = 9; }
         fn g() { let a: [i64; 2] = [1, 2]; w(a, a) }";
    ok(src);
    rejects(&src.replace(", y:", ", inout y:"), "E_ALIAS_CONFLICT");
}

#[test]
fn nested_array_rows_passed_twice_are_copied() {
    ok("fn w(x: [i64; 2], y: [i64; 2]) { x[0] = 9; }
         fn g() { let m: [[i64; 2]; 2] = [[1, 2], [3, 4]]; w(m[0], m[0]) }");
}

#[test]
fn reassigning_an_array_inside_a_loop_forgets_it() {
    postfail(
        "fn f(n: i64) -> i64 req n >= 0 ens ret == 1 { let a: [i64; 2] = [1, 0]; let b: [i64; 2] = [2, 0]; \
         let i: i64 = 0; while i < n inv i >= 0 dec n - i { a = b; i = i + 1; } ret a[0] }",
    );
}

#[test]
fn element_conditions_guard_later_obligations() {
    ok("fn need(x: i64) req x == 1 {} fn f(a: [i64; 2]) { if a[1] == 1 { need(a[1]) } }");
    rejects(
        "fn need(x: i64) req x == 1 {} fn f(a: [i64; 2]) { if a[1] == 1 { need(a[0]) } }",
        "E_PRECOND_FAIL",
    );
}

#[test]
fn const_sized_arrays_and_element_termination_measures() {
    ok("const N: i64 = 3; fn f() -> i64 ens ret == 4 { let a: [i64; N] = [4; N]; ret a[N - 1] }");
    ok("fn f(inout a: [i64; 1]) req a[0] >= 0 ens a[0] == 0 { while a[0] > 0 inv a[0] >= 0 dec a[0] { a[0] = a[0] - 1; } }");
    rejects(
        "fn f(inout a: [i64; 1]) req a[0] >= 0 { while a[0] > 0 inv a[0] >= 0 dec a[0] { a[0] = a[0]; } }",
        "E_LOOP_NO_PROGRESS",
    );
}

#[test]
fn indexed_entry_values_distinguish_writes_from_unchanged_cells() {
    ok("fn f(inout a: [i64; 2]) ens a[0] == old(a[0]) { a[1] = 9; }");
    postfail("fn f(inout a: [i64; 2]) ens a[0] == old(a[0]) { a[0] = 9; }");
    rejects(
        "fn f() -> [i64; 2] ens ret[0] == 1 { ret [1, 0] }",
        "E_POSTCOND_UNPROVEN",
    );
}

#[test]
fn a_local_named_v_does_not_stand_in_for_the_result() {
    let d = diags(&parse(
        "fn f() -> [i64; 2] ens v[0] == 1 { let v: [i64; 2] = [1, 0]; ret [0, 0] }",
    ));
    assert!(d.iter().any(|x| x.code == "E_POSTCOND_UNPROVEN"), "{d:?}");
}

#[test]
fn a_struct_holding_a_slice_cannot_alias_an_array_copy() {
    ok(
        "struct H { s: Slice<i64> } fn g(x: [i64; 2], h: H) -> i64 eff { mem } req h.s.len > 0 ens ret == 1 \
         { let z: [i64; 2] = x; x[0] = 1; let d: Slice<i64> = h.s; d[0] = 9; ret x[0] }",
    );
}

#[test]
fn arrays_stored_in_structs_keep_their_elements() {
    for body in ["ret s.v[0]", "let c: [i64; 2] = s.v; ret c[0]"] {
        let source = format!("struct S {{ v: [i64; 2] }} fn f() -> i64 ens ret == 1 {{ let s: S = S {{ v: [1, 2] }}; {body} }}");
        ok(&source);
        postfail(&source.replace("ret == 1", "ret == 2"));
    }
}

#[test]
fn thread_arguments_and_match_bindings_are_not_tracked() {
    postfail(
        "fn work(own a: [i64; 2]) -> i64 { ret 0 } \
         fn f() -> i64 eff { thread } ens ret == 1 { let a: [i64; 2] = [1, 2]; let t = thread.spawn(work, a); \
         let x: i64 = thread.join(t); ret a[0] }",
    );
    postfail(
        "enum E { V([i64; 2]), N } fn mk() -> E { ret E::V([8, 8]) } \
         fn f(c: bool) -> i64 ens ret == 5 { if c { let p: [i64; 2] = [5, 5]; } \
         match mk() { E::V(p) => { ret p[0] }, E::N => { ret 5 } } }",
    );
}
