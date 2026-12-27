use crate::Verifier;
use word_parse::{lexer::tokenize, parser::Parser};

fn errors(src: &str) -> Vec<crate::Diagnostic> {
    let ast = Parser::new(tokenize(src).unwrap()).parse_program().unwrap();
    let program = word_mono::monomorphize_program(&ast).unwrap();
    Verifier::new(&program).verify_uncached().diagnostics
}

fn proves(src: &str) {
    let errors = errors(src);
    assert!(errors.is_empty(), "{src}\n{errors:#?}");
}

fn rejects(src: &str) {
    assert!(!errors(src).is_empty(), "{src}");
}

#[test]
fn user_stack_uses_real_slots_and_an_immutable_snapshot() {
    let src = include_str!("../../../../examples/stage98_user_stack.word");
    proves(src);
    rejects(&src.replace("slots[self.size] = value;", "slots[self.size] = 0;"));
    rejects(&src.replace("let top = slots[self.size];", "let top = slots[0];"));
    rejects(&src.replace("map_put(first, other, y)", "map_put(first, k, y)"));
}

#[test]
fn sequence_update_swap_and_pop_preserve_the_frame() {
    proves(
        "fn f(a:[i64;3], v:i64) {
        ghost let s: Seq<i64> = seq_view(a, 2);
        ghost let t: Seq<i64> = seq_swap(seq_push(s, v), 0, 2);
        ghost let u: Seq<i64> = seq_pop(seq_set(t, 1, v));
        assert(seq_len(s) == 2 && seq_get(s, 0) == a[0]);
        assert(seq_len(t) == 3 && seq_get(t, 0) == v);
        assert(seq_get(t, 1) == a[1] && seq_get(t, 2) == a[0]);
        assert(seq_len(u) == 2 && seq_get(u, 0) == v && seq_get(u, 1) == v);
        assert(seq_len(seq_empty()) == 0);
    }",
    );
    proves(
        "fn f(view xs:Slice<i64>, i:i64, j:i64) req i >= 0 && i < xs.len && j >= 0 && j < xs.len {
        ghost let s: Seq<i64> = seq_view(xs);
        ghost let t: Seq<i64> = seq_swap(s, i, j);
        assert(seq_get(t, j) == xs[i] && seq_get(t, i) == xs[j]);
        assert(perm(t, s));
    }",
    );
}

#[test]
fn partial_operations_require_domain_evidence() {
    for src in [
        "fn f() { ghost let s: Seq<i64> = seq_pop(seq_empty()); }",
        "fn f() { ghost let s: Seq<i64> = seq_set(seq_empty(), 0, 1); }",
        "fn f() { ghost let s: Seq<i64> = seq_swap(seq_push(seq_empty(), 3), 1, 0); }",
        "fn f(a:[i64;2]) { ghost let s: Seq<i64> = seq_view(a, 3); }",
        "fn f(a:[i64;2]) { ghost let s: Seq<i64> = seq_view(a, -1); }",
        "fn f(a:[i64;2]) { ghost let s: Seq<i64> = seq_view(a, 1); assert(seq_get(s, 1) == a[1]); }",
        "fn f() { ghost let m: Map<i64, i64> = map_empty(); ghost let n: i64 = map_get(m, 0); }",
        "fn f() { ghost let m: Map<i64, i64> = map_put(map_empty(), 1, 2); assert(map_get(map_del(m, 1), 1) == 2); }",
        "fn f(k:i64, j:i64) { ghost let m: Map<i64, i64> = map_put(map_empty(), k, 1); assert(map_has(m, j)); }",
        "fn f(x:i64) { ghost let s: Seq<i64> = seq_push(seq_empty(), x + 1); }",
    ] { rejects(src); }
}

#[test]
fn typed_collections_preserve_booleans() {
    proves(
        "fn f(b:bool) {
        ghost let s: Seq<bool> = seq_push(seq_empty(), b);
        ghost let m: Map<bool,bool> = map_put(map_empty(), b, true);
        assert(seq_get(s, 0) == b);
        assert(map_get(m, b));
        assert(!map_has(map_del(m, b), b));
    }",
    );
}

#[test]
fn ghost_reassignments_are_checked_at_the_point_of_use() {
    let src = "fn f(x:i64) {
        ghost let n: i64 = 0;
        ghost let values: Seq<i64> = seq_empty();
        ghost let table: Map<i64,i64> = map_empty();
        ghost values = seq_push(values, x);
        ghost n = n + 1;
        ghost table = map_put(table, n, seq_get(values, 0));
        assert(seq_len(values) == n && map_get(table, 1) == x);
    }";
    proves(src);
    rejects(&src.replace("n + 1", "n + 2"));
    rejects(&src.replace("seq_push(values, x)", "seq_push(values, 0)"));
}

#[test]
fn unsealed_storage_and_unsupported_assumptions_do_not_grant_facts() {
    rejects(
        "opaque struct Box { n:i64 } model values: Seq<i64> = trusted_model(n)
        fn read(view b: Box) -> i64 ens trusted_model(ret == seq_get(b.values, 0)) { ret 0; }",
    );
    rejects("fn lie() -> bool ens trusted_model(ret) { ret false; }");
    rejects("fn f() { assert(trusted_model(false)); }");
}
