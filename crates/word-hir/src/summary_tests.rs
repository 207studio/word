use crate::{compute_summaries, FnSummary, RoReturn, RoWrite};
use std::collections::{BTreeMap, BTreeSet};
use std::time::{Duration, Instant};
use word_parse::lexer::tokenize;
use word_parse::parser::Parser;

const D: &str = "struct D { p: i64 }\n\
    drop D(self) eff { mem, raw_mem } { mem.free(self.p, 16); }\n\
    fn mk(p: i64) -> D { ret D { p: p }; }\n";

fn summary(src: &str, name: &str) -> FnSummary {
    let program = Parser::new(tokenize(src).unwrap()).parse_program().unwrap();
    compute_summaries(&program)
        .get_for_callee("", name)
        .unwrap()
        .clone()
}

fn frees(src: &str, name: &str) -> Vec<usize> {
    summary(src, name).frees_params.into_iter().collect()
}

fn with_d(body: &str, name: &str) -> Vec<usize> {
    frees(&format!("{D}{body}"), name)
}

fn kill_frees(body: &str) -> Vec<usize> {
    with_d(&format!("fn kill(p: i64) -> i64 eff {{ mem, raw_mem }} {{ {body} }}\n"), "kill")
}

#[test]
fn inferred_call_result_local_is_dropped() {
    assert_eq!(kill_frees("let d = mk(p); ret 0;"), [0]);
}

#[test]
fn discarded_temporaries_are_dropped() {
    assert_eq!(kill_frees("mk(p); ret 0;"), [0]);
    assert_eq!(kill_frees("if 1 > 0 { mk(p); } ret 0;"), [0]);
    assert_eq!(kill_frees("let i = 0; while i < 1 { i = i + 1; mk(p); } ret 0;"), [0]);
}

#[test]
fn inferred_match_if_and_block_tail_values_are_dropped() {
    assert_eq!(kill_frees("let a = match p { 0 => mk(p), _ => mk(p) }; ret 0;"), [0]);
    assert_eq!(
        kill_frees("let c = 1; let d = if c > 0 { let t = mk(p); t } else { mk(0) }; ret 0;"),
        [0]
    );
}

#[test]
fn field_of_inferred_drop_value_is_dropped() {
    assert_eq!(kill_frees("let d = mk(0); d.p = p; ret 0;"), [0]);
    assert_eq!(
        with_d(
            "fn st(inout d: D, p: i64) -> i64 { d.p = p; ret 0; }\n\
             fn kill(p: i64) -> i64 eff { mem, raw_mem } { let d = mk(0); let z = st(d, p); ret 0; }\n",
            "kill"
        ),
        [0]
    );
}

#[test]
fn moved_and_returned_values_are_not_dropped() {
    let none: [usize; 0] = [];
    assert_eq!(with_d("fn keep(p: i64) -> D { let d = mk(p); ret d; }\n", "keep"), none);
    assert_eq!(with_d("fn keep(p: i64) -> D { let d = mk(p); let e = d; ret e; }\n", "keep"), none);
    assert_eq!(
        with_d(
            "struct W { d: D }\nfn keep(p: i64) -> W { let d = mk(p); ret W { d: d }; }\n",
            "keep"
        ),
        none
    );
}

#[test]
fn match_binding_may_shadow_its_scrutinee() {
    let src = "enum O { S(D), N }\n\
         fn get(own x: O) -> D { match x { O::S(x) => ret x, O::N => ret mk(0), } }\n";
    assert_eq!(summary(&format!("{D}{src}"), "get").returns_params, BTreeSet::from([0]));
}

#[test]
fn drop_through_a_generic_owner_is_not_lost() {
    assert_eq!(
        with_d(
            "fn sink<T>(own x: T) -> i64 { ret 0; }\n\
             fn kill(p: i64) -> i64 eff { mem, raw_mem } { let d = mk(p); let z = sink(d); ret 0; }\n",
            "kill"
        ),
        [0]
    );
}

#[test]
fn array_backed_slice_store_keeps_provenance() {
    assert_eq!(
        kill_frees("let a: [i64; 2] = [0, 0]; let s = slice.from_array(a, 0, 2); slice.set(s, 0, p); mem.free(a[0], 16); ret 0;"),
        [0]
    );
    assert_eq!(
        kill_frees("let a: [i64; 2] = [0, 0]; let s = slice.from_array(a, 0, 2); let t = slice.sub(s, 0, 1); slice.set(t, 0, p); mem.free(a[0], 16); ret 0;"),
        [0]
    );
    assert_eq!(
        kill_frees("let a: [i64; 2] = [0, 0]; let s = slice.from_array(a, 0, 2); slice.set(s, 0, p); let q = slice.get(s, 0); mem.free(q, 16); ret 0;"),
        [0]
    );
}

#[test]
fn slice_store_through_callee_and_struct_field_keeps_provenance() {
    let wr = "fn wr(s: Slice<i64>, p: i64) -> i64 eff { mem } { slice.set(s, 0, p); ret 0; }\n";
    assert_eq!(
        frees(
            &format!("{wr}fn kill(p: i64) -> i64 eff {{ mem, raw_mem }} {{ let a: [i64; 2] = [0, 0]; let s = slice.from_array(a, 0, 2); let z = wr(s, p); mem.free(a[0], 16); ret 0; }}\n"),
            "kill"
        ),
        [0]
    );
    assert_eq!(
        frees(
            "struct H { s: Slice<i64> }\n\
             fn kill(p: i64) -> i64 eff { mem, raw_mem } { let a: [i64; 2] = [0, 0]; let h = H { s: slice.from_array(a, 0, 2) }; slice.set(h.s, 0, p); mem.free(a[0], 16); ret 0; }\n",
            "kill"
        ),
        [0]
    );
}

fn regrow(body: &str) -> bool {
    let src = format!(
        "struct B {{ ptr: i64, cap: i64 }}\n\
         fn regrow(inout b: B, c: i64) -> i64 eff {{ mem, raw_mem }} {{ {body} }}\n"
    );
    let s = summary(&src, "regrow");
    assert!(s.frees_params.contains(&0), "{body}");
    s.replaces_params.contains(&0)
}

#[test]
fn replacement_must_follow_the_free_on_every_path() {
    for body in [
        "mem.free(b.ptr, 16); if c > 0 { b.ptr = mem.alloc(16); } ret 0;",
        "mem.free(b.ptr, 16); if c > 0 { ret 0; } b.ptr = mem.alloc(16); ret 0;",
        "b.ptr = mem.alloc(16); mem.free(b.ptr, 16); ret 0;",
        "mem.free(b.ptr, 16); let i = 0; while i < c { i = i + 1; b.ptr = mem.alloc(16); } ret 0;",
        "mem.free(b.ptr, 16); b.ptr = b.ptr; ret 0;",
        "let q = b.ptr; mem.free(q, 16); b.ptr = q; ret 0;",
        "mem.free(b.ptr, 16); b = B { ptr: b.ptr, cap: 0 }; ret 0;",
    ] {
        assert!(!regrow(body), "{body}");
    }
    for body in [
        "mem.free(b.ptr, 16); b.ptr = mem.alloc(16); ret 0;",
        "mem.free(b.ptr, 16); if c > 0 { b.ptr = mem.alloc(16); } else { b.ptr = 0; } ret 0;",
        "let q = b.ptr; b.ptr = mem.alloc(16); mem.free(q, 16); ret 0;",
        "mem.free(b.ptr, 16); b = B { ptr: mem.alloc(16), cap: b.cap }; ret 0;",
    ] {
        assert!(regrow(body), "{body}");
    }
}

#[test]
fn reserve_with_early_returns_before_the_free_replaces() {
    let src = "struct RawBuf<T> { ptr: i64, cap: i64, init: i64 }\n\
         pub fn rawbuf_reserve<T>(inout b: RawBuf<T>, need: i64) eff { mem, raw_mem } {\n\
             if need <= b.cap { ret; }\n\
             let max = 268435456 / mem.size_of::<T>();\n\
             if need > max { rt.trap(); }\n\
             let grown = b.cap * 2;\n\
             if grown < need { grown = need; }\n\
             let fresh = mem.alloc(grown * mem.size_of::<T>());\n\
             if b.init > 0 { mem.move_bytes(fresh, 0, b.ptr, 0, b.init * mem.size_of::<T>()); }\n\
             if b.cap > 0 { mem.free(b.ptr, b.cap * mem.size_of::<T>()); }\n\
             b.ptr = fresh;\n\
             b.cap = grown;\n\
         }\n";
    let s = summary(src, "rawbuf_reserve");
    assert_eq!(s.frees_params, BTreeSet::from([0]));
    assert_eq!(s.replaces_params, BTreeSet::from([0]));
}

#[test]
fn overwriting_a_drop_local_frees_the_old_value() {
    assert_eq!(kill_frees("let d: D = mk(p); d = mk(0); ret 0;"), [0]);
    assert_eq!(with_d("fn kill(p: i64) -> D { let d: D = mk(p); d = mk(0); ret d; }\n", "kill"), [0]);
    let none: [usize; 0] = [];
    assert_eq!(with_d("fn keep(p: i64) -> D { let d: D = mk(0); d = mk(p); ret d; }\n", "keep"), none);
}

#[test]
fn overwriting_an_inout_drop_value_frees_and_replaces() {
    let ow = "fn ow(inout d: D) -> i64 eff { mem, raw_mem } { d = D { p: 0 }; ret 0; }\n";
    let s = summary(&format!("{D}{ow}"), "ow");
    assert_eq!(s.frees_params, BTreeSet::from([0]));
    assert_eq!(s.replaces_params, BTreeSet::from([0]));
    assert_eq!(
        with_d(
            &format!("{ow}fn kill(p: i64) -> D {{ let d: D = mk(p); let z = ow(d); ret d; }}\n"),
            "kill"
        ),
        [0]
    );
}

#[test]
fn overwriting_a_drop_field_frees_the_old_value() {
    assert_eq!(
        with_d(
            "struct W { d: D }\nfn kill(p: i64) -> W { let w = W { d: mk(p) }; w.d = mk(0); ret w; }\n",
            "kill"
        ),
        [0]
    );
}

#[test]
fn shadowed_returned_name_does_not_exempt_the_inner_value() {
    assert_eq!(
        with_d(
            "fn kill2(p: i64) -> D { if p > 0 { let d: D = D { p: p }; } let d: D = D { p: 0 }; ret d; }\n",
            "kill2"
        ),
        [0]
    );
}

#[test]
fn canonical_bytes_cover_every_field() {
    let set = || BTreeSet::from([1usize]);
    let names = || BTreeSet::from(["x".to_string()]);
    let mutations: Vec<fn(&mut FnSummary, BTreeSet<usize>, BTreeSet<String>)> = vec![
        |s, _, _| s.canonical_key = "k".into(),
        |s, _, _| s.ret_ro = RoReturn::Whole,
        |s, _, _| s.param_ro_writes = BTreeMap::from([(0, RoWrite::Whole)]),
        |s, v, _| s.frees_params = v,
        |s, _, n| s.frees_param_fields = BTreeMap::from([(0, Some(n))]),
        |s, v, _| s.explicit_frees = v,
        |s, v, _| s.replaces_params = v,
        |s, v, _| s.param_stores = BTreeMap::from([((0, String::new()), v)]),
        |s, v, _| s.returns_params = v,
        |s, v, _| s.mutates_params = v,
        |s, _, n| s.direct_effects = n,
        |s, _, n| s.transitive_effects = n,
        |s, _, _| s.in_recursive_scc = true,
        |s, _, n| s.scc_members = n,
    ];
    let mut seen = BTreeSet::from([FnSummary::default().canonical_bytes()]);
    for (i, mutate) in mutations.iter().enumerate() {
        let mut s = FnSummary::default();
        mutate(&mut s, set(), names());
        assert!(seen.insert(s.canonical_bytes()), "mutation {i}");
    }
}

fn dag(depth: usize, leaf: &str, member: impl Fn(usize, usize) -> String) -> String {
    let mut src: String = (0..depth).map(|i| member(i, i + 1)).collect();
    src.push_str(leaf);
    src
}

#[test]
fn dag_shaped_types_are_summarised_in_linear_time() {
    let start = Instant::now();
    let structs = |leaf: &str| dag(40, leaf, |i, n| format!("struct S{i} {{ f0: S{n}, f1: S{n} }}\n"));
    for (leaf, slices) in [("struct S40 { }\n", false), ("struct S40 { s: Slice<u8> }\n", true)] {
        let src = format!("{}fn stub(x: S0) -> S0 {{ }}\nfn f(view s: S0) -> S0 {{ ret s; }}\n", structs(leaf));
        let s = summary(&src, "stub");
        assert_eq!(s.ret_ro != RoReturn::None, slices);
        assert_eq!(s.param_ro_writes.contains_key(&0), slices);
        summary(&src, "f");
    }
    let enums = dag(40, "enum E40 { A }\n", |i, n| format!("enum E{i} {{ A(E{n}), B(E{n}) }}\n"));
    summary(&format!("{enums}fn f(e: E0) -> E0 {{ let x = e; ret x; }}\n"), "f");
    let drops = dag(
        23,
        "struct S23 { p: i64 }\ndrop S23(self) eff { mem, raw_mem } { mem.free(self.p, 16); }\n",
        |i, n| format!("struct S{i} {{ f0: S{n}, f1: S{n} }}\n"),
    );
    assert_eq!(frees(&format!("{drops}fn f(own s: S0) -> i64 {{ ret 0; }}\n"), "f"), [0]);
    assert!(start.elapsed() < Duration::from_secs(20), "{:?}", start.elapsed());
}
