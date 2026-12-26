use crate::Verifier;
use word_hash::ProofCache;
use word_parse::lexer::tokenize;
use word_parse::parser::Parser;

fn verify_src(src: &str) -> Vec<crate::Diagnostic> {
    let tokens = tokenize(src).expect("tokenize");
    let prog = Parser::new(tokens)
        .parse_program()
        .unwrap_or_else(|e| panic!("parse failed: {e}\n{src}"));
    let mono = word_mono::monomorphize_program(&prog)
        .unwrap_or_else(|e| panic!("mono/surface failed: {e}\n{src}"));
    let dir = std::env::temp_dir().join(format!("word_v11_verify_{}", std::process::id()));
    let mut cache = ProofCache::load(&dir.to_string_lossy());
    Verifier::new(&mono)
        .verify_program(&mut cache, false)
        .diagnostics
}

fn assert_ok(src: &str) {
    let diags = verify_src(src);
    assert!(
        diags.is_empty(),
        "expected proof OK, got:\n{diags:#?}\nsource:\n{src}"
    );
}

fn assert_rejects(src: &str, code: &str) {
    let diags = verify_src(src);
    assert!(
        diags.iter().any(|d| d.code == code),
        "expected {code}, got:\n{diags:#?}\nsource:\n{src}"
    );
}

const M: &str = "enum M { A(i64), B, C(bool) }\n";

fn m(body: &str) -> String {
    format!("{M}{body}")
}

#[test]
fn payload_enum_equality_compares_tag_and_payload() {
    assert_ok(&m(
        "fn f() -> M ens ret == M::A(7) ens ret != M::A(5) ens ret != M::B { ret M::A(7); }",
    ));
    assert_rejects(
        &m("fn f() -> M ens ret == M::A(5) { ret M::A(7); }"),
        "E_POSTCOND_FAIL",
    );
    assert_rejects(
        &m("fn f() -> M ens ret != M::A(7) { ret M::A(7); }"),
        "E_POSTCOND_FAIL",
    );
    assert_rejects(
        &m("fn f(x: M) -> i64 req x != M::B ens x == M::A(0) { ret 0; }"),
        "E_POSTCOND_FAIL",
    );
    assert_ok(&m("fn f() -> M ens ret == M::C(true) { ret M::C(true); }"));
    assert_rejects(
        &m("fn f() -> M ens ret == M::C(false) { ret M::C(true); }"),
        "E_POSTCOND_FAIL",
    );
}

#[test]
fn payload_survives_copies_branches_calls_and_match_bindings() {
    assert_ok(&m("fn f(c: bool) -> M ens ret == M::A(1) || ret == M::A(2) { let x = M::A(1); if c { x = M::A(2); } let y = x; ret y; }"));
    assert_rejects(&m("fn f(c: bool) -> M ens ret == M::A(1) { let x = M::A(1); if c { x = M::A(2); } ret x; }"), "E_POSTCOND_FAIL");
    assert_ok(&m("fn g() -> M ens ret == M::A(3) { ret M::A(3); }
        fn f() -> i64 ens ret == 3 { match g() { M::A(v) => { ret v; } M::B => { ret 0; } M::C(b) => { ret 0; } } }"));
    assert_ok(&m("fn g() -> M ens ret == M::A(3) { ret M::A(3); }
        fn f() -> M ens ret == M::A(3) { match g() { M::A(v) => { ret M::A(v); } M::B => { ret M::B; } M::C(b) => { ret M::B; } } }"));
    assert_ok(&m("fn f(x: M) -> i64 ens ret == 4 || ret == 0 { if x == M::A(4) { match x { M::A(v) => { ret v; } M::B => { ret 4; } M::C(b) => { ret 4; } } } ret 0; }"));
}

#[test]
fn generic_payload_enum_is_comparable_against_a_constructor() {
    assert_ok("enum Opt<T> { Some(T), None }
        fn f(o: Opt<i64>) -> i64 ens ret == 0 || o == Opt::Some(5) { if o == Opt::Some(5) { ret 1; } ret 0; }");
    assert_ok(
        "enum Opt<T> { Some(T), None }
        fn f() -> Opt<i64> ens ret == Opt::Some(2) ens ret != Opt::None { ret Opt::Some(2); }",
    );
}

#[test]
fn payload_enum_comparisons_outside_the_rule_are_rejected() {
    for body in [
        "fn f(x: M, y: M) -> bool { ret x == y; }",
        "fn f(x: M, y: M) -> i64 ens x == y { ret 0; }",
        "fn f(x: M, y: M) -> i64 req x != y { ret 0; }",
        "fn f(x: M) -> bool { ret x < M::B; }",
        "fn f(x: M) -> i64 ens x >= M::B { ret 0; }",
    ] {
        assert_rejects(&m(body), "E_TYPE_MISMATCH");
    }
    let s = "struct P { a: i64 }\nenum W { S(P), N }\n";
    assert_rejects(
        &format!("{s}fn f(x: W) -> bool {{ let p = P {{ a: 1 }}; ret x == W::S(p); }}"),
        "E_TYPE_MISMATCH",
    );
    assert_ok(&format!("{s}fn f(x: W) -> bool {{ ret x == W::N; }}"));
}

#[test]
fn inclusive_loop_exit_keeps_the_last_iteration() {
    assert_ok("fn a() -> i64 ens ret == 6 { let acc: i64 = 0; for i in 0..=5 inv acc == i { acc = acc + 1; } ret acc; }");
    assert_ok("fn b(n: i64) -> i64 req n >= 0 && n <= 10 ens ret >= 0 { let acc: i64 = 0; for i in 0..=n inv acc >= 0 && acc <= i * 2 { if i == 5 { break; } acc = acc + 2; } ret acc; }");
    assert_ok("fn c() -> i64 ens ret == 5 { let acc: i64 = 0; for i in 0..=4 inv acc == i inv acc <= 4 { acc = acc + 1; } ret acc; }");
    assert_ok("fn d() -> i64 ens ret == 5 { let acc: i64 = 0; for i in 0..=4 inv acc == i { acc = acc + 1; if i == 4 { break; } } ret acc; }");
    assert_ok("fn e() -> i64 ens ret >= 0 && ret <= 3 { let s: i64 = 0; for i in 0..=2 inv s >= 0 && s <= i { for j in 0..=2 inv s >= 0 && s <= i { if j == 2 { if s < i { s = s + 1; } } } } ret s; }");
    assert_rejects("fn f() -> i64 { let acc: i64 = 1; for i in 0..=5 inv acc == 0 { acc = acc + 1; } ret acc; }", "E_LOOP_INV_ENTRY");
    assert_rejects("fn f() -> i64 { let acc: i64 = 0; for i in 0..=5 inv acc == 0 { acc = acc + 1; } ret acc; }", "E_LOOP_INV_PRESERVE");
    assert_rejects("fn a() -> i64 ens ret == 7 { let acc: i64 = 0; for i in 0..=5 inv acc == i { acc = acc + 1; } ret acc; }", "E_POSTCOND_FAIL");
    assert_ok(
        "fn f() -> i64 { let acc: i64 = 0; for i in 0..=5 { let i: i64 = 0; acc = 1; } ret acc; }",
    );
    assert_rejects("fn f() -> i64 ens ret == 0 { let acc: i64 = 0; for i in 0..=5 { let i: i64 = 0; acc = 1; } ret acc; }", "E_POSTCOND_FAIL");
}

#[test]
fn a_hand_written_bottom_exit_shape_keeps_ordinary_loop_rules() {
    assert_rejects("fn f() -> i64 { let acc: i64 = 0; let i: i64 = 0; while true inv acc == i inv i >= 0 && i <= 5 dec 5 - i { acc = acc + 1; if i >= 5 { break; } i = i + 1; } ret acc; }", "E_LOOP_INV_BREAK");
}

#[test]
fn a_callee_reassigning_a_payload_enum_parameter_preserves_the_callers_facts() {
    assert_ok(&m(
        "fn update(x: M) req x == M::A(1) ens x == M::A(1) { x = M::B; }",
    ));
    let set = "fn set(x: M) { x = M::B; }\nfn fwd(x: M) { set(x); }\n";
    for call in ["set", "fwd"] {
        assert_ok(&m(&format!("{set}fn f() -> i64 ens ret == 0 {{ let x = M::A(1); {call}(x); if x == M::A(1) {{ ret 0; }} ret 1; }}")));
        assert_ok(&m(&format!("{set}fn f() -> i64 ens ret == 0 {{ let x = M::A(1); let i: i64 = 0; while i < 2 inv i >= 0 && i <= 2 dec 2 - i {{ {call}(x); i = i + 1; }} if x == M::A(1) {{ ret 0; }} ret 1; }}")));
    }
    assert_rejects(&m("fn set(inout x: M) { x = M::B; } fn f() -> i64 ens ret == 0 { let x = M::A(1); set(x); if x == M::A(1) { ret 0; } ret 1; }"), "E_POSTCOND_FAIL");
    assert_ok(&m("fn look(x: M) -> i64 { ret 0; }\nfn f() -> i64 ens ret == 0 { let x = M::A(1); let r = look(x); if x == M::A(1) { ret 0; } ret 1; }"));
}

#[test]
fn a_stack_slice_cannot_reach_caller_storage_through_any_store() {
    let types = "struct H { s: Slice<i64> }\nstruct O { h: H }\nenum E { Z(Slice<i64>), N }\n";
    let v = "let v = [1]; ";
    let s = "slice.from_array(v, 0, 1)";
    for f in [
        format!("fn p(h: H) {{ {v}h = H {{ s: {s} }}; }}"),
        format!("fn p(h: H) {{ {v}let g = H {{ s: {s} }}; h = g; }}"),
        format!("fn p(e: E, c: bool) {{ {v}if c {{ e = E::Z({s}); }} }}"),
        format!("fn p(o: O) {{ {v}let i: i64 = 0; while i < 1 inv i >= 0 && i <= 1 dec 1 - i {{ o = O {{ h: H {{ s: {s} }} }}; i = i + 1; }} }}"),
        format!("fn p(o: O) {{ {v}o.h.s = {s}; }}"),
        format!("fn p<T>(h: T, x: T) {{ h = x; }}\nfn q(h: H) {{ {v}let g = H {{ s: {s} }}; p(h, g); }}"),
    ] {
        assert_ok(&format!("{types}{f}"));
    }
    for f in [
        format!("fn p(inout h: H) {{ {v}h = H {{ s: {s} }}; }}"),
        format!("fn p(inout o: O) {{ {v}o.h.s = {s}; }}"),
        format!("fn p(inout x: Slice<i64>) {{ {v}x = {s}; }}"),
        format!("fn p(h: H) -> H {{ {v}h.s = {s}; ret h; }}"),
    ] {
        assert_rejects(&format!("{types}{f}"), "E_STACK_ESCAPE");
    }
    assert_ok(&format!(
        "{types}fn p(x: Slice<i64>) -> i64 {{ {v}x = {s}; ret slice.len(x); }}"
    ));
}

#[test]
fn recursion_through_an_omitted_struct_field_default_is_recursion() {
    for src in [
        "struct P { a: i64 = mk() }\nfn mk() -> i64 { let p = P { }; ret p.a; }",
        "struct P { a: i64 = mk(3) }\nfn mk(n: i64) -> i64 req n >= 0 dec n { let p = P { }; ret p.a; }",
        "struct L { a: i64 = g(1) }\nfn g(x: i64) -> i64 { let p = L { }; ret x; }",
        "struct I { a: i64 = mk() }\nstruct P { i: I = I { } }\nfn mk() -> i64 { let p = P { }; ret p.i.a; }",
        "struct P { a: i64 = if true { mk() } else { 0 } }\nfn mk() -> i64 { let p = P { }; ret p.a; }",
    ] {
        let diags = verify_src(src);
        assert!(diags.iter().any(|d| d.code.starts_with("E_RECURSION")), "{diags:#?}\n{src}");
    }
    assert_ok("struct P { a: i64 = mk() }\nfn mk() -> i64 { let p = P { a: 1 }; ret p.a; }");
    assert_ok("struct P { a: i64 = one() }\nfn one() -> i64 { ret 1; }\nfn f() -> i64 { let p = P { }; let q = P { }; ret 0; }");
}

fn bool_chain(
    n: usize,
    sig: &str,
    first: &str,
    step: &dyn Fn(usize, String) -> String,
    contract: &str,
) -> String {
    let lets: String = (1..=n)
        .map(|i| format!("let r{i}: bool = {}; ", step(i, format!("r{}", i - 1))))
        .collect();
    format!("fn f({sig}) -> bool {contract} {{ let r0: bool = {first}; {lets}ret r{n}; }}")
}

#[test]
fn chained_boolean_lets_are_shared_rather_than_expanded() {
    let started = std::time::Instant::now();
    let ab = "a: bool, b: bool";
    assert_ok(&bool_chain(
        10,
        ab,
        "a == b",
        &|_, p| format!("{p} && {p}"),
        "ens ret <=> (a == b)",
    ));
    assert_ok(&bool_chain(
        16,
        ab,
        "a",
        &|_, p| format!("{p} || {p}"),
        "ens ret <=> a",
    ));
    assert_ok(&bool_chain(
        10,
        ab,
        "a",
        &|_, p| format!("!({p} && {p})"),
        "ens ret <=> a",
    ));
    assert_ok(&bool_chain(
        14,
        "a: i64",
        "a > 0",
        &|i, p| format!("({p} && a > {i}) || (!{p} && a < {i})"),
        "",
    ));
    assert_ok(&bool_chain(
        16,
        "a: i64",
        "a > 0",
        &|i, p| format!("{p} && a > {i}"),
        "ens ret => a > 16",
    ));
    assert_rejects(
        &bool_chain(
            10,
            ab,
            "a == b",
            &|_, p| format!("{p} && {p}"),
            "ens ret <=> a",
        ),
        "E_POSTCOND_FAIL",
    );
    assert!(started.elapsed().as_secs() < 20, "{:?}", started.elapsed());
}

fn tree(depth: usize, leaf: &str) -> String {
    let levels: String = (0..depth)
        .map(|i| format!("struct S{i} {{ a: S{n}, b: S{n} }}\n", n = i + 1))
        .collect();
    format!("{levels}struct S{depth} {{ {leaf} }}\n")
}

#[test]
fn shared_struct_types_verify_without_expanding_every_path() {
    let started = std::time::Instant::now();
    assert_ok(&format!(
        "{}fn f(view s: S0) -> i64 {{ ret 0; }}",
        tree(40, "a: i64, b: i64")
    ));
    assert!(started.elapsed().as_secs() < 20, "{:?}", started.elapsed());
}

#[test]
fn unexpanded_fields_never_keep_facts_across_a_write() {
    let types = tree(12, "a: i64, b: i64");
    let deep = format!("s{}", ".a".repeat(13));
    let claim = format!("req {deep} == 1 ens {deep} == 1");
    assert_ok(&format!(
        "{types}fn f(s: S0) -> i64 req {deep} == 1 ens ret == 1 {{ ret {deep}; }}"
    ));
    assert_ok(&format!(
        "{types}fn f(inout s: S0) ens {deep} == 5 {{ {deep} = 5; }}"
    ));
    assert_ok(&format!("{types}fn f(s: S0) {claim} {{ {deep} = 9; }}"));
    assert_ok(&format!(
        "{types}fn g(s: S0) {{ {deep} = 9; }}\nfn f(s: S0) {claim} {{ g(s); }}"
    ));
    for f in [
        format!("fn f(inout s: S0, t: S0) {claim} {{ s = t; }}"),
        format!("fn f(inout s: S0, t: S0) {claim} {{ s.a.a = t.a.a; }}"),
        format!("fn f(inout s: S0, t: S0, c: bool) {claim} {{ if c {{ s.a = t.a; }} }}"),
        format!("fn f(inout s: S0, t: S0) {claim} {{ let i: i64 = 0; while i < 2 inv i >= 0 && i <= 2 dec 2 - i {{ s.a = t.a; i = i + 1; }} }}"),
        format!("fn g(inout s: S0) {{ {deep} = 9; }}\nfn f(inout s: S0) {claim} {{ g(s); }}"),
        format!("fn g(p: S0) req p{path} == 1 {{ }}\nfn f(p: S0, s: S0) req p{path} == 1 {{ g(s); }}", path = ".a".repeat(13)),
    ] {
        let diags = verify_src(&format!("{types}{f}"));
        assert!(!diags.is_empty(), "stale deep fact accepted:\n{f}");
    }
}
