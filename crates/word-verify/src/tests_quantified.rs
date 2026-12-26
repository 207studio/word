use crate::Verifier;
use word_parse::{lexer::tokenize, parser::Parser};

fn diagnostics(src: &str) -> Vec<crate::Diagnostic> {
    let ast = Parser::new(tokenize(src).unwrap()).parse_program().unwrap();
    let program = word_mono::monomorphize_program(&ast).unwrap();
    Verifier::new(&program).verify_uncached().diagnostics
}

fn proves(src: &str) {
    let errors = diagnostics(src);
    assert!(errors.is_empty(), "{src}\n{errors:#?}");
}

fn rejects(src: &str) {
    assert!(!diagnostics(src).is_empty(), "{src}");
}

#[test]
fn old_content_requires_entry_keys_and_keeps_quantifier_bindings() {
    use crate::{state::VerifyState, UnitCx};
    use std::collections::HashMap;
    use word_smt::LinExpr;

    let ast = Parser::new(tokenize("fn f() ens old(map_has(m, k)) {}").unwrap())
        .parse_program()
        .unwrap();
    let verifier = Verifier::new(&ast);
    let cx = UnitCx::new(&verifier.frozen);
    let expr = &ast.functions[0].ensures[0];
    let mut st = VerifyState::new();
    st.bind_ssa("k".into(), "current".into());
    let mut subst = HashMap::from([("old:m.table.init".into(), LinExpr::var("entry"))]);
    assert_eq!(cx.content_lin(expr, &st, &subst), None);
    subst.insert("k".into(), LinExpr::constant(3));
    assert_eq!(cx.content_lin(expr, &st, &subst), None);
    subst.insert("old:k".into(), LinExpr::constant(1));
    let old = cx.content_lin(expr, &st, &subst).unwrap();
    subst.insert("$binder:k".into(), LinExpr::constant(1));
    let bound = cx.content_lin(expr, &st, &subst).unwrap();
    assert_ne!(old, bound);
    subst.remove("old:k");
    assert_eq!(cx.content_lin(expr, &st, &subst), Some(bound));
}

#[test]
fn mutable_collection_projection_cannot_keep_a_stale_length() {
    let source = "struct Buf { ptr: i64, init: i64 }
        struct Rows { buf: Buf }
        fn project(inout rows: Rows) -> inout Rows eff { mem, raw_mem } { ret mem.place::<Rows>(rows.buf.ptr, 0); }
        fn resize(inout rows: Rows) { rows.buf.init = 0; }
        fn f(inout rows: Rows) ens rows.buf.init == old(rows.buf.init) eff { mem, raw_mem } { resize(project(rows)); }";
    proves(&source.replace("ens rows.buf.init == old(rows.buf.init)", ""));
    assert!(diagnostics(source)
        .iter()
        .any(|d| d.code == "E_POSTCOND_FAIL"));
}

#[test]
fn empty_ranges_and_inclusive_endpoints() {
    proves("fn f() ens forall i in 4..4 => false ens forall i in 7..=4 => false ens exists j in 2..=3 => j == 3 {}");
    proves("fn f() ens exists i in 9223372036854775807..=9223372036854775807 => i == 9223372036854775807 {}");
    rejects("fn f() ens exists i in 1..1 => true {}");
    rejects("fn f() ens forall i in 0..=2 => i < 2 {}");
    rejects("fn f() req forall i in 0..1 => false ens false {}");
    rejects("fn f() req exists i in 2..1 => true ens false {}");
}

#[test]
fn symbolic_witness_and_guarded_instantiation() {
    proves("fn f(n:i64) req n > 0 ens exists i in 0..n => i == n - 1 {}");
    proves("fn f(n:i64,k:i64) req k >= 0 && k < n req forall i in 0..n => i < 100 ens k < 100 {}");
    rejects(
        "fn f(n:i64,k:i64) req k >= 0 && k <= n req forall i in 0..n => i < 100 ens k < 100 {}",
    );
    rejects("fn f(n:i64) req n >= 0 ens exists i in 0..n => i >= 0 {}");
    rejects("fn f(n:i64) ens forall i in 0..=n => i + 1 > i {}");
}

#[test]
fn adjacent_order_over_arbitrary_slice_indices() {
    proves("fn f(view xs: Slice<i64>, a:i64, b:i64) req 0 <= a && a <= b && b < slice.len(xs) req forall i in 0..slice.len(xs)-1 => xs[i] <= xs[i+1] ens xs[a] <= xs[b] {}");
    rejects("fn f(view xs: Slice<i64>, a:i64, b:i64) req 0 <= a && a <= b && b < slice.len(xs) req forall i in 0..slice.len(xs)-2 => xs[i] <= xs[i+1] ens xs[a] <= xs[b] {}");
    rejects("fn f(view xs: Slice<i64>) req forall i in 0..slice.len(xs) => xs[i] <= xs[i+1] {}");
}

#[test]
fn slice_write_preserves_only_other_cells() {
    proves("fn f(inout xs: Slice<i64>, k:i64) req k >= 0 && k < slice.len(xs) req forall i in 0..slice.len(xs) => xs[i] == 0 ens forall j in 0..slice.len(xs) => j == k || xs[j] == 0 ens xs[k] == 7 eff { mem } { xs[k] = 7; }");
    rejects("fn f(inout xs: Slice<i64>, k:i64) req k >= 0 && k < slice.len(xs) req forall i in 0..slice.len(xs) => xs[i] == 0 ens forall j in 0..slice.len(xs) => xs[j] == 0 eff { mem } { xs[k] = 7; }");
}

#[test]
fn symbolic_search() {
    let source = include_str!("../../../examples/stage75_binary_search.word")
        .replace("use std_core::*;", "enum Option<T> { None, Some(T) }");
    proves(&source);
}

#[test]
fn sorting_with_inductive_frames() {
    proves(include_str!(
        "../../../examples/stage75_insertion_sort.word"
    ));
}

#[test]
fn checked_ghost_and_lemma() {
    proves(include_str!("../../../examples/stage75_ghost.word"));
    rejects("lemma fn bad() ens false {} fn use_bad() ens false { bad(); }");
    rejects("lemma fn bad() req false ens false {}");
    rejects("lemma fn bad() ens false { bad(); }");
    rejects("lemma fn bad() eff { diverge } ens false { bad(); }");
    rejects("fn f(x:i64) { ghost let g:i64 = x + 1; }");
    rejects("fn f(x:i64) { assert(x + 1 > x); }");
}

#[test]
fn lemma_calls_require_proofs_and_strict_descent() {
    proves("lemma fn identity(n:i64) req n >= 0 ens n >= 0 dec n { if n > 0 { identity(n - 1); } } fn g() { identity(4); }");
    rejects("lemma fn identity(n:i64) req n >= 0 ens n >= 0 dec n { if n > 0 { identity(n); } }");
    rejects("lemma fn bad(n:i64) ens n + 1 > n {}");
    rejects("lemma fn positive(n:i64) req n > 0 ens n >= 0 {} fn g() { positive(0); }");
    rejects("lemma fn a() ens false { b(); } lemma fn b() ens false { a(); }");
    rejects("fn bad(x:i64) -> i64 { ghost let y:i64 = x; ret y; }");
    rejects("fn bad() { ghost let g:i64 = 0; g = 1; }");
    rejects("fn bad() eff { clock } { ghost let g:i64 = clock.now_ns(); }");
    rejects("fn bad() { assert(false); }");
    proves("fn p(x:i64) -> bool req x > 0 ens ret == true { ret true; } fn f() { assert(p(1)); }");
    rejects("fn p(x:i64) -> bool req x > 0 ens ret == true { ret true; } fn f() { assert(p(0)); }");
}

#[test]
fn quantified_scope_and_polarity() {
    proves("fn f(n:i64) req n > 0 req exists i in 0..n => i == 3 ens n > 3 {}");
    proves("fn f(n:i64) req n >= 0 ens forall i in 0..n => exists j in 0..n => i == j {}");
    proves("fn f(n:i64) req n == 4 ens forall n in 0..n => n < 4 {}");
    proves("fn f(n:i64) req n > 4 { ghost let b: bool = forall i in 0..n => i < n; assert(b); }");
    rejects("fn f(n:i64) req n > 0 ens exists i in 0..n => i == n {}");
    rejects("fn f(n:i64) req n >= 1 ens forall i in 0..n => exists j in 0..n => i < j {}");
    rejects("fn f(n:i64) req n > 0 req forall i in 0..n => false {}");
    rejects("fn f(n:i64, b:bool) req b || (forall i in 0..n => i < 10) ens n <= 10 {}");
}

#[test]
fn symbolic_array_frames_and_invariant_extension() {
    proves("fn f(inout a:[i64;4], k:i64) req 0 <= k && k < 4 req forall i in 0..4 => a[i] == 0 ens forall i in 0..4 => i == k || a[i] == 0 { a[k] = 7; }");
    proves("fn f(inout xs:Slice<i64>) ens forall i in 0..xs.len => xs[i] == 7 eff {mem} { let n = 0; while n < xs.len inv 0 <= n && n <= xs.len inv forall j in 0..n => xs[j] == 7 dec xs.len - n { xs[n] = 7; n = n + 1; } }");
    rejects("fn f(inout xs:Slice<i64>) ens forall i in 0..xs.len => xs[i] == 7 eff {mem} { let n = 0; while n < xs.len inv 0 <= n && n <= xs.len inv forall j in 0..n => xs[j] == 7 dec xs.len - n { xs[n] = 8; n = n + 1; } }");
    rejects("fn f(inout xs:Slice<i64>) req xs.len > 0 req xs[0] == 0 ens xs[0] == 0 eff {mem} { slice.store_i64(xs,0,1); }");
    rejects("fn f(inout xs:Slice<i64>, b:bool) req xs.len > 0 req xs[0] == 0 ens xs[0] == 0 eff {mem} { if b { xs[0] = 1; } }");
}
