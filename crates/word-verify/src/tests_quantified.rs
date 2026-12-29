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
fn wave34_getters() {
    proves(
        "struct Pair { a:i64 }
        impl Pair { fn get(view self) -> i64 { ret self.a; } }
        fn first(p:Pair) -> i64 { ret p.a; }
        fn method(p:Pair) -> i64 req p.a >= 1 ens ret == p.a - 1 { ret p.get() - 1; }
        fn free(q:Pair) -> i64 req q.a >= 1 ens ret == q.a - 1 { ret first(q) - 1; }
        fn local(x:i64) -> i64 req x >= 1 ens ret == x - 1 {
            let p = Pair { a:x }; ret p.get() - 1;
        }",
    );
}

#[test]
fn wave34_ghost_sorted() {
    for ty in ["Slice<i64>", "[i64; 4]"] {
        let src = format!(
            "ghost fn sorted(view xs:{ty}) -> bool {{
            ret forall i in 0..xs.len => i + 1 < xs.len ==> xs[i] <= xs[i + 1];
        }}
        fn check(view ys:{ty}) req sorted(ys) req ys.len >= 2 {{ assert(ys[0] <= ys[1]); }}"
        );
        proves(&src);
        rejects(&src.replace("ys[0] <= ys[1]", "ys[0] < ys[1]"));
    }
}

#[test]
fn wave34_quantified_hint() {
    let src = "fn check(view xs:Slice<i64>, n:i64) req 0 <= n && n <= 10 && n <= xs.len
        ens forall j in 0..n => xs[j] == j * j {}";
    let errors = diagnostics(src);
    assert!(
        errors
            .iter()
            .any(|d| d.code == "E_PROOF_UNKNOWN" && d.hint().contains("--solver=z3")),
        "{errors:?}"
    );
    let mut options = crate::ProofOptions::default();
    options.enable_z3();
    let program = Parser::new(tokenize(src).unwrap()).parse_program().unwrap();
    let report = Verifier::new(&program)
        .with_options(&options)
        .verify_uncached();
    assert!(report
        .diagnostics
        .iter()
        .all(|d| !d.hint().contains("--solver=z3")));
}

#[test]
fn inferred_sequence_calls_preserve_the_snapshot() {
    let src = "fn f(xs: [i64; 2]) {
        ghost let snap = seq_view(xs);
        assert(seq_len(snap) == 2);
        assert(seq_get(snap, 1) == xs[1]);
    }";
    proves(src);
    rejects(&src.replace("== xs[1]", "!= xs[1]"));
}

#[test]
fn old_content_requires_entry_keys_and_keeps_quantifier_bindings() {
    use crate::{state::VerifyState, UnitCx};
    use std::collections::HashMap;
    use word_smt::LinExpr;

    let ast = Parser::new(
        tokenize("struct State { ghost m:Map<i64,i64> } fn f(view s:State, k:i64) ens old(map_has(s.m, k)) {}").unwrap(),
    )
    .parse_program()
    .unwrap();
    let verifier = Verifier::new(&ast);
    let cx = UnitCx::new(&verifier.frozen);
    let expr = &ast.functions[0].ensures[0];
    let mut st = VerifyState::new();
    for p in &ast.functions[0].params {
        st.var_types.insert(p.name.clone(), p.ty.clone());
    }
    st.bind_ssa("k".into(), "current".into());
    let mut subst = HashMap::from([("old:s.m".into(), LinExpr::var("entry"))]);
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
    subst.remove("old:s.m");
    assert_eq!(cx.content_lin(expr, &st, &subst), None);
}

#[test]
fn mutable_collection_projection_cannot_keep_a_stale_length() {
    let source = "struct Buf { ptr: i64, init: i64 }
        struct Rows { buf: Buf }
        fn project(inout rows: Rows) -> inout Rows eff { mem, raw_mem } { ret mem.place::<Rows>(rows.buf.ptr, 0); }
        fn resize(inout rows: Rows) { rows.buf.init = 0; }
        fn f(inout rows: Rows) ens rows.buf.init == old(rows.buf.init) eff { mem, raw_mem } { resize(project(rows)); }";
    proves(&source.replace("ens rows.buf.init == old(rows.buf.init)", ""));
    let errors = diagnostics(source);
    assert!(
        errors.iter().any(|d| d.code == "E_POSTCOND_FAIL"),
        "{errors:?}"
    );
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
fn asserted_conjuncts_are_independent_obligations() {
    proves("fn f(x:i64) req x == 3 { assert(x >= 0 && x < 4 && x + 1 == 4); }");
    rejects("fn f(x:i64) req x == 3 { assert(x > 3 && x >= 0); }");
    rejects("fn f(x:i64) req x == 3 { assert(x >= 0 && x > 3); }");
    rejects("fn f(x:i64) { assert(true && x + 1 > x); }");
    rejects("fn f(x:i64) { assert(x > 0 || x < 0 && x == 0); }");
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

#[test]
fn indexed_entry_snapshots_compose_across_calls() {
    let swap = "fn swap(inout xs: Slice<i64>, i: i64, j: i64)
        req 0 <= i && i < xs.len && 0 <= j && j < xs.len
        ens xs[i] == old(xs[j]) && xs[j] == old(xs[i]) && perm(xs, old(xs))
        eff { mem } {
            let temp = xs[i]; xs[i] = xs[j]; xs[j] = temp;
        }";
    proves(swap);
    proves(&format!(
        "{swap}
        fn exchange(inout items: Slice<i64>) req items.len >= 2
        ens items[0] == old(items[1]) && items[1] == old(items[0])
        ens perm(items, old(items)) eff {{ mem }} {{ swap(items, 0, 1); }}"
    ));
    rejects(&swap.replace("xs[j] = temp", "xs[j] = xs[i]"));
    rejects(&swap.replace("xs[j] = temp", "xs[j] = 0"));
    proves(
        "fn read(view xs: Slice<i64>, inout i: i64) -> i64
        req 0 <= i && i < xs.len ens ret == old(xs[i]) eff { mem }
        { let v = xs[i]; i = 0; ret v; }",
    );
    rejects(
        "fn read(view xs: Slice<i64>, inout i: i64) -> i64
        req 0 <= i && i < xs.len ens ret == old(xs[i]) eff { mem }
        { i = 0; ret xs[i]; }",
    );
    rejects("fn f(view xs: Slice<i64>) ens old(xs[xs.len]) == 0 {}");
}

#[test]
fn permutation_is_an_equivalence_and_counts_duplicates() {
    proves(
        "fn check() {
    ghost let a: Seq<i64> = seq_push(seq_push(seq_push(seq_empty(), 1), 1), 2);
    ghost let b: Seq<i64> = seq_push(seq_push(seq_push(seq_empty(), 1), 2), 1);
    ghost let c: Seq<i64> = seq_push(seq_push(seq_push(seq_empty(), 1), 2), 2);
    assert(perm(a, b));
    assert(!perm(a, c));
}",
    );
    proves(
        "fn chain(view a: Slice<i64>, view b: Slice<i64>, view c: Slice<i64>)
        req perm(a,b) && perm(b,c) ens perm(c,a) && perm(b,a) && perm(a,a) {}",
    );
    proves(
        "fn f(view xs: Slice<i64>) req xs.len > 0 && xs[0] != 0 {
        ghost let s: Seq<i64> = seq_view(xs);
        assert(!perm(s,seq_set(s,0,0)));
    }",
    );
    rejects(
        "fn f() {
        ghost let s: Seq<i64> = seq_push(seq_push(seq_push(seq_empty(),1),1),2);
        assert(perm(s,seq_set(s,1,2)));
    }",
    );
}

#[test]
fn zeroing_is_sorted_but_does_not_preserve_the_multiset() {
    let fake = "fn fill(inout xs: Slice<i64>)
        ens forall i in 0..xs.len - 1 => xs[i] <= xs[i + 1]
        ens perm(xs, old(xs))
        eff { mem }
        {
            let i = 0;
            while i < xs.len
                inv 0 <= i && i <= xs.len
                inv forall k in 0..i => xs[k] == 0
                dec xs.len - i
            { xs[i] = 0; i = i + 1; }
        }";
    proves(&fake.replace("ens perm(xs, old(xs))", ""));
    let errors = diagnostics(fake);
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert_eq!(
        errors[0].violated_contract.as_deref(),
        Some("ens perm(xs, old(xs))")
    );
    assert!(matches!(
        errors[0].code,
        "E_POSTCOND_FAIL" | "E_PROOF_UNKNOWN"
    ));
}

fn rejects_goal(src: &str, goal: &str) {
    let errors = diagnostics(src);
    assert!(
        errors.iter().any(|error| {
            matches!(
                error.code,
                "E_ASSERT_FAIL" | "E_POSTCOND_FAIL" | "E_PROOF_UNKNOWN"
            ) && error
                .violated_contract
                .as_ref()
                .is_some_and(|text| text.contains(goal))
        }),
        "{src}\n{errors:?}"
    );
}

#[test]
fn symbolic_arrays_are_independent_of_length() {
    for n in [1, 4, 7, 8, 9, 12, 16, 24, 64, 65, 128, 256, 1048576] {
        let swap = format!(
            "fn f(inout a:[i64;{n}], i:i64, j:i64)
            req 0 <= i && i < {n} && 0 <= j && j < {n}
            ens perm(a,old(a))
            ens forall k in 0..{n} => k == i || k == j || a[k] == old(a[k])
            {{ let t = a[i]; a[i] = a[j]; a[j] = t; }}"
        );
        proves(&swap);
        rejects_goal(&swap.replace("a[j] = t", "a[j] = 42"), "perm(");
        let fill = format!(
            "fn f() {{
            let a:[i64;{n}] = [7;{n}];
            assert(forall i in 0..{n} => a[i] == 7);
        }}"
        );
        proves(&fill);
        rejects_goal(&fill.replace("== 7", "== 8"), "forall");
    }
}

#[test]
fn quantified_assertion_preserves_symbolic_facts() {
    let source = "fn f(view a:[i64;8], n:i64)
        req n == 8 req forall j in 0..n => a[j] == j
        ens forall k in 0..n => a[k] == k
        { assert(forall j in 0..8 => a[j] == j); }";
    proves(&source.replace("assert(forall j in 0..8 => a[j] == j);", ""));
    proves(source);
    rejects(&source.replace("0..8 => a[j] == j", "0..8 => a[j] == 0"));
}

#[test]
fn mutable_slice_loans_share_cell_versions_with_the_named_source() {
    let source = "fn change(inout xs: Slice<i64>, b: bool)
        req xs.len >= 4 eff { mem }
    {
        ghost let initial: Seq<i64> = seq_view(xs);
        let inout ys = xs;
        if b { let a = ys[0]; ys[0] = ys[1]; ys[1] = a; }
        ys[2] = 9;
        assert(perm(seq_view(ys), seq_set(initial, 2, 9)));
        assert(xs[2] == 9);
        assert(perm(seq_view(xs), seq_set(initial, 2, 9)));
    }";
    proves(source);
    proves(&source.replace("ys[2] = 9;", "let inout zs = ys; zs[2] = 9;"));
    rejects(&source.replace("xs[2] == 9", "xs[2] == 8"));
    rejects(&source.replace("seq_set(initial, 2, 9)", "initial"));
    rejects(
        "fn separate(inout xs: Slice<i64>, inout other: Slice<i64>)
            req xs.len >= 1 && other.len >= 1 eff { mem }
        {
            let inout ys = xs;
            ys[0] = 9;
            assert(other[0] == 9);
        }",
    );
}

#[test]
fn permutation_connects_writes_on_both_sides_of_a_choice() {
    let restore = "fn restore(inout xs: Slice<i64>, c: bool)
        req xs.len >= 3 eff { mem }
    {
        ghost let before: Seq<i64> = seq_view(xs);
        let value = xs[2];
        xs[2] = 5;
        if c { let x = xs[0]; xs[0] = xs[1]; xs[1] = x; }
        xs[2] = value;
        assert(perm(seq_view(xs), before));
    }";
    proves(restore);
    rejects(&restore.replace("xs[2] = value;", "xs[2] = 0;"));
    let shared = "fn change(inout xs: Slice<i64>, c: bool, d: bool)
        req xs.len >= 4 eff { mem }
    {
        if c { xs[0] = 1; } else { xs[0] = 2; }
        ghost let prior: Seq<i64> = seq_view(xs);
        if d { let z = xs[1]; xs[1] = xs[2]; xs[2] = z; }
        xs[3] = 6;
        assert(perm(seq_view(xs), seq_set(prior, 3, 6)));
    }";
    proves(shared);
    rejects(&shared.replace("prior, 3, 6", "prior, 3, 7"));
    rejects(&shared.replace("xs[2] = z;", "xs[2] = 0;"));
}

#[test]
fn permutation_deltas_keep_the_selected_value_after_a_join() {
    let source = "fn change(inout a: [i64; 65], i:i64{0..65}, j:i64{0..65}, k:i64{0..65}, b:i64) {
        ghost let before: Seq<i64> = seq_view(a);
        if b < 0 { let x = a[i]; a[i] = a[j]; a[j] = x; }
        else if b == 0 { let y = a[k]; a[k] = a[j]; a[j] = y; }
        else { let z = a[i]; a[i] = a[k]; a[k] = z; }
        if a[k] == 0 { ret; }
        a[k] = 0;
        assert(!perm(a, before));
    }";
    proves(source);
    proves(&source.replace("perm(a, before)", "perm(before, a)"));
    for update in ["a[j] = 17;", "if b == 3 { a[i] = 8; } else { a[k] = 9; }"] {
        let changed = source.replace("ghost let before", &format!("{update} ghost let before"));
        proves(&changed);
        rejects(&changed.replace("!perm", "perm"));
    }
    rejects(&source.replace("!perm", "perm"));
    rejects(&source.replace("if a[k] == 0 { ret; }", ""));
    rejects(&source.replace("a[k] = z;", "a[k] = 1;"));
}

#[test]
fn conditional_transpositions_join_sequence_versions() {
    for (ty, extra) in [
        ("[i64;128]", ""),
        ("Slice<i64>", "req a.len == 128 eff {mem}"),
    ] {
        let src = format!(
            "fn f(inout a:{ty}, c:i64)
            ens perm(a,old(a)) ens a[0] == old(a[1]) || c != 0 {extra}
            {{
                if c == 0 {{ let x = a[0]; a[0] = a[1]; a[1] = x; }}
                else {{ if c == 1 {{ let y = a[2]; a[2] = a[3]; a[3] = y; }}
                else {{ let z = a[3]; a[3] = a[4]; a[4] = z; }} }}
            }}"
        );
        proves(&src);
        rejects(&src.replace("a[4] = z", "a[4] = 0"));
        rejects(&src.replace("old(a[1])", "old(a[2])"));
    }
}

#[test]
fn long_transposition_chains_preserve_multiplicities() {
    let mut src =
        String::from("fn f(inout a:[i64;128],i:i64) req 0 <= i && i < 128 ens perm(a,old(a)) {");
    for j in 0..20 {
        src.push_str(&format!("let t{j} = a[i]; a[i] = a[{j}]; a[{j}] = t{j};"));
    }
    src.push('}');
    proves(&src);
    rejects(&src.replace("a[0] = t0", "a[0] = 0"));
}

#[test]
fn embedded_array_indices_follow_integer_operations() {
    for index in ["i % 16", "i & 15"] {
        let src = format!("struct Ring {{ data: [i64;16] }}
            fn f(inout r:Ring,i:i64) req i >= 0 ens r.data[{index}] == 9 {{ r.data[{index}] = 9; }}");
        proves(&src);
        rejects(&src.replace("= 9;", "= 8;"));
    }
}

#[test]
fn selecting_a_minimum_preserves_all_elements() {
    let source = "fn choose(inout a:[i64;128])
        ens perm(a,old(a))
        ens forall k in 0..128 => a[0] <= a[k]
        {
            let m = 0;
            let i = 1;
            while i < 128
                inv 1 <= i && i <= 128
                inv 0 <= m && m < i
                inv forall j in 0..i => a[m] <= a[j]
                dec 128 - i
            {
                if a[i] < a[m] { m = i; }
                i = i + 1;
            }
            let t = a[0];
            a[0] = a[m];
            a[m] = t;
        }";
    proves(source);
    rejects(&source.replace("a[i] < a[m]", "a[i] > a[m]"));
    rejects(&source.replace("a[m] = t", "a[m] = 0"));
}

#[test]
fn slice_prefix_copy_tracks_the_source_version() {
    let source = "fn copy(view src:Slice<i64>) req src.len <= 256 {
        let dst:[i64;256] = [0;256];
        let i = 0;
        while i < src.len
            inv 0 <= i && i <= src.len
            inv forall j in 0..i => dst[j] == src[j]
            dec src.len - i
        {
            dst[i] = src[i];
            i = i + 1;
        }
        assert(forall k in 0..src.len => dst[k] == src[k]);
    }";
    proves(source);
    rejects(&source.replace("dst[i] = src[i]", "dst[i] = 1"));
}

#[test]
fn slice_copy_distinguishes_fresh_and_shared_storage() {
    let source = "fn copy(view src:Slice<i64>) req src.len <= 256 eff {mem} {
        let backing:[i64;256] = [0;256];
        let dst = slice.from_array(backing,0,256);
        let i = 0;
        while i < src.len
            inv 0 <= i && i <= src.len
            inv forall j in 0..i => dst[j] == src[j]
            dec src.len - i
        {
            dst[i] = src[i];
            i = i + 1;
        }
        assert(forall k in 0..src.len => dst[k] == src[k]);
    }";
    proves(source);
    rejects(&source.replace("dst[i] = src[i]", "dst[i] = 1"));
    rejects(
        "fn f() eff {mem} {
        let a:[i64;16] = [3;16];
        let x = slice.from_array(a,0,16);
        let y = slice.from_array(a,0,16);
        y[0] = 9;
        assert(x[0] == 3);
    }",
    );
}

#[test]
fn array_call_versions_keep_entry_and_exit_separate() {
    let source = "fn set(inout a:[i64;256], i:i64)
            req 0 <= i && i < 256
            ens a[i] == 5
            ens forall j in 0..256 => i == j || a[j] == old(a[j])
            { a[i] = 5; }
        fn f() {
            let b:[i64;256] = [0;256];
            set(b,17);
            assert(b[17] == 5 && b[18] == 0);
        }";
    proves(source);
    rejects(&source.replace("b[18] == 0", "b[18] == 5"));
}

#[test]
fn extensional_equality_is_sufficient_for_permutation() {
    let source = "fn f(view a:[i64;256],view b:[i64;256])
        req forall i in 0..256 => a[i] == b[i]
        ens perm(a,b) {}";
    proves(source);
    rejects(&source.replace("0..256", "0..255"));
}

#[test]
fn multiset_deltas_cancel_non_pairwise_rotations() {
    let source = "fn f(inout a:[i64;128]) ens perm(a,old(a)) {
        let t = a[0];
        a[0] = a[1];
        a[1] = a[2];
        a[2] = t;
    }";
    proves(source);
    rejects(&source.replace("a[2] = t", "a[2] = a[0]"));
}

#[test]
fn selection_sort_maintains_prefix_order_and_permutation() {
    let source = "fn sort(inout a:Slice<i64>)
        ens perm(a,old(a))
        ens forall k in 0..a.len-1 => a[k] <= a[k+1]
        eff {mem}
    {
        ghost let original:Seq<i64> = seq_view(a);
        let i = 0;
        while i < a.len
            inv 0 <= i && i <= a.len
            inv perm(a,original)
            inv forall j in 0..i => forall k in j..a.len => a[j] <= a[k]
            dec a.len-i
        {
            let m = i;
            let j = i+1;
            while j < a.len
                inv i < j && j <= a.len
                inv i <= m && m < j
                inv forall k in i..j => a[m] <= a[k]
                dec a.len-j
            {
                if a[j] < a[m] { m = j; }
                j = j+1;
            }
            let t = a[i];
            a[i] = a[m];
            a[m] = t;
            i = i+1;
        }
    }";
    proves(source);
    rejects(&source.replace("a[m] = t", "a[m] = 0"));
}

#[test]
fn ghost_sequence_choice_preserves_the_selected_contents() {
    let source = "fn f(view a:[i64;65], c:bool) {
        ghost let s:Seq<i64> = seq_view(a);
        if c { ghost s = seq_swap(s,0,1); }
        else { ghost s = seq_swap(s,0,2); }
        assert(perm(s,a));
        assert(!c || seq_get(s,0) == a[1]);
        assert(c || seq_get(s,0) == a[2]);
    }";
    proves(source);
    rejects(&source.replace("a[2]", "a[1]"));
}

#[test]
fn independent_requirements_supply_bounds_before_indexing() {
    for clauses in [
        "req forall j in 0..n => a[j] == j req n == 8",
        "req n == 8 req forall j in 0..n => a[j] == j",
    ] {
        let source = format!(
            "fn last(view a:[i64;8], n:i64) -> i64 {clauses}
                ens ret == 7 {{ assert(forall j in 0..8 => a[j] == j); ret a[7]; }}
            fn use_last(view b:[i64;8]) req forall j in 0..8 => b[j] == j {{
                let x = last(b, 8); assert(x == 7);
            }}"
        );
        proves(&source);
        rejects_goal(&source.replace("x == 7", "x == 6"), "x ==");
        rejects(&source.replace("n == 8", "n == 9"));
    }
}

#[test]
fn prefix_extension_survives_an_additional_assertion() {
    let source = "fn fill(inout a:[i64;8], n:i64) req n == 8
        ens forall j in 0..n => a[j] == j
    {
        let i = 0;
        while i < n
            inv 0 <= i && i <= n
            inv forall j in 0..i => a[j] == j
            dec n-i
        {
            a[i] = i;
            i = i+1;
        }
        assert(forall j in 0..8 => a[j] == j);
    }";
    proves(&source.replace("assert(forall j in 0..8 => a[j] == j);", ""));
    proves(source);
    rejects(&source.replace("0..8 => a[j] == j", "0..8 => a[j] == 1"));
}

#[test]
fn embedded_reads_and_whole_field_replacement_use_distinct_versions() {
    let source = "struct Row { cells:[i64;128] }
        fn f(inout row:Row, i:i64) -> i64
            req i >= 0
            ens ret == old(row.cells[i % 128])
            ens row.cells[i % 128] == 3
        {
            let saved = row.cells[i % 128];
            row.cells = [3;128];
            ret saved;
        }";
    proves(source);
    rejects(&source.replace("ret saved", "ret row.cells[i % 128]"));
}

#[test]
fn replacement_inside_a_loop_forgets_embedded_cells() {
    rejects(
        "struct Row { cells:[i64;256] }
        fn f(inout row:Row, n:i64) req 0 <= n && n <= 2
            req row.cells[0] == 1 ens row.cells[0] == 1
        {
            let i = 0;
            while i < n inv 0 <= i && i <= n dec n-i {
                row.cells = [9;256];
                i = i+1;
            }
        }",
    );
}

#[test]
fn explicit_vectors_count_duplicate_values_before_and_after_writes() {
    let source = "fn f(x:i64) req x != 9 {
        let a:[i64;4] = [x,9,x,3];
        let b:[i64;4] = [3,x,x,9];
        assert(perm(a,b));
        b[1] = 9;
        assert(!perm(a,b));
    }";
    proves(source);
    rejects_goal(&source.replace("!perm", "perm"), "perm(");
}

#[test]
fn ghost_sequence_lengths_and_reads_share_the_branch_guard() {
    let source = "fn f(c:bool) {
        ghost let s:Seq<i64> = seq_empty();
        if c { ghost s = seq_push(s,7); }
        else { ghost s = seq_push(seq_push(s,8),9); }
        assert(!c || seq_len(s) == 1);
        assert(c || seq_len(s) == 2);
        assert(!c || seq_get(s,0) == 7);
        assert(c || seq_get(s,1) == 9);
    }";
    proves(source);
    rejects_goal(&source.replace("== 9", "== 7"), "seq_get");
}

#[test]
fn overwritten_symbolic_stores_keep_the_order_of_remaining_writes() {
    let source = "fn f(xs:[i64;4], i:i64, j:i64)
        req i >= 0 && i < 4 && j >= 0 && j < 4
    {
        ghost let a:Seq<i64> = seq_view(xs);
        ghost let b:Seq<i64> = seq_set(seq_set(seq_set(seq_set(a,0,0),j,1),i,0),j,1);
        ghost let c:Seq<i64> = seq_set(seq_set(seq_set(seq_set(seq_set(seq_set(a,i,0),i,0),0,0),j,1),i,0),j,1);
        assert(perm(b,c));
    }";
    proves(source);
    rejects_goal(
        &source.replace(",i,0),j,1);\n        assert", ",j,1),i,0);\n        assert"),
        "perm",
    );
}

#[test]
fn overwrites_preserve_the_remaining_multiplicity_difference() {
    for index in [0, 1] {
        let source = format!(
            "fn test(a: [i64; 65]) -> i64
            req a[0] != a[1] {{
            let b = a
            b[0] = a[1]
            b[1] = a[0]
            b[{index}] = a[{index}]
            assert(!perm(a,b))
            ret 0
        }}"
        );
        proves(&source);
        rejects_goal(&source.replace("!perm", "perm"), "perm(");
    }
}

#[test]
fn overwrite_counts_follow_symbolic_index_aliases() {
    let source = "fn f(a:[i64;65], i:i64, j:i64)
        req 0 <= i && i < 65 && 0 <= j && j < 65 {
        let b = a;
        b[i] = a[j];
        b[j] = a[i];
        b[j] = a[j];
        assert(a[i] != a[j] || perm(a,b));
        assert(a[i] == a[j] || !perm(b,a));
    }";
    proves(source);
    rejects_goal(&source.replace("a[i] == a[j]", "i != j"), "perm(");
}

#[test]
fn sibling_stores_compare_duplicate_counts() {
    let source = "fn f(a:[i64;65], x:i64, y:i64) req x != y {
        let b = a;
        let c = a;
        b[0] = x; b[1] = y; b[2] = x;
        c[2] = y; c[1] = x; c[0] = y;
        assert(!perm(b,c));
        c[0] = x;
        assert(perm(b,c));
    }";
    proves(source);
}

#[test]
fn constant_array_literal_range_survives_self_and_in_range_stores() {
    for n in [34, 65, 256] {
        let vals = (0..n)
            .map(|k| ((k % 6) + 1).to_string())
            .collect::<Vec<_>>()
            .join(", ");
        let template = |extra: &str, hi: i64| {
            format!(
                "fn f(i: i64) req 0 <= i && i < {n} {{
                    let a: [i64; {n}] = [{vals}];
                    {extra}
                    let x = a[i];
                    assert(x >= 1 && x <= {hi});
                }}"
            )
        };
        proves(&template("", 6));
        proves(&template("a[1] = a[1];", 6));
        proves(&template("a[1] = 5;", 6));
        rejects(&template("a[1] = 7;", 6));
        rejects(&template("", 5));
    }
}

#[test]
fn precision_guarded_index() {
    let src = "fn sorted(view xs:Slice<i64>, n:i64) req n == xs.len
        req forall j in 0..n => (j + 1 < n ==> xs[j] <= xs[j+1]) {}";
    proves(src);
    proves(&src.replace("j + 1 < n ==>", "!(j + 1 < n) ||"));
    rejects(&src.replace("j + 1 < n", "j < n"));
}

#[test]
fn precision_slice_argument() {
    let src = "fn check(view xs:Slice<i64>) req forall i in 0..xs.len => xs[i] >= 0 {}
        fn test(view a:[i64;4]) req forall i in 0..4 => a[i] >= 0 {
            check(slice.from_array(a,0,4));
        }";
    proves(src);
    proves(&src.replace("slice.from_array(a,0,4)", "a.as_slice()"));
    rejects(&src.replace("a[i] >= 0", "a[i] >= -1"));
    proves(
        "fn check(view xs:Slice<i64>) req forall i in 0..xs.len => xs[i] >= 0 {}
        fn test() { let a:[i64;4] = [1,2,3,4]; check(slice.from_array(a,0,4)); }",
    );
}

#[test]
fn wave35_quantified_diagnostic() {
    let errors = diagnostics(
        "fn check(view xs:Slice<i64>, n:i64) -> i64 req 0 <= n && n <= xs.len
        ens forall j in 0..n => xs[j] == j * j { if n > 5 { ret 1; } ret 2; }",
    );
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(
        errors[0]
            .hint()
            .contains("retry with `--solver=z3` for nonlinear arithmetic"),
        "{errors:?}"
    );
}
