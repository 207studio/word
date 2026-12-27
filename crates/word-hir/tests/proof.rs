use word_ast::Program;
use word_hir::{build_hir, HirExprKind as E, HirNodeIndex, HirStmtKind as S, HirTy, HirVarRef};
use word_parse::{lexer::tokenize, Parser};

fn parse(src: &str) -> Program {
    Parser::new(tokenize(src).unwrap())
        .parse_program()
        .unwrap_or_else(|e| panic!("{e}\n{src}"))
}

fn reject(src: &str, code: &str) {
    let ast = parse(src);
    let hir = build_hir(&ast);
    assert!(
        hir.errors.iter().any(|e| e.code == code),
        "{src}\n{:?}",
        hir.errors
    );
    assert!(hir.validate_structure(&ast).is_err(), "{src}");
}

#[test]
fn proof_bindings_have_scoped_identity() {
    let ast = parse(
        "lemma fn show(x: i64) { assert(x == x); }
        fn f(x: i64) -> i64
        req forall x in 0..x => exists x in x..=x => x >= 0
        {
            ghost let saved: i64 = x;
            show(saved);
            assert(forall i in 0..saved => i < saved);
            if x > 0 { let saved = x; ret saved; }
            ret x;
        }",
    );
    let hir = build_hir(&ast);
    assert!(hir.errors.is_empty(), "{:?}", hir.errors);
    hir.validate_structure(&ast).unwrap();
    hir.validate_complete().unwrap();
    let f = &hir.fns[1];
    HirNodeIndex::for_fn(&ast.functions[1], f).unwrap();
    assert!(hir.fns[0].is_lemma);
    assert!(!f.is_lemma);
    let E::Quantifier {
        local, upper, body, ..
    } = &f.requires[0].kind
    else {
        panic!()
    };
    assert!(
        matches!(upper.kind, E::Var { res: HirVarRef::Local(id), .. } if id == f.params[0].local)
    );
    let E::Quantifier {
        local: inner,
        lower,
        body,
        ..
    } = &body.kind
    else {
        panic!()
    };
    assert!(matches!(lower.kind, E::Var { res: HirVarRef::Local(id), .. } if id == *local));
    assert_ne!(inner, local);
    assert_eq!(body.ty, HirTy::Bool);
    let S::GhostLet { local: ghost, .. } = f.body[0].kind else {
        panic!()
    };
    let S::Expr(e) = &f.body[1].kind else {
        panic!()
    };
    let E::Call { args, .. } = &e.kind else {
        panic!()
    };
    assert!(matches!(args[0].kind, E::Var { res: HirVarRef::Local(id), .. } if id == ghost));
}

#[test]
fn proof_values_do_not_escape() {
    for src in [
        "fn f() -> i64 { ghost let x: i64 = 1; ret x; }",
        "fn f(x: i64) -> i64 { ghost let x: i64 = x; ret x; }",
        "fn f() { ghost let x: i64 = 1; if true { x = 2; } }",
        "fn f() { ghost let x: bool = true; if x {} }",
        "fn f() { ghost let x: i64 = 1; let g = || x; }",
        "fn f() { ghost let a: i64 = 0; let g = || { let h = || a; ret h(); }; }",
        "fn f() { ghost let x: i64 = 1; let g = || { assert(x == 1); }; }",
        "fn f() { let x = exists i in 0..1 => true; }",
        "fn f() -> bool { ret forall i in 0..1 => true; }",
        "lemma fn p() {} fn f() { let x = p(); }",
        "lemma fn p() {} fn f() { let x = p; }",
        "lemma fn p() {} fn f() { ret p(); }",
        "fn f() { let x = assert(true); }",
        "fn f() { let x = map_has(1, 2); }",
        "fn f() { ghost let g: i64 = 1; g(); }",
        "lemma fn p() {} fn f() { let x = if true { p() } else { p() }; }",
        "fn f() { let x = if true { assert(true) } else { assert(true) }; }",
        "fn f() -> i64 { if true { ghost let x: i64 = 1; } ret x; }",
        "fn f() -> i64 req forall i in 0..2 => true { ret i; }",
    ] {
        reject(src, "E_PROOF_ESCAPE");
    }
}

#[test]
fn proof_calls_are_pure_through_nested_scopes_and_helpers() {
    for src in [
        "lemma fn p() eff { mem } {}",
        "lemma fn p(inout x: i64) {}",
        "lemma fn p() { let x = 1; if true { x = 2; } }",
        "lemma fn p() { io.print_i64(1); }",
        "fn f() { ghost let x: i64 = clock.now_ns(); }",
        "fn f() { assert(clock.now_ns() == 0); }",
        "struct Vec<T> { value: T } fn vec_at(xs: Vec<i64>, i: i64) -> i64 { ret 7; } fn f(xs: Vec<i64>) req vec_at(xs, 0) == 7 {}",
        "struct Vec<T> { value: T } fn std_collections__vec_at__i64(xs: Vec<i64>, i: i64) -> i64 { ret 7; } fn f(xs: Vec<i64>) req std_collections__vec_at__i64(xs, 0) == 7 {}",
        "struct HashMap<K, V> { k: K, v: V } fn f(m: HashMap<i64, bool>) req map_has(m, clock.now_ns()) {}",

        "fn f() req forall i in 0..clock.now_ns() => i > 0 {}",
        "fn bad() -> i64 eff { mem } { ret 3; } fn f() { ghost let x: i64 = bad(); }",
        "fn bad() -> i64 { let x = 0; x = 1; ret x; } fn wrap() -> i64 { ret bad(); } lemma fn p() { let x = wrap(); }",
        "fn bad() -> i64 { ret clock.now_ns(); } fn wrap() -> i64 { ret bad(); } fn f() { ghost let n: i64 = wrap(); }",
        "fn f() { let g = || 3; ghost let n: i64 = g(); }",
        "fn f() { ghost let x: i64 = if true { io.print_i64(1); 1 } else { 2 }; }",
    ] { reject(src, "E_PROOF_PURITY"); }
}

#[test]
fn proof_type_errors_are_fatal() {
    for src in [
        "lemma fn p() -> i64 { ret 1; }",
        "lemma fn p() { ret 1; }",
        "lemma fn p(x: i64) {} fn f() { p(true); }",
        "lemma fn p(x: i64) {} fn f() { p(); }",
        "fn f() { ghost let x: bool = 0; }",
        "fn f() { ghost let x: [i64; 1] = [1]; }",
        "fn f() { assert(0); }",
        "fn f() { assert(true, false); }",
        "fn f() req exists i in true..2 => true {}",
        "fn f() req forall i in 0..false => true {}",
        "fn f() req forall i in 0..1 => i {}",
        "fn f() req forall i in 0..1 => i && true {}",
        "fn f() req forall i in 0..1 => i < false {}",
        "fn f() { assert(map_has(1, 2)); }",
        "struct HashMap<K, V> { k: K, v: V } fn f(m: HashMap<bool, i64>) req map_has(m, true) == 1 {}",
        "struct HashMap<K, V> { k: K, v: V } fn f(m: HashMap<bool, i64>) req map_value(m, true) {}",
        "fn f() req (forall i in 0..2 => true) == 0 {}",
        "struct HashMap<K, V> { k: K, v: V } fn f(m: HashMap<bool, i64>) { assert(map_has(m, 1)); }",
        "struct Vec<T> { elem: T } fn f(xs: Vec<i64>) { assert(vec_at(xs, true) == 1); }",
    ] { reject(src, "E_PROOF_TYPE"); }
}

#[test]
fn local_collection_names_do_not_confer_standard_models() {
    for src in [
        "struct Vec<T> { elem: T } fn f(xs: Vec<i64>) req vec_at(xs, 0) == 1 {}",
        "struct HashMap<K, V> { k: K, v: V } fn f(m: HashMap<i64, i64>) req map_has(m, 0) {}",
        "struct HashMap<K, V> { k: K, v: V } fn f(m: HashMap<i64, i64>) req map_value(m, 0) == 1 {}",
    ] {
        reject(src, "E_PROOF_TYPE");
    }
}

#[test]
fn content_is_typed_in_contracts_ghosts_and_assertions() {
    let mut ast = parse(
        "struct Vec<T> { elem: T, len: i64 }
        struct HashMap<K, V> { key: K, value: V }
        fn f(xs: Vec<i64>, m: HashMap<bool, i64>)
        ens forall i in 0..old(xs.len) => vec_at(xs, i) == old(vec_at(xs, i))
        ens map_has(m, false) == old(map_has(m, false))
        ens map_value(m, true) == old(map_value(m, true))
        {
            ghost let n: i64 = map_value(m, true);
            assert(map_has(m, false) || vec_at(xs, 0) == n);
        }",
    );
    for decl in &mut ast.structs {
        decl.crate_name = "std-collections".into();
    }
    let hir = build_hir(&ast);
    assert!(hir.errors.is_empty(), "{:?}", hir.errors);
    hir.validate_complete().unwrap();
    hir.validate_structure(&ast).unwrap();
}

#[test]
fn ghost_collections_are_typed_without_a_library() {
    let ast = parse(
        "fn f(inout xs: Slice<i64>, ys: [i64; 3], i: i64)
        ens perm(xs, old(xs))
        ens xs[i] == old(xs[i])
        {
            ghost let before: Seq<i64> = seq_view(xs);
            ghost let a: Seq<i64> = seq_view(ys, 2);
            ghost let b: Seq<i64> = seq_push(seq_empty(), 1);
            ghost let c: Seq<i64> = seq_set(seq_swap(b, 0, 0), 0, 2);
            ghost let m: Map<bool, u8> = map_put(map_empty(), true, 4);
            ghost let v: u8 = map_get(m, true);
            ghost let w: u8 = map_get(map_del(map_put(map_empty(), v, 7), 1), v);
            ghost let u: u8 = seq_get(seq_push(seq_empty(), 7), 0);
            assert(seq_get(c, 0) == 2 && seq_len(seq_pop(c)) == 0);
            assert(seq_len(seq_empty()) == 0 && perm(a, seq_view(xs, 2)));
            assert(seq_get(seq_push(seq_empty(), true), 0));
            assert(perm(seq_empty(), seq_pop(seq_push(seq_empty(), true))));
            assert(map_get(map_put(map_empty(), 1, true), 1));
            assert(!map_has(map_del(m, true), true));
            assert(!map_has(map_empty(), false));
            while false inv perm(xs, before) {}
        }",
    );
    let hir = build_hir(&ast);
    assert!(hir.errors.is_empty(), "{:?}", hir.errors);
    hir.validate_complete().unwrap();
    hir.validate_structure(&ast).unwrap();
    let index = HirNodeIndex::for_fn(&ast.functions[0], &hir.fns[0]).unwrap();
    for (expr, h) in index.expressions() {
        let ty = h.ty.to_ast(&hir.defs);
        assert_eq!(
            HirTy::from_ast(&ty, "", &hir.defs, &hir.consts).unwrap(),
            h.ty
        );
        if let word_ast::ExprKind::Call { callee, .. } = &expr.kind {
            if callee != "old" {
                assert!(
                    matches!(&h.kind, E::Call { target: word_hir::HirCallTarget::Intrinsic(word_hir::IntrinsicKind::Other, name, _), .. } if name == callee)
                );
            }
        }
    }
}

#[test]
fn vector_views_and_structural_decreases_keep_the_parameter_type() {
    let mut ast = parse(
        "struct Vec<T> { elem: T }
        enum Tree { Leaf(i64) }
        fn f(view xs: Vec<bool>, t: Tree)
            ens perm(xs, old(xs))
            dec t
        {
            ghost let s: Seq<bool> = seq_view(xs);
            assert(perm(s, xs));
        }",
    );
    ast.structs[0].crate_name = "std-collections".into();
    let hir = build_hir(&ast);
    assert!(hir.errors.is_empty(), "{:?}", hir.errors);
    hir.validate_structure(&ast).unwrap();
    hir.validate_complete().unwrap();
    let f = &hir.fns[0];
    let dec = f.decreases.as_ref().unwrap();
    assert!(
        matches!(dec.kind, E::Var { res: HirVarRef::Local(id), .. } if id == f.params[1].local)
    );
    assert_eq!(dec.ty, f.params[1].ty);
}

#[test]
fn ghost_collection_boundaries_are_checked() {
    for source in [
        "fn f(xs: Slice<i64>) -> i64 { ret old(xs[0]); }",
        "fn f(xs: Slice<i64>) { while false inv old(xs[0]) == 1 {} }",
    ] {
        reject(source, "E_OLD_POSITION");
    }
    for source in [
        "fn f() { let s = seq_empty(); }",
        "fn f() { let m = map_empty(); }",
        "fn f() { ghost let m: Map<i64,i64> = map_empty(); let v = map_get(m, 1); }",
        "fn f(xs: Slice<i64>) -> bool { ret perm(xs, xs); }",
        "fn f(xs: Slice<i64>) { if seq_len(seq_view(xs)) == 0 {} }",
    ] {
        reject(source, "E_PROOF_ESCAPE");
    }
    for source in [
        "fn f() { ghost let s: Seq<bool> = seq_push(seq_empty(), 2); }",
        "fn f() { ghost let s: Seq<i64> = seq_empty(0); }",
        "fn f() { ghost let s: Seq<i64, bool> = seq_empty(); }",
        "fn f() { ghost let m: Map<i64> = map_empty(); }",
        "fn f() { ghost let s: Seq<[i64; 1]> = seq_empty(); }",
        "fn f() { ghost let m: Map<i64, bool> = map_put(map_empty(), true, 1); }",
        "fn f() { assert(map_get(seq_empty(), 1)); }",
        "fn f(xs: Slice<i64>) { assert(seq_len(xs) == 0); }",
        "fn f(xs: Slice<i64>) { assert(seq_len(seq_view(xs, false)) == 0); }",
        "fn f(xs: Slice<i64>, ys: [bool; 1]) ens perm(xs, ys) {}",
        "fn f(xs: Slice<i64>) ens old(xs[false]) == 0 {}",
        "fn f(xs: Slice<i64>) ens old(xs[0]) {}",
        "struct Vec<T> { v: T } fn f(xs: Vec<i64>) ens perm(xs, xs) {}",
    ] {
        reject(source, "E_PROOF_TYPE");
    }
    reject(
        "fn f() { assert(seq_len(seq_push(seq_empty(), clock.now_ns())) == 1); }",
        "E_PROOF_PURITY",
    );
    reject(
        "fn seq_len(x: i64) -> i64 { ret x; } fn f() { assert(seq_len(1) == 1); }",
        "E_PROOF_PURITY",
    );
}
