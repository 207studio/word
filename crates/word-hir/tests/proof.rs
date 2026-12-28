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
fn ghost_calls_infer_proof_binding_types() {
    let ast = parse(
        "ghost fn twice(n: i64) -> i64 { ret n + n; }
         ghost fn positive(n: i64) -> bool { ret n > 0; }
         fn f(n: i64) {
             ghost let g = twice(n);
             ghost let ok = positive(g);
             assert(ok == (g > 0));
         }",
    );
    let hir = build_hir(&ast);
    assert!(hir.errors.is_empty(), "{:?}", hir.errors);
    hir.validate_structure(&ast).unwrap();
    hir.validate_complete().unwrap();
    for (stmt, expected) in hir.fns[2].body.iter().zip([HirTy::I64, HirTy::Bool]) {
        let S::GhostLet { ty, .. } = &stmt.kind else {
            panic!()
        };
        assert_eq!(*ty, expected);
    }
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
        "struct Vec<T> { elem: T, len: i64, ghost items: Seq<T> = seq_empty() }
        struct HashMap<K, V> { key: K, value: V, ghost entries: Map<K,V> = map_empty() }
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
        decl.crate_name = "storage".into();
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
        "struct Vec<T> { elem: T } ghost model data: Seq<T> = seq_empty()
        enum Tree { Leaf(i64) }
        fn f(view xs: Vec<bool>, t: Tree)
            ens perm(xs, old(xs))
            dec t
        {
            ghost let s: Seq<bool> = seq_view(xs);
            assert(perm(s, xs));
        }",
    );
    ast.structs[0].crate_name = "storage".into();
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

fn checked(ast: &Program) -> word_hir::HirProgram {
    let hir = build_hir(ast);
    assert!(hir.errors.is_empty(), "{:?}", hir.errors);
    hir.validate_structure(ast).unwrap();
    hir.validate_complete().unwrap();
    hir
}

#[test]
fn ghost_functions_and_updates_preserve_types_and_identity() {
    let ast = parse(
        "ghost fn positive(x: i64) -> bool { ret x > 0; }
         struct Log<T> { len: i64, ghost items: Seq<T> = seq_empty() }
         inv positive(len) || seq_len(items) == 0
         fn push<T>(inout log: Log<T>, x: T)
         req positive(log.len)
         ens positive(log.len) && log.items == seq_push(old(log.items), x)
         {
             ghost let n: i64 = log.len;
             ghost n = n + 1;
             ghost log.items = seq_push(log.items, x);
             assert(positive(n));
             assert(false);
             while false inv positive(n) {}
         }",
    );
    let hir = checked(&ast);
    assert!(hir.fns[0].is_ghost && hir.fns[0].is_proof() && !hir.fns[0].is_lemma);
    assert_eq!(hir.structs[0].fields.len(), 1);
    assert!(hir.structs[0].models[0].is_ghost);
    let f = &hir.fns[1];
    let S::GhostLet {
        local,
        update: false,
        ..
    } = f.body[0].kind
    else {
        panic!()
    };
    assert!(matches!(f.body[1].kind,S::GhostLet{local:id, update:true, ..} if id==local));
    assert!(
        matches!(&f.body[2].kind,S::GhostLet{local:id, update:true, ty:HirTy::Seq(t), ..} if *id==f.params[0].local && **t == HirTy::TypeParam("T".into()))
    );
}

#[test]
fn proof_projections_follow_declared_models() {
    let mut ast = parse(
        "struct Entry { id: i64 }
         struct Store<A,B> { len: i64, ghost content: Map<B,A> = map_empty() }
         struct Wrapper { inner: Store<Entry,bool> }
         model contents: Map<bool,Entry> = inner.content
         struct List<T> { len: i64, ghost rows: Seq<T> = seq_empty() }
         fn read(view m: Wrapper, e: Entry, xs: List<Entry>)
         req map_has(m,true) && map_value(m,true) == e
         req map_empty() != m.contents && seq_empty() != xs.rows
         ens trusted_model(m.contents == old(m.contents))
         {
             ghost let a: Map<bool,Entry> = map_put_if_absent(m.contents, true, e);
             ghost a = map_update_at(a, false, e);
             assert(map_len_spec(a) == 2 && map_get(a, true) == vec_at(xs, 0));
             assert(seq_view(xs) == xs.rows);
             ghost let b: Seq<Slice<u8>> = seq_push(seq_empty(), \"x\");
             assert(seq_get(b, 0) == \"x\");
         }",
    );
    for s in &mut ast.structs {
        s.crate_name = "library".into();
    }
    ast.functions[0].crate_name = "consumer".into();
    let hir = checked(&ast);
    assert!(!hir.structs[2].models[0].is_ghost);
}

#[test]
fn payload_contracts_and_array_indices_are_typed() {
    let ast = parse(
        "enum Result<T> { Ok(T), Err(i64) }
         struct Buffer { len: i64, data: [i64; 4] }
         fn read(r: Buffer, i: i64) -> Result<i64>
         req r.data[i % 4] == r.data[i & 3]
         ens r.data[i & 3] == old(r.data[i % 4])
         ens match ret { Result::Ok(n) => n >= 0 && n <= r.len, Result::Err(_) => true }
         { ret Result::Ok(i); }",
    );
    let hir = checked(&ast);
    checked(&word_mono::elaborate_program(&ast).unwrap());
    let E::Match { arms, .. } = &hir.fns[0].ensures[1].kind else {
        panic!()
    };
    assert_eq!(arms[0].binding.as_ref().unwrap().2, HirTy::I64);
    for arms in [
        "R::A(n) => true",
        "R::A(n) => n, R::B => false",
        "R::A(n) => n && true, R::B => false",
        "R::A(n) => true, R::C => false",
        "Other::A(n) => true, R::B => false",
    ] {
        reject(
            &format!("enum R {{ A(i64), B }} fn f(r: R) req match r {{ {arms} }} {{}}"),
            "E_PROOF_TYPE",
        );
    }
}

#[test]
fn proof_functions_and_fields_do_not_escape() {
    for src in [
        "ghost fn g() -> bool { ret true; } fn f() -> bool { ret g(); }",
        "ghost fn g() -> bool { ret true; } fn f() { let p = g; }",
        "ghost fn g() -> bool { ret true; } fn consume_fn(x:i64) {} fn f() { consume_fn(g); }",
        "ghost fn g() -> bool { ret true; } fn f() { if g() {} }",
        "struct S { x:i64, ghost n:i64=0 } fn f(s:S) -> i64 {ret s.n;}",
        "struct S { x:i64 } model n:i64=x fn f(inout s:S) {s.n = 2;}",
        "fn f() { let b = trusted_model(true); }",
        "fn f() { ghost let m: Map<i64,bool> = map_empty(); let n = map_len_spec(m); }",
        "fn f() { ghost let n:i64=0; if true { let n = 0; ghost n = 1; } }",
        "fn f() { ghost missing = 1; }",
        "fn f() { ghost let x:i64=0; let g = || { ghost x = 1; ret 1; }; }",
    ] {
        reject(src, "E_PROOF_ESCAPE");
    }
    for src in [
        "ghost fn g(inout x:i64) -> bool { ret true; }",
        "ghost fn g() -> i64 { ret clock.now_ns(); }",
        "fn inner() -> i64 { let n=0; n=1; ret n; } ghost fn g() -> i64 { ret inner(); }",
        "resource R [Open] ghost fn g(view r: R@Open) -> bool { ret true; }",
        "struct S { x:i64 } inv clock.now_ns() > 0",
        "fn f() { ghost let n:i64=0; ghost n = clock.now_ns(); }",
        "fn map_len_spec(x:i64) -> i64 {ret x;} fn f() req map_len_spec(1) == 1 {}",
        "fn old(x:i64) -> i64 {ret x;} fn f(x:i64) ens old(x)==x {}",
    ] {
        reject(src, "E_PROOF_PURITY");
    }
}

#[test]
fn ghost_writes_require_a_writable_local_base_and_mutable_model() {
    for body in [
        "fn f(view s:S) { ghost s.n = 1; }",
        "fn f(inout s:S) { ghost s.x = 1; }",
        "fn f(inout s:S) { ghost s.y = 1; }",
        "fn f(inout s:S) { let view t = s; ghost t.n = 1; }",
        "struct Outer { inner: view S } fn f(inout s:Outer) { ghost s.inner.n = 1; }",
    ] {
        reject(
            &format!("struct S {{ x:i64, ghost n:i64 = 0 }} model y:i64 = n {body}"),
            "E_PROOF_ESCAPE",
        );
    }
    let mut ast = parse("struct S {x:i64, ghost n:i64 = 0} fn f(inout s:S) { ghost s.n = 1; }");
    checked(&ast);
    ast.structs[0].crate_name = "elsewhere".into();
    assert!(build_hir(&ast)
        .errors
        .iter()
        .any(|e| e.code == "E_PROOF_ESCAPE"));
}

#[test]
fn proof_models_require_unambiguous_compatible_types() {
    for name in ["Seq", "Map"] {
        let mut ast = parse("fn f() { ghost let s: Seq<i64> = seq_empty(); }");
        let word_ast::StmtKind::GhostLet { ty, .. } = &mut ast.functions[0].body[0].kind else {
            panic!()
        };
        *ty = word_ast::Type::Generic {
            name: name.into(),
            args: vec![],
        };
        assert!(build_hir(&ast)
            .errors
            .iter()
            .any(|e| e.code == "E_PROOF_TYPE"));
    }
    for src in [
        "struct S { x:i64, ghost a:Seq<i64> = seq_empty(), ghost b:Seq<i64> = seq_empty() } fn f(s:S) req vec_at(s,0) == 0 {}",
        "struct S { x:i64, ghost a:Seq<bool> = seq_empty() } fn f(s:S) req vec_at(s,0) == 0 {}",
        "struct S { x:i64, ghost a:Seq<bool> = seq_empty() } model b:Seq<i64> = a",
        "struct S { x:i64, ghost a:Seq<bool> = seq_empty() } fn f(inout s:S) { ghost s.a = seq_push(s.a,1); }",
        "struct S { x:i64 } inv x",
        "ghost fn g() -> bool {ret 1;}",
        "ghost fn g() -> bool {}",
        "ghost fn g(v:bool) -> bool { if v { ret true; } }",
        "struct S { x:bool } ghost fn g() -> S { ret S {x: 2}; }",
        "enum E { A(bool) } ghost fn g() -> E { ret E::A(2); }",
        "ghost fn g(x:Seq<i64>) -> i64 { ret x as i64; }",
        "ghost fn g(x:bool) -> bool {ret x;} fn f() req g(3) {}",
        "fn f() ens trusted_model(1) {}",
        "fn f() { ghost let a:Map<bool,i64> = map_update_at(map_empty(),1,1); }",
        "fn f() { ghost let a:Map<bool,i64> = map_put_if_absent(map_empty(),true,false); }",
        "fn f() { assert(map_len_spec(seq_empty()) == 1); }",
        "fn f() { ghost let a:Seq<bool> = seq_empty(); ghost let b:Seq<i64> = seq_empty(); assert(a == b); }",
    ] {reject(src,"E_PROOF_TYPE");}
}

#[test]
fn generic_proof_calls_and_runtime_homonyms_are_distinct() {
    let ast = parse(
        "struct Bag<T> { x:T, ghost rows: Seq<T> = seq_empty() }
         struct Table<K,V> { k:K, v:V, ghost entries: Map<K,V> = map_empty() }
         fn vec_at<T>(view b:Bag<T>, i:i64) -> view T eff { mem } { ret b.x; }
         fn map_get<K,V>(view m: Table<K,V>, k:K) -> V { ret m.v; }
         ghost fn first(view b:Bag<bool>) -> bool { ret vec_at(b,0); }
         ghost fn head<T>(a: Seq<T>) -> T { ret seq_get(a, 0); }
         ghost fn identity<K,V>(a: Map<K,V>) -> Map<K,V> { ret a; }
         fn f(b:Bag<bool>, m:Table<i64,bool>) -> bool
         req vec_at(b,0) == seq_get(b.rows,0)
         req seq_get(b.rows,0) == head(b.rows)
         req first(b)
         ens map_get(identity(m.entries),1) == ret
         { ret vec_at(b,0) && map_get(m,1); }",
    );
    let hir = checked(&ast);
    checked(&word_mono::elaborate_program(&ast).unwrap());
    let f = hir.fns.last().unwrap();
    let index = HirNodeIndex::for_fn(ast.functions.last().unwrap(), f).unwrap();
    for (name, canonical) in [("vec_at", "seq_get"), ("map_get", "map_get")] {
        let targets = index
            .expressions()
            .filter_map(|(a, h)| match (&a.kind, &h.kind) {
                (word_ast::ExprKind::Call { callee, .. }, E::Call { target, .. })
                    if callee == name =>
                {
                    Some(target)
                }
                _ => None,
            })
            .collect::<Vec<_>>();
        assert!(targets
            .iter()
            .any(|t| matches!(t, word_hir::HirCallTarget::Intrinsic(_, id, _) if id == canonical)));
        assert!(targets
            .iter()
            .any(|t| matches!(t, word_hir::HirCallTarget::Direct(..))));
    }
}

#[test]
fn local_runtime_read_homonyms_cannot_shadow_proof_reads() {
    for alias in ["vec_at", "map_get"] {
        let local = format!("let {alias} = |x:i64| x;");
        let ast = parse(&format!("fn check() -> i64 {{ {local} ret {alias}(7); }}"));
        checked(&word_mono::elaborate_program(&ast).unwrap());
        reject(
            &format!("fn check() {{ {local} assert({alias}(7) == 7); }}"),
            "E_PROOF_PURITY",
        );
    }
}

#[test]
fn proof_reads_preserve_receiver_and_shadow_checks() {
    let models = "struct Rows<T> { n:i64, item:T } model items:Seq<T> = trusted_model(n)
        struct Store<K,V> { n:i64 } model entries:Map<K,V> = trusted_model(n)";
    let check = "fn check(view v:Rows<bool>, view m:Store<bool,i64>)";
    let valid = format!(
        "{models} {check}
        req seq_get(v.items,0) == vec_at(v,0)
        req map_has(m,true) == map_has(m.entries,true)
        ens map_value(m,true) == map_get(m.entries,true) {{}}"
    );
    let ast = parse(&valid);
    checked(&ast);
    checked(&word_mono::elaborate_program(&ast).unwrap());
    for expr in [
        "vec_at(v.items,0)",
        "seq_get(v,0)",
        "map_value(m.entries,true) == 1",
        "map_get(m,true) == 1",
        "map_has(m,0)",
    ] {
        reject(&format!("{models} {check} req {expr} {{}}"), "E_PROOF_TYPE");
    }
    for shadow in [
        "fn vec_at<T>(view r:Rows<T>, i:i64) -> T { ret r.item; }",
        "fn map_get<K,V>(view s:Store<K,V>, k:i64) -> i64 { ret k; }",
        "fn map_get<K,V>(s:Store<K,V>, k:K) -> K { ret k; }",
        "fn seq_get<T>(view r:Rows<T>, i:i64) -> view T { ret r.item; }",
    ] {
        let src = format!("{shadow} {valid}");
        reject(&src, "E_PROOF_PURITY");
        assert!(
            word_mono::elaborate_program(&parse(&src))
                .unwrap_err()
                .contains("E_PROOF_PURITY"),
            "{src}"
        );
    }
}

#[test]
fn model_extent_overload_and_embedded_array_lengths() {
    let ast = parse(
        "struct Ring<T> { data: [T; 8], n:i64 }
         model contents: Seq<T> = trusted_model(n)
         inv n <= data.len
         struct Index { count:i64 }
         model entries: Map<bool,i64> = trusted_model(count)
         fn length(r:Ring<i64>, i:i64) -> i64
         ens ret == r.data.len && r.data[i & 7] == old(r.data[i % 8])
         { ret r.data.len; }",
    );
    let hir = checked(&ast);
    for decl in &hir.structs {
        let model = &decl.models[0];
        assert_eq!(model.expr.as_ref().unwrap().ty, model.ty);
    }
    reject(
        "struct S { n:bool } model a:Seq<i64> = trusted_model(n)",
        "E_PROOF_TYPE",
    );
}

#[test]
fn computed_collection_models_preserve_linear_instance_types() {
    let ast = parse(
        "resource R [Open]
         struct Handle { r:R@Open }
         enum Item { One(Handle), Many(Rows<Item>) }
         struct Rows<T> { n:i64 } model items:Seq<T> = trusted_model(n)
         struct Table<V> { n:i64 } model entries:Map<i64,V> = trusted_model(n)
         fn check(view xs:Rows<Handle>, view m:Table<Item>, view h:Handle, view i:Item)
         req same_value(seq_get(xs.items,0), h)
         req same_value(map_get(m.entries,0), i) {}",
    );
    checked(&ast);
    checked(&word_mono::elaborate_program(&ast).unwrap());
}

#[test]
fn specialized_model_contracts_preserve_resource_identity() {
    let ast = parse(
        "resource R [Open]
         struct Rows<T> { n:i64 } model items:Seq<T> = trusted_model(n)
         fn append<T>(inout xs:Rows<T>, own value:T)
             ens xs.items == seq_push(old(xs.items), old(value)) {}
         fn run(inout xs:Rows<R@Open>, own r:R@Open) { append(xs, r); }",
    );
    checked(&ast);
    checked(&word_mono::elaborate_program(&ast).unwrap());
    reject(
        "resource R [Open] fn f(view r:R@Open) { ghost let a:Seq<R@Open> = seq_push(seq_empty(), r); }",
        "E_PROOF_PURITY",
    );
}

#[test]
fn linear_elements_remain_unavailable_to_ghost_storage() {
    let types = "resource R [Open] struct Handle { r:R@Open }";
    for body in [
        "struct S { n:i64 } model items:Seq<Handle> = trusted_model(n)",
        "fn f() { ghost let xs:Seq<Handle> = seq_empty(); }",
        "fn f() { ghost let m:Map<i64,Handle> = map_empty(); }",
        "struct Rows<T> { n:i64 } model items:Seq<T> = trusted_model(n)
         fn f(view xs:Rows<Handle>) { ghost let h:Handle = seq_get(xs.items,0); }",
        "struct Rows<T> { n:i64 } model items:Seq<T> = trusted_model(n)
         fn f(view xs:Rows<Handle>) req same_value(seq_get(xs.items,0), 1) {}",
    ] {
        reject(&format!("{types} {body}"), "E_PROOF_TYPE");
    }
    reject(
        &format!("{types} ghost fn f(view x:Handle) -> bool {{ ret true; }}"),
        "E_PROOF_PURITY",
    );
    let ast = parse(&format!(
        "{types} struct Rows<T> {{ n:i64, ghost items:Seq<T> = trusted_model(n) }}
         fn f(view xs:Rows<Handle>) {{}}"
    ));
    let specialized = word_mono::elaborate_program(&ast).unwrap();
    let hir = build_hir(&specialized);
    assert!(hir.errors.iter().any(|e| e.code == "E_PROOF_TYPE"));
}

#[test]
fn aggregate_proof_terms_preserve_model_and_payload_types() {
    let decls = "enum Option<T> { None, Some(T) }
        struct String { bytes: Slice<u8> } model contents: Seq<u8> = seq_view(bytes)
        struct Record { x: String }
        struct Rows<T> { n:i64 } model items: Seq<T> = trusted_model(n)
        struct Store<K,V> { n:i64 } model entries: Map<K,V> = trusted_model(n)";
    let ast = parse(&format!(
        "{decls}
        fn get(view xs: Rows<Record>, i:i64, r:Record) -> Record
        ens ret == seq_get(xs.items, i)
        ens ret.x == seq_get(xs.items, i).x
        {{ ret r; }}
        fn read(view m: Store<String, String>, k:String) -> Option<String>
        ens trusted_model(ret == Option::Some(map_value(m,k)))
        ens ret == Option::Some(old(map_value(m,k)))
        {{ ret Option::None; }}
        fn check(view xs:Rows<String>, x:String)
        {{ assert(seq_get(xs.items, 0) == x); assert(seq_get(xs.items, 0) != x); }}"
    ));
    checked(&ast);
    checked(&word_mono::elaborate_program(&ast).unwrap());
    for ens in [
        "ret == seq_get(xs.items, 0)",
        "ret == Option::Some(old(map_value(m,1)))",
        "seq_get(xs.items,0).x == 0",
        "ret == Option::Some(map_value(m,1))",
        "ret == Option::Missing",
    ] {
        reject(&format!("{decls} fn f(view xs:Rows<Record>, view m: Store<i64,Record>) -> Option<String> ens {ens} {{ ret Option::None; }}"), "E_PROOF_TYPE");
    }
}

#[test]
fn map_lookup_accepts_only_matching_immutable_key_projections() {
    let decls = "struct Key<T> { data:Slice<i64>, tag:T } model key items:Seq<i64> = seq_view(data)
        struct Table<K> { n:i64 } model entries:Map<K,i64> = trusted_model(n)";
    let ast = parse(&format!(
        "{decls}
        fn lookup(view t:Table<Key<i64>>, view k:Slice<i64>) -> i64
        req map_has(t,k) && map_has(t.entries,k)
        ens ret == map_value(t,k) && ret == map_get(t.entries,k)
        ens map_del(t.entries,k) == map_empty() {{ ret 0; }}"
    ));
    checked(&ast);
    checked(&word_mono::elaborate_program(&ast).unwrap());
    for expr in [
        "map_has(t,b)",
        "map_value(t,b) == 1",
        "map_get(t.entries,b) == 1",
        "map_del(t.entries,b) == map_empty()",
        "map_put(t.entries,k,1) == map_empty()",
    ] {
        reject(
            &format!(
                "{decls} fn f(view t:Table<Key<i64>>, k:Slice<i64>, b:Slice<bool>) req {expr} {{}}"
            ),
            "E_PROOF_TYPE",
        );
    }
    for key in [
        "struct K { data:Slice<i64> } model items:Seq<i64> = seq_view(data)",
        "struct K { n:i64, ghost items:Seq<i64> = seq_empty() }",
        "struct K { n:i64 } model a:Seq<i64> = trusted_model(n) model b:Seq<i64> = trusted_model(n)",
    ] {
        reject(&format!("{decls} {key} fn f(view t:Table<K>, k:Slice<i64>) req map_has(t,k) {{}}"), "E_PROOF_TYPE");
    }
}

#[test]
fn key_models_require_one_scalar_projection_or_sequence() {
    let mut ast = parse(
        "struct Bytes { ghost items:Seq<u8> }
         struct K { bytes:Bytes, n:i64 }
         model key units:Seq<u8> = bytes.items
         model size:i64 = n
         struct Flags { data:Slice<bool> } model key flags:Seq<bool> = seq_view(data)
         struct Item { id:u32, metadata:i64 } model key identity:u32 = id
         struct Info { enabled:bool }
         struct Group { info:Info } model key active:bool = info.enabled",
    );
    let hir = checked(&ast);
    ast.structs[1].models[0].is_key = false;
    assert!(hir.validate_structure(&ast).is_err());
    ast.structs[0].models[0].is_key = true;
    assert!(build_hir(&ast)
        .errors
        .iter()
        .any(|e| e.code == "E_PROOF_TYPE"));
    for src in [
        "struct K {} model key a:i64 = 1",
        "struct K { x:i64 } model key a:i64 = x - x",
        "struct K { x:f64 } model key a:f64 = x",
        "struct K {} model key a:Map<i64,bool> = map_empty()",
        "struct K {} model key a:Seq<f64> = seq_empty()",
        "struct K {} model key a:Seq<K> = seq_empty()",
        "struct K<T> {} model key a:Seq<T> = seq_empty()",
        "struct K {} model key a:Seq<u8> = seq_empty() model key b:Seq<u8> = seq_empty()",
        "struct K {} model key a:Seq<u8> = seq_empty() model b:Seq<bool> = seq_empty()",
        "struct K { ghost b:Map<i64,bool> } model key a:Seq<u8> = seq_empty()",
    ] {
        reject(src, "E_PROOF_TYPE");
    }
    for write in ["k.units = seq_empty()", "ghost k.units = seq_empty()"] {
        reject(
            &format!(
                "struct K {{ data:Slice<u8> }} model key units:Seq<u8> = seq_view(data)
                      fn f(inout k:K) {{ {write}; }}"
            ),
            "E_PROOF_ESCAPE",
        );
    }
}

#[test]
fn interface_contracts_check_every_implementation() {
    let numeric =
        "iface Measure { fn measure(view self) -> i64 req self >= 0 ens ret == self * self; }
        impl Measure for i64 { fn measure(view self) -> i64 { ret 1; } }";
    checked(&parse(numeric));
    reject(
        &format!("{numeric} impl Measure for bool {{ fn measure(view self) -> i64 {{ ret 0; }} }}"),
        "E_PROOF_TYPE",
    );
    let fields = "struct A { n:i64 }
        iface Read { fn read(view self) -> i64 ens ret == old(self.n); }
        impl Read for A { fn read(view self) -> i64 { ret self.n; } }";
    checked(&parse(fields));
    reject(&format!("{fields} struct B {{ n:bool }} impl Read for B {{ fn read(view self) -> i64 {{ ret 0; }} }}"), "E_PROOF_TYPE");
}

#[test]
fn proof_errors_preserve_contract_context() {
    reject(
        "struct S { n:i64 } inv missing > 0",
        "E_CONTRACT_UNDECIDABLE",
    );
    reject(
        "fn f() -> i64 ens missing == missing { ret 0; }",
        "E_POSTCOND_UNPROVEN",
    );
    reject(
        "struct S { n:i64 } fn f(s:S) ens old(s) + 1 == 0 {}",
        "E_OLD_POSITION",
    );
    reject(
        "enum E { A(i64), B } fn f(e:E) ens e < E::B {}",
        "E_TYPE_MISMATCH",
    );
    reject("fn f() { assert(missing == missing); }", "E_PROOF_TYPE");
    reject("struct S { n:i64, ghost g:i64 = g }", "E_PROOF_TYPE");
    reject(
        "struct S { n:i64, ghost g:i64 = value } model value:i64 = g",
        "E_PROOF_TYPE",
    );
    reject(
        "struct S<T> { n:T } model value:i64 = value",
        "E_PROOF_TYPE",
    );
}

#[test]
fn generic_invariant_operands_must_hold_for_all_instances() {
    let source = "opaque struct Positive<T> { n:T } inv n > 0 fn read(view p:Positive<i64>) -> i64 { ret p.n; }";
    checked(&parse(source));
    reject(
        &format!("{source} fn invalid(view p:Positive<bool>) {{}}"),
        "E_PROOF_TYPE",
    );
    reject(
        &format!("{source} fn invalid() {{ let x:Positive<bool> = Positive {{ n:true }}; }}"),
        "E_PROOF_TYPE",
    );
}
