use word_ast::{
    BinOp, BoundLit, ExprKind, Program, RefinementKind, RefinementLifetime, SourceSnapshot,
    StmtKind, Type,
};
use word_hir::hir::Subject;
use word_hir::{
    build_hir, DefKind, HirExpr, HirExprKind, HirNodeIndex, HirProgram, HirStmtKind, HirTy,
    HirVarRef,
};
use word_parse::{lexer, Parser};

fn parse(src: &str) -> Program {
    Parser::new(lexer::tokenize(src).unwrap())
        .parse_program_raw()
        .unwrap()
}

fn complete(p: &Program) -> HirProgram {
    let hir = build_hir(p);
    hir.validate_complete().unwrap();
    hir.validate_structure(p).unwrap();
    hir
}

fn binary(expr: &HirExpr, expected: BinOp) -> (&HirExpr, &HirExpr) {
    let HirExprKind::BinOp(op, l, r) = &expr.kind else {
        panic!("{expr:?}")
    };
    assert_eq!(*op, expected);
    (l, r)
}

fn upper(expr: &HirExpr) -> &HirExpr {
    binary(binary(expr, BinOp::And).1, BinOp::Lt).1
}

fn variable(e: &HirExpr) -> HirVarRef {
    let HirExprKind::Var { res, .. } = e.kind else {
        panic!("{e:?}")
    };
    res
}

#[test]
fn parameter_return_and_shadowed_local_bind_distinct_subjects() {
    let program = parse("fn f(v: i64, x: i64{0..v}) -> i64{0..v} { let v: i64{0..v} = x; ret v; }");
    let hir = complete(&program);
    let f = &hir.fns[0];
    let HirStmtKind::Let {
        local, refinement, ..
    } = &f.body[0].kind
    else {
        panic!()
    };
    for (expr, expected) in [
        (&f.params[1].refinement, Subject::Param(f.params[1].local)),
        (&f.ret_refinement, Subject::Return(f.def_id)),
        (refinement, Subject::Binding(*local)),
    ] {
        let expr = expr.as_ref().unwrap();
        let (left, right) = binary(expr, BinOp::And);
        for value in [binary(left, BinOp::Le).1, binary(right, BinOp::Lt).0] {
            assert!(matches!(value.kind, HirExprKind::RefSubject(id) if id == expected));
        }
        assert_eq!(variable(upper(expr)), HirVarRef::Local(f.params[0].local));
        let key = hir.refinements.key(f.def_id, expected).unwrap();
        assert_eq!(hir.refinements.get(key).unwrap()[0].subject, expected);
    }
}

#[test]
fn alias_conjuncts_retain_written_bounds_and_free_predicate_semantics() {
    let src = SourceSnapshot::new(9, "type Small = i64{0..=100}; type Positive = Small{v > 0}; fn f(v: i64, x: Positive{1..v}) -> Positive { ret x; }");
    let mut parser = Parser::from_snapshot(&src).unwrap();
    let program = parser.parse_program_raw().unwrap();
    let hir = complete(&program);
    let table = parser.origins().unwrap();
    let alias = hir.defs.lookup(DefKind::TypeAlias, "", "Small").unwrap();
    let original = program.type_aliases[0]
        .refinement
        .as_ref()
        .unwrap()
        .range_spec()
        .unwrap()
        .origin;
    assert_eq!(
        hir.refinements.key(alias, Subject::AliasParam),
        Some(&original)
    );
    let f = &hir.fns[0];
    let param = Subject::Param(f.params[1].local);
    let key = hir.refinements.key(f.def_id, param).unwrap();
    let origins = hir.refinements.get(key).unwrap();
    assert_eq!(origins.len(), 3);
    assert!(origins.iter().all(|o| o.subject == param));
    for (i, bounds) in [(0, ["0", "100"]), (2, ["1", "v"])] {
        let origin = &origins[i];
        assert_eq!(origin.kind, RefinementKind::Range);
        assert_eq!(origin.lifetime, RefinementLifetime::Persistent);
        let texts: Vec<_> = origin
            .bound_nodes
            .iter()
            .map(|k| src.slice(table.range(k).unwrap()).unwrap())
            .collect();
        assert_eq!(texts, bounds);
    }
    assert_eq!(origins[1].kind, RefinementKind::Predicate);
    assert_eq!(origins[1].lifetime, RefinementLifetime::Once);
    let (alias, range) = binary(f.params[1].refinement.as_ref().unwrap(), BinOp::And);
    let predicate = binary(alias, BinOp::And).1;
    assert_eq!(
        variable(binary(predicate, BinOp::Gt).0),
        HirVarRef::Local(f.params[1].local)
    );
    assert_eq!(variable(upper(range)), HirVarRef::Local(f.params[0].local));
    let returned = binary(f.ret_refinement.as_ref().unwrap(), BinOp::And).1;
    assert_eq!(variable(binary(returned, BinOp::Gt).0), HirVarRef::Ret);
    let ret = hir
        .refinements
        .key(f.def_id, Subject::Return(f.def_id))
        .unwrap();
    assert_eq!(
        hir.refinements.get(ret).unwrap()[0].bound_nodes,
        origins[0].bound_nodes
    );
}

#[test]
fn fixed_width_literals_preserve_the_full_domain_and_runtime_type() {
    for (name, ty) in [
        ("u8", HirTy::U8),
        ("i8", HirTy::I8),
        ("u16", HirTy::U16),
        ("i16", HirTy::I16),
        ("u32", HirTy::U32),
        ("i32", HirTy::I32),
        ("u64", HirTy::U64),
        ("i64", HirTy::I64),
    ] {
        let (min, max) = ty.to_ast(&Default::default()).int_bounds().unwrap();
        let program = parse(&format!(
            "fn f(x: {name}{{{min}..={max}}}) -> {name}{{0..=0}} {{ ret 0; }}"
        ));
        let hir = complete(&program);
        let f = &hir.fns[0];
        assert_eq!(f.params[0].ty, ty);
        assert_eq!(f.ret_ty, ty);
        let (l, r) = binary(f.params[0].refinement.as_ref().unwrap(), BinOp::And);
        let lower = binary(l, BinOp::Le).0;
        let upper = binary(r, BinOp::Le).1;
        assert_eq!(lower.ty, ty);
        assert_eq!(upper.ty, ty);
        assert!(matches!(lower.kind, HirExprKind::Int(n) if i128::from(n)==min));
        if max > i128::from(i64::MAX) {
            assert!(matches!(upper.kind, HirExprKind::SpecInt(BoundLit(n)) if n == max));
        } else {
            assert!(matches!(upper.kind, HirExprKind::Int(n) if i128::from(n)==max));
        }
    }
}

#[test]
fn dependent_bounds_accept_only_earlier_fixed_integers_visible_lengths_and_models() {
    let valid = parse("opaque struct Buf { cap: u32 } model room: u32 = cap
        fn read(view xs: Slice<i64>, b: Buf, i: i64{0..xs.len}, j: u32{0..b.room}) -> i64 { ret i; }");
    let hir = complete(&valid);
    for (i, ty) in [(2, HirTy::I64), (3, HirTy::U32)] {
        let bound = upper(hir.fns[0].params[i].refinement.as_ref().unwrap());
        assert_eq!(bound.ty, ty);
        let HirExprKind::FieldAccess(base, _) = &bound.kind else {
            panic!()
        };
        assert_eq!(
            variable(base),
            HirVarRef::Local(hir.fns[0].params[i - 2].local)
        );
    }
    for src in [
        "fn f(x: i64{0..x}) {}",
        "fn f(x: i64{0..y}, y: i64{0..x}) {}",
        "fn f(x: i64{0..y}, y: i64) {}",
        "fn f(x: i64{0..xs.len}, view xs: Slice<i64>) {}",
        "fn f(view xs: Slice<i64>, x: i64{0..xs.ptr}) {}",
        "fn f(xs: [i64; 2], x: i64{0..xs.len}) {}",
        "fn f(n: bool, x: i64{0..n}) {}",
        "fn f(n: usize, x: i64{0..n}) {}",
        "fn f() { let i: i64{0..i} = 0; }",
        "fn f() { let i: i64{0..n} = 0; let n = 3; }",
        "fn n() -> i64 { ret 2; } fn f(x: i64{0..n}) {}",
        "struct Buf { len: i64 } fn f(b: Buf, x: i64{0..b.len}) {}",
        "opaque struct Buf { cap: i64 } model ready: bool = cap > 0 fn f(b: Buf, x: i64{0..b.ready}) {}",
    ] {
        let program = parse(src);
        let hir = build_hir(&program);
        assert_eq!(hir.validate_structure(&program).unwrap_err().code,"E_RANGE_BOUND","{src}");
        assert!(hir.validate_complete().is_err());
    }
}

#[test]
fn integer_constants_fold_before_width_and_emptiness_checks() {
    for (value, code) in [
        ("-1", "E_RANGE_BOUND"),
        ("0", "E_RANGE_EMPTY"),
        ("256", "E_RANGE_BOUND"),
    ] {
        let program = parse(&format!("const N: i64 = {value}; fn f(x: u8{{0..N}}) {{}}"));
        assert_eq!(
            build_hir(&program)
                .validate_structure(&program)
                .unwrap_err()
                .code,
            code
        );
    }
    let mut p = parse("pub const N: i64 = 2 + 3; fn f(x: u8{0..other::N}) {}");
    p.consts[0].crate_name = "other".into();
    let hir = complete(&p);
    let id = hir.defs.lookup(DefKind::Const, "other", "N").unwrap();
    assert_eq!(
        variable(upper(hir.fns[0].params[0].refinement.as_ref().unwrap())),
        HirVarRef::Const(id)
    );
}

#[test]
fn malformed_runtime_and_type_placement_fail_at_the_validation_boundary() {
    let mut program = parse("fn f(x: u64{0..=18446744073709551615}) -> u64 { ret x; }");
    let pred = program.functions[0].params[0].refinement.clone().unwrap();
    let ExprKind::BinOp(_, _, hi) = &pred.kind else {
        panic!()
    };
    let ExprKind::BinOp(_, subject, wide) = &hi.kind else {
        panic!()
    };
    let mut invalid = wide.clone();
    invalid.kind = ExprKind::SpecInt(BoundLit(i128::from(u64::MAX) + 1));
    for node in [subject, &invalid] {
        let mut runtime = program.clone();
        let mut constant = parse("const N: u64 = 1;");
        constant.consts[0].value = *node.clone();
        assert_eq!(
            build_hir(&constant)
                .validate_structure(&constant)
                .unwrap_err()
                .code,
            "E_RANGE_SPEC"
        );
        runtime.functions[0].body[0].kind = StmtKind::Return(*node.clone());
        let hir = build_hir(&runtime);
        assert_eq!(
            hir.validate_structure(&runtime).unwrap_err().code,
            "E_RANGE_SPEC"
        );
    }
    program.functions[0].params[0].ty = Type::Usize;
    assert_eq!(
        build_hir(&program)
            .validate_structure(&program)
            .unwrap_err()
            .code,
        "E_RANGE_TYPE"
    );
}

#[test]
fn mirror_rejects_swapped_subjects_and_wide_literals() {
    let p = parse("fn f(a: u64, b: u64{0..=18446744073709551615}) {}");
    for bad in [
        HirExprKind::RefSubject(Subject::Param(word_hir::LocalId(0))),
        HirExprKind::SpecInt(BoundLit(0)),
    ] {
        let mut hir = complete(&p);
        let f = &mut hir.fns[0];
        let HirExprKind::BinOp(_, _, hi) = &mut f.params[1].refinement.as_mut().unwrap().kind
        else {
            panic!()
        };
        let HirExprKind::BinOp(_, subject, bound) = &mut hi.kind else {
            panic!()
        };
        if matches!(bad, HirExprKind::RefSubject(_)) {
            subject.kind = bad;
        } else {
            bound.kind = bad;
        }
        assert!(HirNodeIndex::for_fn(&p.functions[0], f).is_err());
        assert!(hir.validate_structure(&p).is_err());
    }
}

#[test]
fn interface_method_return_and_value_match_have_concrete_subjects() {
    let program = parse("iface I { fn read(view self, n: i64, x: i64{0..n}) -> i64{0..n}; }
        enum E { A, B }
        fn f(e: E, n: i64) -> i64 { let i: i64{0..n} = match e { E::A => { 0 } E::B => { 1 } }; ret i; }");
    let hir = complete(&program);
    let method = &hir.ifaces[0].methods[0];
    assert!(hir
        .refinements
        .key(method.def, Subject::Return(method.def))
        .is_some());
    let f = &hir.fns[0];
    let HirStmtKind::LetMatch {
        local, refinement, ..
    } = &f.body[0].kind
    else {
        panic!()
    };
    assert!(hir
        .refinements
        .key(f.def_id, Subject::Binding(*local))
        .is_some());
    assert_eq!(
        variable(upper(refinement.as_ref().unwrap())),
        HirVarRef::Local(f.params[1].local)
    );
}

#[test]
fn missing_origins_and_swapped_dependencies_cannot_validate() {
    let alias = parse("type Count = i64{0..100};");
    let mut unused = complete(&alias);
    unused.refinements = Default::default();
    assert!(unused.validate_structure(&alias).is_err());
    let p = parse("fn f(n: i64) { let n = 2; let i: i64{0..n} = 1; }");
    let mut hir = complete(&p);
    let mut missing = hir.clone();
    missing.refinements = Default::default();
    assert!(missing.validate_structure(&p).is_err());
    let f = &mut hir.fns[0];
    let HirStmtKind::Let {
        refinement: Some(expr),
        ..
    } = &mut f.body[1].kind
    else {
        panic!()
    };
    let HirExprKind::BinOp(_, _, hi) = &mut expr.kind else {
        panic!()
    };
    let HirExprKind::BinOp(_, _, bound) = &mut hi.kind else {
        panic!()
    };
    let HirExprKind::Var { res, .. } = &mut bound.kind else {
        panic!()
    };
    assert_ne!(*res, HirVarRef::Local(f.params[0].local));
    *res = HirVarRef::Local(f.params[0].local);
    assert!(hir.validate_structure(&p).is_err());
}

#[test]
fn closed_alias_keeps_the_wide_constant_despite_parameter_shadowing() {
    let src = "const MAX: u64 = 9223372036854775807 * 2 + 1; type A = u64{0..=MAX}; fn f(MAX: u64, x: A) -> A { ret x; }";
    let p = parse(src);
    let hir = complete(&p);
    assert_eq!(hir.consts.get_i128("", "MAX"), Some(i128::from(u64::MAX)));
    let id = hir.defs.lookup(DefKind::Const, "", "MAX").unwrap();
    let f = &hir.fns[0];
    for pred in [&f.params[1].refinement, &f.ret_refinement] {
        let bound = binary(binary(pred.as_ref().unwrap(), BinOp::And).1, BinOp::Le).1;
        match bound.kind {
            HirExprKind::SpecInt(BoundLit(n)) => assert_eq!(n, i128::from(u64::MAX)),
            _ => assert_eq!(variable(bound), HirVarRef::Const(id)),
        }
    }
}

#[test]
fn monomorphized_returns_have_distinct_keys_and_shared_written_bounds() {
    let input = parse(
        "fn pick<T>(a: T, n: i64, x: i64{0..n}) -> i64{0..n} { ret x; }
        fn use_both() { let a = pick::<i64>(1, 5, 1); let b = pick::<bool>(true, 3, 2); }",
    );
    let program = word_mono::elaborate_program(&input).unwrap();
    let hir = complete(&program);
    let keys: Vec<_> = hir
        .fns
        .iter()
        .filter_map(|f| hir.refinements.key(f.def_id, Subject::Return(f.def_id)))
        .collect();
    assert_eq!(keys.len(), 2);
    assert_ne!(keys[0], keys[1]);
    let origins = |i: usize| &hir.refinements.get(keys[i]).unwrap()[0];
    assert_ne!(origins(0).subject, origins(1).subject);
    assert_eq!(origins(0).bound_nodes, origins(1).bound_nodes);
}

#[test]
fn a_deferred_alias_cannot_capture_a_use_site_variable() {
    let src = "type A = u64{0..=unknown}; fn f(unknown: u64, x: A) {}";
    let p = Parser::new(lexer::tokenize(src).unwrap())
        .parse_program_syntax()
        .unwrap();
    let hir = build_hir(&p);
    assert_eq!(
        hir.validate_structure(&p).unwrap_err().code,
        "E_RANGE_BOUND"
    );
}

#[test]
fn inferred_bindings_cannot_acquire_range_syntax() {
    let mut p = parse("fn f() { let i: i64{0..5} = 3; }");
    let StmtKind::Let { ty, .. } = &mut p.functions[0].body[0].kind else {
        panic!()
    };
    *ty = Type::Infer;
    assert_eq!(
        build_hir(&p).validate_structure(&p).unwrap_err().code,
        "E_RANGE_TYPE"
    );
}

#[test]
fn field_range_binds_to_its_field_and_indexes_earlier_bounds() {
    let p = parse("struct Entry { limit: i64, offset: u8{0..limit} }");
    let mut h = complete(&p);
    let d = &p.structs[0];
    let s = &h.structs[0];
    let pred = s.field_ranges[1].as_ref().unwrap();
    assert_eq!(variable(upper(pred)), HirVarRef::Local(s.locals[0].id));
    let subject = binary(binary(pred, BinOp::And).1, BinOp::Lt).0;
    assert_eq!(subject.ty, HirTy::U8);
    assert!(
        matches!(subject.kind, HirExprKind::RefSubject(Subject::Binding(id)) if id == s.locals[1].id)
    );
    let mut index = HirNodeIndex::empty();
    index.include_defaults(d, s).unwrap();
    assert_eq!(
        index.expr(word_hir::HirExprId(0)).map(|e| &e.ty),
        Some(&HirTy::Bool)
    );
    h.structs[0].field_ranges.swap(0, 1);
    assert!(h.validate_structure(&p).is_err());
    let bad = parse("const LIMIT: i64 = 256; struct Bad { offset: u8{0..LIMIT} }");
    assert!(build_hir(&bad)
        .errors
        .iter()
        .any(|e| e.code == "E_RANGE_BOUND"));
}
