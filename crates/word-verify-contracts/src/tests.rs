use super::*;
use word_hir::build_hir;

const SPAN: Span = Span::new(2, 3);

fn var(name: &str) -> Expr {
    Expr {
        kind: ExprKind::Var(name.into()),
        span: SPAN,
    }
}

fn property(owner: &str, field: &str) -> StructDecl {
    StructDecl {
        view_fields: Vec::new(),
        is_pub: true,
        crate_name: owner.into(),
        name: "Box".into(),
        fields: vec![(field.into(), Type::I64)],
        field_ranges: Vec::new(),
        defaults: vec![None],
        is_opaque: true,
        models: vec![ModelField {
            is_key: false,
            is_ghost: false,
            name: "value".into(),
            ty: Type::I64,
            expr: var(field),
            span: SPAN,
        }],
        invariants: vec![],
        type_params: vec![],
        mono_origin: None,
        instance_args: Vec::new(),
        span: SPAN,
    }
}

#[test]
fn model_selection_respects_hir_owner_and_qualification() {
    let program = Program {
        structs: vec![property("a", "first"), property("b", "second")],
        ..Program::default()
    };
    let hir = build_hir(&program);
    let index = prepare(&hir, &program).unwrap();
    let cx = index.bind(&hir);
    let vars = Bindings::from([("x".into(), Type::Struct("Box".into()))]);
    for (owner, field) in [("a", "x.first"), ("b", "x.second")] {
        let (ty, expr) = cx
            .resolve_model_path(owner, &vars, None, "x.value", SPAN)
            .unwrap();
        assert_eq!(ty, Type::I64);
        assert_eq!(field_path(&expr).as_deref(), Some(field));
    }
    let (_, expr) = cx
        .resolve_model_path(
            "b",
            &vars,
            Some(&Type::Struct("a::Box".into())),
            "ret.value",
            SPAN,
        )
        .unwrap();
    assert_eq!(field_path(&expr).as_deref(), Some("ret.first"));
}

#[test]
fn proof_reads_preserve_opaque_element_privacy_in_struct_contracts() {
    let program = Program {
        structs: vec![property("source", "raw")],
        ..Program::default()
    };
    let hir = build_hir(&program);
    let index = prepare(&hir, &program).unwrap();
    let cx = index.bind(&hir);
    let mut owner = property("client", "data");
    owner.name = "Rows".into();
    let item = Type::Struct("source::Box".into());
    for (callee, collection, args, expected) in [
        ("seq_get", "Seq", vec![item.clone()], item.clone()),
        (
            "map_get",
            "Map",
            vec![Type::I64, item.clone()],
            item.clone(),
        ),
        ("map_has", "Map", vec![Type::I64, item], Type::Bool),
    ] {
        owner.models[0].ty = Type::Generic {
            name: collection.into(),
            args,
        };
        let read = Expr {
            kind: ExprKind::Call {
                callee: callee.into(),
                args: vec![
                    var("value"),
                    Expr {
                        kind: ExprKind::Int(0),
                        span: SPAN,
                    },
                ],
                type_args: Vec::new(),
            },
            span: SPAN,
        };
        assert_eq!(
            cx.infer_struct_expr_ty(&owner, &Bindings::new(), &read),
            Some(expected.clone())
        );
        if expected == Type::Bool {
            continue;
        }
        for (field, private) in [("value", false), ("raw", true)] {
            let access = Expr {
                kind: ExprKind::FieldAccess(Box::new(read.clone()), field.into()),
                span: SPAN,
            };
            let mut issues = Vec::new();
            cx.check_struct_expr_opaque_privacy(&owner, &access, &mut issues);
            assert_eq!(
                issues.first().map(|i| i.0),
                private.then_some("E_OPAQUE_FIELD_IN_CONTRACT")
            );
        }
    }
}

#[test]
fn recursive_models_and_private_fields_are_reported_in_order() {
    let mut source = property("source", "raw");
    source.models[0].expr = var("value");
    let mut client = property("client", "x");
    client.fields[0].1 = Type::Struct("source::Box".into());
    client.models[0].expr = Expr {
        kind: ExprKind::FieldAccess(Box::new(var("x")), "raw".into()),
        span: SPAN,
    };
    let program = Program {
        structs: vec![source, client],
        ..Program::default()
    };
    let hir = build_hir(&program);
    let index = prepare(&hir, &program).unwrap();
    let issues = index.bind(&hir).invariant_item_errors(|_| true);
    assert_eq!(
        issues
            .iter()
            .map(|i| (i.0, i.2.as_str(), i.3))
            .collect::<Vec<_>>(),
        [
            ("E_CONTRACT_UNDECIDABLE", "source", SPAN),
            ("E_OPAQUE_FIELD_IN_CONTRACT", "client", SPAN)
        ]
    );
}

#[test]
fn old_paths_follow_renamed_parameters_without_rewriting_the_source() {
    let expr = Expr {
        kind: ExprKind::Call {
            callee: "old".into(),
            args: vec![Expr {
                kind: ExprKind::FieldAccess(Box::new(var("arg")), "value".into()),
                span: SPAN,
            }],
            type_args: vec![],
        },
        span: SPAN,
    };
    let bound = iface::rename_vars_in_expr(&expr, &HashMap::from([("arg".into(), "input".into())]));
    let mut paths = Vec::new();
    let rewritten = old::rewrite_old(&bound, &mut paths);
    assert_eq!(paths, ["input.value"]);
    assert_eq!(
        field_path(&rewritten).as_deref().and_then(old::old_path),
        Some("input.value")
    );
    assert_eq!(expr.to_source(), "old(arg.value)");
}

#[test]
fn overlap_uses_hir_array_lengths() {
    let program = Program::default();
    let mut hir = build_hir(&program);
    hir.consts
        .values
        .insert("N".into(), word_hir::ConstVal::Int(3));
    hir.consts
        .values
        .insert("other::N".into(), word_hir::ConstVal::Int(4));
    let index = prepare(&hir, &program).unwrap();
    let cx = index.bind(&hir);
    let implementation = |target_ty| IfaceImplDecl {
        crate_name: String::new(),
        type_params: vec![],
        type_bounds: vec![],
        iface_name: "Show".into(),
        iface_args: vec![],
        target_ty,
        target_base: "Array".into(),
        target_move_only: false,
        method_fns: vec![],
        span: SPAN,
    };
    let named = implementation(Type::NamedArray(Box::new(Type::I64), "N".into()));
    let array = |len| implementation(Type::Array(Box::new(Type::I64), len));
    assert!(cx.impls_overlap(&named, &array(3)));
    assert!(!cx.impls_overlap(&named, &array(4)));
    let mut other = implementation(named.target_ty.clone());
    other.crate_name = "other".into();
    assert!(!cx.impls_overlap(&named, &other));
    assert!(cx.impls_overlap(&array(4), &other));
    other.iface_args.push(other.target_ty);
    other.target_ty = Type::I64;
    let mut local = implementation(Type::I64);
    local.iface_args.push(named.target_ty);
    assert!(!cx.impls_overlap(&local, &other));
}

#[test]
fn spec_dependencies_include_nested_model_and_invariant_calls() {
    let call = |name: &str, args: Vec<Expr>| Expr {
        kind: ExprKind::Call {
            callee: name.into(),
            args,
            type_args: vec![],
        },
        span: SPAN,
    };
    let mut decl = property("db", "raw");
    decl.models[0].expr = call("db::read", vec![var("raw")]);
    decl.invariants
        .push(call("permitted", vec![call("size", vec![var("raw")])]));
    let program = Program {
        structs: vec![decl],
        ..Program::default()
    };
    assert_eq!(
        specification_callees(&program),
        ["read".into(), "size".into(), "permitted".into()].into()
    );
}
