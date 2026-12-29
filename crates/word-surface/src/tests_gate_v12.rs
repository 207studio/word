use crate::defaults::MAX_CONTROL_STEPS;
use crate::resolve_surface;
use crate::tests::{
    bind, branch, constant, expr, int, literal, program, stmt, structure, tail, var, SPAN,
};
use word_ast::ast::*;

const TAKEN: &str = "__if_0";

fn boxed(e: Expr) -> Box<Expr> {
    Box::new(e)
}

fn binop(op: BinOp, l: Expr, r: Expr) -> Expr {
    expr(ExprKind::BinOp(op, boxed(l), boxed(r)))
}

fn index(base: Expr, i: Expr) -> Expr {
    expr(ExprKind::Index(boxed(base), boxed(i)))
}

fn call(callee: &str, args: Vec<Expr>, type_args: Vec<Type>) -> Expr {
    expr(ExprKind::Call {
        callee: callee.into(),
        args,
        type_args,
    })
}

fn method_call(receiver: Expr, method: &str) -> Expr {
    expr(ExprKind::MethodCall {
        receiver: boxed(receiver),
        method: method.into(),
        args: vec![],
        type_args: vec![],
    })
}

fn assign(name: &str, value: Expr) -> Stmt {
    stmt(StmtKind::Assign {
        name: name.into(),
        value,
    })
}

fn param(name: &str, ty: Type) -> Param {
    Param {
        name: name.into(),
        ownership: Ownership::Copy,
        ty,
        refinement: None,
        span: SPAN,
    }
}

fn typed_let(name: &str, ty: Type, refinement: Option<Expr>, value: Expr) -> Stmt {
    stmt(StmtKind::Let {
        name: name.into(),
        ownership: Ownership::Copy,
        ty,
        refinement,
        value,
    })
}

fn controlled() -> Stmt {
    bind(
        "x",
        binop(BinOp::Add, int(1), branch(vec![tail(int(1))], int(2))),
    )
}

fn temporaries(stmts: &[Stmt]) -> Vec<String> {
    stmts
        .iter()
        .filter_map(|s| match &s.kind {
            StmtKind::Let { name, .. } | StmtKind::LetMatch { name, .. }
                if name.starts_with("__") =>
            {
                Some(name.clone())
            }
            _ => None,
        })
        .collect()
}

fn mentions() -> Expr {
    binop(BinOp::Ge, var("v"), var(TAKEN))
}

fn alias(refinement: Expr) -> TypeAlias {
    TypeAlias {
        is_pub: false,
        crate_name: String::new(),
        name: "Alias".into(),
        base: Type::I64,
        refinement: Some(refinement),
        span: SPAN,
    }
}

fn iface(ensures: Expr) -> IfaceDecl {
    IfaceDecl {
        is_pub: false,
        crate_name: String::new(),
        name: "Shape".into(),
        type_params: vec![],
        methods: vec![IfaceMethodDecl {
            name: "area".into(),
            params: vec![],
            ret_ty: Type::I64,
            ret_ownership: Ownership::Copy,
            ret_refinement: None,
            effects: vec![],
            requires: vec![],
            ensures: vec![ensures],
            decreases: None,
            span: SPAN,
        }],
        span: SPAN,
    }
}

#[test]
fn temporaries_avoid_names_in_every_spec_and_item_position() {
    let named_len = || Type::NamedArray(Box::new(Type::I64), TAKEN.into());
    let while_loop = |invariants, decreases| {
        stmt(StmtKind::While {
            test_prefix: vec![],
            cond: expr(ExprKind::Bool(false)),
            invariants,
            decreases,
            body: vec![],
        })
    };
    let arms = |pattern| {
        vec![
            MatchArm {
                origin: Default::default(),
                inout: false,
                pattern: Some(pattern),
                binding: None,
                body: vec![tail(int(1))],
            },
            MatchArm {
                origin: Default::default(),
                inout: false,
                pattern: None,
                binding: None,
                body: vec![tail(int(2))],
            },
        ]
    };
    type Edit<'a> = Box<dyn Fn(&mut Program) + 'a>;
    let cases: Vec<(&str, Edit)> = vec![
        (
            "req",
            Box::new(|p| p.functions[0].requires.push(mentions())),
        ),
        ("ens", Box::new(|p| p.functions[0].ensures.push(mentions()))),
        (
            "dec",
            Box::new(|p| p.functions[0].decreases = Some(var(TAKEN))),
        ),
        (
            "return refinement",
            Box::new(|p| p.functions[0].ret_refinement = Some(mentions())),
        ),
        (
            "parameter name",
            Box::new(|p| p.functions[0].params.push(param(TAKEN, Type::I64))),
        ),
        (
            "parameter refinement",
            Box::new(|p| {
                let mut refined = param("p", Type::I64);
                refined.refinement = Some(mentions());
                p.functions[0].params.push(refined);
            }),
        ),
        (
            "loop invariant",
            Box::new(|p| p.functions[0].body.push(while_loop(vec![mentions()], None))),
        ),
        (
            "loop measure",
            Box::new(|p| {
                p.functions[0]
                    .body
                    .push(while_loop(vec![], Some(var(TAKEN))))
            }),
        ),
        (
            "let refinement",
            Box::new(|p| {
                p.functions[0]
                    .body
                    .push(typed_let("y", Type::I64, Some(mentions()), int(1)))
            }),
        ),
        (
            "let-match refinement",
            Box::new(|p| {
                p.functions[0].body.push(stmt(StmtKind::LetMatch {
                    name: "y".into(),
                    ownership: Ownership::Copy,
                    ty: Type::I64,
                    refinement: Some(mentions()),
                    scrutinee: int(1),
                    arms: arms(int(1)),
                }))
            }),
        ),
        (
            "match guard",
            Box::new(|p| {
                p.functions[0].body.push(stmt(StmtKind::Match {
                    scrutinee: int(1),
                    arms: arms(var(TAKEN)),
                }))
            }),
        ),
        (
            "array length in a type",
            Box::new(|p| {
                p.functions[0]
                    .body
                    .push(typed_let("y", named_len(), None, var("p")))
            }),
        ),
        (
            "array repeat length",
            Box::new(|p| {
                p.functions[0]
                    .body
                    .push(tail(expr(ExprKind::ArrayRepeatConst(
                        boxed(int(0)),
                        TAKEN.into(),
                    ))))
            }),
        ),
        (
            "alias refinement",
            Box::new(|p| p.type_aliases.push(alias(mentions()))),
        ),
        (
            "struct default",
            Box::new(|p| {
                p.structs.push(structure(
                    "S",
                    Type::I64,
                    branch(vec![bind(TAKEN, int(1)), tail(var(TAKEN))], int(2)),
                ))
            }),
        ),
        (
            "struct invariant",
            Box::new(|p| {
                let mut s = structure("S", Type::I64, int(1));
                s.invariants.push(mentions());
                p.structs.push(s);
            }),
        ),
        (
            "constant name",
            Box::new(|p| p.consts.push(constant(TAKEN, Type::I64, int(100)))),
        ),
        (
            "constant value",
            Box::new(|p| p.consts.push(constant("K", Type::I64, var(TAKEN)))),
        ),
        (
            "interface contract",
            Box::new(|p| p.ifaces.push(iface(mentions()))),
        ),
        (
            "function name",
            Box::new(|p| {
                let mut other = p.functions[0].clone();
                other.name = TAKEN.into();
                other.body.clear();
                p.functions.push(other);
            }),
        ),
    ];
    for (position, edit) in cases {
        let mut p = program(vec![controlled()]);
        edit(&mut p);
        resolve_surface(&mut p).unwrap();
        let made = temporaries(&p.functions[0].body);
        assert!(!made.is_empty(), "{position}: nothing was hoisted");
        assert!(
            !made.iter().any(|n| n == TAKEN),
            "{position}: temporary captures `{TAKEN}`"
        );
    }

    let mut plain = program(vec![controlled()]);
    resolve_surface(&mut plain).unwrap();
    assert_eq!(temporaries(&plain.functions[0].body), [TAKEN]);
}

#[test]
fn drop_body_temporaries_avoid_loop_specs() {
    let mut p = program(vec![]);
    p.drops.push(DropDecl {
        crate_name: String::new(),
        type_name: "D".into(),
        type_params: vec![],
        self_name: "d".into(),
        effects: vec![],
        body: vec![
            controlled(),
            stmt(StmtKind::While {
                test_prefix: vec![],
                cond: expr(ExprKind::Bool(false)),
                invariants: vec![mentions()],
                decreases: None,
                body: vec![],
            }),
        ],
        mono_origin: None,
        span: SPAN,
    });
    resolve_surface(&mut p).unwrap();
    let made = temporaries(&p.drops[0].body);
    assert_eq!(made.len(), 1);
    assert_ne!(made[0], TAKEN);
}

fn slice() -> Type {
    Type::Slice(Box::new(Type::I64))
}

fn holder() -> StructDecl {
    let mut w = structure("W", slice(), int(0));
    w.defaults = vec![None];
    w
}

fn reassigning_index(target: &str) -> Expr {
    branch(vec![assign(target, var("t")), tail(int(0))], int(1))
}

fn with_params(params: Vec<Param>, body: Vec<Stmt>) -> Program {
    let mut p = program(body);
    p.functions[0].params = params;
    p.structs.push(holder());
    p
}

fn position(body: &[Stmt], test: impl Fn(&StmtKind) -> bool) -> usize {
    body.iter().position(|s| test(&s.kind)).unwrap()
}

#[test]
fn index_base_is_read_before_the_index_for_every_indexable_place() {
    let field = || expr(ExprKind::FieldAccess(boxed(var("s")), "a".into()));
    let copy_param = Type::TypeParam("T".into());
    let cases = [
        ("slice", slice(), var("s")),
        ("array", Type::Array(Box::new(Type::I64), 2), var("s")),
        ("slice field", Type::Struct("W".into()), field()),
        (
            "array of slices",
            Type::Array(Box::new(slice()), 2),
            index(var("s"), int(0)),
        ),
        (
            "generic array",
            Type::Array(Box::new(copy_param), 2),
            var("s"),
        ),
        ("unknown", Type::Infer, var("s")),
    ];
    for (kind, ty, base) in cases {
        let source = base.to_source();
        let mut p = with_params(
            vec![param("s", ty.clone()), param("t", ty)],
            vec![tail(index(base, reassigning_index("s")))],
        );
        resolve_surface(&mut p).unwrap();
        let body = &p.functions[0].body;
        let snapshot = position(
            body,
            |k| matches!(k, StmtKind::Let { value, .. } if value.to_source() == source),
        );
        let effect = position(body, |k| matches!(k, StmtKind::LetMatch { .. }));
        assert!(
            snapshot < effect,
            "{kind}: base is read after the index runs"
        );
        let StmtKind::Let { name, .. } = &body[snapshot].kind else {
            panic!()
        };
        let StmtKind::Expr(Expr {
            kind: ExprKind::Index(read, _),
            ..
        }) = &body.last().unwrap().kind
        else {
            panic!()
        };
        assert_eq!(&read.to_source(), name, "{kind}");
    }
}

fn store(i: Expr, value: Expr) -> Stmt {
    stmt(StmtKind::IndexAssign {
        fields: vec![],
        array: "s".into(),
        index: i,
        value,
    })
}

fn store_target(p: &Program) -> &str {
    let StmtKind::IndexAssign { array, .. } = &p.functions[0].body.last().unwrap().kind else {
        panic!()
    };
    array
}

#[test]
fn slice_store_writes_through_the_base_read_before_index_and_value() {
    let stores = || {
        [
            store(reassigning_index("s"), int(9)),
            store(int(0), reassigning_index("s")),
        ]
    };
    for write in stores() {
        let mut p = with_params(vec![param("s", slice()), param("t", slice())], vec![write]);
        resolve_surface(&mut p).unwrap();
        let StmtKind::Let { name, value, .. } = &p.functions[0].body[0].kind else {
            panic!("missing slice snapshot")
        };
        assert_eq!(value.to_source(), "s");
        assert_eq!(store_target(&p), name);
    }
    for write in stores() {
        let inferred = call("slice.from_array", vec![var("a"), int(0), int(2)], vec![]);
        let array = Type::Array(Box::new(Type::I64), 2);
        let mut p = with_params(
            vec![param("a", array), param("t", slice())],
            vec![bind("s", inferred), write],
        );
        resolve_surface(&mut p).unwrap();
        assert_ne!(store_target(&p), "s");
    }
    for write in stores() {
        let array = Type::Array(Box::new(Type::I64), 2);
        let mut p = with_params(
            vec![param("s", array.clone()), param("t", array)],
            vec![write],
        );
        resolve_surface(&mut p).unwrap();
        assert_eq!(store_target(&p), "s");
    }
    for write in stores() {
        let mut p = with_params(
            vec![param("t", slice())],
            vec![bind("s", call("mystery", vec![], vec![])), write],
        );
        let error = resolve_surface(&mut p).unwrap_err();
        assert!(
            error.contains("`s`") && error.contains("type annotation"),
            "{error}"
        );
    }
}

fn generic(name: &str, args: Vec<Type>) -> Type {
    Type::Generic {
        name: name.into(),
        args,
    }
}

fn bx(arg: Type) -> Type {
    generic("Bx", vec![arg])
}

fn method(
    crate_name: &str,
    owner: &str,
    name: &str,
    type_params: &[&str],
    params: Vec<Param>,
    ret_ty: Type,
) -> FnDecl {
    let mut f = program(vec![]).functions.remove(0);
    f.is_pub = true;
    f.crate_name = crate_name.into();
    f.name = format!("{crate_name}__{owner}__m_{name}");
    f.params = params;
    f.ret_ty = ret_ty;
    f.type_params = type_params.iter().map(|s| s.to_string()).collect();
    f.method_of = Some(owner.into());
    f.method_name = Some(name.into());
    f
}

fn getter(crate_name: &str, owner: &str, tps: &[&str], self_ty: Type) -> FnDecl {
    method(
        crate_name,
        owner,
        "mk",
        tps,
        vec![param("self", self_ty)],
        Type::I64,
    )
}

fn type_param() -> Type {
    Type::TypeParam("T".into())
}

fn resolve_call(
    impls: Vec<FnDecl>,
    arg_ty: Type,
    site: Expr,
) -> Result<(String, Vec<Type>), String> {
    let mut p = with_params(vec![param("b", arg_ty)], vec![tail(site)]);
    for name in ["Bx", "Wrap"] {
        let mut decl = holder();
        decl.name = name.into();
        decl.type_params = vec!["T".into()];
        decl.fields = vec![("v".into(), type_param())];
        p.structs.push(decl);
    }
    p.functions[0].crate_name = "app".into();
    p.functions.extend(impls);
    resolve_surface(&mut p)?;
    let StmtKind::Expr(Expr {
        kind: ExprKind::Call {
            callee, type_args, ..
        },
        ..
    }) = &p.functions[0].body[0].kind
    else {
        panic!()
    };
    Ok((callee.clone(), type_args.clone()))
}

fn syntaxes(arg: Type) -> [Expr; 3] {
    [
        method_call(var("b"), "mk"),
        call("Bx::mk", vec![var("b")], vec![arg]),
        call("Bx::mk", vec![var("b")], vec![]),
    ]
}

#[test]
fn pair_iteration_requires_borrowed_accessors() {
    for (marker, accessor) in [("__for_key", "key_at"), ("__for_val", "val_at")] {
        let owner = bx(Type::I64);
        let mut receiver = param("self", owner.clone());
        receiver.ownership = Ownership::View;
        let mut getter = method(
            "lib",
            "Bx<i64>",
            accessor,
            &[],
            vec![receiver, param("i", Type::I64)],
            Type::Struct("String".into()),
        );
        let site = expr(ExprKind::MethodCall {
            receiver: boxed(var("b")),
            method: marker.into(),
            args: vec![int(0)],
            type_args: vec![],
        });
        assert!(
            resolve_call(vec![getter.clone()], owner.clone(), site.clone())
                .unwrap_err()
                .contains("expected a view")
        );
        getter.ret_ownership = Ownership::View;
        let expected = getter.name.clone();
        assert_eq!(resolve_call(vec![getter], owner, site).unwrap().0, expected);
    }
}

#[test]
fn format_capture_uses_resolved_method_result() {
    let owner = bx(Type::I64);
    let get = getter("lib", "Bx<i64>", &[], owner.clone());
    let push = method(
        "lib",
        "Bx<i64>",
        "push_i64",
        &[],
        vec![param("self", owner.clone()), param("x", Type::I64)],
        Type::Unit,
    );
    let expected = push.name.clone();
    let site = expr(ExprKind::MethodCall {
        receiver: boxed(var("b")),
        method: "__format_push".into(),
        args: vec![method_call(var("b"), "mk")],
        type_args: vec![],
    });
    assert_eq!(
        resolve_call(vec![get, push], owner, site).unwrap().0,
        expected
    );
}

#[test]
fn overlapping_impls_are_ambiguous_in_every_call_syntax() {
    let wrapped = generic("Wrap", vec![type_param()]);
    let overlaps = [
        (Type::I64, getter("y", "Bx<i64>", &[], bx(Type::I64))),
        (
            generic("Wrap", vec![Type::I64]),
            getter("y", "Bx<Wrap<T>>", &["T"], bx(wrapped)),
        ),
    ];
    for (arg, narrow) in overlaps {
        let wide = getter("x", "Bx", &["T"], bx(type_param()));
        for site in syntaxes(arg.clone()) {
            let source = site.to_source();
            for impls in [
                vec![wide.clone(), narrow.clone()],
                vec![narrow.clone(), wide.clone()],
            ] {
                let error = resolve_call(impls, bx(arg.clone()), site.clone()).unwrap_err();
                assert!(
                    error.contains("ambiguous")
                        && error.contains(&wide.name)
                        && error.contains(&narrow.name),
                    "{source}: {error}"
                );
            }
        }
    }
}

#[test]
fn non_overlapping_and_invisible_impls_do_not_compete() {
    let wide = getter("x", "Bx", &["T"], bx(type_param()));
    let narrow = getter("y", "Bx<i64>", &[], bx(Type::I64));
    for site in syntaxes(Type::Bool) {
        let found = resolve_call(
            vec![wide.clone(), narrow.clone()],
            bx(Type::Bool),
            site.clone(),
        );
        assert_eq!(found.unwrap().0, wide.name, "{}", site.to_source());
    }
    let mut hidden = narrow.clone();
    hidden.is_pub = false;
    for site in syntaxes(Type::I64) {
        let found = resolve_call(
            vec![wide.clone(), hidden.clone()],
            bx(Type::I64),
            site.clone(),
        );
        assert_eq!(found.unwrap().0, wide.name, "{}", site.to_source());
        let found = resolve_call(vec![narrow.clone()], bx(Type::I64), site.clone());
        assert_eq!(found.unwrap().0, narrow.name, "{}", site.to_source());
    }
    let wrapped = generic("Wrap", vec![type_param()]);
    let partial = getter("y", "Bx<Wrap<T>>", &["T"], bx(wrapped));
    let arg = generic("Wrap", vec![Type::Bool]);
    let site = call("Bx::mk", vec![var("b")], vec![arg.clone()]);
    let found = resolve_call(vec![partial.clone()], bx(arg), site).unwrap();
    assert_eq!(found, (partial.name, vec![Type::Bool]));
}

#[test]
fn bare_static_path_takes_its_owner_from_the_argument() {
    let make = |crate_name, owner, tps: &[&str], arg: Type| {
        method(
            crate_name,
            owner,
            "mk",
            tps,
            vec![param("v", arg.clone())],
            bx(arg),
        )
    };
    let impls = || {
        vec![
            make("x", "Bx", &["T"], type_param()),
            make("y", "Bx<i64>", &[], Type::I64),
        ]
    };
    let site = || call("Bx::mk", vec![var("b")], vec![]);
    let found = resolve_call(impls(), Type::Bool, site()).unwrap();
    assert_eq!(found.0, "x__Bx__m_mk");
    let error = resolve_call(impls(), Type::I64, site()).unwrap_err();
    assert!(error.contains("ambiguous associated method"), "{error}");
}

fn unknown_payload() -> Expr {
    expr(ExprKind::EnumVariant {
        enum_name: "Unlisted".into(),
        variant: "Some".into(),
        payload: None,
        type_args: vec![],
    })
}

fn shadowing_arm(body: Stmt) -> Vec<MatchArm> {
    vec![MatchArm {
        origin: Default::default(),
        inout: false,
        pattern: Some(unknown_payload()),
        binding: Some("e".into()),
        body: vec![body],
    }]
}

#[test]
fn shadowing_binding_of_unknown_type_never_keeps_the_outer_type() {
    let unknown = || call("mystery", vec![], vec![]);
    let send = || tail(method_call(var("e"), "m"));
    let cases = [
        (
            "match statement",
            vec![stmt(StmtKind::Match {
                scrutinee: unknown(),
                arms: shadowing_arm(send()),
            })],
        ),
        (
            "match expression",
            vec![bind(
                "r",
                expr(ExprKind::MatchExpr {
                    scrutinee: boxed(unknown()),
                    arms: shadowing_arm(send()),
                }),
            )],
        ),
        (
            "let-match arm",
            vec![stmt(StmtKind::LetMatch {
                name: "r".into(),
                ownership: Ownership::Copy,
                ty: Type::Infer,
                refinement: None,
                scrutinee: unknown(),
                arms: shadowing_arm(send()),
            })],
        ),
        ("let", vec![bind("e", unknown()), send()]),
        (
            "let-match result",
            vec![
                stmt(StmtKind::LetMatch {
                    name: "e".into(),
                    ownership: Ownership::Copy,
                    ty: Type::Infer,
                    refinement: None,
                    scrutinee: int(0),
                    arms: vec![MatchArm {
                        origin: Default::default(),
                        inout: false,
                        pattern: None,
                        binding: None,
                        body: vec![tail(unknown())],
                    }],
                }),
                send(),
            ],
        ),
        (
            "loop body",
            vec![stmt(StmtKind::While {
                test_prefix: vec![],
                cond: expr(ExprKind::Bool(true)),
                invariants: vec![],
                decreases: None,
                body: vec![bind("e", unknown()), send()],
            })],
        ),
    ];
    let owner = Type::Struct("W".into());
    let impl_m = || {
        method(
            "",
            "W",
            "m",
            &[],
            vec![param("self", owner.clone())],
            Type::I64,
        )
    };
    for (site, body) in cases {
        let mut p = with_params(vec![param("e", owner.clone())], body);
        p.functions.push(impl_m());
        let error = resolve_surface(&mut p).expect_err(site);
        assert!(error.contains("no method `m`"), "{site}: {error}");
    }
    let mut p = with_params(vec![param("e", owner.clone())], vec![send()]);
    p.functions.push(impl_m());
    resolve_surface(&mut p).unwrap();
}

#[test]
fn let_refinement_value_has_the_type_of_the_binding() {
    let refined = Type::Struct("W".into());
    let refinement = Some(method_call(var("v"), "m"));
    let mut p = with_params(
        vec![param("v", Type::I64), param("w", refined.clone())],
        vec![typed_let("x", refined.clone(), refinement, var("w"))],
    );
    p.functions.push(method(
        "",
        "W",
        "m",
        &[],
        vec![param("self", refined)],
        Type::Bool,
    ));
    p.functions.push(method(
        "",
        "i64",
        "m",
        &[],
        vec![param("self", Type::I64)],
        Type::Bool,
    ));
    resolve_surface(&mut p).unwrap();
    let StmtKind::Let {
        refinement: Some(r),
        ..
    } = &p.functions[0].body[0].kind
    else {
        panic!()
    };
    assert!(
        matches!(&r.kind, ExprKind::Call { callee, .. } if callee == "__W__m_m"),
        "{}",
        r.to_source()
    );
}

fn doubling_defaults(levels: usize, leaf: Expr, body: Vec<Stmt>) -> Program {
    let mut p = program(body);
    p.structs.push(structure("S0", Type::I64, leaf));
    for level in 1..=levels {
        let inner = format!("S{}", level - 1);
        let read = || expr(ExprKind::FieldAccess(boxed(literal(&inner)), "a".into()));
        p.structs.push(structure(
            &format!("S{level}"),
            Type::I64,
            binop(BinOp::Add, read(), read()),
        ));
    }
    p
}

fn control_leaf() -> Expr {
    branch(vec![tail(int(1))], int(2))
}

#[test]
fn over_budget_default_is_rejected_by_name_before_expansion() {
    for levels in [16, 62, 120] {
        for leaf in [control_leaf(), int(1)] {
            let site = literal(&format!("S{levels}"));
            let mut p = doubling_defaults(levels, leaf, vec![bind("s", site)]);
            let error = resolve_surface(&mut p).unwrap_err();
            assert!(
                error.contains(&format!("`S{levels}`")) && error.contains("3:4"),
                "{levels}: {error}"
            );
            let StmtKind::Let { value, .. } = &p.functions[0].body[0].kind else {
                panic!()
            };
            assert!(matches!(&value.kind, ExprKind::StructLit { fields, .. } if fields.is_empty()));
        }
    }
}

fn call_doubling(leaf: Expr, step: impl Fn(Expr) -> Expr) -> Program {
    let mut p = program(vec![]);
    p.structs.push(structure("S0", Type::I64, leaf));
    for level in 1..=13 {
        let read = || call("g", vec![literal(&format!("S{}", level - 1))], vec![]);
        let sum = binop(BinOp::Add, read(), read());
        p.structs
            .push(structure(&format!("S{level}"), Type::I64, step(sum)));
    }
    p
}

fn copies(count: usize) -> Vec<Stmt> {
    (0..14)
        .filter(|bit| count >> bit & 1 == 1)
        .map(|bit| bind(&format!("s{bit}"), literal(&format!("S{bit}"))))
        .collect()
}

fn branch_count(stmts: &[Stmt]) -> usize {
    stmts
        .iter()
        .map(|s| match &s.kind {
            StmtKind::LetMatch { arms, .. } => {
                1 + arms.iter().map(|a| branch_count(&a.body)).sum::<usize>()
            }
            _ => 0,
        })
        .sum()
}

fn short_circuit() -> Expr {
    binop(
        BinOp::And,
        expr(ExprKind::Bool(true)),
        branch(
            vec![tail(expr(ExprKind::Bool(true)))],
            expr(ExprKind::Bool(false)),
        ),
    )
}

fn selection() -> Expr {
    expr(ExprKind::MatchExpr {
        scrutinee: boxed(int(2)),
        arms: [Some(int(1)), Some(int(2)), None]
            .into_iter()
            .map(|pattern| MatchArm {
                origin: Default::default(),
                inout: false,
                pattern,
                binding: None,
                body: vec![tail(int(3))],
            })
            .collect(),
    })
}

type Step = fn(Expr) -> Expr;

fn control_shapes() -> [(&'static str, Expr, Step, usize); 5] {
    let same: Step = |sum| sum;
    let nested: Step = |sum| branch(vec![tail(sum)], int(0));
    [
        ("if", control_leaf(), same, 1),
        ("match", selection(), same, 1),
        ("short circuit", short_circuit(), same, 2),
        ("nested arms", control_leaf(), nested, 1),
        (
            "prefix calls",
            call("f", vec![call("h", vec![], vec![]), control_leaf()], vec![]),
            same,
            1,
        ),
    ]
}

#[test]
fn control_budget_boundary_is_exact_and_rejects_before_materializing() {
    for (shape, leaf, step, per_copy) in control_shapes() {
        let site = |count: usize| {
            let mut p = call_doubling(leaf.clone(), step);
            p.functions[0].body = copies(count);
            p
        };
        let (mut lo, mut hi) = (1usize, 2048usize);
        assert!(resolve_surface(&mut site(lo)).is_ok(), "{shape}: lo");
        assert!(resolve_surface(&mut site(hi)).is_err(), "{shape}: hi");
        while lo + 1 < hi {
            let mid = lo + (hi - lo) / 2;
            if resolve_surface(&mut site(mid)).is_ok() {
                lo = mid;
            } else {
                hi = mid;
            }
        }
        let largest = lo;
        let mut accepted = site(largest);
        resolve_surface(&mut accepted).unwrap_or_else(|e| panic!("{shape}: {e}"));
        assert!(
            branch_count(&accepted.functions[0].body) >= largest * per_copy,
            "{shape}"
        );

        let mut rejected = site(largest + 1);
        let untouched = format!("{:?}", rejected.functions[0].body);
        let error = resolve_surface(&mut rejected).unwrap_err();
        assert!(
            error.contains("struct literal `S")
                && error.contains(&format!("{MAX_CONTROL_STEPS} control-flow steps")),
            "{shape}: {error}"
        );
        assert_eq!(
            format!("{:?}", rejected.functions[0].body),
            untouched,
            "{shape}"
        );
    }
}

#[test]
fn control_budget_is_charged_per_enclosing_body() {
    let split = |functions: usize, count: usize| {
        let mut p = call_doubling(control_leaf(), |sum| sum);
        let mut f = p.functions.remove(0);
        f.body = copies(count);
        p.functions = (0..functions)
            .map(|i| FnDecl {
                name: format!("f{i}"),
                ..f.clone()
            })
            .collect();
        resolve_surface(&mut p)
    };
    split(1, 2048).unwrap_err();
    split(8, 256).unwrap();
    split(1024, 1).unwrap();
    assert!(split(64, 256).unwrap_err().contains("`S8`"));

    let mut p = call_doubling(control_leaf(), |sum| sum);
    p.functions[0].body = copies(2048);
    p.drops.push(DropDecl {
        crate_name: String::new(),
        type_name: "S0".into(),
        type_params: vec![],
        self_name: "self".into(),
        effects: vec![],
        body: std::mem::take(&mut p.functions[0].body),
        mono_origin: None,
        span: SPAN,
    });
    assert!(resolve_surface(&mut p).unwrap_err().contains("`S11`"));
}

#[test]
fn plain_nested_defaults_ignore_the_control_budget() {
    for levels in [10, 11, 12, 13] {
        let site = || vec![bind("s", literal(&format!("S{levels}")))];
        let mut plain = call_doubling(int(1), |sum| sum);
        plain.functions[0].body = site();
        resolve_surface(&mut plain).unwrap();
        let StmtKind::Let { value, .. } = &plain.functions[0].body[0].kind else {
            panic!()
        };
        assert!(matches!(&value.kind, ExprKind::StructLit { fields, .. } if fields.is_empty()));

        let mut control = call_doubling(control_leaf(), |sum| sum);
        control.functions[0].body = site();
        assert_eq!(
            resolve_surface(&mut control).is_ok(),
            levels == 10,
            "{levels}"
        );
    }
}

#[test]
fn default_budget_counts_the_whole_program_and_ignores_unused_definitions() {
    let mut unused = doubling_defaults(62, control_leaf(), vec![bind("s", literal("S2"))]);
    resolve_surface(&mut unused).unwrap();
    let branches = unused.functions[0]
        .body
        .iter()
        .filter(|s| matches!(s.kind, StmtKind::LetMatch { .. }))
        .count();
    assert_eq!(branches, 4);

    let site = |i: usize| bind(&format!("s{i}"), literal("S12"));
    let mut many = doubling_defaults(12, control_leaf(), (0..9).map(site).collect());
    let error = resolve_surface(&mut many).unwrap_err();
    assert!(error.contains("`S12`"), "{error}");
}
