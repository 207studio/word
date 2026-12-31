use crate::resolve_surface;
use word_ast::ast::*;

pub(crate) const SPAN: Span = Span::new(3, 4);

pub(crate) fn expr(kind: ExprKind) -> Expr {
    Expr { kind, span: SPAN }
}

pub(crate) fn var(n: &str) -> Expr {
    expr(ExprKind::Var(n.into()))
}

pub(crate) fn int(i: i64) -> Expr {
    expr(ExprKind::Int(i))
}

pub(crate) fn stmt(kind: StmtKind) -> Stmt {
    Stmt { kind, span: SPAN }
}

pub(crate) fn tail(e: Expr) -> Stmt {
    stmt(StmtKind::Expr(e))
}

pub(crate) fn bind(n: &str, value: Expr) -> Stmt {
    stmt(StmtKind::Let {
        name: n.into(),
        ownership: Ownership::Copy,
        ty: Type::Infer,
        refinement: None,
        value,
    })
}

pub(crate) fn branch(then_body: Vec<Stmt>, otherwise: Expr) -> Expr {
    expr(ExprKind::IfExpr {
        cond: Box::new(expr(ExprKind::Bool(true))),
        then_body,
        else_body: vec![tail(otherwise)],
    })
}

pub(crate) fn constant(n: &str, ty: Type, value: Expr) -> ConstDecl {
    ConstDecl {
        is_pub: false,
        crate_name: String::new(),
        name: n.into(),
        ty,
        value,
        span: SPAN,
    }
}

pub(crate) fn structure(n: &str, ty: Type, default: Expr) -> StructDecl {
    StructDecl {
        view_fields: Vec::new(),
        is_pub: false,
        crate_name: String::new(),
        name: n.into(),
        fields: vec![("a".into(), ty)],
        defaults: vec![Some(default)],
        field_ranges: vec![],
        is_opaque: false,
        models: vec![],
        invariants: vec![],
        type_params: vec![],
        mono_origin: None,
        instance_args: Vec::new(),
        span: SPAN,
    }
}

pub(crate) fn literal(n: &str) -> Expr {
    expr(ExprKind::StructLit {
        name: n.into(),
        fields: vec![],
        type_args: vec![],
    })
}

pub(crate) fn program(body: Vec<Stmt>) -> Program {
    Program {
        functions: vec![FnDecl {
            is_lemma: false,
            is_ghost: false,
            is_pub: false,
            crate_name: String::new(),
            name: "test".into(),
            params: vec![],
            ret_ty: Type::Unit,
            ret_ownership: Ownership::Copy,
            ret_refinement: None,
            effects: vec![],
            requires: vec![],
            ensures: vec![],
            decreases: None,
            body,
            type_params: vec![],
            type_bounds: vec![],
            mono_origin: None,
            method_of: None,
            method_name: None,
            is_extern_c: false,
            span: SPAN,
        }],
        ..Program::default()
    }
}

fn assert_module_reference(p: &Program, e: &Expr, original: &str) {
    let ExprKind::Var(name) = &e.kind else {
        panic!("{} lost its typed declaration", e.to_source())
    };
    assert_ne!(name, original);
    let binding = p.consts.iter().find(|c| c.name == *name).unwrap();
    let source = p.consts.iter().find(|c| c.name == original).unwrap();
    assert_eq!(binding.ty, source.ty);
    assert!(matches!(&binding.value.kind, ExprKind::Var(n) if n == original));
}

#[test]
fn defaults_bind_module_consts_and_patterns_but_preserve_arm_locals() {
    let default = expr(ExprKind::MatchExpr {
        scrutinee: Box::new(var("ModeValue")),
        arms: vec![MatchArm {
            origin: Default::default(),
            inout: false,
            pattern: Some(var("ModeValue")),
            binding: None,
            body: vec![bind("N", var("N")), tail(var("N"))],
        }],
    });
    let mut p = program(vec![
        bind("ModeValue", int(2)),
        bind("N", int(77)),
        tail(literal("Cfg")),
    ]);
    p.consts = vec![
        constant(
            "N",
            Type::I64,
            expr(ExprKind::Cast(
                Box::new(expr(ExprKind::Float(10f64.to_bits()))),
                Type::I64,
            )),
        ),
        constant(
            "ModeValue",
            Type::Enum("Mode".into()),
            expr(ExprKind::EnumVariant {
                enum_name: "Mode".into(),
                variant: "Safe".into(),
                payload: None,
                type_args: vec![],
            }),
        ),
    ];
    p.structs.push(structure("Cfg", Type::I64, default));
    resolve_surface(&mut p).unwrap();
    let StmtKind::LetMatch {
        scrutinee, arms, ..
    } = &p.functions[0].body[2].kind
    else {
        panic!()
    };
    assert_module_reference(&p, scrutinee, "ModeValue");
    assert_module_reference(&p, arms[0].pattern.as_ref().unwrap(), "ModeValue");
    let StmtKind::Let { value, .. } = &arms[0].body[0].kind else {
        panic!()
    };
    assert_module_reference(&p, value, "N");
    assert!(
        matches!(&arms[0].body[1].kind, StmtKind::Expr(Expr { kind: ExprKind::Var(n), .. }) if n == "N")
    );
    resolve_surface(&mut p).unwrap();
    assert_eq!(p.consts.len(), 4);
}

#[test]
fn defaults_reject_free_caller_names_even_in_unused_declarations() {
    let assignment = stmt(StmtKind::Assign {
        name: "caller".into(),
        value: int(1),
    });
    for default in [
        var("caller"),
        branch(vec![assignment, tail(int(0))], int(1)),
    ] {
        let mut p = program(vec![bind("caller", int(77))]);
        p.structs.push(structure("S", Type::I64, default));
        let error = resolve_surface(&mut p).unwrap_err();
        assert!(error.contains("caller") && error.contains("3:4") && error.contains("default"));
    }
}

#[test]
fn f32_default_preserves_typed_rounding_boundary() {
    let mut p = program(vec![tail(literal("S"))]);
    p.consts = vec![
        constant("X", Type::F32, expr(ExprKind::Float(0.1f64.to_bits()))),
        constant(
            "Y",
            Type::F64,
            expr(ExprKind::Cast(Box::new(var("X")), Type::F64)),
        ),
    ];
    p.structs.push(structure("S", Type::F64, var("Y")));
    resolve_surface(&mut p).unwrap();
    let default = p.structs[0].defaults[0].as_ref().unwrap();
    fn value(e: &Expr, p: &Program) -> f64 {
        let (v, ty) = match &e.kind {
            ExprKind::Float(bits) => return f64::from_bits(*bits),
            ExprKind::Var(name) => {
                let c = p.consts.iter().find(|c| c.name == *name).unwrap();
                (value(&c.value, p), &c.ty)
            }
            ExprKind::Cast(inner, ty) => (value(inner, p), ty),
            _ => panic!(),
        };
        if *ty == Type::F32 {
            (v as f32) as f64
        } else {
            v
        }
    }
    assert_eq!(value(default, &p).to_bits(), (0.1f32 as f64).to_bits());
    assert_module_reference(&p, default, "Y");
}

#[test]
fn inferred_match_and_block_tails_snapshot_array_before_index_effects() {
    let array = expr(ExprKind::ArrayLit(vec![int(1), int(2)]));
    let block = vec![bind("local", array.clone()), tail(var("local"))];
    for declaration in [
        stmt(StmtKind::LetMatch {
            name: "a".into(),
            ownership: Ownership::Copy,
            ty: Type::Infer,
            refinement: None,
            scrutinee: int(0),
            arms: vec![MatchArm {
                origin: Default::default(),
                inout: false,
                pattern: None,
                binding: None,
                body: block.clone(),
            }],
        }),
        bind(
            "a",
            branch(
                block.clone(),
                expr(ExprKind::MatchExpr {
                    scrutinee: Box::new(int(1)),
                    arms: vec![MatchArm {
                        origin: Default::default(),
                        inout: false,
                        pattern: None,
                        binding: None,
                        body: block,
                    }],
                }),
            ),
        ),
    ] {
        let write = stmt(StmtKind::IndexAssign {
            fields: vec![],
            array: "a".into(),
            index: int(0),
            value: int(9),
        });
        let index = branch(vec![write, tail(int(0))], int(0));
        let mut p = program(vec![
            declaration,
            tail(expr(ExprKind::Index(Box::new(var("a")), Box::new(index)))),
        ]);
        resolve_surface(&mut p).unwrap();
        let body = &p.functions[0].body;
        let StmtKind::Let { name, value, .. } = &body[1].kind else {
            panic!("missing base snapshot")
        };
        assert_eq!(value.to_source(), "a");
        assert!(matches!(&body[2].kind, StmtKind::LetMatch { .. }));
        let StmtKind::Expr(Expr {
            kind: ExprKind::Index(base, _),
            ..
        }) = &body[3].kind
        else {
            panic!()
        };
        assert_eq!(&base.to_source(), name);
    }
}

fn with_nested_default(stmt: Stmt) -> Program {
    let mut p = program(vec![stmt]);
    p.structs = vec![
        structure("Outer", Type::Struct("Inner".into()), literal("Inner")),
        structure(
            "Inner",
            Type::Bool,
            branch(
                vec![tail(expr(ExprKind::Bool(true)))],
                expr(ExprKind::Bool(false)),
            ),
        ),
    ];
    p
}

fn condition() -> Expr {
    let inner = expr(ExprKind::FieldAccess(
        Box::new(literal("Outer")),
        "a".into(),
    ));
    expr(ExprKind::FieldAccess(Box::new(inner), "a".into()))
}

#[test]
fn omitted_nested_control_stays_in_short_circuit_arm() {
    for (op, arm) in [(BinOp::And, 0), (BinOp::Or, 1)] {
        let cond = expr(ExprKind::BinOp(
            op,
            Box::new(expr(ExprKind::Bool(arm == 1))),
            Box::new(condition()),
        ));
        let mut p = with_nested_default(tail(cond));
        resolve_surface(&mut p).unwrap();
        let StmtKind::LetMatch { arms, .. } = &p.functions[0].body[0].kind else {
            panic!()
        };
        assert!(matches!(&arms[arm].body[0].kind, StmtKind::LetMatch { .. }));
        assert_eq!(arms[1 - arm].body.len(), 1);
    }
}

#[test]
fn while_evaluates_hidden_control_in_test_prefix() {
    let mut p = with_nested_default(stmt(StmtKind::While {
        test_prefix: vec![],
        cond: condition(),
        invariants: vec![],
        decreases: None,
        body: vec![],
    }));
    resolve_surface(&mut p).unwrap();
    let [Stmt {
        kind: StmtKind::While {
            test_prefix, cond, ..
        },
        ..
    }] = p.functions[0].body.as_slice()
    else {
        panic!()
    };
    assert!(matches!(test_prefix[0].kind, StmtKind::LetMatch { .. }));
    assert!(!crate::surface::expr_has_control(cond));
}

fn option(ty: Type) -> Type {
    Type::Generic {
        name: "Option".into(),
        args: vec![ty],
    }
}

fn some(arg: Expr) -> Expr {
    expr(ExprKind::EnumVariant {
        enum_name: String::new(),
        variant: "Some".into(),
        type_args: vec![],
        payload: Some(Box::new(arg)),
    })
}

fn option_decl() -> EnumDecl {
    EnumDecl {
        name: "Option".into(),
        type_params: vec!["T".into()],
        variants: vec![
            EnumVariantDecl {
                name: "Some".into(),
                discriminant: 0,
                payload: Some(Type::TypeParam("T".into())),
            },
            EnumVariantDecl {
                name: "None".into(),
                discriminant: 1,
                payload: None,
            },
        ],
        span: SPAN,
        is_pub: false,
        crate_name: String::new(),
        mono_origin: None,
    }
}

#[test]
fn nested_payload_literals_share_a_single_typed_fallback() {
    let arm = |pattern, value| MatchArm {
        origin: Default::default(),
        inout: false,
        pattern,
        binding: None,
        body: vec![tail(value)],
    };
    let mut p = program(vec![stmt(StmtKind::Match {
        scrutinee: var("o"),
        arms: vec![
            arm(Some(some(some(int(-1)))), int(1)),
            arm(Some(some(some(int(56)))), int(2)),
            arm(Some(some(some(var("x")))), var("x")),
            arm(None, int(0)),
        ],
    })]);
    p.enums.push(option_decl());
    p.functions[0].params.push(Param {
        name: "o".into(),
        ty: option(option(Type::I64)),
        ownership: Ownership::View,
        refinement: None,
        span: SPAN,
    });
    resolve_surface(&mut p).unwrap();
    let mut block = &p.functions[0].body;
    let mut source = "o";
    for expected in [option(Type::I64), Type::I64] {
        let StmtKind::Match { scrutinee, arms } = &block[0].kind else {
            panic!()
        };
        assert_eq!(scrutinee.to_source(), source);
        assert!(matches!(&arms[0].pattern.as_ref().unwrap().kind,
            ExprKind::EnumVariant { enum_name, type_args, payload: None, .. }
                if enum_name == "Option" && type_args == &[expected]));
        source = arms[0].binding.as_deref().unwrap();
        block = &arms[0].body;
    }
    let StmtKind::Match { scrutinee, arms } = &block[0].kind else {
        panic!()
    };
    assert_eq!(scrutinee.to_source(), source);
    assert_eq!(arms.len(), 3);
    assert_eq!(
        arms[0].pattern.as_ref().unwrap().pattern_integer(),
        Some(-1)
    );
    assert_eq!(
        arms[1].pattern.as_ref().unwrap().pattern_integer(),
        Some(56)
    );
    assert!(arms[2].pattern.is_none());
    assert!(matches!(&arms[2].body[0].kind,
        StmtKind::Let { name, ownership: Ownership::Copy, value, .. }
            if name == "x" && value.to_source() == source));
}

#[test]
fn fallback_uses_whole_only_after_the_nested_guard_misses() {
    check_guarded_fallback(2);
}

#[test]
fn fallback_rebuilds_a_single_variant_after_the_guard_misses() {
    check_guarded_fallback(1);
}

fn check_guarded_fallback(depth: usize) {
    let subject = "word_local_subject_0";
    let mut pattern = var("m");
    let mut ty = BuiltinResource::File.ty();
    for _ in 0..depth {
        pattern = expr(ExprKind::EnumVariant {
            enum_name: "Option".into(),
            variant: "Some".into(),
            payload: Some(Box::new(pattern)),
            type_args: vec![],
        });
        ty = option(ty);
    }
    let guard = expr(ExprKind::Call {
        callee: "inspect".into(),
        args: vec![var("m")],
        type_args: vec![],
    });
    let arm = |pattern, body| MatchArm {
        origin: Default::default(),
        inout: false,
        pattern,
        binding: None,
        body,
    };
    let mut p = program(vec![stmt(StmtKind::Match {
        scrutinee: var(subject),
        arms: vec![
            arm(
                Some(pattern),
                vec![bind(PATTERN_GUARD, guard), tail(var("m"))],
            ),
            arm(None, vec![bind("other", var(subject)), tail(var("other"))]),
        ],
    })]);
    p.enums.push(option_decl());
    p.functions[0].params.push(Param {
        name: subject.into(),
        ty,
        ownership: Ownership::Own,
        refinement: None,
        span: SPAN,
    });
    assert!(crate::program_has_control_exprs(&p));
    crate::resolve_names_and_defaults(&mut p).unwrap();
    let mut block = &p.functions[0].body;
    let mut source = subject;
    let mut parents = Vec::new();
    for _ in 0..depth {
        let StmtKind::Match { scrutinee, arms } = &block[0].kind else {
            panic!()
        };
        assert_eq!(scrutinee.to_source(), source);
        let some = arms.iter().find(|a| a.binding.is_some()).unwrap();
        parents.push(source);
        source = some.binding.as_deref().unwrap();
        block = &some.body;
    }
    let StmtKind::Match { scrutinee, arms } = &block[0].kind else {
        panic!()
    };
    let ExprKind::MatchExpr { arms: guard, .. } = &scrutinee.kind else {
        panic!()
    };
    let binds = |s: &Stmt, mode| {
        matches!(&s.kind,
        StmtKind::Let { name, ownership, value, .. }
            if name == "m" && *ownership == mode && value.to_source() == source)
    };
    assert!(binds(&guard[0].body[0], Ownership::View));
    assert!(binds(&arms[0].body[0], Ownership::Copy));
    let fallback = &arms[1].body;
    assert_eq!(fallback.len(), depth + 2);
    for (s, parent) in fallback.iter().zip(parents.into_iter().rev()) {
        let StmtKind::Let { name, value, .. } = &s.kind else {
            panic!()
        };
        assert_eq!(name, parent);
        assert!(
            matches!(&value.kind, ExprKind::EnumVariant { variant, payload: Some(arg), .. }
            if variant == "Some" && arg.to_source() == source)
        );
        source = parent;
    }
    assert!(
        matches!(&fallback[depth].kind, StmtKind::Let { name, value, .. }
        if name == "other" && value.to_source() == subject)
    );
}

#[test]
#[ignore = "requires WORDC pointing to a freshly built word-cli binary"]
fn fallback_uses_whole_drops_each_string_once() {
    let output = std::process::Command::new(std::env::var_os("WORDC").unwrap())
        .env(
            "WORD_STD",
            concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/word-std"),
        )
        .args([
            "run",
            "--interp",
            "--leak-check",
            "--no-cache",
            "--jobs=1",
            "tests/fallback_uses_whole.word",
        ])
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    let expected = [
        "6\n103\n42\n0\n4\n",
        "3\n11\n-1\n",
        "11\n107\n1005\n",
        "4\n13\n22\n",
        "3\n32\n-1\n",
    ];
    assert_eq!(output.stdout, expected.concat().as_bytes());
    assert!(
        String::from_utf8_lossy(&output.stderr)
            .lines()
            .any(|line| line == "live_heap_blocks=0"),
        "{output:?}"
    );
}

#[test]
fn match_pattern_control_runs_only_after_earlier_arms_miss() {
    let pattern = expr(ExprKind::BinOp(
        BinOp::Or,
        Box::new(expr(ExprKind::Bool(true))),
        Box::new(condition()),
    ));
    let mut p = with_nested_default(stmt(StmtKind::Match {
        scrutinee: expr(ExprKind::Bool(false)),
        arms: vec![
            MatchArm {
                origin: Default::default(),
                inout: false,
                pattern: Some(expr(ExprKind::Bool(false))),
                binding: None,
                body: vec![],
            },
            MatchArm {
                origin: Default::default(),
                inout: false,
                pattern: Some(pattern),
                binding: None,
                body: vec![],
            },
            MatchArm {
                origin: Default::default(),
                inout: false,
                pattern: None,
                binding: None,
                body: vec![],
            },
        ],
    }));
    resolve_surface(&mut p).unwrap();
    let body = &p.functions[0].body;
    let StmtKind::Match { arms, .. } = &body.last().unwrap().kind else {
        panic!()
    };
    assert_eq!(arms.len(), 2);
    assert!(arms[1].pattern.is_none());
    let StmtKind::LetMatch { arms: guarded, .. } = &arms[1].body[0].kind else {
        panic!()
    };
    assert!(matches!(
        &guarded[1].body[0].kind,
        StmtKind::LetMatch { .. }
    ));
    assert!(matches!(&arms[1].body[1].kind, StmtKind::Match { .. }));
}

#[test]
fn expanded_default_keeps_range_origin_and_binds_v_only_in_the_predicate() {
    let origin = word_ast::NodeKey {
        source_item: (0, 1),
        lexical_child_path: vec![2],
        expansion_role: word_ast::ExpansionRole::Written,
    };
    let range = RangeSpec {
        lower: var("v"),
        upper: expr(ExprKind::SpecInt(BoundLit(i128::from(u64::MAX)))),
        upper_closed: true,
        subject: Subject::Binding(()),
        origin: origin.clone(),
    }
    .into_predicate(SPAN);
    let predicate = expr(ExprKind::BinOp(
        BinOp::Gt,
        Box::new(var("v")),
        Box::new(int(0)),
    ));
    let binding = stmt(StmtKind::Let {
        name: "x".into(),
        ownership: Ownership::Copy,
        ty: Type::U64,
        refinement: Some(expr(ExprKind::BinOp(
            BinOp::And,
            Box::new(predicate),
            Box::new(range),
        ))),
        value: branch(vec![tail(int(3))], int(4)),
    });
    let default = branch(vec![binding, tail(var("x"))], int(0));
    let mut p = program(vec![bind("v", int(77)), tail(literal("Cfg"))]);
    p.consts.push(constant("v", Type::U64, int(2)));
    p.structs.push(structure("Cfg", Type::U64, default));
    resolve_surface(&mut p).unwrap();
    let StmtKind::LetMatch { arms, .. } = &p.functions[0].body[1].kind else {
        panic!()
    };
    let StmtKind::LetMatch {
        refinement: Some(r),
        ..
    } = &arms[0].body[0].kind
    else {
        panic!()
    };
    let ExprKind::BinOp(BinOp::And, pred, range) = &r.kind else {
        panic!()
    };
    assert_eq!(pred.to_source(), "(v > 0)");
    let spec = range.range_spec().unwrap();
    assert_eq!(spec.origin, origin);
    assert_eq!(spec.subject, Subject::Binding(()));
    assert_module_reference(&p, spec.lower, "v");
    assert!(matches!(spec.upper.kind, ExprKind::SpecInt(BoundLit(n)) if n == i128::from(u64::MAX)));
}

#[test]
fn proof_indexing_uses_only_a_unique_sequence_model() {
    let index = expr(ExprKind::Index(Box::new(var("xs")), Box::new(int(0))));
    let mut p = program(vec![tail(index.clone())]);
    let mut decl = structure("Buffer", Type::I64, int(0));
    let model = ModelField {
        is_key: false,
        is_ghost: true,
        name: "items".into(),
        ty: Type::Generic {
            name: "Seq".into(),
            args: vec![Type::Bool],
        },
        expr: expr(ExprKind::Call {
            callee: "seq_empty".into(),
            args: vec![],
            type_args: vec![],
        }),
        span: SPAN,
    };
    decl.models.push(model.clone());
    p.structs.push(decl);
    let f = &mut p.functions[0];
    f.params.push(Param {
        name: "xs".into(),
        ty: Type::Struct("Buffer".into()),
        ownership: Ownership::View,
        refinement: None,
        span: SPAN,
    });
    f.requires.push(index);
    let mut ambiguous = p.clone();
    ambiguous.structs[0].models.push(ModelField {
        name: "other".into(),
        ..model
    });
    resolve_surface(&mut p).unwrap();
    assert_eq!(p.functions[0].requires[0].to_source(), "vec_at(xs, 0)");
    assert!(
        matches!(&p.functions[0].body[0].kind, StmtKind::Expr(e) if matches!(e.kind, ExprKind::Index(..)))
    );
    resolve_surface(&mut ambiguous).unwrap();
    assert!(matches!(
        ambiguous.functions[0].requires[0].kind,
        ExprKind::Index(..)
    ));
}
