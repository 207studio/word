use super::*;

#[test]
fn placement_boundary_is_send_and_sync() {
    fn shareable<T: Send + Sync>() {}
    shareable::<Context<'_, '_>>();
    shareable::<Placed>();
    shareable::<BorrowReport>();
}

fn call(line: usize, callee: &str, args: Vec<ExprKind>) -> Expr {
    let span = Span::new(line, 1);
    Expr {
        kind: ExprKind::Call {
            callee: callee.into(),
            args: args.into_iter().map(|kind| Expr { kind, span }).collect(),
            type_args: vec![],
        },
        span,
    }
}

fn function(name: &str, before: Option<Expr>, ret: Expr) -> FnDecl {
    let span = ret.span;
    let mut body = Vec::new();
    if let Some(expr) = before {
        body.push(Stmt {
            span: expr.span,
            kind: StmtKind::Expr(expr),
        });
    }
    body.push(Stmt {
        span,
        kind: StmtKind::Return(ret),
    });
    FnDecl {
        is_pub: false,
        crate_name: String::new(),
        name: name.into(),
        params: vec![Param {
            name: "p".into(),
            ownership: Ownership::Copy,
            ty: Type::I64,
            refinement: None,
            span,
        }],
        ret_ty: Type::I64,
        ret_ownership: Ownership::Copy,
        ret_refinement: None,
        effects: vec!["mem".into(), "raw_mem".into()],
        requires: vec![],
        ensures: vec![],
        decreases: None,
        body,
        type_params: vec![],
        type_bounds: vec![],
        mono_origin: None,
        method_of: None,
        method_name: None,
        is_lemma: false,
        is_ghost: false,
        is_extern_c: false,
        span,
    }
}

#[test]
fn only_a_backedge_exposes_freed_memory_to_the_next_iteration() {
    use ExprKind::{Int, Var};
    let check = |edge| {
        let span = Span::new(1, 1);
        let mut f = function("loop", None, Expr { kind: Int(0), span });
        let action = |kind| Stmt { span, kind };
        let read = call(2, "mem.load_i64", vec![Var("p".into()), Int(0)]);
        let release = call(3, "mem.free", vec![Var("p".into()), Int(8)]);
        f.body.insert(
            0,
            action(StmtKind::While {
                test_prefix: vec![],
                cond: Expr {
                    kind: ExprKind::Bool(true),
                    span,
                },
                invariants: vec![],
                decreases: None,
                body: vec![
                    action(StmtKind::Expr(read)),
                    action(StmtKind::Expr(release)),
                    action(edge),
                ],
            }),
        );
        let empty = BTreeMap::new();
        let program = Program::default();
        analyze(
            Context {
                table: &TypeTable::new(&program),
                callee_keys: &BTreeMap::new(),
                derefs: &BTreeMap::new(),
                frees: &empty,
                returns: &empty,
                placements: &prov::Placements::new(),
                drops: &BTreeMap::new(),
                element_sweeps: &BTreeSet::new(),
                explicit: &empty,
                track: true,
                track_fresh_cells: true,
            },
            &f,
            false,
        )
        .0
        .diags
    };
    assert!(check(StmtKind::Break).is_empty());
    let errors = check(StmtKind::Continue);
    assert!(
        errors
            .iter()
            .any(|(span, message)| span.line == 2 && message.contains("use-after-free")),
        "{errors:?}"
    );
}

#[test]
fn realloc_invalidates_only_the_old_pointer_across_calls() {
    use ExprKind::{Int, Var};
    let pointer = || Var("p".into());
    let grow = |line| call(line, "grow", vec![pointer()]);
    let load = |line, address| call(line, "mem.load_i64", vec![address, Int(0)]);
    let program = Program {
        functions: vec![
            function("bad", Some(grow(1)), load(2, pointer())),
            function("good", None, load(3, grow(3).kind)),
            function(
                "grow",
                None,
                call(4, "mem.realloc", vec![pointer(), Int(8), Int(32)]),
            ),
        ],
        ..Program::default()
    };
    let bodies = program
        .functions
        .iter()
        .map(|f| (f.name.clone(), (f, false)))
        .collect();
    let empty = BTreeMap::new();
    let placed = place_all(
        Context {
            table: &TypeTable::new(&program),
            callee_keys: &BTreeMap::new(),
            derefs: &BTreeMap::new(),
            frees: &empty,
            returns: &empty,
            placements: &prov::Placements::new(),
            drops: &BTreeMap::new(),
            element_sweeps: &BTreeSet::new(),
            explicit: &empty,
            track: true,
            track_fresh_cells: true,
        },
        &bodies,
    );
    assert_eq!(placed.asked["bad"], BTreeSet::from(["grow".into()]));
    let growth = &placed.placements["grow"];
    assert!(growth.kills.contains_key(&(0, String::new())));
    assert_eq!(growth.rets[""], OutSlot::from([(Outside::Fresh(0), false)]));
    assert!(placed.reports["grow"].diags.is_empty());
    assert!(placed.reports["good"].diags.is_empty());
    assert_eq!(
        placed.reports["bad"].diags,
        [(
            Span::new(2, 1),
            "use-after-free: `p` points into a buffer that was (or may have been) freed".into()
        )]
    );
}

#[test]
fn inout_replacement_reaches_the_owner_before_its_next_use() {
    use ExprKind::{Int, Var};
    let check = |read: &str| {
        let mut f = function(
            "replace",
            None,
            call(6, "mem.load_i64", vec![Var(read.into()), Int(0)]),
        );
        let mut push = |line, kind| {
            f.body.insert(
                line - 1,
                Stmt {
                    span: Span::new(line, 1),
                    kind,
                },
            )
        };
        push(
            1,
            StmtKind::Let {
                name: "old".into(),
                ty: Type::I64,
                ownership: Ownership::Copy,
                refinement: None,
                value: Expr {
                    kind: Var("p".into()),
                    span: Span::new(1, 1),
                },
            },
        );
        push(
            2,
            StmtKind::Let {
                name: "q".into(),
                ty: Type::I64,
                ownership: Ownership::Copy,
                refinement: None,
                value: call(1, "mem.alloc", vec![Int(8)]),
            },
        );
        push(
            3,
            StmtKind::Let {
                name: "alias".into(),
                ty: Type::I64,
                ownership: Ownership::Inout,
                refinement: None,
                value: Expr {
                    kind: Var("p".into()),
                    span: Span::new(2, 1),
                },
            },
        );
        push(
            4,
            StmtKind::Assign {
                name: "alias".into(),
                value: Expr {
                    kind: Var("q".into()),
                    span: Span::new(3, 1),
                },
            },
        );
        push(
            5,
            StmtKind::Expr(call(5, "mem.free", vec![Var("q".into()), Int(8)])),
        );
        let empty = BTreeMap::new();
        let program = Program::default();
        analyze(
            Context {
                table: &TypeTable::new(&program),
                callee_keys: &BTreeMap::new(),
                derefs: &BTreeMap::new(),
                frees: &empty,
                returns: &empty,
                placements: &prov::Placements::new(),
                drops: &BTreeMap::new(),
                element_sweeps: &BTreeSet::new(),
                explicit: &empty,
                track: true,
                track_fresh_cells: true,
            },
            &f,
            false,
        )
        .0
        .diags
    };
    assert!(check("old").is_empty());
    let errors = check("p");
    assert!(
        errors
            .iter()
            .any(|(span, message)| span.line == 6 && message.contains("use-after-free")),
        "{errors:?}"
    );
}

#[test]
fn wildcard_write_updates_existing_exact_index_and_keeps_sibling_separate() {
    let mut ids = prov::Ids::new();
    let q = ids.id(prov::Source::Entry(0));
    let p = ids.id(prov::Source::Entry(1));
    let mut paths = prov::Paths::new();
    prov::write(&mut paths, ".left[0]", &prov::single(q), true);
    prov::write(&mut paths, ".right[0]", &prov::single(q), true);
    prov::write(&mut paths, ".left[*]", &prov::single(p), false);

    let freed = prov::Freed::new();
    let left0 = ids.project(&paths, ".left[0]", &freed, 0);
    let right0 = ids.project(&paths, ".right[0]", &freed, 0);
    let left_origins = prov::flatten(&left0);
    let right_origins = prov::flatten(&right0);
    assert!(left_origins.contains_key(&p), "{left_origins:?}");
    assert!(left_origins.contains_key(&q), "{left_origins:?}");
    assert!(!right_origins.contains_key(&p), "{right_origins:?}");
    assert!(right_origins.contains_key(&q), "{right_origins:?}");

    let mut overflow = prov::Paths::new();
    for idx in 0..520 {
        prov::write(&mut overflow, &format!("[{idx}]"), &prov::single(q), true);
    }
    prov::write(&mut overflow, "[*]", &prov::single(p), false);
    let collapsed = prov::flatten(&overflow);
    assert!(collapsed.contains_key(&p), "{collapsed:?}");
    assert!(collapsed.contains_key(&q), "{collapsed:?}");
}

#[test]
fn slice_writes_follow_branch_results_and_survive_rebinding_the_source() {
    use ExprKind::{Int, Var};
    let span = Span::new(1, 1);
    let expr = |kind| Expr { kind, span };
    let stmt = |kind| Stmt { kind, span };
    let var = |name: &str| Var(name.into());
    let slice = |name: &str| call(1, "slice.from_array", vec![var(name), Int(0), Int(1)]);
    let bind = |name: &str, value| {
        stmt(StmtKind::Let {
            name: name.into(),
            ownership: Ownership::Copy,
            ty: Type::Infer,
            refinement: None,
            value,
        })
    };
    let branch = |name: &str| {
        vec![stmt(StmtKind::Expr(call(
            2,
            "slice.sub",
            vec![var(name), Int(0), Int(1)],
        )))]
    };
    let mut second = function("second", None, expr(var("q")));
    second.ret_ty = Type::Slice(Box::new(Type::I64));
    second.params[0].ty = second.ret_ty.clone();
    let mut q = second.params[0].clone();
    q.name = "q".into();
    second.params.push(q);
    let program = Program {
        functions: vec![second],
        ..Program::default()
    };
    let table = TypeTable::new(&program);
    let check = |use_match, forward, name: &str| {
        let read = ExprKind::Index(Box::new(expr(var(name))), Box::new(expr(Int(0))));
        let mut f = function("f", None, call(6, "mem.load_i64", vec![read, Int(0)]));
        let cond = expr(ExprKind::BinOp(
            BinOp::Ne,
            Box::new(expr(var("p"))),
            Box::new(expr(Int(0))),
        ));
        let choice = if use_match {
            stmt(StmtKind::LetMatch {
                name: "out".into(),
                ownership: Ownership::Copy,
                ty: Type::Infer,
                refinement: None,
                scrutinee: cond,
                arms: [(true, "s"), (false, "t")]
                    .into_iter()
                    .map(|(flag, n)| MatchArm {
                        origin: ArmOrigin::Written,
                        inout: false,
                        pattern: Some(expr(ExprKind::Bool(flag))),
                        binding: None,
                        body: branch(n),
                    })
                    .collect(),
            })
        } else {
            bind(
                "out",
                expr(ExprKind::IfExpr {
                    cond: Box::new(cond),
                    then_body: branch("s"),
                    else_body: branch("t"),
                }),
            )
        };
        let array = || expr(ExprKind::ArrayLit(vec![expr(Int(0))]));
        let result = if forward {
            bind(
                "result",
                call(3, "second", vec![slice("z").kind, var("out")]),
            )
        } else {
            bind("result", expr(var("out")))
        };
        f.body.splice(
            ..0,
            [
                bind("x", array()),
                bind("y", array()),
                bind("z", array()),
                bind("s", slice("x")),
                bind("t", slice("y")),
                choice,
                result,
                stmt(StmtKind::Assign {
                    name: "s".into(),
                    value: slice("z"),
                }),
                stmt(StmtKind::Expr(call(
                    4,
                    "slice.set",
                    vec![var("result"), Int(0), var("p")],
                ))),
                stmt(StmtKind::Expr(call(5, "mem.free", vec![var("p"), Int(8)]))),
            ],
        );
        let empty = BTreeMap::new();
        analyze(
            Context {
                table: &table,
                callee_keys: &BTreeMap::new(),
                derefs: &BTreeMap::new(),
                frees: &empty,
                returns: &empty,
                placements: &prov::Placements::new(),
                drops: &BTreeMap::new(),
                element_sweeps: &BTreeSet::new(),
                explicit: &empty,
                track: true,
                track_fresh_cells: true,
            },
            &f,
            false,
        )
        .0
        .diags
    };
    for (use_match, forward) in [(false, false), (true, false), (false, true), (true, true)] {
        for name in ["x", "y"] {
            let errors = check(use_match, forward, name);
            assert!(
                errors
                    .iter()
                    .any(|(at, msg)| at.line == 6 && msg.contains("use-after-free")),
                "{use_match} {forward} {name} {errors:?}"
            );
        }
        assert!(check(use_match, forward, "z").is_empty());
    }
}
