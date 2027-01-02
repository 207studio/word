use super::*;

#[test]
fn shared_wildcards_preserve_default_origins_and_isolate_writes() {
    let mut ids = Ids::new();
    let roots = [0, 1].map(|i| ids.id(Source::Entry(i)));
    let value = ids.id(Source::Entry(2));
    let mut shared = Paths::new();
    for holder in roots {
        let default = content(&mut ids, holder);
        let old = ids.project(&default, ANY_INDEX, &Freed::new(), 0);
        embed(&mut shared, ANY_INDEX, &old);
    }
    write(&mut shared, "[*].ptr", &single(value), false);
    let shared = Rc::new(shared);
    let [mut a, b] = roots.map(|holder| Cell {
        shared: Some((cell_origin(&mut ids, holder), shared.clone())),
        paths: Default::default(),
    });
    for (cell, holder) in [(&a, roots[0]), (&b, roots[1])] {
        let mut expected = content(&mut ids, holder);
        embed(&mut expected, "", &shared);
        assert_eq!(**cell, expected);
        assert_eq!(
            ids.project(cell, ANY_INDEX, &Freed::new(), 0),
            ids.project(&shared, ANY_INDEX, &Freed::new(), 0)
        );
    }
    a.get_mut("[*].ptr").unwrap().insert(value, KILLED);
    assert!(a.shared.is_none());
    assert_eq!(a["[*].ptr"][&value], KILLED);
    assert_eq!(b["[*].ptr"][&value], 0);
}

#[test]
fn coverage_indexes_current_and_aged_origins_separately() {
    let mut ids = Ids::new();
    let root = ids.id(Source::Site(Span::new(1, 1), 0, 0));
    let child = ids.field(root, ".buf");
    let pointer = ids.field(child, ".ptr");
    let previous = ids.aged(pointer, &BTreeSet::from([root.0]));
    let sibling = ids.field(root, ".other");
    for i in 1..=300 {
        let site = ids.id(Source::Site(Span::new(1, 1), i, 0));
        ids.field(site, ".buf.ptr");
    }
    assert_eq!(ids.coverage_work(root), 4);
    assert_eq!(
        ids.covered_by(root),
        Origins::from([root, child, pointer, sibling])
    );
    assert_eq!(ids.covered_by(child), Origins::from([child, pointer]));
    assert_eq!(
        ids.covered_by((root.0, true)),
        Origins::from([(root.0, true), previous])
    );
}

#[test]
fn placement_boundary_is_send_and_sync() {
    fn shareable<T: Send + Sync>() {}
    shareable::<Context<'_, '_>>();
    shareable::<Placed>();
    shareable::<BorrowReport>();
}

#[test]
fn fresh_overflow_preserves_links_and_merges_deaths() {
    use Outside::Fresh;
    let mut out = Placement::default();
    let references = OutSlot::from([(Fresh(1), false), (Fresh(2), false), (Fresh(3), false)]);
    out.rets.insert(String::new(), references.clone());
    out.exits.insert((0, String::new()), references.clone());
    out.cells
        .insert((0, String::new(), "[|0]".into()), references.clone());
    out.fresh_cells.insert((4, "[|0]".into()), references);
    for id in 1..=3 {
        out.fresh_cells
            .insert((id, "[|0]".into()), OutSlot::from([(Fresh(4), id == 3)]));
    }
    out.coarsen(5);
    let merged = OutSlot::from([(Fresh(0), false), (Fresh(1), false)]);
    assert_eq!(out.rets[""], merged);
    assert_eq!(out.exits[&(0, String::new())], merged);
    assert_eq!(out.cells[&(0, String::new(), "[|0]".into())], merged);
    assert_eq!(out.fresh_cells.len(), 3);
    assert_eq!(out.fresh_cells[&(2, "[|0]".into())], merged);
    for id in 0..2 {
        assert_eq!(
            out.fresh_cells[&(id, "[|0]".into())],
            OutSlot::from([(Fresh(2), id == 0)])
        );
    }
}

#[test]
fn fresh_cell_key_merges_canonicalize_nested_origins() {
    use Outside::Fresh;
    let mut out = Placement::default();
    out.rets
        .insert(String::new(), (0..4).map(|id| (Fresh(id), false)).collect());
    for (parent, child) in [(0, 4), (2, 5), (3, 6)] {
        out.fresh_cells.insert(
            (parent, "[|0]".into()),
            OutSlot::from([(Fresh(child), false)]),
        );
    }
    out.coarsen(7);
    assert_eq!(
        out.fresh_cells[&(0, "[|0]".into())],
        OutSlot::from([(Fresh(2), false), (Fresh(3), false)])
    );
    let canonical = out.clone();
    out.coarsen(4);
    assert_eq!(out, canonical);
}

#[test]
fn fresh_exits_keep_independent_fields_and_distinct_lifetimes() {
    use Outside::Fresh;
    let mut out = Placement::default();
    for i in 0..20 {
        let base = 4 * i;
        let slot = (0..4).map(|n| (Fresh(base + n), n < 3)).collect();
        out.exits.insert((0, format!(".ptr{i}")), slot);
    }
    out.coarsen(80);
    for i in 0..20 {
        let base = 3 * i;
        assert_eq!(
            out.exits[&(0, format!(".ptr{i}"))],
            OutSlot::from([
                (Fresh(base), true),
                (Fresh(base + 1), true),
                (Fresh(base + 2), false)
            ])
        );
    }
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
            .any(|d| d.span.line == 2 && d.message.contains("use-after-free")),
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
        [BorrowDiag {
            kind: BorrowKind::UseAfterFree,
            span: Span::new(2, 1),
            message: "use-after-free: `p` points into a buffer that was (or may have been) freed"
                .into()
        }]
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
            .any(|d| d.span.line == 6 && d.message.contains("use-after-free")),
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
fn projection_limits_preserve_origins_and_death_masks() {
    let mut ids = Ids::new();
    let root = ids.id(Source::Entry(0));
    for (prefix, tail) in [("***".to_string(), "*"), (".f".repeat(32), ".next")] {
        let origin = ids.field(root, &prefix);
        assert_ne!(origin, root);
        assert!(!ids.definite_holder(origin));
        let held = single_slot(Slot::from([(origin, KILLED)]));
        let result = ids.project(&held, tail, &Freed::new(), 0);
        assert_eq!(result, held);
    }
}

#[test]
fn key_overflow_unions_all_origins_and_masks_at_any_index() {
    let mut held = Paths::new();
    let mut expected = Slot::new();
    for i in 0..=512 {
        let origin = (i, false);
        let mask = if i == 1 { KILLED } else { 0 };
        expected.insert(origin, mask);
        let value = single_slot(Slot::from([(origin, mask)]));
        write(&mut held, &format!("[|{i}]"), &value, true);
    }
    assert_eq!(held, Paths::from([(ANY_INDEX.into(), expected)]));
}

#[test]
fn numerous_releases_keep_their_dereference_paths() {
    let mut placement = Placement::default();
    let mut ids = Ids::new();
    let root = ids.id(Source::Entry(0));
    let mut targets = Vec::new();
    for i in 0..=prov::KILL_LIMIT {
        let path = format!("*[|{i}]*[|0]");
        targets.push(ids.field(root, &path));
        placement.kills.insert((0, path.clone()), BTreeSet::new());
        placement.uses.insert((0, path));
    }
    placement.coarsen(0);
    assert!(placement.kills.len() <= prov::KILL_LIMIT);
    assert_eq!(placement.uses, placement.kills.keys().cloned().collect());
    let mut freed = Freed::new();
    for (i, path) in &placement.uses {
        assert_eq!(*i, 0);
        assert!(path.ends_with(prov::DESCENDANTS));
        freed.entry(root).or_default().insert(path.clone(), KILLED);
    }
    assert_eq!(ids.killed(root, &freed), 0);
    for target in targets {
        assert_eq!(ids.killed(target, &freed), KILLED);
    }
}

#[test]
fn coarsened_descendants_cover_dereferences_through_fields() {
    let mut placement = Placement::default();
    let mut ids = Ids::new();
    let root = ids.id(Source::Entry(0));
    let mut targets = Vec::new();
    for i in 0..=prov::KILL_LIMIT {
        let path = format!(".pair.f{i}.ptr");
        targets.push(ids.field(root, &format!("{path}*[|0]")));
        let key = (0, format!("{path}**"));
        placement.kills.insert(key.clone(), BTreeSet::new());
        placement.uses.insert(key);
    }
    placement.coarsen(0);
    let key = (0, ".pair**".to_string());
    assert_eq!(placement.uses, BTreeSet::from([key.clone()]));
    assert_eq!(placement.kills, BTreeMap::from([(key, BTreeSet::new())]));
    let holder = ids.field(root, ".pair.f0.ptr");
    let sibling = ids.field(root, ".other.ptr*[|0]");
    let killed = ids.field(root, ".pair**");
    let covered = ids.covered_by(killed);
    assert!(!covered.contains(&holder));
    assert!(!covered.contains(&sibling));
    assert!(targets.iter().all(|o| covered.contains(o)));
}

#[test]
fn coarsening_intersects_guards_and_keeps_wildcard_releases() {
    let mut placement = Placement::default();
    for i in 0..prov::KILL_LIMIT - 1 {
        placement
            .kills
            .insert((0, format!(".f{i}")), BTreeSet::new());
    }
    let mut expected = placement.clone();
    let shared = (1, ".enabled".to_string());
    let parent = (0, ".pair[*]".to_string());
    expected
        .kills
        .insert(parent.clone(), BTreeSet::from([shared.clone()]));
    expected.multi_kills.insert(parent);
    for field in [".pair[*].a", ".pair[*].b"] {
        let key = (0, field.to_string());
        placement
            .kills
            .insert(key.clone(), BTreeSet::from([shared.clone(), key]));
    }
    placement.multi_kills.insert((0, ".pair[*].b".into()));
    placement.coarsen(0);
    assert_eq!(placement, expected);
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
                    .any(|d| d.span.line == 6 && d.message.contains("use-after-free")),
                "{use_match} {forward} {name} {errors:?}"
            );
        }
        assert!(check(use_match, forward, "z").is_empty());
    }
}

const PICKERS: [(&str, bool); 2] = [("pick", false), ("pick2", true)];

fn conditional_owner(name: &str, reassign: bool, free_returned: bool, alias: bool) -> Placed {
    let span = Span::new(1, 1);
    let expr = |kind| Expr { kind, span };
    let stmt = |kind| Stmt { kind, span };
    let var = |n: &str| expr(ExprKind::Var(n.into()));
    let ty = Type::Struct("Buf".into());
    let mut pick = function(name, None, var("r"));
    pick.ret_ty = ty.clone();
    pick.params = ["a", "b", "c"]
        .into_iter()
        .map(|name| Param {
            name: name.into(),
            ownership: if name == "c" {
                Ownership::Copy
            } else {
                Ownership::Own
            },
            ty: if name == "c" { Type::Bool } else { ty.clone() },
            refinement: None,
            span,
        })
        .collect();
    let bind = |value| {
        stmt(StmtKind::Let {
            name: "r".into(),
            ownership: Ownership::Copy,
            ty: ty.clone(),
            refinement: None,
            value,
        })
    };
    if reassign {
        pick.body.splice(
            ..0,
            [
                bind(var("a")),
                stmt(StmtKind::If {
                    cond: expr(ExprKind::UnOp(UnOp::Not, Box::new(var("c")))),
                    then_body: vec![stmt(StmtKind::Assign {
                        name: "r".into(),
                        value: var("b"),
                    })],
                    else_body: vec![],
                }),
            ],
        );
    } else {
        pick.body[0] = stmt(StmtKind::Return(expr(ExprKind::IfExpr {
            cond: Box::new(var("c")),
            then_body: vec![stmt(StmtKind::Expr(var("a")))],
            else_body: vec![stmt(StmtKind::Expr(var("b")))],
        })));
    }
    if free_returned {
        pick.body
            .insert(0, stmt(StmtKind::Expr(free_buf(var("a")))));
    }
    let buf = |name| buf_value(var(name));
    let mut caller = function("caller", None, expr(ExprKind::Int(0)));
    caller.params.push(Param {
        name: "q".into(),
        ..caller.params[0].clone()
    });
    caller.body.insert(
        0,
        bind(call(
            5,
            name,
            vec![
                buf("p"),
                buf(if alias { "p" } else { "q" }),
                ExprKind::Bool(true),
            ],
        )),
    );
    place_buf_owners(pick, caller)
}

fn buf_value(ptr: Expr) -> ExprKind {
    ExprKind::StructLit {
        name: "Buf".into(),
        fields: vec![("ptr".into(), ptr)],
        type_args: vec![],
    }
}

fn free_buf(value: Expr) -> Expr {
    call(
        3,
        "mem.free",
        vec![
            ExprKind::FieldAccess(Box::new(value), "ptr".into()),
            ExprKind::Int(8),
        ],
    )
}

fn place_buf_owners(callee: FnDecl, caller: FnDecl) -> Placed {
    let mut program = buf_program();
    program.functions.extend([callee, caller]);
    place_pickers(&program)
}

fn buf_program() -> Program {
    let span = Span::new(1, 1);
    let expr = |kind| Expr { kind, span };
    let mut drop = function(
        "release",
        Some(free_buf(expr(ExprKind::Var("p".into())))),
        expr(ExprKind::Unit),
    );
    drop.params[0].ty = Type::Struct("Buf".into());
    drop.ret_ty = Type::Unit;
    Program {
        functions: vec![drop],
        drops: vec![DropDecl {
            crate_name: String::new(),
            type_name: "Buf".into(),
            type_params: vec![],
            self_name: "p".into(),
            effects: vec![],
            body: vec![],
            mono_origin: None,
            span,
        }],
        ..Program::default()
    }
}

#[test]
fn disjoint_buffer_array_drops_both_elements() {
    let span = Span::new(1, 1);
    let expr = |kind| Expr { kind, span };
    let buf = |name: &str| expr(buf_value(expr(ExprKind::Var(name.into()))));
    let mut discard = function("discard", None, expr(ExprKind::Unit));
    discard.ret_ty = Type::Unit;
    discard.params[0].ty = Type::Array(Box::new(Type::Struct("Buf".into())), 2);
    discard.params[0].ownership = Ownership::Own;
    let array = ExprKind::ArrayLit(vec![buf("p"), buf("q")]);
    let mut caller = function(
        "caller",
        Some(call(5, "discard", vec![array])),
        expr(ExprKind::Int(0)),
    );
    caller.params.push(Param {
        name: "q".into(),
        ..caller.params[0].clone()
    });
    let placed = place_buf_owners(discard, caller);
    for report in placed.reports.values() {
        assert!(report.exhausted.is_none());
        assert!(report.diags.is_empty(), "{:?}", report.diags);
    }
    let caller = &placed.placements["caller"];
    assert_eq!(caller.kills.len(), 2, "{caller:?}");
    for index in 0..2 {
        assert!(caller.kills.contains_key(&(index, String::new())));
    }
}

fn place_pickers(program: &Program) -> Placed {
    let bodies = program
        .functions
        .iter()
        .map(|f| (f.name.clone(), (f, f.name == "release")))
        .collect();
    let empty = BTreeMap::new();
    place_all(
        Context {
            table: &TypeTable::new(program),
            callee_keys: &BTreeMap::new(),
            derefs: &BTreeMap::new(),
            frees: &empty,
            returns: &empty,
            placements: &prov::Placements::new(),
            drops: &program
                .drops
                .iter()
                .map(|d| (d.type_name.clone(), "release".into()))
                .collect(),
            element_sweeps: &BTreeSet::new(),
            explicit: &empty,
            track: true,
            track_fresh_cells: true,
        },
        &bodies,
    )
}

#[test]
fn conditional_returns_preserve_only_the_live_owner() {
    for (name, reassign) in PICKERS {
        let placed = conditional_owner(name, reassign, false, false);
        let pick = &placed.placements[name];
        assert_eq!(pick.kills.len(), 2, "{pick:?}");
        for i in 0..2 {
            assert_eq!(
                pick.rets[".ptr"].get(&Outside::Entry(i, ".ptr".into())),
                Some(&false),
                "{pick:?}"
            );
        }
        assert!(placed.reports[name].diags.is_empty(), "{pick:?}");
        assert!(
            placed.reports["caller"].diags.is_empty(),
            "{pick:?} {:?}",
            placed.reports["caller"].diags
        );
    }
}

#[test]
fn conditional_returns_still_reject_aliases_and_freed_results() {
    for (name, reassign) in PICKERS {
        for (freed, alias) in [(true, false), (false, true)] {
            let placed = conditional_owner(name, reassign, freed, alias);
            assert!(
                !placed.reports["caller"].diags.is_empty(),
                "{:?}",
                placed.placements[name]
            );
        }
    }
}

#[test]
fn raw_results_keep_only_releases_that_can_hit_the_returned_origin() {
    let span = Span::new(1, 1);
    let expr = |kind| Expr { kind, span };
    let stmt = |kind| Stmt { kind, span };
    let var = |name: &str| ExprKind::Var(name.into());
    let free = |name| {
        stmt(StmtKind::Expr(call(
            2,
            "mem.free",
            vec![var(name), ExprKind::Int(8)],
        )))
    };
    let mut pick = function("pick_raw", None, expr(var("p")));
    pick.params.push(Param {
        name: "q".into(),
        ..pick.params[0].clone()
    });
    pick.params.push(Param {
        name: "c".into(),
        ty: Type::Bool,
        ..pick.params[0].clone()
    });
    let check = |then_body, else_body, alias| {
        let mut pick = pick.clone();
        pick.body.insert(
            0,
            stmt(StmtKind::If {
                cond: expr(var("c")),
                then_body,
                else_body,
            }),
        );
        let result = call(
            4,
            "pick_raw",
            vec![var("p"), var(if alias { "p" } else { "q" }), var("c")],
        );
        let mut caller = function(
            "caller",
            None,
            call(5, "mem.load_i64", vec![result.kind, ExprKind::Int(0)]),
        );
        caller.params.clone_from(&pick.params);
        place_pickers(&Program {
            functions: vec![pick, caller],
            ..Program::default()
        })
    };
    let return_q = || stmt(StmtKind::Return(expr(var("q"))));
    for (then_body, else_body, alias, dead) in [
        (vec![free("p"), return_q()], vec![free("q")], false, false),
        (vec![free("p"), return_q()], vec![free("q")], true, true),
        (vec![free("q")], vec![], false, false),
        (vec![free("q")], vec![], true, true),
        (vec![free("p")], vec![], false, true),
    ] {
        let placed = check(then_body, else_body, alias);
        let diags = &placed.reports["caller"].diags;
        assert_eq!(
            diags.iter().any(|d| d.message.contains("use-after-free")),
            dead,
            "{diags:?} {:?}",
            placed.placements["pick_raw"]
        );
        if !dead {
            assert!(diags.is_empty(), "{diags:?}");
        }
    }
}

#[derive(Clone, Copy, Debug)]
enum Output {
    Scalar,
    Field,
    Holder,
    WholeInout,
    WholeReturn,
    Cell,
    FreshCell,
    Return,
}

fn copy_out(output: Output, pair: bool, alias: bool) -> Placed {
    use ExprKind::{Bool, Int, Var};
    let span = Span::new(1, 1);
    let expr = |kind| Expr { kind, span };
    let stmt = |kind| Stmt { kind, span };
    let var = |name: &str| Var(name.into());
    let field = |name, key: &str| ExprKind::FieldAccess(Box::new(expr(var(name))), key.into());
    let pair_value = |a, b| ExprKind::StructLit {
        name: "Pair".into(),
        fields: vec![("a".into(), expr(a)), ("b".into(), expr(b))],
        type_args: vec![],
    };
    let holder = |ptr| ExprKind::StructLit {
        name: "Holder".into(),
        fields: vec![("ptr".into(), expr(ptr))],
        type_args: vec![],
    };
    let bind = |name: &str, value| {
        stmt(StmtKind::Let {
            name: name.into(),
            ownership: Ownership::Copy,
            ty: Type::Infer,
            refinement: None,
            value,
        })
    };
    let param = |name: &str, ownership, ty| Param {
        name: name.into(),
        ownership,
        ty,
        refinement: None,
        span,
    };
    let mut callee = function("copy_out", None, expr(Int(0)));
    callee.params.clear();
    callee.body.clear();
    let mut caller = function("caller", None, expr(Int(0)));
    caller.params.push(param("q", Ownership::Copy, Type::I64));
    let mut args = vec![];
    let mut setup = vec![];
    let alloc = || call(1, "mem.alloc", vec![Int(8)]);
    match output {
        Output::Scalar | Output::Field | Output::Holder | Output::WholeInout => {
            let (ty, initial) = match output {
                Output::Scalar => (Type::I64, Int(0)),
                Output::WholeInout => (Type::Struct("Pair".into()), pair_value(Int(0), Int(0))),
                _ => (Type::Struct("Holder".into()), holder(Int(0))),
            };
            callee.params.push(param("dst", Ownership::Inout, ty));
            setup.push(bind("out", expr(initial)));
            args.push(var("out"));
        }
        Output::Cell => {
            callee.params.push(param("dst", Ownership::Copy, Type::I64));
            setup.push(bind("out", alloc()));
            args.push(var("out"));
        }
        Output::FreshCell => callee.body.push(bind("dst", alloc())),
        Output::WholeReturn => callee.ret_ty = Type::Struct("Pair".into()),
        Output::Return => {}
    }
    let other = var(if alias { "p" } else { "q" });
    let (released, copied) = if pair {
        callee
            .params
            .push(param("p", Ownership::Copy, Type::Struct("Pair".into())));
        args.push(pair_value(var("p"), other));
        (field("p", "a"), field("p", "b"))
    } else {
        callee.params.push(param("x", Ownership::Copy, Type::I64));
        callee.params.push(param("y", Ownership::Copy, Type::I64));
        args.extend([var("p"), other]);
        (var("x"), var("y"))
    };
    callee.params.push(param("c", Ownership::Copy, Type::Bool));
    args.push(Bool(true));
    callee.body.push(stmt(StmtKind::If {
        cond: expr(var("c")),
        then_body: vec![stmt(StmtKind::Expr(call(
            2,
            "mem.free",
            vec![released, Int(8)],
        )))],
        else_body: vec![],
    }));
    let result = match output {
        Output::Scalar | Output::Holder | Output::WholeInout => {
            callee.body.push(stmt(StmtKind::Assign {
                name: "dst".into(),
                value: expr(match output {
                    Output::Holder => holder(copied),
                    Output::WholeInout => var("p"),
                    _ => copied,
                }),
            }));
            Int(0)
        }
        Output::Field => {
            callee.body.push(stmt(StmtKind::FieldAssign {
                target: "dst".into(),
                fields: vec!["ptr".into()],
                value: expr(copied),
            }));
            Int(0)
        }
        Output::Cell | Output::FreshCell => {
            callee.body.push(stmt(StmtKind::Expr(call(
                3,
                "mem.store_i64",
                vec![var("dst"), Int(0), copied],
            ))));
            if matches!(output, Output::FreshCell) {
                var("dst")
            } else {
                Int(0)
            }
        }
        Output::Return => copied,
        Output::WholeReturn => var("p"),
    };
    callee.body.push(stmt(StmtKind::Return(expr(result))));
    let invoke = call(4, "copy_out", args);
    setup.push(match output {
        Output::FreshCell | Output::Return | Output::WholeReturn => bind("out", invoke),
        _ => stmt(StmtKind::Expr(invoke)),
    });
    let ptr = match output {
        Output::Scalar | Output::Return => var("out"),
        Output::Field | Output::Holder => field("out", "ptr"),
        Output::WholeInout | Output::WholeReturn => field("out", "b"),
        Output::Cell | Output::FreshCell => call(5, "mem.load_i64", vec![var("out"), Int(0)]).kind,
    };
    setup.push(stmt(StmtKind::Expr(call(
        6,
        "mem.load_i64",
        vec![ptr.clone(), Int(0)],
    ))));
    setup.push(stmt(StmtKind::Expr(call(7, "mem.free", vec![ptr, Int(8)]))));
    if matches!(output, Output::Cell) {
        setup.push(stmt(StmtKind::Expr(call(
            8,
            "mem.free",
            vec![var("out"), Int(8)],
        ))));
    }
    caller.body.splice(..0, setup);
    place_pickers(&Program {
        functions: vec![callee, caller],
        ..Program::default()
    })
}

fn check_copy_out(output: Output) {
    let whole = matches!(output, Output::WholeInout | Output::WholeReturn);
    for pair in [false, true].into_iter().filter(|pair| !whole || *pair) {
        for alias in [false, true] {
            let placed = copy_out(output, pair, alias);
            let diags = &placed.reports["caller"].diags;
            assert!(placed.reports["copy_out"].diags.is_empty());
            if alias {
                for (line, error) in [(6, "use-after-free"), (7, "double free")] {
                    assert!(
                        diags
                            .iter()
                            .any(|d| d.span.line == line && d.message.contains(error)),
                        "{output:?} pair={pair} missing {error}: {diags:?} {:?}",
                        placed.placements["copy_out"]
                    );
                }
            } else {
                assert!(diags.is_empty(), "{output:?} pair={pair}: {diags:?}");
            }
        }
    }
}

#[test]
fn whole_pair_tracks_aliased_releases() {
    check_copy_out(Output::WholeInout);
    check_copy_out(Output::WholeReturn);
}

#[test]
fn scalar_inout_tracks_aliased_releases() {
    check_copy_out(Output::Scalar);
}

#[test]
fn struct_inout_tracks_aliased_releases() {
    check_copy_out(Output::Field);
    check_copy_out(Output::Holder);
}

#[test]
fn cell_writeback_tracks_aliased_releases() {
    check_copy_out(Output::Cell);
}

#[test]
fn fresh_cell_tracks_aliased_releases() {
    check_copy_out(Output::FreshCell);
}

#[test]
fn return_tracks_aliased_releases() {
    check_copy_out(Output::Return);
}

#[test]
fn disjoint_inout_swap_preserves_both_origins() {
    use ExprKind::{Int, Var};
    let span = Span::new(1, 1);
    let var = |name: &str| Var(name.into());
    let value = |name| Expr {
        kind: var(name),
        span,
    };
    let stmt = |kind| Stmt { kind, span };
    let mut caller = function(
        "caller",
        Some(call(4, "swap", vec![var("p"), var("q")])),
        value("q"),
    );
    caller.params.push(Param {
        name: "q".into(),
        ..caller.params[0].clone()
    });
    caller.body.insert(
        1,
        stmt(StmtKind::Expr(call(5, "mem.free", vec![var("p"), Int(8)]))),
    );
    caller.body.insert(
        2,
        stmt(StmtKind::Expr(call(
            6,
            "mem.load_i64",
            vec![var("q"), Int(0)],
        ))),
    );
    let mut swap = function("swap", None, Expr { kind: Int(0), span });
    swap.params.clone_from(&caller.params);
    for param in &mut swap.params {
        param.ownership = Ownership::Inout;
    }
    swap.body.splice(
        ..0,
        [
            stmt(StmtKind::Let {
                name: "tmp".into(),
                ownership: Ownership::Copy,
                ty: Type::I64,
                refinement: None,
                value: value("p"),
            }),
            stmt(StmtKind::Assign {
                name: "p".into(),
                value: value("q"),
            }),
            stmt(StmtKind::Assign {
                name: "q".into(),
                value: value("tmp"),
            }),
        ],
    );
    let placed = place_pickers(&Program {
        functions: vec![swap, caller],
        ..Program::default()
    });
    let diags = &placed.reports["caller"].diags;
    assert!(diags.is_empty(), "{diags:?}");
    let caller = &placed.placements["caller"];
    assert!(caller.kills.contains_key(&(1, String::new())));
    assert_eq!(
        caller.rets[""],
        OutSlot::from([(Outside::Entry(0, String::new()), false)])
    );
}

#[derive(Clone, Copy, Debug)]
enum Storage {
    Array,
    Wrapped,
    Heap,
    HeapLoop,
    Pair,
    Row,
    Boxed,
    BoxedCell,
    Linked,
    SelfRef,
    ReverseRef,
    BoxedRef,
    Repeated,
    Loop,
}

#[derive(Clone, Copy, Debug)]
enum Action {
    Whole,
    Read,
    Return,
    Inout,
    Store,
    Fresh,
    FreeBoth,
    FreeEither,
    FreeLoop,
}

fn declare_struct(program: &mut Program, name: &str, fields: Vec<(String, Type)>) -> Type {
    program.structs.push(StructDecl {
        name: name.into(),
        defaults: vec![None; fields.len()],
        field_ranges: vec![None; fields.len()],
        fields,
        is_pub: false,
        crate_name: String::new(),
        view_fields: vec![],
        is_opaque: false,
        models: vec![],
        invariants: vec![],
        type_params: vec![],
        mono_origin: None,
        instance_args: vec![],
        span: Span::new(1, 1),
    });
    Type::Struct(name.into())
}

fn dynamic_release(storage: Storage, action: Action, alias: bool) -> Placed {
    use ExprKind::{ArrayLit, ArrayRepeat, Index, Int, Var};
    let span = Span::new(1, 1);
    let expr = |kind| Expr { kind, span };
    let stmt = |kind| Stmt { kind, span };
    let var = |name: &str| Var(name.into());
    let binary = |op, name: &str, n| {
        expr(ExprKind::BinOp(
            op,
            Box::new(expr(var(name))),
            Box::new(expr(Int(n))),
        ))
    };
    let bind = |name: &str, value| {
        stmt(StmtKind::Let {
            name: name.into(),
            ownership: Ownership::Copy,
            ty: Type::Infer,
            refinement: None,
            value,
        })
    };
    let param = |name: &str, ty, ownership| Param {
        name: name.into(),
        ty,
        ownership,
        refinement: None,
        span,
    };
    let loop_over = |name: &str, body| {
        stmt(StmtKind::While {
            test_prefix: vec![],
            cond: binary(BinOp::Lt, name, 2),
            invariants: vec![],
            decreases: None,
            body: vec![
                body,
                stmt(StmtKind::Assign {
                    name: name.into(),
                    value: binary(BinOp::Add, name, 1),
                }),
            ],
        })
    };
    let array = Type::Array(Box::new(Type::I64), 2);
    let mut program = Program::default();
    let mut caller = function("caller", None, expr(Int(0)));
    caller.params.push(param("q", Type::I64, Ownership::Copy));
    let mut setup = vec![];
    let other = var(if alias { "p" } else { "q" });
    let pair = || ArrayLit(vec![expr(var("p")), expr(other.clone())]);
    let store = |name, offset, value| {
        stmt(StmtKind::Expr(call(
            2,
            "mem.store_i64",
            vec![var(name), Int(offset), value],
        )))
    };
    let mut structure = |name, fields| declare_struct(&mut program, name, fields);
    let (ty, input) = match storage {
        Storage::Array => (array.clone(), pair()),
        Storage::Pair | Storage::Row | Storage::Boxed | Storage::BoxedCell => {
            let elem = match storage {
                Storage::Pair => structure(
                    "Pair",
                    vec![("a".into(), Type::I64), ("b".into(), Type::I64)],
                ),
                Storage::Boxed | Storage::BoxedCell => {
                    structure("Boxed", vec![("p".into(), Type::I64)])
                }
                _ => array.clone(),
            };
            for p in &mut caller.params {
                p.ty = elem.clone();
            }
            (Type::Array(Box::new(elem), 2), pair())
        }
        Storage::Linked => {
            caller.params.push(param("r", Type::I64, Ownership::Copy));
            setup.push(store("q", 0, var(if alias { "p" } else { "r" })));
            (
                array.clone(),
                ArrayLit(vec![expr(var("p")), expr(var("q"))]),
            )
        }
        Storage::SelfRef | Storage::ReverseRef | Storage::BoxedRef => {
            setup.push(store("p", 0, other));
            if matches!(storage, Storage::BoxedRef) {
                (
                    structure("Boxed", vec![("p".into(), Type::I64)]),
                    ExprKind::StructLit {
                        name: "Boxed".into(),
                        fields: vec![("p".into(), expr(var("p")))],
                        type_args: vec![],
                    },
                )
            } else {
                (Type::I64, var("p"))
            }
        }
        Storage::Wrapped => (
            structure("ArrWrap", vec![("xs".into(), array.clone())]),
            ExprKind::StructLit {
                name: "ArrWrap".into(),
                fields: vec![("xs".into(), expr(pair()))],
                type_args: vec![],
            },
        ),
        Storage::Heap => {
            setup.extend([
                bind("cell", call(1, "mem.alloc", vec![Int(16)])),
                store("cell", 0, var("p")),
                store("cell", 8, other),
            ]);
            (Type::I64, var("cell"))
        }
        Storage::HeapLoop => {
            setup.extend([
                bind("cell", call(1, "mem.alloc", vec![Int(16)])),
                bind("j", expr(Int(0))),
                loop_over(
                    "j",
                    stmt(StmtKind::Expr(call(
                        2,
                        "mem.store_i64",
                        vec![var("cell"), binary(BinOp::Mul, "j", 8).kind, var("p")],
                    ))),
                ),
            ]);
            (Type::I64, var("cell"))
        }
        Storage::Repeated => {
            setup.push(bind("arr", expr(ArrayRepeat(Box::new(expr(var("p"))), 2))));
            if !alias {
                setup.push(stmt(StmtKind::IndexAssign {
                    array: "arr".into(),
                    fields: vec![],
                    index: expr(Int(1)),
                    value: expr(other),
                }));
            }
            (array.clone(), var("arr"))
        }
        Storage::Loop => {
            setup.extend([
                bind("arr", expr(ArrayRepeat(Box::new(expr(Int(0))), 2))),
                bind("k", expr(Int(0))),
                loop_over(
                    "k",
                    stmt(StmtKind::IndexAssign {
                        array: "arr".into(),
                        fields: vec![],
                        index: expr(var("k")),
                        value: expr(var("p")),
                    }),
                ),
            ]);
            (array.clone(), var("arr"))
        }
    };
    let mut f = function("f", None, expr(Int(0)));
    f.params = vec![
        param("src", ty, Ownership::Copy),
        param("i", Type::I64, Ownership::Copy),
    ];
    f.requires.push(binary(BinOp::Eq, "i", 0));
    f.body.clear();
    let mut args = vec![input, Int(0)];
    let element = |index: Expr| {
        let base = match storage {
            Storage::Heap | Storage::HeapLoop => {
                return call(2, "mem.load_i64", vec![var("src"), index.kind]).kind
            }
            Storage::Wrapped => ExprKind::FieldAccess(Box::new(expr(var("src"))), "xs".into()),
            _ => var("src"),
        };
        let item = Index(Box::new(expr(base)), Box::new(index));
        match storage {
            Storage::Pair => ExprKind::FieldAccess(Box::new(expr(item)), "a".into()),
            Storage::Boxed | Storage::BoxedCell => {
                let ptr = ExprKind::FieldAccess(Box::new(expr(item)), "p".into());
                if matches!(storage, Storage::BoxedCell) {
                    call(2, "mem.load_i64", vec![ptr, Int(0)]).kind
                } else {
                    ptr
                }
            }
            Storage::Row => Index(Box::new(expr(item)), Box::new(expr(Int(0)))),
            _ => item,
        }
    };
    let free = |value| stmt(StmtKind::Expr(call(3, "mem.free", vec![value, Int(8)])));
    let (first, next) = match storage {
        Storage::Heap | Storage::HeapLoop => {
            f.body.push(bind("a", expr(element(expr(var("i"))))));
            f.body
                .push(bind("b", expr(element(binary(BinOp::Add, "i", 8)))));
            (var("a"), var("b"))
        }
        Storage::SelfRef | Storage::ReverseRef | Storage::BoxedRef => {
            let ptr = if matches!(storage, Storage::BoxedRef) {
                ExprKind::FieldAccess(Box::new(expr(var("src"))), "p".into())
            } else {
                var("src")
            };
            f.body.push(bind(
                "y",
                call(2, "mem.load_i64", vec![ptr.clone(), Int(0)]),
            ));
            if matches!(storage, Storage::ReverseRef) {
                (var("y"), ptr)
            } else {
                (ptr, var("y"))
            }
        }
        _ => (element(expr(var("i"))), element(binary(BinOp::Add, "i", 1))),
    };
    f.body.push(match action {
        Action::FreeLoop => loop_over("i", free(first)),
        Action::FreeEither => {
            f.params.push(param("c", Type::Bool, Ownership::Copy));
            args.push(ExprKind::Bool(true));
            stmt(StmtKind::If {
                cond: expr(var("c")),
                then_body: vec![free(first)],
                else_body: vec![free(next.clone())],
            })
        }
        _ => free(first),
    });
    let mut result = Int(0);
    let read_back = match action {
        Action::Whole => {
            f.ret_ty = array;
            result = var("src");
            Some(Index(Box::new(expr(var("out"))), Box::new(expr(Int(0)))))
        }
        Action::Read => {
            let next = if matches!(storage, Storage::Linked) {
                call(4, "mem.load_i64", vec![next, Int(0)]).kind
            } else {
                next
            };
            result = call(4, "mem.load_i64", vec![next, Int(0)]).kind;
            None
        }
        Action::Return => {
            result = next;
            Some(var("out"))
        }
        Action::Inout => {
            f.params.push(param("dst", Type::I64, Ownership::Inout));
            args.push(var("dst"));
            setup.push(bind("dst", expr(Int(0))));
            f.body.push(stmt(StmtKind::Assign {
                name: "dst".into(),
                value: expr(next),
            }));
            Some(var("dst"))
        }
        Action::Store | Action::Fresh => {
            let dst = if matches!(action, Action::Store) {
                f.params.push(param("dst", Type::I64, Ownership::Copy));
                args.push(var("dst"));
                setup.push(bind("dst", call(1, "mem.alloc", vec![Int(8)])));
                var("dst")
            } else {
                f.body.push(bind("dst", call(4, "mem.alloc", vec![Int(8)])));
                result = var("dst");
                var("out")
            };
            f.body.push(store("dst", 0, next));
            Some(call(6, "mem.load_i64", vec![dst, Int(0)]).kind)
        }
        Action::FreeBoth => {
            f.body.push(free(next));
            None
        }
        Action::FreeLoop | Action::FreeEither => None,
    };
    f.body.push(stmt(StmtKind::Return(expr(result))));
    setup.push(bind("out", call(5, "f", args)));
    if let Some(ptr) = read_back {
        setup.push(stmt(StmtKind::Expr(call(
            7,
            "mem.load_i64",
            vec![ptr, Int(0)],
        ))));
    }
    if matches!(action, Action::Store) {
        setup.push(free(var("dst")));
    }
    if matches!(storage, Storage::Heap | Storage::HeapLoop) {
        setup.push(stmt(StmtKind::Expr(call(
            8,
            "mem.free",
            vec![var("cell"), Int(16)],
        ))));
    }
    caller.body.splice(..0, setup);
    program.functions = vec![f, caller];
    place_pickers(&program)
}

fn check_dynamic(storage: Storage, action: Action) {
    for alias in [false, true] {
        if !alias && matches!(storage, Storage::HeapLoop) {
            continue;
        }
        let placed = dynamic_release(storage, action, alias);
        let f = &placed.placements["f"];
        assert!(placed.reports.values().all(|r| r.exhausted.is_none()));
        assert!(placed.reports["f"].diags.is_empty(), "{f:?}");
        let diags = &placed.reports["caller"].diags;
        let multi = matches!(action, Action::FreeBoth | Action::FreeLoop);
        assert_eq!(!f.multi_kills.is_empty(), multi, "{f:?}");
        if (alias && !matches!(action, Action::FreeEither)) || matches!(action, Action::Whole) {
            let (line, error) = match action {
                Action::Read | Action::FreeBoth | Action::FreeLoop => (5, "same allocation"),
                _ => (7, "use-after-free"),
            };
            assert!(
                diags
                    .iter()
                    .any(|d| d.span.line == line && d.message.contains(error)),
                "{storage:?} {action:?} alias={alias}: {diags:?} {f:?}"
            );
        } else {
            assert!(diags.is_empty(), "{storage:?} {action:?}: {diags:?} {f:?}");
        }
    }
}

#[test]
fn wildcard_release_checks_loop_written_cells() {
    for action in [Action::Read, Action::FreeBoth, Action::Return] {
        check_dynamic(Storage::HeapLoop, action);
    }
}

#[test]
fn wildcard_release_checks_fields_derived_from_ancestors() {
    for storage in [
        Storage::Pair,
        Storage::Row,
        Storage::Boxed,
        Storage::BoxedCell,
    ] {
        for action in [Action::Read, Action::FreeBoth, Action::Return] {
            check_dynamic(storage, action);
        }
    }
}

#[test]
fn release_checks_dereferences_beyond_a_shared_prefix() {
    for storage in [
        Storage::Linked,
        Storage::SelfRef,
        Storage::ReverseRef,
        Storage::BoxedRef,
    ] {
        check_dynamic(storage, Action::Read);
    }
    check_dynamic(Storage::SelfRef, Action::Return);
}

#[test]
fn wildcard_release_survives_exact_projection_of_whole_return() {
    check_dynamic(Storage::Array, Action::Whole);
}

#[test]
fn exact_projection_inherits_only_matching_wildcard_deaths() {
    let mut ids = Ids::new();
    let p = ids.id(Source::Entry(0));
    let q = ids.id(Source::Entry(1));
    let paths = Paths::from([
        (".xs[|0]".into(), Slot::from([(p, 0)])),
        (".xs[|1]".into(), Slot::from([(q, 0)])),
        (".xs[*]".into(), Slot::from([(p, KILLED), (q, 0)])),
        (".ys[*]".into(), Slot::from([(q, KILLED)])),
    ]);
    for (key, expected) in [(".xs[|0]", (p, KILLED)), (".xs[|1]", (q, 0))] {
        let projected = ids.project(&paths, key, &Freed::new(), 0);
        assert_eq!(projected[""], Slot::from([expected]));
    }
}

#[test]
fn wildcard_release_checks_array_reads_and_outputs() {
    for action in [
        Action::Read,
        Action::Return,
        Action::Inout,
        Action::Store,
        Action::Fresh,
    ] {
        check_dynamic(Storage::Array, action);
    }
}

#[test]
fn wildcard_release_checks_nested_arrays_and_heap_offsets() {
    for storage in [Storage::Wrapped, Storage::Heap] {
        for action in [
            Action::Read,
            Action::Return,
            Action::Inout,
            Action::Store,
            Action::Fresh,
            Action::FreeBoth,
        ] {
            check_dynamic(storage, action);
        }
    }
}

#[test]
fn mutually_exclusive_wildcard_releases_are_single_kills() {
    for storage in [Storage::Array, Storage::Wrapped, Storage::Heap] {
        check_dynamic(storage, Action::FreeEither);
    }
}

#[test]
fn wildcard_release_distinguishes_multiple_kills_from_one() {
    check_dynamic(Storage::Array, Action::FreeBoth);
    check_dynamic(Storage::Array, Action::FreeLoop);
}

#[test]
fn wildcard_release_checks_repeated_initializers_and_loop_stores() {
    check_dynamic(Storage::Repeated, Action::FreeBoth);
    let placed = dynamic_release(Storage::Loop, Action::FreeBoth, true);
    let diags = &placed.reports["caller"].diags;
    assert!(
        diags.iter().any(|d| d.message.contains("same allocation")),
        "{diags:?}"
    );
}

mod indexed_outputs {
    use super::*;
    use ExprKind::{ArrayLit, Int};

    fn expr(kind: ExprKind) -> Expr {
        Expr {
            kind,
            span: Span::new(1, 1),
        }
    }

    fn stmt(kind: StmtKind) -> Stmt {
        Stmt {
            kind,
            span: Span::new(1, 1),
        }
    }

    fn var(name: &str) -> ExprKind {
        ExprKind::Var(name.into())
    }

    fn bind(name: &str, value: Expr) -> Stmt {
        stmt(StmtKind::Let {
            name: name.into(),
            ownership: Ownership::Copy,
            ty: Type::Infer,
            refinement: None,
            value,
        })
    }

    fn param(name: &str, ty: Type) -> Param {
        Param {
            name: name.into(),
            ty,
            ownership: Ownership::Copy,
            refinement: None,
            span: Span::new(1, 1),
        }
    }

    fn indexed(ty: Type) -> FnDecl {
        let mut f = function("inner", None, expr(Int(0)));
        f.params = vec![
            param("arr", Type::Array(Box::new(ty), 2)),
            param("i", Type::I64),
        ];
        f.requires.push(expr(ExprKind::BinOp(
            BinOp::Eq,
            Box::new(expr(var("i"))),
            Box::new(expr(Int(0))),
        )));
        f.body.clear();
        f
    }

    fn index(base: ExprKind, i: ExprKind) -> ExprKind {
        ExprKind::Index(Box::new(expr(base)), Box::new(expr(i)))
    }

    fn next() -> ExprKind {
        index(
            var("arr"),
            ExprKind::BinOp(BinOp::Add, Box::new(expr(var("i"))), Box::new(expr(Int(1)))),
        )
    }

    fn free(ptr: ExprKind) -> Stmt {
        stmt(StmtKind::Expr(call(3, "mem.free", vec![ptr, Int(8)])))
    }

    fn load(ptr: ExprKind) -> Expr {
        call(7, "mem.load_i64", vec![ptr, Int(0)])
    }

    #[test]
    fn nested_return_arms_preserve_each_owner_until_the_caller_drops_it() {
        let ty = Type::Struct("Buf".into());
        for count in [3, 4, 8] {
            for lowered in [false, true] {
                let leaf = |i| stmt(StmtKind::Expr(expr(var(&format!("a{i}")))));
                let mut body = vec![leaf(count - 1)];
                for i in (0..count - 1).rev() {
                    let cond = expr(var(&format!("c{i}")));
                    if lowered {
                        let arm = |pattern, body| MatchArm {
                            pattern,
                            body,
                            origin: Default::default(),
                            binding: None,
                            inout: false,
                        };
                        let name = format!("r{i}");
                        body = vec![
                            stmt(StmtKind::LetMatch {
                                name: name.clone(),
                                ownership: Ownership::Copy,
                                ty: Type::Infer,
                                refinement: None,
                                scrutinee: cond,
                                arms: vec![
                                    arm(Some(expr(ExprKind::Bool(true))), vec![leaf(i)]),
                                    arm(None, body),
                                ],
                            }),
                            stmt(StmtKind::Expr(expr(var(&name)))),
                        ];
                    } else {
                        body = vec![stmt(StmtKind::Expr(expr(ExprKind::IfExpr {
                            cond: Box::new(cond),
                            then_body: vec![leaf(i)],
                            else_body: body,
                        })))];
                    }
                }
                let Some(Stmt {
                    kind: StmtKind::Expr(tail),
                    ..
                }) = body.pop()
                else {
                    unreachable!()
                };
                let mut pick = function("pick", None, tail);
                pick.ret_ty = ty.clone();
                pick.body.splice(..0, body);
                pick.params.clear();
                let mut caller = function("caller", None, expr(Int(0)));
                caller.params.clear();
                let mut args = Vec::new();
                for i in 0..count {
                    let name = format!("a{i}");
                    pick.params.push(Param {
                        ownership: Ownership::Own,
                        ..param(&name, ty.clone())
                    });
                    caller.params.push(param(&name, Type::I64));
                    args.push(buf_value(expr(var(&name))));
                }
                for i in 0..count - 1 {
                    pick.params.push(param(&format!("c{i}"), Type::Bool));
                    args.push(ExprKind::Bool(false));
                }
                caller.body.insert(0, bind("result", call(5, "pick", args)));
                let placed = place_buf_owners(pick.clone(), caller.clone());
                let summary = &placed.placements["pick"];
                assert_eq!(summary.kills.len(), count);
                assert_eq!(summary.rets[".ptr"].len(), count);
                assert!(summary.rets[".ptr"].values().all(|dead| !dead));
                assert!(placed.reports.values().all(|r| r.diags.is_empty()));
                pick.body
                    .insert(0, stmt(StmtKind::Expr(free_buf(expr(var("a1"))))));
                let bad = place_buf_owners(pick, caller);
                assert!(!bad.reports["caller"].diags.is_empty());
            }
        }
    }

    #[test]
    fn local_allocations_must_be_released_or_owned_on_every_path() {
        let alloc = || bind("q", call(1, "mem.alloc", vec![Int(8)]));
        let branch = |other| {
            stmt(StmtKind::If {
                cond: expr(var("c")),
                then_body: vec![free(var("q"))],
                else_body: other,
            })
        };
        let check = |body, ret| {
            let mut f = function("f", None, expr(ret));
            f.effects = vec!["mem".into()];
            f.params.push(param("c", Type::Bool));
            f.body.splice(..0, body);
            let placed = place_pickers(&Program {
                functions: vec![f],
                ..Program::default()
            });
            placed.reports["f"]
                .diags
                .iter()
                .any(|d| d.kind == BorrowKind::MemoryLeak)
        };
        assert!(check(vec![alloc()], Int(0)));
        assert!(check(vec![alloc(), branch(vec![])], Int(0)));
        assert!(!check(vec![alloc(), branch(vec![free(var("q"))])], Int(0)));
        assert!(check(vec![alloc()], var("q")));
        assert!(check(
            vec![
                alloc(),
                stmt(StmtKind::Assign {
                    name: "q".into(),
                    value: call(2, "mem.alloc", vec![Int(8)]),
                }),
                free(var("q"))
            ],
            Int(0)
        ));
        assert!(check(
            vec![bind("q", call(2, "mem.try_alloc", vec![Int(8)]))],
            Int(0)
        ));
        assert!(!check(
            vec![
                bind("q", call(2, "mem.try_alloc", vec![Int(8)])),
                stmt(StmtKind::If {
                    cond: expr(ExprKind::BinOp(
                        BinOp::Ne,
                        Box::new(expr(var("q"))),
                        Box::new(expr(Int(0))),
                    )),
                    then_body: vec![free(var("q"))],
                    else_body: vec![],
                }),
            ],
            Int(0)
        ));
        let grow = || bind("r", call(2, "mem.realloc", vec![var("q"), Int(8), Int(8)]));
        assert!(check(vec![alloc(), grow()], Int(0)));
        assert!(!check(vec![alloc(), grow(), free(var("r"))], Int(0)));
        assert!(check(vec![alloc(), store_at("p", 0, var("q"))], Int(0)));
    }

    fn check_allocation_exit(mut program: Program, mut f: FnDecl, leaks: &[usize]) {
        f.effects = vec!["mem".into()];
        let name = f.name.clone();
        program.functions.push(f);
        let placed = place_pickers(&program);
        let report = &placed.reports[&name];
        assert!(report.exhausted.is_none());
        let mut lines = Vec::new();
        for diag in &report.diags {
            assert_eq!(diag.kind, BorrowKind::MemoryLeak, "{diag:?}");
            lines.push(diag.span.line);
        }
        lines.sort_unstable();
        assert_eq!(lines, leaks, "{name}: {:?}", report.diags);
    }

    #[test]
    fn scalar_copies_do_not_preserve_reassigned_allocations() {
        let initial = || bind("p", call(2, "mem.alloc", vec![Int(64)]));
        let replace = || {
            stmt(StmtKind::Assign {
                name: "p".into(),
                value: call(4, "mem.alloc", vec![Int(64)]),
            })
        };
        let copied = || vec![bind("tmp", expr(var("p"))), replace()];
        let branch = |then_body| {
            stmt(StmtKind::If {
                cond: expr(var("c")),
                then_body,
                else_body: vec![],
            })
        };
        let arm = |pattern, body| MatchArm {
            origin: ArmOrigin::Written,
            pattern,
            binding: None,
            inout: false,
            body,
        };
        let matched = stmt(StmtKind::Match {
            scrutinee: expr(var("k")),
            arms: vec![arm(Some(expr(Int(1))), copied()), arm(None, vec![])],
        });
        for (input, mut body) in [
            (param("c", Type::Bool), vec![initial(), branch(copied())]),
            (
                param("c", Type::Bool),
                vec![
                    initial(),
                    bind("alias", expr(var("p"))),
                    branch(vec![replace()]),
                ],
            ),
            (param("k", Type::I64), vec![initial(), matched]),
        ] {
            let mut f = function("f", None, expr(Int(0)));
            f.params = vec![input];
            body.push(stmt(StmtKind::Expr(call(
                5,
                "mem.free",
                vec![var("p"), Int(64)],
            ))));
            f.body.splice(..0, body);
            check_allocation_exit(Program::default(), f, &[2]);
        }
    }

    #[test]
    fn a_scalar_copy_cannot_outlive_the_block_owner() {
        let mut f = function("f", None, expr(Int(0)));
        f.params.push(param("c", Type::Bool));
        let branch = stmt(StmtKind::If {
            cond: expr(var("c")),
            then_body: vec![
                bind("q", call(2, "mem.alloc", vec![Int(8)])),
                stmt(StmtKind::Assign {
                    name: "p".into(),
                    value: expr(var("q")),
                }),
            ],
            else_body: vec![],
        });
        f.body.splice(..0, [branch, free(var("p"))]);
        check_allocation_exit(Program::default(), f, &[2]);
    }

    #[test]
    fn one_free_releases_only_one_allocation_per_path() {
        let alloc = |line| call(line, "mem.alloc", vec![Int(64)]);
        let choose = |a, b| {
            bind(
                "p",
                expr(ExprKind::IfExpr {
                    cond: Box::new(expr(var("c"))),
                    then_body: vec![stmt(StmtKind::Expr(a))],
                    else_body: vec![stmt(StmtKind::Expr(b))],
                }),
            )
        };
        let check = |mut body: Vec<Stmt>, leaks: &[usize]| {
            let mut f = function("f", None, expr(Int(0)));
            f.params = vec![param("c", Type::Bool)];
            body.push(stmt(StmtKind::Expr(call(
                5,
                "mem.free",
                vec![var("p"), Int(64)],
            ))));
            f.body.splice(..0, body);
            check_allocation_exit(Program::default(), f, leaks);
        };
        check(vec![choose(alloc(2), alloc(3))], &[]);
        check(
            vec![
                bind("a", alloc(2)),
                bind("b", alloc(3)),
                choose(expr(var("a")), expr(var("b"))),
            ],
            &[1],
        );
    }

    #[test]
    fn closure_cannot_return_a_raw_allocation() {
        let mut f = function(
            "__closure_0123456789abcdef",
            None,
            call(2, "mem.alloc", vec![Int(64)]),
        );
        f.params.clear();
        check_allocation_exit(Program::default(), f, &[2]);
    }

    #[test]
    fn helper_cannot_return_a_raw_allocation() {
        for allocator in ["mem.alloc", "mem.try_alloc"] {
            let mut f = function("make", None, expr(var("q")));
            f.params.clear();
            f.body
                .insert(0, bind("q", call(2, allocator, vec![Int(64)])));
            check_allocation_exit(Program::default(), f, &[2]);
        }
        let mut f = function(
            "grow",
            None,
            call(3, "mem.realloc", vec![var("q"), Int(8), Int(64)]),
        );
        f.body.insert(0, alloc("q"));
        check_allocation_exit(Program::default(), f, &[3]);
    }

    #[test]
    fn raw_inout_and_slice_slots_cannot_own_allocations() {
        let mut f = function("make_into", None, expr(ExprKind::Unit));
        f.ret_ty = Type::Unit;
        f.params[0].ownership = Ownership::Inout;
        f.body.clear();
        f.body.push(stmt(StmtKind::Assign {
            name: "p".into(),
            value: call(2, "mem.alloc", vec![Int(64)]),
        }));
        check_allocation_exit(Program::default(), f.clone(), &[2]);
        f.params[0].ty = Type::Slice(Box::new(Type::I64));
        f.body = vec![
            alloc("q"),
            stmt(StmtKind::Expr(call(
                2,
                "slice.store_i64",
                vec![var("p"), Int(0), var("q")],
            ))),
        ];
        check_allocation_exit(Program::default(), f, &[1]);
    }

    #[test]
    fn plain_and_noop_drop_structs_cannot_own_allocations() {
        let mut program = buf_program();
        let mut f = function(
            "make",
            None,
            expr(buf_value(call(2, "mem.alloc", vec![Int(8)]))),
        );
        f.ret_ty = declare_struct(&mut program, "Buf", vec![("ptr".into(), Type::I64)]);
        program.functions[0].body.clear();
        check_allocation_exit(program.clone(), f.clone(), &[2]);
        program.drops.clear();
        program.functions.clear();
        check_allocation_exit(program, f, &[2]);
    }

    #[test]
    fn releasing_drop_covers_return_inout_and_local_owners() {
        let mut program = buf_program();
        let ty = declare_struct(&mut program, "Buf", vec![("ptr".into(), Type::I64)]);
        let owner = || expr(buf_value(call(2, "mem.alloc", vec![Int(8)])));
        let mut f = function("make", None, owner());
        f.ret_ty = ty.clone();
        check_allocation_exit(program.clone(), f, &[]);
        let mut f = function("replace", None, expr(ExprKind::Unit));
        f.ret_ty = Type::Unit;
        f.params[0].ownership = Ownership::Inout;
        f.params[0].ty = ty;
        f.body.insert(
            0,
            stmt(StmtKind::Assign {
                name: "p".into(),
                value: owner(),
            }),
        );
        f.body.insert(1, bind("local", owner()));
        check_allocation_exit(program, f, &[]);
    }

    #[test]
    fn releasing_field_does_not_cover_raw_siblings() {
        let mut program = buf_program();
        let buf = declare_struct(&mut program, "Buf", vec![("ptr".into(), Type::I64)]);
        let pair = declare_struct(
            &mut program,
            "Pair",
            vec![("owned".into(), buf), ("raw".into(), Type::I64)],
        );
        let value = record(
            "Pair",
            [
                ("owned", buf_value(call(2, "mem.alloc", vec![Int(8)]))),
                ("raw", var("q")),
            ],
        );
        let mut f = function("make", None, expr(value));
        f.ret_ty = pair;
        f.body.insert(0, alloc("q"));
        check_allocation_exit(program, f, &[1]);
    }

    #[test]
    fn drop_only_transfers_the_paths_it_releases() {
        let mut program = buf_program();
        let ty = declare_struct(
            &mut program,
            "Buf",
            vec![("ptr".into(), Type::I64), ("other".into(), Type::I64)],
        );
        let value = record("Buf", [("ptr", var("buf")), ("other", var("raw"))]);
        let mut f = function("make", None, expr(value));
        f.ret_ty = ty;
        f.body.splice(
            ..0,
            [
                alloc("buf"),
                bind("raw", call(2, "mem.alloc", vec![Int(8)])),
                bind("inner", call(3, "mem.alloc", vec![Int(8)])),
                store("buf", var("inner")),
            ],
        );
        check_allocation_exit(program, f, &[2, 3]);
    }

    fn check(mut program: Program, inner: FnDecl, setup: Vec<Stmt>, error: Option<(usize, &str)>) {
        let name = inner.name.clone();
        let mut caller = function("caller", None, expr(Int(0)));
        caller.params.extend([
            param("q", Type::I64),
            param("r", Type::I64),
            param("c", Type::Bool),
        ]);
        caller.body.splice(..0, setup);
        program.functions.extend([inner, caller]);
        let placed = place_pickers(&program);
        let summary = &placed.placements[&name];
        assert!(placed.reports.values().all(|r| r.exhausted.is_none()));
        assert!(placed.reports[&name].diags.is_empty(), "{summary:?}");
        let diags = &placed.reports["caller"].diags;
        if let Some((line, message)) = error {
            assert!(
                diags
                    .iter()
                    .any(|d| d.span.line == line && d.message.contains(message)),
                "{diags:?} {summary:?}"
            );
        } else {
            assert!(diags.is_empty(), "{diags:?} {summary:?}");
        }
    }

    fn cell(offset: i64, value: ExprKind) -> Stmt {
        store_at("buf", offset, value)
    }

    fn store_at(dst: &str, offset: i64, value: ExprKind) -> Stmt {
        stmt(StmtKind::Expr(call(
            2,
            "mem.store_i64",
            vec![var(dst), Int(offset), value],
        )))
    }

    fn buffer() -> Stmt {
        bind("buf", call(1, "mem.alloc", vec![Int(32)]))
    }

    fn free_buffer() -> Stmt {
        stmt(StmtKind::Expr(call(
            8,
            "mem.free",
            vec![var("buf"), Int(32)],
        )))
    }

    fn transfer(action: Action, victim: bool, offset: i64, alias: bool) {
        let mut f = function("inner", None, expr(Int(0)));
        f.params = vec![param("src", Type::I64)];
        let mut args = vec![var("buf")];
        let mut setup = vec![buffer(), cell(offset, var(if alias { "p" } else { "q" }))];
        let mut body = vec![];
        if victim {
            f.params.push(param("victim", Type::I64));
            args.push(var("p"));
            body.push(free(var("victim")));
        } else if offset != 0 {
            setup.push(cell(0, var("p")));
            body.push(free(load(var("src")).kind));
        }
        body.push(bind(
            "x",
            call(4, "mem.load_i64", vec![var("src"), Int(offset)]),
        ));
        let mut dst = param("dst", Type::I64);
        let read = match action {
            Action::Inout => {
                dst.ownership = Ownership::Inout;
                setup.push(bind("dst", expr(Int(0))));
                body.push(stmt(StmtKind::Assign {
                    name: "dst".into(),
                    value: expr(var("x")),
                }));
                var("dst")
            }
            Action::Store => {
                setup.push(bind("dst", call(2, "mem.alloc", vec![Int(8)])));
                body.push(stmt(StmtKind::Expr(call(
                    4,
                    "mem.store_i64",
                    vec![var("dst"), Int(0), var("x")],
                ))));
                load(var("dst")).kind
            }
            _ => unreachable!(),
        };
        f.params.push(dst);
        f.body.splice(..0, body);
        args.push(var("dst"));
        setup.push(stmt(StmtKind::Expr(call(5, "inner", args))));
        if !victim && offset == 0 {
            setup.push(free(var("p")));
        }
        setup.push(stmt(StmtKind::Expr(load(read))));
        setup.push(free_buffer());
        if matches!(action, Action::Store) {
            setup.push(free(var("dst")));
        }
        check(
            Program::default(),
            f,
            setup,
            alias.then_some((7, "use-after-free")),
        );
    }

    #[test]
    fn loaded_inout_survives_until_caller_release() {
        for alias in [false, true] {
            transfer(Action::Inout, false, 0, alias);
        }
    }

    #[test]
    fn copied_cell_survives_until_caller_release() {
        for alias in [false, true] {
            transfer(Action::Store, false, 0, alias);
        }
    }

    fn field(base: &str, name: &str) -> ExprKind {
        ExprKind::FieldAccess(Box::new(expr(var(base))), name.into())
    }

    fn store(dst: &str, value: ExprKind) -> Stmt {
        store_at(dst, 0, value)
    }

    fn alloc(name: &str) -> Stmt {
        bind(name, call(1, "mem.alloc", vec![Int(8)]))
    }

    fn record(name: &str, fields: [(&str, ExprKind); 2]) -> ExprKind {
        ExprKind::StructLit {
            name: name.into(),
            fields: fields
                .into_iter()
                .map(|(k, v)| (k.into(), expr(v)))
                .collect(),
            type_args: vec![],
        }
    }

    fn store_expr(dst: ExprKind, key: ExprKind, value: ExprKind) -> Stmt {
        stmt(StmtKind::Expr(call(
            2,
            "mem.store_i64",
            vec![dst, key, value],
        )))
    }

    #[test]
    fn wildcard_fresh_cell_keeps_a_different_sites_derived_pointer() {
        let mut program = Program::default();
        let result = record("Result", [("dst", var("dst")), ("p", var("ptr"))]);
        let mut f = function("make", None, expr(result));
        f.ret_ty = declare_struct(
            &mut program,
            "Result",
            vec![("dst".into(), Type::I64), ("p".into(), Type::I64)],
        );
        f.params = vec![param("idx", Type::I64)];
        f.body.splice(
            ..0,
            [
                alloc("src"),
                bind("ptr", load(var("src"))),
                free(var("src")),
                alloc("dst"),
                store_expr(var("dst"), var("idx"), var("ptr")),
            ],
        );
        let setup = vec![
            bind("out", call(5, "make", vec![Int(0)])),
            free(field("out", "p")),
        ];
        check(program.clone(), f.clone(), setup.clone(), None);
        let from_cell = load(field("out", "dst")).kind;
        for (action, error) in [
            (free(from_cell.clone()), (3, "double free")),
            (stmt(StmtKind::Expr(load(from_cell))), (7, "use-after-free")),
        ] {
            let mut body = setup.clone();
            body.push(action);
            check(program.clone(), f.clone(), body, Some(error));
        }
    }

    #[test]
    fn reverse_write_preserves_aliases_across_parameters_and_fields() {
        for pair in [false, true] {
            for alias in [false, true] {
                let mut program = Program::default();
                let mut f = function("reverse_write", None, expr(Int(0)));
                let second = if alias { "x" } else { "y" };
                let (a, b, mut args) = if pair {
                    let ty = declare_struct(
                        &mut program,
                        "Pair",
                        vec![("a".into(), Type::I64), ("b".into(), Type::I64)],
                    );
                    f.params = vec![param("pair", ty)];
                    (
                        field("pair", "a"),
                        field("pair", "b"),
                        vec![record("Pair", [("a", var("x")), ("b", var(second))])],
                    )
                } else {
                    f.params = vec![param("a", Type::I64), param("b", Type::I64)];
                    (var("a"), var("b"), vec![var("x"), var(second)])
                };
                f.params.push(param("p", Type::I64));
                args.push(var("p"));
                f.body.splice(
                    ..0,
                    [
                        store_expr(b, Int(0), Int(0)),
                        store_expr(a, Int(0), var("p")),
                    ],
                );
                let setup = vec![
                    alloc("x"),
                    alloc("y"),
                    store(second, var("p")),
                    stmt(StmtKind::Expr(call(5, &f.name, args))),
                    free(var("p")),
                    stmt(StmtKind::Expr(load(load(var(second)).kind))),
                    free(var("x")),
                    free(var("y")),
                ];
                check(program, f, setup, alias.then_some((7, "use-after-free")));
            }
        }
    }

    #[test]
    fn wildcard_holders_resist_direct_and_imported_clears() {
        for helper in [false, true] {
            let mut clear = function("clear_slot", None, expr(Int(0)));
            clear.body.insert(0, store("p", Int(0)));
            let mut caller = function("caller", None, expr(Int(0)));
            caller.params.extend([
                param("arr", Type::Array(Box::new(Type::I64), 2)),
                param("a", Type::I64),
                param("b", Type::I64),
            ]);
            let pick = function("pick", None, expr(var("p")));
            let selected = |name| expr(index(var("arr"), call(1, "pick", vec![var(name)]).kind));
            let reset = if helper {
                stmt(StmtKind::Expr(call(5, "clear_slot", vec![var("h2")])))
            } else {
                store("h2", Int(0))
            };
            caller.body.splice(
                ..0,
                [
                    bind("h1", selected("a")),
                    bind("h2", selected("b")),
                    store("h1", var("p")),
                    reset,
                    free(var("p")),
                    stmt(StmtKind::Expr(load(load(var("h1")).kind))),
                ],
            );
            let placed = place_pickers(&Program {
                functions: vec![pick, clear, caller],
                ..Program::default()
            });
            let report = &placed.reports["caller"];
            assert!(report.exhausted.is_none());
            assert!(
                report
                    .diags
                    .iter()
                    .any(|d| d.span.line == 7 && d.message.contains("use-after-free")),
                "helper={helper} {:?}",
                report.diags
            );
        }
    }

    #[test]
    fn drop_exports_dead_pointers_and_nested_fresh_cells() {
        for nested in [false, true] {
            for released in [false, true] {
                let mut program = buf_program();
                program.drops[0].type_name = "Trap".into();
                let mut drop = program.functions.remove(0);
                drop.params[0].ty = declare_struct(
                    &mut program,
                    "Trap",
                    vec![("dst".into(), Type::I64), ("p".into(), Type::I64)],
                );
                drop.body.clear();
                let mut ptr = field("p", "p");
                let mut read = load(var("dst"));
                if nested {
                    drop.body.extend([alloc("inner"), store("inner", ptr)]);
                    ptr = var("inner");
                    read = load(read.kind);
                }
                drop.body.push(store_expr(field("p", "dst"), Int(0), ptr));
                if released {
                    drop.body.push(free(field("p", "p")));
                }
                let trap = record("Trap", [("dst", var("dst")), ("p", var("p"))]);
                let setup = vec![
                    alloc("dst"),
                    stmt(StmtKind::Expr(expr(trap))),
                    stmt(StmtKind::Expr(load(read.kind))),
                    free(var("dst")),
                ];
                check(
                    program,
                    drop,
                    setup,
                    released.then_some((7, "use-after-free")),
                );
            }
        }
    }

    #[test]
    fn partial_move_keeps_unrelated_destination_cells_and_source_origins() {
        for src in [false, true] {
            let mut f = function("move_part", None, expr(Int(0)));
            f.params.push(param("q", Type::I64));
            f.body.splice(
                ..0,
                [
                    buffer(),
                    alloc("empty"),
                    cell(0, var("p")),
                    store("empty", if src { var("q") } else { Int(0) }),
                    stmt(StmtKind::Expr(call(
                        5,
                        "mem.move_bytes",
                        vec![var("buf"), Int(8), var("empty"), Int(0), Int(8)],
                    ))),
                    free(var(if src { "q" } else { "p" })),
                ],
            );
            f.body.pop();
            f.body.extend([
                bind(
                    "result",
                    call(
                        6,
                        "mem.load_i64",
                        vec![var("buf"), Int(if src { 8 } else { 0 })],
                    ),
                ),
                free(var("empty")),
                free_buffer(),
                stmt(StmtKind::Return(expr(var("result")))),
            ]);
            let setup = vec![stmt(StmtKind::Expr(load(
                call(5, &f.name, vec![var("p"), var("q")]).kind,
            )))];
            check(Program::default(), f, setup, Some((7, "use-after-free")));
        }
    }

    #[test]
    fn deep_fresh_chain_preserves_the_leaf_beyond_the_frontier() {
        let mut f = function("chain", None, expr(var("b34")));
        let mut prev = var("p");
        for n in 0..35 {
            let name = format!("b{n}");
            let end = f.body.len() - 1;
            f.body.splice(end..end, [alloc(&name), store(&name, prev)]);
            prev = var(&name);
        }
        for alias in [false, true] {
            let mut setup = vec![
                bind("head", call(5, &f.name, vec![var("p")])),
                free(var(if alias { "p" } else { "q" })),
            ];
            let mut ptr = var("head");
            for n in 0..35 {
                let name = format!("next{n}");
                setup.push(bind(&name, load(ptr)));
                ptr = var(&name);
            }
            setup.push(stmt(StmtKind::Expr(load(ptr))));
            if !alias {
                setup.extend([free(var("head")), free(var("p"))]);
            }
            check(
                Program::default(),
                f.clone(),
                setup,
                alias.then_some((7, "use-after-free")),
            );
        }
    }

    #[test]
    fn coarsened_effects_reach_concrete_array_contents() {
        let n = prov::KILL_LIMIT + 1;
        let mut f = function("dispose", None, expr(Int(0)));
        f.params = vec![param("arr", Type::Array(Box::new(Type::I64), n))];
        f.body.splice(
            ..0,
            (0..n).map(|i| free(load(index(var("arr"), Int(i as i64))).kind)),
        );
        let mut items = vec![expr(Int(0)); n];
        items[n - 1] = expr(var("buf"));
        let dispose = stmt(StmtKind::Expr(call(
            5,
            &f.name,
            vec![ExprKind::ArrayLit(items)],
        )));
        let setup = vec![
            buffer(),
            cell(0, var("p")),
            dispose.clone(),
            stmt(StmtKind::Expr(load(var("p")))),
        ];
        check(
            Program::default(),
            f.clone(),
            setup,
            Some((7, "use-after-free")),
        );
        let setup = vec![buffer(), free(var("buf")), dispose];
        check(
            Program::default(),
            f,
            setup,
            Some((5, "accesses reclaimed storage")),
        );
    }

    #[test]
    fn deep_release_summary_reaches_concrete_caller_cells() {
        let mut f = function("dispose", None, expr(Int(0)));
        f.body
            .insert(0, free(load(load(load(var("p")).kind).kind).kind));
        for alias in [false, true] {
            let setup = vec![
                alloc("head"),
                alloc("mid"),
                alloc("last"),
                store("head", var("mid")),
                store("mid", var("last")),
                store("last", var("p")),
                stmt(StmtKind::Expr(call(5, &f.name, vec![var("head")]))),
                stmt(StmtKind::Expr(load(var(if alias { "p" } else { "q" })))),
                free(var("head")),
                free(var("mid")),
                free(var("last")),
            ];
            check(
                Program::default(),
                f.clone(),
                setup,
                alias.then_some((7, "use-after-free")),
            );
        }
    }

    fn put_loop_chain(ret: ExprKind) -> FnDecl {
        let mut f = function("put_loop_chain", None, expr(ret));
        f.params = vec![param("dst", Type::I64)];
        f.body.splice(
            ..0,
            [
                alloc("real_buf"),
                alloc("inner"),
                store("inner", var("real_buf")),
                bind("link", expr(Int(0))),
                stmt(StmtKind::While {
                    test_prefix: vec![],
                    cond: expr(ExprKind::Bool(true)),
                    invariants: vec![],
                    decreases: None,
                    body: vec![
                        alloc("outer"),
                        store("outer", var("inner")),
                        stmt(StmtKind::Assign {
                            name: "link".into(),
                            value: load(var("outer")),
                        }),
                        free(var("outer")),
                        stmt(StmtKind::Break),
                    ],
                }),
                bind("p", load(var("link"))),
                free(var("inner")),
                store("dst", var("p")),
            ],
        );
        f
    }

    #[test]
    fn loop_chain_return_aliases_caller_cell() {
        let f = put_loop_chain(var("p"));
        let mut setup = vec![
            alloc("dst"),
            bind("out", call(5, &f.name, vec![var("dst")])),
            free(var("out")),
        ];
        check(
            Program::default(),
            f.clone(),
            [setup.clone(), vec![free(var("dst"))]].concat(),
            None,
        );
        setup.push(free(load(var("dst")).kind));
        check(Program::default(), f, setup, Some((3, "double free")));
    }

    #[test]
    fn loop_chain_release_reaches_caller_cell() {
        let mut f = put_loop_chain(Int(0));
        f.body.insert(f.body.len() - 1, free(var("p")));
        let setup = vec![
            alloc("dst"),
            stmt(StmtKind::Expr(call(5, &f.name, vec![var("dst")]))),
            stmt(StmtKind::Expr(load(load(var("dst")).kind))),
        ];
        check(Program::default(), f, setup, Some((7, "use-after-free")));
    }

    #[test]
    fn loop_chain_fresh_cell_exports_only_the_stored_pointer() {
        let mut f = put_loop_chain(var("dst"));
        f.params.clear();
        f.body.insert(0, alloc("dst"));
        let mut program = Program::default();
        program.functions.push(f);
        let placed = place_pickers(&program);
        let summary = &placed.placements["put_loop_chain"];
        assert_eq!(summary.fresh_cells.len(), 1, "{summary:?}");
        let slot = &summary.fresh_cells[&(0, "[|0]".into())];
        assert_eq!(slot, &OutSlot::from([(Outside::Fresh(1), false)]));
    }

    fn check_clear_slot(holder: &str, alternative: Option<ExprKind>) {
        let mut f = function("clear_slot", None, expr(Int(0)));
        f.params = vec![param("dst", Type::I64)];
        f.body.insert(0, store("dst", Int(0)));
        let error = alternative.as_ref().map(|_| (7, "use-after-free"));
        let target = match alternative {
            Some(other) => ExprKind::IfExpr {
                cond: Box::new(expr(var("c"))),
                then_body: vec![stmt(StmtKind::Expr(expr(var(holder))))],
                else_body: vec![stmt(StmtKind::Expr(expr(other)))],
            },
            None => var(holder),
        };
        let setup = vec![
            alloc("a"),
            alloc("b"),
            store(holder, var("p")),
            bind("target", expr(target)),
            stmt(StmtKind::Expr(call(5, &f.name, vec![var("target")]))),
            free(var("p")),
            stmt(StmtKind::Expr(load(load(var(holder)).kind))),
            free(var("a")),
            free(var("b")),
        ];
        check(Program::default(), f, setup, error);
    }

    #[test]
    fn clear_slot_overwrites_only_a_definite_holder() {
        check_clear_slot("a", None);
        check_clear_slot("b", Some(var("a")));
    }

    #[test]
    fn clear_slot_preserves_contents_when_target_may_be_zero() {
        check_clear_slot("a", Some(Int(0)));
    }

    #[test]
    fn independent_inout_buffers_replace_old_origins_and_remain_distinct() {
        let mut program = Program::default();
        let fields = (0..10).map(|i| format!("buf{i}")).collect::<Vec<_>>();
        let ty = declare_struct(
            &mut program,
            "Buffers",
            fields.iter().map(|k| (k.clone(), Type::I64)).collect(),
        );
        let mut f = function("replace", None, expr(Int(0)));
        let names = ["decoded", "keys"];
        f.params = names
            .map(|name| Param {
                ownership: Ownership::Inout,
                ..param(name, ty.clone())
            })
            .into();
        f.body.clear();
        let mut setup = Vec::new();
        for name in names {
            setup.push(bind(
                name,
                expr(ExprKind::StructLit {
                    name: "Buffers".into(),
                    fields: fields
                        .iter()
                        .map(|k| (k.clone(), call(1, "mem.alloc", vec![Int(8)])))
                        .collect(),
                    type_args: vec![],
                }),
            ));
            for k in &fields {
                f.body.push(free(field(name, k)));
                f.body.push(stmt(StmtKind::FieldAssign {
                    target: name.into(),
                    fields: vec![k.clone()],
                    value: call(4, "mem.alloc", vec![Int(8)]),
                }));
            }
        }
        f.body.push(stmt(StmtKind::Return(expr(Int(0)))));
        setup.push(stmt(StmtKind::Expr(call(
            5,
            &f.name,
            names.map(var).into(),
        ))));
        for name in names {
            for k in &fields {
                setup.push(free(field(name, k)));
            }
        }
        check(program.clone(), f.clone(), setup.clone(), None);
        setup.push(stmt(StmtKind::Expr(call(
            8,
            "mem.free",
            vec![field("keys", "buf9"), Int(8)],
        ))));
        check(program, f, setup, Some((8, "double free")));
    }

    #[test]
    fn single_use_outputs_still_detect_double_free_in_the_caller() {
        let mut f = function("make", None, call(4, "mem.alloc", vec![Int(8)]));
        f.params = vec![
            param("dst", Type::I64),
            Param {
                ownership: Ownership::Inout,
                ..param("holder", Type::I64)
            },
        ];
        f.body.splice(
            ..0,
            [
                stmt(StmtKind::Assign {
                    name: "holder".into(),
                    value: call(1, "mem.alloc", vec![Int(8)]),
                }),
                store("dst", call(2, "mem.alloc", vec![Int(8)]).kind),
                store("holder", call(3, "mem.alloc", vec![Int(8)]).kind),
            ],
        );
        let setup = vec![
            buffer(),
            bind("holder", expr(Int(0))),
            bind("ret", call(5, &f.name, vec![var("buf"), var("holder")])),
            bind("cell", load(var("buf"))),
            bind("nested", load(var("holder"))),
            free(var("ret")),
            free(var("cell")),
            free(var("nested")),
            free(var("holder")),
            free_buffer(),
        ];
        check(Program::default(), f.clone(), setup.clone(), None);
        for name in ["ret", "cell", "nested", "holder"] {
            let mut twice = setup.clone();
            twice.push(free(var(name)));
            check(
                Program::default(),
                f.clone(),
                twice,
                Some((3, "double free")),
            );
        }
    }

    #[test]
    fn loop_storing_one_fresh_pointer_in_multiple_cells_preserves_aliasing() {
        let mut f = function("fill", None, expr(Int(0)));
        f.params = vec![param("dst", Type::I64)];
        let binary = |op, n| ExprKind::BinOp(op, Box::new(expr(var("i"))), Box::new(expr(Int(n))));
        f.body.splice(
            ..0,
            [
                alloc("ptr"),
                bind("i", expr(Int(0))),
                stmt(StmtKind::While {
                    test_prefix: vec![],
                    cond: expr(binary(BinOp::Lt, 2)),
                    invariants: vec![],
                    decreases: None,
                    body: vec![
                        stmt(StmtKind::Expr(call(
                            2,
                            "mem.store_i64",
                            vec![var("dst"), binary(BinOp::Mul, 8), var("ptr")],
                        ))),
                        stmt(StmtKind::Assign {
                            name: "i".into(),
                            value: expr(binary(BinOp::Add, 1)),
                        }),
                    ],
                }),
            ],
        );
        let setup = vec![
            buffer(),
            stmt(StmtKind::Expr(call(5, &f.name, vec![var("buf")]))),
            bind("a", load(var("buf"))),
            bind("b", call(6, "mem.load_i64", vec![var("buf"), Int(8)])),
            free(var("a")),
            free(var("b")),
        ];
        check(Program::default(), f, setup, Some((3, "double free")));
    }

    #[test]
    fn make_three_nested_keeps_each_buffer_and_its_contents_distinct() {
        let mut f = function("make_three_nested", None, expr(Int(0)));
        f.params = ["p0", "p1", "p2", "dst"]
            .map(|name| param(name, Type::I64))
            .into();
        let mut setup = vec![
            buffer(),
            stmt(StmtKind::Expr(call(
                5,
                &f.name,
                vec![var("p"), var("q"), var("r"), var("buf")],
            ))),
        ];
        for i in 0..3 {
            let name = format!("b{i}");
            f.body.splice(
                ..0,
                [
                    alloc(&name),
                    store(&name, var(&format!("p{i}"))),
                    store_at("dst", i * 8, var(&name)),
                ],
            );
            setup.push(bind(
                &name,
                call(6, "mem.load_i64", vec![var("buf"), Int(i * 8)]),
            ));
        }
        for alias in [false, true] {
            let mut body = setup.clone();
            body.extend([
                free(var("q")),
                free(load(var(if alias { "b1" } else { "b0" })).kind),
                free(load(var("b2")).kind),
                free(var("b0")),
                free(var("b1")),
                free(var("b2")),
                free_buffer(),
            ]);
            check(
                Program::default(),
                f.clone(),
                body,
                alias.then_some((3, "double free")),
            );
        }
    }

    #[test]
    fn make_chain_keeps_the_leaf_and_disjoint_intermediate_buffers() {
        let mut f = function("make_chain", None, expr(var("b0")));
        let mut value = var("p");
        let mut setup = vec![bind("b0", call(5, &f.name, vec![var("p")]))];
        for i in (0..4).rev() {
            let name = format!("b{i}");
            f.body.splice(
                f.body.len() - 1..f.body.len() - 1,
                [alloc(&name), store(&name, value)],
            );
            value = var(&name);
        }
        for i in 1..4 {
            setup.push(bind(&format!("b{i}"), load(var(&format!("b{}", i - 1)))));
        }
        for alias in [false, true] {
            let mut body = setup.clone();
            body.extend([
                free(var(if alias { "p" } else { "q" })),
                stmt(StmtKind::Expr(call(
                    8,
                    "mem.free",
                    vec![load(var("b3")).kind, Int(8)],
                ))),
                free(var("b3")),
                free(var("b2")),
                free(var("b1")),
                free(var("b0")),
            ]);
            check(
                Program::default(),
                f.clone(),
                body,
                alias.then_some((8, "double free")),
            );
        }
    }

    fn put_fresh(
        name: &str,
        ret: ExprKind,
        extra: Option<Stmt>,
        after: Vec<Stmt>,
        error: (usize, &str),
    ) {
        let mut f = function(name, None, expr(ret));
        f.params = vec![param("dst", Type::I64)];
        f.body.splice(
            ..0,
            [alloc("ptr"), store("dst", var("ptr"))]
                .into_iter()
                .chain(extra),
        );
        let mut setup = vec![
            buffer(),
            bind("out", call(5, name, vec![var("buf")])),
            bind("a", load(var("buf"))),
        ];
        setup.extend(after);
        check(Program::default(), f, setup, Some(error));
    }

    #[test]
    fn put_fresh_and_ret() {
        put_fresh(
            "put_fresh_and_ret",
            var("ptr"),
            None,
            vec![free(var("out")), free(var("a"))],
            (3, "double free"),
        );
    }

    #[test]
    fn put_fresh_twice() {
        put_fresh(
            "put_fresh_twice",
            Int(0),
            Some(store_at("dst", 8, var("ptr"))),
            vec![
                bind("b", call(6, "mem.load_i64", vec![var("buf"), Int(8)])),
                free(var("a")),
                free(var("b")),
            ],
            (3, "double free"),
        );
    }

    #[test]
    fn put_fresh_and_free() {
        put_fresh(
            "put_fresh_and_free",
            Int(0),
            Some(free(var("ptr"))),
            vec![stmt(StmtKind::Expr(load(var("a"))))],
            (7, "use-after-free"),
        );
    }

    fn check_drop(
        name: &str,
        fields: [(&str, ExprKind); 2],
        body: Vec<Stmt>,
        mut setup: Vec<Stmt>,
        alias: bool,
    ) {
        let mut program = buf_program();
        program.drops[0].type_name = name.into();
        let ty = declare_struct(
            &mut program,
            name,
            fields
                .iter()
                .map(|(field, _)| ((*field).into(), Type::I64))
                .collect(),
        );
        let mut release = program.functions.remove(0);
        release.params[0].ty = ty;
        release.body = body;
        setup.push(bind(
            "owner",
            expr(ExprKind::StructLit {
                name: name.into(),
                fields: fields
                    .into_iter()
                    .map(|(field, value)| (field.into(), expr(value)))
                    .collect(),
                type_args: vec![],
            }),
        ));
        check(
            program,
            release,
            setup,
            alias.then_some((1, "same allocation")),
        );
    }

    #[test]
    fn bag_drop_checks_each_wildcard_release() {
        let offset = ExprKind::BinOp(BinOp::Mul, Box::new(expr(var("i"))), Box::new(expr(Int(8))));
        let body = vec![
            bind("i", expr(Int(0))),
            stmt(StmtKind::While {
                test_prefix: vec![],
                cond: expr(ExprKind::BinOp(
                    BinOp::Lt,
                    Box::new(expr(var("i"))),
                    Box::new(expr(field("p", "len"))),
                )),
                invariants: vec![],
                decreases: None,
                body: vec![
                    free(call(2, "mem.load_i64", vec![field("p", "buf"), offset]).kind),
                    stmt(StmtKind::Assign {
                        name: "i".into(),
                        value: expr(ExprKind::BinOp(
                            BinOp::Add,
                            Box::new(expr(var("i"))),
                            Box::new(expr(Int(1))),
                        )),
                    }),
                ],
            }),
            stmt(StmtKind::Expr(call(
                3,
                "mem.free",
                vec![field("p", "buf"), Int(32)],
            ))),
        ];
        for alias in [false, true] {
            check_drop(
                "Bag",
                [("buf", var("buf")), ("len", Int(2))],
                body.clone(),
                vec![
                    buffer(),
                    cell(0, var("p")),
                    cell(8, var(if alias { "p" } else { "q" })),
                ],
                alias,
            );
        }
    }

    #[test]
    fn alias_drop_checks_release_against_sibling_access() {
        for alias in [false, true] {
            check_drop(
                "AliasDrop",
                [("a", var("p")), ("b", var(if alias { "p" } else { "q" }))],
                vec![
                    free(field("p", "a")),
                    stmt(StmtKind::Expr(load(field("p", "b")))),
                ],
                vec![],
                alias,
            );
        }
    }

    fn check_cell_export(
        program: Program,
        input: Param,
        setup: Vec<Stmt>,
        write: Stmt,
        read: Vec<Stmt>,
    ) {
        for fresh in [false, true] {
            for alias in [false, true] {
                let mut f = function("inner", None, expr(var("dst")));
                f.params = vec![input.clone()];
                let mut args = vec![var("input")];
                let mut body = setup.clone();
                let alloc = bind("dst", call(2, "mem.alloc", vec![Int(16)]));
                if fresh {
                    f.body.insert(0, alloc);
                    body.push(bind("dst", call(5, "inner", args)));
                } else {
                    f.params.push(param("dst", Type::I64));
                    args.push(var("dst"));
                    body.push(alloc);
                    body.push(stmt(StmtKind::Expr(call(5, "inner", args))));
                    f.body[0] = stmt(StmtKind::Return(expr(Int(0))));
                }
                f.body.insert(f.body.len() - 1, write.clone());
                body.push(free(var(if alias { "p" } else { "q" })));

                body.extend_from_slice(&read);
                body.push(stmt(StmtKind::Expr(call(
                    8,
                    "mem.free",
                    vec![var("dst"), Int(16)],
                ))));
                check(
                    program.clone(),
                    f,
                    body,
                    alias.then_some((7, "use-after-free")),
                );
            }
        }
    }

    #[test]
    fn slice_elements_reach_fresh_and_caller_cells() {
        for (pair, holder) in [(false, false), (true, false), (false, true)] {
            let mut program = Program::default();
            let mut ty = Type::I64;
            let mut element = expr(var("p"));
            if pair {
                ty = declare_struct(&mut program, "Pair", vec![("p".into(), Type::I64)]);
                element = expr(ExprKind::StructLit {
                    name: "Pair".into(),
                    fields: vec![("p".into(), element)],
                    type_args: vec![],
                });
            }
            ty = Type::Slice(Box::new(ty));
            let mut input = call(1, "slice.from_array", vec![var("src"), Int(0), Int(1)]);
            let mut base = var("w");
            if holder {
                ty = declare_struct(&mut program, "SliceHolder", vec![("sl".into(), ty)]);
                input = expr(ExprKind::StructLit {
                    name: "SliceHolder".into(),
                    fields: vec![("sl".into(), input)],
                    type_args: vec![],
                });
                base = field("w", "sl");
            }
            let mut value = index(base, Int(0));
            if pair {
                value = ExprKind::FieldAccess(Box::new(expr(value)), "p".into());
            }
            check_cell_export(
                program,
                Param {
                    ownership: Ownership::View,
                    ..param("w", ty)
                },
                vec![
                    bind("src", expr(ArrayLit(vec![element]))),
                    bind("input", input),
                ],
                store("dst", value),
                vec![stmt(StmtKind::Expr(load(load(var("dst")).kind)))],
            );
        }
    }

    #[test]
    fn whole_wrapper_reaches_fresh_and_caller_cells() {
        let (program, ty, wrap) = mixed_wrapper("Wrap", "p", expr(var("p")));
        let typed = |callee: &str, args: Vec<Expr>| {
            expr(ExprKind::Call {
                callee: callee.into(),
                args,
                type_args: vec![ty.clone()],
            })
        };
        let mut args = vec![expr(var("dst")), expr(Int(0))];
        let take = typed("mem.take", args.clone());
        args.push(expr(var("w")));
        check_cell_export(
            program,
            Param {
                ownership: Ownership::Own,
                ..param("w", ty.clone())
            },
            vec![bind("input", wrap)],
            stmt(StmtKind::Expr(typed("mem.put", args))),
            vec![
                bind("out", take),
                stmt(StmtKind::Expr(load(field("out", "p")))),
            ],
        );
    }

    #[test]
    fn nested_fresh_buffers_reach_caller_cells() {
        for depth in 1..=3 {
            for alias in [false, true] {
                let mut f = function("inner", None, expr(Int(0)));
                f.params.push(param("dst", Type::I64));
                let mut value = var("p");
                let mut read = load(var("buf"));
                for i in 0..depth {
                    let name = format!("b{i}");
                    let alloc = bind(&name, call(i + 1, "mem.alloc", vec![Int(8)]));
                    f.body.splice(
                        f.body.len() - 1..f.body.len() - 1,
                        [alloc, store(&name, value)],
                    );
                    value = var(&name);
                    read = load(read.kind);
                }
                f.body.insert(f.body.len() - 1, store("dst", value));
                let setup = vec![
                    buffer(),
                    stmt(StmtKind::Expr(call(5, "inner", vec![var("p"), var("buf")]))),
                    free(var(if alias { "p" } else { "q" })),
                    stmt(StmtKind::Expr(load(read.kind))),
                    free_buffer(),
                ];
                check(
                    Program::default(),
                    f,
                    setup,
                    alias.then_some((7, "use-after-free")),
                );
            }
        }
    }

    #[test]
    fn copy_into_dereferenced_destination_reaches_caller() {
        for alias in [false, true] {
            let mut f = function("inner", None, expr(Int(0)));
            f.params = vec![param("src", Type::I64), param("holder", Type::I64)];
            f.body.splice(
                ..0,
                [
                    bind("dst", load(var("holder"))),
                    store("dst", load(var("src")).kind),
                ],
            );
            let setup = vec![
                buffer(),
                cell(0, var("p")),
                bind("dst", call(2, "mem.alloc", vec![Int(8)])),
                bind("holder", call(3, "mem.alloc", vec![Int(8)])),
                store("holder", var("dst")),
                stmt(StmtKind::Expr(call(
                    5,
                    "inner",
                    vec![var("buf"), var("holder")],
                ))),
                free(var(if alias { "p" } else { "q" })),
                stmt(StmtKind::Expr(load(load(var("dst")).kind))),
                free_buffer(),
                free(var("dst")),
                free(var("holder")),
            ];
            check(
                Program::default(),
                f,
                setup,
                alias.then_some((7, "use-after-free")),
            );
        }
    }

    fn mixed_wrapper(name: &str, raw: &str, value: Expr) -> (Program, Type, Expr) {
        let mut program = buf_program();
        let (other, ty, sibling) = if name == "SliceHolder" {
            (
                "sl",
                Type::Slice(Box::new(Type::U8)),
                call(1, "slice.from_buf", vec![var("buf"), Int(0), Int(8)]),
            )
        } else {
            (
                "owned",
                declare_struct(&mut program, "Buf", vec![("ptr".into(), Type::I64)]),
                expr(buf_value(expr(Int(0)))),
            )
        };
        let ty = declare_struct(
            &mut program,
            name,
            vec![(other.into(), ty), (raw.into(), Type::I64)],
        );
        let value = expr(ExprKind::StructLit {
            name: name.into(),
            fields: vec![(other.into(), sibling), (raw.into(), value)],
            type_args: vec![],
        });
        (program, ty, value)
    }

    #[test]
    fn copy_into_holder_tracks_caller_and_sibling_releases() {
        for offset in [0, 8] {
            for alias in [false, true] {
                let (program, ty, holder) =
                    mixed_wrapper("Holder", "buf", call(2, "mem.alloc", vec![Int(8)]));
                let mut f = function("inner", None, expr(Int(0)));
                f.params = vec![
                    param("src", Type::I64),
                    Param {
                        ownership: Ownership::Inout,
                        ..param("h", ty)
                    },
                ];
                let mut setup = vec![buffer(), bind("h", holder)];
                if offset != 0 {
                    setup.push(cell(0, var("p")));
                    f.body.insert(0, free(load(var("src")).kind));
                }
                f.body.splice(
                    f.body.len() - 1..f.body.len() - 1,
                    [
                        bind("v", call(4, "mem.load_i64", vec![var("src"), Int(offset)])),
                        stmt(StmtKind::Expr(call(
                            4,
                            "mem.store_i64",
                            vec![field("h", "buf"), Int(0), var("v")],
                        ))),
                    ],
                );
                setup.push(cell(offset, var(if alias { "p" } else { "q" })));
                setup.push(stmt(StmtKind::Expr(call(
                    5,
                    "inner",
                    vec![var("buf"), var("h")],
                ))));
                if offset == 0 {
                    setup.push(free(var("p")));
                }
                setup.push(stmt(StmtKind::Expr(load(load(field("h", "buf")).kind))));
                setup.extend([free_buffer(), free(field("h", "buf"))]);
                check(program, f, setup, alias.then_some((7, "use-after-free")));
            }
        }
    }

    fn store_in_fresh(name: &str) {
        for alias in [false, true] {
            let (program, ty, wrap) = mixed_wrapper(name, "p", expr(var("p")));
            let mut f = function("inner", None, expr(var("b")));
            f.params = vec![Param {
                ownership: Ownership::View,
                ..param("w", ty)
            }];
            f.body.splice(
                ..0,
                [
                    bind("b", call(3, "mem.alloc", vec![Int(8)])),
                    stmt(StmtKind::Expr(call(
                        4,
                        "mem.store_i64",
                        vec![var("b"), Int(0), field("w", "p")],
                    ))),
                ],
            );
            let setup = vec![
                buffer(),
                bind("w", wrap),
                bind("b", call(5, "inner", vec![var("w")])),
                free(if alias { field("w", "p") } else { var("q") }),
                stmt(StmtKind::Expr(load(load(var("b")).kind))),
                free_buffer(),
                free(var("b")),
            ];
            check(program, f, setup, alias.then_some((7, "use-after-free")));
        }
    }

    #[test]
    fn fresh_cell_keeps_raw_field_beside_owner() {
        store_in_fresh("Wrap");
    }

    #[test]
    fn fresh_cell_keeps_raw_field_beside_slice() {
        store_in_fresh("SliceHolder");
    }

    fn take_wrap(inout: bool) {
        for alias in [false, true] {
            let (program, ty, wrap) = mixed_wrapper("Wrap", "p", expr(var("p")));
            let take = Expr {
                kind: ExprKind::Call {
                    callee: "mem.take".into(),
                    args: vec![expr(var("src")), expr(Int(0))],
                    type_args: vec![ty.clone()],
                },
                span: Span::new(4, 1),
            };
            let mut f = function("inner", None, expr(Int(0)));
            f.params = vec![param("src", Type::I64)];
            let mut setup = vec![
                buffer(),
                stmt(StmtKind::Expr(call(
                    2,
                    "mem.put",
                    vec![var("buf"), Int(0), wrap.kind],
                ))),
            ];
            if inout {
                f.params.push(Param {
                    ownership: Ownership::Inout,
                    ..param("out", ty)
                });
                f.body.insert(
                    0,
                    stmt(StmtKind::Assign {
                        name: "out".into(),
                        value: take,
                    }),
                );
                setup.push(bind("w", mixed_wrapper("Wrap", "p", expr(Int(0))).2));
                setup.push(stmt(StmtKind::Expr(call(
                    5,
                    "inner",
                    vec![var("buf"), var("w")],
                ))));
            } else {
                f.ret_ty = ty;
                f.body[0] = stmt(StmtKind::Return(take));
                setup.push(bind("w", call(5, "inner", vec![var("buf")])));
            }
            setup.push(free(var(if alias { "p" } else { "q" })));
            setup.push(stmt(StmtKind::Expr(load(field("w", "p")))));
            setup.push(free_buffer());
            check(program, f, setup, alias.then_some((7, "use-after-free")));
        }
    }

    #[test]
    fn take_wrap_return_preserves_raw_field() {
        take_wrap(false);
    }

    #[test]
    fn take_wrap_out_preserves_raw_field() {
        take_wrap(true);
    }

    #[test]
    fn released_argument_can_alias_loaded_inout() {
        for alias in [false, true] {
            transfer(Action::Inout, true, 0, alias);
        }
    }

    #[test]
    fn distinct_offsets_can_alias_inout_and_cell_outputs() {
        for action in [Action::Inout, Action::Store] {
            for alias in [false, true] {
                transfer(action, false, 8, alias);
            }
        }
    }

    #[test]
    fn wildcard_take_preserves_inout_pair_fields() {
        let mut program = Program::default();
        let ty = declare_struct(
            &mut program,
            "Pair",
            vec![("a".into(), Type::I64), ("b".into(), Type::I64)],
        );
        let pair = |a| ExprKind::StructLit {
            name: "Pair".into(),
            fields: vec![("a".into(), expr(a)), ("b".into(), expr(Int(0)))],
            type_args: vec![],
        };
        let take = |offset| Expr {
            kind: ExprKind::Call {
                callee: "mem.take".into(),
                args: vec![expr(var("src")), expr(offset)],
                type_args: vec![ty.clone()],
            },
            span: Span::new(3, 1),
        };
        let field = |value| ExprKind::FieldAccess(Box::new(value), "a".into());
        let mut f = function("inner", None, expr(Int(0)));
        f.params = vec![
            param("src", Type::I64),
            param("i", Type::I64),
            Param {
                ownership: Ownership::Inout,
                ..param("out", ty.clone())
            },
        ];
        let next = ExprKind::BinOp(
            BinOp::Add,
            Box::new(expr(var("i"))),
            Box::new(expr(Int(16))),
        );
        f.body.splice(
            ..0,
            [
                free(field(take(var("i")))),
                stmt(StmtKind::Assign {
                    name: "out".into(),
                    value: take(next),
                }),
            ],
        );
        let put = |offset| {
            stmt(StmtKind::Expr(call(
                2,
                "mem.put",
                vec![var("buf"), Int(offset), pair(var("p"))],
            )))
        };
        let setup = vec![
            buffer(),
            put(0),
            put(16),
            bind("out", expr(pair(Int(0)))),
            stmt(StmtKind::Expr(call(
                5,
                "inner",
                vec![var("buf"), Int(0), var("out")],
            ))),
            stmt(StmtKind::Expr(load(field(expr(var("out")))))),
        ];
        check(program, f, setup, Some((7, "use-after-free")));
    }

    #[test]
    fn raw_field_of_dropping_wrapper_keeps_loaded_pointer() {
        for inout in [false, true] {
            let mut program = buf_program();
            let ty = declare_struct(
                &mut program,
                "Wrap",
                vec![
                    ("s".into(), Type::Struct("Buf".into())),
                    ("p".into(), Type::I64),
                ],
            );
            let wrap = |p| {
                expr(ExprKind::StructLit {
                    name: "Wrap".into(),
                    fields: vec![
                        (
                            "s".into(),
                            expr(buf_value(call(2, "mem.alloc", vec![Int(8)]))),
                        ),
                        ("p".into(), p),
                    ],
                    type_args: vec![],
                })
            };
            let mut f = function("inner", None, expr(Int(0)));
            let value = wrap(load(var("p")));
            let mut setup = vec![buffer(), cell(0, var("p"))];
            if inout {
                f.params.push(Param {
                    ownership: Ownership::Inout,
                    ..param("out", ty)
                });
                f.body.insert(
                    0,
                    stmt(StmtKind::Assign {
                        name: "out".into(),
                        value,
                    }),
                );
                setup.push(bind("out", wrap(expr(Int(0)))));
                setup.push(stmt(StmtKind::Expr(call(
                    5,
                    "inner",
                    vec![var("buf"), var("out")],
                ))));
            } else {
                f.ret_ty = ty;
                f.body[0] = stmt(StmtKind::Return(value));
                setup.push(bind("out", call(5, "inner", vec![var("buf")])));
            }
            setup.push(free(var("p")));
            setup.push(stmt(StmtKind::Expr(load(ExprKind::FieldAccess(
                Box::new(expr(var("out"))),
                "p".into(),
            )))));
            check(program, f, setup, Some((7, "use-after-free")));
        }
    }

    fn indexed_free() -> FnDecl {
        let mut f = function("inner", None, expr(Int(0)));
        f.params.push(param("i", Type::I64));
        f.body.insert(
            0,
            free(call(3, "mem.load_i64", vec![var("p"), var("i")]).kind),
        );
        f
    }

    fn free_at(before: Vec<Stmt>, after: Vec<Stmt>, error: Option<(usize, &str)>) {
        let mut setup = vec![buffer(), cell(0, var("p"))];
        setup.extend(before);
        setup.push(release_at(5));
        setup.extend(after);
        setup.push(free_buffer());
        check(Program::default(), indexed_free(), setup, error);
    }

    fn release_at(line: usize) -> Stmt {
        stmt(StmtKind::Expr(call(
            line,
            "inner",
            vec![var("buf"), Int(0)],
        )))
    }

    #[test]
    fn wildcard_free_marks_reloaded_cell_dead() {
        let read = stmt(StmtKind::Expr(load(load(var("buf")).kind)));
        free_at(vec![], vec![read.clone()], Some((7, "use-after-free")));
        free_at(vec![], vec![cell(0, var("q")), read], None);
    }

    #[test]
    fn wildcard_free_checks_previous_direct_release() {
        free_at(vec![free(var("p"))], vec![], Some((5, "double free")));
    }

    #[test]
    fn wildcard_free_checks_previous_wildcard_release() {
        free_at(vec![], vec![release_at(6)], Some((6, "double free")));
    }

    #[test]
    fn indexed_free_checks_opaque_parameter_contents() {
        let release = |line, offset| {
            stmt(StmtKind::Expr(call(
                line,
                "inner",
                vec![var("p"), Int(offset)],
            )))
        };
        for (after, error) in [
            (release(6, 0), Some((6, "double free"))),
            (release(6, 8), None),
            (
                stmt(StmtKind::Expr(load(var("saved")))),
                Some((7, "use-after-free")),
            ),
        ] {
            check(
                Program::default(),
                indexed_free(),
                vec![bind("saved", load(var("p"))), release(5, 0), after],
                error,
            );
        }
    }

    #[derive(Clone, Copy, PartialEq)]
    enum Pick {
        Array,
        Slice,
        Conditional,
        CrossArgument,
        Store,
    }

    fn check_pick(mode: Pick) {
        for alias in [false, true] {
            let mut f = indexed(Type::I64);
            let mut setup = vec![];
            let mut input = ArrayLit(vec![
                expr(var(if alias { "p" } else { "r" })),
                expr(var("q")),
            ]);
            if mode == Pick::Slice {
                f.params[0].ty = Type::Slice(Box::new(Type::I64));
                f.params[0].ownership = Ownership::View;
                setup.push(bind("src", expr(input)));
                input = call(1, "slice.from_array", vec![var("src"), Int(0), Int(2)]).kind;
            }
            let mut args = vec![input, Int(0)];
            let element = index(var("arr"), var("i"));
            let result = match mode {
                Pick::Conditional => {
                    f.params.push(param("c", Type::Bool));
                    args.push(var("c"));
                    ExprKind::IfExpr {
                        cond: Box::new(expr(var("c"))),
                        then_body: vec![stmt(StmtKind::Expr(expr(element)))],
                        else_body: vec![stmt(StmtKind::Expr(expr(next())))],
                    }
                }
                Pick::CrossArgument => {
                    f.params.insert(0, param("x", Type::I64));
                    args.insert(0, var("p"));
                    f.body.push(free(var("x")));
                    element
                }
                Pick::Store => {
                    f.params.push(param("dst", Type::I64));
                    args.push(var("dst"));
                    setup.push(bind("dst", call(2, "mem.alloc", vec![Int(8)])));
                    f.body.push(stmt(StmtKind::Expr(call(
                        4,
                        "mem.store_i64",
                        vec![var("dst"), Int(0), element],
                    ))));
                    Int(0)
                }
                Pick::Array | Pick::Slice => element,
            };
            f.body.push(stmt(StmtKind::Return(expr(result))));
            setup.push(bind("out", call(5, "inner", args)));
            if mode != Pick::CrossArgument {
                setup.push(free(var("p")));
            }
            let ptr = if mode == Pick::Store {
                call(6, "mem.load_i64", vec![var("dst"), Int(0)]).kind
            } else {
                var("out")
            };

            setup.push(stmt(StmtKind::Expr(load(ptr))));
            if mode == Pick::Store {
                setup.push(free(var("dst")));
            }
            check(
                Program::default(),
                f,
                setup,
                alias.then_some((7, "use-after-free")),
            );
        }
    }

    #[test]
    fn caller_release_reaches_array_slice_and_conditional_results() {
        for mode in [Pick::Array, Pick::Slice, Pick::Conditional] {
            check_pick(mode);
        }
    }

    #[test]
    fn release_reaches_another_arguments_indexed_result() {
        check_pick(Pick::CrossArgument);
    }

    #[test]
    fn caller_release_reaches_indexed_cell_contents() {
        check_pick(Pick::Store);
    }

    #[test]
    fn field_release_reaches_whole_element_returns_and_writebacks() {
        for (row, inout) in [(false, false), (false, true), (true, false)] {
            let ty = if row {
                Type::Array(Box::new(Type::I64), 2)
            } else {
                Type::Struct("Pair".into())
            };
            let item = |ptr| {
                if row {
                    expr(ArrayLit(vec![expr(ptr), expr(Int(0))]))
                } else {
                    expr(ExprKind::StructLit {
                        name: "Pair".into(),
                        fields: vec![("a".into(), expr(ptr)), ("b".into(), expr(Int(0)))],
                        type_args: vec![],
                    })
                }
            };
            let field = |v| {
                if row {
                    index(v, Int(0))
                } else {
                    ExprKind::FieldAccess(Box::new(expr(v)), "a".into())
                }
            };
            let mut f = indexed(ty.clone());
            f.body.push(free(field(index(var("arr"), var("i")))));
            let input = ArrayLit(vec![item(var("p")), item(var("p"))]);
            let mut setup = vec![];
            if inout {
                f.params.push(Param {
                    ownership: Ownership::Inout,
                    ..param("out", ty)
                });
                f.body.push(stmt(StmtKind::Assign {
                    name: "out".into(),
                    value: expr(next()),
                }));
                f.body.push(stmt(StmtKind::Return(expr(Int(0)))));
                setup.push(bind("out", item(Int(0))));
                setup.push(stmt(StmtKind::Expr(call(
                    5,
                    "inner",
                    vec![input, Int(0), var("out")],
                ))));
            } else {
                f.ret_ty = ty;
                f.body.push(stmt(StmtKind::Return(expr(next()))));
                setup.push(bind("out", call(5, "inner", vec![input, Int(0)])));
            }
            setup.push(stmt(StmtKind::Expr(load(field(var("out"))))));
            check(Program::default(), f, setup, Some((7, "use-after-free")));
        }
    }

    fn variant(tag: &str, ptr: ExprKind) -> Expr {
        expr(ExprKind::EnumVariant {
            enum_name: "Boxed".into(),
            variant: tag.into(),
            payload: Some(Box::new(expr(ptr))),
            type_args: vec![],
        })
    }

    fn on_variant(value: ExprKind, tag: &str, body: Stmt) -> Stmt {
        stmt(StmtKind::Match {
            scrutinee: expr(value),
            arms: vec![
                MatchArm {
                    origin: ArmOrigin::Written,
                    inout: false,
                    pattern: Some(variant(tag, var("x"))),
                    binding: Some("x".into()),
                    body: vec![body],
                },
                MatchArm {
                    origin: ArmOrigin::Written,
                    inout: false,
                    pattern: None,
                    binding: None,
                    body: vec![],
                },
            ],
        })
    }

    #[derive(Clone, Copy, PartialEq)]
    enum Cases {
        Single,
        Dynamic,
        ExactFirst,
        Wrapped,
        Payload,
        Whole,
    }

    fn check_variants(case: Cases, alias: bool) {
        let mut program = Program::default();
        program.enums.push(EnumDecl {
            is_pub: false,
            crate_name: String::new(),
            name: "Boxed".into(),
            variants: ["One", "Two"]
                .into_iter()
                .enumerate()
                .map(|(i, name)| EnumVariantDecl {
                    name: name.into(),
                    discriminant: i as i64,
                    payload: Some(Type::I64),
                })
                .collect(),
            type_params: vec![],
            mono_origin: None,
            span: Span::new(1, 1),
        });
        let boxed = Type::Enum("Boxed".into());
        let mut f = indexed(boxed.clone());
        let one = variant("One", var("p"));
        let two = variant("Two", var(if alias { "p" } else { "q" }));
        let i = if case == Cases::ExactFirst {
            Int(0)
        } else {
            var("i")
        };
        let first = index(var("arr"), i);
        let (input, first, second) = match case {
            Cases::Single => {
                f.params[0].ty = boxed.clone();
                let choice = ExprKind::IfExpr {
                    cond: Box::new(expr(var("c"))),
                    then_body: vec![stmt(StmtKind::Expr(one))],
                    else_body: vec![stmt(StmtKind::Expr(two))],
                };
                (choice, var("arr"), var("arr"))
            }
            Cases::Wrapped => {
                let wrap = |v| {
                    expr(ExprKind::StructLit {
                        name: "Wrap".into(),
                        fields: vec![("e".into(), v)],
                        type_args: vec![],
                    })
                };
                let field = |v| ExprKind::FieldAccess(Box::new(expr(v)), "e".into());
                f.params[0].ty = Type::Array(Box::new(Type::Struct("Wrap".into())), 2);
                (
                    ArrayLit(vec![wrap(one), wrap(two)]),
                    field(first),
                    field(next()),
                )
            }
            _ => (ArrayLit(vec![one, two]), first, next()),
        };
        f.body.push(on_variant(first, "One", free(var("x"))));
        let invoke = call(5, "inner", vec![input, Int(0)]);
        let mut setup = vec![bind("out", invoke)];
        let error = if case == Cases::Whole {
            f.ret_ty = boxed;
            f.body.push(stmt(StmtKind::Return(expr(second))));
            setup.push(on_variant(
                var("out"),
                "Two",
                stmt(StmtKind::Expr(load(var("x")))),
            ));
            (7, "use-after-free")
        } else {
            let result = if case == Cases::Payload {
                expr(var("x"))
            } else {
                load(var("x"))
            };
            f.body
                .push(on_variant(second, "Two", stmt(StmtKind::Return(result))));
            f.body.push(stmt(StmtKind::Return(expr(Int(0)))));
            if case == Cases::Payload {
                setup.push(stmt(StmtKind::Expr(load(var("out")))));
                (7, "use-after-free")
            } else {
                (5, "same allocation")
            }
        };
        check(
            program,
            f,
            setup,
            (alias && case != Cases::Single).then_some(error),
        );
    }

    #[test]
    fn different_elements_can_share_pointers_across_variants() {
        for case in [
            Cases::Dynamic,
            Cases::ExactFirst,
            Cases::Wrapped,
            Cases::Payload,
            Cases::Whole,
        ] {
            check_variants(case, false);
            check_variants(case, true);
        }
    }

    #[test]
    fn variants_of_one_value_remain_exclusive() {
        check_variants(Cases::Single, true);
    }
}
