use super::*;
use std::time::{Duration, Instant};

fn at() -> Span {
    Span::new(1, 1)
}

fn expr(kind: ExprKind) -> Expr {
    Expr { kind, span: at() }
}

fn int(v: i64) -> Expr {
    expr(ExprKind::Int(v))
}

fn var(name: &str) -> Expr {
    expr(ExprKind::Var(name.to_string()))
}

fn call(callee: &str, args: Vec<Expr>, type_args: Vec<Type>) -> Expr {
    expr(ExprKind::Call {
        callee: callee.to_string(),
        args,
        type_args,
    })
}

fn literal(name: &str, fields: Vec<(&str, Expr)>) -> Expr {
    let fields = fields
        .into_iter()
        .map(|(f, e)| (f.to_string(), e))
        .collect();
    expr(ExprKind::StructLit {
        name: name.to_string(),
        fields,
        type_args: Vec::new(),
    })
}

fn field(base: Expr, name: &str) -> Expr {
    expr(ExprKind::FieldAccess(Box::new(base), name.to_string()))
}

fn stmt(kind: StmtKind) -> Stmt {
    Stmt { kind, span: at() }
}

fn ret(e: Expr) -> Stmt {
    stmt(StmtKind::Return(e))
}

fn param() -> Type {
    Type::TypeParam("T".to_string())
}

fn named(name: &str) -> Type {
    Type::Struct(name.to_string())
}

fn of(name: &str, args: Vec<Type>) -> Type {
    Type::Generic {
        name: name.to_string(),
        args,
    }
}

fn strings(items: &[&str]) -> Vec<String> {
    items.iter().map(|s| s.to_string()).collect()
}

fn set(items: &[&str]) -> BTreeSet<String> {
    items.iter().map(|s| s.to_string()).collect()
}

fn structure(owner: &str, name: &str, params: &[&str], fields: Vec<(&str, Type)>) -> StructDecl {
    StructDecl {
        view_fields: Vec::new(),
        is_pub: true,
        crate_name: owner.to_string(),
        name: name.to_string(),
        field_ranges: Vec::new(),
        defaults: fields.iter().map(|_| None).collect(),
        fields: fields
            .into_iter()
            .map(|(f, t)| (f.to_string(), t))
            .collect(),
        is_opaque: false,
        models: Vec::new(),
        invariants: Vec::new(),
        type_params: strings(params),
        mono_origin: None,
        instance_args: Vec::new(),
        span: at(),
    }
}

fn enumeration(owner: &str, name: &str, params: &[&str], payload: Type) -> EnumDecl {
    let variant = |name: &str, discriminant, payload| EnumVariantDecl {
        name: name.to_string(),
        discriminant,
        payload,
    };
    EnumDecl {
        is_pub: true,
        crate_name: owner.to_string(),
        name: name.to_string(),
        variants: vec![variant("Some", 0, Some(payload)), variant("None", 1, None)],
        type_params: strings(params),
        mono_origin: None,
        span: at(),
    }
}

fn drop_of(
    owner: &str,
    name: &str,
    params: &[&str],
    effects: &[&str],
    body: Vec<Stmt>,
) -> DropDecl {
    DropDecl {
        crate_name: owner.to_string(),
        type_name: name.to_string(),
        type_params: strings(params),
        self_name: "self".to_string(),
        effects: strings(effects),
        body,
        mono_origin: None,
        span: at(),
    }
}

fn function(
    owner: &str,
    name: &str,
    params: Vec<(&str, Ownership, Type)>,
    ret_ty: Type,
    body: Vec<Stmt>,
) -> FnDecl {
    FnDecl {
        is_pub: true,
        crate_name: owner.to_string(),
        name: name.to_string(),
        params: params
            .into_iter()
            .map(|(n, ownership, ty)| Param {
                name: n.to_string(),
                ownership,
                ty,
                refinement: None,
                span: at(),
            })
            .collect(),
        ret_ty,
        ret_ownership: Ownership::Copy,
        ret_refinement: None,
        effects: Vec::new(),
        requires: Vec::new(),
        ensures: Vec::new(),
        decreases: None,
        body,
        type_params: strings(&["T"]),
        type_bounds: Vec::new(),
        mono_origin: None,
        method_of: None,
        method_name: None,
        is_lemma: false,
        is_ghost: false,
        is_extern_c: false,
        span: at(),
    }
}

fn consumer(ty: Type) -> FnDecl {
    function(
        "app",
        "f",
        vec![("h", Ownership::Own, ty)],
        Type::I64,
        vec![ret(int(1))],
    )
}

fn library() -> Program {
    let take = call(
        "mem.take",
        vec![field(var("self"), "p"), int(0)],
        vec![param()],
    );
    let keep = stmt(StmtKind::Let {
        name: "v".to_string(),
        ownership: Ownership::Copy,
        ty: Type::Infer,
        refinement: None,
        value: take,
    });
    let size = call("mem.size_of", Vec::new(), vec![param()]);
    let free = stmt(StmtKind::Expr(call(
        "mem.free",
        vec![field(var("self"), "p"), size],
        Vec::new(),
    )));
    Program {
        structs: vec![
            structure("lib", "G", &["T"], vec![("v", param())]),
            structure("lib", "Loud", &[], vec![("x", Type::I64)]),
            structure("lib", "Cell", &["T"], vec![("p", Type::I64)]),
            structure("lib", "Raw", &["T"], vec![("p", Type::I64)]),
            structure("lib", "Tag", &["T"], vec![("x", Type::I64)]),
            structure("lib", "Own", &["T"], vec![("v", param())]),
        ],
        drops: vec![
            drop_of("lib", "G", &["T"], &["io"], Vec::new()),
            drop_of("lib", "Loud", &[], &["io"], Vec::new()),
            drop_of("lib", "Cell", &["T"], &["mem"], vec![keep, free.clone()]),
            drop_of("lib", "Raw", &["T"], &["mem"], vec![free]),
        ],
        ..Program::default()
    }
}

fn reached(program: &Program, name: &str) -> BTreeSet<String> {
    let report = audit_program_effects(program, &BTreeMap::new());
    report.fn_transitive_effects[&format!("app::{}", name)].clone()
}

fn reached_by_dropping(extra: Vec<StructDecl>, ty: Type) -> BTreeSet<String> {
    let mut program = library();
    program.structs.extend(extra);
    program.functions.push(consumer(ty));
    reached(&program, "f")
}

#[test]
fn effects_keep_the_declared_body_and_include_implicit_drops() {
    let mut program = library();
    program.functions.push(consumer(of("G", vec![param()])));
    let (items, _) = crate::items::build(&program);
    let (decl, implicit) = items.functions().next().unwrap();
    assert!(std::ptr::eq(decl, &program.functions[0]));
    assert_eq!(decl.body.len(), 1);
    assert!(!implicit.is_empty());
    let (_, effects) = items.effects(&BTreeMap::new(), "");
    assert!(effects["app::f"].keys().any(|s| s.effect == "io"));
}

#[test]
fn generic_struct_field_contributes_its_drop() {
    let holder = structure("app", "H", &["T"], vec![("g", of("G", vec![param()]))]);
    assert_eq!(
        reached_by_dropping(vec![holder], of("H", vec![param()])),
        set(&["io"])
    );
}

#[test]
fn generic_enum_payload_contributes_its_drop() {
    let mut program = library();
    program
        .enums
        .push(enumeration("app", "O", &["T"], of("G", vec![param()])));
    program.functions.push(consumer(of("O", vec![param()])));
    assert_eq!(reached(&program, "f"), set(&["io"]));
}

#[test]
fn array_fields_of_generics_contribute_their_drop() {
    let cells = Type::Array(Box::new(of("G", vec![param()])), 2);
    let holder = structure("app", "H", &["T"], vec![("g", cells)]);
    assert_eq!(
        reached_by_dropping(vec![holder], of("H", vec![param()])),
        set(&["io"])
    );
}

#[test]
fn type_arguments_dropped_by_a_container_are_charged() {
    let loud = || named("Loud");
    assert_eq!(
        reached_by_dropping(Vec::new(), of("Own", vec![loud()])),
        set(&["io"])
    );
    assert_eq!(
        reached_by_dropping(Vec::new(), of("Cell", vec![loud()])),
        set(&["io", "mem", "raw_mem"])
    );
    let nested = of("Cell", vec![of("Own", vec![loud()])]);
    assert_eq!(
        reached_by_dropping(Vec::new(), nested),
        set(&["io", "mem", "raw_mem"])
    );
    let holder = structure(
        "app",
        "W",
        &["T"],
        vec![("c", of("Cell", vec![loud()])), ("t", param())],
    );
    assert_eq!(
        reached_by_dropping(vec![holder], of("W", vec![param()])),
        set(&["io", "mem", "raw_mem"])
    );
}

#[test]
fn type_arguments_that_are_never_dropped_are_free() {
    let loud = || named("Loud");
    assert_eq!(
        reached_by_dropping(Vec::new(), of("Tag", vec![loud()])),
        set(&[])
    );
    assert_eq!(
        reached_by_dropping(Vec::new(), of("Raw", vec![loud()])),
        set(&["mem", "raw_mem"])
    );
}

#[test]
fn an_instance_that_is_moved_out_is_not_charged_for_a_dropped_sibling() {
    let mut program = library();
    let params = |swap: bool| {
        let (a, b) = if swap { ("k", "h") } else { ("h", "k") };
        vec![
            (a, Ownership::Own, of("Cell", vec![named("Loud")])),
            (b, Ownership::Own, of("Cell", vec![Type::I64])),
        ]
    };
    let loud = of("Cell", vec![named("Loud")]);
    program.functions.push(function(
        "app",
        "keeps",
        params(false),
        loud,
        vec![ret(var("h"))],
    ));
    let quiet = of("Cell", vec![Type::I64]);
    program.functions.push(function(
        "app",
        "loses",
        params(true),
        quiet,
        vec![ret(var("h"))],
    ));
    assert_eq!(reached(&program, "keeps"), set(&["mem", "raw_mem"]));
    assert_eq!(reached(&program, "loses"), set(&["io", "mem", "raw_mem"]));
}

#[test]
fn shared_and_recursive_generic_types_are_walked_once() {
    let levels = 200;
    let mut extra: Vec<StructDecl> = (0..levels)
        .map(|i| {
            let next = || of(&format!("D{}", i + 1), vec![param()]);
            structure(
                "app",
                &format!("D{}", i),
                &["T"],
                vec![("a", next()), ("b", next()), ("c", next())],
            )
        })
        .collect();
    extra.push(structure(
        "app",
        &format!("D{}", levels),
        &["T"],
        vec![("g", of("G", vec![param()]))],
    ));
    let start = Instant::now();
    assert_eq!(
        reached_by_dropping(extra, of("D0", vec![param()])),
        set(&["io"])
    );
    let wrapped = of("R", vec![of("Own", vec![param()])]);
    let looped = structure(
        "app",
        "R",
        &["T"],
        vec![("next", wrapped), ("g", of("G", vec![param()]))],
    );
    assert_eq!(
        reached_by_dropping(vec![looped], of("R", vec![param()])),
        set(&["io"])
    );
    assert!(start.elapsed() < Duration::from_secs(5));
}

#[test]
fn long_generic_chains_propagate_in_one_visit_per_definition() {
    let levels = 1500;
    let name = |i: usize| format!("C{:05}", i);
    let mut extra: Vec<StructDecl> = (0..levels)
        .map(|i| {
            structure(
                "app",
                &name(i),
                &["T"],
                vec![("a", of(&name(i + 1), vec![param()]))],
            )
        })
        .collect();
    extra.push(structure(
        "app",
        &name(levels),
        &["T"],
        vec![("g", of("G", vec![param()]))],
    ));
    let mut program = library();
    program.structs.extend(extra);
    program
        .functions
        .push(consumer(of(&name(0), vec![param()])));
    let (items, _) = crate::items::build(&program);
    let start = Instant::now();
    let (_, effects) = items.effects(&BTreeMap::new(), "");
    assert!(start.elapsed() < Duration::from_secs(2));
    assert!(effects["app::f"].keys().any(|s| s.effect == "io"));
}

fn with_iface(callee: &str, body: Vec<Stmt>) -> Program {
    let mut program = library();
    let (name, method) = callee.rsplit_once("::").expect("method");
    program.ifaces.push(IfaceDecl {
        is_pub: true,
        crate_name: "lib".to_string(),
        name: name.to_string(),
        type_params: Vec::new(),
        methods: vec![IfaceMethodDecl {
            name: method.to_string(),
            params: Vec::new(),
            ret_ty: Type::I64,
            ret_ownership: Ownership::Copy,
            ret_refinement: None,
            effects: strings(&["io"]),
            requires: Vec::new(),
            ensures: Vec::new(),
            decreases: None,
            span: at(),
        }],
        span: at(),
    });
    program.functions.push(function(
        "app",
        "f",
        vec![("t", Ownership::View, param())],
        Type::I64,
        body,
    ));
    program
}

#[test]
fn a_bound_method_call_contributes_the_declared_effects() {
    let bound = || call("__iface::Z::z", vec![var("t")], vec![param()]);
    let looped = stmt(StmtKind::While {
        test_prefix: Vec::new(),
        cond: expr(ExprKind::BinOp(
            BinOp::Lt,
            Box::new(int(0)),
            Box::new(bound()),
        )),
        invariants: Vec::new(),
        decreases: None,
        body: vec![stmt(StmtKind::Break)],
    });
    let argument = call("wrapping_add", vec![int(1), bound()], Vec::new());
    for body in [
        vec![ret(bound())],
        vec![looped, ret(int(0))],
        vec![ret(argument)],
    ] {
        let program = with_iface("Z::z", body);
        assert_eq!(reached(&program, "f"), set(&["io"]));
        let budgets = BTreeMap::from([("app".to_string(), BTreeSet::new())]);
        let report = audit_program_effects(&program, &budgets);
        assert_eq!(report.crates["app"].violations.len(), 1);
        assert_eq!(report.crates["app"].violations[0].effect, "io");
    }
}

#[test]
fn a_bound_method_effect_crosses_generic_callers_and_defaults() {
    let mut program = with_iface(
        "Z::z",
        vec![ret(call("__iface::Z::z", vec![var("t")], vec![param()]))],
    );
    let mut holder = structure("app", "S", &[], vec![("v", Type::I64)]);
    holder.defaults = vec![Some(call("f", vec![int(1)], Vec::new()))];
    program.structs.push(holder);
    let outer = |name: &str, body| {
        function(
            "app",
            name,
            vec![("t", Ownership::View, param())],
            Type::I64,
            body,
        )
    };
    program.functions.push(outer(
        "outer",
        vec![ret(call("f", vec![var("t")], Vec::new()))],
    ));
    program.functions.push(outer(
        "defaulted",
        vec![ret(field(literal("S", Vec::new()), "v"))],
    ));
    program.functions.push(outer(
        "provided",
        vec![ret(field(literal("S", vec![("v", int(1))]), "v"))],
    ));
    assert_eq!(reached(&program, "outer"), set(&["io"]));
    assert_eq!(reached(&program, "defaulted"), set(&["io"]));
    assert_eq!(reached(&program, "provided"), set(&[]));
}

#[test]
fn a_bound_method_effect_respects_the_owning_crates_seal() {
    let program = with_iface(
        "Z::z",
        vec![ret(call("__iface::Z::z", vec![var("t")], vec![param()]))],
    );
    let budgets = BTreeMap::from([("app".to_string(), BTreeSet::new())]);
    let sealed = BTreeMap::from([("lib".to_string(), set(&["io"]))]);
    assert!(audit_program_effects_sealed(&program, &budgets, &sealed).is_clean());
    assert!(!audit_program_effects(&program, &budgets).is_clean());
}

#[test]
fn a_template_caller_is_charged_through_instances_of_its_callee() {
    let mut program = library();
    let mut instance = function(
        "lib",
        "g__i64",
        vec![("t", Ownership::View, Type::I64)],
        Type::I64,
        vec![ret(int(1))],
    );
    instance.type_params = Vec::new();
    instance.mono_origin = Some("g".to_string());
    instance.effects = strings(&["io"]);
    program.functions.push(instance);
    let body = vec![ret(call("g", vec![var("t")], Vec::new()))];
    program.functions.push(function(
        "app",
        "f",
        vec![("t", Ownership::View, param())],
        Type::I64,
        body,
    ));
    assert_eq!(reached(&program, "f"), set(&["io"]));
}

fn nested_default(level: usize, depth: usize) -> Expr {
    let inner = || field(literal(&format!("S{}", level + 1), Vec::new()), "v");
    match (level == depth, level % 3) {
        (true, _) => call("clock.now_ns", Vec::new(), Vec::new()),
        (_, 0) => call("add", vec![inner(), inner()], Vec::new()),
        (_, 1) => expr(ExprKind::BinOp(
            BinOp::Add,
            Box::new(inner()),
            Box::new(call("noisy", vec![inner()], Vec::new())),
        )),
        _ => field(literal("Pair", vec![("a", inner()), ("b", inner())]), "a"),
    }
}

fn materialized(e: &Expr, depth: usize) -> Expr {
    let deep = |x: &Expr| Box::new(materialized(x, depth));
    expr(match &e.kind {
        ExprKind::StructLit { name, fields, .. } if fields.is_empty() => {
            let level: usize = name[1..].parse().expect("level");
            return literal(
                name,
                vec![("v", materialized(&nested_default(level, depth), depth))],
            );
        }
        ExprKind::StructLit {
            name,
            fields,
            type_args,
        } => ExprKind::StructLit {
            name: name.clone(),
            fields: fields.iter().map(|(f, x)| (f.clone(), *deep(x))).collect(),
            type_args: type_args.clone(),
        },
        ExprKind::Call {
            callee,
            args,
            type_args,
        } => ExprKind::Call {
            callee: callee.clone(),
            args: args.iter().map(|a| *deep(a)).collect(),
            type_args: type_args.clone(),
        },
        ExprKind::BinOp(op, l, r) => ExprKind::BinOp(*op, deep(l), deep(r)),
        ExprKind::FieldAccess(x, f) => ExprKind::FieldAccess(deep(x), f.clone()),
        other => other.clone(),
    })
}

fn defaults_program(depth: usize, body: Expr) -> Program {
    let mut structs = vec![structure(
        "app",
        "Pair",
        &[],
        vec![("a", Type::I64), ("b", Type::I64)],
    )];
    for level in 0..=depth {
        let mut s = structure("app", &format!("S{}", level), &[], vec![("v", Type::I64)]);
        s.defaults = vec![Some(nested_default(level, depth))];
        structs.push(s);
    }
    let mut noisy = function(
        "app",
        "noisy",
        vec![("x", Ownership::Copy, Type::I64)],
        Type::I64,
        vec![ret(var("x"))],
    );
    noisy.effects = strings(&["io"]);
    let pair = vec![
        ("a", Ownership::Copy, Type::I64),
        ("b", Ownership::Copy, Type::I64),
    ];
    let add = function("app", "add", pair, Type::I64, vec![ret(var("a"))]);
    Program {
        structs,
        functions: vec![
            noisy,
            add,
            function("app", "f", Vec::new(), Type::I64, vec![ret(body)]),
        ],
        ..Program::default()
    }
}

#[test]
fn nested_defaults_match_their_materialized_form() {
    for depth in 0..8 {
        let root = field(literal("S0", Vec::new()), "v");
        let written = materialized(&root, depth);
        let implicit = audit_program_effects(&defaults_program(depth, root), &BTreeMap::new());
        let explicit = audit_program_effects(&defaults_program(depth, written), &BTreeMap::new());
        assert_eq!(implicit, explicit, "depth {}", depth);
    }
}

#[test]
fn nested_defaults_cost_one_visit_per_definition() {
    let start = Instant::now();
    let program = defaults_program(400, field(literal("S0", Vec::new()), "v"));
    assert_eq!(reached(&program, "f"), set(&["clock", "io"]));
    assert!(start.elapsed() < Duration::from_secs(5));
}

fn bind(name: &str, value: Expr) -> Stmt {
    stmt(StmtKind::Let {
        name: name.to_string(),
        ownership: Ownership::Copy,
        ty: Type::Infer,
        refinement: None,
        value,
    })
}

fn assign(name: &str, value: Expr) -> Stmt {
    stmt(StmtKind::Assign {
        name: name.to_string(),
        value,
    })
}

fn run(callee: &str, args: Vec<Expr>) -> Stmt {
    stmt(StmtKind::Expr(call(callee, args, Vec::new())))
}

fn alloc() -> Expr {
    call("mem.alloc", vec![int(8)], Vec::new())
}

fn free(name: &str) -> Stmt {
    run("mem.free", vec![var(name), int(8)])
}

fn when(then_body: Vec<Stmt>, else_body: Vec<Stmt>) -> Stmt {
    stmt(StmtKind::If {
        cond: var("c"),
        then_body,
        else_body,
    })
}

fn repeat(body: Vec<Stmt>) -> Stmt {
    stmt(StmtKind::While {
        test_prefix: Vec::new(),
        cond: var("c"),
        invariants: Vec::new(),
        decreases: None,
        body,
    })
}

fn variant(name: &str) -> Option<Expr> {
    Some(expr(ExprKind::EnumVariant {
        enum_name: "Status".to_string(),
        variant: name.to_string(),
        payload: None,
        type_args: Vec::new(),
    }))
}

fn arm(pattern: Option<Expr>, body: Vec<Stmt>) -> MatchArm {
    MatchArm {
        origin: Default::default(),
        inout: false,
        pattern,
        binding: None,
        body,
    }
}

fn matching(arms: Vec<MatchArm>) -> Stmt {
    stmt(StmtKind::Match {
        scrutinee: var("s"),
        arms,
    })
}

fn let_matching(name: &str, arms: Vec<MatchArm>) -> Stmt {
    stmt(StmtKind::LetMatch {
        name: name.to_string(),
        ownership: Ownership::Copy,
        ty: Type::I64,
        refinement: None,
        scrutinee: var("s"),
        arms,
    })
}

fn direct_effects(body: Vec<Stmt>) -> BTreeSet<String> {
    let mut status = enumeration("app", "Status", &[], Type::I64);
    status.variants[0].name = "Ok".to_string();
    status.variants[1].name = "Err".to_string();
    let params = vec![
        ("c", Ownership::Copy, Type::Bool),
        ("s", Ownership::Copy, Type::I64),
        ("q", Ownership::Copy, Type::I64),
    ];
    let program = Program {
        enums: vec![status],
        functions: vec![function("app", "f", params, Type::I64, body)],
        ..Program::default()
    };
    audit_program_effects(&program, &BTreeMap::new()).fn_direct_effects["app::f"].clone()
}

fn assert_owned(label: &str, body: Vec<Stmt>) {
    let effects = direct_effects(body);
    assert!(
        effects.contains("mem") && !effects.contains("raw_mem"),
        "{label}: {effects:?}"
    );
}

fn assert_raw(label: &str, body: Vec<Stmt>) {
    let effects = direct_effects(body);
    assert!(effects.contains("raw_mem"), "{label}: {effects:?}");
}

#[test]
fn resize_is_a_raw_memory_operation_even_for_a_tracked_allocation() {
    let resize = call("mem.realloc", vec![var("p"), int(8), int(16)], Vec::new());
    assert_eq!(
        direct_effects(vec![bind("p", alloc()), bind("q", resize)]),
        set(&["mem", "raw_mem"])
    );
}

#[test]
fn error_branch_that_frees_and_returns_keeps_the_buffer_tracked() {
    let chunk = call("slice.from_buf", vec![var("p"), int(0), int(8)], Vec::new());
    assert_owned(
        "stream_read",
        vec![
            bind("p", alloc()),
            bind("chunk", chunk),
            bind(
                "got",
                call("net.recv", vec![var("s"), var("chunk")], Vec::new()),
            ),
            when(vec![free("p"), ret(var("got"))], Vec::new()),
            when(vec![run("consume", vec![var("chunk")])], Vec::new()),
            free("p"),
            ret(var("got")),
        ],
    );
    assert_owned(
        "else exits",
        vec![
            bind("p", alloc()),
            when(Vec::new(), vec![free("p"), ret(int(1))]),
            free("p"),
        ],
    );
}

#[test]
fn diverging_and_nested_exits_leave_the_merge() {
    for callee in ["rt.trap", "os.exit"] {
        assert_owned(
            callee,
            vec![
                bind("p", alloc()),
                when(vec![free("p"), run(callee, Vec::new())], Vec::new()),
                free("p"),
            ],
        );
    }
    let nested = when(vec![ret(int(1))], vec![run("rt.trap", Vec::new())]);
    assert_owned(
        "nested if",
        vec![
            bind("p", alloc()),
            when(vec![free("p"), nested], Vec::new()),
            free("p"),
        ],
    );
    let both = matching(vec![
        arm(variant("Ok"), vec![ret(int(1))]),
        arm(variant("Err"), vec![ret(int(2))]),
    ]);
    assert_owned(
        "nested match",
        vec![
            bind("p", alloc()),
            when(vec![free("p"), both], Vec::new()),
            free("p"),
        ],
    );
    let value = stmt(StmtKind::Expr(expr(ExprKind::IfExpr {
        cond: Box::new(var("c")),
        then_body: vec![ret(int(1))],
        else_body: vec![run("rt.trap", Vec::new())],
    })));
    assert_owned(
        "tail if value",
        vec![
            bind("p", alloc()),
            when(vec![free("p"), value], Vec::new()),
            free("p"),
        ],
    );
}

#[test]
fn returning_match_arms_leave_the_merge() {
    let failing = || arm(variant("Err"), vec![free("p"), ret(int(1))]);
    assert_owned(
        "match",
        vec![
            bind("p", alloc()),
            matching(vec![arm(variant("Ok"), Vec::new()), failing()]),
            free("p"),
        ],
    );
    let value = arm(variant("Ok"), vec![stmt(StmtKind::Expr(int(2)))]);
    assert_owned(
        "let match",
        vec![
            bind("p", alloc()),
            let_matching("n", vec![value, failing()]),
            free("p"),
        ],
    );
}

#[test]
fn freeing_on_a_path_that_falls_through_still_requires_raw_mem() {
    assert_raw(
        "if",
        vec![
            bind("p", alloc()),
            when(vec![free("p")], Vec::new()),
            free("p"),
        ],
    );
    assert_raw(
        "conditional return",
        vec![
            bind("p", alloc()),
            when(
                vec![free("p"), when(vec![ret(int(1))], Vec::new())],
                Vec::new(),
            ),
            free("p"),
        ],
    );
    let arms = vec![
        arm(variant("Ok"), vec![free("p")]),
        arm(variant("Err"), vec![ret(int(1))]),
    ];
    assert_raw("match", vec![bind("p", alloc()), matching(arms), free("p")]);
    assert_raw(
        "double free",
        vec![bind("p", alloc()), free("p"), free("p")],
    );
    assert_raw(
        "use after free",
        vec![
            bind("p", alloc()),
            free("p"),
            run("mem.load_u8", vec![var("p")]),
        ],
    );
}

#[test]
fn freeing_a_pointer_that_is_not_a_direct_allocation_requires_raw_mem() {
    let exit = || when(vec![ret(int(1))], Vec::new());
    assert_raw("parameter", vec![exit(), free("q")]);
    assert_raw(
        "alias",
        vec![
            bind("p", alloc()),
            bind("alias", var("p")),
            exit(),
            free("alias"),
        ],
    );
    assert_raw(
        "reassigned",
        vec![bind("p", alloc()), assign("p", var("q")), exit(), free("p")],
    );
    assert_raw(
        "branch local",
        vec![
            when(vec![bind("q", alloc()), free("q")], vec![ret(int(1))]),
            free("q"),
        ],
    );
}

#[test]
fn a_match_that_can_fall_through_keeps_the_state_before_it() {
    let partial = vec![arm(variant("Ok"), vec![assign("q", alloc())])];
    assert_raw("partial", vec![matching(partial), free("q")]);
    let returning = vec![arm(variant("Ok"), vec![ret(int(1))])];
    assert_owned(
        "partial exit",
        vec![bind("p", alloc()), matching(returning), free("p")],
    );
    let total = vec![
        arm(variant("Ok"), vec![assign("q", alloc())]),
        arm(None, vec![ret(int(1))]),
    ];
    assert_owned("wildcard", vec![matching(total), free("q")]);
}

#[test]
fn loop_exits_are_still_observed_after_the_loop() {
    let again = when(vec![free("p"), stmt(StmtKind::Continue)], Vec::new());
    assert_raw(
        "continue",
        vec![bind("p", alloc()), repeat(vec![again]), free("p")],
    );
    let leave = when(vec![free("p"), stmt(StmtKind::Break)], Vec::new());
    assert_raw(
        "break",
        vec![bind("p", alloc()), repeat(vec![leave]), free("p")],
    );
    let fail = when(vec![free("p"), ret(int(1))], Vec::new());
    assert_owned(
        "return",
        vec![bind("p", alloc()), repeat(vec![fail]), free("p")],
    );
    assert_raw(
        "body always returns",
        vec![repeat(vec![assign("q", alloc()), ret(int(1))]), free("q")],
    );
    assert_raw(
        "body local",
        vec![repeat(vec![bind("q", alloc()), free("q")]), free("q")],
    );
    let view = call("slice.from_str", vec![var("s")], Vec::new());
    let write = stmt(StmtKind::IndexAssign {
        fields: Vec::new(),
        array: "q".to_string(),
        index: int(0),
        value: int(1),
    });
    let escape = when(vec![assign("q", view), stmt(StmtKind::Break)], Vec::new());
    assert!(direct_effects(vec![repeat(vec![escape]), write]).contains("mem"));
}

#[test]
fn shadowing_a_freed_buffer_in_a_branch_still_requires_raw_mem() {
    assert_raw(
        "if free then shadow",
        vec![
            bind("p", alloc()),
            when(vec![free("p"), bind("p", alloc())], Vec::new()),
            free("p"),
        ],
    );
    let arms = vec![
        arm(variant("Ok"), vec![free("p"), bind("p", alloc())]),
        arm(variant("Err"), Vec::new()),
    ];
    assert_raw(
        "match free then shadow",
        vec![bind("p", alloc()), matching(arms), free("p")],
    );
    let lm_arms = vec![
        arm(
            variant("Ok"),
            vec![free("p"), bind("p", alloc()), stmt(StmtKind::Expr(int(1)))],
        ),
        arm(variant("Err"), vec![stmt(StmtKind::Expr(int(2)))]),
    ];
    assert_raw(
        "let_match free then shadow",
        vec![bind("p", alloc()), let_matching("n", lm_arms), free("p")],
    );
    assert_owned(
        "harmless shadow without freeing outer",
        vec![
            bind("p", alloc()),
            when(vec![bind("p", alloc()), free("p")], Vec::new()),
            free("p"),
        ],
    );
}

#[test]
fn loop_prefix_contributes_effects_before_the_condition() {
    let body = vec![stmt(StmtKind::While {
        test_prefix: vec![bind("p", alloc())],
        cond: var("c"),
        invariants: Vec::new(),
        decreases: None,
        body: Vec::new(),
    })];
    assert_eq!(direct_effects(body), set(&["mem"]));
}

fn callback_bound(apply: &mut FnDecl, effects: &[&str]) {
    apply.type_bounds.push((
        "T".into(),
        vec![Bound::Callable(CallableBound {
            kind: CallableKind::Fn,
            inputs: vec![CallableParam {
                ty: Type::I64,
                ownership: Ownership::Copy,
                refinement: None,
            }],
            result: CallableResult {
                ty: Type::I64,
                refinement: None,
            },
            allowed_effects: strings(effects),
            span: at(),
        })],
    ));
}

#[test]
fn callback_has_no_back_edge_to_its_caller_but_self_recursion_keeps_its_edge() {
    let mut ap = function(
        "app",
        "ap",
        vec![
            ("f", Ownership::Copy, param()),
            ("x", Ownership::Copy, Type::I64),
        ],
        Type::I64,
        vec![ret(call("f", vec![var("x")], vec![]))],
    );
    callback_bound(&mut ap, &[]);
    let increment = expr(ExprKind::Closure(Box::new(ClosureExpr {
        lexical_path: vec![0],
        move_kw: false,
        params: vec![ClosureParam {
            name: "v".into(),
            ty: Some(Type::I64),
            ownership: Ownership::Copy,
            refinement: None,
            origin: at(),
        }],
        result_hint: None,
        body: ClosureBody::Expr(call("wrapping_add", vec![var("v"), int(1)], vec![])),
        origin: at(),
    })));
    let mut f = function(
        "app",
        "f",
        vec![("n", Ownership::Copy, Type::I64)],
        Type::I64,
        vec![ret(call("ap", vec![increment, var("n")], vec![]))],
    );
    f.type_params.clear();
    f.effects = strings(&["fs"]);
    let mut program = Program {
        functions: vec![ap, f],
        ..Program::default()
    };
    let edges = |program: &Program| {
        let (items, _) = items::build(program);
        items
            .functions()
            .filter_map(|(f, _)| match &f.body[0].kind {
                StmtKind::Return(Expr {
                    kind: ExprKind::Call { callee, .. },
                    ..
                }) => Some((f.name.clone(), callee.clone())),
                _ => None,
            })
            .collect::<Vec<_>>()
    };
    assert_eq!(edges(&program), [("f".to_owned(), "ap".to_owned())]);
    assert!(reached(&program, "ap").is_empty());
    assert_eq!(reached(&program, "f"), set(&["fs"]));
    program.functions[1].body = vec![ret(call("f", vec![var("n")], vec![]))];
    assert_eq!(edges(&program), [("f".to_owned(), "f".to_owned())]);
}

#[test]
fn local_callback_alias_shadows_only_inside_its_block() {
    let mut ap = function(
        "app",
        "ap",
        vec![("cb", Ownership::Copy, param())],
        Type::I64,
        vec![
            stmt(StmtKind::If {
                cond: expr(ExprKind::Bool(true)),
                then_body: vec![bind("f", var("cb")), ret(call("f", vec![int(0)], vec![]))],
                else_body: vec![],
            }),
            ret(int(0)),
        ],
    );
    callback_bound(&mut ap, &["io"]);
    let mut f = function(
        "app",
        "f",
        vec![("x", Ownership::Copy, Type::I64)],
        Type::I64,
        vec![ret(var("x"))],
    );
    f.effects = strings(&["fs"]);
    let mut program = Program {
        functions: vec![ap, f],
        ..Program::default()
    };
    assert_eq!(reached(&program, "ap"), set(&["io"]));
    program.functions[0].body[1] = ret(call("f", vec![int(0)], vec![]));
    assert_eq!(reached(&program, "ap"), set(&["io", "fs"]));
}

#[test]
fn callback_invocation_charges_the_bound_and_arguments_instead_of_a_shadowed_global() {
    let mut apply = function(
        "app",
        "apply",
        vec![("f", Ownership::Copy, param())],
        Type::I64,
        vec![ret(call(
            "f",
            vec![call("clock.now_ns", vec![], vec![])],
            vec![],
        ))],
    );
    callback_bound(&mut apply, &["io"]);
    let mut shadowed = function("app", "f", vec![], Type::I64, vec![ret(int(0))]);
    shadowed.effects.push("fs".into());
    let program = Program {
        functions: vec![apply, shadowed],
        ..Program::default()
    };
    let (items, _) = items::build(&program);
    let (_, effects) = items.effects(&BTreeMap::new(), "");
    assert_eq!(
        effects["app::apply"]
            .keys()
            .map(|s| s.effect.clone())
            .collect::<BTreeSet<_>>(),
        set(&["io", "clock"])
    );
}

#[test]
fn inferred_tuple_drop_charges_each_actual_field_effect() {
    let mut program = library();
    let tuple = "__word_tuple2";
    program.structs.push(structure(
        "app",
        tuple,
        &["T0", "T1"],
        vec![
            ("0", Type::TypeParam("T0".into())),
            ("1", Type::TypeParam("T1".into())),
        ],
    ));
    let pair = literal(tuple, vec![("0", var("x")), ("1", int(3))]);
    let binding = bind("pair", pair);
    program.functions.push(function(
        "app",
        "f",
        vec![("x", Ownership::Own, named("Loud"))],
        Type::I64,
        vec![binding, ret(int(1))],
    ));
    assert_eq!(reached(&program, "f"), set(&["io"]));
}

#[test]
fn proof_calls_and_bodies_have_no_runtime_capabilities() {
    let read = || call("clock.now_ns", vec![], vec![]);
    let mut lemma = function(
        "app",
        "witness",
        vec![("value", Ownership::Copy, Type::I64)],
        Type::Unit,
        vec![stmt(StmtKind::Expr(read()))],
    );
    lemma.is_lemma = true;
    let mut ghost = function("app", "sample_value", vec![], Type::I64, vec![ret(read())]);
    ghost.is_ghost = true;
    let body = vec![
        stmt(StmtKind::GhostLet {
            update: false,
            name: "sample".into(),
            ty: Type::I64,
            value: read(),
        }),
        stmt(StmtKind::Expr(call(
            "assert",
            vec![expr(ExprKind::BinOp(
                BinOp::Eq,
                Box::new(read()),
                Box::new(int(0)),
            ))],
            vec![],
        ))),
        stmt(StmtKind::GhostLet {
            update: true,
            name: "sample".into(),
            ty: Type::Infer,
            value: call("sample_value", vec![], vec![]),
        }),
        stmt(StmtKind::Expr(call("witness", vec![read()], vec![]))),
    ];
    let program = Program {
        functions: vec![
            lemma,
            ghost,
            function("app", "f", vec![], Type::Unit, body),
            function(
                "lib",
                "witness",
                vec![],
                Type::Unit,
                vec![stmt(StmtKind::Expr(read()))],
            ),
            function(
                "lib",
                "f",
                vec![],
                Type::Unit,
                vec![stmt(StmtKind::Expr(call("witness", vec![], vec![])))],
            ),
        ],
        ..Program::default()
    };
    let (items, _) = crate::items::build(&program);
    let (direct, effects) = items.effects(&BTreeMap::new(), "");
    for key in ["app::f", "app::witness", "app::sample_value"] {
        assert!(direct[key].is_empty());
        assert!(effects[key].is_empty());
    }
    assert!(effects["lib::f"].keys().any(|s| s.effect == "clock"));
}

fn pal_program(callees: &[&str]) -> Program {
    let mut entry = function(
        "app",
        pal::ENTRY,
        vec![(
            "page",
            Ownership::Inout,
            Type::Array(Box::new(Type::I64), 8192),
        )],
        Type::I64,
        vec![ret(call("forward", vec![], vec![]))],
    );
    entry.is_extern_c = true;
    entry.type_params.clear();
    entry.effects = strings(&["clock", "fs", "os", "net"]);
    let mut forward = function(
        "app",
        "forward",
        vec![],
        Type::I64,
        callees
            .iter()
            .map(|name| stmt(StmtKind::Expr(call(name, vec![], vec![]))))
            .chain([ret(int(0))])
            .collect(),
    );
    forward.type_params.clear();
    let mut program = Program {
        functions: vec![entry, forward],
        ..Program::default()
    };
    for (name, effect) in [
        ("pal_open_read", "fs"),
        ("pal_open_write", "fs"),
        ("pal_read", "fs"),
        ("pal_write", "fs"),
        ("pal_close_file", "fs"),
        ("pal_arm", "clock"),
        ("pal_cancel", "clock"),
        ("pal_connect", "net"),
        ("pal_receive", "net"),
        ("pal_send", "net"),
        ("pal_close_net", "net"),
        ("pal_set_title", "os"),
        ("pal_clipboard_read", "os"),
        ("pal_clipboard_write", "os"),
    ] {
        let mut f = function(
            "word-pal",
            &format!("word_pal__{name}"),
            vec![],
            Type::I64,
            vec![ret(int(0))],
        );
        f.type_params.clear();
        f.effects.push(effect.into());
        program.functions.push(f);
    }
    program
}

#[test]
fn pal_grants_follow_reachable_definitions_and_package_policy() {
    let mut program = pal_program(&[
        "word_pal__pal_read",
        "word_pal__pal_arm",
        "word_pal__pal_close_file",
    ]);
    let mut policy = CrateCapPolicy::default();
    let unregistered = audit_program_effects_with_policy(&program, &policy);
    assert!(!unregistered.pal["app"].services.contains("timer"));
    policy.pal_constructors = pal::constructors(&program);
    assert_eq!(policy.pal_constructors.len(), 14);
    let report = audit_program_effects_with_policy(&program, &policy);
    assert!(report.is_clean());
    let entry = &report.pal["app"];
    assert!(entry.services.contains("read"));
    assert!(entry.services.contains("timer"));
    assert!(!entry.services.contains("write"));
    assert!(!entry.services.contains("net"));
    assert!(entry.system_calls.is_empty());
    assert!(entry.extern_calls.is_empty());
    policy.crate_budgets.insert("app".into(), set(&["clock"]));
    let denied = audit_program_effects_with_policy(&program, &policy);
    assert!(!denied.is_clean());
    assert!(!denied.pal["app"].services.contains("read"));
    program
        .functions
        .iter_mut()
        .find(|f| f.name == "word_pal__pal_arm")
        .unwrap()
        .effects
        .clear();
    policy.crate_budgets.clear();
    let missing = audit_program_effects_with_policy(&program, &policy);
    assert!(!missing.is_clean());
    assert!(missing.fn_transitive_effects["app::forward"].contains("clock"));
}

#[test]
fn pal_audit_keeps_actual_system_and_foreign_calls_separate_from_semantic_effects() {
    let mut p = pal_program(&["clock.now_ns", "fs.open", "net.recv", "os.syscall6", "host"]);
    p.extern_fns.push(ExternFnDecl {
        is_pub: true,
        crate_name: "shim".into(),
        name: "host".into(),
        params: vec![],
        ret_ty: Type::I64,
        requires: Vec::new(),
        ensures: Vec::new(),
        effects: vec![],
        span: at(),
    });
    let mut policy = CrateCapPolicy::default();
    policy.sealed.insert("shim".into(), set(&["ffi"]));
    let report = audit_program_effects_with_policy(&p, &policy);
    let entry = &report.pal["app"];
    assert!(!report.is_clean());
    assert_eq!(
        entry.system_calls,
        set(&["clock.now_ns", "fs.open", "net.recv", "os.syscall6"])
    );
    assert_eq!(entry.extern_calls, set(&["shim::host"]));
    assert!(entry.services.is_empty());
    assert!(!entry.effects.contains("ffi"));
}

#[test]
fn pal_grants_fail_closed_on_missing_entry_effect_and_foreign_exports() {
    let mut program = pal_program(&["word_pal__pal_arm"]);
    let mut policy = CrateCapPolicy::for_crate("app", set(&["clock"]));
    policy.pal_constructors = pal::constructors(&program);
    program.functions[0].effects.clear();
    let missing = audit_program_effects_with_policy(&program, &policy);
    assert!(!missing.is_clean());
    assert!(missing.pal["app"].services.is_empty());
    program.functions[0].effects = strings(&["clock"]);
    let clean = audit_program_effects_with_policy(&program, &policy);
    assert!(clean.is_clean());
    assert!(clean.pal["app"].services.contains("timer"));
    policy.allowed_effects = Some(BTreeSet::new());
    let denied = audit_program_effects_with_policy(&program, &policy);
    assert!(!denied.is_clean());
    assert!(denied.pal["app"].services.is_empty());
    policy.allowed_effects = None;
    program.functions[1].is_extern_c = true;
    let external = audit_program_effects_with_policy(&program, &policy);
    assert!(!external.is_clean());
    assert_eq!(external.pal["app"].extern_calls, set(&["app::forward"]));
}
