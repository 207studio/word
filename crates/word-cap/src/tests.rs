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
    expr(ExprKind::Call { callee: callee.to_string(), args, type_args })
}

fn literal(name: &str, fields: Vec<(&str, Expr)>) -> Expr {
    let fields = fields.into_iter().map(|(f, e)| (f.to_string(), e)).collect();
    expr(ExprKind::StructLit { name: name.to_string(), fields, type_args: Vec::new() })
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
    Type::Generic { name: name.to_string(), args }
}

fn strings(items: &[&str]) -> Vec<String> {
    items.iter().map(|s| s.to_string()).collect()
}

fn set(items: &[&str]) -> BTreeSet<String> {
    items.iter().map(|s| s.to_string()).collect()
}

fn structure(owner: &str, name: &str, params: &[&str], fields: Vec<(&str, Type)>) -> StructDecl {
    StructDecl {
        is_pub: true,
        crate_name: owner.to_string(),
        name: name.to_string(),
        defaults: fields.iter().map(|_| None).collect(),
        fields: fields.into_iter().map(|(f, t)| (f.to_string(), t)).collect(),
        is_opaque: false,
        models: Vec::new(),
        invariants: Vec::new(),
        type_params: strings(params),
        mono_origin: None,
        span: at(),
    }
}

fn enumeration(owner: &str, name: &str, params: &[&str], payload: Type) -> EnumDecl {
    let variant = |name: &str, discriminant, payload| EnumVariantDecl { name: name.to_string(), discriminant, payload };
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

fn drop_of(owner: &str, name: &str, params: &[&str], effects: &[&str], body: Vec<Stmt>) -> DropDecl {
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

fn function(owner: &str, name: &str, params: Vec<(&str, Ownership, Type)>, ret_ty: Type, body: Vec<Stmt>) -> FnDecl {
    FnDecl {
        is_pub: true,
        crate_name: owner.to_string(),
        name: name.to_string(),
        params: params
            .into_iter()
            .map(|(n, ownership, ty)| Param { name: n.to_string(), ownership, ty, refinement: None, span: at() })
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
        is_extern_c: false,
        span: at(),
    }
}

fn consumer(ty: Type) -> FnDecl {
    function("app", "f", vec![("h", Ownership::Own, ty)], Type::I64, vec![ret(int(1))])
}

fn library() -> Program {
    let take = call("mem.take", vec![field(var("self"), "p"), int(0)], vec![param()]);
    let keep = stmt(StmtKind::Let {
        name: "v".to_string(),
        ownership: Ownership::Copy,
        ty: Type::Infer,
        refinement: None,
        value: take,
    });
    let size = call("mem.size_of", Vec::new(), vec![param()]);
    let free = stmt(StmtKind::Expr(call("mem.free", vec![field(var("self"), "p"), size], Vec::new())));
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
fn generic_struct_field_contributes_its_drop() {
    let holder = structure("app", "H", &["T"], vec![("g", of("G", vec![param()]))]);
    assert_eq!(reached_by_dropping(vec![holder], of("H", vec![param()])), set(&["io"]));
}

#[test]
fn generic_enum_payload_contributes_its_drop() {
    let mut program = library();
    program.enums.push(enumeration("app", "O", &["T"], of("G", vec![param()])));
    program.functions.push(consumer(of("O", vec![param()])));
    assert_eq!(reached(&program, "f"), set(&["io"]));
}

#[test]
fn array_fields_of_generics_contribute_their_drop() {
    let cells = Type::Array(Box::new(of("G", vec![param()])), 2);
    let holder = structure("app", "H", &["T"], vec![("g", cells)]);
    assert_eq!(reached_by_dropping(vec![holder], of("H", vec![param()])), set(&["io"]));
}

#[test]
fn type_arguments_dropped_by_a_container_are_charged() {
    let loud = || named("Loud");
    assert_eq!(reached_by_dropping(Vec::new(), of("Own", vec![loud()])), set(&["io"]));
    assert_eq!(reached_by_dropping(Vec::new(), of("Cell", vec![loud()])), set(&["io", "mem", "raw_mem"]));
    let nested = of("Cell", vec![of("Own", vec![loud()])]);
    assert_eq!(reached_by_dropping(Vec::new(), nested), set(&["io", "mem", "raw_mem"]));
    let holder = structure("app", "W", &["T"], vec![("c", of("Cell", vec![loud()])), ("t", param())]);
    assert_eq!(reached_by_dropping(vec![holder], of("W", vec![param()])), set(&["io", "mem", "raw_mem"]));
}

#[test]
fn type_arguments_that_are_never_dropped_are_free() {
    let loud = || named("Loud");
    assert_eq!(reached_by_dropping(Vec::new(), of("Tag", vec![loud()])), set(&[]));
    assert_eq!(reached_by_dropping(Vec::new(), of("Raw", vec![loud()])), set(&["mem", "raw_mem"]));
}

#[test]
fn an_instance_that_is_moved_out_is_not_charged_for_a_dropped_sibling() {
    let mut program = library();
    let params = |swap: bool| {
        let (a, b) = if swap { ("k", "h") } else { ("h", "k") };
        vec![(a, Ownership::Own, of("Cell", vec![named("Loud")])), (b, Ownership::Own, of("Cell", vec![Type::I64]))]
    };
    let loud = of("Cell", vec![named("Loud")]);
    program.functions.push(function("app", "keeps", params(false), loud, vec![ret(var("h"))]));
    let quiet = of("Cell", vec![Type::I64]);
    program.functions.push(function("app", "loses", params(true), quiet, vec![ret(var("h"))]));
    assert_eq!(reached(&program, "keeps"), set(&["mem", "raw_mem"]));
    assert_eq!(reached(&program, "loses"), set(&["io", "mem", "raw_mem"]));
}

#[test]
fn shared_and_recursive_generic_types_are_walked_once() {
    let levels = 200;
    let mut extra: Vec<StructDecl> = (0..levels)
        .map(|i| {
            let next = || of(&format!("D{}", i + 1), vec![param()]);
            structure("app", &format!("D{}", i), &["T"], vec![("a", next()), ("b", next()), ("c", next())])
        })
        .collect();
    extra.push(structure("app", &format!("D{}", levels), &["T"], vec![("g", of("G", vec![param()]))]));
    let start = Instant::now();
    assert_eq!(reached_by_dropping(extra, of("D0", vec![param()])), set(&["io"]));
    let wrapped = of("R", vec![of("Own", vec![param()])]);
    let looped = structure("app", "R", &["T"], vec![("next", wrapped), ("g", of("G", vec![param()]))]);
    assert_eq!(reached_by_dropping(vec![looped], of("R", vec![param()])), set(&["io"]));
    assert!(start.elapsed() < Duration::from_secs(5));
}

#[test]
fn long_generic_chains_propagate_in_one_visit_per_definition() {
    let levels = 1500;
    let name = |i: usize| format!("C{:05}", i);
    let mut extra: Vec<StructDecl> = (0..levels)
        .map(|i| structure("app", &name(i), &["T"], vec![("a", of(&name(i + 1), vec![param()]))]))
        .collect();
    extra.push(structure("app", &name(levels), &["T"], vec![("g", of("G", vec![param()]))]));
    let mut program = library();
    program.structs.extend(extra);
    program.functions.push(consumer(of(&name(0), vec![param()])));
    let (items, _) = crate::items::build(&program);
    let start = Instant::now();
    let (_, effects) = compute_transitive_effects(&items.shadow, &BTreeMap::new(), "", &items.generics);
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
    program.functions.push(function("app", "f", vec![("t", Ownership::View, param())], Type::I64, body));
    program
}

#[test]
fn a_bound_method_call_contributes_the_declared_effects() {
    let bound = || call("__iface::Z::z", vec![var("t")], vec![param()]);
    let looped = stmt(StmtKind::While {
        cond: expr(ExprKind::BinOp(BinOp::Lt, Box::new(int(0)), Box::new(bound()))),
        invariants: Vec::new(),
        decreases: None,
        body: vec![stmt(StmtKind::Break)],
    });
    let argument = call("wrapping_add", vec![int(1), bound()], Vec::new());
    for body in [vec![ret(bound())], vec![looped, ret(int(0))], vec![ret(argument)]] {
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
    let mut program = with_iface("Z::z", vec![ret(call("__iface::Z::z", vec![var("t")], vec![param()]))]);
    let mut holder = structure("app", "S", &[], vec![("v", Type::I64)]);
    holder.defaults = vec![Some(call("f", vec![int(1)], Vec::new()))];
    program.structs.push(holder);
    let outer = |name: &str, body| function("app", name, vec![("t", Ownership::View, param())], Type::I64, body);
    program.functions.push(outer("outer", vec![ret(call("f", vec![var("t")], Vec::new()))]));
    program.functions.push(outer("defaulted", vec![ret(field(literal("S", Vec::new()), "v"))]));
    program.functions.push(outer("provided", vec![ret(field(literal("S", vec![("v", int(1))]), "v"))]));
    assert_eq!(reached(&program, "outer"), set(&["io"]));
    assert_eq!(reached(&program, "defaulted"), set(&["io"]));
    assert_eq!(reached(&program, "provided"), set(&[]));
}

#[test]
fn a_bound_method_effect_respects_the_owning_crates_seal() {
    let program = with_iface("Z::z", vec![ret(call("__iface::Z::z", vec![var("t")], vec![param()]))]);
    let budgets = BTreeMap::from([("app".to_string(), BTreeSet::new())]);
    let sealed = BTreeMap::from([("lib".to_string(), set(&["io"]))]);
    assert!(audit_program_effects_sealed(&program, &budgets, &sealed).is_clean());
    assert!(!audit_program_effects(&program, &budgets).is_clean());
}

#[test]
fn a_template_caller_is_charged_through_instances_of_its_callee() {
    let mut program = library();
    let mut instance = function("lib", "g__i64", vec![("t", Ownership::View, Type::I64)], Type::I64, vec![ret(int(1))]);
    instance.type_params = Vec::new();
    instance.mono_origin = Some("g".to_string());
    instance.effects = strings(&["io"]);
    program.functions.push(instance);
    let body = vec![ret(call("g", vec![var("t")], Vec::new()))];
    program.functions.push(function("app", "f", vec![("t", Ownership::View, param())], Type::I64, body));
    assert_eq!(reached(&program, "f"), set(&["io"]));
}

fn nested_default(level: usize, depth: usize) -> Expr {
    let inner = || field(literal(&format!("S{}", level + 1), Vec::new()), "v");
    match (level == depth, level % 3) {
        (true, _) => call("clock.now_ns", Vec::new(), Vec::new()),
        (_, 0) => call("add", vec![inner(), inner()], Vec::new()),
        (_, 1) => expr(ExprKind::BinOp(BinOp::Add, Box::new(inner()), Box::new(call("noisy", vec![inner()], Vec::new())))),
        _ => field(literal("Pair", vec![("a", inner()), ("b", inner())]), "a"),
    }
}

fn materialized(e: &Expr, depth: usize) -> Expr {
    let deep = |x: &Expr| Box::new(materialized(x, depth));
    expr(match &e.kind {
        ExprKind::StructLit { name, fields, .. } if fields.is_empty() => {
            let level: usize = name[1..].parse().expect("level");
            return literal(name, vec![("v", materialized(&nested_default(level, depth), depth))]);
        }
        ExprKind::StructLit { name, fields, type_args } => ExprKind::StructLit {
            name: name.clone(),
            fields: fields.iter().map(|(f, x)| (f.clone(), *deep(x))).collect(),
            type_args: type_args.clone(),
        },
        ExprKind::Call { callee, args, type_args } => ExprKind::Call {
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
    let mut structs = vec![structure("app", "Pair", &[], vec![("a", Type::I64), ("b", Type::I64)])];
    for level in 0..=depth {
        let mut s = structure("app", &format!("S{}", level), &[], vec![("v", Type::I64)]);
        s.defaults = vec![Some(nested_default(level, depth))];
        structs.push(s);
    }
    let mut noisy = function("app", "noisy", vec![("x", Ownership::Copy, Type::I64)], Type::I64, vec![ret(var("x"))]);
    noisy.effects = strings(&["io"]);
    let pair = vec![("a", Ownership::Copy, Type::I64), ("b", Ownership::Copy, Type::I64)];
    let add = function("app", "add", pair, Type::I64, vec![ret(var("a"))]);
    Program { structs, functions: vec![noisy, add, function("app", "f", Vec::new(), Type::I64, vec![ret(body)])], ..Program::default() }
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
