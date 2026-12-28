use word_ast::{CallableKind, ExprKind, Program, StmtKind, Type};
use word_hir::{plan_closures, CaptureMode, LocalId};
use word_parse::{lexer::tokenize, parser::Parser};

fn parse(source: &str) -> Program {
    Parser::new(tokenize(source).unwrap())
        .parse_program()
        .unwrap()
}

#[test]
fn ordinary_programs_do_not_need_closure_inference() {
    let p = parse("fn id<T>(x: T) -> T { ret x } fn main() -> i64 { ret id(1) }");
    let plans = plan_closures(&p).unwrap();
    assert!(plans.closures.is_empty() && plans.applies.is_empty() && plans.locals.is_empty());
}

#[test]
fn callable_inference_uses_later_arguments_and_context() {
    let p = parse(
        r#"
        fn apply<T, F: Fn(T) -> T>(f: F, v: T) -> T { ret f(v) }
        fn pick<T, F: Fn(T) -> T>(f: F) -> T { ret pick(f) }
        fn main(x: i32) -> bool {
            let y = apply(|v| v, x);
            let check = || y;
            ret pick(|v| v)
        }
    "#,
    );
    let plans = plan_closures(&p).unwrap();
    let signatures: Vec<_> = plans.closures.values().map(|p| &p.signature).collect();
    assert_eq!(signatures[0].inputs[0].ty, Type::I32);
    assert_eq!(signatures[1].result.ty, Type::I32);
    assert_eq!(signatures[2].inputs[0].ty, Type::Bool);
    assert_eq!(signatures[2].result.ty, Type::Bool);
}

#[test]
fn local_inference_does_not_depend_on_later_calls() {
    for calls in ["f(1); f(true);", "f(true); f(1);"] {
        let p = parse(&format!(
            "fn main() -> i64 {{\nlet f = |x| x; {calls} ret 0 }}"
        ));
        let err = plan_closures(&p).unwrap_err();
        assert!(
            err.contains("E_CLOSURE_INFER") && err.contains("2:10"),
            "{err}"
        );
    }
    let p = parse("fn main() -> i64 { let f = || unknown(); ret f() }");
    assert!(plan_closures(&p).unwrap_err().contains("E_CLOSURE_INFER"));
}

#[test]
fn lexical_chains_preserve_projection_order_and_exclude_globals() {
    let p = parse(
        r#"
        const C: i64 = 7;
        struct Pair { z: i64, a: i64 }
        fn id(x: i64) -> i64 {ret x}
        fn main(y: i64, p: Pair, x: i64) -> i64 {
            let outer = |x: i64| {
                let inner = || id(p.a & x & p.z & C & y & p.a);
                ret inner()
            };
            ret outer(1)
        }
    "#,
    );
    let plans = plan_closures(&p).unwrap();
    let projected: Vec<_> = plans
        .closures
        .values()
        .map(|p| {
            p.captures
                .iter()
                .map(|c| (c.name.as_str(), c.fields.join(".")))
                .collect::<Vec<_>>()
        })
        .collect();
    let mut expected = vec![("y", String::new()), ("p", "z".into()), ("p", "a".into())];
    assert_eq!(projected[0], expected);
    expected.push(("x", String::new()));
    assert_eq!(projected[1], expected);
    assert_eq!(plans.applies.len(), 2);
    assert_eq!(plans.applies[0].key.lexical_path, vec![0, 0]);
    assert_eq!(plans.applies[1].key.lexical_path, vec![0]);
    assert!(plans
        .closures
        .values()
        .flat_map(|p| &p.captures)
        .all(|c| c.ty == Type::I64));
}

#[test]
fn locals_and_origins_are_owner_scoped() {
    let mut p = parse("fn x() -> bool {ret true} fn a() -> i64 { let x = || 1; ret x() } fn b() -> bool { let x = || false; ret x() }");
    p.functions[1].crate_name = "dep".into();
    let plans = plan_closures(&p).unwrap();
    for f in &p.functions[1..] {
        let owner = word_hir::canonical_key(&f.crate_name, &f.name);
        let plan = &plans.closures[&plans.locals[&(owner, LocalId(0))]];
        let StmtKind::Let { value, .. } = &f.body[0].kind else {
            panic!()
        };
        let ExprKind::Closure(c) = &value.kind else {
            panic!()
        };
        assert_eq!(plan.origin, c.origin);
        assert_eq!(plan.signature.result.ty, f.ret_ty);
        assert!(plans.applies.iter().any(|a| a.key == plan.key));
    }
}

#[test]
fn overlapping_places_merge_and_mutation_dominates_reads() {
    let p = parse(
        r#"
        struct Pair { a: i64, b: i64 }
        fn read(p: Pair) -> i64 {ret p.b}
        fn main(p: Pair) -> i64 {
            let f = || {
                let x = p.a;
                p.b = x;
                ret read(p)
            };
            ret f()
        }
    "#,
    );
    let plans = plan_closures(&p).unwrap();
    let f = plans.closures.values().next().unwrap();
    assert_eq!(f.call_kind, CallableKind::FnMut);
    assert_eq!(f.captures.len(), 1);
    assert_eq!(f.captures[0].mode, CaptureMode::Unique);
    assert!(f.captures[0].fields.is_empty());
    assert_eq!(f.captures[0].first_use.line, 6);
}

#[test]
fn generic_owner_keeps_symbolic_types() {
    let p = parse("fn apply<T,F: Fn(T) -> T>(f: F, x: T) -> T {ret f(x)} fn forward<U>(x: U) -> U {ret apply(|z| x, x)}");
    let plans = plan_closures(&p).unwrap();
    let f = plans.closures.values().next().unwrap();
    assert_eq!(f.signature.inputs[0].ty, Type::TypeParam("U".into()));
    assert_eq!(f.captures[0].ty, f.signature.inputs[0].ty);
    assert_eq!(f.signature.result.ty, f.captures[0].ty);
}

#[test]
fn generic_calls_capture_interface_method_effects_and_receiver_modes() {
    let p = parse(
        r#"
        iface Step { fn step(inout self) -> i64 eff { io }; }
        fn apply<T: Step>(x: T) -> i64 eff { io } {
            let f = || x.step();
            ret f()
        }
    "#,
    );
    let plans = plan_closures(&p).unwrap();
    let f = plans.closures.values().next().unwrap();
    assert_eq!(f.effects, ["io"]);
    assert_eq!(f.captures[0].mode, CaptureMode::Unique);
}

#[test]
fn invocation_charges_effects_without_charging_unused_bindings_or_shadowed_globals() {
    let p = parse(
        r#"
        fn print(v: i64) -> i64 eff {io} { io.println(v); ret v }
        fn wrapper(v: i64) -> i64 {ret print(v)}
        fn unused() -> i64 { let f = || wrapper(5); ret 0 }
        fn invoked() -> i64 { let f = || wrapper(5); ret f() }
        fn shadow() -> i64 { let print = || 1; ret print() }
    "#,
    );
    let plans = plan_closures(&p).unwrap();
    let summaries = word_hir::compute_summaries(&p);
    for name in ["unused", "invoked", "shadow"] {
        let effects = &summaries
            .get_for_callee("", name)
            .unwrap()
            .transitive_effects;
        assert_eq!(effects.contains("io"), name == "invoked");
        let f = plans
            .closures
            .values()
            .find(|p| p.key.owner_template == name)
            .unwrap();
        assert_eq!(f.effects.iter().any(|e| e == "io"), name != "shadow");
    }
}

#[test]
fn moved_read_and_consumption_have_different_call_kinds() {
    let p = parse(
        r#"
        struct Buffer { n: i64 }
        drop Buffer(self) {}
        fn read(view b:Buffer) -> i64 {ret b.n}
        fn take(own b:Buffer) -> i64 {ret b.n}
        fn main(own a:Buffer, own b:Buffer) -> i64 {
            let first = move || read(a);
            let second = move || take(b);
            ret first() & second()
        }
    "#,
    );
    let plans = plan_closures(&p).unwrap();
    let kinds: Vec<_> = plans
        .closures
        .values()
        .map(|p| (p.call_kind, p.captures[0].mode))
        .collect();
    assert_eq!(
        kinds,
        [
            (CallableKind::Fn, CaptureMode::Move),
            (CallableKind::FnOnce, CaptureMode::Move)
        ]
    );
}

#[test]
fn explicit_types_skip_static_parameters() {
    let p = parse("fn call<F:Fn(i64)->i64,T,G:Fn(T)->T>(f:F,g:G)->T {ret call(f,g)} fn run() {let v = call<bool>(|a| a,|x| x);}");
    let plans = plan_closures(&p).unwrap();
    assert_eq!(
        plans.closures.values().last().unwrap().signature.inputs[0].ty,
        Type::Bool
    );
}

#[test]
fn shadowed_non_callable_in_a_statement_never_falls_back_to_a_global() {
    let p = parse("fn f() {} fn run() -> i64 { let f = 0; let g = || { f(); ret 7 }; ret g() }");
    let err = plan_closures(&p).unwrap_err();
    assert!(
        err.contains("E_CLOSURE_INFER") && err.contains("not callable"),
        "{err}"
    );
}

#[test]
fn nested_move_copies_scalars_from_an_unmoved_parent() {
    for body in ["x", "{ x = 1; ret x }"] {
        let p = parse(&format!("fn run(x: i64) -> i64 {{ let outer = || {{let inner = move || {body}; ret inner()}}; ret outer() }}"));
        let plans = plan_closures(&p).unwrap();
        let outer = plans.closures.values().next().unwrap();
        assert_eq!(outer.captures[0].mode, CaptureMode::Copy);
        assert_eq!(outer.call_kind, CallableKind::Fn);
    }
}

#[test]
fn callback_dependencies_do_not_reorder_lexical_keys() {
    let p = parse("fn chain<T,F:Fn(T)->bool,G:Fn()->T>(f:F,g:G)->bool {ret f(g())} fn run()->bool {ret chain(|x| x == 1, || 4)}");
    let plans = plan_closures(&p).unwrap();
    let signatures: Vec<_> = plans.closures.values().map(|p| &p.signature).collect();
    assert_eq!(signatures[0].inputs.len(), 1);
    assert_eq!(signatures[0].inputs[0].ty, Type::I64);
    assert_eq!(signatures[1].result.ty, Type::I64);
}

#[test]
fn try_requires_the_closures_own_result_context() {
    let p = parse("enum Option<T> {None, Some(T)} fn run(v:Option<i64>) -> Option<i64> { let f = || {let n = v?; ret Option::Some(3)}; ret f() }");
    let err = plan_closures(&p).unwrap_err();
    assert!(
        err.contains("E_CLOSURE_INFER") && err.contains("before using `?`"),
        "{err}"
    );
    let p = parse("enum Option<T> {None, Some(T)} fn run(v:Option<i64>) -> i64 { let f = || -> Option<i64> {let n = v?; ret Option::Some(n)}; ret 1 }");
    let plans = plan_closures(&p).unwrap();
    assert_eq!(
        plans.closures.values().next().unwrap().signature.result.ty,
        Type::Generic {
            name: "Option".into(),
            args: vec![Type::I64]
        }
    );
}

#[test]
fn cloned_callbacks_have_independent_lexical_owners() {
    let mut program = parse("fn both<F:Fn()->i64,G:Fn()->i64>(f:F,g:G)->i64 {ret f()+g()} fn run()->i64 {ret both(|| 1,|| 1)}");
    let StmtKind::Return(call) = &mut program.functions[1].body[0].kind else {
        panic!()
    };
    let ExprKind::Call { args, .. } = &mut call.kind else {
        panic!()
    };
    args[1] = args[0].clone();
    let plans = plan_closures(&program.clone()).unwrap();
    assert_eq!(
        plans
            .closures
            .keys()
            .map(|key| key.lexical_path.clone())
            .collect::<Vec<_>>(),
        [vec![0], vec![1]]
    );
}
