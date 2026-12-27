use word_ast::{Expr, ExprKind, FnDecl, Ownership, Program, StmtKind, Subject, Type};
use word_hir::build_hir;
use word_mono::elaborate_program;
use word_parse::{lexer::tokenize, parser::Parser};

fn lower(source: &str) -> Result<Program, String> {
    let program = Parser::new(tokenize(source).unwrap())
        .parse_program_raw()
        .unwrap();
    elaborate_program(&program)
}

fn checked(source: &str) -> Program {
    let program = lower(source).unwrap();
    assert!(!program.has_generics());
    let hir = build_hir(&program);
    hir.validate_structure(&program).unwrap();
    hir.validate_complete().unwrap();
    program
}

fn rejects(source: &str, code: &str) {
    let message = lower(source).unwrap_err();
    assert!(message.contains(code), "{message}");
    assert_eq!(message, lower(source).unwrap_err());
}

fn function<'a>(p: &'a Program, name: &str) -> &'a FnDecl {
    p.functions.iter().find(|f| f.name == name).unwrap()
}

fn call(e: &Expr) -> (&str, &[Expr]) {
    let ExprKind::Call {
        callee,
        args,
        type_args,
    } = &e.kind
    else {
        panic!("{e:?}")
    };
    assert!(type_args.is_empty());
    (callee, args)
}

fn returned(f: &FnDecl) -> &Expr {
    let StmtKind::Return(e) = &f.body.last().unwrap().kind else {
        panic!("{f:?}")
    };
    e
}

fn callee<'a>(p: &'a Program, f: &FnDecl) -> &'a FnDecl {
    let (name, args) = call(returned(f));
    let target = function(p, name);
    assert!(!target.is_pub && !target.is_extern_c);
    assert_eq!(args.len(), target.params.len());
    target
}

fn modes(f: &FnDecl) -> Vec<Ownership> {
    f.params.iter().map(|p| p.ownership).collect()
}

#[test]
fn empty_callback_is_erased_and_local_shadows_a_global() {
    let p = checked(
        "fn f(x:i64)->i64 { ret 0; }
        pub fn apply<F: Fn(i64)->i64>(f:F,x:i64)->i64 {ret f(x);}
        fn main()->i64 {let f = |v:i64| v; ret apply(f, 7);}",
    );
    let apply = callee(&p, function(&p, "main"));
    assert_eq!(apply.params.len(), 1);
    let body = callee(&p, apply);
    assert_ne!(body.name, "f");
    assert_eq!(body.params.len(), 1);
    assert_eq!(returned(body).to_source(), "v");
}

#[test]
fn local_environment_takes_a_snapshot_in_declaration_order() {
    let p = checked(
        "fn run(z:i64,a:i64)->i64 {
        let f = |x:i64| a ^ z ^ a ^ x;
        z = 0;
        ret f(3);
    }",
    );
    let run = function(&p, "run");
    let (_, args) = call(returned(run));
    assert_eq!(args.len(), 3);
    for ((stmt, arg), source) in run.body.iter().zip(args).zip(["z", "a"]) {
        let StmtKind::Let {
            name,
            value,
            ownership,
            ..
        } = &stmt.kind
        else {
            panic!()
        };
        assert_eq!(value.to_source(), source);
        assert_eq!(*ownership, Ownership::Copy);
        assert_eq!(arg.to_source(), *name);
    }
    assert_eq!(modes(callee(&p, run)), [Ownership::Copy; 3]);
}

#[test]
fn shared_and_unique_are_reborrowed_through_specialization() {
    let p = checked(
        "struct Tag { n:i64 }
        drop Tag(self) {}
        fn read(view t:Tag)->i64 { ret t.n; }
        fn repeat<F:FnMut()->i64>(f:F)->i64 {f(); ret f();}
        fn run(own item:Tag, seed:i64)->i64 {
            let x = seed;
            ret repeat(|| {x = x ^ read(item); ret x;});
        }",
    );
    let apply = callee(&p, function(&p, "run"));
    assert_eq!(modes(apply), [Ownership::View, Ownership::Inout]);
    assert_eq!(modes(callee(&p, apply)), modes(apply));
}

#[test]
fn fields_follow_declaration_order_and_overlapping_uses_coalesce() {
    let p = checked(
        "struct Pair {z:i64,a:i64}
        fn sum(p:Pair)->i64 {ret p.z ^ p.a;}
        fn run(p:Pair)->i64 {let f = || p.a ^ p.z ^ p.a; ret f();}
        fn root(p:Pair)->i64 {let f = || p.a ^ sum(p); ret f();}",
    );
    let run = function(&p, "run");
    assert_eq!(callee(&p, run).params.len(), 2);
    for (s, field) in run.body.iter().zip(["p.z", "p.a"]) {
        let StmtKind::Let { value, .. } = &s.kind else {
            panic!()
        };
        assert_eq!(value.to_source(), field);
    }
    assert_eq!(callee(&p, function(&p, "root")).params.len(), 1);
}

#[test]
fn moved_slots_belong_to_the_scope_that_may_skip_invocation() {
    let p = checked(
        "struct Tag { n:i64 }
        drop Tag(self) {}
        fn take(own x:Tag)->i64 {ret x.n;}
        fn maybe<F: FnOnce()->i64>(f:F,b:bool)->i64 { if b {ret 0;} ret f(); }
        fn run(own t:Tag,b:bool)->i64 { ret maybe(move || take(t), b); }
        fn unused(own t:Tag) {let f = move || take(t);}",
    );
    let maybe = callee(&p, function(&p, "run"));
    assert_eq!(modes(maybe), [Ownership::Own, Ownership::Copy]);
    assert_eq!(modes(callee(&p, maybe)), [Ownership::Own]);
    assert!(matches!(
        &function(&p, "unused").body[0].kind,
        StmtKind::Let {
            ownership: Ownership::Own,
            ..
        }
    ));
}

#[test]
fn nested_environment_threads_the_immediate_owners_values() {
    let p = checked(
        "fn invoke<F:Fn(i64)->i64>(f:F,x:i64)->i64 {ret f(x);}
        fn run(mask:i64,x:i64)->i64 {ret invoke(|a| invoke(|b| a ^ b ^ mask, 4),x);}",
    );
    let outer = callee(&p, callee(&p, function(&p, "run")));
    let inner = callee(&p, callee(&p, outer));
    assert_eq!(modes(outer), [Ownership::Copy; 2]);
    assert_eq!(modes(inner), [Ownership::Copy; 3]);
    let (_, args) = call(returned(outer));
    for (arg, param) in args.iter().zip(&outer.params) {
        assert_eq!(arg.to_source(), param.name);
    }
}

#[test]
fn specialization_key_tracks_site_and_outer_substitution_not_values() {
    let source = "fn apply<T,F:Fn(T)->T>(f:F,x:T)->T {ret f(x);}
        fn run<T>(x:T)->T {ret apply(|v| v,x);}
        fn main()->i64 {run(3); run(4); run(true); ret apply(|v| v,2);}";
    let p = checked(source);
    let instances: Vec<_> = p
        .functions
        .iter()
        .filter(|f| f.mono_origin.as_deref() == Some("apply"))
        .collect();
    assert_eq!(instances.len(), 3);
    let mut names: Vec<_> = instances.iter().map(|f| &callee(&p, f).name).collect();
    names.sort();
    names.dedup();
    assert_eq!(names.len(), 3);
    assert_eq!(format!("{p:?}"), format!("{:?}", lower(source).unwrap()));
}

#[test]
fn inference_uses_non_callback_arguments_and_return_context() {
    let p = checked(
        "fn apply<A,B,F:Fn(A)->B>(f:F,x:A)->B {ret f(x);}
        fn run(x:bool)->u8 {ret apply(|v| 3,x);}",
    );
    let body = callee(&p, callee(&p, function(&p, "run")));
    assert_eq!(body.params[0].ty, Type::Bool);
    assert_eq!(body.ret_ty, Type::U8);
}

#[test]
fn callable_ranges_and_effects_reach_the_private_body() {
    let p = checked(
        "fn apply<F:Fn(i64{0..100})->i64{1..=100} eff {io}>(f:F,x:i64)->i64 eff {io} {ret f(x);}
        fn run()->i64 eff {io} {ret apply(|v| {io.println(v); ret v + 1;}, 7);}",
    );
    let body = callee(&p, callee(&p, function(&p, "run")));
    let input = body.params[0]
        .refinement
        .as_ref()
        .unwrap()
        .range_spec()
        .unwrap();
    let result = body.ret_refinement.as_ref().unwrap().range_spec().unwrap();
    assert_eq!(input.subject, Subject::Param(()));
    assert_eq!(result.subject, Subject::Return(()));
    assert!(!input.upper_closed && result.upper_closed);
    assert_eq!(body.effects, ["io"]);
}

#[test]
fn once_is_consumed_even_when_its_environment_is_empty() {
    rejects(
        "fn repeat<F: FnOnce()->i64>(f:F,b:bool) { while b { if b { f(); continue; } break; } }
        fn run() { repeat(|| 1, true); }",
        "E_CLOSURE_ONCE",
    );
    rejects(
        "fn twice<F: FnOnce()->i64>(f:F)->i64 {f(); ret f();}
        fn run()->i64 {ret twice(|| 1);}",
        "E_CLOSURE_ONCE",
    );
    rejects(
        "fn once<F: FnOnce()->i64>(f:F)->i64 {ret f();}
        fn run(b:bool)->i64 {let f = || 1; if b {once(f);} ret f();}",
        "E_CLOSURE_ONCE",
    );
    checked(
        "fn choose<F: FnOnce()->i64>(f:F,b:bool)->i64 {if b {ret f();} ret f();}
        fn run()->i64 {ret choose(|| 1,true);}",
    );
}

#[test]
fn unsupported_escapes_and_global_fallback_are_rejected_deterministically() {
    for src in [
        "fn run()->i64 {let f = || 1; ret f;}",
        "fn run()->i64 {ret || 1;}",
        "fn run() {let f = || 1; let a = [f, f];}",
        "fn run() {let f = || 1; thread.spawn(f, 0);}",
        "fn run() {let f = || 1; let g = f;}",
    ] {
        rejects(src, "E_CLOSURE_ESCAPE");
    }
    rejects(
        "fn f()->i64 {ret 1;} fn run()->i64 {let g = || 1; let f = 0; ret f();}",
        "E_CLOSURE_INFER",
    );
    rejects(
        "fn run()->i64 {let f = |x| x; ret f(1);}",
        "E_CLOSURE_INFER",
    );
}

#[test]
fn a_nested_call_uses_the_original_closure_snapshot() {
    let p = checked(
        "fn run(seed:i64)->i64 {
        let saved = |x:i64| x ^ seed;
        seed = 0;
        let nested = |x:i64| saved(x);
        ret nested(2);
    }",
    );
    let run = function(&p, "run");
    let StmtKind::Let { name, .. } = &run.body[0].kind else {
        panic!()
    };
    let outer = callee(&p, run);
    let inner = callee(&p, outer);
    assert_eq!(inner.params.len(), 2);
    assert_eq!(call(returned(run)).1[0].to_source(), *name);
    assert_eq!(call(returned(outer)).1[0].to_source(), outer.params[0].name);
}

#[test]
fn a_generic_callback_can_be_reborrowed_by_an_inner_closure() {
    let p = checked(
        "fn invoke<G:Fn(i64)->i64>(g:G,x:i64)->i64 {ret g(x);}
        fn relay<F:Fn(i64)->i64>(f:F,x:i64)->i64 {ret invoke(|v| f(v),x);}
        fn run(z:i64)->i64 {ret relay(|v| v ^ z,4);}",
    );
    let relay = callee(&p, function(&p, "run"));
    let outer = callee(&p, callee(&p, relay));
    assert_eq!(modes(outer), [Ownership::Copy; 2]);
    assert_eq!(modes(callee(&p, outer)), [Ownership::Copy; 2]);
}

#[test]
fn forwarding_preserves_the_bound_at_the_invocation_site() {
    let p = checked(
        "fn inner<G: Fn(i64{0..8})->i64>(g:G,x:i64)->i64 {ret g(x);}
        fn relay<F: Fn(i64{0..16})->i64>(f:F,x:i64)->i64 {ret inner(f,x);}
        fn run()->i64 {let id = |v:i64| v; ret relay(id,2);}",
    );
    let relay = callee(&p, function(&p, "run"));
    let body = callee(&p, callee(&p, relay));
    let range = body.params[0]
        .refinement
        .as_ref()
        .unwrap()
        .range_spec()
        .unwrap();
    assert_eq!(range.upper.to_source(), "8");
    assert!(!range.upper_closed);
    rejects(
        "fn apply<F:Fn(i64{0..10})->i64>(f:F)->i64 {ret f(1);}
        fn run()->i64 {ret apply(|v:i64{0..5}| v);}",
        "E_CLOSURE_RANGE",
    );
    rejects(
        "fn apply<F:Fn(i64)->i64{0..10}>(f:F)->i64 {ret f(1);}
        fn run()->i64 {ret apply(|v| -> i64{0..11} {ret v;});}",
        "E_CLOSURE_RANGE",
    );
}

#[test]
fn moved_read_only_state_is_owned_by_the_environment_and_borrowed_by_the_body() {
    let p = checked(
        "struct Tag { n:i64 } drop Tag(self) {}
        fn read(view t:Tag)->i64 {ret t.n;}
        fn twice<F:Fn()->i64>(f:F)->i64 {f(); ret f();}
        fn run(own t:Tag)->i64 {ret twice(move || read(t));}",
    );
    let twice = callee(&p, function(&p, "run"));
    assert_eq!(modes(twice), [Ownership::Own]);
    assert_eq!(modes(callee(&p, twice)), [Ownership::View]);
    rejects(
        "struct Tag { n:i64 } drop Tag(self) {}
        fn run(own t:Tag)->Tag {let f = move || t; f(); ret f();}",
        "E_CLOSURE_ONCE",
    );
    rejects(
        "struct Tag { n:i64 } drop Tag(self) {}
        fn run(own t:Tag)->Tag {let f = || t; ret f();}",
        "E_CLOSURE_MOVE",
    );
    rejects(
        "fn run(view x:i64)->i64 {let f = move || x; ret f();}",
        "E_STACK_ESCAPE",
    );
}

#[test]
fn write_access_and_effects_cannot_be_hidden_by_a_pure_fn_bound() {
    rejects(
        "fn apply<F:Fn()->i64>(f:F)->i64 {ret f();}
        fn run(x:i64)->i64 {ret apply(|| { x = 1; ret x; });}",
        "E_CLOSURE_KIND",
    );
    rejects(
        "fn apply<F:Fn()->i64>(f:F)->i64 {ret f();}
        fn run()->i64 eff {io} {ret apply(|| { io.println(1); ret 1; });}",
        "E_CLOSURE_EFFECT",
    );
    rejects(
        "fn run(x:i64)->i64 {let f=|v:i64| {x=v; ret x;}; ret f(f(1));}",
        "E_CLOSURE_ALIAS",
    );
}

#[test]
fn generic_callbacks_expand_in_argument_position() {
    let p = checked(
        "fn combine<A:Fn(i64)->i64, B:Fn(i64)->i64>(n:i64, a:A, b:B)->i64 {ret a(b(n));}
        fn run(mask:i64)->i64 {ret combine(3,|v| v & mask,|w| w ^ 2);}",
    );
    let run = function(&p, "run");
    let (_, args) = call(returned(run));
    assert_eq!(args[0].to_source(), "3");
    assert_eq!(args[1].to_source(), "mask");
    let combine = callee(&p, run);
    assert_eq!(combine.params.len(), 2);
    assert_eq!(callee(&p, combine).params.len(), 2);
}

#[test]
fn try_is_owned_by_the_generated_body() {
    let p = checked(
        "enum Result<A,E> { Ok(A), Err(E) }
        fn run(x:Result<i64,i64>)->Result<i64,i64> {
            let f = |v:Result<i64,i64>| -> Result<i64,i64> {let y = v?; ret Result::Ok(y);};
            ret f(x);
        }",
    );
    let run = function(&p, "run");
    assert_eq!(run.body.len(), 1);
    assert!(matches!(
        callee(&p, run).body[0].kind,
        StmtKind::LetMatch { .. }
    ));
}

#[test]
fn recursive_forwarding_reuses_instances_but_recursive_wrapping_is_bounded() {
    checked(
        "fn recur<F: Fn(i64)->i64>(f:F,x:i64)->i64 {
        if x == 0 {ret f(x);} ret recur(f,0);
    }
    fn main()->i64 {ret recur(|x| x,1);}",
    );
    rejects(
        "fn recur<F: Fn(i64)->i64>(f:F,x:i64)->i64 {
        ret recur(|v| f(v),x);
    }
    fn main()->i64 {ret recur(|x| x,1);}",
        "E_MONO_RECURSION",
    );
}

#[test]
fn equal_final_signatures_share_code_across_forwarding_routes() {
    let p = checked(
        "fn narrow<F:Fn(i64{0..10})->i64>(f:F)->i64 {ret f(1);}
        fn via<G:Fn(i64{0..20})->i64>(g:G)->i64 {ret narrow(g);}
        fn main()->i64 { let f = |x:i64| x; ret narrow(f) ^ via(f); }",
    );
    let via = p
        .functions
        .iter()
        .find(|f| f.mono_origin.as_deref() == Some("via"))
        .unwrap();
    let ExprKind::BinOp(_, direct, _) = &returned(function(&p, "main")).kind else {
        panic!()
    };
    assert_eq!(call(direct).0, call(returned(via)).0);
    checked(
        "fn apply<F:Fn(u8)->u8>(f:F,x:u8)->u8 {ret f(x);}
        fn run(x:u8)->u8 {ret apply(|v:u8{0..=255}| v,x);}",
    );
}

#[test]
fn nested_copy_move_and_non_callable_shadow_are_lexical() {
    checked(
        "fn run(x:i64)->i64 {let outer = || {let inner = move || x; ret inner();}; ret outer();}",
    );
    rejects(
        "fn f() {} fn run()->i64 {let f = 0; let g = || {f(); ret 7;}; ret g();}",
        "E_CLOSURE_INFER",
    );
}

#[test]
fn cross_crate_expansion_preserves_body_ownership_and_privacy() {
    let mut source = Parser::new(
        tokenize(
            "pub fn apply<F:Fn(i64)->i64>(f:F,v:i64)->i64 {ret f(v);}
        fn run()->i64 {ret apply(|v| v,3);}",
        )
        .unwrap(),
    )
    .parse_program_raw()
    .unwrap();
    source.functions[0].crate_name = "dep".into();
    source.functions[1].crate_name = "app".into();
    let p = elaborate_program(&source).unwrap();
    let apply = callee(&p, function(&p, "run"));
    let body = callee(&p, apply);
    assert_eq!(apply.crate_name, "dep");
    assert_eq!(apply.mono_origin.as_deref(), Some("apply"));
    assert_eq!(body.crate_name, "app");
    assert_eq!(body.mono_origin.as_ref(), Some(&body.name));
    source.functions[0].is_pub = false;
    assert!(elaborate_program(&source)
        .unwrap_err()
        .contains("E_PRIVATE_ACCESS"));
}

#[test]
fn moved_environment_drop_is_charged_even_when_the_body_is_pure() {
    let source = "struct Tag {n:i64} drop Tag(self) eff {io} {io.println(self.n);}
        fn read(view t:Tag)->i64 {ret t.n;}
        fn maybe<F:FnOnce()->i64>(f:F,b:bool)->i64 eff {io} {if b {ret f();} ret 0;}
        fn run(own t:Tag)->i64 eff {io} {let f=move || read(t); ret maybe(f,false);}";
    rejects(source, "E_CLOSURE_EFFECT");
    let p = checked(&source.replace("->i64>", "->i64 eff {io}>"));
    let maybe = callee(&p, function(&p, "run"));
    assert_eq!(modes(maybe), [Ownership::Own, Ownership::Copy]);
}

#[test]
fn closure_storage_and_ffi_are_rejected() {
    rejects(
        "const G:i64 = || 1; fn run()->i64 {ret 0;}",
        "E_CLOSURE_ESCAPE",
    );
    rejects(
        "extern \"C\" fn publish(x:i64) eff {ffi}; fn run() eff {ffi} {let f = || 1; publish(f);}",
        "E_CLOSURE_ESCAPE",
    );
    rejects(
        "fn run()->i64 {let f = |x:i64| f(x); ret f(3);}",
        "E_CLOSURE_INFER",
    );
}

#[test]
fn moved_mutable_scalar_writes_to_a_private_slot() {
    let p = checked("fn run(x:i64)->i64 {let f = move |v:i64| { x = v; ret x; }; f(1); ret f(2);}");
    let run = function(&p, "run");
    let StmtKind::Let { name, value, .. } = &run.body[0].kind else {
        panic!()
    };
    assert_eq!(value.to_source(), "x");
    assert_eq!(call(returned(run)).1[0].to_source(), *name);
    assert_eq!(modes(callee(&p, run)), [Ownership::Inout, Ownership::Copy]);
}

#[test]
fn nested_once_transfers_owned_storage_even_when_invocation_only_reads() {
    for keyword in ["", "move "] {
        let p = checked(&format!(
            "struct Tag {{n:i64}} drop Tag(self) eff {{io}} {{io.println(self.n);}}
            fn read(view t:Tag)->i64 {{ret t.n;}}
            fn skip<G:FnOnce()->i64 eff {{io}}>(g:G) eff {{io}} {{}}
            fn wrap<F:FnOnce()->i64 eff {{io}}>(f:F) eff {{io}} {{
                let g = {keyword}|| f(); skip(g); io.println(2);
            }}
            fn run(own t:Tag) eff {{io}} {{wrap(move || read(t));}}"
        ));
        let skip = p
            .functions
            .iter()
            .find(|f| f.mono_origin.as_deref() == Some("skip"))
            .unwrap();
        assert_eq!(modes(skip), [Ownership::Own]);
    }
}

#[test]
fn recursive_read_only_moves_share_a_single_borrowing_specialization() {
    let p = checked(
        "struct Tag {n:i64} drop Tag(self) {}
        fn read(view t:Tag)->i64 {ret t.n;}
        fn recur<F:Fn()->i64>(f:F,b:bool)->i64 {if b {ret f();} ret recur(f,true);}
        fn run(own t:Tag)->i64 {ret recur(move || read(t),false);}",
    );
    let instances: Vec<_> = p
        .functions
        .iter()
        .filter(|f| f.mono_origin.as_deref() == Some("recur"))
        .collect();
    assert_eq!(instances.len(), 1);
    assert_eq!(modes(instances[0]), [Ownership::View, Ownership::Copy]);
    assert_eq!(call(returned(instances[0])).0, instances[0].name);
}

#[test]
fn tuple_specialization_is_shared_by_generics_and_payloads() {
    let program = checked(
        "enum Event<T> { Pair(T, bool), Empty }
        fn id<T>(x:T)->T { ret x; }
        fn pair(x:u8)->(u8, bool) { ret id((x,true)); }
        fn pack(x:u8)->Event<u8> { ret Event::Pair(x,true); }
        fn take(e:Event<u8>)->u8 {
            match e {
                Event::Pair(n, ok) => { ret n; }
                Event::Empty => { ret 0; }
            }
        }",
    );
    assert_eq!(program.structs.len(), 1);
    let tuple = &program.structs[0];
    assert_eq!(tuple.name, "__word_tuple2__u8__bool");
    assert_eq!(tuple.mono_origin.as_deref(), Some("__word_tuple2"));
    assert_eq!(
        tuple.fields,
        [("0".into(), Type::U8), ("1".into(), Type::Bool)]
    );
    assert_eq!(
        program.enums[0].variants[0].payload.as_ref(),
        Some(&function(&program, "pair").ret_ty)
    );
}

#[test]
fn typed_unpack_uses_the_declared_width_for_integer_literals() {
    let p = checked("fn main() -> i64 { let (a,b): (u8,i64) = (1,0); ret b; }");
    let f = function(&p, "main");
    let StmtKind::Let { ty, value, .. } = &f.body[0].kind else {
        panic!()
    };
    let ExprKind::StructLit { name, .. } = &value.kind else {
        panic!()
    };
    assert_eq!(ty, &Type::Struct(name.clone()), "{p:#?}");
    assert_eq!(name, "__word_tuple2__u8__i64");
    assert_eq!(p.structs.len(), 1);
    assert_eq!(p.structs[0].name, *name);
    assert_eq!(p.structs[0].mono_origin.as_deref(), Some("__word_tuple2"));
}

#[test]
fn chained_callbacks_infer_the_temporary_receiver_and_changed_element_type() {
    let p = checked(
        "struct Vec<T> { item: T }
        impl<T> Vec<T> {
            fn map<U, F: Fn(view T) -> U>(view self, f: F) -> Vec<U> {
                ret Vec { item: f(self.item) };
            }
            fn filter<F: Fn(view T) -> bool>(view self, f: F) -> Vec<T> {
                let keep = f(self.item);
                ret Vec { item: self.item };
            }
        }
        fn run(view xs: Vec<i64>) -> bool {
            let ys = xs.map(|x| x > 1).filter(|x| x);
            ret ys.item;
        }",
    );
    let StmtKind::Let { value, .. } = &function(&p, "run").body[0].kind else {
        panic!()
    };
    let (filter, args) = call(value);
    let (map, _) = call(&args[0]);
    let map = function(&p, map);
    let filter = function(&p, filter);
    assert_eq!(map.ret_ty, filter.params[0].ty);
    assert_eq!(map.ret_ty, filter.ret_ty);
    assert_ne!(map.params[0].ty, map.ret_ty);
}

#[test]
fn droppable_method_receiver_is_bound_once_before_the_next_call() {
    let p = checked(
        "struct Vec<T> { item: T }
        drop Vec<T>(self) {}
        impl<T> Vec<T> {
            fn map<U, F: Fn(view T) -> U>(view self, f: F) -> Vec<U> {
                ret Vec { item: f(self.item) };
            }
            fn filter<F: Fn(view T) -> bool>(view self, f: F) -> Vec<T> {
                let keep = f(self.item);
                ret Vec { item: self.item };
            }
        }
        fn run(view xs: Vec<i64>) -> Vec<i64> {
            ret xs.map(|x| wrapping_sub(x, 1)).filter(|x| x < 120);
        }",
    );
    let run = function(&p, "run");
    assert_eq!(run.body.len(), 2);
    let StmtKind::Let {
        value,
        name,
        ownership: Ownership::Own,
        ..
    } = &run.body[0].kind
    else {
        panic!("{:?}", run.body)
    };
    let (map, _) = call(value);
    let (filter, args) = call(returned(run));
    assert_eq!(function(&p, map).ret_ty, function(&p, filter).params[0].ty);
    assert!(matches!(&args[0].kind,ExprKind::Var(v) if v==name));
}
