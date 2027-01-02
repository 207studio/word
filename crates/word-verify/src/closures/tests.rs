use super::*;
use crate::{CrateCapPolicy, Diagnostic, ProofCache, Verifier};
use word_parse::{lexer::tokenize, parser::Parser};

fn parse(src: &str) -> Program {
    let mut program = Parser::new(tokenize(src).unwrap())
        .parse_program_raw()
        .unwrap();
    word_surface::resolve_names_and_defaults(&mut program).unwrap();
    program
}

fn ok(src: &str) {
    check_closures(&parse(src)).unwrap_or_else(|e| panic!("{e}\n{src}"));
}

fn reject(src: &str, code: &str) {
    let program = parse(src);
    let err = check_closures(&program).expect_err(src);
    assert!(err.contains(code), "expected {code}, got {err}\n{src}");
}

fn verified(src: &str, policy: CrateCapPolicy) -> Vec<Diagnostic> {
    let concrete = word_mono::elaborate_program(&parse(src)).unwrap();
    let mut cache = ProofCache::load(
        &std::env::temp_dir()
            .join("word_verify_closures_unused")
            .to_string_lossy(),
    );
    Verifier::new(&concrete)
        .with_cap_policy(policy)
        .verify_program(&mut cache, false)
        .diagnostics
}

const TAG: &str = "
struct Tag { n: i64 }
drop Tag(self) eff { io } { io.println(self.n); }
fn take(own t: Tag) -> i64 eff { io } { ret t.n; }
fn read(view t: Tag) -> i64 { ret t.n; }
";

fn tag(body: &str) -> String {
    format!("{TAG} fn test(b: bool) -> i64 eff {{ io }} {{ let t = Tag {{ n: 4 }}; {body} }}")
}

#[test]
fn immutable_snapshots_and_unique_loans_follow_the_lexical_place() {
    ok("fn test(n:i64)->i64 {let f = || n; n = 3; ret f();}");
    ok("fn test(n:i64)->i64 {let f = || {n = 1; ret n;}; f(); f(); ret n;}");
    ok("struct P { a:i64, b:i64 } fn test(p:P)->i64 {let f = || {p.a = 1; ret p.a;}; p.b = 5; ret f();}");
    ok("fn test(n:i64,b:bool)->i64 {let f = || {n = 1; ret n;}; if b {let n = 2; ret n;} ret f();}");
    reject(
        "fn test(n:i64)->i64 {let f = || {n = 1; ret n;}; n = 2; ret f();}",
        "E_CLOSURE_ALIAS",
    );
    reject(
        &tag("let f = || read(t); t.n = 2; ret f();"),
        "E_CLOSURE_ALIAS",
    );
    reject(
        &tag("let f = || read(t); take(t); ret f();"),
        "E_CLOSURE_ALIAS",
    );
}

#[test]
fn moved_captures_and_consumption_are_path_sensitive() {
    ok(&tag("let f = move || read(t); f(); ret f();"));
    ok(&tag("let f = move || take(t); ret 0;"));
    ok(&tag("let f = move || take(t); if b {ret f();} ret f();"));
    reject(
        &tag("let f = move || take(t); if b {f();} ret f();"),
        "E_CLOSURE_ONCE",
    );
    reject(
        &tag("let f = move || read(t); ret read(t);"),
        "E_USE_AFTER_MOVE",
    );
    reject(&tag("let f = || take(t); ret f();"), "E_CLOSURE_MOVE");
    reject(
        &format!("{TAG} fn test(view t: Tag)->i64 {{let f = move || read(t); ret f();}}"),
        "E_STACK_ESCAPE",
    );
    reject(&format!("{TAG} struct Pair {{a: Tag, b: Tag}} fn test(p: Pair)->i64 eff {{io}} {{let f = move || take(p.a); ret f();}}"), "E_PARTIAL_MOVE");
}

#[test]
fn once_receiver_is_consumed_by_forwarding_even_when_the_actual_is_pure() {
    let once = "fn run<F: FnOnce()->i64>(f:F)->i64 {ret f();}";
    reject(
        &format!("{once} fn test()->i64 {{let f = || 1; run(f); ret f();}}"),
        "E_CLOSURE_ONCE",
    );
    reject(
        "fn run<F: FnOnce()->i64>(f:F)->i64 { f(); ret f(); }",
        "E_CLOSURE_ONCE",
    );
    reject(
        "fn run<F: FnOnce()->i64>(f:F,b:bool)->i64 {while b {f();} ret 0;}",
        "E_CLOSURE_ONCE",
    );
    ok("fn run<F: FnOnce()->i64>(f:F,b:bool)->i64 {if b {ret f();} ret f();}");
}

#[test]
fn linear_environments_must_be_consumed_on_all_exits() {
    let res = "resource Handle [Open]";
    let open = "let h: Handle@Open = new Handle@Open; let close = move || {consume h; ret 0;};";
    ok(&format!("{res} fn test()->i64 {{ {open} ret close(); }}"));
    reject(
        &format!("{res} fn test(b:bool)->i64 {{ {open} if b {{ret 1;}} ret close(); }}"),
        "E_RESOURCE_LEAK",
    );
    reject(&format!("{res} fn maybe<F: FnOnce()->i64>(f:F,b:bool)->i64 {{if b {{ret f();}} ret 0;}} fn test()->i64 {{ {open} ret maybe(close, true); }}"), "E_RESOURCE_LEAK");
}

#[test]
fn nested_value_reads_finish_before_the_outer_mutation() {
    let helpers = "fn write(inout x:i64, n:i64) {x=n;} fn read(view a:i64)->i64 {ret a;}
        fn copy_from(inout x:i64, view y:i64) {x=y;}
        fn step(inout v:i64)->i64 {v=1; ret v;}
        fn borrow(view v:i64)->view i64 {ret v;}";
    let body = |call: &str| format!("{helpers} fn test<F:Fn()->i64>(n:i64, f:F) {{ {call}; }}");
    ok(&body("write(n,read(n))"));
    let callback = |mode: &str, result: &str| {
        format!("fn store(inout x:i64, value:{result}) {{}} fn test<F:Fn({mode} i64)->{result}>(n:i64, f:F) {{store(n,f(n));}}")
    };
    ok(&callback("view", "i64"));
    reject(&callback("inout", "i64"), "E_CLOSURE_ALIAS");
    reject(&callback("view", "Slice<i64>"), "E_CLOSURE_ALIAS");
    for call in [
        "write(n,step(n))",
        "copy_from(n,n)",
        "copy_from(n,borrow(n))",
        "write(n,read(step(n)))",
    ] {
        reject(&body(call), "E_CLOSURE_ALIAS");
    }
}

#[test]
fn fnmut_reentry_and_argument_aliases_are_rejected_in_both_orders() {
    reject(
        "fn test(n:i64)->i64 {let f = |v:i64| {n = v; ret v;}; ret f(f(2));}",
        "E_CLOSURE_ALIAS",
    );
    reject(
        "fn run<F: FnMut(i64)->i64>(f:F)->i64 {ret f(f(2));}",
        "E_CLOSURE_ALIAS",
    );
    reject("fn run<F: FnMut()->i64>(inout n:i64,f:F)->i64 {ret f();} fn test(n:i64)->i64 {ret run(n,|| {n = 1; ret n;});}", "E_CLOSURE_ALIAS");
    reject("fn run<F: FnMut()->i64>(f:F,inout n:i64)->i64 {ret f();} fn test(n:i64)->i64 {ret run(|| {n = 1; ret n;},n);}", "E_CLOSURE_ALIAS");
    reject("fn run<F: Fn()->i64>(f:F)->i64 {ret f();} fn test(n:i64)->i64 {ret run(|| {n = 1; ret n;});}", "E_CLOSURE_KIND");
}

#[test]
fn forwarding_a_pure_callback_does_not_restrict_evaluation_of_other_arguments() {
    let prelude = "fn load() -> i64 eff { io } { io.println(3); ret 3 } fn apply<F: FnOnce(i64) -> i64>(x: i64, f: F) -> i64 { ret f(x) }";
    ok(&format!(
        "{prelude} fn run() -> i64 eff {{ io }} {{ ret apply(load(), |x| x) }}"
    ));
    reject(
        &format!("{prelude} fn run() -> i64 eff {{ io }} {{ ret apply(3, |x| load()) }}"),
        "E_CLOSURE_EFFECT",
    );
}

#[test]
fn effects_include_argument_evaluation_transitive_calls_and_environment_cleanup() {
    let emit = "fn emit()->i64 eff {io} {io.println(1); ret 1;}";
    let pure = "fn run<F: Fn()->i64>(f:F)->i64 {ret f();}";
    reject(
        &format!("{emit} {pure} fn test()->i64 eff {{io}} {{ret run(|| emit());}}"),
        "E_CLOSURE_EFFECT",
    );
    reject(
        &format!("{emit} fn run<F: Fn(i64)->i64>(f:F)->i64 eff {{io}} {{ret f(emit());}}"),
        "E_CLOSURE_EFFECT",
    );
    reject(
        &format!("{TAG} fn test()->i64 {{let t = Tag {{n:1}}; let f = move || read(t); ret 0;}}"),
        "E_CLOSURE_EFFECT",
    );
    reject(&format!("{TAG} {pure} fn test()->i64 eff {{io}} {{let t = Tag {{n:1}}; ret run(move || read(t));}}"), "E_CLOSURE_EFFECT");
    let valid = format!("{emit} fn run<F: Fn()->i64 eff {{io}}>(f:F)->i64 eff {{io}} {{ret f();}} fn test()->i64 eff {{io}} {{ret run(|| emit());}}");
    ok(&valid);
    assert!(
        verified(&valid, CrateCapPolicy::for_crate("root", Effects::new()))
            .iter()
            .any(|d| d.code == "E_CAP_BUDGET_EXCEEDED")
    );
}

#[test]
fn range_variance_and_checked_arithmetic_do_not_depend_on_the_first_call() {
    let apply = "fn run<F: Fn(i64{0..100})->i64{1..=100}>(f:F)->i64 {ret f(42);}";
    let valid = format!("{apply} fn test()->i64 {{ret run(|x| x + 1);}}");
    ok(&valid);
    let diags = verified(&valid, CrateCapPolicy::unrestricted());
    assert!(diags.is_empty(), "{diags:?}");
    reject(
        &format!("{apply} fn test()->i64 {{ret run(|x:i64{{1..100}}| x + 1);}}"),
        "E_CLOSURE_RANGE",
    );
    reject(
        &format!("{apply} fn test()->i64 {{ret run(|x| -> i64{{0..=100}} {{ret x;}});}}"),
        "E_CLOSURE_RANGE",
    );
    reject(
        &format!("{apply} fn test()->i64 {{ret run(|x| x);}}"),
        "E_POSTCOND_FAIL",
    );
    reject(
        "fn run<F: Fn(i64{0..100})->i64>(f:F)->i64 {ret f(100);}",
        "E_CLOSURE_RANGE",
    );
    reject(
        "fn run<F: Fn(i64{0..100})->i64>(f:F,n:i64)->i64 {ret f(n);}",
        "E_PRECOND_FAIL",
    );
    ok("fn run<F: Fn(i64{0..100})->i64>(f:F,n:i64{0..100})->i64 {ret f(n);}");
    let overflow = "fn test()->i64 {let f = |x:i64| x + 1; ret f(1);}";
    reject(overflow, "E_INT_OVERFLOW");
    assert!(verified(overflow, CrateCapPolicy::unrestricted())
        .iter()
        .any(|d| d.code == "E_INT_OVERFLOW"));
    ok("fn test()->i64 {let f = |x:i64| wrapping_add(x, 1); ret f(1);}");
}

#[test]
fn imported_callable_preserves_the_private_body_and_caller_scope() {
    let mut p = parse("pub fn apply<F: Fn(i64)->i64>(callback:F,n:i64)->i64 {ret callback(n);} fn helper(n:i64)->i64 {ret n ^ 1;} fn main()->i64 {ret apply(|n| helper(n),43);}");
    p.functions[0].crate_name = "dep".into();
    p.functions[1].crate_name = "app".into();
    p.functions[2].crate_name = "app".into();
    check_closures(&p).unwrap();
    let concrete = word_mono::elaborate_program(&p).unwrap();
    let mut cache = ProofCache::load("/tmp/word_verify_closures_unused");
    let diags = Verifier::new(&concrete)
        .verify_program(&mut cache, false)
        .diagnostics;
    assert!(diags.is_empty(), "{diags:?}");
}

#[test]
fn nested_receivers_keep_their_kind_and_are_reborrowed_sequentially() {
    ok("fn test(n:i64)->i64 {let f = || {n = 1; ret n;}; let g = || f(); g(); ret f();}");
    reject(
        "fn test(n:i64)->i64 {let f = || {n = 1; ret n;}; let g = || f(); f(); ret g();}",
        "E_CLOSURE_ALIAS",
    );
    reject(
        "fn test<F:FnOnce()->i64>(f:F)->i64 {let g = || f(); g(); ret g();}",
        "E_CLOSURE_ONCE",
    );
    reject(
        "fn test<F:FnMut()->i64>(f:F)->i64 {let g = || f(); f(); ret g();}",
        "E_CLOSURE_ALIAS",
    );
}

#[test]
fn each_callback_has_its_own_effect_budget() {
    ok("fn pair<A:Fn()->i64, B:Fn()->i64 eff {io}>(a:A,b:B)->i64 eff {io} {a(); ret b();} fn test()->i64 eff {io} {ret pair(|| 0, || {io.println(1); ret 2;});}");
}

#[test]
fn generated_definitions_reject_stack_escape_and_check_uninvoked_drop_effects() {
    let stack = "fn test()->Slice<u8> { let make = || -> Slice<u8> { let a: [u8; 4] = [1,2,3,4]; ret slice.from_array(a,0,4); }; ret make(); }";
    reject(stack, "E_STACK_ESCAPE");
    assert!(verified(stack, CrateCapPolicy::unrestricted())
        .iter()
        .any(|d| d.code == "E_STACK_ESCAPE"));
    let never =
        format!("{TAG} fn test()->i64 {{let t = Tag {{n: 1}}; let f = move || read(t); ret 0;}}");
    assert!(verified(&never, CrateCapPolicy::unrestricted())
        .iter()
        .any(|d| d.code == "E_EFFECT_DENIED"));
    let hidden = format!("{TAG} fn run<F: Fn()->i64>(f:F)->i64 {{ret f();}} fn test()->i64 eff {{io}} {{ret run(|| {{let t = Tag {{n:1}}; ret 0;}});}}");
    reject(&hidden, "E_CLOSURE_EFFECT");
}

#[test]
fn a_similarly_named_private_function_is_not_a_generated_edge() {
    let mut p = parse("fn hidden()->i64 {ret 0;} fn test()->i64 {ret hidden();}");
    let name = "hidden__g_123456789abcdef0";
    p.functions[0].name = name.into();
    let StmtKind::Return(Expr {
        kind: ExprKind::Call { callee, .. },
        ..
    }) = &mut p.functions[1].body[0].kind
    else {
        panic!()
    };
    *callee = name.into();
    p.functions[0].crate_name = "dep".into();
    p.functions[1].crate_name = "app".into();
    let mut cache = ProofCache::load("/tmp/word_verify_closures_unused");
    let diags = Verifier::new(&p)
        .verify_program(&mut cache, false)
        .diagnostics;
    assert!(
        diags.iter().any(|d| d.code == "E_PRIVATE_ACCESS"),
        "{diags:?}"
    );
}

#[test]
fn a_reborrow_lasts_until_the_last_transitive_receiver_finishes() {
    let wrap = "fn test<F:FnMut()->i64>(f:F)->i64 {let g = || f(); let h = || g(); let k = || h();";
    reject(&format!("{wrap} f(); ret k();}}"), "E_CLOSURE_ALIAS");
    reject(&format!("{wrap} g(); ret k();}}"), "E_CLOSURE_ALIAS");
    ok(&format!("{wrap} k(); ret f();}}"));
}

#[test]
fn fn_once_cannot_be_consumed_before_continue() {
    reject("fn run<F: FnOnce()->i64>(f:F,b:bool) -> i64 eff {diverge} { while b { f(); continue } ret 1 }", "E_CLOSURE_ONCE");
}

#[test]
fn equal_closure_origins_keep_independent_signatures() {
    let mut program = parse("fn both<F:Fn()->i64,G:Fn()->bool>(a:F,b:G)->i64 {if b() {ret a()} ret 0} fn run()->i64 {ret both(|| 1,|| true)}");
    let StmtKind::Return(e) = &mut program.functions[1].body[0].kind else {
        panic!()
    };
    let ExprKind::Call { args, .. } = &mut e.kind else {
        panic!()
    };
    let [first, second] = args.as_mut_slice() else {
        panic!()
    };
    second.span = first.span;
    let (ExprKind::Closure(a), ExprKind::Closure(b)) = (&first.kind, &mut second.kind) else {
        panic!()
    };
    b.origin = a.origin;
    check_closures(&program).unwrap();
    word_mono::elaborate_program_with(&program, checked_closure_plan).unwrap();
}

#[test]
fn wave36_sealed_capture_drop() {
    let src = "struct Storage { n:i64 }
        drop Storage(self) eff {mem,raw_mem} {}
        struct Owner { inner:Storage }
        fn size(view t:Owner)->i64 {ret t.inner.n;}
        fn run<F:Fn()->i64 eff {mem}>(cb:F)->i64 eff {mem} {ret cb();}
        fn test()->i64 eff {mem} {let t=Owner{inner:Storage{n:4}}; ret run(move || size(t));}";
    let mut program = parse(src);
    program.structs[0].crate_name = "storage".into();
    program.drops[0].crate_name = "storage".into();
    let mut policy = CrateCapPolicy::unrestricted();
    policy
        .sealed
        .insert("storage".into(), ["raw_mem".into()].into());
    checked_closure_plan_with_policy(&program, &policy).unwrap();
    let err = check_closures(&program).unwrap_err();
    assert!(
        err.contains("raw_mem") && err.matches("E_CLOSURE_EFFECT").count() == 1,
        "{err}"
    );
    for effect in ["io", "fs"] {
        program.drops[0].effects.push(effect.into());
        let err = checked_closure_plan_with_policy(&program, &policy).unwrap_err();
        assert!(
            err.contains(effect) && err.matches("line ").count() == 1,
            "{err}"
        );
        program.drops[0].effects.pop();
    }
    program.functions.last_mut().unwrap().effects.clear();
    let err = checked_closure_plan_with_policy(&program, &policy).unwrap_err();
    assert!(err.contains("`mem`"), "{err}");
}

#[test]
fn wave37_proof_body_inherits_stable_owner_capture_requires() {
    let good = "fn small(b: i64) -> bool { ret 0 <= b && b <= 100; }
        fn apply<F: Fn(i64) -> i64>(f: F, x: i64) -> i64 { ret f(x); }
        fn capmul(base: i64) -> i64 req small(base) {
            let f = move |x: i64| -> i64 { if 0 <= x && x <= 100 { ret x * base; } ret 0; };
            ret apply(f, 5);
        }";
    check_closures(&parse(good)).unwrap();
    let mutated = "fn small(b: i64) -> bool { ret 0 <= b && b <= 100; }
        fn apply<F: Fn(i64) -> i64>(f: F, x: i64) -> i64 { ret f(x); }
        fn capmul(base: i64) -> i64 req small(base) {
            base = 9223372036854775807;
            let f = move |x: i64| -> i64 { if 0 <= x && x <= 100 { ret x * base; } ret 0; };
            ret apply(f, 5);
        }";
    assert!(check_closures(&parse(mutated)).is_err());
    let unguarded = "fn apply<F: Fn(i64) -> i64>(f: F, x: i64) -> i64 { ret f(x); }
        fn capmul(base: i64) -> i64 {
            let f = move |x: i64| -> i64 { if 0 <= x && x <= 100 { ret x * base; } ret 0; };
            ret apply(f, 5);
        }";
    assert!(check_closures(&parse(unguarded)).is_err());
    let shadowed = "fn apply<F: Fn(i64) -> i64>(f: F, x: i64) -> i64 { ret f(x); }
        fn bad(x: i64) -> i64 req 0 <= x && x <= 100 {
            let f = |x: i64| -> i64 { ret x * x; };
            ret apply(f, 5);
        }";
    assert!(check_closures(&parse(shadowed)).is_err());
}

#[test]
fn wave38_template_proofs_use_the_capture_site() {
    let src = "fn owner<T:Fn()->i64>(cb:T, view s:Slice<i64>)->i64 req s.len==3 {
        let n=s.len; let f=|| n+2; n=9223372036854775807; ret f();
    }";
    ok(src);
    reject(
        &src.replace("let f=", "n=9223372036854775807; let f="),
        "E_INT_OVERFLOW",
    );
    let src = "fn owner<T:Fn()->i64>(cb:T, k:i64)->i64 req k<=3 {
        let f=|| k+2; k=9223372036854775807; ret f();
    }";
    ok(src);
    reject(
        &src.replace("let f=", "k=9223372036854775807; let f="),
        "E_INT_OVERFLOW",
    );
}

fn with_add(body: &str) -> String {
    format!(
        "fn foo(a:i64,b:i64)->i64 {{ret a;}}
         fn main() -> i64 {{
             let n: i64 = 5;
             let add = |d: i64| -> i64 {{ n = n +% d; ret n; }};
             {body}
         }}"
    )
}

#[test]
fn short_circuit_releases_the_last_mutable_call_before_the_rhs() {
    for cond in [
        "add(4) != 9 || n != 9",
        "add(4) == 9 && n == 9",
        "add(4) == 9 && n == 9 && n > 0",
        "false || (add(4) == 9 && n == 9)",
        "add(1) == 6 && add(3) == 9 && n == 9",
    ] {
        let src = with_add(&format!("if {cond} {{ret 1;}} ret 0;"));
        ok(&src);
        let diags = verified(&src, CrateCapPolicy::unrestricted());
        assert!(diags.is_empty(), "{cond}: {diags:?}");
    }
    ok(&with_add("let b = add(4) == 9 && n == 9; ret 0;"));
    let checked = with_add("if add(4) != 9 || n != 9 {ret 1;} ret 0;").replace("+%", "+");
    reject(&checked, "E_INT_OVERFLOW");
}

#[test]
fn mutable_call_guards_refine_only_paths_that_require_the_rhs() {
    for body in [
        "if add(4) != 9 || n != 9 {ret 1;} ret n - 9;",
        "if add(4) == 9 && n == 9 {ret n - 9;} ret 1;",
        "if add(4) != 9 || n != 9 {ret 1;} else {ret n - 9;}",
    ] {
        let diags = verified(&with_add(body), CrateCapPolicy::unrestricted());
        assert!(diags.is_empty(), "{body}: {diags:?}");
    }
    for body in [
        "if add(4) == 9 || n == 9 {ret n - 9;} ret 1;",
        "if add(4) != 9 && n != 9 {ret 1;} ret n - 9;",
    ] {
        let diags = verified(&with_add(body), CrateCapPolicy::unrestricted());
        assert!(
            diags.iter().any(|d| d.code == "E_INT_OVERFLOW"),
            "{body}: {diags:?}"
        );
    }
}

#[test]
fn nested_mutable_calls_release_the_capture_before_the_rhs() {
    for cond in [
        "arr[add(4)] == 0 && n == 9",
        "(Boxed { v: add(4) }).v == 9 && n == 9",
    ] {
        let src = format!(
            "struct Boxed {{ v:i64 }}
            fn main()->i64 {{
                let arr: [i64; 10] = [0; 10];
                let n = 5;
                let add = |d:i64| -> i64{{0..10}} {{ n = n +% d; if n == 9 {{ret n;}} ret 0; }};
                if {cond} {{ret 0;}} ret 1;
            }}"
        );
        ok(&src);
        let diags = verified(&src, CrateCapPolicy::unrestricted());
        assert!(diags.is_empty(), "{cond}: {diags:?}");
    }
}

#[test]
fn simultaneous_access_and_live_mutable_captures_still_conflict() {
    for body in [
        "ret foo(add(4), n);",
        "ret foo(n, add(4));",
        "ret add(n);",
        "ret add(add(1));",
        "ret add(4) + n;",
        "let arr: [i64; 10] = [0; 10]; ret arr[add(4)] + n;",
        "let other = || {n = 1; ret n;}; ret foo(add(4), other());",
        "if false || add(n) == 9 {ret 1;} ret 0;",
        "if add(4) == 9 && add(n) == 18 {ret 1;} ret 0;",
        "let next = || add(1); if true && n == 5 {ret next();} ret 0;",
        "if add(4) == n || true {ret 1;} ret 0;",
        "if add(4) == 9 && n == 9 {ret add(1);} ret 0;",
        "if add(4) != 9 || n != 9 {ret 1;} ret add(1);",
        "if add(4) == 9 && n == 9 && add(1) == 10 {ret 1;} ret 0;",
        "if true || n == 9 {ret 1;} ret add(1);",
    ] {
        reject(&with_add(body), "E_CLOSURE_ALIAS");
    }
}

#[test]
fn condition_loans_end_before_either_successor() {
    for body in [
        "if add(4) == 9 {ret n -% 9;} ret 1;",
        "while add(4) == 9 {ret n -% 9;} ret 1;",
        "if add(4) != 9 {ret 1;} else {ret n -% 9;}",
        "if add(4) == 9 {n = 0;} else {n = 1;} ret n;",
        "if add(1) == 6 && add(3) == 9 {ret n -% 9;} ret 1;",
    ] {
        let src = with_add(body);
        ok(&src);
        let diags = verified(&src, CrateCapPolicy::unrestricted());
        assert!(diags.is_empty(), "{body}: {diags:?}");
    }
    for body in [
        "if add(n) == 9 {ret n;} ret 1;",
        "if add(4) == 9 {ret n;} ret add(1);",
        "let arr: [i64; 10] = [0; 10]; ret arr[add(4)] +% n;",
        "while add(n) == 9 {ret n;} ret 1;",
        "while add(4) == 9 {n = 5;} ret n;",
    ] {
        reject(&with_add(body), "E_CLOSURE_ALIAS");
    }
}

#[test]
fn conflicting_write_is_reported_at_the_assignment() {
    let src = with_add("if add(4) != 9 || n != 9 {ret 1;}\nn = 5;\nlet _ = add(1); ret 0;");
    let err = check_closures(&parse(&src)).unwrap_err();
    assert!(err.starts_with("line 6:1: E_CLOSURE_ALIAS"), "{err}");
}

fn indexed_callback(helper: &str, body: &str, len: usize, prefix: &str) -> Vec<Diagnostic> {
    let src = format!(
        "{helper}
        fn main()->i64 {{
            let n:i64 = 5;
            let add = |x:i64{{0..=4}}| -> i64 {{ {body} }};
            let arr: [i64; {len}] = [0; {len}];
            {prefix}
            if arr[add(4)] == 0 && n == 9 {{ret 0;}}
            ret 1;
        }}"
    );
    ok(&src);
    verified(&src, CrateCapPolicy::unrestricted())
}

#[test]
fn local_mutable_results_use_only_bounds_valid_on_every_call() {
    reject(
        "fn main()->i64 {
            let k:i64 = 0;
            let add = |x:i64{0..=4}| -> i64 { k = k +% 1; ret k + x; };
            let arr: [i64; 10] = [0; 10];
            ret arr[add(4)];
        }",
        "E_INT_OVERFLOW",
    );
    let clamp = "fn clamp_i64(v:i64,lo:i64,hi:i64)->i64{lo..=hi} req lo<=hi {
        if v<lo {ret lo;} if v>hi {ret hi;} ret v;
    }";
    let bounded = "fn bounded(v:i64)->i64 ens 0<=ret && ret<=9 {
        if v<0 {ret 0;} if v>9 {ret 9;} ret v;
    }";
    for (helper, body) in [
        ("", "n = 5 + x; ret n;"),
        ("", "n = x; ret 5 + x;"),
        ("", "n = n +% 1; ret 5 + x;"),
        ("", "let y = 5 + x; n = n +% 1; ret y;"),
        ("", "n = n +% 1; let y = x; ret 5 + y;"),
        ("", "n = x; if x == 0 {ret 0;} ret 5 + 4;"),
        (clamp, "n = clamp_i64(n +% x, 0, 9); ret n;"),
        (clamp, "n = n +% x; ret clamp_i64(n, 0, 9);"),
        (bounded, "n = bounded(n +% x); ret n;"),
    ] {
        for prefix in ["", "let prior = add(4);"] {
            let diags = indexed_callback(helper, body, 10, prefix);
            assert!(diags.is_empty(), "{body}: {diags:?}");
        }
        let diags = indexed_callback(helper, body, 5, "");
        assert!(
            diags.iter().any(|d| d.code == "E_BOUNDS_UNPROVEN"),
            "{body}: {diags:?}"
        );
    }
    for (helper, body) in [
        ("", "n = n +% x; ret n;"),
        ("", "n = n +% 1; ret n +% x;"),
        ("", "let y = n; n = n +% 1; ret y;"),
        ("", "let y = x; n = n +% 1; y = n; ret y;"),
        ("", "n = x; if x == 4 {ret 10;} ret 0;"),
        ("", "n = 5 + x; n = n +% x; ret n;"),
        ("", "n = x; ret x - 1;"),
        (
            "fn clamp_i64(v:i64,lo:i64,hi:i64)->i64 {ret 13;}",
            "n = clamp_i64(n +% x, 0, 9); ret n;",
        ),
    ] {
        let diags = indexed_callback(helper, body, 10, "let prior = add(4);");
        assert!(
            diags.iter().any(|d| d.code == "E_BOUNDS_UNPROVEN"),
            "{body}: {diags:?}"
        );
    }
}

fn check_capture(src: &str, expected: Option<&str>) {
    ok(src);
    let diags = verified(src, CrateCapPolicy::unrestricted());
    assert_eq!(diags.first().map(|d| d.code), expected, "{src}: {diags:?}");
}

#[test]
fn conditional_capture_writes_respect_short_circuiting() {
    for (condition, expected) in [
        ("false && f(1)", None),
        ("true || f(2)", None),
        ("true && f(1)", Some("E_ASSERT_FAIL")),
        ("false || f(2)", Some("E_ASSERT_FAIL")),
        ("false && (true || f(1))", None),
        ("true && (false || f(1))", Some("E_ASSERT_FAIL")),
    ] {
        check_capture(&format!("fn main()->i64 {{let n=0; let f=|x:i64| {{n=x; ret true;}}; let b={condition}; assert(n==0); ret n;}}"), expected);
    }
}

#[test]
fn conditional_capture_read_precedes_the_mutable_call() {
    let source = |cond: &str| {
        format!("fn main()->i64 {{let s=1; let q=|d:i64| {{s=s +% d; ret s>0;}}; if {cond} {{ret s-3;}} ret 0;}}")
    };
    for cond in ["s>0 && q(2)", "s==0 || q(2)"] {
        check_capture(&source(cond), None);
    }
    for cond in ["s>0 && q(s)", "s==0 || q(s)", "q(s) && q(2)"] {
        reject(&source(cond), "E_CLOSURE_ALIAS");
    }
}

#[test]
fn local_capture_assignment_establishes_the_post_state() {
    let src = "fn cnt3()->i64 ens ret==3 {let n=0; let f=|x:i64{0..=10}| {n=x; ret true;}; let z=f(3); ret n;}";
    check_capture(src, None);
    check_capture(&src.replace("ret==3", "ret==4"), Some("E_POSTCOND_FAIL"));
}

#[test]
fn local_capture_increment_is_guarded_against_wraparound() {
    for update in ["n +%= 1", "n = n +% 1"] {
        check_capture(&format!("fn main()->i64 {{let n=0; let inc=|| {{{update};}}; inc(); inc(); let xs:[i64;3]=[5,6,7]; if xs[n]!=7 {{ret 1;}} ret 0;}}"), None);
        check_capture(&format!("fn main()->i64 {{let n=9223372036854775807; let inc=|| {{{update};}}; inc(); assert(n>0); ret n;}}"), Some("E_ASSERT_FAIL"));
    }
}

#[test]
fn closures_can_read_the_surviving_conditional_owner() {
    let mut client = String::from(
        "
        struct Buf { ptr: i64 }
        drop Buf(self) eff { mem, raw_mem } { mem.free(self.ptr, 8); }
    ",
    );
    for (name, ty, read, effects) in [
        ("buf", "Buf", "r.ptr", "mem, raw_mem"),
        ("string", "String", "string_len(r)", "mem"),
        ("vec", "Vec<i64>", "vec_len(r)", "mem"),
    ] {
        for (case, body) in [
            ("expr", "ret if c { a } else { b };"),
            ("assign", "let r = a; if !c { r = b; } ret r;"),
        ] {
            client.push_str(&format!(
                "
                fn pick_{name}_{case}(own a:{ty}, own b:{ty}, c:bool) -> {ty} eff {{ {effects} }} {{
                    {body}
                }}
                fn use_{name}_{case}(own a:{ty}, own b:{ty}, c:bool) -> i64 eff {{ {effects} }} {{
                    let r = pick_{name}_{case}(a, b, c);
                    let read = || {read};
                    ret read();
                }}
            "
            ));
        }
    }
    let program = crate::tests_p3::workspace(&[
        (
            "std-core",
            include_str!("../../../../std/word-std/crates/std-core/src/lib.word"),
        ),
        (
            "storage",
            include_str!("../../../../std/word-std/crates/std-alloc/src/lib.word"),
        ),
        (
            "collections",
            include_str!("../../../../std/word-std/crates/std-collections/src/lib.word"),
        ),
        ("client", &client),
    ]);
    let mut policy = CrateCapPolicy::unrestricted();
    policy
        .sealed
        .insert("storage".into(), ["raw_mem".into()].into());
    policy
        .model_sources
        .insert("collections".into(), ["storage".into()].into());
    let concrete = word_mono::elaborate_program_with(&program, |resolved| {
        checked_closure_plan_with_policy(resolved, &policy)
    })
    .unwrap();
    let mut verifier = Verifier::new(&concrete).with_cap_policy(policy);
    verifier.prepare();
    let mut diagnostics = verifier.preparation_diags.clone();
    let mut callers = 0;
    for (i, f) in concrete.functions.iter().enumerate() {
        if f.crate_name == "client" {
            callers += usize::from(f.name.starts_with("use_"));
            let mut cx = crate::UnitCx::new(&verifier.frozen);
            cx.verify_fn(crate::unit::UnitId::Function(i));
            diagnostics.extend(cx.diagnostics);
        }
    }
    assert_eq!(callers, 6);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
}

#[test]
fn parameterized_mutable_capture() {
    crate::tests_wave314::passes(
        "fn f()->i64 ens ret==2 {let n=0;let step=|v:i64| {n=n +% v;};step(1);step(1);ret n;}",
    );
}

#[test]
fn returned_mutable_capture() {
    crate::tests_wave314::passes("fn main()->i64 {let n=0;let inc=|d:i64{0..=10}| {n=n +% d;ret n;};let a=inc(3);assert(a==3);assert(n==3);ret 0;}");
}

#[test]
fn fixed_array_mutable_capture() {
    crate::tests_wave314::passes("fn f()->i64 ens ret==7 {let a=[0,0];let set=|v:i64| {a[0]=v;};set(7);assert(a[1]==0);ret a[0];}");
}

#[test]
fn capture_update_guards_and_wraparound() {
    let src = "fn f(b:bool)->i64 ens ret==1 {let n=0;let step=|v:i64| {n=n +% v;};step(1);ret n;}";
    for call in [
        "if b {step(1);}",
        "let i=0;while i<2 inv 0<=i && i<=2 dec 2-i {step(1);i=i+1;}",
        "step(2);",
    ] {
        check_capture(&src.replace("step(1);", call), Some("E_POSTCOND_FAIL"));
    }
    let overflow = src.replace("let n=0", "let n=9223372036854775807");
    check_capture(
        &overflow.replace("ret==1", "ret>0"),
        Some("E_POSTCOND_FAIL"),
    );
    check_capture(&overflow.replace("ret==1", "ret<0"), None);
    check_capture(
        &src.replace("n=n +% v;", "if v>1 {n=n +% v;}"),
        Some("E_POSTCOND_FAIL"),
    );
}

#[test]
fn indexed_capture_preserves_other_cells() {
    let src="fn f()->i64 ens ret==9 {let a=[1,2,3];let put=|i:i64{0..=2},v:i64| {a[i]=v;};put(1,9);assert(a[0]==1 && a[2]==3);ret a[1];}";
    check_capture(src, None);
    check_capture(&src.replace("ret==9", "ret==2"), Some("E_POSTCOND_FAIL"));
    check_capture(&src.replace("a[0]==1", "a[0]==9"), Some("E_ASSERT_FAIL"));
}

#[test]
fn multiple_capture_updates_and_order() {
    let src = "fn main()->i64 {let a=[1,2];let n=0;let f=|x:i64| {a[0] +%= x;n +%= 1;ret true;};
        let p=f(3);assert(p);assert(a[0]==4);assert(n==1);ret 0;}";
    check_capture(src, None);
    check_capture(&src.replace("n==1", "n==0"), Some("E_ASSERT_FAIL"));
    check_capture(&src.replace("a[0]==4", "a[0]==1"), Some("E_ASSERT_FAIL"));
    check_capture("fn main()->i64 {let a=[1,2];let n=0;let f=|x:i64| {n +%= x;a[0] +%= n;n +%= 1;a[1]=n;ret n;};
        let p=f(3);assert(p==4);assert(a[0]==4);assert(a[1]==4);assert(n==4);ret 0;}",None);
}

#[test]
fn chained_capture_updates() {
    let src =
        "fn test(c:bool) {let a=[0,2];let f=|x:i64| {a[0] +%= x;ret true;};CALL assert(a[0]==7);}";
    for call in [
        "let p=f(3) && f(4);assert(p);",
        "true && f(3); false || f(4);",
        "false && f(8);true || f(9);f(7);",
    ] {
        check_capture(&src.replace("CALL", call), None);
    }
    for n in [0, 7] {
        check_capture(
            &src.replace("CALL", "let p=c && f(7);")
                .replace("==7", &format!("=={n}")),
            Some("E_ASSERT_FAIL"),
        );
    }
    check_capture(
        &src.replace("CALL", "let p=false && f(7);")
            .replace("==7", "==0"),
        None,
    );
}

#[test]
fn capture_updates_in_arguments() {
    check_capture(
        "fn both(c:bool,d:bool)->bool ens ret==d {ret d;}
        fn test(c:bool) {let a=[0,2];let f=|x:i64| {a[0] +%= x;ret true;};
        let r=both(c,f(3));assert(r);assert(a[0]==3);}",
        None,
    );
}

#[test]
fn scalar_inout_writeback() {
    let src = "fn test(c:bool) {let x=1;let inout z=x;z=3;assert(x==3);}";
    check_capture(src, None);
    check_capture(&src.replace("z=3;", "if c {z=3;}"), Some("E_ASSERT_FAIL"));
    check_capture(&src.replace("x==3", "x==1"), Some("E_ASSERT_FAIL"));
}

#[test]
fn alias_diagnostics_name_the_borrowed_local_and_callback() {
    let err = check_closures(&parse(
        "fn test(n:i64) {let bump=|x:i64| {n=x;};n=1;bump(2);}",
    ))
    .unwrap_err();
    assert!(
        err.contains("E_CLOSURE_ALIAS: `n` aliases an active borrow by closure `bump`"),
        "{err}"
    );
    let err = check_closures(&parse(
        "fn copy(inout a:i64,view b:i64) {a=b;} fn test(n:i64) {let f=|| true;copy(n,n);}",
    ))
    .unwrap_err();
    assert!(
        err.contains("E_CLOSURE_ALIAS: `n` aliases an active borrow"),
        "{err}"
    );
}

#[test]
fn four_captures_and_target_return_in_argument() {
    check_capture(
        "fn keep(v:i64)->i64 ens ret==v {ret v;}
    fn test() {let a=[0,1];let n=2;let b=[3,4];let m=0;
        let f=|x:i64| {a[1] +%= x;n +%= x;b[0] -%= n;m=n;ret m;};
        let r=keep(f(3));assert(r==5);assert(a[1]==4);assert(n==5);assert(b[0]==-2);assert(m==5);}",
        None,
    );
    check_capture(
        "fn test() {let a=[1,2];let n=0;let f=|| {a[0] +%= 3;n +%= 1;ret n;};
        let r=f();assert(r==1);assert(a[0]==4);assert(n==1);}",
        None,
    );
}

#[test]
fn scalar_writeback_does_not_preserve_stale_facts() {
    let src="fn change(inout v:i64) {v=8;} fn test(c:bool) {let x=1;let inout z=x;z=3;NEXT assert(x==3);}";
    for next in [
        "change(z);",
        "if c {change(z);}",
        "let inout y=z;y=8;",
        "if c {z=8;}",
    ] {
        check_capture(&src.replace("NEXT", next), Some("E_ASSERT_FAIL"));
    }
    check_capture(&src.replace("NEXT", "z=4;z=3;"), None);
    check_capture(&src.replace("NEXT", "x=4;").replace("x==3", "x==4"), None);
}
