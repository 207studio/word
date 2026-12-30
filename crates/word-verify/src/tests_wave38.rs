use crate::{DiagCause, Verifier, VerifyReport};
use word_parse::{lexer::tokenize, parser::Parser};

fn parse(src: &str) -> word_ast::Program {
    Parser::new(tokenize(src).unwrap())
        .parse_program()
        .unwrap_or_else(|e| panic!("{e}\n{src}"))
}

fn verify(src: &str) -> VerifyReport {
    let program = word_mono::elaborate_program(&parse(src)).unwrap();
    Verifier::new(&program).verify_uncached()
}

fn passes(src: &str) {
    let report = verify(src);
    assert!(
        report.diagnostics.is_empty() && report.warnings.is_empty(),
        "{src}\n{:?}\n{:?}",
        report.diagnostics,
        report.warnings
    );
}

fn fails(src: &str, code: &str) -> crate::Diagnostic {
    let report = verify(src);
    report
        .diagnostics
        .iter()
        .find(|d| d.code == code)
        .unwrap_or_else(|| panic!("{src}\nexpected {code}, got {:?}", report.diagnostics))
        .clone()
}

#[test]
fn byte_wrapping_matches_executable_arithmetic() {
    for (op, actual, promoted) in [
        ("x +% y", 4, 260),
        ("y -% x", 16, -240),
        ("x *% y", 196, 2500),
        ("x +% 10", 4, 260),
        ("10 -% x", 16, -240),
        ("x *% (5+5)", 196, 2500),
        ("(x +% y) *% 250", 232, 1000),
    ] {
        let test = |n| {
            format!("fn test_check() -> i64 {{ let x:u8=250; let y:u8=10; assert({op} == {n}); ret 0; }}")
        };
        fails(&test(promoted), "E_ASSERT_FAIL");
        passes(&test(actual));
        passes(&format!(
            "fn f(x:u8,y:u8)->u8 req x==250 && y==10 ens ret=={actual} && ret=={op} {{ret {op};}}"
        ));
    }
    passes("fn f() {let x:u8=250; let y:u8=10; let z=(x +% y) *% x; assert(z==232);}");
    passes("fn f() {let x:u8=250; let y:i64=10; let wide=x +% y; assert(wide == 260); let large=x +% 256; assert(large == 506); assert(wrapping_add(262,-255) == 7);}");
}

#[test]
fn wrapping_contracts_retain_symbolic_width() {
    for op in ["+%", "-%", "*%"] {
        passes(&format!("fn f(x:u8,y:u8)->u8 ens ret==x {op} y {{ let z:u8=x {op} y; assert(z==x {op} y); ret z; }}"));
    }
    passes("fn f(x:u8,y:u8) req x +% y == 4 {assert(x +% y == 4);}");
    fails(
        "fn f(x:u8,y:u8) req x +% y == 4 {assert(x +% y == 260);}",
        "E_ASSERT_FAIL",
    );
    passes("fn f(x:u8,y:u8) req x +% y == 4 {assert(x+y==4 || x+y==260);}");
    passes("fn f(x:u8,y:u8) req x -% y == 16 {assert(x-y==16 || x-y== -240);}");
    passes("fn f(x:u8) req x>=128 {assert(x *% 2 == x*2-256);}");
    passes("fn f(x:u8) req x>=250 {assert(x +% 10 == x-246);}");
    passes("fn f(x:u8) { let i=0; while i<2 inv x +% 10 <= 255 && 0<=i && i<=2 dec 2-i {i+=1;} }");
    fails(
        "fn f(x:u8) -> i64 req x==250 ens ret==x +% 10 {ret 260;}",
        "E_POSTCOND_FAIL",
    );
    fails(
        "fn f(x:u8) req x +% 10 == 260 {} fn g() {f(250);}",
        "E_PRECOND_FAIL",
    );
}

#[test]
fn wrapping_uses_declared_integer_widths() {
    for (ty, high, low) in [
        ("i8", 127, -128),
        ("u16", 65535, 0),
        ("i16", 32767, -32768),
        ("u32", 4294967295, 0),
        ("i32", 2147483647, -2147483648),
        ("i64", i64::MAX, i64::MIN),
    ] {
        passes(&format!(
            "fn f() {{let x:{ty}={high}; assert(x +% 1 == {low}); assert(1 +% x == {low});}}"
        ));
    }
    passes("fn f() {let x:u64=0; let y:u64=x -% 1; assert(y +% 1 == 0);}");
}

const APPLY: &str = "fn ap<F: Fn(i64) -> i64>(f: F, x: i64) -> i64 { ret f(x); }";

fn check_generic_owner(body: &str) -> Result<(), String> {
    let src = format!(
        "fn run<F: FnMut() -> ()>(f: F) {{ f(); }}
         fn eval<F: FnMut() -> i64>(f: F) -> i64 {{ ret f(); }}
         fn change(inout x: i64) {{ x = 9223372036854775807; }}
         fn owner<T: Fn() -> i64>(cb: T, k: i64) -> i64 req k <= 3 {{ {body} }}
         fn main() -> i64 {{ ret 0; }}"
    );
    crate::check_closures(&parse(&src))
}

fn expect_capture_overflow(body: &str) {
    let error = check_generic_owner(body).expect_err(body);
    assert!(error.contains("E_INT_OVERFLOW"), "{body}\n{error}");
}

#[test]
fn generic_capture_after_fnmut_call() {
    expect_capture_overflow(
        "let mut_k = || { k = 9223372036854775807; }; mut_k(); let f = || k + 2; ret f();",
    );
}

#[test]
fn generic_capture_after_fnmut_in_loop() {
    expect_capture_overflow(
        "let i = 0; while i < 2 {
            let m = || { k = 9223372036854775807; }; m(); let f = || k + 2; f(); i += 1;
        } ret 0;",
    );
}

#[test]
fn generic_capture_after_fnmut_helper() {
    expect_capture_overflow(
        "let mut_k = || { k = 9223372036854775807; }; run(mut_k); let f = || k + 2; ret f();",
    );
}

#[test]
fn generic_capture_across_branches_and_loop_iterations() {
    for branch in [
        "if k == 0 { let m = || change(k); m(); }",
        "match k { 0 => { run(|| { k = 9223372036854775807; }); }, _ => {} }",
    ] {
        expect_capture_overflow(&format!("{branch} let f = || k + 2; ret f();"));
    }
    expect_capture_overflow(
        "let i = 0; while i < 2 {
            let f = || k + 2; f(); let m = || change(k); m(); i += 1;
        } ret 0;",
    );
}

#[test]
fn generic_capture_follows_expression_order() {
    let write = "eval(|| { k = 9223372036854775807; ret k; })";
    let read = "eval(|| k + 2)";
    expect_capture_overflow(&format!("ret {write} +% {read};"));
    check_generic_owner(&format!("ret {read} +% {write};")).unwrap();
}

fn check_capture_guard(body: &str) -> Result<(), String> {
    let src = format!(
        "fn set_max(inout x: i64) -> bool {{ x = 9223372036854775807; ret true; }}
         fn owner<T: Fn() -> i64>(cb: T, k: i64) -> i64 {{ {body} }}
         fn main() -> i64 {{ ret 0; }}"
    );
    crate::check_closures(&parse(&src))
}

#[test]
fn generic_capture_guard_with_condition_writes() {
    for mutation in [
        "(if true { k = 9223372036854775807; true } else { false })",
        "(match 0 { _ => { k = 9223372036854775807; true } })",
        "set_max(k)",
    ] {
        let body = format!("if k == 1 && {mutation} {{ let f = || k + 2; ret f(); }} ret 0;");
        let error = check_capture_guard(&body).expect_err(&body);
        assert!(error.contains("E_INT_OVERFLOW"), "{body}\n{error}");
    }
}

#[test]
fn generic_capture_guard_after_negated_condition_writes() {
    let cond = "k != 1 || (if true { k = 9223372036854775807; false } else { true })";
    for tail in [
        "else { let f = || k + 2; ret f(); }",
        "let f = || k + 2; ret f();",
    ] {
        let body = format!("if {cond} {{ ret 0; }} {tail}");
        let error = check_capture_guard(&body).expect_err(&body);
        assert!(error.contains("E_INT_OVERFLOW"), "{body}\n{error}");
    }
}

#[test]
fn generic_capture_guard_without_condition_writes() {
    check_capture_guard("if k == 1 { let f = || k + 2; ret f(); } ret 0;").unwrap();
    check_capture_guard("if k != 1 { ret 0; } let f = || k + 2; ret f();").unwrap();
}

#[test]
fn generic_capture_after_method_calls() {
    for (call, mutates) in [
        ("(k).reset()", true),
        ("(0).set(k)", true),
        ("(k).read()", false),
    ] {
        let src = format!(
            "impl i64 {{
                fn reset(inout self) {{ self = 9223372036854775807; }}
                fn set(view self, inout x: i64) {{ x = 9223372036854775807; }}
                fn read(view self) -> i64 {{ ret self; }}
            }}
            fn owner<T: Fn() -> i64>(cb: T, k: i64) -> i64 req k <= 3 {{
                {call}; let f = || k + 2; ret f();
            }}"
        );
        let result = crate::check_closures(&parse(&src));
        if mutates {
            let error = result.expect_err(&src);
            assert!(error.contains("E_INT_OVERFLOW"), "{src}\n{error}");
        } else {
            result.unwrap();
        }
    }
}

#[test]
fn generic_capture_after_read_only_closure() {
    check_generic_owner("let read_k = || k; let f = || k + 2; ret f();").unwrap();
}

#[test]
fn generic_capture_after_shadowed_writes() {
    for inner in [
        "|k: i64| { k = 9223372036854775807; ret k; }; inner(k);",
        "|| { let k = 0; k = 9223372036854775807; ret k; }; inner();",
    ] {
        check_generic_owner(&format!("let inner = {inner} let f = || k + 2; ret f();")).unwrap();
    }
}

#[test]
fn closure_capture_before_reassignment() {
    let source = |prefix: &str, suffix: &str| {
        format!("{APPLY} fn g(view xs:Slice<i64>)->i64 req xs.len==3 {{let k=2; {prefix} let cb=|v:i64| xs[k]; {suffix} ret ap(cb,0);}}")
    };
    passes(&source("", "k=1000;"));
    fails(&source("k=1000;", ""), "E_SLICE_BOUNDS");
    fails(&source("if xs.len==3 {k=1000;}", ""), "E_SLICE_BOUNDS");
    passes("fn g()->i64 {let n=1; let f=move || 10/n; n=2; ret f();}");
    fails(
        "fn g()->i64 {let n=1; n=0; let f=move || 10/n; ret f();}",
        "E_DIV_BY_ZERO",
    );
    fails("fn g(view xs:Slice<i64>) req xs.len==3 {let k=2; let i=0; while i<2 { let cb=|v:i64| xs[k]; cb(0); k=1000; i+=1; }}","E_SLICE_BOUNDS");
    fails("fn change(inout k:i64) {k=1000;} fn g(view xs:Slice<i64>) req xs.len==3 {let k=2; change(k); let cb=|v:i64| xs[k]; cb(0);}","E_SLICE_BOUNDS");
}

#[test]
fn captured_length_aliases_are_snapshots() {
    for len in ["s.len", "slice.len(s)"] {
        let src = format!("{APPLY} fn g(view s:Slice<i64>)->i64 req s.len==3 {{let n={len}; let cb=|x:i64| n+2; n=9223372036854775807; ret ap(cb,0);}}");
        passes(&src);
        fails(
            &src.replace("let cb=", "n=9223372036854775807; let cb="),
            "E_INT_OVERFLOW",
        );
    }
}

#[test]
fn closure_counterexample_requires_reachable_capture_and_argument() {
    let d = fails(
        &format!("{APPLY} fn g(m:i64,k:i64)->i64 {{ret ap(|y| m/k,1);}}"),
        "E_DIV_BY_ZERO",
    );
    assert_eq!(d.cause, DiagCause::UnconfirmedCounterexample, "{d:?}");
    assert!(d.counterexample.is_none(), "{d:?}");
    assert!(
        d.message.contains("`k`") && !d.message.contains("__capture_"),
        "{d:?}"
    );
}

#[test]
fn callback_shadowing_does_not_hide_real_recursion() {
    let src = format!("{APPLY} fn f(n:i64)->i64 {{ret ap(|v:i64| v +% 1,n);}}");
    assert!(crate::recursive_functions(&parse(&src)).is_empty());
    passes(&src);
    let local = "fn f()->i64 {let f=|| 1; ret f();}";
    assert!(crate::recursive_functions(&parse(local)).is_empty());
    passes(local);
    for src in [
        "fn f()->i64 {ret f();}",
        "fn f(b:bool)->i64 {if b {let f=|| 1; ret f();} ret f(b);}",
    ] {
        assert!(crate::recursive_functions(&parse(src)).contains("f"));
        fails(src, "E_RECURSION_NON_TOTAL");
    }
}

#[test]
fn helper_with_ens_unfolds_in_match() {
    let src = "fn h(x:i64)->i64 req 0<=x && x<=1000 ens ret==x/100 {ret x/100;}
        enum Res { Ok(i64), Err }
        fn f(a:i64)->Res req 0<=a && a<=1000
            ens match ret {Res::Ok(v)=>v==h(a) && v<=a, Res::Err=>true}
        {ret Res::Ok(a/100);}";
    passes(src);
    passes(&src.replace("ens ret==x/100", ""));
    fails(&src.replace("Ok(a/100)", "Ok(a/10)"), "E_POSTCOND_FAIL");
    fails(
        &src.replace("ens ret==x/100", "ens ret==0"),
        "E_POSTCOND_FAIL",
    );
    assert!(!verify(&src.replace("a<=1000", "a<=2000"))
        .diagnostics
        .is_empty());
}

#[test]
fn inout_array_loop_replay_finds_first_invalid_store() {
    for body in [
        "for i in 0..=5 {a[i]=i;}",
        "let i=0; while i<=5 {a[i]=i; i=i+1;}",
    ] {
        let src = format!("fn f(inout a:[i64;5]) {{ {body} }}");
        let d = fails(&src, "E_BOUNDS_UNPROVEN");
        assert_eq!(d.classification(), "counterexample", "{d:?}");
        assert_eq!(d.counterexample, Some([("i".into(), 5)].into()));
        passes(&src.replace("=5 {", "=4 {"));
    }
}

#[test]
fn extern_disjunctions_and_inout_fields() {
    passes(include_str!("../../../examples/ffi_sqlite3/src/main.word"));
    passes(r#"extern "C" fn open(inout db:i64)->i32 ens ret==0 || db==0 eff {ffi};"#);
    passes(
        r#"struct Db {ptr:i64} extern "C" fn open(inout db:Db)->i32 ens ret!=0 || db.ptr!=0 ens ret==0 eff {ffi};"#,
    );
    fails(
        r#"extern "C" fn open(inout db:i64)->i32 ens ret==0 || db==0 ens ret!=0 && db!=0 eff {ffi};"#,
        "E_EXTERN_ENS_UNSAT",
    );
    for ens in ["(ret & 1)==1 && ret%2==0", "7%ret==0 && 1<ret && ret<7"] {
        let report = verify(&format!(
            r#"extern "C" fn test()->i64 ens {ens} eff {{ffi}};"#
        ));
        assert!(report.diagnostics.is_empty());
        assert_eq!(report.warnings.len(), 1);
        assert_eq!(report.warnings[0].code, "W_EXTERN_ENS_UNKNOWN");
    }
}

#[test]
fn deduplication_and_suppression_are_local_to_the_function() {
    let src = "fn mutate(view a:[i64;2]) {a[0]=1; a[1]=1;}
        fn bad(x:i64) -> i64 req x % -1 == 0 ens ret==1 {ret 0;}
        fn other()->i64 ens ret==1 {ret 0;}";
    let errors = verify(src).diagnostics;
    let codes = |name: &str| {
        errors
            .iter()
            .filter(|d| d.function == name)
            .map(|d| d.code)
            .collect::<Vec<_>>()
    };
    assert_eq!(
        codes("mutate"),
        ["E_VIEW_MUTATE", "E_VIEW_MUTATE"],
        "{errors:?}"
    );
    assert_eq!(codes("bad"), ["E_CONTRACT_UNDECIDABLE"], "{errors:?}");
    assert_eq!(codes("other"), ["E_POSTCOND_FAIL"], "{errors:?}");
}

#[test]
fn loop_replay_preserves_wrapped_byte_indices() {
    let src="fn f(inout a:[i64;5]) {let x:u8=250; let y:u8=10; let i=0; while i<1 {let index=x +% y; a[index]=i; i+=1;}}";
    let d = fails(&src.replace("y:u8=10", "y:u8=11"), "E_BOUNDS_UNPROVEN");
    assert_eq!(d.classification(), "counterexample", "{d:?}");
    assert_eq!(d.counterexample, Some([("index".into(), 5)].into()));
    assert!(!verify(src)
        .diagnostics
        .iter()
        .any(|d| d.classification() == "counterexample"));
}

#[test]
fn spec_only_unfolding_respects_modular_contracts_and_cache() {
    let src = "fn h(x:i64)->i64 req 0<=x && x<=1000 ens ret>=0 {ret x/100;}
        fn f(a:i64)->i64 req 0<=a && a<=1000 ens ret==h(a) {ret a/100;}";
    let before = verify(src);
    assert!(before.diagnostics.is_empty(), "{:?}", before.diagnostics);
    let after = verify(&src.replace("x/100", "x/10"));
    assert!(
        after
            .diagnostics
            .iter()
            .any(|d| d.code == "E_POSTCOND_FAIL" && d.function == "f"),
        "{:?}",
        after.diagnostics
    );
    assert_ne!(before.proof_hashes["f"], after.proof_hashes["f"]);
    let call = src
        .replace("ret==h(a)", "ret==a/100")
        .replace("ret a/100;", "ret h(a);");
    fails(&call, "E_POSTCOND_FAIL");
}

#[test]
fn snapshot_proofs_track_prior_writes_and_lexical_guards() {
    passes("fn f(n:i64)->i64 {if n!=0 {let cb=|| 10/n; n=0; ret cb();} ret 1;}");
    passes("fn f()->i64 {let n=2; let k=n; n=0; let cb=|| 10/k; ret cb();}");
    passes("fn f()->i64 {let n=0; n=2; let cb=|| 10/n; ret cb();}");
    fails(
        "fn f(view xs:Slice<i64>) req xs.len==3 {
        let k=2; let i=0; while i<2 {k=1000; let cb=|| xs[k]; cb(); i+=1;}
    }",
        "E_SLICE_BOUNDS",
    );
    fails(
        "fn f(n:i64)->i64 req n!=0 {n=0; let cb=|| 10/n; n=1; ret cb();}",
        "E_DIV_BY_ZERO",
    );
}

fn expect_closure_overflow(src: &str) {
    let error = crate::check_closures(&parse(src)).expect_err(src);
    assert!(error.contains("E_INT_OVERFLOW"), "{src}\n{error}");
}

#[test]
fn helper_const_does_not_constrain_template_parameter() {
    expect_closure_overflow(
        "const X: i64 = 1;
        fn ok() -> bool { ret X <= 3; }
        fn check_param<T: Fn() -> i64>(cb: T, X: i64) -> i64 {
            if ok() {
                let f = || X + 2;
                ret f();
            }
            ret 0;
        }",
    );
}

#[test]
fn helper_const_does_not_strengthen_monomorphic_precondition() {
    passes(
        "const X: i64 = 1;
        fn ok() -> bool { ret X > 0; }
        fn apply<F: Fn() -> i64>(f: F) -> i64 { ret f(); }
        fn safe_param(X: i64) -> i64 req X >= 0 && X <= 10 {
            if ok() {
                let f = || X + 1;
                ret apply(f);
            }
            ret 0;
        }",
    );
}

#[test]
fn helper_const_does_not_constrain_shadowing_local() {
    expect_closure_overflow(
        "const X: i64 = 1;
        fn ok() -> bool { ret X <= 3; }
        fn check_local<T: Fn() -> i64>(cb: T, n: i64) -> i64 {
            let X = n;
            if ok() {
                let f = || X + 2;
                ret f();
            }
            ret 0;
        }",
    );
}

#[test]
fn closure_refinement_subject_is_distinct_from_parameter_v() {
    let src = "fn check_subject<T: Fn() -> i64>(cb: T, v: i64, x: i64{v <= 3}) -> i64 {
        let n = v;
        let f = || n + 2;
        ret f();
    }";
    expect_closure_overflow(src);
    crate::check_closures(&parse(&src.replace("let n = v", "let n = x"))).unwrap();
}

#[test]
fn closure_range_upper_bound_refers_to_parameter_v() {
    let src = "fn check_range<T: Fn() -> i64>(cb: T, v: i64, x: i64{0..v}) -> i64 {
        let a = x;
        let b = v;
        let f = || (a + 1) +% b;
        ret f();
    }";
    crate::check_closures(&parse(src)).unwrap();
    expect_closure_overflow(&src.replace("(a + 1) +% b", "(b + 1) +% a"));
}

#[test]
fn closure_helper_substitutes_only_formal_parameters() {
    crate::check_closures(&parse(
        "fn small(y: i64) -> bool { ret y <= 3; }
        fn ok(x: i64) -> bool { ret small(x); }
        fn safe_nested<T: Fn() -> i64>(cb: T, n: i64) -> i64 {
            if ok(n) {
                let f = || n + 2;
                ret f();
            }
            ret 0;
        }",
    ))
    .unwrap();
}

#[test]
fn repeated_undecidable_contracts_do_not_mask_other_functions() {
    let src = "fn f(x:i64,b:bool)->i64 ens ret<=x%-1 {if b {ret x;} ret 0;}
        fn g(x:i64) req x%-1==0 {assert(x==1);}
        fn h(x:i64) {assert(x==1);}";
    let errors = verify(src).diagnostics;
    for name in ["f", "g"] {
        let codes: Vec<_> = errors
            .iter()
            .filter(|d| d.function == name)
            .map(|d| d.code)
            .collect();
        assert_eq!(codes, ["E_CONTRACT_UNDECIDABLE"], "{errors:?}");
    }
    assert!(
        errors.iter().any(|d| d.function == "h"
            && d.code == "E_ASSERT_FAIL"
            && d.cause == DiagCause::RealCounterexample),
        "{errors:?}"
    );
}

#[test]
fn extern_branches_must_cover_every_permitted_input() {
    let src = r#"extern "C" fn pick(n:i64, inout db:i64)->i32
        ens (n<0 && ret==0 && db==0) || (n>=0 && ret==1 && db==old(db)) eff {ffi};"#;
    passes(src);
    fails(&src.replace("n>=0", "n>0"), "E_EXTERN_ENS_UNSAT");
}

#[test]
fn wrapping_contracts_at_calls_use_formal_parameter_types() {
    let src = "fn add(x:u8,y:u8)->u8 req x +% y == 4 ens ret==x +% y {ret x +% y;}
        fn f()->i64 {let a:i64=250; let b:i64=10; let n=add(a,b); assert(n==4); ret n;}";
    passes(src);
    fails(&src.replace("b:i64=10", "b:i64=11"), "E_PRECOND_FAIL");
    fails(
        &src.replace("assert(n==4)", "assert(n==260)"),
        "E_ASSERT_FAIL",
    );
}
