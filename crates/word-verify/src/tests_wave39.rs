use crate::{DiagCause, Diagnostic, Verifier, VerifyReport};
use word_parse::{lexer::tokenize, parser::Parser};

fn verify(src: &str) -> VerifyReport {
    let ast = Parser::new(tokenize(src).unwrap()).parse_program().unwrap();
    let program = word_mono::elaborate_program(&ast).unwrap();
    let report = Verifier::new(&program).verify_uncached();
    for d in &report.diagnostics {
        if d.classification() == "solver_incomplete" {
            assert!(d.counterexample.is_none(), "{src}\n{d:?}");
        }
    }
    report
}

fn passes(src: &str) {
    let r = verify(src);
    assert!(
        r.diagnostics.is_empty() && r.warnings.is_empty(),
        "{src}\n{r:?}"
    );
}

fn fails(src: &str, code: &str) -> Diagnostic {
    let r = verify(src);
    assert_eq!(r.diagnostics.len(), 1, "{src}\n{r:?}");
    let d = r.diagnostics.into_iter().next().unwrap();
    assert_eq!(d.code, code, "{src}\n{d:?}");
    d
}

#[test]
fn nonlinear_extern_witnesses_are_existential() {
    for ens in [
        "ret*ret==n*n",
        "ret*ret+ret==n*n+n",
        "ret*ret*ret==n*n*n",
        "ret*n==n",
        "0<=ret && ret<=1000 && ret*ret<=n && (ret+1)*(ret+1)>n",
    ] {
        let req = if ens.starts_with('0') {
            "0<=n && n<=1000000"
        } else {
            "1<=n && n<1000"
        };
        let src = format!(r#"extern "C" fn f(n:i64)->i64 req {req} ens {ens} eff {{ffi}};"#);
        let r = verify(&src);
        assert!(
            r.diagnostics.is_empty() && r.warnings.len() == 1,
            "{src}\n{r:?}"
        );
        assert_eq!(r.warnings[0].code, "W_EXTERN_ENS_UNKNOWN");
    }
}

#[test]
fn impossible_extern_results_still_fail() {
    for ens in [
        "ret==1 && ret==2",
        "ret==n*n && ret<10000",
        "ret==n/2 && ret+ret==n",
        "ret==1/0",
    ] {
        fails(
            &format!(r#"extern "C" fn f(n:i64)->i64 req 1<=n && n<=200 ens {ens} eff {{ffi}};"#),
            "E_EXTERN_ENS_UNSAT",
        );
    }
}

#[test]
fn quotient_and_remainder_unfold() {
    for op in ["%3", "/10"] {
        passes(&format!(
            "fn m(q:i64)->i64 req 0<=q && q<=100 {{ret q{op};}}
        fn f(x:i64)->i64 req 0<=x && x<=100 ens ret==x{op} {{ret m(x);}}"
        ));
    }
}

#[test]
fn opaque_results_cannot_confirm_violations() {
    let helper = "fn m(q:i64)->i64 {let t=q%3; ret t;}";
    for (caller, code) in [
        (
            "fn f(x:i64)->i64 ens ret==x%3 {ret m(x);}",
            "E_POSTCOND_FAIL",
        ),
        ("fn f(x:i64) {let v=m(x); assert(v==x%3);}", "E_ASSERT_FAIL"),
    ] {
        let d = fails(&format!("{helper} {caller}"), code);
        assert_eq!(d.cause, DiagCause::UnconfirmedCounterexample, "{d:?}");
        assert!(d.counterexample.is_none());
    }
}

#[test]
fn unreachable_loop_models_are_private() {
    let r = verify(
        "fn f()->i64 ens ret==1 {
        let total=0; let i=0;
        while i<1 inv 0<=i && i<=1 && i<=total inv 0<=total && total<=2 dec 1-i {
            total=1+i%2; i+=1;
        }
        ret total;
    }",
    );
    assert!(
        r.diagnostics
            .iter()
            .any(|d| d.classification() == "solver_incomplete"),
        "{r:?}"
    );
}

#[test]
fn narrowing_explains_wrapping() {
    for ty in ["u8", "i8", "u16", "i16", "u32", "i32"] {
        let d = fails(&format!("fn f(x:i64)->{ty} {{ret x;}}"), "E_INT_OVERFLOW");
        let cast = fails(
            &format!("fn f(x:i64)->{ty} {{ret x as {ty};}}"),
            "E_CAST_RANGE",
        );
        assert!(cast.hint().contains("+%"), "{cast:?}");
        for op in ["+%", "-%", "*%"] {
            assert!(d.hint().contains(op), "{d:?}");
        }
    }
}

#[test]
fn min_and_max_replay() {
    for builtin in ["min", "max"] {
        let d = fails(
            &format!(
                "fn bad(q:i64)->i64 req 0<=q && q<=100 ens ret<=10 {{ret {builtin}(q,2)*10;}}"
            ),
            "E_POSTCOND_FAIL",
        );
        assert_eq!(d.cause, DiagCause::RealCounterexample, "{d:?}");
        let q = d.counterexample.unwrap()["q"];
        assert!((0..=100).contains(&q) && (builtin == "max" || q >= 2));
    }
}

#[test]
fn tuple_payloads_bind_each_field() {
    let src = "enum Pair { Split(i64,i64), Empty }
    fn f(n:i64)->Pair req 0<=n && n<=100
    ens match ret { Pair::Split(a,b)=>a+b==n, Pair::Empty=>true }
    {ret Pair::Split(n/2,n-n/2);}";
    passes(src);
    fails(&src.replace("n-n/2", "n"), "E_POSTCOND_FAIL");
    passes(&src.replace("a+b==n", "a==n/2 && b==n-n/2"));
}

#[test]
fn tuple_payloads_use_the_outer_scope_for_all_fields() {
    let src = "enum Pair { Both(i64, i64), Empty }
        fn verify_says_true(x: i64) -> i64 req x == 5
        ens match Pair::Both(10, x) { Pair::Both(x, y) => y == 10, Pair::Empty => false }
        { ret 0; }";
    fails(src, "E_POSTCOND_FAIL");
    passes(&src.replace("y == 10", "x == 10 && y == 5"));
    let boolean = "enum Pair { Both(i64, bool), Empty }
        fn check(x: i64) -> i64 req x == 5
        ens match Pair::Both(10, x == 5) { Pair::Both(x, y) => x == 10 && y, Pair::Empty => false }
        { ret 0; }";
    passes(boolean);
    fails(&boolean.replace("&& y", "&& !y"), "E_POSTCOND_FAIL");
}

#[test]
fn tuple_payloads_use_nested_patterns() {
    let src = "enum Pair { Both((i64, i64), i64), Empty }
        fn check(x: i64) -> i64 req x == 5
        ens match Pair::Both((10, 20), x) { Pair::Both((x, z), y) => y == 10, Pair::Empty => false }
        { ret 0; }";
    fails(src, "E_PROOF_TYPE");
}

#[test]
fn match_helper_witness_hides_smt_temporaries() {
    let d = fails(
        "fn f(x: i64) -> i64 { ret match x { 0 => 99, _ => 20 }; }
         fn caller() -> i64 ens ret == 10 { ret f(0); }",
        "E_POSTCOND_FAIL",
    );
    assert_eq!(d.cause, DiagCause::RealCounterexample, "{d:?}");
    assert!(
        d.counterexample
            .iter()
            .flat_map(|w| w.keys())
            .all(|key| !key.starts_with('$')),
        "{d:?}"
    );
}

#[test]
fn scalar_matches_use_first_matching_arm() {
    for src in [
        "fn f(n:i64)->i64 ens match ret {0=>n==0,1=>n==1,_=>n!=0 && n!=1} {ret n;}",
        "fn f(n:bool)->bool ens match ret {true=>n,false=>!n} {ret n;}",
    ] {
        passes(src);
        fails(
            &src.replace(
                "ret n;",
                if src.contains("bool") {
                    "ret false;"
                } else {
                    "ret 0;"
                },
            ),
            "E_POSTCOND_FAIL",
        );
    }
}

#[test]
fn scalar_patterns_require_exhaustive_typed_arms() {
    for arms in ["0=>true", "true=>true,_=>false"] {
        fails(
            &format!("fn f(x:i64)->i64 ens match ret {{{arms}}} {{ret x;}}"),
            "E_PROOF_TYPE",
        );
    }
}

#[test]
fn branching_helpers_are_pure() {
    for body in ["match q {0=>7,_=>9}", "if q==0 {7} else {9}"] {
        let src=format!("fn h(q:i64)->i64 {{ret {body};}} fn f(x:i64)->i64 ens ret==h(x) {{if x==0 {{ret 7;}} ret 9;}}");
        passes(&src);
        fails(&src.replace("ret 9;", "ret 8;"), "E_POSTCOND_FAIL");
        passes(&format!("fn h(q:i64)->i64 {{ret {body};}} fn f(x:i64) req h(x)==7 {{assert(x==0); assert(h(x)==7);}}"));
    }
}

#[test]
fn enum_helper_keeps_payload_and_caller_bindings_distinct() {
    let src = "enum Item { Value(i64), Empty }
        fn read(view item:Item, fallback:i64)->i64 {ret match item {Item::Value(x)=>x,Item::Empty=>fallback};}
        fn f(x:i64)->Item ens read(ret,x)==x {ret Item::Value(x);}";
    passes(src);
    fails(&src.replace("Value(x);", "Value(0);"), "E_POSTCOND_FAIL");
}

#[test]
fn helper_shape_has_its_own_diagnostic() {
    for body in ["let a=x; ret a;", "let a=0; while a<x {a+=1;} ret a;"] {
        let d = fails(
            &format!("fn h(x:i64)->i64 {{{body}}} fn f(x:i64)->i64 ens ret==h(x) {{ret x;}}"),
            "E_PROOF_PURITY",
        );
        assert_eq!(
            d.message,
            "contract helper 'h' must be a single pure return expression or ghost fn"
        );
    }
}

#[test]
fn collection_slice_error_describes_ownership() {
    for ty in ["Seq<Slice<i64>>", "Map<i64,Slice<i64>>"] {
        let init = if ty.starts_with("Seq") {
            "seq_empty"
        } else {
            "map_empty"
        };
        let d = fails(
            &format!("fn f() {{ghost let items: {ty} = {init}();}}"),
            "E_PROOF_TYPE",
        );
        assert!(
            d.message.contains("borrowed Slice<T>") && d.message.contains("owned"),
            "{d:?}"
        );
    }
}
