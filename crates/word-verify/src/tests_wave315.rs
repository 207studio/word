use crate::tests_wave314::{error, passes, verify};

const CB: &str = "let cb=|v:i64| -> i64 {ret 100/k;};";
const AVG: &str = "fn avg(t:i64,n:i64)->i64 req n>0 ens (0<=t && t<=n*100) ==> ret<=100 {ret t/n;}";
const CMD: &str =
    "enum Cmd {Add(i64,i64),Remove(i64)} fn make_add(sku:i64,q:i64)->Cmd {ret Cmd::Add(sku,q);}";
const SIZE: &str = "fn a1()->i64 {ret mem.size_of::<(i64,i64)>();} fn f()->i64 ens ret==a1() {assert(a1()==16);ret 16;}";

#[test]
fn disjoint_signs() {
    for guard in ["k<0 || k>0", "k>0 || k<0"] {
        let req = format!(
            "fn f(k:i64,y:i64)->i64 req ({guard}) && y>= -100 && y<=100 {{ {CB} ret cb(y); }}"
        );
        let branch = format!("fn f(k:i64,y:i64)->i64 {{if {guard} {{ {CB} ret cb(y); }} ret 0;}}");
        for src in [req, branch] {
            passes(&src);
            error(&src.replace("k<0", "k<=0"), "E_DIV_BY_ZERO");
            error(&src.replace("k>0", "y>0"), "E_DIV_BY_ZERO");
        }
    }
}

#[test]
fn joined_capture() {
    let src="fn f(flag:bool,a:i64,b:i64)->i64 {let k:i64=0; if flag {k=3;} else {k=4;} let cb=|x:i64{0..=10}| -> i64{3..=14} {ret k+x;}; ret cb(5);}";
    passes(src);
    passes(
        &src.replace("a:i64,b:i64", "a:i64{3..=4},b:i64{3..=4}")
            .replace("k=3", "k=a")
            .replace("k=4", "k=b"),
    );
    error(&src.replace("..=14", "..=13"), "E_CLOSURE_RANGE");
    let bad = src.replace("k=4", "k=b").replace("{3..=14}", "");
    error(&bad, "E_INT_OVERFLOW");
    error(&bad.replace("k=b;", "k=b; let k=4;"), "E_INT_OVERFLOW");
}

#[test]
fn guarded_calls() {
    let src = format!("fn f(k:i64,x:i64)->i64 {{if k==0 {{rt.trap();}} {CB} ret cb(x);}}");
    passes(&src);
    error(&src.replace("k==0", "k==1"), "E_DIV_BY_ZERO");
    let helper=format!("fn guard_nz(k:i64) ens k!=0 {{if k==0 {{rt.trap();}}}} fn f(k:i64,x:i64)->i64 {{guard_nz(k); {CB} ret cb(x);}}");
    passes(&helper);
    error(
        &helper.replace("guard_nz(k);", "guard_nz(x);"),
        "E_DIV_BY_ZERO",
    );
    let dead = format!("fn f(k:i64,x:i64)->i64 {{ {CB} if false {{ret cb(x);}} ret 0;}}");
    passes(&dead);
    passes(
        &dead
            .replace("|v:i64|", "|v:i64{0..=10}|")
            .replace("cb(x)", "cb(1)"),
    );
    error(&dead.replace("if false", "if true"), "E_DIV_BY_ZERO");
    error(&dead.replace("ret 0;", "ret cb(x);"), "E_DIV_BY_ZERO");
}

#[test]
fn division_magnitude() {
    let src="fn f(k:i64,y:i64)->i64 req k!=0 && y>= -100 && y<=100 {let cb=|v:i64| -> i64 {ret 100/k+y;};ret cb(y);}";
    passes(src);
    error(
        &src.replace("y<=100", "y<=9223372036854775807"),
        "E_INT_OVERFLOW",
    );
    let signed =
        "fn f(a:i64,k:i64)->i64 req k!=0 && k!= -1 {let cb=|v:i64| -> i64 {ret a/k;};ret cb(0);}";
    passes(signed);
    error(&signed.replace(" && k!= -1", ""), "E_DIV_BY_ZERO");
    let range="fn f(a:i64,k:i64)->i64 req k!=0 && a>= -120 && a<=100 ens ret>= -120 && ret<=120 {ret a/k;}";
    passes(range);
    error(&range.replace("ret<=120", "ret<=119"), "E_POSTCOND_FAIL");
    error(
        "fn f(a:i64,k:i64)->i64 req k!=0 {ret a/k;}",
        "E_DIV_BY_ZERO",
    );
}

#[test]
fn conditional_quotient() {
    passes(AVG);
    error(&AVG.replace("ret<=100", "ret<=99"), "E_POSTCOND_FAIL");
    let both = AVG
        .replace("0<=t", "0<=t && 3*n<=t")
        .replace("ret<=100", "(3<=ret && ret<=100)");
    passes(&both);
    error(&both.replace("3<=ret", "4<=ret"), "E_POSTCOND_FAIL");
    error(
        &AVG.replace(" {ret", " ens ret<=100 {ret"),
        "E_POSTCOND_FAIL",
    );
}

#[test]
fn concrete_layout_helpers() {
    passes(SIZE);
    passes(&SIZE.replace("(i64,i64)", "i64").replace("16", "8"));
    error(&SIZE.replace("==16", "==8"), "E_ASSERT_FAIL");
    error(&SIZE.replace("ret 16", "ret 8"), "E_POSTCOND_FAIL");
    let impure = SIZE.replace("a1()->i64", "a1()->i64 eff {mem}");
    assert!(verify(&impure)
        .diagnostics
        .iter()
        .any(|d| d.code == "E_PROOF_PURITY"));
}

#[test]
fn tuple_layout_equality() {
    let src="fn pair()->(i64,i64) ens ret==(mem.size_of::<i64>(),mem.size_of::<(i64,i64)>()) {ret (8,16);}";
    passes(src);
    error(&src.replace("(8,16)", "(16,8)"), "E_POSTCOND_FAIL");
}

#[test]
fn constructor_definition() {
    for call in [
        "assert(make_add(7,3)==Cmd::Add(7,3));",
        "let c=make_add(7,3);assert(c==Cmd::Add(7,3));",
    ] {
        let src = format!("{CMD} fn f() {{ {call} }}");
        passes(&src);
        error(&src.replace("Add(7,3)", "Add(3,7)"), "E_ASSERT_FAIL");
        error(&src.replace("Add(7,3)", "Remove(7)"), "E_ASSERT_FAIL");
    }
}

#[test]
fn vector_length_witness() {
    let client = "
        fn good()->i64 eff {mem} {
            let v:Vec<i64> = vec_new();
            v.push(10);
            ret v.get(0);
        }
        fn bad()->i64 eff {mem} {
            let v:Vec<i64> = vec_new();
            v.push(10);
            let x = v.get(7);
            ret x;
        }";
    let program = crate::tests_p3::workspace(&[
        (
            "std-core",
            include_str!("../../../std/word-std/crates/std-core/src/lib.word"),
        ),
        (
            "storage",
            include_str!("../../../std/word-std/crates/std-alloc/src/lib.word"),
        ),
        (
            "collections",
            include_str!("../../../std/word-std/crates/std-collections/src/lib.word"),
        ),
        ("client", client),
    ]);
    let p = word_mono::elaborate_program(&program).unwrap();
    let mut policy = crate::CrateCapPolicy::unrestricted();
    policy
        .sealed
        .insert("storage".into(), ["raw_mem".into()].into());
    policy
        .model_sources
        .insert("collections".into(), ["storage".into()].into());
    let d = crate::Verifier::new(&p)
        .with_cap_policy(policy)
        .verify_uncached()
        .diagnostics;
    assert_eq!(d.len(), 1, "{d:?}");
    assert_eq!(d[0].function, "bad");
    assert_eq!(d[0].code, "E_PRECOND_FAIL");
    assert_eq!(d[0].cause, crate::DiagCause::RealCounterexample, "{d:?}");
    let w = d[0].counterexample.as_ref().unwrap();
    assert_eq!((w["index"], w["len"], w["v.len"]), (7, 1, 1));
}
