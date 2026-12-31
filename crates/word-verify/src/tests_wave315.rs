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
    let d = vectors(client, false);
    assert_eq!(d.len(), 1, "{d:?}");
    assert_eq!(d[0].function, "bad");
    assert_eq!(d[0].code, "E_PRECOND_FAIL");
    assert_eq!(d[0].cause, crate::DiagCause::RealCounterexample, "{d:?}");
    let w = d[0].counterexample.as_ref().unwrap();
    assert_eq!((w["index"], w["len"], w["v.len"]), (7, 1, 1));
}

const SWAPPED: &str = "enum Cmd {Add(i64,i64),Remove(i64)} fn make_bad(sku:i64,q:i64)->Cmd {ret Cmd::Add(q,sku);} fn swapped()->i64 ens ret==7 {let c=make_bad(7,3);match c {Cmd::Add(a,_)=>{ret a;}, _=>{ret 0;}}}";
const BAD_SZ: &str =
    "struct Pair {a:i64,b:i64} fn bad_sz()->i64 ens ret==8 {ret mem.size_of::<Pair>();}";

fn vectors(client: &str, z3: bool) -> Vec<crate::Diagnostic> {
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
    let mut policy = crate::CrateCapPolicy::unrestricted();
    policy
        .sealed
        .insert("storage".into(), ["raw_mem".into()].into());
    policy
        .model_sources
        .insert("collections".into(), ["storage".into()].into());

    let mut options = crate::ProofOptions::default();
    if z3 {
        options.enable_z3();
    }
    let (p, issues, _) = word_mono::diagnose_program(&program, |resolved, issues| {
        crate::collect_closure_plan(resolved, &policy, &options, issues)
    });
    assert!(issues.is_empty(), "{client} {issues:?}");
    let p = p.unwrap();
    let mut verifier = crate::Verifier::new(&p)
        .with_cap_policy(policy)
        .with_options(&options);
    verifier.prepare();
    let mut diagnostics = verifier.preparation_diags.clone();
    for (i, _) in p
        .functions
        .iter()
        .enumerate()
        .filter(|(_, f)| f.crate_name == "client")
    {
        let mut cx = crate::UnitCx::new(&verifier.frozen);
        cx.verify_fn(crate::unit::UnitId::Function(i));
        diagnostics.extend(cx.diagnostics);
    }
    diagnostics
}

#[test]
fn view_vector_lengths() {
    let src = "
    fn required(inout xs:Vec<i64>,view ys:Vec<i64>) req ys.len>0 eff {mem} {
        xs.sort_by(|a,b|cmp_i64(ys.get(0),b));
    }
    fn exact(inout xs:Vec<i64>,view ws:Vec<i64>) req ws.len==1 eff {mem} {
        xs.sort_by(|a,b|cmp_i64(a,ws.get(0)));
    }
    fn guarded(inout xs:Vec<i64>,view ys:Vec<i64>) eff {mem} {
        if ys.len()>0 { xs.sort_by(|a,b|cmp_i64(ys.get(0),b)); }
    }
    fn sequence(inout xs:Vec<i64>,view ys:Vec<i64>) req seq_len(ys.items)>0 eff {mem} {
        xs.sort_by(|a,b|cmp_i64(ys.get(0),b));
    }
    fn local(inout xs:Vec<i64>) eff {mem} {
        let ys:Vec<i64> = vec_new();
        ys.push(2);
        ys.push(4);
        xs.sort_by(|a,b|cmp_i64(ys.get(1),b));
    }";
    let d = vectors(src, false);
    assert!(d.is_empty(), "{d:?}");
}

#[test]
fn view_vector_bounds_and_mutation() {
    for (params, setup, idx) in [
        (",view ys:Vec<i64>)", "", "0"),
        (",view ys:Vec<i64>) req ys.len==1", "", "7"),
        (")", "let ys:Vec<i64> = vec_new();ys.push(2);ys.pop();", "0"),
        (",inout ys:Vec<i64>) req ys.len==1", "ys.pop();", "0"),
        (",inout ys:Vec<i64>) req ys.len==1", "discard(ys);", "0"),
    ] {
        let src=format!("fn discard(inout ys:Vec<i64>) eff {{mem}} {{ys.pop();}}
        fn driver(inout xs:Vec<i64>{params} eff {{mem}} {{ {setup} xs.sort_by(|a,b|cmp_i64(ys.get({idx}),b)); }}");
        let d = vectors(&src, false);
        assert!(
            !d.is_empty() && d.iter().all(|e| e.code == "E_PRECOND_FAIL"),
            "{src} {d:?}"
        );
    }
}

#[test]
fn comparator_witnesses() {
    let src = "
    struct Record {score:i64,id:i64}
    fn joined(inout xs:Vec<i64>,c:bool) eff {mem} {
        let k:i64=0;
        if c {k=3;} else {k=0;}
        xs.sort_by(|a,b|cmp_i64(100/k,b));
    }
    fn reset(inout xs:Vec<i64>,k:i64) eff {mem} {
        if k==0 {rt.trap();}
        k=0;
        xs.sort_by(|a,b|cmp_i64(100/k,b));
    }
    fn literal(inout xs:Vec<Record>) eff {mem} {
        let k:i64=0;
        xs.sort_by(|a,b|cmp_i64(a.score/k,b.score));
    }
    fn bounded(inout xs:Vec<i64>,k:i64) req k>=0 eff {mem} {
        xs.sort_by(|a,b|cmp_i64(100/k,b));
    }
    fn safe(inout xs:Vec<i64>,k:i64) eff {mem} {
        if k==0 {rt.trap();}
        xs.sort_by(|a,b|cmp_i64(100/k,b));
    }";
    for z3 in [false, true] {
        let d = vectors(src, z3);
        assert_eq!(d.len(), 4, "{d:?}");
        for diag in &d {
            assert_eq!(diag.code, "E_DIV_BY_ZERO", "{d:?}");
            assert_eq!(diag.cause, crate::DiagCause::RealCounterexample, "{d:?}");
            assert_eq!(diag.counterexample.as_ref().unwrap()["k"], 0);
        }
    }
}

#[test]
fn scalar_capture_paths() {
    for (params, body) in [
        ("k:i64) req k>=0", ""),
        ("c:bool)", "let k:i64=0; if c {k=3;} else {k=0;}"),
        ("k:i64)", "if k==0 {rt.trap();} k=0;"),
    ] {
        let src = format!("fn f({params} {{ {body} {CB} let r=cb(1); }}");
        let d = error(&src, "E_DIV_BY_ZERO");
        assert_eq!(d.cause, crate::DiagCause::RealCounterexample, "{src} {d:?}");
        assert_eq!(d.counterexample.unwrap()["k"], 0);
    }
    for guard in ["k!=0", "k%2==1", "false"] {
        let src = format!("fn f(k:i64) req k>=0 {{ {CB} if {guard} {{let r=cb(1);}} }}");
        let d = verify(&src).diagnostics;
        assert!(
            d.iter()
                .all(|e| e.cause != crate::DiagCause::RealCounterexample
                    && e.counterexample.is_none()),
            "{src} {d:?}"
        );
    }
    let src = format!(
        "fn checked(k:i64)->i64 {{if k==0 {{rt.trap();}} ret k;}}
        fn f(k:i64) req k>=0 {{ {CB} let r=cb(checked(k)); }}"
    );
    let d = verify(&src).diagnostics;
    assert!(
        d.iter()
            .all(|e| e.cause != crate::DiagCause::RealCounterexample),
        "{d:?}"
    );
}

#[test]
fn concrete_returns() {
    for (src, result) in [(SWAPPED, 3), (BAD_SZ, 16)] {
        let d = error(src, "E_POSTCOND_FAIL");
        assert_eq!(d.cause, crate::DiagCause::RealCounterexample, "{src} {d:?}");
        assert_eq!(d.counterexample.unwrap()["ret"], result);
    }
    passes(&SWAPPED.replace("Add(q,sku)", "Add(sku,q)"));
    passes(&SWAPPED.replace("(a,_)", "(_,a)"));
    passes(&BAD_SZ.replace("==8", "==16"));
}

#[test]
fn trapping_quotient_bounds() {
    let src = "fn f(k:i64,y:i64)->i64 req -1000<=y && y<=1000 {ret (100/k)+y;}";
    error(src, "E_DIV_BY_ZERO");
    passes(&src.replace("req ", "req k!=0 && "));
    let bad = src.replace("-1000<=y && y<=1000", "y==9223372036854775807");
    let d = verify(&bad).diagnostics;
    for code in ["E_DIV_BY_ZERO", "E_INT_OVERFLOW"] {
        assert!(d.iter().any(|e| e.code == code), "{d:?}");
    }
    error("fn f(x:i64)->i64 {ret x/ -1;}", "E_DIV_BY_ZERO");
}

#[test]
fn builtin_ordered_products() {
    let square = "fn f(x:i64)->i64 req 0<=x && x<=1000000 ens ret>=x && ret>=0 {ret x*x;}";
    passes(square);
    for x in [0, 1] {
        error(
            &square
                .replace("ret>=x", "ret>x")
                .replace("0<=x", &format!("x=={x}")),
            "E_POSTCOND_FAIL",
        );
    }
    let mono="fn mono(a:i64,b:i64,c:i64)->i64 req 0<=a && a<=b && b<=1000 && 0<=c && c<=1000 ens ret<=b*c {ret a*c;}";
    passes(mono);
    passes(&mono.replace("a*c", "c*a").replace("b*c", "c*b"));
    error(&mono.replace("0<=c", "-10<=c"), "E_POSTCOND_FAIL");
    error(&mono.replace("ret<=", "ret<"), "E_POSTCOND_FAIL");
}
