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
    error("fn f(x:i64)->i64 {ret x/ -1;}", "E_INT_OVERFLOW");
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

#[test]
fn wave317_float_cast_literals() {
    for (ty, value, expected) in [
        ("i8", "-128.99", "-128"),
        ("u8", "255.99", "255"),
        ("u8", "-0.99", "0"),
        ("i16", "32767.9", "32767"),
        ("u16", "65535.1", "65535"),
        ("i32", "-2147483648.9", "-2147483648"),
        ("u32", "4294967295.5", "4294967295"),
        ("i64", "9223372036854774784.0", "9223372036854774784"),
        ("i64", "-9223372036854775808.0", "-9223372036854775808"),
    ] {
        passes(&format!(
            "fn f()->{ty} ens ret=={expected} {{ret ({value}) as {ty};}}"
        ));
        passes(&format!(
            "const X:{ty}=({value}) as {ty}; fn f()->{ty} ens ret=={expected} {{ret X;}}"
        ));
    }
    passes("fn f()->u64 ens ret>9223372036854775807 {ret 18446744073709549568.0 as u64;}");
    assert_eq!(
        crate::numeric::checked_float_integer(18446744073709549568.0, &word_ast::Type::U64),
        Some(18446744073709549568)
    );
    for (ty, value) in [
        ("i8", "-129.0"),
        ("u8", "300.5"),
        ("u8", "-1.0"),
        ("i16", "32768.0"),
        ("u16", "65536.0"),
        ("i32", "2147483648.0"),
        ("u32", "4294967295.0 as f32"),
        ("i64", "9223372036854775807.0"),
        ("i64", "1e300"),
        ("u64", "18446744073709551616.0"),
        ("i64", "0.0/0.0"),
        ("u64", "1.0/0.0"),
        ("i64", "-1.0/0.0"),
    ] {
        for src in [
            format!("fn f()->{ty} {{ret ({value}) as {ty};}}"),
            format!("const X:{ty}=({value}) as {ty};"),
        ] {
            let d = error(&src, "E_CAST_RANGE");
            assert_eq!(d.cause, crate::DiagCause::RealCounterexample, "{src} {d:?}");
        }
    }
}

#[test]
fn wave317_float_cast_guards() {
    for ty in ["f32", "f64"] {
        for guard in ["x>=0.0 && x<=255.0", "-1.0<x && x<256.0"] {
            passes(&format!("fn f(x:{ty})->u8 req {guard} {{ret x as u8;}}"));
            passes(&format!(
                "fn f(x:{ty})->u8 {{if {guard} {{ret x as u8;}} ret 0;}}"
            ));
        }
        for guard in [
            "",
            "req x>=0.0",
            "req x<=255.0",
            "req x>= -1.0 && x<=255.0",
            "req x>=0.0 && x<=300.0",
            "req !(x<0.0 || x>255.0)",
        ] {
            error(
                &format!("fn f(x:{ty})->u8 {guard} {{ret x as u8;}}"),
                "E_CAST_RANGE",
            );
        }
        for int in ["i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64"] {
            error(
                &format!("fn f(x:{ty})->{int} {{ret x as {int};}}"),
                "E_CAST_RANGE",
            );
        }
    }
}

#[test]
fn wave317_nonlinear_implications() {
    for (params, proposition, false_claim) in [
        (
            "x:i64",
            "(0<=x && x<=1000000) ==> x*x>=x",
            "(0<=x && x<=1000000) ==> x*x>x",
        ),
        ("k:i64", "k!=0 ==> 100/k<=100", "k!=0 ==> 100/k>=0"),
        (
            "x:i64",
            "(0<=x && x<=1000) ==> x*x<=1000000",
            "(0<=x && x<=1000) ==> x*x<1000000",
        ),
        (
            "a:i64,k:i64",
            "(a>=0 && k!=0) ==> (a/k<=a && a/k>= -a)",
            "(a>=0 && k!=0) ==> a/k>=0",
        ),
        (
            "a:i64,b:i64,d:i64",
            "(0<=a && a<=b && d>0) ==> a/d<=b/d",
            "(0<=a && a<=b && d<0) ==> a/d<=b/d",
        ),
    ] {
        for (test, code) in [
            (
                format!("fn f({params}) ens {proposition} {{}}"),
                "E_POSTCOND_FAIL",
            ),
            (
                format!("fn f({params}) {{assert({proposition});}}"),
                "E_ASSERT_FAIL",
            ),
        ] {
            passes(&test);
            error(&test.replace(proposition, false_claim), code);
        }
    }
    let src = "fn f(a:i64,b:i64,d:i64) req 0<=a && a<=b && d>0 ens a/d<=b/d {}";
    passes(src);
    error(&src.replace("d>0", "d<0"), "E_POSTCOND_FAIL");
    error(&src.replace("a/d<=b/d", "a/d<b/d"), "E_POSTCOND_FAIL");
    error(&src.replace("a<=b", "a>=b"), "E_POSTCOND_FAIL");
    error(
        "fn f(x:i64) ens (0<=x && x<=1000000) ==> x*x>=x ens x>=0 {}",
        "E_POSTCOND_FAIL",
    );
    error(
        "fn f(x:i64) {assert((0<=x && x<=1000000) ==> x*x>=x);assert(x>=0);}",
        "E_ASSERT_FAIL",
    );
}

#[test]
fn wave317_enum_projections() {
    let qty = "fn qty(c:Cmd)->i64 {match c {Cmd::Add(_,q)=>{ret q;}, _=>{ret 0;}}}";
    let src = format!("{CMD} {qty} fn t() ens qty(make_add(3,7))==7 {{}}");
    passes(&src);
    passes(&src.replace("make_add(3,7)", "Cmd::Add(3,7)"));
    passes(&src.replace("make_add(3,7))==7", "Cmd::Remove(7))==0"));
    passes(&src.replace(
        "ens qty(make_add(3,7))==7 {}",
        "{assert(qty(make_add(3,7))==7);}",
    ));
    error(
        &src.replace("make_add(3,7)", "make_add(7,3)"),
        "E_POSTCOND_FAIL",
    );
    let nested = format!("{CMD} {qty} fn t()->i64 ens ret==7 {{ret qty(make_add(7,3));}}");
    let direct = SWAPPED.replace("let c=make_bad(7,3);match c", "match make_bad(7,3)");
    let branch = direct.replace(
        "match make_bad(7,3) {Cmd::Add(a,_)=>{ret a;}, _=>{ret 0;}}",
        "if let Cmd::Add(a,_)=make_bad(7,3) {ret a;} ret 0;",
    );
    for src in [direct, branch, nested] {
        let d = error(&src, "E_POSTCOND_FAIL");
        assert_eq!(d.cause, crate::DiagCause::RealCounterexample, "{src} {d:?}");
        assert_eq!(d.counterexample.unwrap()["ret"], 3);
        passes(&src.replace("ret==7", "ret==3"));
    }
}

#[test]
fn wave317_fields() {
    let src = "struct Refined {key:i64{0..=100}} fn f(){let x=Refined{key:900};}";
    for n in [0, 100] {
        passes(&src.replace("900", &n.to_string()));
    }
    for n in [-1, 101, 900] {
        let d = error(&src.replace("900", &n.to_string()), "E_RANGE_WRITE");
        assert_eq!(d.cause, crate::DiagCause::RealCounterexample, "{d:?}");
        assert_eq!(d.counterexample.unwrap()["key"], n);
    }
}

#[test]
fn wave317_empty_vector_capture() {
    let check = |guard: &str| {
        vectors(&format!(
        "fn driver(inout xs:Vec<i64>,view ys:Vec<i64>) {guard} eff {{mem}} {{xs.sort_by(|a,b|cmp_i64(ys.get(0),b));}}"
    ), false)
    };
    for guard in ["", "req ys.len>=0"] {
        let d = check(guard);
        assert_eq!(d.len(), 1, "{d:?}");
        assert_eq!(d[0].code, "E_PRECOND_FAIL");
        assert_eq!(d[0].cause, crate::DiagCause::RealCounterexample, "{d:?}");
        let m = d[0].counterexample.as_ref().unwrap();
        assert_eq!((m["ys.len"], m["len"], m["index"]), (0, 0, 0));
    }
    let safe = check("req ys.len>0");
    assert!(safe.is_empty(), "{safe:?}");
    let d = check("req xs.len==0");
    assert!(
        d.iter()
            .all(|e| e.cause != crate::DiagCause::RealCounterexample),
        "{d:?}"
    );
}

#[test]
fn wave317_ordered_float_endpoints() {
    for (ty, lo, end) in [
        ("i64", "-9223372036854775808.0", "9223372036854775808.0"),
        ("u64", "0.0", "18446744073709551616.0"),
        ("i32", "-2147483648.0", "2147483648.0"),
        ("u32", "0.0", "4294967296.0"),
    ] {
        for from in ["f32", "f64"] {
            let src = format!("fn f(x:{from})->{ty} req {lo}<=x && x<{end} {{ret x as {ty};}}");
            passes(&src);
            error(&src.replace("x<", "x<="), "E_CAST_RANGE");
        }
    }
    error("fn f(x:f64)->i64 req x>= -9223372036854775808.0 && x<=9223372036854775807.0 {ret x as i64;}","E_CAST_RANGE");
    error(
        "fn f(x:f32)->u32 req x>=0.0 && x<=4294967295.0 {ret x as u32;}",
        "E_CAST_RANGE",
    );
    error(
        "fn f(x:f64)->u8 req 0.0<=x && x<=255.0 {x=300.5;ret x as u8;}",
        "E_CAST_RANGE",
    );
    passes("fn f(x:f64)->u8 req 0.0<=x && x<=255.0 {let y=x;ret y as u8;}");
    passes("fn f()->u8 ens ret==2 {let x:f32=2.9;ret x as u8;}");
    error("fn f()->u8 ens ret==3 {ret 2.9 as u8;}", "E_POSTCOND_FAIL");
}

#[test]
fn wave318_truncated_bounds() {
    for (guard, lo, hi) in [
        ("0.0<=x && x<=100.0", 0, 100),
        ("-2.9<=x && x<=3.9", -2, 3),
        ("0.0<x && x<10.0", 0, 9),
        ("x> -10.0 && x<0.0", -9, 0),
        ("x>= -100.0 && x<=100.0 && x<4.0 && -1.0<x", 0, 3),
    ] {
        for ty in ["f32", "f64"] {
            let test = |min, max| {
                format!(
                    "fn f(x:{ty})->i64 req {guard} ens {min}<=ret && ret<={max} {{ret x as i64;}}"
                )
            };
            passes(&test(lo, hi));
            assert!(!verify(&test(lo + 1, hi)).diagnostics.is_empty());
            assert!(!verify(&test(lo, hi - 1)).diagnostics.is_empty());
        }
    }
    passes("fn f(x:f64)->u8 req -1.0<x && x<=7.99 ens ret<=7 {ret x as u8;}");
    error(
        "fn f(x:f64)->u8 req -1.0<=x && x<=7.99 {ret x as u8;}",
        "E_CAST_RANGE",
    );
}

#[test]
fn wave318_nonlinear() {
    for (params, guard, claim, bad) in [
        (
            "a:i64,b:i64",
            "0<=a && a<=b && b>0 && b<=1000000",
            "0<=(a*100)/b && (a*100)/b<=100",
            "(a*100)/b<=99",
        ),
        (
            "a:i64,b:i64,k:i64",
            "0<=a && a<=b && b>0 && b<=1000 && 0<k && k<=1000",
            "0<=(a*k)/b && (a*k)/b<=k",
            "(a*k)/b<k",
        ),
        (
            "a:i64,d:i64",
            "-1000<=a && a<=1000 && d!=0",
            "(a/d)*d+a%d==a",
            "(a/d)*d-a%d==a",
        ),
        (
            "a:i64,b:i64",
            "-1000<=a && a<=1000 && -1000<=b && b<=1000",
            "a*a+b*b>=2*a*b",
            "a*a+b*b>2*a*b",
        ),
    ] {
        for test in [
            format!("fn f({params}) req {guard} ens {claim} {{}}"),
            format!("fn f({params}) ens ({guard}) ==> ({claim}) {{}}"),
            format!("fn f({params}) {{assert(({guard}) ==> ({claim}));}}"),
            format!("fn f({params}) req {guard} {{assert({claim});}}"),
        ] {
            passes(&test);
            assert!(
                !verify(&test.replace(claim, bad)).diagnostics.is_empty(),
                "{test}"
            );
        }
    }
}

#[test]
fn wave318_division_domain() {
    passes("fn f(a:i64,d:i64)->i64 req d>0 ens ret==a {ret (a/d)*d+a%d;}");
    for guard in ["d==0", "d!=0", "d== -1"] {
        let test = format!("fn f(a:i64,d:i64) req {guard} ens (a/d)*d+a%d==a {{}}");
        assert!(!verify(&test).diagnostics.is_empty(), "{test}");
    }
}

const POINT: &str =
    "struct P {a:i64,b:i64} fn mk(a:i64,b:i64)->P {ret P{a:a,b:b};} fn qty(p:P)->i64 {ret p.b;}";

#[test]
fn wave318_struct_projection() {
    for test in [
        "fn t(){assert(qty(mk(3,7))==7);}",
        "fn t() ens qty(mk(3,7))==7 {}",
        "fn t()->i64 ens ret==7 {ret qty(mk(3,7));}",
        "fn t(){let p=mk(3,7);assert(qty(p)==7);}",
    ] {
        let src = format!("{POINT} {test}");
        passes(&src);
        assert!(
            !verify(&src.replace("a:a,b:b", "a:b,b:a"))
                .diagnostics
                .is_empty(),
            "{src}"
        );
    }
}

#[test]
fn wave318_payload_order() {
    for body in [
        "ret qty(make_bad(7,3));",
        "match make_bad(7,3) {Cmd::Add(_,q)=>{ret q;}, _=>{ret 0;}}",
        "if let Cmd::Add(_,q)=make_bad(7,3) {ret q;} ret 0;",
    ] {
        let src = format!("enum Cmd {{Add(i64,i64),Remove(i64)}} fn make_bad(sku:i64,q:i64)->Cmd {{ret Cmd::Add(q,sku);}} fn qty(c:Cmd)->i64 {{match c {{Cmd::Add(_,q)=>{{ret q;}}, _=>{{ret 0;}}}}}} fn t()->i64 ens ret==7 {{{body}}}");
        passes(&src);
        for bad in [src.replace("(_,q)", "(q,_)"), src.replace("(7,3)", "(3,7)")] {
            let d = error(&bad, "E_POSTCOND_FAIL");
            assert_eq!(d.cause, crate::DiagCause::RealCounterexample, "{bad} {d:?}");
            assert_eq!(d.counterexample.unwrap()["ret"], 3);
        }
    }
}

#[test]
fn wave318_witness_names() {
    let d = vectors(
        "fn t(view ys:Vec<i64>)->i64 eff {mem} {ret ys.get(0);}",
        false,
    );
    assert_eq!(d.len(), 1, "{d:?}");
    let m = d[0]
        .counterexample
        .as_ref()
        .unwrap_or_else(|| panic!("{d:?}"));
    assert_eq!(m.get("ys.len"), Some(&0), "{m:?}");
    assert!(!m.keys().any(|k| k.contains(".buf.")), "{m:?}");
    for (src, code, key) in [
        (
            "struct R {key:i64{0..=3}} fn f(){let x=R{key:5};}",
            "E_RANGE_WRITE",
            "key",
        ),
        (
            "fn f()->i64 {let a=[1,2];ret a[5];}",
            "E_BOUNDS_UNPROVEN",
            "index",
        ),
    ] {
        let d = error(src, code);
        let m = d.counterexample.unwrap();
        assert_eq!(m[key], 5);
        assert!(
            !m.keys()
                .any(|k| k.contains('#') || k.parse::<i128>().is_ok()),
            "{m:?}"
        );
    }
}

#[test]
fn wave318_abstract_replay() {
    let src = format!("{POINT} fn t(){{assert(qty(mk(3,7))==7);}}");
    let abstracted = src.replace("ret P{a:a,b:b};", "let p=P{a:a,b:b};ret p;");
    for d in verify(&abstracted).diagnostics {
        assert_ne!(d.cause, crate::DiagCause::RealCounterexample, "{d:?}");
    }
    let d = error(&src.replace("==7", "==3"), "E_ASSERT_FAIL");
    assert_eq!(d.cause, crate::DiagCause::RealCounterexample, "{d:?}");
    let bad = format!("{POINT} fn t()->i64 ens ret==3 {{ret qty(mk(3,7));}}");
    let d = error(&bad, "E_POSTCOND_FAIL");
    assert_eq!(d.counterexample.unwrap()["ret"], 7);
}

#[test]
fn wave318_nonlinear_guards() {
    passes("fn f(a:i64,b:i64)->i64 req 0<=a && a<=b && b>0 && b<=1000000 ens 0<=ret && ret<=100 {ret (100*a)/b;}");
    passes(
        "fn f(a:i64,b:i64) req -1000<=a && a<=1000 && -1000<=b && b<=1000 ens a*a+b*b>=2*(b*a) {}",
    );
    for src in [
        "fn f(a:i64,b:i64) req 0<=a && a<=1000 && b>0 && b<=1000 ens (a*100)/b<=100 {}",
        "fn f(a:i64,b:i64) req -1000<=a && a<=1000 && -1000<=b && b<=1000 ens a*a+b*b>=3*a*b {}",
        "fn f(a:i64,d:i64) req d>0 && d<=100 && 0<=a && a<=100 ens (a/d)*d+a%2==a {}",
        "fn f(a:i64,b:i64) ens (0<=a && a<=b && b>0 && b<=1000) ==> (a*100)/b<=100 ens a<=b {}",
    ] {
        error(src, "E_POSTCOND_FAIL");
    }
}

#[test]
fn wave319_width_operator_matrix() {
    use word_ast::Type;
    for ty in [
        Type::U8,
        Type::I8,
        Type::U16,
        Type::I16,
        Type::U32,
        Type::I32,
        Type::U64,
        Type::I64,
    ] {
        let (lo, hi) = ty.int_bounds().unwrap();
        let twice = if lo == 0 { hi - 1 } else { -2 };
        let name = ty.display();
        for (op, a, b, result) in [("+", hi, 1, lo), ("-", lo, 1, hi), ("*", hi, 2, twice)] {
            let bindings = format!("let a:{name}={a};let b:{name}={b};");
            error(
                &format!("fn f(){{{bindings}let bad=a {op} b;}}"),
                "E_INT_OVERFLOW",
            );
            passes(&format!(
                "fn f(){{{bindings}let good=a {op}% b;assert(good=={result});}}"
            ));
            let expected = match op {
                "+" => 9,
                "-" => 5,
                _ => 14,
            };
            passes(&format!("fn f()->{name} ens ret=={expected} {{let a:{name}=7;let b:{name}=2;ret a {op} b;}}"));
        }
    }
}

#[test]
fn wave319_byte_arithmetic() {
    for expr in [
        "x+y",
        "y-x",
        "x*x",
        "x+1",
        "1+x",
        "(x + y) +% y",
        "(y + 254) + y",
    ] {
        error(
            &format!("fn f(){{let x:u8=255;let y:u8=1;let bad={expr};}}"),
            "E_INT_OVERFLOW",
        );
    }
    passes("fn f()->u8 ens ret==88 {let x:u8=200;let a=x +% x;ret a +% x;}");
    passes("fn f()->u8 ens ret==88 {let x:u8=200;ret (x +% x) +% x;}");
    passes("fn f()->u8 ens ret==44 {let x:u8=100;ret (x+x) +% x;}");
    passes("fn f(x:u8,y:i64)->i64 req x==250 && y==10 ens ret==x +% y && ret==260 {ret x +% y;}");
    passes("fn f(x:u8)->i64 req x==250 ens ret==256 +% x && ret==506 {ret x +% 256;}");
    passes("fn f(x:u8)->u8 req x==100 ens ret==(x+x) +% x && ret==44 {ret (x+x) +% x;}");
    passes("fn f(){let x:u8=255;let y:i64=1;let z=x+y;assert(z==256);let a=x+256;assert(a==511);let b=x +% (255+1);assert(b==511);}");
}

#[test]
fn wave319_nonlinear_guards() {
    for (params, guard, claim, bad) in [
        (
            "x:i64,p:i64",
            "0<=x && x<=1000 && 0<=p && p<=100",
            "0<=x*p/100 && x*p/100<=x",
            "x*p/100<x",
        ),
        (
            "x:i64,p:i64,c:i64",
            "0<=x && x<=1000 && 0<=p && p<=c && 0<c && c<=100",
            "0<=p*x/c && p*x/c<=x",
            "p*x/c<x",
        ),
        (
            "x:i64,y:i64",
            "0<=x && x<=y && y<=1000",
            "x*x<=y*y",
            "x*x<y*y",
        ),
        (
            "x:i64,y:i64",
            "0<=x && x<=y && y<=1000",
            "y*y-x*x>=0",
            "y*y-x*x>0",
        ),
    ] {
        for src in [
            format!("fn f({params}) req {guard} ens {claim} {{}}"),
            format!("fn f({params}) ens ({guard}) ==> ({claim}) {{}}"),
            format!("fn f({params}) {{assert(({guard}) ==> ({claim}));}}"),
            format!("fn f({params}) req {guard} {{assert({claim});}}"),
        ] {
            passes(&src);
            assert!(
                !verify(&src.replace(claim, bad)).diagnostics.is_empty(),
                "{src}"
            );
        }
    }
    let pct = "fn f(x:i64{0..=1000},p:i64{0..=100})->i64 ens 0<=ret && ret<=x {ret x*p/100;}";
    passes(pct);
    passes(&pct.replace("ret x*p/100;", "let n=x*p;let q=n/100;ret q;"));
    passes("fn f(x:i64{0..=1000},y:i64{0..=1000})->i64 req x<=y ens ret>=0 {ret y*y-x*x;}");
    error(
        "fn f(x:i64,y:i64)->i64 req 0<=x && x<=y {ret y*y;}",
        "E_INT_OVERFLOW",
    );
    error(&pct.replace("=100}", "=101}"), "E_POSTCOND_FAIL");
    error(
        "fn f(x:i64,y:i64) req x== -5 && y==3 {assert(x*x<=y*y);}",
        "E_ASSERT_FAIL",
    );
    error(
        "fn f(x:i64,y:i64) req -5<=x && x<=y && y<=3 ens x*x<=y*y {}",
        "E_POSTCOND_FAIL",
    );
}

#[test]
fn wave319_ssa_div_mod() {
    let src = "fn f(a:i64,b:i64)->i64 req b>0 ens ret==a {let q=a/b;let r=a%b;ret q*b+r;}";
    passes(src);
    passes(&src.replace("b>0", "b!=0 && b!= -1").replace("q*b", "b*q"));
    passes(
        &src.replace("b>0", "b!=0 && a>= -1000 && a<=1000")
            .replace("ret q*b+r;", "let copy=q;assert(copy*b+r==a);ret copy*b+r;"),
    );
    passes(&src.replace("ret q*b+r;", "assert(b>0 ==> q*b+r==a);ret q*b+r;"));
    for guard in ["b!=0", "b==0"] {
        let bad = src.replace("b>0", guard);
        assert!(
            verify(&bad)
                .diagnostics
                .iter()
                .any(|d| d.code == "E_DIV_BY_ZERO"),
            "{bad}"
        );
    }
    let pinned = verify(&src.replace("b>0", "b== -1")).diagnostics;
    assert!(pinned.iter().any(|d| d.code == "E_INT_OVERFLOW"));
    assert!(pinned.iter().all(|d| d.code != "E_DIV_BY_ZERO"));
    for invalid in ["q*(b-1)+r", "q*b-r", "q*b+(a%2)"] {
        assert!(
            !verify(&src.replace("q*b+r", invalid))
                .diagnostics
                .is_empty(),
            "{invalid}"
        );
    }
}

#[test]
fn wave319_float_bounds() {
    let scale="fn scale(x:f64)->i64 ens 0<=ret && ret<=100 {if x>=0.0 && x<=1.0 {let y=x*100.0;ret y as i64;} ret 0;}";
    let half="fn half(n:i64)->i64 req 0<=n && n<=1000 ens 0<=ret && ret<=500 {let x=n as f64;let y=x/2.0;ret y as i64;}";
    let round="fn round(x:f64)->i64 ens 0<=ret && ret<=1000 {if x>=0.0 && x<=1000.0 {ret (x+0.5) as i64;} ret 0;}";
    for ty in ["f32", "f64"] {
        for src in [scale, half, round] {
            passes(&src.replace("f64", ty));
        }
        error(
            &scale.replace("f64", ty).replace("ret<=100", "ret<=99"),
            "E_POSTCOND_FAIL",
        );
        for (expr, lo, hi) in [
            ("x+y", -6, 6),
            ("x-y", -5, 7),
            ("x*y", -12, 9),
            ("x/ -2.0", -1, 1),
            ("3.0-x", 0, 5),
        ] {
            let src=format!("fn f(x:{ty},y:{ty})->i64 req -2.0<=x && x<=3.0 && -4.0<=y && y<=3.0 ens {lo}<=ret && ret<={hi} {{ret ({expr}) as i64;}}");
            passes(&src);
            error(
                &src.replace(&format!("ret<={hi}"), &format!("ret<={}", hi - 1)),
                "E_POSTCOND_FAIL",
            );
        }
        passes(&format!("fn div(x:{ty},y:{ty})->i64 req -4.0<=x && x<=6.0 && -3.0<=y && y<= -1.0 ens -6<=ret && ret<=4 {{ret (x/y) as i64;}}"));
    }
}

#[test]
fn wave319_float_joins() {
    for ty in ["f32", "f64"] {
        let src=format!("fn clamp(x:{ty})->i64 ens 0<=ret && ret<=100 {{let y=if x>=0.0 && x<=100.0 {{x}} else {{0.0}};ret y as i64;}}");
        passes(&src);
        error(&src.replace("ret<=100", "ret<=99"), "E_POSTCOND_FAIL");
        passes(&src.replace("{x} else {0.0}", "{x/2.0} else {100.0}"));
        passes(
            &src.replace("x<=100.0", "x<=1.0")
                .replace("y as i64", "(y*100.0) as i64"),
        );
        error(
            &src.replace("ret y as i64", "y=x;ret y as i64")
                .replace("ens 0<=ret && ret<=100", ""),
            "E_CAST_RANGE",
        );
        passes(&format!("fn f(b:bool)->i64 ens -3<=ret && ret<=7 {{let x:{ty}=if b {{-3.0}} else {{7.0}};ret x as i64;}}"));
        for value in [
            "if x<0.0 {0.0} else {x}",
            "if x<0.0 {0.0} else if x>100.0 {100.0} else {x}",
            "if x>=0.0 {x} else {0.0}",
            "if x>=0.0 && x<=1.0 {x} else {0.0/0.0}",
        ] {
            error(
                &format!("fn f(x:{ty})->i64 {{let y={value};ret y as i64;}}"),
                "E_CAST_RANGE",
            );
        }
    }
}

#[test]
fn wave319_float_rejections_and_hints() {
    for src in [
        "fn f(x:f64)->i64 req 0.0<=x && x<=2.0 {ret (x*1e308) as i64;}",
        "fn f(x:f32)->i64 req 0.0<=x && x<=2.0 {ret (x*3e38) as i64;}",
        "fn f(x:f64,y:f64)->i64 req 0.0<=x && x<=2.0 && -1.0<=y && y<=1.0 {ret (x/y) as i64;}",
        "fn f(x:f64)->i64 req !(x<0.0 || x>10.0) {ret (x*2.0) as i64;}",
        "fn f(x:f64)->i64 {ret (x*0.0) as i64;}",
        "fn f(n:i64)->i64 {ret (n as f64) as i64;}",
        "fn f(n:i64)->u32 req n==4294967295 {ret (n as f32) as u32;}",
        "fn f()->i64 {ret (0.0/0.0) as i64;}",
        "const X:u8=256.0 as u8;",
    ] {
        let d = error(src, "E_CAST_RANGE");
        for hint in [d.hint(), &d.repair_hint] {
            assert!(
                !hint.contains("+%") && !hint.contains("wrapping") && !hint.is_empty(),
                "{d:?}"
            );
        }
    }
    error(
        "fn f(n:i64)->i64 req n==16777219 ens ret<=16777219 {ret (n as f32) as i64;}",
        "E_POSTCOND_FAIL",
    );
    assert!(error("fn f(n:i64)->u8 {ret n as u8;}", "E_CAST_RANGE")
        .hint()
        .contains("+%"));
}
