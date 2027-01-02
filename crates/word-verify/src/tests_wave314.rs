use crate::{Diagnostic, Verifier};
use word_parse::{lexer::tokenize, parser::Parser};

fn parse(src: &str) -> word_ast::Program {
    Parser::new(tokenize(src).unwrap())
        .parse_program_raw()
        .unwrap()
}

pub(super) fn verify(src: &str) -> crate::VerifyReport {
    let ast = parse(src);
    let (program, issues, _) = word_mono::diagnose_program(&ast, |resolved, issues| {
        crate::collect_closure_plan(
            resolved,
            &crate::CrateCapPolicy::unrestricted(),
            &crate::ProofOptions::default(),
            issues,
        )
    });
    assert!(issues.is_empty(), "{src} {issues:?}");
    let program = program.unwrap();
    let mut files = word_ast::SourceMap::new();
    files.add_file("", "test.word");
    Verifier::new(&program)
        .with_sourcemap(&files)
        .verify_uncached()
}

pub(super) fn passes(src: &str) {
    let d = verify(src).diagnostics;
    assert!(d.is_empty(), "{src} {d:?}");
}

pub(super) fn error(src: &str, code: &str) -> Diagnostic {
    let d = verify(src).diagnostics;
    assert!(d.iter().all(|v| v.code == code), "{src} {d:?}");
    d.into_iter()
        .next()
        .unwrap_or_else(|| panic!("{src} missing {code}"))
}

fn witness(src: &str, code: &str) -> crate::confirm::Model {
    let d = error(src, code);
    assert_eq!(d.cause, crate::DiagCause::RealCounterexample, "{src} {d:?}");
    d.counterexample
        .clone()
        .unwrap_or_else(|| panic!("{src} {d:?}"))
}

const SIZE:&str="enum A { X(i64,i64) } struct P {a:i64,b:i64} fn main()->i64 ens ret==mem.size_of::<i64>() {assert(mem.size_of::<P>()==16);ret 8;}";
const CMD:&str="enum Cmd {Add(i64,i64),Remove(i64)} fn make_add(sku:i64,q:i64)->Cmd ens ret==Cmd::Add(sku,q) {ret Cmd::Add(sku,q);}";
const CALL: &str = "fn main()->i64 {let c=make_add(7,3);assert(c==Cmd::Add(7,3));ret 0;}";
const TEXT: &str = r#"fn f(){let s="hello";assert(s.len==5);let x=s[1];}"#;
const IFACE:&str="struct S {size:i64} pub iface I {fn f(view self)->i64 ens ret<=10;} impl I for S {fn f(view self)->i64 ens ret==self.size {ret self.size;}}";
const INV: &str = "struct P {a:i64,b:i64} inv a<=b fn f(){let p=P{a:1,b:2};p.a=9;}";
const BREAK:&str="fn f(n:i64{0..=10})->i64 ens ret==n {let i=0;while i<n inv 0<=i && i<=n dec n-i {if i==1 {break;} i=i+1;}ret i;}";
const CAP: &str = "fn f(k:i64){let cb=|x:i64| -> i64 {ret k+x;};}";
const DIV: &str =
    "fn f(t:i64,n:i64)->i64 req 0<n && n<=1000 && 0<=t && t<=n*100 ens ret<=100 {ret t/n;}";

#[test]
fn layouts_in_templates_and_instances() {
    let tuple = "struct Boxed<T> {item:T} fn f(){let p=(1,2);assert(mem.size_of::<i64>()==8);}";
    for src in [SIZE, tuple] {
        let raw = word_mono::elaborate_templates(&parse(src)).unwrap();
        let layouts = word_ir::layout::TypeLayouts::build(&raw).unwrap();
        if src == SIZE {
            assert_eq!(layouts.enums["A"].total_size, 24);
        }
        let d = Verifier::new(&raw)
            .verify_modular_generics_uncached()
            .1
            .diagnostics;
        assert!(d.is_empty(), "{src} {d:?}");
        passes(src);
    }
    assert_eq!(
        witness(&SIZE.replace("==16", "==8"), "E_ASSERT_FAIL")["size_of"],
        16
    );
    assert_eq!(
        witness(&SIZE.replace("ret 8", "ret 4"), "E_POSTCOND_FAIL")["size_of"],
        8
    );
    error(&tuple.replace("==8", "==4"), "E_ASSERT_FAIL");
}

#[test]
fn call_payload_identity() {
    let src = format!("{CMD} {CALL}");
    passes(&src);
    passes(&src.replace("c==Cmd::Add(7,3)", "Cmd::Add(7,3)==c"));
    passes(&src.replace("assert(c==", "let d=c;assert(d=="));
    passes(&format!(
        "{CMD} fn g(x:i64,y:i64)->Cmd ens ret==Cmd::Add(x,y) {{let c=make_add(x,y);ret c;}}"
    ));
    passes(&src.replace("c==Cmd::Add(7,3)", "c!=Cmd::Add(3,7)"));
    for bad in ["Add(3,7)", "Add(7,7)", "Add(1,3)", "Remove(7)"] {
        let w = witness(&src.replace("Add(7,3)", bad), "E_ASSERT_FAIL");
        assert_eq!((w["c.0"], w["c.1"]), (7, 3));
    }
    let bad = CMD.replace("ens ret==Cmd::Add(sku,q)", "ens ret==Cmd::Add(q,sku)");
    let w = witness(&bad, "E_POSTCOND_FAIL");
    assert_ne!(w["sku"], w["q"]);
    let local = bad.replace("ret Cmd::Add(sku,q);", "let pair=Cmd::Add(sku,q);ret pair;");
    let replay = witness(&local, "E_POSTCOND_FAIL");
    assert_ne!(replay["sku"], replay["q"]);
    assert_eq!((w["ret.0"], w["ret.1"]), (w["sku"], w["q"]));
    passes(&bad.replace("ens ret", "req sku==q ens ret"));
}

#[test]
fn literal_byte_lengths() {
    passes(TEXT);
    passes(r#"fn f(){let s="";assert(s.len==0);}"#);
    passes(&TEXT.replace("hello", "é猫"));
    passes(&TEXT.replace("let s=", "let s:Slice<u8>="));
    let w = witness(&TEXT.replace("[1]", "[5]"), "E_SLICE_BOUNDS");
    assert_eq!((w["index"], w["len"]), (5, 5));
    error(&TEXT.replace("==5", "==4"), "E_ASSERT_FAIL");
}

#[test]
fn interface_field_return() {
    let w = witness(IFACE, "E_IFACE_LISKOV_ENS");
    assert_eq!((w["self.size"], w["ret"]), (11, 11));
    let w = witness(
        &IFACE.replace(" ens ret==self.size", ""),
        "E_IFACE_LISKOV_ENS",
    );
    assert_eq!((w["self.size"], w["ret"]), (11, 11));
    passes(&IFACE.replace("} pub", "} inv size<=10 pub"));
}

#[test]
fn invariant_assignment() {
    let w = witness(INV, "E_TYPE_INV");
    assert_eq!((w["p.a"], w["p.b"]), (9, 2));
    let w = witness(
        &INV.replace("fn f(){let p=P{a:1,b:2};", "fn f(inout p:P){"),
        "E_TYPE_INV",
    );
    assert_eq!(w["p.a"], 9);
    assert!(w["old(p.a)"] <= w["p.b"] && w["p.b"] < 9);
    passes(&INV.replace("=9", "=2"));
}

#[test]
fn reachable_break() {
    for src in [
        BREAK.to_owned(),
        BREAK
            .replace("n:i64{0..=10}", "n:i64")
            .replace("ens ret", "req n>=0 ens ret"),
    ] {
        let w = witness(&src, "E_POSTCOND_FAIL");
        assert_eq!(w["ret"], 1);
        assert!(w["n"] > 1);
        passes(&src.replace("if i==1 {break;}", ""));
    }
    let safe = BREAK.replace("0..=10", "0..=1");
    assert!(verify(&safe)
        .diagnostics
        .iter()
        .all(|d| d.cause != crate::DiagCause::RealCounterexample));
}

#[test]
fn captured_addition_after_binding_and_in_call() {
    let after = CAP.replace("let cb", "let dummy=1; let cb");
    let inline = "fn apply<F:Fn(i64)->i64>(f:F,x:i64)->i64 {ret f(x);}
        fn f(k:i64,x:i64)->i64 {ret apply(|v| k+v,x);}";
    let bound = inline.replace(
        "ret apply(|v| k+v,x);",
        "let cb=|y:i64| -> i64 {ret k+y;}; ret apply(cb,x);",
    );
    for (src, arg) in [(after.as_str(), "x"), (inline, "v"), (bound.as_str(), "y")] {
        let w = witness(src, "E_INT_OVERFLOW");
        assert!(i64::try_from(w["k"] + w[arg]).is_err());
    }
    for arg in ["1", "k"] {
        let src = inline.replace("k+v,x", &format!("k+v,{arg}"));
        let d = error(&src, "E_INT_OVERFLOW");
        assert_eq!(d.cause, crate::DiagCause::UnconfirmedCounterexample);
        assert!(d.counterexample.is_none());
    }
}

#[test]
fn free_capture_respects_control_flow_and_binding_changes() {
    let free = |body: &str| {
        let src = format!("fn f(k:i64,b:bool) {{ {body} }}");
        let prog =
            word_mono::elaborate_program_with(&parse(&src), crate::checked_closure_plan).unwrap();
        let f = prog
            .functions
            .iter()
            .find(|f| word_ast::is_closure_body_name(&f.name))
            .unwrap();
        crate::closures::lengths::free_capture(&prog, f, &f.params[0], &Default::default())
    };
    let cb = "let cb=|x:i64| -> i64 {ret k+%x;};";
    assert!(!free(&format!("if b {{ {cb} }}")));
    assert!(free(&format!("{cb} k=0;")));
    for prefix in [
        "k=0;",
        "let k=0;",
        "if b {k=0;}",
        "let x=0; k=x;",
        "rt.trap();",
        "ret;",
        "let x=if b {1} else {2};",
        "let x=match k {0=>0,_=>1};",
    ] {
        assert!(!free(&format!("{prefix} {cb}")), "{prefix}");
    }
}

#[test]
fn captured_addition() {
    let w = witness(CAP, "E_INT_OVERFLOW");
    assert!(i64::try_from(w["k"] + w["x"]).is_err());
    passes(&CAP.replace("k+x", "k+%x"));
    let range = "fn f(k:i64){let cb=|x:i64{0..=10}| -> i64{0..=100} {ret k+x;};}";
    let d = verify(range).diagnostics;
    assert_eq!(d.len(), 2, "{d:?}");
    assert!(
        d.iter()
            .all(|d| d.cause == crate::DiagCause::RealCounterexample && d.counterexample.is_some()),
        "{d:?}"
    );
    let w = d
        .iter()
        .find(|d| d.code == "E_CLOSURE_RANGE")
        .unwrap()
        .counterexample
        .as_ref()
        .unwrap();
    assert_eq!(w["k"] + w["x"], w["ret"]);
    assert!(!(0..=100).contains(&w["ret"]));
}

#[test]
fn quotient_bounds() {
    passes(DIV);
    passes(&DIV.replace("n<=1000 && ", ""));
    let both = DIV
        .replace("0<=t", "0<=t && 3*n<=t")
        .replace("ens ret", "ens 3<=ret && ret");
    passes(&both);
    error(&both.replace("3<=ret", "4<=ret"), "E_POSTCOND_FAIL");
    error(&DIV.replace("ret<=100", "ret<=99"), "E_POSTCOND_FAIL");
    error(
        "fn f(t:i64,n:i64)->i64 req t==-1 && n==2 ens ret<0 {ret t/n;}",
        "E_POSTCOND_FAIL",
    );
    error(
        "fn f(t:i64,n:i64)->i64 req t==6 && n==-2 ens ret>=0 {ret t/n;}",
        "E_POSTCOND_FAIL",
    );
}

#[test]
fn static_stack_limits_include_inferred_and_unreachable_buffers() {
    for n in [1_100_000, 3_000_000, 150_994_944] {
        for annotation in [String::new(), format!(": [i64; {n}]")] {
            let src = format!("fn f(early:bool)->i64 {{ if early {{ret 7;}} let buf{annotation} = [0; {n}]; ret buf[0]; }}");
            let d = error(&src, "E_STACK_FRAME_LIMIT");
            assert_eq!(
                d.message,
                format!(
                    "static stack frame of `f` (~{} bytes) exceeds portable 7 MiB stack limit",
                    n * 8 + 8
                )
            );
            assert_eq!(
                d.fix_hint.as_deref(),
                Some("allocate large buffers on the heap with Vec or reduce fixed array size")
            );
        }
    }
}

#[test]
fn static_stack_thresholds_are_strict_and_count_storage_once() {
    for (n, warns) in [
        (32, false),
        (8192, false),
        (8193, true),
        (10000, true),
        (7_340_032 / 8, true),
    ] {
        let src = format!("fn f()->i64 {{let buf:[i64;{n}]=[0;{n}];ret buf[0];}}");
        let report = verify(&src);
        assert!(
            report.diagnostics.is_empty(),
            "{src} {:?}",
            report.diagnostics
        );
        assert_eq!(report.warnings.len(), usize::from(warns), "{src}");
        assert_eq!(
            Verifier::new(&parse(&src))
                .stack_bound_functions()
                .contains("f"),
            warns,
            "{src}"
        );
        if warns {
            let w = &report.warnings[0];
            assert_eq!(w.code, "W_STACK_BOUND");
            assert!(w.message.contains(&format!("~{} bytes", n * 8)), "{w:?}");
        }
    }
    error(
        "fn f(){let buf:[i64;917505]=[0;917505];}",
        "E_STACK_FRAME_LIMIT",
    );
    error(
        "fn f(){let a=[0;550000];let b=[0;550000];}",
        "E_STACK_FRAME_LIMIT",
    );
}

#[test]
fn static_stack_uses_peak_call_path_and_aggregate_layouts() {
    let src = "fn leaf()->i64 {let a=[0;550000];ret a[0];}
               fn mid()->i64 {ret leaf();}
               fn root()->i64 {let b=[0;550000];ret mid();}
               fn siblings()->i64 {let x=leaf();ret mid();}";
    let report = verify(src);
    assert_eq!(report.diagnostics.len(), 1, "{:?}", report.diagnostics);
    let d = &report.diagnostics[0];
    assert_eq!(
        (d.code, d.function.as_str()),
        ("E_STACK_FRAME_LIMIT", "root")
    );
    assert!(d.message.contains("~8800000 bytes"), "{d:?}");
    assert_eq!(report.warnings.len(), 3, "{:?}", report.warnings);
    for src in [
        "struct Pair {a:i64,b:i64} fn f(){let a=[Pair{a:1,b:2};550000];}",
        "enum E {A(i64),B} fn f(){let a=[E::A(7);550000];}",
        "fn f(){let a=[(1,2);550000];}",
        "fn f(buf:[i64;917505])->i64 {ret buf[0];}",
        "fn f()->i64 {ret [0;3000000][0];}",
        "const N:i64=3000000; fn f(){let b=[0;N];}",
        "fn f(){if true {let b=[0;3000000];}}",
    ] {
        error(src, "E_STACK_FRAME_LIMIT");
    }
    let borrowed = verify("fn f(view buf:[i64;917505])->i64 {ret buf[0];}");
    assert!(
        borrowed.diagnostics.is_empty() && borrowed.warnings.is_empty(),
        "{borrowed:?}"
    );
    let snapshot = verify("fn f(inout buf:[i64;917505]) ens perm(buf,old(buf)) {}");
    assert!(
        snapshot.diagnostics.is_empty() && snapshot.warnings.is_empty(),
        "{snapshot:?}"
    );
}

#[test]
fn static_stack_packs_array_elements_and_counts_scalar_slots() {
    let report = verify("fn f(x:u8){let a:[u8;65536]=[0;65536];}");
    assert!(report.diagnostics.is_empty(), "{report:?}");
    assert_eq!(report.warnings.len(), 1);
    assert!(report.warnings[0].message.contains("~65544 bytes"));
    let report = verify("struct S {a:[u8;65536]} fn f(){let s=S{a:[0;65536]};}");
    assert!(
        report.diagnostics.is_empty() && report.warnings.is_empty(),
        "{report:?}"
    );
}

#[test]
fn static_stack_works_on_cache_hits_and_aggregates_by_function() {
    let p = parse(
        "fn big()->i64 {let b:[i64;10000]=[0;10000];ret b[0];}
                   fn small()->i64 {ret 1;}
                   fn giant()->i64 {let b:[i64;3000000]=[0;3000000];ret b[0];}",
    );
    let dir = std::env::temp_dir().join(format!("word_stack_bounds_{}", std::process::id()));
    let mut cache = word_hash::ProofCache::load(dir.to_str().unwrap());
    let mut verifier = Verifier::new(&p);
    assert_eq!(
        verifier.stack_bound_functions(),
        ["big".into(), "giant".into()].into()
    );
    for hits in [0, 3] {
        let report = verifier.verify_program(&mut cache, true);
        assert_eq!(report.cached_hits, hits);
        assert_eq!(report.warnings.len(), 1);
        assert_eq!(report.warnings[0].code, "W_STACK_BOUND");
        assert_eq!(report.diagnostics.len(), 1);
        assert_eq!(report.diagnostics[0].code, "E_STACK_FRAME_LIMIT");
    }
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn stack_bounds_and_location() {
    let src = "
  fn f(n:i64)->i64 req n>=0 dec n {if n==0 {ret 0;}ret f(n-1);}";
    for bounded in [
        src.replace("n>=0", "n>=0 && n<=20"),
        src.replace("n:i64)->i64 req n>=0", "n:i64{0..=256})->i64"),
    ] {
        passes(&bounded);
        assert!(verify(&bounded).warnings.is_empty());
        assert!(crate::recursive_functions(&parse(&bounded)).is_empty());
        assert!(crate::has_recursive_calls(&parse(&bounded)));
    }
    for unbounded in [src.to_owned(), src.replace("n>=0", "n>=0 && n<=257")] {
        passes(&unbounded);
        let warnings = verify(&unbounded).warnings;
        assert_eq!(warnings.len(), 1, "{warnings:?}");
        let w = &warnings[0];
        assert_eq!(
            (w.code, w.file.as_str(), w.function.as_str(), w.line, w.col),
            ("W_STACK_BOUND", "test.word", "f", 2, 3)
        );
        assert!(crate::recursive_functions(&parse(&unbounded)).contains("f"));
    }
}

#[test]
fn tuple_layout_contracts() {
    let src = "fn ens_sz() -> i64 ens ret == mem.size_of::<(i64, i64)>() { ret 16; }";
    passes(src);
    assert_eq!(
        witness(&src.replace("ret 16", "ret 8"), "E_POSTCOND_FAIL")["size_of"],
        16
    );
    passes("fn f()->i64 ens ret==24 {assert(mem.size_of::<(i64,i64)>()==16); ret mem.size_of::<(u8,(i64,i64))>();}");
}

#[test]
fn guarded_capture_calls_are_not_confirmed() {
    let cb = "let cb=|y:i64| -> i64 {ret 100/k;};";
    for body in [
        format!("{cb} if k<0 || k>0 {{ret cb(x);}} ret 0;"),
        format!("{cb} if k<0 || k>0 {{ret apply(cb,x);}} ret 0;"),
        format!("{cb} ret maybe_apply(cb,x);"),
        "guard_nz(k); ret apply(|y:i64| -> i64 {ret 100/k;},x);".into(),
        format!("{cb} let z=checked(k); ret cb(x);"),
    ] {
        let src = format!(
            "fn apply<F:Fn(i64)->i64>(f:F,x:i64)->i64 {{ret f(x);}}
             fn maybe_apply<F:Fn(i64)->i64>(f:F,x:i64)->i64 {{if false {{ret f(x);}} ret 0;}}
             fn guard_nz(k:i64) {{if k==0 {{rt.trap();}}}}
             fn checked(k:i64)->i64 {{guard_nz(k); ret k;}}
             fn f(k:i64,x:i64)->i64 {{ {body} }}"
        );
        let diagnostics = verify(&src).diagnostics;
        assert!(
            diagnostics
                .iter()
                .all(|d| d.cause != crate::DiagCause::RealCounterexample),
            "{src} {diagnostics:?}"
        );
    }
}

#[test]
fn conditional_captures_are_not_confirmed() {
    let cb = "let cb=|y:i64| -> i64 {ret 100/k;};";
    for body in [
        format!("if k<0 || k>0 {{ {cb} }}"),
        "if k<0 || k>0 {ret apply(|v| 100/k,x);}".into(),
        format!("match k {{ 0 => {{ret 0;}}, _ => {{ {cb} }} }}"),
        format!("if k==0 {{rt.trap();}} {cb}"),
        format!("let ok=k!=0; if ok {{ {cb} }}"),
        format!("if false {{ {cb} }}"),
    ] {
        let src = format!(
            "fn apply<F:Fn(i64)->i64>(f:F,x:i64)->i64 {{ret f(x);}}
            fn f(k:i64,x:i64)->i64 {{ {body} ret 0; }}"
        );
        let diagnostics = verify(&src).diagnostics;
        assert!(
            diagnostics
                .iter()
                .all(|d| d.cause != crate::DiagCause::RealCounterexample),
            "{src} {diagnostics:?}"
        );
    }
}

#[test]
fn bounded_captures_require_unconditional_calls() {
    let cb = "let cb=|y:i64| -> i64 {ret 100/k;};";
    let bounded = "fn f(k:i64,x:i64)->i64 req k>=0";
    passes(&format!(
        "{bounded} {{ {cb} if k<0 || k>0 {{ret cb(x);}} ret 0; }}"
    ));
    passes(&format!(
        "fn maybe_apply<F:Fn(i64)->i64>(f:F,x:i64)->i64 {{if false {{ret f(x);}} ret 0;}}
        fn f(k:i64{{0..=10}},x:i64)->i64 {{ {cb} ret maybe_apply(cb,x); }}"
    ));
    for (signature, body) in [
        (
            bounded,
            "guard_nz(k); ret apply(|y:i64| -> i64 {ret 100/k;},x);".into(),
        ),
        (bounded, format!("{cb} if k%2==1 {{ret cb(x);}} ret 0;")),
    ] {
        let src = format!(
            "fn apply<F:Fn(i64)->i64>(f:F,x:i64)->i64 {{ret f(x);}}
             fn maybe_apply<F:Fn(i64)->i64>(f:F,x:i64)->i64 {{if false {{ret f(x);}} ret 0;}}
             fn guard_nz(k:i64) {{if k==0 {{rt.trap();}}}}
             {signature} {{ {body} }}"
        );
        let d = error(&src, "E_DIV_BY_ZERO");
        assert_eq!(
            d.cause,
            crate::DiagCause::UnconfirmedCounterexample,
            "{src} {d:?}"
        );
        assert!(d.counterexample.is_none(), "{src} {d:?}");
    }
}

#[test]
fn bounded_capture_through_unconditional_apply() {
    let src = "fn apply<F:Fn(i64{0..=10})->i64>(f:F,x:i64{0..=10})->i64 {ret f(x);}
        fn f(k:i64{0..=91},x:i64{0..=10})->i64 {
            ret apply(|v:i64{0..=10}| -> i64{0..=100} {ret k+v;},x);
        }";
    let w = witness(src, "E_CLOSURE_RANGE");
    assert_eq!((w["k"], w["v"], w["ret"]), (91, 10, 101));
}

#[test]
fn stack_uneven_cycles_and_affine_measures() {
    let pair = "fn f(n:i64{0..=60})->i64 dec n {if n==0 {ret 0;} ret g(n-1) +% n;}
        fn g(n:i64{0..=60})->i64 dec n {if n==0 {ret 0;} let a=[n;100000]; ret f(n-1) +% a[3];}
        fn main()->i64 {ret f(60) *% 0;}";
    let d = error(pair, "E_STACK_FRAME_LIMIT");
    assert!(d.message.contains("~24800488 bytes"), "{d:?}");
    passes(&pair.replace("100000", "1000"));
    for measure in ["n * 1000", "1000 * n", "10 + n * 1000 - 5"] {
        let src = format!(
            "fn f(n:i64)->i64 req 0<=n && n<=2000 dec {measure} {{
            let a=[0;600]; if n==0 {{ret a[0];}} ret f(n-1) +% a[0];}}"
        );
        error(&src, "E_STACK_FRAME_LIMIT");
        passes(&src.replace("2000", "1"));
    }
}

#[test]
fn recursive_calls_use_immutable_local_integers() {
    let down = "fn down(n:i64)->i64 req n>=0 dec n {if n==0 {ret 0;} ret down(n-1);}";
    for body in [
        "let k=100000000; ret down(k);",
        "let a=100000000; let b=a-1; ret down(b);",
        "let k=100000000; if false {let k=2; k=1;} ret down(k);",
    ] {
        let src = format!("{down} fn main()->i64 {{ {body} }}");
        assert_eq!(error(&src, "E_STACK_FRAME_LIMIT").function, "main");
    }
    let drop =
        format!("{down} struct G {{ x:i64 }} drop G(self) {{ let k=100000000; let r=down(k); }}");
    assert_eq!(error(&drop, "E_STACK_FRAME_LIMIT").function, "drop$G");
    for body in [
        "let k=100; ret down(k);",
        "let k=100000000; k=1; ret down(k);",
        "let k=100000000; while c inv k>=0 dec k {k=1; break;} ret down(k);",
        "let k=100000000; reset(k); ret down(k);",
        "let k=100000000; let inout z=k; z=1; ret down(k);",
    ] {
        passes(&format!(
            "{down} fn reset(inout v:i64) ens v==1 {{v=1;}} fn caller(c:bool)->i64 {{ {body} }}"
        ));
    }
}

#[test]
fn recursive_arguments_follow_block_local_assignments() {
    let functions = "fn down(n:i64)->i64 req n>=0 dec n {if n==0 {ret 0;} ret down(n-1);}
        fn mid(n:i64)->i64 req n>=0 {ret down(n);}";
    for block in [
        "if c {BODY} ret 0;",
        "if c {if d {BODY}} ret 0;",
        "while c inv true dec 1 {BODY} ret 0;",
        "match c {true => {BODY}, false => {ret 0;}}",
        "let n=10000000; if c {BODY} ret 0;",
    ] {
        for call in ["down", "mid"] {
            let caller = |initial, assigned| {
                let body = format!("let n:i64={initial}; n={assigned}; ret {call}(n);");
                let body = block.replace("BODY", &body);
                format!("{functions} fn caller(c:bool,d:bool)->i64 {{ {body} }}")
            };
            passes(&caller(10000000, 1));
            error(&caller(1, 10000000), "E_STACK_FRAME_LIMIT");
        }
    }
}

#[test]
fn recursive_arguments_join_only_fallthrough_paths() {
    let caller = |body| {
        format!(
            "fn down(n:i64)->i64 req n>=0 dec n {{if n==0 {{ret 0;}} ret down(n-1);}}
            fn caller(c:bool)->i64 {{ {body} }}"
        )
    };
    for body in [
        "let k=100000000; if c {k=1;} ret down(k);",
        "let k=10; if c {k=100000000;} ret down(k);",
        "let k=10000000; if c {k=1;} else {ret down(k);} ret 0;",
        "let k=1; match c {true => {k=10000000;}, false => {k=2;}} ret down(k);",
        "let k=10000000; if c {k=1;} ret down(10000000-k);",
        "let k=1; while c inv true dec 1 {k=10000000; ret down(k);} ret 0;",
    ] {
        error(&caller(body), "E_STACK_FRAME_LIMIT");
    }
    for body in [
        "let k=1; if c {k=10000000; ret 0;} ret down(k);",
        "let k=1; if c {k=10000000;} else {ret down(k);} ret 0;",
        "let k=1; if c {let k=2; k=10000000;} ret down(k);",
        "let k=10000000; if c {k=1;} else {k=2;} ret down(k);",
        "let k=10000000; if true {k=1;} ret down(k);",
        "let k=1; if false {k=10000000;} ret down(k);",
        "let k=1; let j=1; if c {k=10000000; j=k;} ret down(k-j);",
        "let k=10000000; while c inv true dec 1 {k=1; ret down(k);} ret 0;",
    ] {
        passes(&caller(body));
    }
}

#[test]
fn recursive_literal_calls_charge_the_caller() {
    let src = "fn down(n:i64)->i64 req 0<=n dec n {if n==0 {ret 0;} ret down(n-1);}
        fn main()->i64 {ret down(100000000);}";
    let d = error(src, "E_STACK_FRAME_LIMIT");
    assert_eq!(d.function, "main");
    assert!(d.message.contains("~800000008 bytes"), "{d:?}");
    passes(&src.replace("100000000", "100"));
    error(
        &format!(
            "const N:i64=50000001; {}",
            src.replace("100000000", "N * 2 - 2")
        ),
        "E_STACK_FRAME_LIMIT",
    );
    error(
        &src.replace("100000000", "50000001 * 2 - 2"),
        "E_STACK_FRAME_LIMIT",
    );
    error(
        &src.replace("100000000", "1000")
            .replace("dec n", "dec 1000*n+1"),
        "E_STACK_FRAME_LIMIT",
    );
}

#[test]
fn scalar_loan_conditional_writeback() {
    let spec = "(c ==> ret==3) && (!c ==> ret==0)";
    let src =
        format!("fn g(c:bool)->i64 ens {spec} {{let x=0;let inout z=x;if c {{z=3;}} ret x;}}");
    passes(&src);
    passes(&src.replace("if c {z=3;}", "if !c {z=0;} else {z=3;}"));
    for bad in ["ret==3", "ret==0"] {
        error(&src.replace(spec, bad), "E_POSTCOND_FAIL");
    }
}

#[test]
fn scalar_loan_call_writeback() {
    let src =
        "fn set3(inout v:i64) ens v==3 {v=3;} fn g() {let x=0;let inout z=x;set3(z);assert(x==3);}";
    passes(src);
    error(&src.replace("x==3", "x==0"), "E_ASSERT_FAIL");
    error(&src.replace("ens v==3", ""), "E_ASSERT_FAIL");
    error(&src.replace("set3(z);", "set3(z);z=7;"), "E_ASSERT_FAIL");
    let conditional = src
        .replace("fn g()", "fn g(c:bool)")
        .replace("set3(z);", "if c {set3(z);}");
    error(&conditional, "E_ASSERT_FAIL");
    passes(&conditional.replace("assert(x==3);", "if c {assert(x==3);} else {assert(x==0);}"));
}

#[test]
fn recursive_abi_floor_and_forwarding() {
    let down = "fn down(n:i64)->i64 req n>=0 dec n {if n==0 {ret 0;}ret down(n-1);}";
    for depth in [600000, 900000] {
        let src = format!("fn down(n:i64{{0..={depth}}})->i64 ens ret==n dec n {{if n==0 {{ret 0;}}ret 1+down(n-1);}} fn main()->i64 {{ret down({depth})-{depth};}}");
        error(&src, "E_STACK_FRAME_LIMIT");
    }
    for caller in [
        "fn main()->i64 {let k=1;k=100000000;ret down(k);}",
        "fn main()->i64 {let k=1;k=100000000;let n=down(k);k=2;ret n;}",
        "fn main()->i64 {let k=1;if false {k=2;} k=100000000;ret down(k);}",
        "fn mid(k:i64)->i64 req k>=0 {ret down(k);} fn main()->i64 {ret mid(100000000);}",
        "fn mid(x:i64,k:i64)->i64 req 0<=k && k<=100000000 {ret down(k+2);} fn main()->i64 {ret mid(1,100000000);}",
    ] {
        let src = format!("{down} {caller}");
        assert_eq!(error(&src, "E_STACK_FRAME_LIMIT").function, "main");
        passes(&src.replace("100000000", "100"));
    }
}

fn recursive_caller(body: &str) -> String {
    format!(
        "fn recurse(n:i64)->i64 req n>=0 dec n {{if n==0 {{ret 0;}} ret recurse(n-1);}}
        fn caller(t:i64,c1:bool,c2:bool)->i64 {{ {body} }}"
    )
}

#[test]
fn recursive_arguments_keep_extremes_across_multiple_joins() {
    for body in [
        "let n=1; match t {0 => {n=10;}, 1 => {n=10000000;}, _ => {n=5;}} ret recurse(n);",
        "let n=1; if c1 {n=1;} else {if c2 {n=10000000;} else {n=2;}} ret recurse(n);",
        "let n=1; if c1 {n=2;} if c2 {n=10000000;} ret recurse(n);",
        "let n=10000000; if c1 {n=1;} if c2 {n=9999999;} ret recurse(10000000-n);",
    ] {
        error(&recursive_caller(body), "E_STACK_FRAME_LIMIT");
        passes(&recursive_caller(
            &body.replace("10000000", "20").replace("9999999", "19"),
        ));
    }
}

#[test]
fn recursive_arguments_respect_branch_guards() {
    let guarded = |branch| {
        recursive_caller(&format!(
            "let n:i64=10000000; if c1 {{n=1;}} {branch} ret 0;"
        ))
    };
    passes(&recursive_caller(
        "let n=10000000; if n==1 {ret recurse(n);} ret 0;",
    ));
    for branch in [
        "if n==1 {ret recurse(n);}",
        "if 2-1==n {ret recurse(n);}",
        "if n!=1 {} else {ret recurse(n);}",
        "if n<=1 {ret recurse(n);}",
        "if n<3 {ret recurse(n);}",
        "let k=2; if n==k-1 {ret recurse(n);}",
    ] {
        passes(&guarded(branch));
    }
    for branch in [
        "if n==10000000 {ret recurse(n);}",
        "if n<=10000000 {ret recurse(n);}",
        "if n<=2 {ret recurse(10000000-n);}",
        "if n==1 {ret 0;} else {ret recurse(n);}",
    ] {
        error(&guarded(branch), "E_STACK_FRAME_LIMIT");
    }
}

#[test]
fn recursive_arguments_skip_dead_loops() {
    for body in [
        "let n:i64=10000000; ret recurse(n);",
        "ret recurse(10000000);",
    ] {
        passes(&recursive_caller(&format!(
            "while false {{ {body} }} ret 0;"
        )));
    }
    error(
        &recursive_caller("let n=10000000; while false inv true dec 1 {n=1;} ret recurse(n);"),
        "E_STACK_FRAME_LIMIT",
    );
}

fn check_appends(src: &str, n: usize, rejected: bool) {
    let diagnostics = crate::call::tests_m2_straight_line::check_source(n, src);
    if rejected {
        assert!(
            matches!(diagnostics.as_slice(), [d] if d.code == "E_ASSERT_FAIL"),
            "{diagnostics:?}"
        );
    } else {
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
    }
}

#[test]
fn adjacent_push_capacity() {
    let fixed = r#"fn straight() eff { mem } {
        let v: Vec<String> = vec_with_capacity(100);
        v.push(f"a");
        v.push(f"b");
        assert(v.cap >= 100);
    }"#;
    check_appends(fixed, 2, false);
    check_appends(&fixed.replace(">= 100", ">= 101"), 2, true);
    check_appends(
        r#"fn straight(n: i64) req n >= 0 && n <= 1000 eff { mem } {
        let v: Vec<String> = vec_with_capacity(n);
        v.push(f"a");
        v.push(f"b");
        assert(v.cap >= n);
    }"#,
        2,
        false,
    );
    check_appends(
        r#"fn straight() -> Vec<String> ens ret.cap >= 100 && ret.len == 2 eff { mem } {
        let v: Vec<String> = vec_with_capacity(100);
        v.push(f"a");
        v.push(f"b");
        ret v;
    }"#,
        2,
        false,
    );
}

#[test]
fn adjacent_push_frame() {
    let src = r#"struct Log { items: Vec<String>, tag: i64 }
    impl Log {
        fn add(inout self, own s: String)
            ens self.items.len == old(self.items.len) + 1
            ens self.items.items == seq_push(old(self.items.items), old(s))
            ens self.tag == old(self.tag)
            eff { mem }
        { self.items.push(s); }
    }
    fn straight() eff { mem } {
        let g = Log { items: vec_new(), tag: 42 };
        g.add(f"a");
        g.add(f"b");
        assert(g.tag == 42);
    }"#;
    check_appends(src, 2, false);
    check_appends(&src.replace("== 42", "== 43"), 2, true);
    let decreasing = src.replace("tag == old", "tag <= old");
    check_appends(&decreasing.replace("tag == 42", "tag <= 42"), 2, false);
    check_appends(&decreasing, 2, true);
    check_appends(
        &src.replace("old(self.tag)", "old(self.tag) || self.tag == 42"),
        2,
        false,
    );
}

#[test]
fn adjacent_push_element_lengths() {
    let src = r#"fn straight() eff { mem } {
        let v: Vec<String> = vec_new();
        v.push(f"hello");
        v.push(f"world");
        let s = v.at(1);
        assert(s.len() == 5);
    }"#;
    check_appends(src, 2, false);
    check_appends(&src.replace("== 5", "== 6"), 2, true);
    check_appends(&src.replace("at(1)", "at(0)"), 2, false);
    for goal in [
        "seq_get(v.items, 0).len == 5",
        "seq_get(v.items, 0).len >= 0",
    ] {
        check_appends(
            &src.replace("let s = v.at(1);", "")
                .replace("s.len() == 5", goal),
            2,
            false,
        );
    }
    let mixed = src.replace(
        r#"v.push(f"world");"#,
        r#"v.push(f"x"); v.push(f"longer");"#,
    );
    check_appends(&mixed.replace("== 5", "== 1"), 3, false);
    check_appends(&mixed, 3, true);
}

#[test]
fn adjacent_push_last_of_300() {
    let pushes: String = (0..300)
        .map(|i| format!("v.push(f\"item{i}\");\n"))
        .collect();
    let src = format!(
        "fn straight() eff {{ mem }} {{
        let v: Vec<String> = vec_new();
        {pushes}
        let last = v.at(299);
        assert(last.len() == 7);
    }}"
    );
    check_appends(&src, 300, false);
}
