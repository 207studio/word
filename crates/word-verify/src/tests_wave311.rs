use crate::{DiagCause, Diagnostic, Verifier};
use word_parse::{lexer::tokenize, parser::Parser};

fn parse(src: &str) -> word_ast::Program {
    Parser::new(tokenize(src).unwrap())
        .parse_program_raw()
        .unwrap()
}

fn check(p: &word_ast::Program) -> (Vec<String>, Vec<Diagnostic>) {
    let (expanded, issues, _) = word_mono::diagnose_program(p, |resolved, issues| {
        crate::collect_closure_plan(
            resolved,
            &word_cap::CrateCapPolicy::unrestricted(),
            &crate::ProofOptions::default(),
            issues,
        )
    });
    let diags = expanded
        .map(|p| Verifier::new(&p).verify_uncached().diagnostics)
        .unwrap_or_default();
    (issues, diags)
}

fn diagnostics(src: &str) -> Vec<Diagnostic> {
    let (issues, diags) = check(&parse(src));
    assert!(issues.is_empty(), "{src}\n{issues:?}");
    diags
}

fn expect(src: &str, codes: &[&str]) -> Vec<Diagnostic> {
    let diags = diagnostics(src);
    assert_eq!(
        diags.iter().map(|d| d.code).collect::<Vec<_>>(),
        codes,
        "{src}\n{diags:?}"
    );
    diags
}

#[test]
fn payload_helpers() {
    for arms in [
        "Res::Ok(v)=>v, Res::Err(c)=>c",
        "Res::Ok(v) if v>0=>v, Res::Ok(x)=>0, Res::Err(c)=>c",
    ] {
        let decl = format!(
            "enum Res {{ Ok(i64), Err(i64) }} fn score(r:Res)->i64 {{ret match r {{ {arms} }};}}"
        );
        let src = format!("{decl} fn f(r:Res)->i64 ens ret==score(r) {{ret score(r);}}");
        expect(&src, &[]);
        expect(
            &src.replace("==score(r)", "==score(r)+1"),
            &["E_POSTCOND_FAIL"],
        );
        expect(
            &format!("{decl} fn test(r:Res) req score(r)==3 {{assert(score(r)==3);}}"),
            &[],
        );
    }
}

#[test]
fn payload_guard_fallback() {
    let src = "enum Res { Ok(i64), Err(i64) } fn score(r:Res)->i64 {ret match r {Res::Ok(v) if v>0=>v, Res::Ok(x)=>0, Res::Err(c)=>c};} fn f(r:Res)->i64 req r==Res::Ok(-3) ens ret==score(r) {ret 0;}";
    expect(src, &[]);
    expect(&src.replace("ret 0;", "ret 1;"), &["E_POSTCOND_FAIL"]);
}

#[test]
fn conditional_helpers() {
    for prefix in ["ghost ", ""] {
        let src = format!("{prefix}fn g(a:i64,b:i64)->i64 {{ret if a<=b {{a}} else {{b}};}} fn f(x:i64)->i64 ens ret==g(x,5) {{ret min(x,5);}}");
        expect(&src, &[]);
        expect(&src.replace("min(", "max("), &["E_POSTCOND_FAIL"]);
    }
    expect("fn emit()->i64 eff {io} {ret 0;} fn g(a:i64)->i64 eff {io} {ret if a<0 {emit()} else {a};} fn f(x:i64)->i64 ens ret==g(x) {ret 1;}", &["E_PROOF_PURITY"]);
}

#[test]
fn unresolved_runtime_if_is_rejected() {
    let program = parse("fn g(a:i64,b:i64)->i64 {ret if a<=b {a} else {b};}");
    let diags = Verifier::new(&program).verify_uncached().diagnostics;
    assert!(
        diags
            .iter()
            .any(|d| d.code == "E_TYPE_MISMATCH"
                && d.message.contains("unresolved control expression")),
        "{diags:?}"
    );
}

#[test]
fn ghost_if_precondition_in_contract() {
    let src = "ghost fn g(a:i64,b:i64)->i64 req a>=0 {ret if a<=b {a} else {b};}
               pub fn f(x:i64)->i64 req x>=0 ens ret==g(x,5) {ret min(x,5);}";
    expect(src, &[]);
    expect(&src.replace("req x>=0", ""), &["E_CONTRACT_UNDECIDABLE"]);
    expect(&src.replace("min(", "max("), &["E_POSTCOND_FAIL"]);
}

#[test]
fn ghost_if_postconditions() {
    let src = "ghost fn g(a:i64,b:i64)->i64 ens ret<=a && ret<=b {ret if a<=b {a} else {b};}";
    expect(src, &[]);
    expect(
        &src.replace("ret<=a && ret<=b", "ret>a"),
        &["E_POSTCOND_FAIL"],
    );
}

#[test]
fn ghost_if_nested_clamp() {
    expect(
        "ghost fn clamp(x:i64,lo:i64,hi:i64)->i64 req lo<=hi ens lo<=ret && ret<=hi {
            ret if x<lo {lo} else {if x>hi {hi} else {x}};
        }",
        &[],
    );
}

#[test]
fn ghost_if_guarded_overflow() {
    let src = "ghost fn g(a:i64,b:i64)->i64 req a>=0 {ret if a<=b {a+1} else {b};}";
    expect(src, &["E_INT_OVERFLOW"]);
    expect(&src.replace("a<=b", "a<b"), &[]);
    expect(&src.replace("{a+1} else {b}", "{a} else {b+1}"), &[]);
}

#[test]
fn ghost_if_boolean_and_lemma() {
    expect(
        "ghost fn g(a:i64)->bool ens ret {ret if a>=0 {a>=0} else {a<0};}
         lemma fn lower(a:i64,b:i64) {let m=if a<=b {a} else {b}; assert(m<=a);}",
        &[],
    );
}

#[test]
fn std_clamp() {
    let def = include_str!("../../../std/word-std/crates/std-core/src/lib.word")
        .split_once("pub fn clamp_i64")
        .unwrap()
        .1
        .split_once("pub fn checked_add_i64")
        .unwrap()
        .0;
    for (value, count) in [("std_core::clamp_i64(x,lo,hi)", 0), ("x", 1)] {
        let mut p=parse(&format!("pub fn clamp_i64{def} fn f(x:i64,lo:i64,hi:i64)->i64 req lo<=hi ens ret==std_core::clamp_i64(x,lo,hi) {{ret {value};}}"));
        p.functions[0].crate_name = "std_core".into();
        p.functions[1].crate_name = "app".into();
        let (issues, d) = check(&p);
        assert!(issues.is_empty(), "{issues:?}");
        assert_eq!(d.len(), count, "{d:?}");
        assert!(d.iter().all(|e| e.code == "E_POSTCOND_FAIL"), "{d:?}");
    }
}

#[test]
fn slice_offset() {
    let src = "fn f(view xs:Slice<i64>, k:i64)->i64 req 0<=k && k<xs.len {ret xs[k+1];}";
    expect(&src.replace("xs[k+1]", "xs[k]"), &[]);
    let d = expect(src, &["E_SLICE_BOUNDS"]);
    let w = d[0].counterexample.as_ref().unwrap();
    assert_eq!(w["k"] + 1, w["xs.len"]);
    assert!(diagnostics(&src.replace(" && k<xs.len", ""))
        .iter()
        .any(|d| d.code == "E_INT_OVERFLOW"));
}

#[test]
fn callback_effect() {
    let src = "fn emit()->i64 eff {io} {io.println(1); ret 1;} fn run<F:Fn()->i64>(f:F)->i64 {ret f();} fn main()->i64 eff {io} {ret run(|| emit());}";
    let (issues, _) = check(&parse(src));
    assert_eq!(issues.len(), 1, "{issues:?}");
    assert!(issues[0].contains("E_CLOSURE_EFFECT"), "{issues:?}");
    expect(&src.replace("|| emit()", "|| 1"), &[]);
}

#[test]
fn callback_range() {
    let src = "fn main(){let cb=|x:i64{0..=10}| -> i64{0..=20} {ret x*3;};}";
    let (issues, _) = check(&parse(src));
    assert!(
        issues
            .iter()
            .any(|m| m.contains("E_POSTCOND_FAIL") && m.contains("x = ") && m.contains("ret = ")),
        "{issues:?}"
    );
    expect(&src.replace("x*3", "x*2"), &[]);
}

#[test]
fn replay_capture() {
    for (site, code) in [
        ("assert(n==6)", "E_ASSERT_FAIL"),
        ("require(n)", "E_PRECOND_FAIL"),
    ] {
        let src = format!("fn require(x:i64) req x==6 {{}} fn main(){{let n=1; let g=|x:i64{{0..=10}}| {{n+=x;}}; g(5); {site};}}");
        for body in ["n+=x;", "if n==1 {n+=x;}"] {
            let src = src.replace("n+=x;", body);
            let replay = |src: &str| {
                let (issues, d) = check(&parse(src));
                assert!(
                    issues
                        .iter()
                        .all(|m| body == "n+=x;" && m.contains("E_INT_OVERFLOW")),
                    "{issues:?}"
                );
                assert!(
                    d.iter()
                        .all(|e| e.code == code || body == "n+=x;" && e.code == "E_INT_OVERFLOW"),
                    "{d:?}"
                );
                d
            };
            let d = replay(&src);
            assert!(
            d.iter()
                .filter(|e| e.code == code)
                .all(|e| e.counterexample.is_none() && e.cause != DiagCause::RealCounterexample),
            "{d:?}"
        );
            let d = replay(&src.replace("==6", "==7"));
            assert!(
                d.iter().any(|e| e.code == code
                    && e.cause == DiagCause::RealCounterexample
                    && e.counterexample
                        .as_ref()
                        .is_some_and(|w| w.get("n") == Some(&6))),
                "{d:?}"
            );
        }
    }
    expect(
        "fn require(x:i64) req x==6 {} fn main(){let n=1; n+=5; assert(n==6); require(n);}",
        &[],
    );
}

#[test]
fn unsupported_capture_replay() {
    let src = "fn main(){let n=1; let g=|x:i64{0..=10}| -> i64 {n=x+1; ret n;}; let y=g(5); assert(n==7);}";
    let d = expect(src, &["E_ASSERT_FAIL"]);
    assert!(
        d.iter().all(|e| e.code == "E_ASSERT_FAIL"
            && e.counterexample.is_none()
            && e.cause != DiagCause::RealCounterexample),
        "{d:?}"
    );
}
