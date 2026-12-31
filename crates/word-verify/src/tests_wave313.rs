use crate::{Diagnostic, Verifier};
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
        .filter(|_| issues.is_empty())
        .map(|p| Verifier::new(&p).verify_uncached().diagnostics)
        .unwrap_or_default();
    (issues, diags)
}

const PAIR:&str="struct Pair {a:i64,b:i64} fn f(x:i64,y:i64)->Pair ens match ret {Pair{a,b}=>a==x && b==y} {ret Pair{a:x,b:y};}";
const OK:&str="struct Pair {a:i64,b:i64} enum Res {Ok(Pair), Err(i64)} fn f(x:i64)->Res ens match ret {.Ok(Pair{a,b})=>a+b==x, .Err(_)=>true} {ret Res::Ok(Pair{a:x,b:0});}";
const NEST:&str="enum Error {Worse(i64,i64), Bad} enum Res {Ok(i64), Err(Error)} fn f(x:i64,y:i64)->Res req x<y ens match ret {.Ok(v)=>v>=0, .Err(.Worse(p,q))=>p<q, _=>true} {ret Res::Err(Error::Worse(x,y));}";
const SPAN:&str="struct Span {lo:i64,hi:i64} struct Rec {span:Span} enum Res {Ok(Rec), Err} fn f(x:i64,y:i64)->Res req x<=y ens match ret {.Ok(r)=>r.span.lo<=r.span.hi, _=>true} {ret Res::Ok(Rec{span:Span{lo:x,hi:y}});}";
const CMD:&str="enum Cmd {Add(i64,i64),Remove(i64)} fn f(sku:i64,q:i64)->Cmd ens ret==Cmd::Add(sku,q) {ret Cmd::Add(sku,q);}";
const SIZE: &str =
    "fn f()->i64 ens ret==mem.size_of::<i64>() {assert(mem.size_of::<i64>()==8);ret 8;}";
const FIELD: &str = "struct S {v:i64{0..=3}} fn f()->S {ret S{v:7};}";
const ARRAY: &str = "fn f()->i64 {let a=[1,2,3]; ret a[5];}";
const TEXT: &str = r#"fn f(view text:Slice<u8>) req text.len<64 {} fn g(){f("aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa");}"#;
const IFACE:&str="pub iface I {fn f(view self)->i64 ens ret<=10;} impl I for i64 {fn f(view self)->i64 ens ret<=20 {ret 20;}}";
const CAPTURE: &str = "fn f(k:i64{0..=91}){let cb=|x:i64{0..=10}| -> i64{0..=100} {ret k+x;};}";
const OVER: &str = "fn f(i:i64)->i64 {ret -10-i;}";
const MOVED:&str="struct B {ptr:i64} drop B(self) eff {mem,raw_mem} {mem.free(self.ptr,8);} fn take(b:B) eff {mem,raw_mem} {} fn f() eff {mem,raw_mem} {let b=B{ptr:mem.alloc(8)};take(b);take(b);}";
const CALLBACK:&str="fn run<F: Fn(i64{0..100})->i64>(f:F)->i64 {ret f(42);} fn test()->i64 {ret run(|x:i64{1..100}| x);}";

fn expect(src: &str, codes: &[&str]) -> Vec<Diagnostic> {
    let (issues, d) = check(&parse(src));
    assert!(issues.is_empty(), "{src}\n{issues:?}\n{d:?}");
    assert_eq!(
        d.iter().map(|v| v.code).collect::<Vec<_>>(),
        codes,
        "{src}\n{d:?}"
    );
    d
}

fn witness(src: &str, code: &str) -> crate::confirm::Model {
    let d = expect(src, &[code]).remove(0);
    assert_eq!(
        d.cause,
        crate::DiagCause::RealCounterexample,
        "{src}\n{d:?}"
    );
    assert_eq!(d.classification(), "counterexample");
    assert!(!d.message.contains("unconfirmed") && !d.hint().contains("condition may be valid"));
    d.counterexample
        .clone()
        .unwrap_or_else(|| panic!("{src}\n{d:?}"))
}

#[test]
fn direct_record() {
    expect(PAIR, &[]);
    expect(&PAIR.replace("a==x", "a!=x"), &["E_POSTCOND_FAIL"]);
    expect(&PAIR.replace("a==x && b==y", "a"), &["E_PROOF_TYPE"]);
}

#[test]
fn payload_record() {
    expect(OK, &[]);
    expect(&OK.replace("a+b==x", "a+b!=x"), &["E_POSTCOND_FAIL"]);
}

#[test]
fn nested_tuple() {
    expect(NEST, &[]);
    expect(&NEST.replace("p<q", "p>=q"), &["E_POSTCOND_FAIL"]);
    expect(&NEST.replace("Error::Worse(x,y)", "Error::Bad"), &[]);
}

#[test]
fn nested_fields() {
    expect(SPAN, &[]);
    expect(&SPAN.replace("lo<=r", "lo>r"), &["E_POSTCOND_FAIL"]);
}

#[test]
fn constructor_fields() {
    expect(CMD, &[]);
    for replacement in ["Add(q,sku)", "Add(sku,sku)", "Remove(sku)"] {
        expect(
            &CMD.replace("ret Cmd::Add(sku,q)", &format!("ret Cmd::{replacement}")),
            &["E_POSTCOND_FAIL"],
        );
    }
    let one = CMD.replace("Add(sku,q)", "Remove(q)");
    expect(&one, &[]);
    expect(
        &one.replace("ret Cmd::Remove(q)", "ret Cmd::Remove(sku)"),
        &["E_POSTCOND_FAIL"],
    );
}

#[test]
fn size_constant() {
    expect(SIZE, &[]);
    expect(&SIZE.replace("ret 8", "ret 4"), &["E_POSTCOND_FAIL"]);
    expect(&SIZE.replace("()==8", "()==4"), &["E_ASSERT_FAIL"]);
    expect(
        "struct P {a:i64,b:i64} fn f(){assert(mem.size_of::<P>()==16);}",
        &[],
    );
}

#[test]
fn alignment_constant() {
    let src = SIZE.replace("size_of", "align_of");
    expect(&src, &[]);
    expect(&src.replace("ret 8", "ret 4"), &["E_POSTCOND_FAIL"]);
    expect(&src.replace("()==8", "()==4"), &["E_ASSERT_FAIL"]);
    expect(
        "struct P {a:i64,b:i64} fn f(){assert(mem.align_of::<P>()==8);}",
        &[],
    );
}

#[test]
fn unknown_layout_and_impure_calls() {
    for name in ["mem.size_of", "mem.align_of"] {
        let src = format!("fn f<T>() ->i64 ens ret=={name}::<T>() {{ret 8;}}");
        let p = word_mono::elaborate_templates(&parse(&src)).unwrap();
        let d = Verifier::new(&p).verify_uncached().diagnostics;
        assert!(
            matches!(d.as_slice(),[v] if v.code=="E_PROOF_PURITY"),
            "{d:?}"
        );
    }
    expect("fn f(){assert(mem.alloc(8)==0);}", &["E_PROOF_PURITY"]);
}

#[test]
fn range_writes() {
    expect(&FIELD.replace("v:7", "v:3"), &[]);
    let w = witness(FIELD, "E_RANGE_WRITE");
    assert_eq!((w["value"], w["lower_bound"], w["upper_bound"]), (7, 0, 3));
    let param = "fn f(x:i64{0..=3}) {} fn g(){f(7);}";
    assert_eq!(witness(param, "E_PRECOND_FAIL")["x"], 7);
    expect(&param.replace("f(7)", "f(3)"), &[]);
}

#[test]
fn array_bounds() {
    for src in [ARRAY, "fn f(inout a:[i64;3]){a[5]=1;}"] {
        let w = witness(src, "E_BOUNDS_UNPROVEN");
        assert_eq!((w["index"], w["len"]), (5, 3));
        expect(&src.replace("[5]", "[2]"), &[]);
    }
}

#[test]
fn literal_length() {
    assert_eq!(witness(TEXT, "E_PRECOND_FAIL")["text.len"], 70);
    expect(&TEXT.replace("<64", "<=70"), &[]);
    let utf8 = TEXT.replace(&"a".repeat(70), &"é".repeat(32));
    assert_eq!(witness(&utf8, "E_PRECOND_FAIL")["text.len"], 64);
}

#[test]
fn interface_result() {
    assert_eq!(witness(IFACE, "E_IFACE_LISKOV_ENS")["ret"], 20);
    expect(&IFACE.replace("20", "10"), &[]);
    let safe = expect(&IFACE.replace("ret 20", "ret 9"), &["E_IFACE_LISKOV_ENS"]);
    assert_eq!(safe[0].cause, crate::DiagCause::ContractCounterexample);
    assert!((11..=20).contains(&safe[0].counterexample.as_ref().unwrap()["ret"]));
}

#[test]
fn capture_range() {
    let w = witness(CAPTURE, "E_CLOSURE_RANGE");
    assert_eq!((w["k"], w["x"], w["ret"]), (91, 10, 101));
    expect(&CAPTURE.replace("=91", "=90"), &[]);
}

#[test]
fn subtraction_overflow() {
    let w = witness(OVER, "E_INT_OVERFLOW");
    assert!(-10 - w["i"] < i128::from(i64::MIN));
    assert_eq!(w["result"], -10 - w["i"]);
    assert_eq!(w["lower_bound"], i128::from(i64::MIN));
    let w = witness(
        "fn f(){let k=-10;let cb=|i:i64| -> i64 {ret k-i;};}",
        "E_INT_OVERFLOW",
    );
    assert_eq!(w["k"], -10);
    assert!(w["k"] - w["i"] < w["lower_bound"]);
    expect(&OVER.replace("{ret", "req i<=100 {ret"), &[]);
}

#[test]
fn moved_owners() {
    expect(MOVED, &["E_USE_AFTER_MOVE"]);
    expect(&MOVED.replace("take(b);take(b);", "take(b);"), &[]);
    expect("fn f() -> i64 eff {mem,raw_mem} {let p=mem.alloc(8); mem.free(p,8); ret mem.load_i64(p,0);}", &["E_USE_AFTER_FREE"]);
}

#[test]
fn closure_input() {
    let (issues, d) = check(&parse(CALLBACK));
    assert!(
        matches!(issues.as_slice(), [e] if e.contains("E_CLOSURE_RANGE")) && d.is_empty(),
        "{issues:?} {d:?}"
    );
    expect(&CALLBACK.replace("1..100", "0..100"), &[]);
}

#[test]
fn effect_budget() {
    let p = word_mono::elaborate_program(&parse("fn emit() eff {io,clock} {io.println(clock.now_ns());} fn f() eff {io,clock} {emit(); emit();}")).unwrap();
    let report = Verifier::new(&p)
        .with_cap_policy(crate::CrateCapPolicy::for_crate("root", Default::default()))
        .verify_uncached();
    let d = report.diagnostics;
    assert_eq!(d.len(), 4, "{d:?}");
    for function in ["emit", "f"] {
        for effect in ["clock", "io"] {
            let matches: Vec<_> = d
                .iter()
                .filter(|v| {
                    v.code == "E_CAP_BUDGET_EXCEEDED"
                        && v.function == function
                        && v.effect() == Some(effect)
                })
                .collect();
            assert_eq!(matches.len(), 1, "{d:?}");
            assert!(matches[0]
                .to_json()
                .contains(&format!(r#""effect": "{effect}""#)));
        }
    }
    assert!(Verifier::new(&p).verify_uncached().diagnostics.is_empty());
}
