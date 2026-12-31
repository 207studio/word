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

const AREA:&str="enum Shape { Rect(i64,i64), Empty } fn area(s:Shape)->i64 {ret match s {Shape::Rect(w,h) if w>0 && h>0 && w<=10 && h<=10 => w*h, _=>0};} fn f(s:Shape)->i64 ens ret==area(s) {ret area(s);}";
const POS:&str="enum Sample { Value(i64), Empty } fn pos(s:Sample)->i64 {ret match s {Sample::Value(x) if x>0=>x, _=>0};} fn f(n:i64)->i64 ens ret==pos(Sample::Value(n)) {ret pos(Sample::Value(n));}";
const COUNT:&str="struct Counter {count:i64} enum Maybe {Some(Counter), None} fn f(n:i64)->Maybe req n>=0 ens match ret {Maybe::Some(s)=>s.count>=0, Maybe::None=>true} {ret Maybe::Some(Counter {count:n});}";
const NESTED:&str="enum Error {A, B(i64)} enum Res {Ok, Err(Error)} fn f(n:i64)->Res req n>=0 ens match ret {Res::Err(Error::B(i))=>i>=0, _=>true} {ret Res::Err(Error::B(n));}";
const SORT:&str="struct Rec {a:i64,b:i64} struct Vec<T> { x:T } fn sort_by<T,F:Fn(view T,view T)->bool>(view xs:Vec<T>,cmp:F)->bool {ret cmp(xs.x,xs.x);} fn main(view xs:Vec<Rec>)->bool {ret sort_by(xs,|a,b| true);}";
fn expand(src: &str) -> word_ast::Program {
    word_mono::elaborate_program_with(&parse(src), crate::checked_closure_plan).unwrap()
}
#[test]
fn constructors() {
    expect(POS, &[]);
    expect(
        &POS.replace("==pos(Sample::Value(n))", "==pos(Sample::Value(n))+1"),
        &["E_POSTCOND_FAIL"],
    );
}
#[test]
fn warm_sort() {
    let p = expand(SORT);
    let dir = std::env::temp_dir().join(format!("word_sort_{}", std::process::id()));
    let mut cache = word_hash::ProofCache::load(dir.to_str().unwrap());
    let run = |c: &mut word_hash::ProofCache| Verifier::new(&p).verify_program(c, true);
    let cold = run(&mut cache);
    assert!(cold.diagnostics.is_empty(), "{:?}", cold.diagnostics);
    let warm = run(&mut cache);
    assert_eq!(
        (warm.cached_hits, warm.fresh_queries),
        (cold.total_functions, 0)
    );
    std::fs::remove_dir_all(dir).unwrap();
}
#[test]
fn guarded_product() {
    expect(AREA, &[]);
    expect(
        &AREA.replace("ret area(s);", "ret 0;"),
        &["E_POSTCOND_FAIL"],
    );
    let literal = AREA
        .replace("==area(s)", "==area(Shape::Rect(2,3))")
        .replace("ret area(s);", "ret 6;");
    expect(&literal, &[]);
    expect(&literal.replace("ret 6;", "ret 0;"), &["E_POSTCOND_FAIL"]);
    expect(
        &literal
            .replace("Rect(2,3)", "Rect(0,3)")
            .replace("ret 6;", "ret 0;"),
        &[],
    );
    expect(
        &AREA.replace("==area(s)", "==area(s)+1"),
        &["E_POSTCOND_FAIL"],
    );
}
#[test]
fn ghost_guarded_product() {
    let src = "enum Shape { Rect(i64,i64), Empty }
        ghost fn area(s:Shape)->i64 {
            ret match s {
                Shape::Rect(w,h) if w>0 && h>0 && w<=10 && h<=10 => w*h,
                _ => 0,
            };
        }
        fn main()->i64 ens ret==area(Shape::Rect(3,4)) {ret 12;}";
    expect(src, &[]);
    expect(&src.replace("ret 12;", "ret 11;"), &["E_POSTCOND_FAIL"]);
    expect(
        &src.replace("Rect(3,4)", "Rect(11,4)")
            .replace("ret 12;", "ret 0;"),
        &[],
    );
    expect(
        &src.replace("ret match", "let limit=10; ret match")
            .replace("<=10", "<=limit"),
        &[],
    );
    expect(&src.replace(" && w<=10 && h<=10", ""), &["E_INT_OVERFLOW"]);
}

#[test]
fn constant_tag_guarded_product() {
    for qualifier in ["", "ghost "] {
        let src = format!(
            "enum Shape {{ Rect(i64,i64), Empty }}
            {qualifier}fn area(s:Shape)->i64 {{
                ret match s {{
                    Shape::Rect(w,h) if w>0 && h>0 && w<=10 && h<=10 => w*h,
                    _ => 0,
                }};
            }}
            fn main()->i64 ens ret==area(Shape::Empty) {{ret 0;}}"
        );
        expect(&src, &[]);
        expect(&src.replace("ret 0;", "ret 1;"), &["E_POSTCOND_FAIL"]);
    }
}

#[test]
fn constant_tag_guarded_square() {
    for (arg, correct, wrong) in [("Opt::Empty", 0, 1), ("Opt::Val(5)", 25, 24)] {
        let program = |result| {
            format!(
                "enum Opt {{ Val(i64), Empty }}
                fn square(s:Opt)->i64 {{
                    ret match s {{
                        Opt::Val(x) if x>0 && x<=10 => x*x,
                        _ => 0,
                    }};
                }}
                fn main()->i64 ens ret==square({arg}) {{ret {result};}}"
            )
        };
        expect(&program(correct), &[]);
        expect(&program(wrong), &["E_POSTCOND_FAIL"]);
    }
}

#[test]
fn ghost_unit_enum_match() {
    let src = "enum E { A, B }
        ghost fn g(e:E)->i64 {ret match e {E::A=>1,E::B=>2};}
        fn main()->i64 ens ret==g(E::B) {ret 2;}";
    expect(src, &[]);
    expect(&src.replace("ret 2;", "ret 1;"), &["E_POSTCOND_FAIL"]);
    let checked = src.replace(
        "->i64 {ret match",
        "->i64 req e==E::B ens ret==2 {ret match",
    );
    expect(&checked, &[]);
    expect(
        &checked.replace("ens ret==2", "ens ret==1"),
        &["E_POSTCOND_FAIL"],
    );
    expect(
        &checked.replace("g(E::B)", "g(E::A)"),
        &["E_CONTRACT_UNDECIDABLE"],
    );
}

#[test]
fn ghost_scalar_match() {
    let src = "ghost fn g(x:i64)->i64 {ret match x {0=>1,_=>2};}
        fn main()->i64 ens ret==g(0) {ret 1;}";
    expect(src, &[]);
    expect(&src.replace("g(0)", "g(1)"), &["E_POSTCOND_FAIL"]);
    let checked = src.replace("{ret match x", "req x>=0 ens ret>=1 {let y=x; ret match y");
    expect(&checked, &[]);
    expect(&checked.replace("ret>=1", "ret>=2"), &["E_POSTCOND_FAIL"]);
    expect(&checked.replace("let y=x", "ghost let y:i64=x"), &[]);
}

#[test]
fn ghost_scalar_match_checks_arms() {
    expect(
        "ghost fn g(x:i64)->i64 {ret match x {0=>1};}",
        &["E_PROOF_TYPE"],
    );
    let src = "ghost fn g(x:i64)->i64 {ret match x {0=>1,_=>x+1};}";
    expect(src, &["E_INT_OVERFLOW"]);
    expect(&src.replace("0=>1", "9223372036854775807=>1"), &[]);
    expect(
        &src.replace("{ret match", "req x>=0 {ret match"),
        &["E_INT_OVERFLOW"],
    );
}

#[test]
fn records_and_nested_enums() {
    for (src, pred) in [(COUNT, "s.count>=0"), (NESTED, "i>=0")] {
        expect(src, &[]);
        expect(
            &src.replace(pred, &pred.replace(">=", "<")),
            &["E_POSTCOND_FAIL"],
        );
    }
    expect(
        &NESTED.replace("Res::Err(Error::B(i))=>i>=0", "Res::Err(e)=>true"),
        &[],
    );
}
fn key(src: &str, origin: &str) -> String {
    let p = expand(src);
    let f = p
        .functions
        .iter()
        .find(|f| f.mono_origin.as_deref() == Some(origin))
        .unwrap();
    let r = Verifier::new(&p).verify_uncached();
    assert!(r.diagnostics.is_empty(), "{:?}", r.diagnostics);
    r.proof_hashes[&f.name].clone()
}
#[test]
fn opaque_instances_share_proofs() {
    assert_eq!(
        key(SORT, "sort_by"),
        key(&SORT.replace("Rec", "Item"), "sort_by")
    );
    let plain="struct Rec {a:i64,b:i64} fn pass<T>(view x:T)->i64 {ret 0;} fn use_it(view x:Rec)->i64 {ret pass(x);}";
    let k = |src: &str| key(src, "pass");
    assert_eq!(
        k(plain),
        k(&plain
            .replace("Rec", "Item")
            .replace("a:i64,b:i64", "n:bool"))
    );
    let with_inv = plain.replace("a:i64,b:i64}", "a:i64,b:i64} inv a > 0");
    let with_drop = plain.replace("fn pass", "drop Rec(self) {} fn pass");
    for src in [with_inv, with_drop] {
        assert_ne!(k(plain), k(&src));
        assert_ne!(k(&src), k(&src.replace("Rec", "Item")));
    }
    let field = SORT.replace("|a,b| true", "|a,b| a.a<b.a");
    assert_ne!(
        key(&field, "sort_by"),
        key(&field.replace("Rec", "Item"), "sort_by")
    );
}
#[test]
fn interface_replay() {
    let src="struct Data { size:i64 } pub iface Positive {fn read(view self)->i64 ens ret>=0;} impl Positive for Data {fn read(view self)->i64 {ret self.size;}}";
    let d = expect(src, &["E_IFACE_LISKOV_ENS"]);
    assert_eq!(d[0].cause, crate::DiagCause::RealCounterexample);
    let w = d[0].counterexample.as_ref().unwrap();
    assert!(w["self.size"] == w["ret"] && w["ret"] < 0);
    let d = expect(
        &src.replace("} pub", "} inv size>=0 pub"),
        &["E_IFACE_LISKOV_ENS"],
    );
    assert!(d[0].counterexample.is_none());
    assert_eq!(d[0].cause, crate::DiagCause::UnconfirmedCounterexample);
}
#[test]
fn callback_witness() {
    let d = expect(
        "fn main(){let cb=|x:i64{0..=10}| -> i64{0..=20} {ret x*3;};}",
        &["E_CLOSURE_RANGE"],
    );
    assert_eq!(d[0].classification(), "counterexample");
    let w = d[0].counterexample.as_ref().unwrap();
    assert!((0..=10).contains(&w["x"]) && w["ret"] == 3 * w["x"] && w["ret"] > 20);
}
#[test]
fn callback_effect() {
    let src="fn emit()->i64 eff {io} {io.println(1); ret 1;} fn run<F:Fn()->i64 eff {mem}>(f:F)->i64 eff {mem} {ret f();} fn main()->i64 eff {mem,io} {ret run(|| emit());}";
    let p = word_mono::elaborate_templates(&parse(src)).unwrap();
    let errors = Verifier::new(&p)
        .verify_modular_generics_uncached()
        .1
        .diagnostics;
    assert!(
        errors.iter().any(|d| d.code == "E_CLOSURE_EFFECT"
            && d.message.contains("`io`")
            && d.message.contains("eff { mem }")),
        "{errors:?}"
    );
    let msg = crate::check_closures(&p).unwrap_err();
    assert!(msg.contains("`io`") && msg.contains("eff { mem }"), "{msg}");
}
#[test]
fn no_duplicate_failures() {
    let p =
        expand("fn check(x:i64) req x>0 req x>0 {} fn main() eff {io} {check(0); io.println(1);}");
    let r = Verifier::new(&p)
        .with_cap_policy(crate::CrateCapPolicy::for_crate("root", Default::default()))
        .verify_uncached();
    for code in ["E_PRECOND_FAIL", "E_CAP_BUDGET_EXCEEDED"] {
        let items: Vec<_> = r.diagnostics.iter().filter(|d| d.code == code).collect();
        assert!(!items.is_empty(), "{r:?}");
        let keys: std::collections::BTreeSet<_> = items
            .iter()
            .map(|d| (&d.function, d.line, d.col, &d.message))
            .collect();
        assert_eq!(keys.len(), items.len(), "{items:?}");
    }
}

#[test]
fn modular_and_concrete_warm_obligations() {
    let dir = std::env::temp_dir().join(format!("word_modular_sort_{}", std::process::id()));
    let src=format!("{SORT} pub iface Size {{fn size(view self)->i64 ens ret>=0;}} impl Size for i64 {{fn size(view self)->i64 ens ret==1 {{ret 1;}}}} fn bound<T:Copy>(x:T,n:i64)->i64 ens ret==n {{ret n;}}");
    let run = |src: &str| {
        let mut cache = word_hash::ProofCache::load(dir.to_str().unwrap());
        let templates = word_mono::elaborate_templates(&parse(src)).unwrap();
        let first = Verifier::new(&templates)
            .verify_modular_generics(&mut cache, true)
            .1;
        let second = Verifier::new(&expand(src)).verify_program(&mut cache, true);
        [first, second]
    };
    let cold = run(&src);
    let warm = run(&src);
    for (a, b) in cold.iter().zip(&warm) {
        assert!(
            a.diagnostics.is_empty() && b.diagnostics.is_empty(),
            "{cold:?} {warm:?}"
        );
        assert!(a.fresh_queries > 0, "{a:?}");
        assert_eq!(b.cached_hits, a.total_functions);
        assert_eq!(b.fresh_queries, 0);
    }
    let changed = run(&src.replace("ret>=0", "ret>=2"));
    assert!(changed[0]
        .diagnostics
        .iter()
        .any(|d| d.code == "E_IFACE_LISKOV_ENS"));
    std::fs::remove_dir_all(dir).unwrap();
}
#[test]
fn generic_calls_observe_layout_and_fields() {
    let source="struct Rec {a:i64} fn size<T>(view x:T)->i64 {ret mem.size_of::<T>();} fn test(view x:Rec)->i64 {ret size(x);}";
    assert_ne!(
        key(source, "size"),
        key(&source.replace("Rec", "Item"), "size")
    );
    let helper="struct Rec {a:i64} fn read(view x:Rec)->i64 {ret x.a;} fn read_through<T>(view x:T,view y:Rec)->i64 {ret read(y);} fn test(view x:Rec)->i64 {ret read_through(x,x);}";
    assert_ne!(
        key(helper, "read_through"),
        key(&helper.replace("Rec", "Item"), "read_through")
    );
}

#[test]
fn generic_struct_and_enum_payloads() {
    for (src,condition) in [
        ("struct Counter {count:i64} enum Option<T>{Some(T),None} fn f(n:i64)->Option<Counter> req n>=0 ens match ret {Option::Some(s)=>s.count>=0,Option::None=>true} {ret Option::Some(Counter{count:n});}","s.count>=0"),
        ("enum Err {A, B(i64)} enum Result<T,E>{Ok(T),Err(E)} fn f(n:i64)->Result<i64,Err> req n>=0 ens match ret {.Err(.B(i))=>i>=0,_=>true} {ret Result::Err(Err::B(n));}","i>=0"),
        ("struct Dim {w:i64,h:i64} enum Shape {Rect(Dim),Empty} fn area(s:Shape)->i64 {ret match s { .Rect(d) if d.w>0 && d.h>0 && d.w<=10 && d.h<=10 => d.w*d.h,_=>0};} fn f(s:Shape)->i64 ens ret==area(s) {ret area(s);}","ret==area(s)"),
    ]{
        expect(src,&[]);
        expect(&src.replace(condition,&format!("!({condition})")),&["E_POSTCOND_FAIL"]);
    }
}
