use crate::{Verifier, VerifyReport};
use word_parse::{lexer::tokenize, parser::Parser};

fn program(src: &str) -> word_ast::Program {
    let ast = Parser::new(tokenize(src).unwrap()).parse_program().unwrap();
    word_mono::elaborate_program(&ast).unwrap()
}

fn verify(src: &str) -> VerifyReport {
    let p = program(src);
    Verifier::new(&p).verify_uncached()
}

fn passes(src: &str) -> VerifyReport {
    let report = verify(src);
    assert!(
        report.diagnostics.is_empty(),
        "{src}\n{:?}",
        report.diagnostics
    );
    report
}

fn fails(src: &str, code: &str) {
    let r = verify(src);
    assert!(
        r.diagnostics.iter().any(|d| d.code == code),
        "{src}\n{:?}",
        r.diagnostics
    );
}

fn sort(body: &str) -> String {
    format!(
        "fn sort_like<F: Fn(i64, i64) -> i64>(xs:i64, cmp:F)->i64 {{ret cmp(xs, 2);}}
        fn main()->i64 {{ret sort_like(1, |a,b| {body});}}"
    )
}

#[test]
fn comparator_keys() {
    let left = passes(&sort("a -% b"));
    let right = passes(&sort("b -% a"));
    let hash = |r: &VerifyReport, prefix: &str| {
        r.proof_hashes
            .iter()
            .find(|(k, _)| k.starts_with(prefix))
            .unwrap()
            .1
            .clone()
    };
    assert_ne!(hash(&left, "__closure_"), hash(&right, "__closure_"));
    assert_eq!(hash(&left, "sort_like__g_"), hash(&right, "sort_like__g_"));
    assert_ne!(
        hash(&passes(&sort("a")), "sort_like__g_"),
        hash(&passes(&sort("b")), "sort_like__g_")
    );
    let mut changed = program(&sort("a -% b"));
    let predicate = program("fn nonnegative(a:i64) req a>=0 {}");
    let callback = changed
        .functions
        .iter_mut()
        .find(|f| word_ast::is_closure_body_name(&f.name))
        .unwrap();
    callback
        .requires
        .clone_from(&predicate.functions[0].requires);
    let report = Verifier::new(&changed).verify_uncached();
    assert_ne!(hash(&left, "sort_like__g_"), hash(&report, "sort_like__g_"));
    assert!(
        report
            .diagnostics
            .iter()
            .any(|d| d.code == "E_PRECOND_FAIL"),
        "{:?}",
        report.diagnostics
    );
}

#[test]
fn comparator_cache_reuse() {
    let dir = std::env::temp_dir().join(format!(
        "word_wave310_{}_{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    let mut cache = word_hash::ProofCache::load(dir.to_str().unwrap());
    let mut run = |body| {
        let p = program(&sort(body));
        let report = Verifier::new(&p).verify_program(&mut cache, true);
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        report
    };
    let before = run("a -% b");
    let after = run("b -% a");
    assert_eq!(before.cached_hits, 0);
    let shared = after
        .proof_hashes
        .values()
        .filter(|digest| before.proof_hashes.values().any(|h| h == *digest))
        .count();
    assert!(shared > 0);
    assert_eq!(after.cached_hits, shared);
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn different_capture_values_invalidate_readers() {
    let source = |n| sort("a -% k").replace("ret sort_like", &format!("let k={n}; ret sort_like"));
    let key = |n| {
        passes(&source(n))
            .proof_hashes
            .into_iter()
            .find(|(name, _)| name.starts_with("sort_like__g_"))
            .unwrap()
            .1
    };
    assert_ne!(key(1), key(2));
}

#[test]
fn nested_comparator_instances() {
    let src = "enum Order { Less, Same, More }
        fn compare(a:i64,b:i64)->Order {if a<b {ret Order::Less;} if b<a {ret Order::More;} ret Order::Same;}
        fn inner<F:Fn(view i64,view i64)->Order>(x:i64,cmp:F)->Order {ret cmp(x,2);}
        fn outer<F:Fn(view i64,view i64)->Order>(x:i64,cmp:F)->Order {ret inner(x,cmp);}
        fn main()->Order {ret outer(1,|a,b|compare(a,b));}";
    let left = passes(src);
    let right = passes(&src.replace("compare(a,b)", "compare(b,a)"));
    for prefix in ["inner__g_", "outer__g_"] {
        let key = |r: &VerifyReport| {
            r.proof_hashes
                .iter()
                .find(|(k, _)| k.starts_with(prefix))
                .unwrap()
                .1
                .clone()
        };
        assert_eq!(key(&left), key(&right));
    }
}

#[test]
fn observed_wrapping_result_is_not_erased() {
    let src = "fn check<F:Fn(i64,i64)->i64>(cmp:F) {let x=cmp(4,1); assert(x==3);}
        fn main(){check(|a,b|a -% b);}";
    let before = passes(src);
    let after = verify(&src.replace("a -% b", "b -% a"));
    assert!(
        after.diagnostics.iter().any(|d| d.code == "E_ASSERT_FAIL"),
        "{:?}",
        after.diagnostics
    );
    let key = |r: &VerifyReport| {
        r.proof_hashes
            .iter()
            .find(|(k, _)| k.starts_with("check__g_"))
            .unwrap()
            .1
            .clone()
    };
    assert_ne!(key(&before), key(&after));
}

#[test]
fn creation_bounds() {
    let src =
        "const SCALE:i64=10; fn main()->i64 {let k=5; let f=|v:i64{0..=100}| v*k+SCALE; ret 0;}";
    passes(src);
    fails(
        &src.replace("k=5", "k=9223372036854775807"),
        "E_INT_OVERFLOW",
    );
}

#[test]
fn creation_slice() {
    let src = "fn f(view xs:Slice<i64>) req xs.len==3 {let cb=|| xs[2];}";
    passes(src);
    fails(&src.replace("[2]", "[3]"), "E_SLICE_BOUNDS");
    fails("fn f(view xs:Slice<i64>) req xs.len==3 {let k=2; let i=0; while i<2 {let cb=|| xs[k]; cb(); k=1000; i+=1; }}", "E_SLICE_BOUNDS");
}

#[test]
fn creation_slice_proof_keys_and_diagnostics() {
    let src = "fn f(view xs:Slice<i64>) req xs.len==3 {let cb=|| xs[2];}";
    let before = passes(src).proof_hashes;
    let moved = passes(&format!("\n{src}")).proof_hashes;
    assert_eq!(before, moved);
    let changed = passes(&src.replace("==3", "==4")).proof_hashes;
    let key = before
        .keys()
        .find(|k| word_ast::is_closure_body_name(k))
        .unwrap();
    assert_ne!(before[key], changed[key]);
    let report =
        verify("fn f(view xs:Slice<i64>) req xs.len==3 {let cb=|| xs[2]; assert(xs.len==4);}");
    assert!(
        report.diagnostics.iter().any(|d| d.code == "E_ASSERT_FAIL"),
        "{:?}",
        report.diagnostics
    );
    assert!(!format!("{:?}", report.diagnostics).contains("_slot_"));
}

#[test]
fn bad_param_contradiction() {
    let src = "fn bad_param_contradiction(view xs:Slice<i64>) req xs.len==100 {
        let cb=|view xs:Slice<i64>| {assert(xs.len==100); ret xs[50];};
    }";
    fails(src, "E_ASSERT_FAIL");
    fails(&src.replace("assert(xs.len==100);", ""), "E_SLICE_BOUNDS");
}

#[test]
fn bad_nested() {
    fails(
        "fn bad_nested(view xs:Slice<i64>) req xs.len==100 {
            let a:[i64;1]=[42];
            let short=slice.from_array(a,0,1);
            let outer_cb=|view xs:Slice<i64>| {
                let inner_cb=|| xs[50];
                ret 0;
            };
            let _=outer_cb(short);
        }",
        "E_SLICE_BOUNDS",
    );
}

#[test]
fn nested_creation_slice() {
    let src = "fn f() {
        let a=[1,2,3];
        let s=slice.from_array(a,0,3);
        let outer_cb=|view xs:Slice<i64>| {
            let inner_cb=|| xs[2];
            ret 0;
        };
        let _=outer_cb(s);
    }";
    passes(src);
    fails(&src.replace("xs[2]", "xs[3]"), "E_SLICE_BOUNDS");
}

#[test]
fn branch_creation_slice() {
    let src = "fn f(c:bool,view s1:Slice<i64>,view s2:Slice<i64>) req s1.len==1 && s2.len==5 {
        if c {let cb=|| s1[2];} else {let cb=|| s2[2];}
    }";
    fails(src, "E_SLICE_BOUNDS");
    passes(&src.replace("s1[2]", "s1[0]"));
}

#[test]
fn shared_creation_slice_intersects_guards() {
    let src = "fn f(view s:Slice<i64>) {
        if s.len==1 {let cb=|| s[2];}
        if s.len==5 {}
    }";
    for (len, valid) in [(1, false), (3, true)] {
        let mut p = program(&src.replace("==1", &format!("=={len}")));
        let f = p.functions.iter_mut().find(|f| f.name == "f").unwrap();
        let [first, second] = f.body.as_mut_slice() else {
            panic!()
        };
        let word_ast::StmtKind::If { then_body, .. } = &first.kind else {
            panic!()
        };
        let word_ast::StmtKind::If {
            then_body: other, ..
        } = &mut second.kind
        else {
            panic!()
        };
        other.clone_from(then_body);
        let errors = Verifier::new(&p).verify_uncached().diagnostics;
        if valid {
            assert!(errors.is_empty(), "{errors:?}");
        } else {
            assert!(
                errors.iter().any(|d| d.code == "E_SLICE_BOUNDS"),
                "{errors:?}"
            );
        }
    }
}

#[test]
fn impossible_extern_call() {
    let src = r#"extern "C" fn ext(n:i64)->i64 req n>=0 ens ret*ret==n eff {ffi};
        fn main()->i64 eff {ffi} {let x=ext(2); assert(x==1); ret x;}"#;
    let r = verify(src);
    assert_eq!(r.diagnostics.len(), 1, "{:?}", r.diagnostics);
    assert_eq!(r.diagnostics[0].code, "E_EXTERN_ENS_UNSAT");
    fails(&src.replace("ext(2)", "ext(4)"), "E_ASSERT_FAIL");
}

#[test]
fn dead_slice() {
    let src = "fn f(){let a=[1,2,3]; let s=slice.from_array(a,0,3); a[0]=9; assert(a[0]==9);}";
    passes(src);
    fails(&src.replace("assert(a", "assert(s"), "E_ALIAS_CONFLICT");
    fails(&src.replace("==9", "==1"), "E_ASSERT_FAIL");
    passes(&src.replace("a[0]=9;", "assert(s.len==3); a[0]=9;"));
}

#[test]
fn tuple_result() {
    let src = "fn divmod(a:i64,b:i64)->(i64,i64) req 0<=a && a<=100 && 1<=b && b<=10
        ens match ret { (q,r) => 0<=r && r<b && q>=0 } {ret (a/b,a%b);}";
    passes(src);
    fails(&src.replace("r<b", "r>b"), "E_POSTCOND_FAIL");
}

#[test]
fn tuple_literal() {
    let src =
        "fn f(a:i64,b:i64)->bool ens match (b,a,3) { (a,b,c) => ret == (a<b && c==3) } {ret b<a;}";
    passes(src);
    fails(&src.replace("ret b<a", "ret a<b"), "E_POSTCOND_FAIL");
}

#[test]
fn two_branch_helpers() {
    for tail in ["ret b;", "else {ret b;}"] {
        let src = format!(
            "fn low(a:i64,b:i64)->i64 {{if a<b {{ret a;}} {tail}}}
            fn f(a:i64)->i64 ens ret==low(a,3) {{if a<3 {{ret a;}} ret 3;}}"
        );
        passes(&src);
        fails(&src.replace("ret 3;", "ret 4;"), "E_POSTCOND_FAIL");
    }
}

#[test]
fn intrinsic_extrema_in_contracts() {
    for (name, cmp) in [("min", "<="), ("max", ">=")] {
        let src=format!("fn {name}_i64(a:i64,b:i64)->i64 ens (a{cmp}b && ret==a) || (!(a{cmp}b) && ret==b) {{ret {name}(a,b);}}
            fn f(a:i64)->i64 ens ret=={name}_i64(a,3) {{if a{cmp}3 {{ret a;}} ret 3;}}");
        passes(&src);
        fails(&src.replace("ret 3;", "ret 4;"), "E_POSTCOND_FAIL");
    }
}
