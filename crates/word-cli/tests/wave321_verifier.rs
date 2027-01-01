mod support;

use std::fs;
use support::Scratch;

fn verify(src: &str, exit: i32) -> String {
    let dir = Scratch::new();
    fs::write(
        dir.0.join("main.word"),
        format!("{src}\nfn main()->i64 {{ret 0;}}"),
    )
    .unwrap();
    let mut cmd = dir.wordc(&["verify", "main.word", "--no-cache", "--format=agent"]);
    cmd.env_remove("WORD_STD");
    if src.contains("use std_collections") {
        cmd.env(
            "WORD_STD",
            std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("../../std/word-std")
                .canonicalize()
                .unwrap(),
        );
    }
    let result = cmd
        .env("WORD_CACHE_DIR", dir.0.join("cache"))
        .output()
        .unwrap();
    assert_eq!(result.status.code(), Some(exit), "{src} {result:?}");
    String::from_utf8(result.stdout).unwrap()
}

#[test]
fn range_product() {
    let json=witness("fn f(n:i64{0..=1000},k:i64{0..=1000})->i64 ens ret==n*k+1 {let s=0;for i in 0..n inv s==i*k {s+=k;} ret s;}","E_POSTCOND_FAIL");
    assert!(json.contains("s == n * k"), "{json}");
    verify("fn f(n:i64{0..=1000},k:i64{0..=1000})->i64 ens ret==n*k {let s=0;for i in 0..n inv s==i*k {s+=k;} ret s;}",0);
}

#[test]
fn ring() {
    verify("fn f(a:i64,b:i64,c:i64) ens (a+b)*c==a*c+b*c ens c*(a+b)==c*a+c*b ens (a-b)*c==a*c-b*c ens (a+b)*(a+b)==a*a+2*a*b+b*b ens (a-b)*(a-b)==a*a-2*a*b+b*b ens (a*b)*c==a*(b*c) {}",0);
}

#[test]
fn triangular() {
    verify("fn f(n:i64{0..=1000})->i64 ens ret*2==n*(n+1) {let s=0;for i in 0..n inv s*2==i*(i+1) {s+=i+1;} ret s;}",0);
}

#[test]
fn flat() {
    verify("fn f(w:i64,h:i64,d:i64,x:i64,y:i64,z:i64) req 0<=x && x<w && 0<=y && y<h && 0<=z && z<d ens 0<=(z*h+y)*w+x && (z*h+y)*w+x<w*h*d {}",0);
    verify("fn f(w:i64{1..=1000},h:i64{1..=1000},d:i64{1..=1000},x:i64,y:i64,z:i64)->i64 req 0<=x && x<w && 0<=y && y<h && 0<=z && z<d ens 0<=ret && ret<w*h*d {ret (z*h+y)*w+x;}",0);
}

#[test]
fn array_update() {
    verify("fn f() {let hist:[i64;4]=[0;4];let bump=|i:i64{0..=3},d:i64{0..=10}| {hist[i]=hist[i] +% d;};bump(3,7);bump(3,6);bump(1,4);assert(hist[3]==13 && hist[1]==4 && hist[0]==0);}",0);
    verify("fn g() {let a=[0,0];let f=|x:i64| {a[0] +%= x;ret true;};let b=f(3);assert(a[0]==3);assert(a[1]==0);}",0);
    verify("fn g() {let hist:[i64;4]=[0;4];let bump=|i:i64{0..=3},d:i64{0..=10}| {hist[i]=hist[i] +% d;};bump(3,7);assert(hist[3]==7);}",0);
}

#[test]
fn guarded() {
    verify(
        "fn g() {let a=0;let f=|d:i64{0..=100}| {if a<=100 && d<=100 {a=a+d;}};f(3);assert(a==3);}",
        0,
    );
}

#[test]
fn boolean_capture() {
    for test in ["true && f(3)", "false || f(3)"] {
        verify(
            &format!(
                "fn g() {{let a=0;let f=|x:i64| {{a +%= x;ret true;}};let b={test};assert(a==3);}}"
            ),
            0,
        );
    }
}

#[test]
fn exact() {
    verify(
        "fn f(n:u64) req n<=9007199254740992 ens (n as f64) as u64==n {}",
        0,
    );
    verify("fn f(n:u64) ->u64 req n<=9007199254740992 ens ret==n {let y=n as f64;let x=y;ret x as u64;}",0);
    verify("fn f(n:i64)->i64 req -9007199254740992<=n && n<=9007199254740992 ens ret==n {let x=n as f64;ret x as i64;} fn g(n:u64)->u64 req n<=9007199254740992 ens ret==n {ret (n as f64) as u64;}",0);
}

fn witness(src: &str, code: &str) -> String {
    let json = verify(src, 1);
    assert!(
        json.contains(code)
            && json.contains("\"classification\": \"counterexample\"")
            && json.contains("\"counterexample\": {"),
        "{json}"
    );
    json
}

#[test]
fn closure_witness() {
    let json = witness(
        "fn f()->i64 {let base=10;let div=|d:i64{0..=5}| base/d;ret div(0);}",
        "E_DIV_BY_ZERO",
    );
    assert!(json.contains("\"d\": 0"), "{json}");
}

#[test]
fn float_cast() {
    let json = witness("fn f(x:f64)->i64 {ret x as i64;}", "E_CAST_RANGE");
    assert!(
        json.contains("x.f64_bits") && json.contains("NaN"),
        "{json}"
    );
}

#[test]
fn float_ens() {
    let product = float_witness(
        "fn f(x:f64,k:f64)->f64 req 0.0<=x && x<=10.0 && 0.0<=k && k<=2.0 ens ret<=15.0 {ret x*k;}",
        "E_POSTCOND_FAIL",
    );
    assert!(
        product.contains(r#""x": 10"#) && product.contains(r#""k": 2"#),
        "{product}"
    );
    witness(
        "fn f(x:f64)->f64 req 0.0<=x && x<=10.0 ens ret<=20.0 {ret x*2.0+1.0;}",
        "E_POSTCOND_FAIL",
    );
    let nan = witness("fn f(x:f64) ens x==x {}", "E_POSTCOND_FAIL");
    assert!(nan.contains("NaN"), "{nan}");
    let rounded = witness(
        "fn f(n:i64)->i64 req 0<=n && n<=9007199254740993 ens ret==n {ret (n as f64) as i64;}",
        "E_POSTCOND_FAIL",
    );
    assert!(rounded.contains(r#""n": 9007199254740993"#), "{rounded}");
}

#[test]
fn guarded_samples() {
    verify(
        "fn f(x:f64)->f64 req 0.0<=x && x<=10.0 ens ret<=15.0 {if x<5.0 {ret x*2.0;} ret 1.0;}",
        0,
    );
    let json = witness(
        "fn f(x:f64)->f64 req 0.0<=x && x<=10.0 ens ret<=15.0 {if x>5.0 {ret x*2.0;} ret 1.0;}",
        "E_POSTCOND_FAIL",
    );
    assert!(json.contains(r#""x": 10"#), "{json}");
    let json = verify(
        "fn f()->i64 {let base=10;let div=|d:i64{0..=5}| base/d;ret div(1);}",
        1,
    );
    assert!(
        !json.contains(r#""classification": "counterexample""#),
        "{json}"
    );
}

#[test]
fn grid() {
    verify(
        r#"use std_collections::*;
struct Grid {rows:i64,cols:i64,data:Vec<i64>} inv rows>=0 && cols>=0 && rows<=1000 && cols<=1000 && data.len==rows*cols
fn fill(rows:i64{0..=1000},cols:i64{0..=1000})->Grid eff {mem} {
    let data:Vec<i64> =vec_new();
    for r in 0..rows inv data.len==r*cols {
        for c in 0..cols inv data.len==r*cols+c {data.push(1);}
    }
    assert(data.len==rows*cols);
    ret Grid{rows:rows,cols:cols,data:data};
}"#,
        0,
    );
}

#[test]
fn float_assertion() {
    float_witness(
        "fn f(x:f32) req 0.0<=x && x<=10.0 {assert(x*2.0+1.0<=20.0);}",
        "E_ASSERT_FAIL",
    );
}

fn float_witness(src: &str, code: &str) -> String {
    let json = verify(src, 1);
    let diagnostics = json
        .split_once(r#""diagnostics": ["#)
        .unwrap()
        .1
        .split_once(r#"], "warnings":"#)
        .unwrap()
        .0
        .split(r#""code": "#)
        .skip(1)
        .collect::<Vec<_>>();
    assert_eq!(diagnostics.len(), 1, "{json}");
    let diagnostic = diagnostics[0];
    assert!(diagnostic.starts_with(&format!(r#""{code}""#)), "{json}");
    assert!(
        diagnostic.contains(r#""classification": "counterexample""#),
        "{json}"
    );
    assert!(diagnostic.contains(r#""counterexample": {"#), "{json}");
    json
}

#[test]
fn float_witness_keeps_unresolved_sibling_postcondition() {
    let json = witness(
        "fn f(x:f64,k:f64)->f64 req 0.0<=x && x<=10.0 && 0.0<=k && k<=2.0 ens ret<=15.0 ens ret!=13.0 {ret x*k;}",
        "E_POSTCOND_FAIL",
    );
    assert_eq!(
        json.matches(r#""code": "E_PROOF_UNKNOWN""#).count(),
        1,
        "{json}"
    );
    assert!(json.contains(r#""missing": "ens (ret != 13.0)""#), "{json}");
}

#[test]
fn conservative_edges() {
    for (src,code) in [
        ("fn f(n:i64{0..=4},k:i64{1..=5})->i64 ens ret==n*k {let s=0;for i in 0..n inv s==i*k {break;} ret s;}","E_POSTCOND_FAIL"),
        ("fn f(n:i64{0..=4},k:i64{1..=5})->i64 ens ret==n*k {let s=0;for i in 1..n inv s==i*k {s+=k;} ret s;}","E_LOOP_INV_ENTRY"),
        ("fn f(a:i64,b:i64,c:i64) ens (a+b)*c==a*c-b*c {}","E_POSTCOND_FAIL"),
        ("fn f(a:i64,b:i64)->i64 {ret a*b;}","E_INT_OVERFLOW"),
        ("fn f(t:bool) {let a=0;let g=|x:i64| {a +%= x;ret true;};let b=t && g(3);assert(a==3);}","E_ASSERT_FAIL"),
        ("fn f(n:i64{0..=100})->i64 ens ret==n {let x=n as f64;x=4.0;ret x as i64;}","E_POSTCOND_FAIL"),
        ("fn f(n:i64{0..=100})->i64 ens ret==n {let x=n as f32;ret x as i64;}","E_POSTCOND_FAIL")
    ]{
        let json=verify(src,1);
        assert!(json.contains(code),"{json}");
    }
}
