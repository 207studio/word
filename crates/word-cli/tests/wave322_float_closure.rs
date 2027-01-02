mod support;

use std::fs;
use support::Scratch;

fn verify(src: &str, exit: i32) -> String {
    let dir = Scratch::new();
    let mut cmd = dir.wordc(&["verify", "main.word", "--no-cache", "--format=agent"]);
    cmd.env_remove("WORD_STD");
    let main = if src.contains("fn main(") {
        ""
    } else {
        "fn main()->i64 {ret 0;}"
    };
    if src.contains("use std_collections") {
        cmd.env(
            "WORD_STD",
            std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("../../std/word-std")
                .canonicalize()
                .unwrap(),
        );
    }
    fs::write(dir.0.join("main.word"), format!("{src}\n{main}")).unwrap();
    let result = cmd
        .env("WORD_CACHE_DIR", dir.0.join("cache"))
        .output()
        .unwrap();
    assert_eq!(result.status.code(), Some(exit), "{src} {result:?}");
    String::from_utf8(result.stdout).unwrap()
}

fn witness(src: &str, code: &str) -> String {
    let json = verify(src, 1);
    assert!(
        json.contains(code)
            && json.contains(r#""classification": "counterexample""#)
            && json.contains(r#""counterexample": {"#)
            && !json.contains("E_PROOF_UNKNOWN"),
        "{json}"
    );
    json
}

#[test]
fn monotone_endpoints() {
    for ty in ["f64", "f32"] {
        verify(
            &format!(
                r#"
fn inc(x:{ty})->{ty} req x>=1.0 && x<=3.0 ens ret>=2.0 && ret<=4.0 {{ret x+1.0;}}
fn add(a:{ty},b:{ty})->{ty} req 0.0<=a && a<=1000.0 && 0.0<=b && b<=1000.0 ens ret<=2000.0 {{ret a+b;}}
fn sub(x:{ty},y:{ty})->{ty} req 1.0<=x && x<=3.0 && 1.0<=y && y<=2.0 ens -1.0<=ret && ret<=2.0 {{ret x-y;}}
fn scale(a:{ty})->{ty} req 0.0<=a && a<=1000.0 ens ret<=2000.0 {{ret a*2.0;}}
fn half(a:{ty})->{ty} req 0.0<=a && a<=1000.0 ens ret<=500.0 {{ret a/2.0;}}
fn mul(x:{ty},y:{ty})->{ty} req 0.0<=x && x<=10.0 && 1.0<=y && y<=2.0 ens ret<=20.0 {{ret x*y;}}
fn sq(x:{ty})->{ty} req -10.0<=x && x<=10.0 ens ret>=0.0 && ret<=100.0 {{ret x*x;}}
fn strict(x:{ty})->{ty} req 1.0<x && x<3.0 ens ret>2.0 && ret<6.0 {{ret x*2.0;}}
fn direct(x:{ty}) req 0.0<=x && x<=1000.0 ens x*2.0<=2000.0 && x/2.0<=500.0 {{assert(x*2.0<=2000.0);}}
fn ratio(x:{ty},y:{ty})->{ty} req -6.0<=x && x<=8.0 && -4.0<=y && y<= -2.0 ens ret>= -4.0 && ret<=3.0 ens ret> -5.0 && ret<4.0 {{ret x/y;}}
"#
            ),
            0,
        );
    }
}

#[test]
fn false_float_bounds() {
    for src in [
        "fn f(x:f64)->f64 req 1.0<=x && x<=3.0 ens ret<=3.99 {ret x+1.0;}",
        "fn f(x:f64)->f64 req 1.0<=x && x<=3.0 ens ret>2.0 {ret x+1.0;}",
        "fn f(x:f32)->f32 req 1.0<=x && x<=3.0 ens ret<4.0 {ret x+1.0;}",
        "fn f(x:f64)->f64 req 0.0<=x && x<=1000.0 ens ret<=1999.9 {ret x*2.0;}",
        "fn f(x:f64,y:f64)->f64 req -2.0<=x && x<=2.0 && -2.0<=y && y<=2.0 ens ret>=0.0 {ret x*y;}",
        "fn f(x:f64)->f64 req -1.0<=x && x<=1.0 ens ret<=1.0 {ret 1.0/x;}",
        "fn f(x:f64)->f64 req 0.0<=x && x<=1e308 ens ret<=1e308 {ret x*2.0;}",
    ] {
        witness(src, "E_POSTCOND_FAIL");
    }
}

#[test]
fn constant_float_witnesses() {
    for (src, code) in [
        ("fn f() {assert(0.1+0.2==0.3);}", "E_ASSERT_FAIL"),
        ("fn f()->f64 ens ret==0.3 {ret 0.1+0.2;}", "E_POSTCOND_FAIL"),
    ] {
        let json = witness(src, code);
        assert!(
            json.contains("lhs = 0.30000000000000004 (f64)") && json.contains("rhs = 0.3 (f64)"),
            "{json}"
        );
    }
    let json = witness(
        "fn f() {let x:f32=16777216.0;assert(x+1.0>x);}",
        "E_ASSERT_FAIL",
    );
    assert!(
        json.contains("lhs = 16777216.0 (f32)") && json.contains("rhs = 16777216.0 (f32)"),
        "{json}"
    );
}

#[test]
fn decoded_float_inputs() {
    let json = witness("fn f(x:f64) ens x==x {}", "E_POSTCOND_FAIL");
    assert!(
        json.contains("x.f64_bits") && json.contains("x = NaN (f64)"),
        "{json}"
    );
    let json = witness("fn f(x:f64) req x>=0.0 ens x<=1e100 {}", "E_POSTCOND_FAIL");
    assert!(
        json.contains("x.f64_bits") && json.contains("x = +inf (f64)"),
        "{json}"
    );
    let json = witness(
        "fn f(x:f32) req 0.0<=x && x<=2.0 ens x<2.0 {}",
        "E_POSTCOND_FAIL",
    );
    assert!(
        json.contains(r#""x": 2"#) && json.contains("x = 2.0 (f32)"),
        "{json}"
    );
}

fn capture(expr: &str, check: &str) -> String {
    format!("fn g(c:bool) {{let a=[0,0];let f=|x:i64| {{a[0] +%= x;ret true;}};let p={expr};assert({check});assert(a[1]==0);}}")
}

#[test]
fn array_short_circuit() {
    for (expr, expected) in [
        ("false && f(3)", 0),
        ("true && f(3)", 3),
        ("true || f(3)", 0),
        ("false || f(3)", 3),
    ] {
        verify(&capture(expr, &format!("a[0]=={expected}")), 0);
        assert!(verify(&capture(expr, &format!("a[0]!={expected}")), 1).contains("E_ASSERT_FAIL"));
    }
}

#[test]
fn array_symbolic_join() {
    verify(
        &capture("c && f(3)", "p==c && ((!c && a[0]==0) || (c && a[0]==3))"),
        0,
    );
    for expr in ["c && f(3)", "c || f(3)"] {
        verify(&capture(expr, "a[0]==0 || a[0]==3"), 0);
        for wrong in ["a[0]==3", "a[0]==0"] {
            assert!(verify(&capture(expr, wrong), 1).contains("E_ASSERT_FAIL"));
        }
    }
}

#[test]
fn constant_capture_result() {
    verify(&capture("f(3)", "p"), 0);
    verify(&capture("f(3)", "!p").replace("ret true", "ret false"), 0);
    assert!(verify(&capture("f(3)", "!p"), 1).contains("E_ASSERT_FAIL"));
    verify(
        "fn g() {let cnt=0;let f=|x:i64| {cnt +%= x;ret true;};let r1=f(3);assert(r1);}",
        0,
    );
}

#[test]
fn unrelated_option_format() {
    verify(
        r#"use std_core::*;
use std_collections::*;
fn main() -> i64 eff { mem, io } {
    let cnt = 0;
    let acc = |x: i64| -> bool { cnt +%= x; ret true; };
    let r1 = acc(3);
    let g: Option<i64> = Option::Some(2);
    io.println(f"k={g}");
    ret 0;
}"#,
        0,
    );
}

#[test]
fn formatting_preserves_real_loans() {
    let json = verify(
        r#"use std_core::*;
use std_collections::*;
fn main() -> i64 eff { mem, io } {
    let cnt = 0;
    let acc = |x: i64| -> bool { cnt +%= x; ret true; };
    let g: Option<i64> = Option::Some(2);
    io.println(f"k={g} {cnt}");
    let r1 = acc(3);
    ret 0;
}"#,
        1,
    );
    assert!(json.contains("E_CLOSURE_ALIAS"), "{json}");
}
