mod support;

use std::fs;
use std::path::Path;
use support::Scratch;

fn verify(source: &str, error: Option<&str>) -> String {
    let dir = Scratch::new();
    fs::write(dir.0.join("main.word"), source).unwrap();
    let output = dir
        .wordc(&["verify", "main.word", "--format=agent"])
        .env("WORD_CACHE_DIR", dir.0.join("cache"))
        .env(
            "WORD_STD",
            Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("../../std/word-std")
                .canonicalize()
                .unwrap(),
        )
        .output()
        .unwrap();
    assert_eq!(
        output.status.code(),
        Some(i32::from(error.is_some())),
        "{source} {output:?}"
    );
    let json = String::from_utf8(output.stdout).unwrap();
    if let Some(code) = error {
        assert!(json.contains(code), "{source} {json}");
    }
    json
}

#[test]
fn recursive_stack_bounds() {
    let pair = "fn f(n:i64{0..=60})->i64 dec n {if n==0 {ret 0;} ret g(n-1) +% n;}
        fn g(n:i64{0..=60})->i64 dec n {if n==0 {ret 0;} let a:[i64;100000]=[n;100000]; ret f(n-1) +% a[3];}
        fn main()->i64 {ret f(60) *% 0;}";
    let scaled = "fn f(n:i64)->i64 req 0<=n && n<=2000 dec n*1000 {
        let a:[i64;600]=[0;600]; if n==0 {ret a[0];} ret f(n-1) +% a[0];}";
    let literal = "fn down(n:i64)->i64 req 0<=n dec n {if n==0 {ret 0;} ret down(n-1);}
        fn main()->i64 {ret down(100000000);}";
    for src in [pair, scaled, literal] {
        verify(src, Some("E_STACK_FRAME_LIMIT"));
    }
    verify(&literal.replace("100000000", "100"), None);
}

#[test]
fn nested_formatting_with_closures() {
    let mut program = String::from("use std_core::*; use std_collections::*;\n");
    let src = r#"fn FUNCTION()->i64 eff {mem, io} {
    BEFORE
    let a: Option<i64> = .Some(1);
    let v: Option<Option<i64>> = Option::Some(Option::Some(2));
    io.println(f"{v}");
    let r: Option<Result<i64,i64>> = Option::Some(Result::Ok(7));
    io.println(f"{r}");
    let b: Result<Option<Result<i64,i64>>,i64> = .Ok(.Some(.Err(3)));
    let d: Option<Option<Option<Option<i64>>>> = .Some(.Some(.Some(.Some(4))));
    io.println(f"{a} {b} {d}");
    AFTER
    ret 0;
}"#;
    let reader = "let f=|x:i64| true;";
    for (function, before, after) in [
        ("before", reader, "f(0);"),
        ("after", "", reader),
        (
            "writer",
            "let n=0;let f=|x:i64| {n +%= x;ret true;};",
            "f(3);assert(n==3);",
        ),
    ] {
        program.push_str(
            &src.replace("FUNCTION", function)
                .replace("BEFORE", before)
                .replace("AFTER", after),
        );
        program.push('\n');
    }
    program.push_str("fn main()->i64 eff {mem, io} {before();after();ret writer();}");
    verify(&program, None);
}

#[test]
fn genuine_closure_alias_is_rejected() {
    let json = verify(
        "fn main()->i64 {let n=0;let bump=|x:i64| {n=x;};n=1;bump(2);ret n;}",
        Some("E_CLOSURE_ALIAS"),
    );
    assert!(
        json.contains("aliases an active borrow") && json.contains("bump"),
        "{json}"
    );
}

#[test]
fn capture_writes_are_sequenced_and_conditional() {
    let src = "fn both(c:bool,p:bool)->bool ens ret==p {ret p;}
        fn test(c:bool) {let a=[1,2];let n=0;let f=|x:i64| {a[0] +%= x;n +%= 1;ret true;};
        let p=f(3) && f(4);assert(p);true && f(3);false || f(3);false && f(9);
        let r=both(c,f(3));assert(r);assert(a[0]==17);assert(n==5);}";
    verify(src, None);
    verify(
        &src.replace("false && f(9)", "c && f(9)"),
        Some("E_ASSERT_FAIL"),
    );
}

#[test]
fn scalar_writeback_tracks_the_executed_path() {
    let src = "fn test(c:bool) {let x=1;let inout z=x;z=3;assert(x==3);}";
    verify(src, None);
    verify(&src.replace("z=3;", "if c {z=3;}"), Some("E_ASSERT_FAIL"));
}
