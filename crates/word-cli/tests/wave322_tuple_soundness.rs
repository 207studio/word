mod support;

use std::fs;
use std::path::Path;
use support::Scratch;

fn invoke(dir: &Scratch, source: &str, args: &[&str], exit: i32) -> String {
    fs::write(dir.0.join("main.word"), source).unwrap();
    let output = dir
        .wordc(args)
        .arg("main.word")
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
        Some(exit),
        "{source}\n{args:?} {output:?}"
    );
    if args.contains(&"--leak-check") {
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(
            stderr.lines().any(|s| s == "live_heap_blocks=0"),
            "{stderr}"
        );
    }
    String::from_utf8(output.stdout).unwrap()
}

fn reject(dir: &Scratch, source: &str, code: &str) -> String {
    let report = invoke(dir, source, &["verify", "--format=agent"], 1);
    assert!(report.contains(code), "{source}\n{report}");
    report
}

fn parity(source: &str, expected: &str) {
    let dir = Scratch::new();
    invoke(&dir, source, &["verify"], 0);
    for args in [&["run"][..], &["run", "--interp", "--leak-check"]] {
        assert_eq!(invoke(&dir, source, args, 0), expected, "{args:?}");
    }
}

fn contexts(ty: &str, value: &str) -> [String; 10] {
    let pair = format!("({ty}, i64)");
    let bad = format!("({value}, 1)");
    let body = |stmt: String| format!("fn bad() eff {{ mem }} {{ let big: i64 = 400; {stmt} }}");
    [
        body(format!("let t: {pair} = {bad};")),
        format!("fn bad(big: i64) -> {pair} eff {{ mem }} {{ ret {bad}; }}"),
        format!(
            "fn take(p: {pair}) eff {{ mem }} {{}} {}",
            body(format!("take({bad});"))
        ),
        format!(
            "struct S {{ pair: {pair} }} {}",
            body(format!("let s = S {{ pair: {bad} }};"))
        ),
        format!(
            "use std_core::*; {}",
            body(format!("let t: Option<{pair}> = Option::Some({bad});"))
        ),
        format!(
            "use std_collections::*; {}",
            body(format!("let v: Vec<{pair}> = vec_new(); v.push({bad});"))
        ),
        body(format!("let t: [{pair}; 1] = [{bad}];")),
        body(format!("let t: ({pair}, i64) = ({bad}, 2);")),
        format!("fn bad(inout t: {pair}) eff {{ mem }} {{ let big: i64 = 400; t = {bad}; }}"),
        format!(
            "enum E {{ A{pair} }} {}",
            body(format!("let e = E::A{bad};"))
        ),
    ]
}

#[test]
fn every_tuple_context_checks_each_element() {
    let dir = Scratch::new();
    for ty in ["u8", "String", "Vec<i64>", "bool"] {
        for mut source in contexts(ty, "big") {
            if matches!(ty, "String" | "Vec<i64>") && !source.contains("use std_collections") {
                source.insert_str(0, "use std_collections::*; ");
            }
            reject(&dir, &source, "E_TYPE_MISMATCH");
        }
    }
    for source in [
        "fn bad(x:i64, y:i64) -> (u8, u8) { ret (x,y); }",
        "fn bad() { let x: i64 = 1; let t: (i64,u8) = (1,x); }",
        "fn bad() { let t: (i64,bool) = (1,7); }",
        "enum E { A(i64,u8,bool) } fn bad(x:i64) { let e = E::A(1,x,true); }",
        "enum E { A(i64,u8,bool) } fn bad() { let e = E::A(1,2,7); }",
        "use std_collections::*; fn bad(x:u8) eff {mem} { let t: (String,i64) = (x,1); }",
        "use std_collections::*; fn bad() eff {mem} { let t: (Vec<i64>,i64) = (7,1); }",
        "use std_collections::*; fn bad() eff {mem} { let t: (String,i64) = (12345,1); }",
    ] {
        reject(&dir, source, "E_TYPE_MISMATCH");
    }
}

#[test]
fn tuple_range_checks() {
    let dir = Scratch::new();
    for source in contexts("u8", "256") {
        reject(&dir, &source, "E_INT_OVERFLOW");
    }
    for source in contexts("Byte", "Byte { v: big }") {
        let source = source.replace("fn bad", "struct Byte { v: i64{0..=255} } fn bad");
        reject(&dir, &source, "E_RANGE_WRITE");
    }
}

#[test]
fn inline_tuple_ranges_are_rejected_by_the_parser() {
    let dir = Scratch::new();
    for source in contexts("i64{0..=255}", "big") {
        let report = invoke(&dir, &source, &["verify", "--format=agent"], 2);
        assert!(report.contains("E_PARSE"), "{report}");
        assert!(
            report.contains("range refinement cannot be used"),
            "{report}"
        );
    }
}

#[test]
fn tuple_inference_and_owned_elements() {
    parity(
        r#"use std_core::*;
use std_collections::*;
enum E { A(u8, i64) }
struct S { pair: (u8, i64) }
fn pair() -> (u8, i64) { ret (42,1); }
fn first(p: (u8, i64)) -> i64 { ret p.0 as i64; }
fn main() -> i64 eff { mem, io } {
    let t: (u8, i64) = (42,1);
    io.println(first(t));
    io.println(first((42,1)));
    let s = f"word";
    let text: (String, i64) = (s,1);
    io.println(text.0);
    let a: u8 = 200;
    let b: i64 = 1;
    let inferred = (a,b);
    let (x,y) = inferred;
    io.println((x +% 56) as i64);
    io.println(x + y);
    let (p,q) = (a,1);
    io.println((p +% 56) as i64);
    io.println(p + q);
    let nested: ((u8,i64),i64) = ((42,1),2);
    io.println(first(nested.0));
    let r = S { pair: (42,1) };
    io.println(first(r.pair));
    let z: [(u8,i64); 1] = [(42,1)];
    io.println(first(z[0]));
    t = (43,2);
    io.println(first(t));
    io.println(first(pair()));
    let e = E::A(42,1);
    match e { E::A(c,d) => { io.println((c as i64) + d); } }
    let simple = (1,2);
    io.println(simple.0 + simple.1);
    let o: Option<(u8,i64)> = Option::Some((42,1));
    match o {
        Option::Some(item) => { io.println(first(item)); }
        Option::None => { ret 1; }
    }
    let v: Vec<(u8,i64)> = vec_new();
    v.push((42,1));
    io.println(first(v.get(0)));
    ret 0;
}"#,
        "42\n42\nword\n0\n201\n0\n201\n42\n42\n42\n43\n42\n43\n3\n42\n42\n",
    );
}

#[test]
fn byte_left_shift_preserves_width_in_proofs_and_constants() {
    parity(
        "const A: u8 = 200;
         const B: i64 = A << 1;
         const C: u8 = (A << 1) << 1;
         fn main() -> i64 eff { io } {
             let a: u8 = 200;
             assert((a << 1) == 144);
             assert(((a << 1) << 1) == 32);
             let b = a << 1;
             assert(b == 144);
             assert(B == 144);
             assert(C == 32);
             io.println(b as i64);
             io.println(B);
             io.println(C as i64);
             ret 0;
         }",
        "144\n144\n32\n",
    );
    let dir = Scratch::new();
    reject(
        &dir,
        "fn bad() { let a: u8 = 200; assert((a << 1) == 400); }",
        "E_ASSERT_FAIL",
    );
    reject(
        &dir,
        "const A: u8 = 200; const B: i64 = A << 8;",
        "E_SHIFT_OVERFLOW",
    );
}

#[test]
fn narrow_shifts_and_negation() {
    let dir = Scratch::new();
    let mut source = String::from("fn main() -> i64 eff { io } {");
    for (ty, width, value) in [
        ("u8", 8, 200u64),
        ("u16", 16, 32840),
        ("u32", 32, 2147483720),
    ] {
        source.push_str(&format!(
            "
            let a{width}: {ty} = {value};
            let k{width}: i64 = 1;
            let s{width} = a{width} << k{width};
            assert(s{width} == 144);
            io.println(s{width} as i64);
            io.println((a{width} << 1 >> 1) as i64);
            let (x{width},y{width}) = (a{width} << 1, 1);
            io.println((x{width} >> 1) as i64);
            let z{width}: {ty} = 0;
            let (n{width},m{width}) = (-z{width},1);
            io.println((n{width} -% 1) as i64);"
        ));
        reject(
            &dir,
            &format!("fn bad(x: {ty}) -> {ty} {{ ret x << {width}; }}"),
            "E_SHIFT_OVERFLOW",
        );
        reject(
            &dir,
            &format!(
                "fn bad(x: {ty}, k: i64) -> {ty} req 0 <= k && k <= {width} {{ ret x << k; }}"
            ),
            "E_SHIFT_OVERFLOW",
        );
        reject(
            &dir,
            &format!("fn bad() -> i64 {{ let x: {ty} = 1; ret -x; }}"),
            "E_INT_OVERFLOW",
        );
    }
    source.push_str("ret 0; }");
    parity(
        &source,
        "144\n72\n72\n255\n144\n72\n72\n65535\n144\n72\n72\n4294967295\n",
    );
}

#[test]
fn symbolic_signed_minimum_traps_are_not_zero_divisors() {
    let dir = Scratch::new();
    for width in [8, 16, 32, 64] {
        for op in ["/", "%"] {
            let source = format!("fn f(a: i{width}) -> i{width} {{ ret a {op} -1; }}");
            let report = reject(&dir, &source, "E_INT_OVERFLOW");
            assert!(
                report.contains(&format!(r#""fix_hint": "avoid `i{width}::MIN {op} -1`"#))
                    && !report.contains("E_DIV_BY_ZERO")
                    && !report.contains("(-1) != 0")
                    && !report.contains("(-1) > 0"),
                "{report}"
            );
        }
    }
}

#[test]
fn signed_minimum_traps_are_not_zero_divisors() {
    let dir = Scratch::new();
    for width in [8, 16, 32, 64] {
        let min = -(1i128 << (width - 1));
        for op in ["/", "%"] {
            let source = |rhs: &str| {
                format!("fn bad() -> i{width} {{ let x: i{width} = {min}; ret x {op} {rhs}; }}")
            };
            let overflow = reject(&dir, &source("-1"), "E_INT_OVERFLOW");
            assert!(!overflow.contains("E_DIV_BY_ZERO"), "{overflow}");
            let zero = reject(&dir, &source("0"), "E_DIV_BY_ZERO");
            assert!(!zero.contains("E_INT_OVERFLOW"), "{zero}");
        }
    }
}
