mod support;

use std::fs;
use std::path::Path;
use support::Scratch;

fn invoke(dir: &Scratch, args: &[&str], exit: i32) -> String {
    let mut command = dir.wordc(args);
    command.env("WORD_CACHE_DIR", dir.0.join("cache"));
    command.env(
        "WORD_STD",
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../std/word-std")
            .canonicalize()
            .unwrap(),
    );
    if args[0] != "run" {
        command.arg("--format=agent");
    }
    let output = command.output().unwrap();
    assert_eq!(output.status.code(), Some(exit), "{args:?} {output:?}");
    if args.contains(&"--leak-check") {
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(
            stderr.lines().any(|line| line == "live_heap_blocks=0"),
            "{stderr}"
        );
    }
    String::from_utf8(output.stdout).unwrap()
}

#[test]
fn repeated_output_borrows_payloads() {
    let dir = Scratch::new();
    let mut source = String::from(
        "use std_core::*; use std_collections::*; fn empty() -> Option<i64> { ret .None; } fn main() -> i64 eff { mem, io } {\n",
    );
    let mut expected = String::new();
    for (i, (init, want)) in [
        (" = empty()", "None"),
        (" = Option::Some(42)", "Some(42)"),
        (": Option<i64> = .Some(7)", "Some(7)"),
        (": Option<i64> = .None", "None"),
        (" = Option::Some(f\"hello\")", "Some(hello)"),
        (": Option<String> = .Some(f\"world\")", "Some(world)"),
        (": Option<String> = .None", "None"),
        (": Result<String, i64> = .Ok(f\"ok\")", "Ok(ok)"),
        (": Result<String, i64> = .Err(3)", "Err(3)"),
        (": Result<i64, String> = .Ok(4)", "Ok(4)"),
        (": Result<i64, String> = .Err(f\"bad\")", "Err(bad)"),
        (" = Result::Ok(f\"a\")", "Ok(a)"),
        (" = Result::Err(f\"b\")", "Err(b)"),
        (" = Result::Ok(5)", "Ok(5)"),
        (" = Result::Err(6)", "Err(6)"),
        (" = Option::Some(true)", "Some(true)"),
        (" = Option::Some(2.5)", "Some(2.5)"),
        (" = Option::Some(1.5 as f32)", "Some(1.5)"),
        (" = Option::Some(7 as u64)", "Some(7)"),
        (" = Option::Some(7 as i32)", "Some(7)"),
        (" = Option::Some(7 as u32)", "Some(7)"),
        (" = Option::Some(7 as i16)", "Some(7)"),
        (" = Option::Some(7 as u16)", "Some(7)"),
        (" = Option::Some(7 as i8)", "Some(7)"),
        (" = Option::Some(7 as u8)", "Some(7)"),
        (" = Option::Some(\"abc\")", "Some(abc)"),
    ]
    .iter()
    .enumerate()
    {
        source.push_str(&format!(
            "let x{i}{init}; io.print(x{i}); io.println(x{i}); io.println(f\"[{{x{i}}}]\");\n"
        ));
        expected.push_str(&format!("{want}{want}\n[{want}]\n"));
    }
    source
        .push_str(r#"io.println(Option::Some(f"temp")); io.println(f"{Result::Ok(9)}"); ret 0; }"#);
    expected.push_str("Some(temp)\nOk(9)\n");
    fs::write(dir.0.join("main.word"), source).unwrap();
    assert_eq!(
        invoke(&dir, &["run", "main.word", "--interp", "--leak-check"], 0),
        expected
    );
}

#[test]
fn format_errors_are_type_errors() {
    let dir = Scratch::new();
    for (ty, hint) in [
        ("Boxed", "field"),
        ("Option<Boxed>", "if let"),
        ("Result<i64, Boxed>", "match"),
    ] {
        for expr in ["io.println(x)", "io.println(f\"{x}\")"] {
            fs::write(dir.0.join("main.word"),format!("use std_core::*; use std_collections::*; struct Boxed {{ n: i64 }} fn bad(x: {ty}) eff {{ io, mem }} {{ {expr}; }}")).unwrap();
            let json = invoke(&dir, &["verify", "main.word"], 1);
            assert!(
                json.contains("E_TYPE_MISMATCH") && json.contains(hint),
                "{json}"
            );
        }
    }
}

#[test]
fn impure_proof_calls_suggest_binding_the_result() {
    let dir = Scratch::new();
    for body in ["{ assert(f(x)); }", "req f(x) {}", "ens f(x) {}"] {
        let source = format!(
            "fn f(x: i64) -> bool eff {{ io }} {{ io.println(x); ret x > 0; }}
             fn check(x: i64) {body}"
        );
        fs::write(dir.0.join("main.word"), source).unwrap();
        let json = invoke(&dir, &["verify", "main.word", "--no-cache"], 1);
        assert!(json.contains("E_PROOF_PURITY"), "{json}");
        assert!(
            json.contains("bind the result before asserting: `let r = f(...); assert(...)`, or mark pure helper as `ghost fn`"),
            "{json}"
        );
    }
}

#[test]
fn actionable_hints() {
    let dir = Scratch::new();
    for (source, hint) in [
        (
            "fn f() eff { mem } { for i in 0..3 { let p = mem.alloc(8); } }",
            "free the allocation with `mem.free`",
        ),
        (
            "fn f() -> i64 { let z = 0; ret 1 / z; }",
            "divisor is constant 0",
        ),
        ("fn f() -> i64 { ret 1 / 0; }", "divisor is constant 0"),
        (
            "const ZERO: i64 = 0; fn f() -> i64 { ret 5 % ZERO; }",
            "divisor is constant 0",
        ),
        (
            "fn f() eff { mem } { let p = mem.alloc(8); }",
            "free the allocation with `mem.free`",
        ),
    ] {
        fs::write(dir.0.join("main.word"), source).unwrap();
        let json = invoke(&dir, &["verify", "main.word"], 1);
        assert!(json.contains(hint) && !json.contains("line 0"), "{json}");
    }
}
