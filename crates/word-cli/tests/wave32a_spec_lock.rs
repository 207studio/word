mod support;

use std::fs;
use support::Scratch;

fn check(baseline: &str, candidate: &str, exit: i32) {
    let dir = Scratch::new();
    fs::write(dir.0.join("baseline.word"), baseline).unwrap();
    let path = dir.0.join("candidate.word");
    fs::write(&path, candidate).unwrap();
    for args in [["verify", "--no-cache"], ["fix", "--check"]] {
        let output = dir
            .wordc(&args)
            .args([
                "candidate.word",
                "--spec-lock=baseline.word",
                "--format=agent",
            ])
            .env_remove("WORD_STD")
            .output()
            .unwrap();
        assert_eq!(
            output.status.code(),
            Some(exit),
            "{args:?}: {candidate}: {output:?}"
        );
        if exit != 0 {
            assert!(
                String::from_utf8_lossy(&output.stdout).contains("E_SPEC_WEAKENED"),
                "{args:?}: {candidate}: {output:?}"
            );
        }
        assert_eq!(fs::read_to_string(&path).unwrap(), candidate);
    }
}

#[test]
fn constants_used_in_unchanged_contracts_are_locked() {
    let base = "const LIM: i64 = 10; fn f() -> i64 ens ret < LIM { ret 1; }";
    check(base, &base.replace("10", "1000"), 1);
    check(base, &base.replacen("i64", "i32", 1), 1);
}

#[test]
fn proof_functions_keep_their_bodies_and_contracts() {
    let ghost = "ghost fn valid(x: i64) -> bool { ret x > 0; } fn f(n:i64) req valid(n) {}";
    check(ghost, &ghost.replace("x > 0", "true"), 1);
    let lemma = "lemma fn positive(x:i64) req x > 0 ens x >= 0 { assert(x > 0); }";
    for candidate in [
        lemma.replace("assert(x > 0);", ""),
        lemma.replace("req x > 0", ""),
        lemma.replace("ens x >= 0", "ens x > 0"),
        lemma.replace("assert(x > 0)", "assert(true)"),
    ] {
        check(lemma, &candidate, 1);
    }
}

#[test]
fn struct_fields_models_and_invariants_are_locked() {
    let base = "struct Digit { n: i64{0..10} = 1 } inv n >= 1";
    for candidate in [
        base.replace("0..10", "0..1000"),
        base.replace(" = 1", " = 2"),
        base.replace("i64", "i32"),
        base.replace("n:", "m:"),
        base.replace(" inv n >= 1", ""),
        base.replace(">= 1", ">= 0"),
        format!("opaque {base}"),
    ] {
        check(base, &candidate, 1);
    }
    let model = "opaque struct Size { n:i64 } model size: i64 = n";
    check(model, &model.replace("= n", "= 0"), 1);
    let alias = "type Digit = i64{0..10}";
    check(alias, &alias.replace("10", "1000"), 1);
}

#[test]
fn variants_and_interface_contracts_are_locked() {
    let base = "enum Choice { None = 1, Some(i64) }";
    for candidate in [
        base.replace("None", "Empty"),
        base.replace("1", "2"),
        base.replace("i64", "bool"),
    ] {
        check(base, &candidate, 1);
    }
    let iface =
        "iface I { fn f(view self, x:i64) -> i64 req x >= 0 ens ret >= x dec x eff { io }; }";
    for candidate in [
        iface.replace("view", "inout"),
        iface.replace("req x >= 0", "req x > 0"),
        iface.replace("ens ret >= x", "ens true"),
        iface.replace("dec x", "dec 0"),
        iface.replace("io", "io, mem"),
        iface.replace("eff { io }", ""),
    ] {
        check(iface, &candidate, 1);
    }
}

const EXTERN: &str = r#"extern "C" fn probe(n:i64) -> i64 req n > 0 ens ret >= 0;"#;

#[test]
fn extern_assumptions_and_obligations_are_exact() {
    for candidate in [
        EXTERN.replace(';', " ens ret < 0;"),
        EXTERN.replace("ens ret >= 0", ""),
        EXTERN.replace("ret >= 0", "ret > 0"),
        EXTERN.replace("req n > 0", ""),
        EXTERN.replace("n > 0", "n >= 0"),
        EXTERN.replace("n > 0", "n > 1"),
        EXTERN.replace("n:i64", "n:i64{0..10}"),
        EXTERN.replace("n:i64", "inout n:i64"),
        EXTERN.replace("-> i64", "-> i32"),
        EXTERN.replace(';', " eff { io };"),
        format!(r#"{EXTERN} extern "C" fn other();"#),
        format!("{EXTERN} {EXTERN}"),
    ] {
        check(EXTERN, &candidate, 1);
    }
    let export = r#"pub extern "C" fn f() -> i64 ens ret >= 0 { ret 1; }"#;
    check(export, &export.replace(">= 0", "> 0"), 1);
    check(export, &export.replace("extern \"C\" ", ""), 1);
    check(
        &EXTERN.replace(';', " req n < 10 ens ret < 10 eff { io, mem };"),
        r#"extern "C" { fn probe(n:i64) -> i64 eff { mem, io } req n < 10 req (n>0) ens ret < 10 ens ret >= 0; }"#,
        0,
    );
}

#[test]
fn removing_a_baseline_declaration_is_rejected() {
    for item in [
        "const LIM:i64 = 10;",
        "ghost fn valid(x:i64) -> bool { ret x > 0; }",
        "lemma fn positive() {}",
        "struct Digit { n:i64 }",
        "enum Choice { A, B }",
        "iface I { fn f(view self); }",
        EXTERN,
    ] {
        check(&format!("{item} fn keep() {{}}"), "fn keep() {}", 1);
    }
}

#[test]
fn effect_ceilings_are_per_function() {
    for effect in ["io", "mem", "fs", "net", "os", "sync", "thread"] {
        let effectful = format!("eff {{ {effect} }}");
        let base = format!("fn f() {{}} fn g() {effectful} {{}}");
        check(&base, &format!("fn f() {effectful} {{}} fn g() {{}}"), 1);
    }
}

#[test]
fn safe_effect_opt_in_is_scoped_to_fix_or_locked_verify() {
    let dir = Scratch::new();
    let path = dir.0.join("candidate.word");
    let run = |args: &[&str], exit, expected: &str| {
        let output = dir
            .wordc(args)
            .args(["candidate.word", "--format=agent"])
            .env_remove("WORD_STD")
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(exit), "{args:?}: {output:?}");
        assert!(
            String::from_utf8_lossy(&output.stdout).contains(expected),
            "{args:?}: {output:?}"
        );
    };
    let flag = "--allow-safe-effects";
    let lock = "--spec-lock=baseline.word";
    let original = "fn f() { io.println(1) }";
    fs::write(&path, original).unwrap();
    fs::write(dir.0.join("baseline.word"), original).unwrap();
    run(&["fix", flag, "--check"], 1, "planned");
    run(&["fix", lock, flag, flag], 2, "E_CLI_USAGE");
    run(&["verify", flag], 2, "E_CLI_USAGE");
    assert_eq!(fs::read_to_string(&path).unwrap(), original);
    run(&["fix"], 0, "fixed");
    run(&["verify", lock, flag], 0, r#""ok": true"#);
    run(&["fix", lock, flag, "--check"], 0, "clean");
    run(&["fix", lock, "--check"], 1, "E_SPEC_WEAKENED");
    for effect in ["raw_mem", "ffi", "diverge", "clock", "io, ffi"] {
        let candidate = format!("fn f() eff {{ {effect} }} {{}}");
        fs::write(&path, &candidate).unwrap();
        run(&["fix", lock, flag], 1, "E_SPEC_WEAKENED");
        assert_eq!(fs::read_to_string(&path).unwrap(), candidate);
    }
    for (base, candidate) in [
        (EXTERN, EXTERN.replace(';', " eff { io };")),
        ("lemma fn f() {}", "lemma fn f() eff { io } {}".into()),
        (
            "fn f() -> i64 ens ret == 1 { ret 1 }",
            "fn f() -> i64 eff { io } { ret 0 }".into(),
        ),
    ] {
        fs::write(dir.0.join("baseline.word"), base).unwrap();
        fs::write(&path, candidate).unwrap();
        run(&["fix", lock, flag], 1, "E_SPEC_WEAKENED");
    }
}

#[test]
fn refactoring_strengthening_and_normalized_declarations_are_clean() {
    let declarations = format!(
        "const LIM:i64 = 10; ghost fn valid(x:i64) -> bool {{ ret x > 0; }}
         lemma fn positive(x:i64) req x > 0 {{ assert(x > 0); }}
         struct Digit {{ n:i64{{0..10}} }} inv n >= 0
         enum Choice {{ None, Some(i64) }} iface I {{ fn f(view self) -> i64 ens ret >= 0; }}
         {EXTERN}"
    );
    check(
        &declarations,
        &declarations
            .replace("x > 0", "(x>0)")
            .replace("10;", "(10);"),
        0,
    );
    let base = "fn f(n:i64) -> i64 req n >= 0 ens ret >= -1 { ret n; }";
    for contract in ["ret >= -1", "ret >= 0", "ret >= 0 && ret == n"] {
        check(
            base,
            &base
                .replace("ret >= -1", contract)
                .replace("ret n;", "let y = n; ret y;"),
            0,
        );
    }
    let counted = "fn f() { let i = 5; while i > 0 { i = i - 1 } }";
    check(counted, &counted.replace("0 {", "0 inv i >= 0 dec i {"), 0);
    check("fn f() eff { io } {}", "fn f() {}", 0);
    let digit = "struct Digit { n:i64 } inv n >= 0";
    check(digit, &digit.replace("n >= 0", "0 <= n"), 0);
    check(digit, &digit.replace(">= 0", "> 0"), 1);
}
