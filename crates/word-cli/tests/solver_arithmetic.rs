mod support;

use std::fs;
use std::process::Command;
use support::Scratch;

fn verify(source: &str, solver: bool, expected: i32) -> String {
    let case = Scratch::new();
    fs::write(
        case.0.join("main.word"),
        format!("{source}\nfn main() -> i64 {{ ret 0; }}"),
    )
    .unwrap();
    let mut cmd = case.wordc(&["verify", "main.word", "--format=agent", "--no-cache"]);
    if solver {
        cmd.arg("--solver=z3");
    }
    let output = cmd.output().unwrap();
    let json = String::from_utf8(output.stdout).unwrap();
    assert_eq!(output.status.code(), Some(expected), "{source}\n{json}");
    json
}

fn z3_available() -> bool {
    Command::new("z3")
        .arg("--version")
        .output()
        .is_ok_and(|out| out.status.success())
}

#[test]
fn requirements_use_earlier_bounds_at_entry_and_calls() {
    for sep in [" && ", " req "] {
        let source = format!(
            "fn need(x:i64,n:i64) req x >= 1 && x <= 20{sep}n == x*x {{}}
            fn pass(a:i64) req a > 0 && a <= 20 {{ need(a, a*a); }}"
        );
        verify(&source, false, 0);
        let failed = verify(&source.replace("need(a, a*a)", "need(a, 0)"), false, 1);
        assert!(failed.contains("E_PRECOND_FAIL"), "{failed}");
    }
    let reversed = verify(
        "fn bad(x:i64) req x*x >= 0 && x >= 1 && x <= 20 {}",
        false,
        1,
    );
    assert!(reversed.contains("E_CONTRACT_UNDECIDABLE"), "{reversed}");
}

#[test]
fn guarded_division_does_not_discharge_an_unguarded_trap() {
    for op in ["/", "%"] {
        let guarded = format!("fn f(x:i64,d:i64) req x > -100 && (d == 0 || x {op} d == x {op} d)");
        verify(&format!("{guarded} {{}}"), false, 0);
        let bad = verify(&format!("{guarded} ens x {op} d == x {op} d {{}}"), true, 1);
        assert!(bad.contains("E_CONTRACT_UNDECIDABLE"), "{bad}");
        let min = verify(
            &format!("fn f(x:i64) ens x {op} -1 == x {op} -1 {{}}"),
            true,
            1,
        );
        assert!(min.contains("E_CONTRACT_UNDECIDABLE"), "{min}");
    }
}

#[test]
fn z3_rechecks_symbolic_arithmetic_without_replacing_real_witnesses() {
    let square = "fn f(x:i64) -> i64 req x >= -20 && x <= 20 ens ret >= x { ret x*x; }";
    let real = verify(&square.replace(">= x", "> 0"), true, 1);
    assert!(
        real.contains("real_counterexample") && real.contains(r#""queries": 0"#),
        "{real}"
    );
    if !z3_available() {
        return;
    }
    for source in [
        square,
        "fn f(x:i64,y:i64) -> i64 req x >= -40 && x <= -2 && y >= -9 && y <= -2 ens ret >= 0 && ret <= 20 { ret x / y; }",
        "fn f(x:i64,y:i64) -> i64 req x >= -40 && x <= -2 && y >= -9 && y <= -2 ens ret <= 0 && ret > y { ret x % y; }",
    ] {
        let proof = verify(source, true, 0);
        assert!(proof.contains(r#""unsat": 1"#) && proof.contains(r#""trust_assumptions": ["z3"]"#), "{proof}");
    }
    let failed = verify("fn bad(x:i64,y:i64) -> i64 req x >= 1 && x <= 1000 && y >= 1 && y <= 1000 ens ret <= 1000 { ret x*y; }", true, 1);
    assert!(
        failed.contains(r#""sat": 1"#) && failed.contains(r#""counterexample": null"#),
        "{failed}"
    );
}

#[test]
fn fallback_preserves_guarded_assignments_after_many_joins() {
    if !z3_available() {
        return;
    }
    let params = (0..12)
        .map(|i| format!("x{i}:i64"))
        .collect::<Vec<_>>()
        .join(",");
    let updates = (1..12)
        .map(|i| format!("if x{i} > m {{ m=x{i}; }}"))
        .collect::<String>();
    let source = format!("fn f({params}) -> i64 ens ret >= x0 {{ let m=x0; {updates} ret m; }}");
    let proof = verify(&source, true, 0);
    assert!(proof.contains(r#""unsat": 1"#), "{proof}");
    let failed = verify(&source.replace(">= x0", "> x0"), true, 1);
    assert!(failed.contains(r#""sat": 1"#), "{failed}");
}

#[test]
fn guarded_products_do_not_constrain_other_paths_or_narrower_uses() {
    let guard = "fn f(x:i64) req x < -10 || x > 10 || x*x >= 0";
    verify(&format!("{guard} {{}}"), false, 0);
    let bad = verify(&format!("{guard} ens x >= -10 {{}}"), true, 1);
    assert!(bad.contains("E_POSTCOND_FAIL"), "{bad}");
    for factor in ["2", "y"] {
        let req = format!("req x == 9223372036854775807 && y == 2 && x*{factor} > 0");
        verify(&format!("fn f(x:i64,y:i64) {req} {{}}"), true, 0);
        let false_post = verify(&format!("fn f(x:i64,y:i64) {req} ens false {{}}"), true, 1);
        assert!(false_post.contains("E_POSTCOND_FAIL"), "{false_post}");
        let checked = verify(
            &format!("fn f(x:i64,y:i64) -> i64 {req} {{ret x*{factor};}}"),
            true,
            1,
        );
        assert!(checked.contains("E_INT_OVERFLOW"), "{checked}");
    }
    let narrow = verify("fn f(x:i32,y:i32) -> i64 req x>=0 && x<=100000 && y>=0 && y<=100000 ens ret == x*y {ret (x as i64)*(y as i64);}", true, 1);
    assert!(narrow.contains("E_CONTRACT_UNDECIDABLE"), "{narrow}");
    if z3_available() {
        let impossible = verify("fn f(x:i64) req x > -10 && x < 10 && x*x == 2 {}", true, 1);
        assert!(impossible.contains("E_REQ_UNSAT"), "{impossible}");
    }
}
