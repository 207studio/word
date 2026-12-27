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
fn requirement_order_preserves_bounds_at_entry_and_calls() {
    for sep in [" && ", " req "] {
        let source = format!(
            "fn need(x:i64,n:i64) req x >= 1 && x <= 20{sep}n == x*x {{}}
            fn pass(a:i64) req a > 0 && a <= 20 {{ need(a, a*a); }}"
        );
        verify(&source, false, 0);
        let failed = verify(&source.replace("need(a, a*a)", "need(a, 0)"), false, 1);
        assert!(failed.contains("E_PRECOND_FAIL"), "{failed}");
    }
    for req in [
        "x*x >= 0 && x >= 1 && x <= 20",
        "x >= 1 && x <= 20 && x*x >= 0",
    ] {
        let fn_source = format!("fn bounded(x:i64) req {req} ens x*x >= 1 {{}}");
        verify(&fn_source, false, 0);
        let failed = verify(&fn_source.replace("ens x*x >= 1", "ens x*x > 1"), false, 1);
        assert!(failed.contains("E_POSTCOND_FAIL"), "{failed}");
    }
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
        failed.contains(r#""sat": 1"#) && failed.contains("real_counterexample"),
        "{failed}"
    );
    let value = |name: &str| {
        failed
            .split_once(&format!("\"{name}\": "))
            .unwrap()
            .1
            .split(|c: char| !c.is_ascii_digit())
            .next()
            .unwrap()
            .parse::<i64>()
            .unwrap()
    };
    let (x, y) = (value("x"), value("y"));
    assert!(
        (1..=1000).contains(&x) && (1..=1000).contains(&y) && x * y > 1000,
        "{failed}"
    );
}

#[test]
fn quantified_nonlinear_array_queries_confirm_only_validated_inputs() {
    if !z3_available() {
        return;
    }
    let failed = verify(
        "fn free(view a:[i64;7]) ens forall i in 0..7 => a[i] <= i*i {}",
        true,
        1,
    );
    assert!(
        failed.contains("real_counterexample")
            && failed.contains(r#""sat": 1"#)
            && failed.contains("\"a["),
        "{failed}"
    );
    let proof=verify("fn ordered(view a:[i64;7]) req forall i in 0..7 => a[i] == i ens forall i in 0..7 => a[i] <= i*i {}",true,0);
    assert!(proof.contains(r#""unsat": 1"#), "{proof}");
}

#[test]
fn fallback_checks_arithmetic_under_guarded_sequence_reads() {
    if !z3_available() {
        return;
    }
    for source in [
        "fn f(inout a:[i64;5], i:i64{0..5}, x:i64, y:i64, flag:bool)
         req x >= -90 && x <= 90 && y >= -90 && y <= 90 {
             if flag { a[i] = x; } else { a[i] = y; }
             assert(forall j in 0..5 => i != j || a[j] * a[j] >= 0);
         }",
        "fn f(a:[i64;5], i:i64{0..5}, x:i64, y:i64)
         req x >= -60 && x <= 60 && y >= -60 && y <= 60 {
             ghost let s: Seq<i64> = seq_set(seq_view(a), i, x);
             assert(forall j in 0..5 => i != j || seq_get(s,j) * seq_get(s,j) + y * y >= 2 * x * y);
         }",
    ] {
        let proof = verify(source, true, 0);
        assert!(proof.contains(r#""trust_assumptions": ["z3"]"#), "{proof}");
        let (left, right) = source.rsplit_once(" >= ").unwrap();
        let wrong = verify(&format!("{left} > {right}"), true, 1);
        assert!(
            wrong.contains("E_ASSERT_FAIL") || wrong.contains("E_PROOF_UNKNOWN"),
            "{wrong}"
        );
        let unguarded = verify(&source.replace("i != j || ", ""), true, 1);
        assert!(unguarded.contains("E_CONTRACT_UNDECIDABLE"), "{unguarded}");
    }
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
