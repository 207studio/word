use crate::{state::VerifyState, UnitCx, Verifier};
use std::collections::HashMap;
use word_ast::ast::Program;
use word_parse::{lexer::tokenize, parser::Parser};

fn parse(src: &str) -> Program {
    let ast = Parser::new(tokenize(src).unwrap()).parse_program().unwrap();
    word_mono::monomorphize_program(&ast).unwrap()
}

fn check(src: &str, expected: Option<&str>) {
    let program = parse(src);
    let diagnostics = Verifier::new(&program).verify_uncached().diagnostics;
    let ok = match expected {
        Some(code) => diagnostics.iter().any(|d| d.code == code),
        None => diagnostics.is_empty(),
    };
    assert!(ok, "{src}\n{diagnostics:#?}");
}

#[test]
fn dimension_contracts_bound_row_offsets_in_any_order() {
    let clauses = ["a.len == w * h", "w >= 0", "h >= 0"];
    for i in 0..3 {
        for j in 0..3 {
            if i == j {
                continue;
            }
            let ordered = [clauses[i], clauses[j], clauses[3 - i - j]];
            for separator in [" && ", " req "] {
                let req = ordered.join(separator);
                check(
                    &format!(
                        "fn get(view a: Slice<i64>, w:i64, h:i64, x:i64, y:i64) -> i64
                    req {req} req x >= 0 && x < w && y >= 0 && y < h
                    ens ret == a[w*y+x] {{ ret a[y*w+x] }}"
                    ),
                    None,
                );
            }
        }
    }
    check("fn take(view a: Slice<i64>, w:i64, h:i64) req a.len == w*h && w>=0 && h>=0 {}
        fn pass(view b: Slice<i64>, u:i64, v:i64) req u>=0 req v>=0 req v*u==b.len { take(b,u,v); }", None);
    check(
        "fn get(view a: Slice<i64>, w:i64, h:i64, x:i64, y:i64)
        req h*w == a.len && x >= 0 && x < w && y >= 0 && y < h
        ens a[y*w+x] == a[x+w*y] {}",
        None,
    );
    check(
        "fn get(view a: Slice<i64>, w:i64, h:i64, x:i64, y:i64) -> i64
        req h*w == a.len && x >= 0 && x <= w && y >= 0 && y < h
        { ret a[y*w+x] }",
        Some("E_SLICE_BOUNDS"),
    );
}

#[test]
fn mathematical_equality_does_not_imply_machine_range() {
    check("fn f(x:i64,y:i64) ens x*y == y*x {}", None);
    check(
        "fn f(x:i64,y:i64) -> i64 req x*y == y*x { ret x*y }",
        Some("E_INT_OVERFLOW"),
    );
    check(
        "fn f(x:i32,y:i32) -> i64 req x>=0 && x<=100000 && y>=0 && y<=100000
            ens ret == x*y { ret (x as i64)*(y as i64); }",
        Some("E_CONTRACT_UNDECIDABLE"),
    );
    check(
        "fn f(x:i32,y:i32) -> i64 req x>=0 && x<=100000 && y>=0 && y<=100000
            ens ret == (x as i64)*(y as i64) { ret (x as i64)*(y as i64); }",
        None,
    );
    check("fn f(x:u64) ens (x & 18446744073709551615) == x {}", None);
    check(
        "fn f(x:i64,y:i64) ens x*y == y*x+1 {}",
        Some("E_POSTCOND_FAIL"),
    );
    check(
        "fn f(x:i64,y:i64,n:i64) -> i64 req n == x*y ens ret == n { ret y*x }",
        None,
    );
    check(
        "fn f(x:i64,y:i64) ens (x*y)/2 == (y*x)/2 {}",
        Some("E_CONTRACT_UNDECIDABLE"),
    );
    check(
        "fn f(x:i64,y:i64) { assert(x*y == y*x); }",
        Some("E_CONTRACT_UNDECIDABLE"),
    );
}

#[test]
fn bounded_field_indices_use_typed_operands() {
    for (guard, index) in [
        ("req k >= 0", "k % t.slots.len"),
        ("", "k & (t.slots.len - 1)"),
    ] {
        let src = format!(
            "struct Table {{ slots: [i32; 8] }}
            fn get(view t:Table,k:i64) -> i32 {guard}
            ens ret == t.slots[{index}] {{ ret t.slots[{index}] }}"
        );
        check(&src, None);
        check(&src.replace("ret ==", "ret !="), Some("E_POSTCOND_FAIL"));
    }
    check(
        "struct Table { slots: [i64; 7] } fn bad(view t:Table,k:i64)
        ens t.slots[k & t.slots.len] == t.slots[k & t.slots.len] {}",
        Some("E_CONTRACT_UNDECIDABLE"),
    );
    check(
        "struct Table { slots: [i64; 8] } fn bad(view t:Table,k:i64)
        ens t.slots[k % t.slots.len] == t.slots[k % t.slots.len] {}",
        Some("E_CONTRACT_UNDECIDABLE"),
    );
}

#[test]
fn checked_negation_uses_the_sequence_element_width_before_cancellation() {
    for (ty, first, second) in [
        ("i8", "-128", "127"),
        ("i16", "-32768", "9"),
        ("i32", "-2147483648", "7"),
        ("u16", "1", "0"),
        ("u32", "3", "0"),
        ("u64", "5", "0"),
    ] {
        let source = format!(
            "fn check(flag: bool) {{
                let a: [{ty}; 2] = [{first}, {second}];
                ghost let s: Seq<{ty}> = seq_view(a);
                let k = 0;
                if flag {{ k = 1; }}
                assert(!flag || (-seq_get(s, k)) * 0 == 0);
            }}"
        );
        check(&source, None);
        check(
            &source.replace("!flag || ", ""),
            Some("E_CONTRACT_UNDECIDABLE"),
        );
    }
    check(
        "fn byte() {
            let a: [u8; 1] = [255];
            ghost let s: Seq<u8> = seq_view(a);
            assert(-seq_get(s, 0) == -255);
        }",
        None,
    );
}

#[test]
fn quantified_arithmetic_is_local_and_checked() {
    for (body, accepted) in [
        ("i*i < 100", true),
        ("i % 3 <= 2", true),
        ("(i & 3) <= 3", true),
        ("i % (i-i) == 0", false),
        ("i * 9223372036854775807 >= 0", false),
    ] {
        let ast = parse(&format!("fn f() ens forall i in 0..10 => {body} {{}}"));
        let verifier = Verifier::new(&ast);
        let cx = UnitCx::new(&verifier.frozen);
        let mut st = VerifyState::new();
        let formula = cx.contract_formula(&ast.functions[0].ensures[0], &mut st, &HashMap::new());
        assert_eq!(formula.is_some(), accepted, "{body}");
        assert!(st.path_conds.is_empty());
        assert!(st.mul_terms.is_empty() && st.op_terms.is_empty());
    }
}

#[test]
fn product_bounds_do_not_move_guards_across_partial_operations() {
    check(
        "fn f(x:i64,y:i64,n:i64) req x*y >= 0 req n == x*y ens n >= 0 {}",
        None,
    );
    check("fn f(x:i64,y:i64) req x*y >= 0 req x >= 0 && x <= 10 && y >= 0 && y <= 100 ens x*y <= 1000 {}", None);
    check(
        "fn f(k:i64) req (10 % k) >= 0 && k > 0 {}",
        Some("E_CONTRACT_UNDECIDABLE"),
    );
    check("fn f(k:i64) req k > 0 && (10 % k) >= 0 {}", None);
}

#[test]
fn proof_calls_use_declared_operand_types_and_check_their_preconditions() {
    let declaration = "ghost fn value(x:i32) -> i32 { ret x; }
        lemma fn below(x:i32,y:i32) req x >= 0 && x <= 10 && y >= 0 && y <= 10 ens x*y <= 100 {}";
    check(&format!("{declaration} fn f(x:i32) req x >= 0 && x <= 10 {{ below(x,x); assert(value(x)*x <= 100); }}"), None);
    check(
        &format!("{declaration} fn f(x:i32) req x >= 0 && x <= 11 {{ below(x,x); }}"),
        Some("E_PRECOND_FAIL"),
    );
    check(
        &format!("{declaration} fn f(x:i32) req x >= 0 && x <= 10 {{ assert(value(x)*x < 100); }}"),
        Some("E_ASSERT_FAIL"),
    );
}

#[test]
fn solver_checks_binder_dependent_products_and_remainders() {
    if !std::process::Command::new("z3")
        .arg("--version")
        .output()
        .is_ok_and(|out| out.status.success())
    {
        return;
    }
    let plain = "fn f() ens forall i in 0..10 =>";
    let indexed = "fn f(a:[i64;10]) req forall j in 0..10 => a[j] == j ens forall i in 0..4 =>";
    for (head, body, valid) in [
        (plain, "i*i < 100", true),
        (plain, "i*i < 81", false),
        (plain, "i % 3 < 3", true),
        (plain, "i % 3 < 2", false),
        (plain, "forall j in 0..10 => i*j <= 81", true),
        (plain, "forall j in 0..10 => i*j < 81", false),
        (indexed, "a[i*i] == i*i", true),
        (indexed, "a[i*i] == i", false),
    ] {
        let ast = parse(&format!("{head} {body} {{}}"));
        let mut options = crate::ProofOptions::default();
        options.enable_z3();
        let report = Verifier::new(&ast).with_options(&options).verify_uncached();
        assert_eq!(
            report.diagnostics.is_empty(),
            valid,
            "{body}\n{:#?}",
            report.diagnostics
        );
        if !valid {
            assert!(
                options.solver_stats().unwrap().sat > 0,
                "{body}\n{:#?}",
                report.diagnostics
            );
        }
    }
}

#[test]
fn ghost_operands_materialise_before_use() {
    let src = "fn f(a:[i64; 7], k:i64) req k >= 0 {
        ghost let s: Seq<i64> = seq_view(a);
        assert(seq_get(s, k % seq_len(s)) == a[k % a.len]); }";
    check(src, None);
    check(&src.replace("==", "!="), Some("E_ASSERT_FAIL"));
    check(
        "fn f(k:i64) req k >= 0 {
        let a:[i64;7] = [23;7];
        ghost let s: Seq<i64> = seq_view(a);
        ghost let v:i64 = seq_get(s, k % seq_len(s));
        assert(v == 23); }",
        None,
    );
    check(
        "fn f(k:i64) req k >= 0 && k < 20 { ghost let x:i64 = k*k; assert(x <= 361); }",
        None,
    );
    check(
        "fn f(k:i64) { ghost let x:i64 = k*k; }",
        Some("E_INT_OVERFLOW"),
    );
}

#[test]
fn pure_product_definitions_support_mathematical_equality() {
    let decl = "ghost fn square(x:i64) -> i64 { ret x*x; }";
    check(
        &format!("{decl} fn f(n:i64) ens square(n) == n*n {{}}"),
        None,
    );
    check(
        &format!("{decl} fn f(n:i64) ens square(n) == n*n+1 {{}}"),
        Some("E_POSTCOND_FAIL"),
    );
    check(
        &format!("{decl} fn f(n:i64) ens square(n+1) == (n+1)*(n+1) {{}}"),
        Some("E_CONTRACT_UNDECIDABLE"),
    );
}
