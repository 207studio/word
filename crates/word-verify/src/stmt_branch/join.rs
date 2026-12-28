use crate::{DiagCause, Diagnostic, Verifier};
use word_parse::{lexer::tokenize, parser::Parser};

fn diagnostics(source: &str) -> Vec<Diagnostic> {
    let program = Parser::new(tokenize(source).unwrap())
        .parse_program()
        .unwrap();
    let program = word_mono::monomorphize_program(&program).unwrap();
    Verifier::new(&program).verify_uncached().diagnostics
}

fn proves(source: &str) {
    let errors = diagnostics(source);
    assert!(errors.is_empty(), "{errors:#?}");
}

#[test]
fn independent_disjunctions_preserve_a_conditional_field_update() {
    let params = (0..12).map(|i| format!(", p{i}: i64")).collect::<String>();
    let choices = (0..12)
        .map(|i| format!("req p{i} == 0 || p{i} == 1 "))
        .collect::<String>();
    let source = format!(
        "struct Row {{ size: i64, data: i64 }}
         fn update(inout r: Row) ens r.size == old(r.size) {{ r.data = 3; }}
         fn f(flag: bool{params}) {choices} {{
             let row = Row {{ size: 4, data: 0 }};
             if flag {{ update(row); }}
             assert(row.size == 4);
         }}"
    );
    proves(&source);
    assert!(!diagnostics(&source.replace("row.size == 4", "row.data == 0")).is_empty());
}

fn increments(count: usize, upper: usize, use_match: bool) -> String {
    let params = (0..count)
        .map(|i| format!("c{i}: bool"))
        .collect::<Vec<_>>()
        .join(", ");
    let mut source =
        format!("fn count({params}) -> i64 ens 0 <= ret && ret <= {upper} {{ let n: i64 = 0;");
    for i in 0..count {
        if use_match {
            source.push_str(&format!(
                "match c{i} {{ true => {{ n = n + 1; }}, false => {{}} }}"
            ));
        } else {
            source.push_str(&format!("if c{i} {{ n = n + 1; }}"));
        }
    }
    source.push_str("ret n; }");
    source
}

#[test]
fn independent_if_bounds() {
    for count in [4, 7, 9, 20, 50] {
        let simple = increments(count, count, false);
        let paired = simple
            .replace("fn count(", "fn count(flag: bool, ")
            .replace("if c", "if flag && c");
        let reads: String = (0..count)
            .map(|i| format!("if k > {i} && s[{i}] == 97 {{ n = n + 1; }}"))
            .collect();
        let slice = format!(
            "fn count(view s: Slice<u8>) -> i64 ens 0 <= ret && ret <= {count} {{
            let n = 0; let k = slice.len(s); {reads} ret n; }}"
        );
        let post = format!("ens 0 <= ret && ret <= {count}");
        for source in [&simple, &paired, &slice] {
            proves(&source.replace(&post, ""));
            proves(source);
            let wrong = source.replace(&post, &format!("ens 0 <= ret && ret <= {}", count - 1));
            let errors = diagnostics(&wrong);
            assert_eq!(errors.len(), 1, "{wrong}: {errors:?}");
            assert_eq!(errors[0].code, "E_POSTCOND_FAIL", "{wrong}: {errors:?}");
            assert_eq!(errors[0].cause, DiagCause::RealCounterexample, "{errors:?}");
            let model = errors[0].counterexample.as_ref().unwrap();
            assert_eq!(model["n"], count as i128);
            if source == &slice {
                assert!(model["s.len"] >= count as i128);
            }
            if source == &paired {
                assert_eq!(model["flag"], 1);
                for i in 0..count {
                    assert_eq!(model[&format!("c{i}")], 1);
                }
            }
            if count == 50 && source != &simple {
                let errors = diagnostics(&source.replace("0 <= ret", "1 <= ret"));
                assert_eq!(errors.len(), 1, "{errors:?}");
                assert_eq!(errors[0].code, "E_POSTCOND_FAIL", "{errors:?}");
                assert_eq!(errors[0].cause, DiagCause::RealCounterexample, "{errors:?}");
                assert_eq!(errors[0].counterexample.as_ref().unwrap()["n"], 0);
            }
        }
    }
}

#[test]
fn conjunction_retains_both_operands() {
    let source = "fn count(a: bool, b: bool) -> i64 ens ret == 1 {
        let n = 0;
        if a && !b { n = n + 1; }
        if !a { n = n + 1; }
        if a && b { n = n + 1; }
        ret n;
    }";
    proves(source);
    let errors = diagnostics(&source.replace("a && !b", "a && b"));
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert_eq!(errors[0].cause, DiagCause::RealCounterexample);
}

#[test]
fn mixed_paths_retain_guarded_reads() {
    let source = "fn count(view s: Slice<u8>) -> i64 ens ret <= 1 {
        let n = 0;
        let k = slice.len(s);
        if k > 0 && s[0] == 97 { n = n + 1; }
        if k > 0 && s[0] == 98 { n = n + 1; }
        ret n;
    }";
    proves(source);
    let errors = diagnostics(&source.replace("ret <= 1", "ret == 0"));
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert_eq!(errors[0].code, "E_POSTCOND_FAIL", "{errors:?}");
    assert_eq!(errors[0].cause, DiagCause::RealCounterexample, "{errors:?}");
    let overlap = diagnostics(&source.replace("== 98", "== 97"));
    assert_eq!(overlap.len(), 1, "{overlap:?}");
    assert_eq!(overlap[0].code, "E_POSTCOND_FAIL", "{overlap:?}");
    assert_eq!(
        overlap[0].cause,
        DiagCause::RealCounterexample,
        "{overlap:?}"
    );
    assert_eq!(overlap[0].counterexample.as_ref().unwrap()["n"], 2);
}

#[test]
fn repeated_disjunctions_preserve_both_endpoint_witnesses() {
    let source = "fn count(a:bool, b:bool, c:bool) -> i64 ens -1 <= ret && ret <= 10 {
        let n = 0;
        if a || b { n = n - 1; }
        if a || b { n = n + 3; }
        if c && (a || b) { n = n + 3; }
        if a && !b { n = n + 2; }
        if b { n = n + 3; }
        if !a && !b { n = n - 1; }
        if a || b { n = n + 2; }
        ret n;
    }";
    proves(source);
    for (bound, expected) in [("ret < 10", 10), ("ret > -1", -1)] {
        let errors = diagnostics(&source.replace("-1 <= ret && ret <= 10", bound));
        assert_eq!(errors.len(), 1, "{errors:?}");
        assert_eq!(errors[0].code, "E_POSTCOND_FAIL", "{errors:?}");
        assert_eq!(errors[0].cause, DiagCause::RealCounterexample, "{errors:?}");
        let model = errors[0].counterexample.as_ref().unwrap();
        assert_eq!(model["n"], expected, "{model:?}");
        if expected == 10 {
            assert_eq!((model["b"], model["c"]), (1, 1));
        } else {
            assert_eq!((model["a"], model["b"]), (0, 0));
        }
    }
}

#[test]
fn arithmetic_guards_and_their_complements_share_precise_joins() {
    let source = "fn count(x:i64, y:i64) -> i64
        req -2 <= x && x <= 2 && -2 <= y && y <= 2
        ens 1 <= ret && ret <= 2 {
            let n = 0;
            if x + y == 2 { n = n + 2; }
            if x <= y { n = n + 2; }
            if x < 1 || y < 0 { n = n - 2; }
            if x <= y { n = n - 1; }
            if !(x < 1 || y < 0) { n = n - 2; }
            if !(x <= y) { n = n + 2; }
            if !(x + y == 2) { n = n + 2; }
            ret n;
        }";
    proves(source);
    for (bound, expected) in [("ret < 2", 2), ("ret > 1", 1)] {
        let errors = diagnostics(&source.replace("1 <= ret && ret <= 2", bound));
        assert_eq!(errors.len(), 1, "{errors:?}");
        let d = &errors[0];
        assert_eq!(d.code, "E_POSTCOND_FAIL", "{d:?}");
        assert_eq!(d.cause, DiagCause::RealCounterexample, "{d:?}");
        let w = d.counterexample.as_ref().unwrap();
        assert_eq!(w["n"], expected);
        assert_eq!(w["x"] > w["y"], expected == 2);
    }
}

#[test]
fn guarded_increments_at_the_integer_limit_respect_reassignment() {
    let source = "fn count(x:i64) -> i64 req 0 <= x && x <= 1 ens ret == 9223372036854775807 {
        let n = 9223372036854775806;
        if x == 0 { n = n + 1; }
        if !(x == 0) { n = n + 1; }
        ret n;
    }";
    proves(source);
    let changed = source.replace("if !", "x = 1 - x; if !");
    let errors = diagnostics(&changed);
    let overflow = errors.iter().find(|d| d.code == "E_INT_OVERFLOW").unwrap();
    assert_eq!(overflow.cause, DiagCause::RealCounterexample, "{errors:?}");
    let w = overflow.counterexample.as_ref().unwrap();
    assert_eq!((w["x"], w["n"]), (0, i64::MAX as i128));
}

#[test]
fn complementary_increments() {
    for complement in ["!c", "c == false"] {
        let source = format!(
            "fn count(c: bool) -> i64 ens ret == 1 {{
            let n = 0; if c {{ n = n + 1; }} if {complement} {{ n = n + 1; }} ret n; }}"
        );
        proves(&source);
        let overlap = diagnostics(&source.replace(&format!("if {complement}"), "if c"));
        assert_eq!(overlap.len(), 1, "{overlap:?}");
        assert_eq!(overlap[0].code, "E_POSTCOND_FAIL", "{overlap:?}");
        assert_eq!(overlap[0].cause, DiagCause::RealCounterexample);
        let errors = diagnostics(&source.replace("ret == 1", "ret == 0"));
        assert_eq!(errors.len(), 1, "{errors:?}");
        assert_eq!(errors[0].cause, DiagCause::RealCounterexample);
    }
}

#[test]
fn independent_match_bounds() {
    proves(&increments(50, 50, true));
}

#[test]
fn tight_bound_has_a_replayable_counterexample() {
    for use_match in [false, true] {
        let upper = increments(50, 49, use_match);
        let lower = increments(50, 50, use_match).replace("0 <= ret", "1 <= ret");
        for (source, bit) in [(upper, 1), (lower, 0)] {
            let errors = diagnostics(&source);
            assert_eq!(errors.len(), 1, "{errors:#?}");
            let failure = &errors[0];
            assert_eq!(failure.code, "E_POSTCOND_FAIL", "{failure:?}");
            assert_eq!(failure.cause, DiagCause::RealCounterexample, "{failure:?}");
            let model = failure.counterexample.as_ref().unwrap();
            for i in 0..50 {
                assert_eq!(model[&format!("c{i}")], bit);
            }
        }
    }
}

#[test]
fn signed_branch_offsets_replay_both_extrema() {
    let source = "fn count(a:bool,b:bool,c:bool,d:bool,e:bool,f:bool,g:bool,h:bool) -> i64
        ens 4 <= ret && ret <= 54 {
        let n = 14;
        if !a { n = n + 9; } else { n = n - 5; }
        if b { n = n + 3; } else { n = n + 9; }
        match c { true => { n = n - 2; }, false => { n = n - 5; } }
        if !d { n = n + 8; } else { n = n + 9; }
        match e { true => { n = n - 5; }, false => { n = n - 2; } }
        if !f { n = n - 1; } else { n = n + 8; }
        match g { true => { n = n - 1; }, false => { n = n + 1; } }
        if h { n = n - 4; } else { n = n + 8; }
        ret n;
    }";
    proves(source);
    for (wrong, result) in [
        (source.replace("4 <= ret", "5 <= ret"), 4),
        (source.replace("ret <= 54", "ret <= 53"), 54),
    ] {
        let errors = diagnostics(&wrong);
        assert_eq!(errors.len(), 1, "{errors:?}");
        assert_eq!(errors[0].code, "E_POSTCOND_FAIL");
        assert_eq!(errors[0].cause, DiagCause::RealCounterexample);
        assert_eq!(errors[0].counterexample.as_ref().unwrap()["n"], result);
    }
}

#[test]
fn overwriting_a_phi_does_not_reuse_its_bounds() {
    let errors = diagnostics(
        "fn reset(b: bool, x: i64) -> i64 ens 0 <= ret && ret <= 1 {
            let n = 0; if b { n = 1; } n = x; ret n;
        }",
    );
    assert_eq!(errors.len(), 1, "{errors:#?}");
    let failure = &errors[0];
    assert_eq!(failure.code, "E_POSTCOND_FAIL");
    assert_eq!(failure.cause, DiagCause::RealCounterexample);
    assert!(!(0..=1).contains(&failure.counterexample.as_ref().unwrap()["x"]));
}

#[test]
fn qualified_branches_preserve_correlations() {
    proves(
        "fn adjust(b: bool, x: i64) -> i64 req -100 <= x && x <= 100
            ens (b && ret == 5) || (!b && ret == -4) {
            let a = x; let y = x;
            if !b { a = a - 2; y = y + 2; }
            else { a = a + 3; y = y - 2; }
            ret a - y;
        }",
    );
    proves(
        "fn choose(k: i64, x: i64, y: i64) -> i64
            ens (k != 3 || ret == x) && (k == 3 || ret == y) {
            let r = y;
            match k { 3 => { r = x; }, _ => { r = y; } }
            ret r;
        }",
    );
}

#[test]
fn interval_hull_includes_every_live_match_arm() {
    let cases: String = (1..=10)
        .map(|i| format!("{i} => {{ n = {i}; }},"))
        .collect();
    let source = format!(
        "fn choose(k: i64) -> i64 ens -1 <= ret && ret <= 10 {{
            let n = -1; match k {{ {cases} }} ret n;
        }}"
    );
    proves(&source);
    for wrong in [
        source.replace("-1 <=", "0 <="),
        source.replace("<= 10", "<= 9"),
    ] {
        let errors = diagnostics(&wrong);
        assert_eq!(errors.len(), 1, "{errors:?}");
        assert_eq!(errors[0].code, "E_POSTCOND_FAIL", "{errors:?}");
    }
}

#[test]
fn wide_match_keeps_the_common_symbolic_offset() {
    let cases: String = (1..=10)
        .map(|i| format!("{i} => {{ n = x + {i}; }},"))
        .collect();
    let source = format!(
        "fn shift(k: i64, x: i64) -> i64 req 0 <= x && x <= 100
            ens x <= ret && ret <= x + 10 {{
            let n = x; match k {{ {cases} _ => {{ n = x; }} }} ret n;
        }}"
    );
    let implicit = source.replace("_ => { n = x; }", "");
    for program in [&source, &implicit] {
        proves(program);
        let wrong = program.replace("ret <= x + 10", "ret <= x + 9");
        let errors = diagnostics(&wrong);
        assert_eq!(errors.len(), 1, "{errors:?}");
        assert_eq!(errors[0].code, "E_POSTCOND_FAIL", "{errors:?}");
    }
    let wrong = implicit.replace("let n = x;", "let n = x - 1;");
    assert!(!diagnostics(&wrong).is_empty());
}

#[test]
fn conflicting_and_missing_arms_do_not_strengthen_a_bound() {
    for body in [
        "if b { n = 3; }",
        "match b { true => { n = 3; }, false => {} }",
        "if b { n = 3; } else { n = x; }",
        "match b { true => { n = 3; }, _ => { n = x; } }",
    ] {
        let source = format!(
            "fn choose(b: bool, x: i64) -> i64 ens ret == 3 {{
                let n = 0; {body} ret n;
            }}"
        );
        let errors = diagnostics(&source);
        assert_eq!(errors.len(), 1, "{body}: {errors:?}");
        let failure = &errors[0];
        assert_eq!(failure.code, "E_POSTCOND_FAIL", "{failure:?}");
        assert_eq!(failure.cause, DiagCause::RealCounterexample, "{failure:?}");
        assert_eq!(failure.counterexample.as_ref().unwrap()["b"], 0);
    }
}

#[test]
fn derived_bounds_do_not_displace_a_parent_guard() {
    let locals: String = (0..16).map(|i| format!("let x{i} = 0;")).collect();
    let writes: String = (0..16).map(|i| format!("x{i} = 1;")).collect();
    proves(&format!(
        "fn count(b: bool, c: bool) -> i64 ens b || ret == 0 {{
        {locals} if b {{ if c {{ {writes} }} }} ret x0; }}"
    ));
}

#[test]
fn negated_increments_retain_the_zero_witness() {
    let src = increments(50, 49, false).replace("if c", "if !c");
    let errors = diagnostics(&src);
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert_eq!(errors[0].code, "E_POSTCOND_FAIL");
    assert_eq!(errors[0].cause, DiagCause::RealCounterexample);
}

#[test]
fn wide_match_preserves_only_common_differences() {
    let arms: String = (1..=8)
        .map(|i| format!("{i} => {{ x = {i}; y = {i}; }},"))
        .collect();
    let source = format!(
        "fn f(k:i64) -> i64 ens ret == 0 {{
        let x=0; let y=0; match k {{ {arms} }} ret x-y; }}"
    );
    proves(&source);
    assert!(!diagnostics(&source.replace("y = 8;", "y = 7;")).is_empty());
    assert!(!diagnostics(&source.replace("let y=0;", "let y=1;")).is_empty());
}

#[test]
fn permutation_and_reads_follow_the_same_live_arm() {
    let source = "fn order(inout a: Slice<i64>, i:i64, j:i64)
        req 0 <= i && i < a.len && 0 <= j && j < a.len
        ens perm(a, old(a)) ens a[i] <= a[j] eff { mem } {
            if a[i] > a[j] { let t = a[j]; a[j] = a[i]; a[i] = t; }
        }";
    proves(source);
    proves(&source.replace("a[i] = t;", "a[i] = t; ret;"));
    for wrong in [
        source.replace("a[i] = t;", "a[i] = a[j];"),
        source.replace("a[i] <= a[j]", "a[i] < a[j]"),
        source.replace("a[i] = t; }", "a[i] = t; } else { a[j] = 0; }"),
    ] {
        assert!(!diagnostics(&wrong).is_empty());
    }
}

#[test]
fn a_range_keeps_permutation_after_a_swap_call_and_on_the_empty_path() {
    let source = "fn swap(inout xs:Slice<i64>, i:i64, j:i64)
        req 0 <= i && i < xs.len && 0 <= j && j < xs.len
        ens perm(xs,old(xs)) eff { mem } {
            let t = xs[i]; xs[i] = xs[j]; xs[j] = t;
        }
        fn reverse(inout xs:Slice<i64>) ens perm(xs,old(xs)) eff { mem } {
            ghost let before:Seq<i64> = seq_view(xs);
            let n = slice.len(xs);
            for i in 0..n inv perm(xs,before) {
                swap(xs,i,n-1-i);
            }
        }";
    proves(source);
    proves(&source.replace("inv perm", "inv n > 0 inv perm"));
    let wrong = source.replace("swap(xs,i,n-1-i);", "swap(xs,i,n-1-i); xs[i]=0;");
    assert!(!diagnostics(&wrong).is_empty());
}

#[test]
fn permutation_preserves_only_shared_array_facts() {
    for ty in ["[i64;3]", "Slice<i64>"] {
        let src = format!(
            "fn flip(inout a:{ty}, b:bool)
            req a.len >= 3 ens perm(a, old(a))
            ens a[2] == old(a[2]) ens !b || a[0] == old(a[1]) eff {{ mem }} {{
                if b {{ let t=a[1]; a[1]=a[0]; a[0]=t; }}
            }}"
        );
        proves(&src);
        let wrong = src.replace("a[0]=t;", "a[0]=t; a[1]=0;");
        proves(&wrong.replace("ens perm", "ens b || perm"));
        let errors = diagnostics(&wrong);
        assert!(
            errors.iter().any(|d| d
                .violated_contract
                .as_deref()
                .is_some_and(|s| s.contains("perm"))),
            "{errors:?}"
        );
        assert!(!diagnostics(&src.replace("!b || ", "")).is_empty());
    }
}

#[test]
fn permutation_counts_large_repeated_sequences() {
    for n in [64, 65, 128, 257] {
        let mut src = String::from("fn check(x:i64, y:i64) {");
        for name in ["a", "b"] {
            let mut prev = String::from("seq_empty()");
            for i in 0..n {
                let k = if name == "a" { i } else { n - 1 - i };
                let v = k % 5;
                src.push_str(&format!(
                    "ghost let {name}{i}: Seq<i64> = seq_push({prev}, {v});"
                ));
                prev = format!("{name}{i}");
            }
        }
        let end = n - 1;
        src.push_str(&format!("assert(perm(a{end}, b{end})); }}"));
        let wrong = src.replace(&format!("b{}, 0", end - 1), &format!("b{}, 1", end - 1));
        let symbolic = |s: &str| s.replace(", 0)", ", x)").replace(", 1)", ", y)");
        proves(&src);
        proves(&symbolic(&src));
        if n == 128 {
            let swapped = src.replace("b127)", "seq_swap(a127, x, y))").replace(
                "y:i64) {",
                "y:i64) req 0 <= x && x < 128 && 0 <= y && y < 128 {",
            );
            proves(&swapped);
            proves(&src.replace("b127)", "seq_swap(a127, 0, 0))"));
            let unknown = src.replace("b0, 1", "b0, x").replace("b1, 0", "b1, y");
            for check in [
                unknown.clone(),
                unknown.replace("assert(perm", "assert(!perm"),
            ] {
                let errors = diagnostics(&check);
                assert_eq!(errors.len(), 1, "{errors:?}");
                assert_eq!(errors[0].code, "E_PROOF_UNKNOWN");
            }
        }
        for bad in [wrong.clone(), symbolic(&wrong)] {
            let errors = diagnostics(&bad);
            assert_eq!(errors.len(), 1, "{errors:?}");
            assert_eq!(errors[0].code, "E_ASSERT_FAIL", "{errors:?}");
        }
    }
}

#[test]
fn large_if_keeps_common_scalar_differences() {
    let writes: String = (0..40).map(|i| format!("let k{i} = {i};")).collect();
    let src = format!(
        "fn choose(b:bool) -> i64 ens ret == 2 {{
        let x=3; let y=1; if b {{ {writes} x=7; y=5; }} ret x-y; }}"
    );
    proves(&src);
    assert!(!diagnostics(&src.replace("y=5", "y=4")).is_empty());
}
