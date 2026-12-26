use crate::fuzz::{self, Family, Rng};
use crate::tests_support::*;
use crate::{check_sat, prove_implication, Formula, ProveErr, SatResult};

fn truth(value: Option<bool>) -> Formula {
    match value {
        Some(true) => Formula::True,
        Some(false) => Formula::False,
        None => Formula::Unknown("opaque".to_string()),
    }
}

const TRUTHS: [Option<bool>; 3] = [Some(false), None, Some(true)];

#[test]
fn and_or_not_follow_kleene_truth_tables() {
    let empty = Model::new();
    for (i, &a) in TRUTHS.iter().enumerate() {
        assert_eq!(
            Formula::negation(truth(a)).eval(&empty),
            TRUTHS[2 - i],
            "not {a:?}"
        );
        for (j, &b) in TRUTHS.iter().enumerate() {
            let and = Formula::And(vec![truth(a), truth(b)]);
            let or = Formula::Or(vec![truth(a), truth(b)]);
            assert_eq!(and.eval(&empty), TRUTHS[i.min(j)], "{a:?} and {b:?}");
            assert_eq!(or.eval(&empty), TRUTHS[i.max(j)], "{a:?} or {b:?}");
        }
    }
    assert_eq!(Formula::And(vec![]).eval(&empty), Some(true));
    assert_eq!(Formula::Or(vec![]).eval(&empty), Some(false));
}

#[test]
fn eval_defaults_missing_variables_to_zero() {
    let f = Formula::eq(lin(&[("x", 1), ("ghost", 5)], 0), c(4));
    assert_eq!(f.eval(&model(&[("x", 4)])), Some(true));
    assert_eq!(f.eval(&model(&[("x", 4), ("ghost", 1)])), Some(false));
}

#[test]
fn eval_reports_arithmetic_overflow_as_undetermined() {
    let over = Formula::Le(lin(&[("x", i128::MAX)], 0));
    let m = model(&[("x", 2)]);
    assert_eq!(over.eval(&m), None);
    assert_eq!(Formula::negation(over.clone()).eval(&m), None);
    assert_eq!(
        Formula::Or(vec![over.clone(), Formula::True]).eval(&m),
        Some(true)
    );
    assert_eq!(
        Formula::And(vec![over, Formula::False]).eval(&m),
        Some(false)
    );
}

#[test]
fn vars_collects_each_name_once_across_every_connective() {
    let f = Formula::And(vec![
        Formula::negation(Formula::le(var("b"), c(0))),
        Formula::Or(vec![
            Formula::ne(var("a"), var("c")),
            Formula::Unknown("q".to_string()),
            Formula::le(var("b"), c(1)),
        ]),
    ]);
    let names: Vec<String> = f.vars().into_iter().collect();
    assert_eq!(names, ["a", "b", "c"]);
}

#[test]
fn comparison_constructors_match_integer_comparisons() {
    let (x, y) = (var("x"), var("y"));
    for a in -3..=3 {
        for b in -3..=3 {
            let m = model(&[("x", a), ("y", b)]);
            let built = [
                (Formula::eq(x.clone(), y.clone()), a == b),
                (Formula::ne(x.clone(), y.clone()), a != b),
                (Formula::lt(x.clone(), y.clone()), a < b),
                (Formula::le(x.clone(), y.clone()), a <= b),
                (Formula::gt(x.clone(), y.clone()), a > b),
                (Formula::ge(x.clone(), y.clone()), a >= b),
            ];
            for (f, expected) in built {
                assert_eq!(f.eval(&m), Some(expected), "{a} {b} {f:?}");
                assert_eq!(Formula::negation(f).eval(&m), Some(!expected));
            }
        }
    }
}

#[test]
fn overflowing_constructors_become_unknown() {
    let low = c(i128::MIN);
    for f in [
        Formula::eq(var("x"), low.clone()),
        Formula::le(var("x"), low.clone()),
        Formula::lt(var("x"), low.clone()),
        Formula::gt(low.clone(), var("x")),
        Formula::ge(low.clone(), var("x")),
    ] {
        assert_eq!(f.eval(&Model::new()), None, "{f:?}");
        assert!(matches!(check_sat(&f), SatResult::Unknown(_)), "{f:?}");
    }
}

fn contains_negation(f: &Formula) -> bool {
    match f {
        Formula::Not(_) => true,
        Formula::And(fs) | Formula::Or(fs) => fs.iter().any(contains_negation),
        _ => false,
    }
}

#[test]
fn nnf_preserves_meaning_on_generated_formulas() {
    let mut rng = Rng::new(404);
    let mut checked = 0;
    for q in fuzz::generate_family(12, Family::BoolMix, 400) {
        let base = q.formula();
        if base.vars().len() > 2 {
            continue;
        }
        let constant = truth(*rng.pick(&TRUTHS));
        let wrapped = Formula::negation(Formula::Or(vec![
            base.clone(),
            Formula::negation(Formula::And(vec![constant, base])),
        ]));
        let nnf = wrapped.to_nnf();
        assert!(!contains_negation(&nnf), "{nnf:?}");
        for point in box_points(&wrapped, -3, 3) {
            assert_eq!(
                wrapped.eval(&point),
                nnf.eval(&point),
                "{point:?} {wrapped:?}"
            );
        }
        checked += 1;
    }
    assert!(checked >= 100, "{checked}");
}

#[test]
fn negated_unknown_stays_unknown() {
    let f = Formula::negation(Formula::Unknown("why".to_string()));
    assert!(matches!(f.to_nnf(), Formula::Unknown(ref r) if r == "why"));
    assert_eq!(check_sat(&f), SatResult::Unknown("why".to_string()));
}

#[test]
fn slicing_never_changes_a_verdict() {
    let mut proofs = 0;
    let mut refutations = 0;
    let mut rng = Rng::new(2718);
    for q in fuzz::generate_family(55, Family::Implication, 400) {
        let goal = q.goal.clone().expect("implication");
        let mut assumptions = q.assumptions.clone();
        let low = rng.range_i128(-4, 4);
        assumptions.push(Formula::ge(var("island"), c(low)));
        assumptions.push(Formula::le(var("island"), c(low + rng.range_i128(-1, 3))));
        let mut whole = assumptions.clone();
        whole.push(Formula::negation(goal.clone()));
        let unsliced = check_sat(&Formula::And(whole));
        let sliced = prove_implication(&assumptions, &goal);
        match (&unsliced, &sliced) {
            (SatResult::Unsat, Ok(())) => proofs += 1,
            (SatResult::Sat(_), Err(ProveErr::Counterexample(m))) => {
                for a in &assumptions {
                    assert_eq!(a.eval(m), Some(true), "id={}", q.id);
                }
                assert_eq!(goal.eval(m), Some(false), "id={}", q.id);
                refutations += 1;
            }
            _ => panic!("id={} unsliced {unsliced:?} sliced {sliced:?}", q.id),
        }
    }
    assert!(proofs >= 100 && refutations >= 50, "{proofs} {refutations}");
}

#[test]
fn unknown_assumption_never_manufactures_a_proof() {
    let mut proofs = 0;
    for q in fuzz::generate_family(77, Family::Implication, 300) {
        let goal = q.goal.clone().expect("implication");
        let mut assumptions = q.assumptions.clone();
        assumptions.insert(0, Formula::Unknown("opaque".to_string()));
        let outcome = prove_implication(&assumptions, &goal);
        let mut without = q.assumptions.clone();
        without.push(Formula::negation(goal.clone()));
        match outcome {
            Ok(()) => {
                assert_eq!(
                    check_sat(&Formula::And(without)),
                    SatResult::Unsat,
                    "id={}",
                    q.id
                );
                proofs += 1;
            }
            Err(ProveErr::Counterexample(m)) => {
                panic!("id={} counterexample {m:?} ignores the opaque fact", q.id)
            }
            Err(ProveErr::Unknown(_)) => {}
        }
    }
    assert!(proofs >= 50, "{proofs}");
}

#[test]
fn contradiction_in_an_unrelated_variable_proves_any_goal() {
    let assumptions = [
        Formula::ge(var("dead"), c(1)),
        Formula::le(var("dead"), c(0)),
        Formula::ge(var("x"), c(0)),
    ];
    assert_eq!(
        prove_implication(&assumptions, &Formula::ge(var("x"), c(50))),
        Ok(())
    );
    assert_eq!(prove_implication(&assumptions, &Formula::False), Ok(()));
}

#[test]
fn counterexample_covers_unrelated_assumptions_too() {
    let assumptions = [
        Formula::eq(var("far"), c(42)),
        Formula::le(var("x"), c(-3)),
        Formula::ge(var("x"), c(-3)),
    ];
    assert_eq!(
        prove_implication(&assumptions, &Formula::ge(var("x"), c(0))),
        Err(ProveErr::Counterexample(model(&[("far", 42), ("x", -3)])))
    );
}
