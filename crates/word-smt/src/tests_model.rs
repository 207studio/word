use crate::fuzz::{self, Family, Query};
use crate::tests_support::*;
use crate::{Formula, SatResult, Solver};

fn assert_model_verifies(q: &Query, m: &Model) {
    for a in &q.assumptions {
        assert_eq!(
            a.eval(m),
            Some(true),
            "id={} family={} model {m:?} breaks {a:?}",
            q.id,
            q.family.name()
        );
    }
    if let Some(goal) = &q.goal {
        assert_eq!(
            goal.eval(m),
            Some(false),
            "id={} model {m:?} does not falsify {goal:?}",
            q.id
        );
    }
}

fn sweep(queries: &[Query]) -> usize {
    let mut verified = 0;
    for q in queries {
        if let SatResult::Sat(m) = fuzz::run(q) {
            assert_model_verifies(q, &m);
            verified += 1;
        }
    }
    verified
}

#[test]
fn every_model_across_all_families_satisfies_its_query() {
    let queries = fuzz::generate(31337, 640);
    for &family in Family::ALL {
        let subset: Vec<Query> = queries
            .iter()
            .filter(|q| q.family == family)
            .cloned()
            .collect();
        assert_eq!(subset.len(), 80);
        assert!(sweep(&subset) >= 15, "too few models in {}", family.name());
    }
}

#[test]
fn boundary_models_are_never_unverified() {
    let queries = fuzz::generate_family(99, Family::Boundary, 1500);
    assert!(sweep(&queries) >= 500);
}

#[test]
fn chain_models_over_many_variables_satisfy_every_link() {
    let queries = fuzz::generate_family(5, Family::FmChain, 300);
    assert!(sweep(&queries) >= 100);
}

#[test]
fn counterexamples_to_implications_falsify_the_goal() {
    let queries = fuzz::generate_family(17, Family::Implication, 500);
    let verified = sweep(&queries);
    let proved = queries
        .iter()
        .filter(|q| fuzz::run(q) == SatResult::Unsat)
        .count();
    assert!(verified >= 100, "{verified} counterexamples");
    assert!(proved >= 100, "{proved} proofs");
}

#[test]
fn solver_verdicts_are_reproducible_across_instances() {
    for q in fuzz::generate(8, 200) {
        let first = fuzz::run_with(&Solver::new(), &q);
        let second = fuzz::run_with(&Solver::default(), &q);
        assert_eq!(first, second, "id={}", q.id);
    }
}

#[test]
fn model_from_substitution_chain_is_reconstructed_in_dependency_order() {
    let f = Formula::And(vec![
        Formula::eq(var("a"), lin(&[("b", 1)], 3)),
        Formula::eq(var("b"), lin(&[("d", 1)], 4)),
        Formula::eq(var("d"), lin(&[("e", 1)], 5)),
        Formula::eq(var("e"), c(100)),
    ]);
    assert_eq!(
        crate::check_sat(&f),
        SatResult::Sat(model(&[("a", 112), ("b", 109), ("d", 105), ("e", 100)]))
    );
}

#[test]
fn disjunction_model_comes_from_the_only_feasible_branch() {
    let f = Formula::And(vec![
        Formula::Or(vec![
            Formula::And(vec![
                Formula::ge(var("x"), c(5)),
                Formula::le(var("x"), c(4)),
            ]),
            Formula::eq(var("x"), c(-9)),
        ]),
        Formula::eq(var("y"), lin(&[("x", 2)], 1)),
    ]);
    assert_eq!(
        crate::check_sat(&f),
        SatResult::Sat(model(&[("x", -9), ("y", -17)]))
    );
}
