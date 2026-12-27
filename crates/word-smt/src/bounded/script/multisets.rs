use super::*;
use crate::bounded::{cell_name, Input};
use crate::{ProveErr, SolverConfig};
use std::io::Write;
use std::process::{Command, Stdio};

fn solve(query: &SmtQuery, expected: &str) {
    let Some(z3) = std::env::var_os("Z3") else {
        return;
    };
    let mut child = Command::new(z3)
        .args(["-in", "-smt2", "-T:10"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(query.script.as_bytes())
        .unwrap();
    let output = child.wait_with_output().unwrap();
    let actual = String::from_utf8(output.stdout).unwrap();
    assert!(output.status.success(), "{actual}");
    assert_eq!(actual.trim(), expected, "{}", query.script);
}

fn permutation(t: &mut Theory, a: &str, b: &str, len: LinExpr) -> Formula {
    Formula::eq(t.multiset(a, len.clone()), t.multiset(b, len))
}

fn example() -> (Theory, Formula, Formula) {
    let mut t = Theory::default();
    let [a, b, c] = [[-2, 5, -2], [5, -2, -2], [5, -2, 5]]
        .map(|xs| t.vector(xs.into_iter().map(LinExpr::constant).collect()));
    let same = permutation(&mut t, &a, &b, LinExpr::constant(3));
    let different = permutation(&mut t, &a, &c, LinExpr::constant(3));
    (t, same, different)
}

#[test]
fn replay_counts_repeated_values() {
    let (t, same, different) = example();
    for (goal, expected) in [(same, true), (different, false)] {
        assert_eq!(t.evaluate(&goal, &mut 1000, |_| panic!()), Some(expected));
    }
}

#[test]
fn forward_counts_repeated_values() {
    let (t, same, different) = example();
    for (goal, expected) in [
        (same, "unsat"),
        (different.clone(), "sat"),
        (Formula::negation(different), "unsat"),
    ] {
        let query = t.implication_query(&[], &goal, |_| None).unwrap();
        solve(&query, expected);
        assert!(query.inputs.is_empty());
    }
}

#[test]
fn independent_arrays_and_conditional_stores() {
    let mut t = Theory::default();
    let c = LinExpr::constant;
    let n = LinExpr::var("n");
    let guard = Formula::Le(LinExpr::var("g"));
    let updated = t.store("b", c(1), c(-2));
    let joined = t.ite(guard.clone(), &updated, "b");
    let goal = permutation(&mut t, "a", &joined, n.clone());
    let mut facts = vec![Formula::eq(n, c(3))];
    for (array, values) in [("a", [-2, 5, -2]), ("b", [5, 5, -2])] {
        for (i, value) in values.into_iter().enumerate() {
            facts.push(Formula::eq(t.select(array, c(i as i128)), c(value)));
        }
    }
    for enabled in [true, false] {
        let mut assumptions = facts.clone();
        assumptions.push(if enabled {
            guard.clone()
        } else {
            Formula::negation(guard.clone())
        });
        let query = t.implication_query(&assumptions, &goal, |_| None).unwrap();
        assert_eq!(query.inputs.len(), 4, "{}", query.script);
        solve(&query, if enabled { "unsat" } else { "sat" });
        let actual = t.evaluate(&goal, &mut 1000, |input| match input {
            Input::Scalar("n") => Some(3),
            Input::Scalar("g") => Some(i128::from(!enabled)),
            Input::Cell("a", i) => Some([-2, 5, -2][i as usize]),
            Input::Cell("b", i) => Some([5, 5, -2][i as usize]),
            _ => panic!(),
        });
        assert_eq!(actual, Some(enabled));
        let result = t.prove(&assumptions, &goal, SolverConfig::default());
        if enabled {
            assert_eq!(result, Ok(()));
        } else {
            let Err(ProveErr::Counterexample(model)) = result else {
                panic!("{result:?}");
            };
            assert_eq!(model[&cell_name("b", 1)], 5);
            assert!(goal.vars().iter().all(|n| !model.contains_key(n)));
        }
    }
}

#[test]
fn native_permutations_require_extensional_counts() {
    let (t, same, different) = example();
    let prove = |goal: &Formula| t.prove(&[], goal, SolverConfig::default());
    let Err(ProveErr::Counterexample(model)) = prove(&different) else {
        panic!("expected a replayed counterexample");
    };
    assert!(model.is_empty(), "{model:?}");
    assert_eq!(prove(&same), Ok(()));
    assert_eq!(prove(&Formula::negation(different)), Ok(()));
}

#[test]
fn prefix_lengths_remain_symbolic() {
    let mut t = Theory::default();
    let c = LinExpr::constant;
    let a = t.vector(vec![c(4), c(5)]);
    let b = t.vector(vec![c(4), c(4)]);
    let n = LinExpr::var("n");
    let goal = permutation(&mut t, &a, &b, n.clone());
    let one = Formula::eq(n.clone(), c(1));
    let either = Formula::Or(vec![one.clone(), Formula::eq(n, c(2))]);
    for (fact, expected) in [(one, "unsat"), (either, "sat")] {
        let facts = [fact];
        solve(
            &t.implication_query(&facts, &goal, |_| None).unwrap(),
            expected,
        );
        let result = t.prove(&facts, &goal, SolverConfig::default());
        if expected == "unsat" {
            assert_eq!(result, Ok(()));
        } else {
            assert!(
                matches!(result, Err(ProveErr::Counterexample(ref m)) if m.get("n") == Some(&2)),
                "{result:?}"
            );
        }
    }
}

#[test]
fn quantified_prefixes_keep_each_bound_length() {
    let mut t = Theory::default();
    let c = LinExpr::constant;
    let a = t.vector(vec![c(4), c(5)]);
    let b = t.vector(vec![c(4), c(4)]);
    for (end, expected) in [(1, "unsat"), (2, "sat")] {
        let i = t.binder();
        let body = permutation(&mut t, &a, &b, LinExpr::var(&i));
        let goal = t.quantify(
            true,
            i,
            crate::bounded::Range {
                lower: c(0),
                upper: c(end),
                inclusive: true,
            },
            body,
        );
        let query = t.implication_query(&[], &goal, |_| None).unwrap();
        assert!(query.inputs.is_empty());
        solve(&query, expected);
    }
}

#[test]
fn resolved_elements_cannot_supply_independent_values() {
    let mut t = Theory::default();
    let c = LinExpr::constant;
    let square = t.scalar();
    let x = LinExpr::var("x");
    let a = t.vector(vec![LinExpr::var(&square)]);
    let b = t.vector(vec![c(4)]);
    let goal = permutation(&mut t, &a, &b, c(1));
    let binding = |n: &str| (n == square).then_some(Binding::Binary(Arithmetic::Product, &x, &x));
    let facts = [Formula::eq(x.clone(), c(2))];
    solve(
        &t.implication_query(&facts, &goal, binding).unwrap(),
        "unsat",
    );
    let result = t.prove_with(&facts, &goal, SolverConfig::default(), binding);
    assert!(
        !matches!(result, Err(ProveErr::Counterexample(_))),
        "{result:?}"
    );
}

#[test]
fn standalone_count_comparisons_agree_with_replay() {
    let (t, _, different) = example();
    let Formula::Or(parts) = Formula::negation(different).to_nnf() else {
        panic!();
    };
    for atom in parts {
        let expected = t.evaluate(&atom, &mut 1000, |_| panic!()).unwrap();
        let query = t.implication_query(&[], &atom, |_| None).unwrap();
        solve(&query, if expected { "unsat" } else { "sat" });
    }
}
