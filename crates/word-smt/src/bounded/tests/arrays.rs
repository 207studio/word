use super::*;

#[test]
fn equal_multisets_match_repeated_symbolic_values() {
    let mut t = Theory::default();
    let [x, y, z, w] = ["x", "y", "z", "w"].map(LinExpr::var);
    let a = t.vector(vec![x.clone(), y.clone(), x.clone()]);
    let b = t.vector(vec![z.clone(), z.clone(), w.clone()]);
    let len = LinExpr::constant(3);
    let same = Formula::eq(t.multiset(&a, len.clone()), t.multiset(&b, len));
    let facts = [same, Formula::ne(x.clone(), y.clone())];
    let matches = Formula::And(vec![Formula::eq(x.clone(), z), Formula::eq(y, w.clone())]);
    assert_eq!(t.prove(&facts, &matches, Default::default()), Ok(()));
    assert!(matches!(
        t.prove(&facts, &Formula::eq(x, w), Default::default()),
        Err(ProveErr::Counterexample(_))
    ));
}

#[test]
fn matching_multisets_do_not_imply_pointwise_equality() {
    let mut t = Theory::default();
    let n = LinExpr::var("n");
    let same = Formula::eq(t.multiset("a", n.clone()), t.multiset("b", n.clone()));
    let i = t.binder();
    let x = LinExpr::var(&i);
    let body = Formula::eq(t.select("a", x.clone()), t.select("b", x));
    let goal = t.quantify(true, i, interval(n), body);
    let result = t.prove(&[same], &goal, Default::default());
    assert!(
        matches!(result, Err(ProveErr::Counterexample(_))),
        "{result:?}"
    );
}

#[test]
fn quantified_counterexample_respects_equal_multisets() {
    let mut t = Theory::default();
    let n = LinExpr::var("n");
    let same = Formula::eq(t.multiset("a", n.clone()), t.multiset("b", n.clone()));
    let i = t.binder();
    let cell = t.select("a", LinExpr::var(&i));
    let goal = t.quantify(true, i, interval(n), Formula::Le(cell));
    let result = t.prove(std::slice::from_ref(&same), &goal, Default::default());
    let Err(ProveErr::Counterexample(model)) = result else {
        panic!("{result:?}");
    };
    for (formula, expected) in [(&same, true), (&goal, false)] {
        assert_eq!(
            t.evaluate_model(formula, &model, &HashMap::new(), &mut 1000, None),
            Some(expected)
        );
    }
}

fn all(t: &mut Theory, array: &str, expected: i128) -> Formula {
    let i = t.binder();
    let body = Formula::eq(
        t.select(array, LinExpr::var(&i)),
        LinExpr::constant(expected),
    );
    t.quantify(
        true,
        i,
        Range {
            lower: LinExpr::constant(0),
            upper: LinExpr::var("n"),
            inclusive: true,
        },
        body,
    )
}

#[test]
fn conditional_stores_and_constant_arrays() {
    let mut t = Theory::default();
    let c = LinExpr::constant;
    let init = t.repeat(c(2));
    let k = LinExpr::var("k");
    let updated = t.store(&init, k.clone(), c(3));
    let guard = Formula::Le(LinExpr::var("g"));
    let joined = t.ite(guard.clone(), &updated, &init);
    let old = all(&mut t, &joined, 2);
    let new = Formula::eq(t.select(&joined, k), c(3));
    assert_eq!(
        t.prove(
            &[Formula::negation(guard.clone())],
            &old,
            Default::default()
        ),
        Ok(())
    );
    assert_eq!(t.prove(&[guard], &new, Default::default()), Ok(()));
    for goal in [old, new] {
        assert!(t.prove(&[], &goal, Default::default()).is_err());
    }
}

#[test]
fn sparse_store_chains_do_not_require_index_expansion() {
    let mut t = Theory::default();
    let c = LinExpr::constant;
    let i = LinExpr::var("i");
    let mut updated = t.repeat(c(3));
    for k in 1..2048 {
        updated = t.store(&updated, i.checked_add(&c(k)).unwrap(), c(5));
    }
    let read = t.select(&updated, i);
    let goal = Formula::eq(read, c(3));
    assert_eq!(t.prove(&[], &goal, Default::default()), Ok(()));
    assert!(t
        .prove(&[], &Formula::negation(goal), Default::default())
        .is_err());
}

#[test]
fn symbolic_vector_cell_is_selected_by_the_actual_index() {
    let mut t = Theory::default();
    let c = LinExpr::constant;
    let cells = t.vector((0..1024).map(c).collect());
    let k = LinExpr::var("k");
    let read = t.select(&cells, k.clone());
    let fact = Formula::eq(k, c(700));
    let goal = Formula::eq(read, c(700));
    assert_eq!(t.prove(&[fact], &goal, Default::default()), Ok(()));
    assert!(t.prove(&[], &goal, Default::default()).is_err());
}

#[test]
fn ordered_intervals_move_across_symbolic_updates() {
    fn except(t: &mut Theory, a: &str, hole: LinExpr) -> Formula {
        let i = t.binder();
        let x = LinExpr::var(&i);
        let y = x.checked_add(&LinExpr::constant(1)).unwrap();
        let body = Formula::Or(vec![
            Formula::eq(y.clone(), hole),
            Formula::le(t.select(a, x), t.select(a, y)),
        ]);
        t.quantify(true, i, super::interval(LinExpr::var("n")), body)
    }
    let c = LinExpr::constant;
    let mut t = Theory::default();
    let j = LinExpr::var("j");
    let n = LinExpr::var("n");
    let prev = j.checked_sub(&c(1)).unwrap();
    let next = j.checked_add(&c(1)).unwrap();
    let left = t.select("a", prev.clone());
    let right = t.select("a", j.clone());
    let facts = [
        Formula::gt(j.clone(), c(0)),
        Formula::le(j.clone(), n.clone()),
        except(&mut t, "a", j.clone()),
        Formula::gt(left.clone(), right.clone()),
        Formula::Or(vec![
            Formula::eq(j.clone(), n),
            Formula::le(left.clone(), t.select("a", next)),
        ]),
    ];
    let moved = t.store("a", j, left);
    let swapped = t.store(&moved, prev.clone(), right);
    let goal = except(&mut t, &swapped, prev);
    assert_eq!(t.prove(&facts, &goal, Default::default()), Ok(()));
    assert!(t.prove(&facts[..4], &goal, Default::default()).is_err());
}

#[test]
fn nested_prefix_order_extends_from_a_suffix_minimum() {
    fn prefix(t: &mut Theory, a: &str, end: LinExpr) -> Formula {
        let j = t.binder();
        let k = t.binder();
        let x = LinExpr::var(&j);
        let y = LinExpr::var(&k);
        let cmp = Formula::le(t.select(a, x.clone()), t.select(a, y));
        let inner = t.quantify(
            true,
            k,
            Range {
                lower: x,
                ..super::interval(LinExpr::var("n"))
            },
            cmp,
        );
        t.quantify(true, j, super::interval(end), inner)
    }
    let c = LinExpr::constant;
    let mut t = Theory::default();
    let i = LinExpr::var("i");
    let m = LinExpr::var("m");
    let n = LinExpr::var("n");
    let k = t.binder();
    let left = t.select("a", i.clone());
    let right = t.select("a", m.clone());
    let cmp = Formula::le(right.clone(), t.select("a", LinExpr::var(&k)));
    let facts = [
        Formula::ge(i.clone(), c(0)),
        Formula::ge(m.clone(), i.clone()),
        Formula::lt(m.clone(), n.clone()),
        prefix(&mut t, "a", i.clone()),
        t.quantify(
            true,
            k,
            Range {
                lower: i.clone(),
                ..super::interval(n)
            },
            cmp,
        ),
    ];
    let tmp = t.store("a", i.clone(), right);
    let swapped = t.store(&tmp, m, left);
    let goal = prefix(&mut t, &swapped, i.checked_add(&c(1)).unwrap());
    assert_eq!(t.prove(&facts, &goal, Default::default()), Ok(()));
    assert!(t.prove(&facts[..4], &goal, Default::default()).is_err());
}

#[test]
fn difference_cases_agree_with_finite_integer_models() {
    let x = LinExpr::var("x");
    let y = LinExpr::var("y");
    let c = LinExpr::constant;
    let offset = |v: &LinExpr, k| v.checked_add(&c(k)).unwrap();
    for a in -3..=3 {
        for b in -3..=3 {
            let query = Formula::And(vec![
                super::interval(c(4)).contains(x.clone()),
                super::interval(c(4)).contains(y.clone()),
                Formula::le(x.clone(), offset(&y, a)),
                Formula::Or(vec![
                    Formula::lt(y.clone(), offset(&x, b)),
                    Formula::And(vec![
                        Formula::eq(x.clone(), c(b)),
                        Formula::ge(y.clone(), c(a)),
                    ]),
                ]),
            ]);
            let feasible =
                (0..4).any(|i| (0..4).any(|j| i <= j + a && (j < i + b || (i == b && j >= a))));
            match solve_ground(&query, Default::default()) {
                SatResult::Unsat => assert!(!feasible, "{query:?}"),
                SatResult::Sat(model) => {
                    assert!(feasible);
                    assert_eq!(query.eval(&model), Some(true));
                }
                SatResult::Unknown(reason) => panic!("{reason}: {query:?}"),
            }
        }
    }
}

#[test]
fn equal_choices_share_reads_without_merging_unrelated_guards() {
    let mut t = Theory::default();
    let guard = Formula::Le(LinExpr::var("guard"));
    let yes = t.ite(guard.clone(), "a", "b");
    assert_eq!(yes, t.ite(guard.clone(), "a", "b"));
    assert_ne!(yes, t.ite(guard.clone(), "b", "a"));
    assert_ne!(yes, t.ite(Formula::negation(guard), "a", "b"));
    let unknown = Formula::Not(Box::new(Formula::Unknown("missing".into())));
    assert_ne!(t.ite(unknown.clone(), "a", "b"), t.ite(unknown, "a", "b"));
}

#[test]
fn repeated_guards_propagate_through_conditional_equalities() {
    let c = LinExpr::constant;
    let x = LinExpr::var("x");
    let y = LinExpr::var("y");
    let mut facts = vec![Formula::eq(y.clone(), c(3))];
    for i in 0..12 {
        let v = LinExpr::var(format!("v{i}"));
        facts.push(Formula::Or(vec![
            Formula::And(vec![
                Formula::le(x.clone(), y.clone()),
                Formula::eq(v.clone(), c(i + 1)),
            ]),
            Formula::And(vec![
                Formula::gt(x.clone(), y.clone()),
                Formula::eq(v, c(-i - 1)),
            ]),
        ]));
    }
    let last = LinExpr::var("v11");
    facts.push(Formula::lt(last.clone(), c(0)));
    let query = Formula::And(facts.clone());
    let config = SolverConfig {
        dpll_budget: 2,
        ..Default::default()
    };
    let SatResult::Sat(model) = solve_ground(&query, config) else {
        panic!("missing model")
    };
    assert_eq!(query.eval(&model), Some(true));
    assert!(model["x"] > 3);
    facts.push(Formula::gt(LinExpr::var("v0"), last));
    facts.push(Formula::ge(LinExpr::var("v0"), c(0)));
    assert!(matches!(
        solve_ground(&Formula::And(facts), config),
        SatResult::Unsat
    ));
}

#[test]
fn repeated_swaps_and_overwrites_evaluate_with_duplicate_values() {
    let mut t = Theory::default();
    let c = LinExpr::constant;
    let a = t.vector(vec![c(2), c(2), c(3)]);
    let mut b = a.clone();
    for _ in 0..41 {
        let x = t.select(&b, c(0));
        let y = t.select(&b, c(2));
        b = t.store(&b, c(0), y);
        b = t.store(&b, c(2), x);
    }
    let original = t.multiset(&a, c(3));
    let swapped = Formula::eq(original.clone(), t.multiset(&b, c(3)));
    b = t.store(&b, c(2), c(3));
    let overwritten = Formula::eq(original, t.multiset(&b, c(3)));
    assert_eq!(t.evaluate(&swapped, &mut 10_000, |_| None), Some(true));
    assert_eq!(t.evaluate(&overwritten, &mut 10_000, |_| None), Some(false));
}

#[test]
fn linear_reads_follow_stores_with_bounded_work() {
    let mut t = Theory::default();
    let c = LinExpr::constant;
    let mut a = t.vector(vec![c(0), c(1)]);
    for _ in 0..128 {
        let x = t.select(&a, c(0));
        let y = t.select(&a, c(1));
        a = t.store(&a, c(0), x.checked_add(&y).unwrap());
    }
    let value = t.select(&a, c(0));
    let goal = Formula::eq(value.clone(), c(128));
    assert_eq!(t.evaluate(&goal, &mut 10, |_| None), None);
    assert_eq!(t.evaluate(&goal, &mut 50_000, |_| None), Some(true));
    let wrong = Formula::eq(value, c(127));
    assert_eq!(t.evaluate(&wrong, &mut 50_000, |_| None), Some(false));
}
