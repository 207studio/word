use crate::fuzz::Rng;
use crate::tests_support::*;
use crate::{
    check_sat, prove_implication, Formula, LinExpr, LinIneq, ProveErr, SatResult, Solver,
    SolverConfig,
};

fn normalized(terms: &[(&str, i128)], constant: i128) -> LinExpr {
    LinIneq {
        expr: lin(terms, constant),
    }
    .checked_normalize()
    .expect("normalizes")
    .expr
}

fn value(m: &Model, name: &str) -> i128 {
    m.get(name).copied().unwrap_or(0)
}

fn assert_verified_sat(f: &Formula) -> Model {
    match check_sat(f) {
        SatResult::Sat(m) => {
            assert_eq!(f.eval(&m), Some(true), "unverified model {m:?} for {f:?}");
            m
        }
        other => panic!("expected Sat, got {other:?} for {f:?}"),
    }
}

#[test]
fn normalize_rounds_positive_constant_up() {
    assert_eq!(normalized(&[("x", 2)], 1), lin(&[("x", 1)], 1));
    assert_eq!(normalized(&[("x", 3)], 7), lin(&[("x", 1)], 3));
}

#[test]
fn normalize_keeps_negative_coefficient_sign() {
    assert_eq!(normalized(&[("x", -2)], 1), lin(&[("x", -1)], 1));
    assert_eq!(
        normalized(&[("x", -4), ("y", -4)], -5),
        lin(&[("x", -1), ("y", -1)], -1)
    );
}

#[test]
fn normalize_rounds_negative_constant_toward_zero() {
    assert_eq!(
        normalized(&[("x", 6), ("y", 4)], -3),
        lin(&[("x", 3), ("y", 2)], -1)
    );
    assert_eq!(normalized(&[("x", 3)], -7), lin(&[("x", 1)], -2));
    assert_eq!(normalized(&[("x", 5)], -10), lin(&[("x", 1)], -2));
}

#[test]
fn normalize_refuses_unrepresentable_coefficient_magnitude() {
    let ineq = LinIneq {
        expr: lin(&[("x", i128::MIN)], 0),
    };
    assert_eq!(ineq.checked_normalize(), None);
}

type Terms = &'static [(&'static str, i128)];

#[test]
fn gcd_gap_equalities_are_unsat_and_their_twins_are_sat() {
    let cases: [(Terms, i128, i128); 3] = [
        (&[("x", 2)], 1, 2),
        (&[("x", 3), ("y", 6)], 2, 3),
        (&[("x", 4), ("y", -6)], 3, 2),
    ];
    for (terms, gap, feasible) in cases {
        let infeasible = Formula::eq(lin(terms, 0), c(gap));
        assert_eq!(
            check_sat(&infeasible),
            SatResult::Unsat,
            "{terms:?} == {gap}"
        );
        assert_verified_sat(&Formula::eq(lin(terms, 0), c(feasible)));
    }
}

#[test]
fn interval_between_consecutive_multiples_is_unsat() {
    let gap = Formula::And(vec![
        Formula::ge(lin(&[("x", 3)], 0), c(1)),
        Formula::le(lin(&[("x", 3)], 0), c(2)),
    ]);
    assert_eq!(check_sat(&gap), SatResult::Unsat);
    let hit = Formula::And(vec![
        Formula::ge(lin(&[("x", 3)], 0), c(-4)),
        Formula::le(lin(&[("x", 3)], 0), c(-2)),
    ]);
    assert_eq!(check_sat(&hit), SatResult::Sat(model(&[("x", -1)])));
}

#[test]
fn even_difference_cannot_be_three_but_can_be_two() {
    let strip = lin(&[("x", 2), ("y", -2)], 0);
    let odd = Formula::And(vec![
        Formula::ge(strip.clone(), c(3)),
        Formula::le(strip.clone(), c(3)),
    ]);
    assert_eq!(check_sat(&odd), SatResult::Unsat);
    let even = Formula::And(vec![
        Formula::ge(strip.clone(), c(2)),
        Formula::le(strip, c(2)),
    ]);
    let m = assert_verified_sat(&even);
    assert_eq!(value(&m, "x") - value(&m, "y"), 1);
}

fn omega_polytope(lower: i128) -> Formula {
    Formula::And(vec![
        Formula::ge(lin(&[("x", 11), ("y", 13)], 0), c(lower)),
        Formula::le(lin(&[("x", 11), ("y", 13)], 0), c(45)),
        Formula::ge(lin(&[("x", 7), ("y", -9)], 0), c(-10)),
        Formula::le(lin(&[("x", 7), ("y", -9)], 0), c(4)),
    ])
}

#[test]
fn thin_omega_polytope_without_integer_points_is_unsat() {
    let f = omega_polytope(27);
    assert_eq!(first_satisfying(&f, -20, 20), None);
    assert_eq!(check_sat(&f), SatResult::Unsat);
}

#[test]
fn widened_omega_polytope_yields_its_integer_point() {
    let f = omega_polytope(24);
    assert_eq!(
        box_points(&f, -20, 20)
            .into_iter()
            .filter(|p| f.eval(p) == Some(true))
            .collect::<Vec<_>>(),
        [model(&[("x", 1), ("y", 1)])]
    );
    assert_eq!(check_sat(&f), SatResult::Sat(model(&[("x", 1), ("y", 1)])));
}

#[test]
fn exhausted_branch_and_bound_depth_is_unknown_never_unsat() {
    let shallow = Solver::with_config(SolverConfig {
        max_bb_depth: 0,
        ..SolverConfig::default()
    });
    assert_eq!(
        shallow.check_sat(&omega_polytope(27)),
        SatResult::Unknown("integer branch-and-bound depth exceeded".to_string())
    );
}

fn starved_configs() -> Vec<SolverConfig> {
    let mut out = Vec::new();
    for limit in [0, 1] {
        let base = SolverConfig::default();
        out.extend([
            SolverConfig {
                dpll_budget: limit,
                ..base
            },
            SolverConfig {
                max_dpll_depth: limit,
                ..base
            },
            SolverConfig {
                fm_work_budget: limit,
                ..base
            },
            SolverConfig {
                max_fm_ineqs: limit,
                ..base
            },
            SolverConfig {
                max_bb_depth: limit,
                ..base
            },
            SolverConfig {
                coi_dead_branch_limit: limit,
                ..base
            },
        ]);
    }
    out
}

fn split_heavy(lower: i128) -> Formula {
    Formula::And(vec![
        Formula::Or(vec![
            omega_polytope(lower),
            Formula::eq(lin(&[("x", 2)], 0), c(1)),
        ]),
        Formula::Or(vec![
            Formula::le(var("y"), c(100)),
            Formula::ge(var("y"), c(200)),
        ]),
    ])
}

#[test]
fn starving_any_budget_never_turns_unsat_into_sat() {
    let f = split_heavy(27);
    assert_eq!(check_sat(&f), SatResult::Unsat);
    let mut unknown = 0;
    for config in starved_configs() {
        match Solver::with_config(config).check_sat(&f) {
            SatResult::Unsat => {}
            SatResult::Unknown(_) => unknown += 1,
            SatResult::Sat(m) => panic!("{config:?} produced Sat {m:?}"),
        }
    }
    assert!(unknown >= 5, "only {unknown} budgets were binding");
}

#[test]
fn starving_any_budget_never_turns_sat_into_unsat() {
    let f = split_heavy(24);
    assert_verified_sat(&f);
    let mut unknown = 0;
    for config in starved_configs() {
        match Solver::with_config(config).check_sat(&f) {
            SatResult::Sat(m) => assert_eq!(f.eval(&m), Some(true), "{config:?}"),
            SatResult::Unknown(_) => unknown += 1,
            SatResult::Unsat => panic!("{config:?} produced a false Unsat"),
        }
    }
    assert!(unknown >= 5, "only {unknown} budgets were binding");
}

#[test]
fn starving_any_budget_never_invents_or_drops_a_proof() {
    let assumptions = [Formula::ge(var("x"), c(5)), Formula::ge(var("z"), c(0))];
    let valid = Formula::ge(var("x"), c(0));
    let invalid = Formula::ge(var("x"), c(10));
    for config in starved_configs() {
        let solver = Solver::with_config(config);
        let held = solver.prove_implication(&assumptions, &valid);
        assert!(
            matches!(held, Ok(()) | Err(ProveErr::Unknown(_))),
            "{config:?}: {held:?}"
        );
        match solver.prove_implication(&assumptions, &invalid) {
            Ok(()) => panic!("{config:?} proved a false goal"),
            Err(ProveErr::Counterexample(m)) => assert_eq!(invalid.eval(&m), Some(false)),
            Err(ProveErr::Unknown(_)) => {}
        }
    }
}

#[test]
fn point_interval_at_i64_max_has_the_exact_model() {
    let max = i128::from(i64::MAX);
    let f = Formula::And(vec![
        Formula::ge(var("x"), c(max)),
        Formula::le(var("x"), c(max)),
    ]);
    assert_eq!(check_sat(&f), SatResult::Sat(model(&[("x", max)])));
}

#[test]
fn strict_neighbours_above_i64_max_leave_exactly_one_value() {
    let max = i128::from(i64::MAX);
    let f = Formula::And(vec![
        Formula::gt(var("x"), c(max)),
        Formula::lt(var("x"), c(max + 2)),
    ]);
    assert_eq!(check_sat(&f), SatResult::Sat(model(&[("x", max + 1)])));
    let empty = Formula::And(vec![
        Formula::gt(var("x"), c(max)),
        Formula::lt(var("x"), c(max + 1)),
    ]);
    assert_eq!(check_sat(&empty), SatResult::Unsat);
}

#[test]
fn doubling_cannot_reach_an_odd_i64_bound_but_reaches_its_predecessor() {
    let max = i128::from(i64::MAX);
    let odd = Formula::eq(lin(&[("x", 2)], 0), c(max));
    assert_eq!(check_sat(&odd), SatResult::Unsat);
    let even = Formula::eq(lin(&[("x", 2)], 0), c(max - 1));
    assert_eq!(check_sat(&even), SatResult::Sat(model(&[("x", max / 2)])));
}

#[test]
fn i64_min_products_beyond_i64_are_exact() {
    let min = i128::from(i64::MIN);
    let f = Formula::And(vec![
        Formula::eq(var("x"), c(min)),
        Formula::eq(var("y"), lin(&[("x", min)], 0)),
    ]);
    assert_eq!(
        check_sat(&f),
        SatResult::Sat(model(&[("x", min), ("y", min * min)]))
    );
    assert_eq!(min * min, 1_i128 << 126);
}

#[test]
fn i128_max_point_and_i128_min_constant_are_satisfiable() {
    let top = Formula::And(vec![
        Formula::Le(lin(&[("x", -1)], i128::MAX)),
        Formula::Le(lin(&[("x", 1)], -i128::MAX)),
    ]);
    assert_eq!(check_sat(&top), SatResult::Sat(model(&[("x", i128::MAX)])));
    let loose = Formula::Le(lin(&[("x", 1)], i128::MIN));
    assert_verified_sat(&loose);
}

#[test]
fn disjoint_integer_bounds_precede_overflowing_projection_and_substitution() {
    let high = Formula::Le(lin(&[("x", -1)], i128::MAX));
    let low = Formula::Le(lin(&[("x", 1)], 5));
    assert_eq!(check_sat(&Formula::And(vec![high, low])), SatResult::Unsat);
    let factor = 1_i128 << 64;
    let chain = Formula::And(vec![
        Formula::eq(lin(&[("x", factor)], 0), var("y")),
        Formula::eq(lin(&[("y", factor)], 0), var("z")),
        Formula::Le(lin(&[("x", -3)], 8)),
        Formula::Le(lin(&[("x", 2)], -5)),
    ]);
    assert_eq!(check_sat(&chain), SatResult::Unsat);
}

#[test]
fn checked_zero_witness_survives_overflowing_intermediate_coefficients() {
    let factor = 1_i128 << 64;
    for limit in [0, 3] {
        let f = Formula::And(vec![
            Formula::eq(lin(&[("x", factor)], 0), var("y")),
            Formula::eq(lin(&[("y", factor)], 0), var("z")),
            Formula::ge(var("x"), c(0)),
            Formula::le(var("x"), c(limit)),
        ]);
        assert_eq!(
            assert_verified_sat(&f),
            model(&[("x", 0), ("y", 0), ("z", 0)])
        );
    }
}

#[test]
fn huge_coefficient_model_is_verified_or_unknown() {
    let k = i128::MAX;
    let f = Formula::ge(lin(&[("x", k), ("y", k)], 0), c(1));
    match check_sat(&f) {
        SatResult::Sat(m) => assert_eq!(f.eval(&m), Some(true), "{m:?}"),
        SatResult::Unknown(_) => {}
        SatResult::Unsat => panic!("x = 1, y = 0 satisfies the formula"),
    }
    assert_eq!(f.eval(&model(&[("x", 1), ("y", 0)])), Some(true));
}

#[test]
fn regression_uncheckable_model_is_reported_as_unknown() {
    let k = i128::MAX - 1;
    let f = Formula::And(vec![
        Formula::Le(lin(&[("x", -k), ("y", -k)], 1)),
        Formula::le(var("x"), c(3)),
        Formula::le(var("y"), c(-2)),
    ]);
    assert_eq!(
        check_sat(&f),
        SatResult::Unknown("i128 overflow verifying satisfying model".to_string())
    );
    assert_eq!(
        prove_implication(std::slice::from_ref(&f), &Formula::False),
        Err(ProveErr::Unknown(
            "i128 overflow verifying satisfying model".to_string()
        ))
    );
}

#[test]
fn planted_witnesses_at_large_magnitude_are_never_refuted() {
    let names = ["a", "b", "d"];
    let mut rng = Rng::new(0x5EED);
    let mut decided = 0;
    for round in 0..1500 {
        let spread = *rng.pick(&[20, 1 << 30, 1 << 62]);
        let scale = *rng.pick(&[3, 1 << 20, 1 << 62]);
        let witness: Model = names
            .iter()
            .map(|n| ((*n).to_string(), rng.range_i128(-spread, spread)))
            .collect();
        let mut parts = Vec::new();
        for _ in 0..4 {
            let mut e = LinExpr::constant(0);
            for name in names {
                let coeff = *rng.pick(&[-1, 0, 1, scale, -scale, 7]);
                if coeff != 0 {
                    e.coeffs.insert(name.to_string(), coeff);
                }
            }
            if let Some(value) = e.checked_eval(&witness).and_then(i128::checked_neg) {
                e.constant = value;
                parts.push(if rng.range_i128(0, 1) == 0 {
                    Formula::eq(e, c(0))
                } else {
                    Formula::Le(e)
                });
            }
        }
        let f = Formula::And(parts);
        if f.eval(&witness) != Some(true) {
            continue;
        }
        match check_sat(&f) {
            SatResult::Unsat => panic!("round {round}: {witness:?} satisfies {f:?}"),
            SatResult::Sat(m) => {
                assert_eq!(f.eval(&m), Some(true), "round {round}");
                decided += 1;
            }
            SatResult::Unknown(_) => {}
        }
    }
    assert!(decided >= 750, "only {decided} planted queries decided");
}

fn strict_chain(length: usize) -> Formula {
    Formula::And(
        (0..length)
            .map(|i| Formula::lt(var(&format!("x{i:05}")), var(&format!("x{:05}", i + 1))))
            .collect(),
    )
}

#[test]
fn regression_deep_elimination_chain_does_not_overflow_the_stack() {
    let f = strict_chain(800);
    let m = assert_verified_sat(&f);
    assert!(value(&m, "x00800") - value(&m, "x00000") >= 800);
}

#[test]
fn retained_constraint_cap_turns_oversized_elimination_into_unknown() {
    let small = Solver::with_config(SolverConfig {
        fm_work_budget: 64,
        ..SolverConfig::default()
    });
    assert_eq!(
        small.check_sat(&strict_chain(400)),
        SatResult::Unknown("Fourier-Motzkin retained constraint cap exceeded".to_string())
    );
}
