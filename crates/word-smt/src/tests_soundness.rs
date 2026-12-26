use crate::fuzz::{self, Family, Query, Rng};
use crate::smtlib2;
use crate::tests_support::*;
use crate::{Formula, LinExpr, SatResult};

const PER_SEED_FUZZ: usize = 480;
const PER_SEED_SMALL_BOX: usize = 250;
const PER_SEED_DEDICATED: usize = 90;

#[derive(Default, Debug)]
struct Tally {
    formulas: usize,
    sat: usize,
    unsat: usize,
    unknown: usize,
}

impl Tally {
    fn record(&mut self, q: &Query, result: &SatResult) {
        if !(2..=3).contains(&q.formula().vars().len()) {
            return;
        }
        self.formulas += 1;
        match result {
            SatResult::Sat(_) => self.sat += 1,
            SatResult::Unsat => self.unsat += 1,
            SatResult::Unknown(_) => self.unknown += 1,
        }
    }
}

fn assert_sound(seed: u64, q: &Query) -> SatResult {
    let formula = q.formula();
    let result = fuzz::run(q);
    let context = || {
        format!(
            "seed={seed} id={} family={}\n{}",
            q.id,
            q.family.name(),
            smtlib2::check_sat_script(&formula).unwrap_or_else(|| format!("{formula:?}"))
        )
    };
    match &result {
        SatResult::Unsat => {
            if let Some(point) = first_satisfying(&formula, -5, 5) {
                panic!("FALSE UNSAT: {point:?} satisfies\n{}", context());
            }
        }
        SatResult::Sat(m) => {
            for a in &q.assumptions {
                assert_eq!(a.eval(m), Some(true), "bad model {m:?}\n{}", context());
            }
            if let Some(goal) = &q.goal {
                assert_eq!(
                    goal.eval(m),
                    Some(false),
                    "bad counterexample {m:?}\n{}",
                    context()
                );
            }
            assert_eq!(
                formula.eval(m),
                Some(true),
                "bad model {m:?}\n{}",
                context()
            );
        }
        SatResult::Unknown(_) => {}
    }
    result
}

fn atom(rng: &mut Rng, names: &[&str]) -> Formula {
    let mut e = LinExpr::constant(rng.range_i128(-15, 15));
    for name in names {
        let coeff = *rng.pick(&[-9, -5, -3, -2, -1, -1, 0, 0, 1, 1, 2, 3, 4, 6, 7]);
        if coeff != 0 {
            e.coeffs.insert((*name).to_string(), coeff);
        }
    }
    match rng.range_i128(0, 5) {
        0 => Formula::eq(e, c(0)),
        1 => Formula::ne(e, c(0)),
        _ => Formula::Le(e),
    }
}

fn dedicated(seed: u64, index: u64) -> Query {
    let mut rng = Rng::new(seed ^ index.wrapping_mul(0x2545_F491_4F6C_DD1D));
    let names: &[&str] = if rng.range_i128(0, 1) == 0 {
        &["a", "b"]
    } else {
        &["a", "b", "d"]
    };
    let mut goal = None;
    let assumptions = match index % 3 {
        0 => (0..rng.range_i128(2, 6))
            .map(|_| atom(&mut rng, names))
            .collect(),
        1 => {
            let offset = rng.range_i128(-4, 4);
            let mut out = vec![Formula::eq(var(names[0]), lin(&[(names[1], 1)], offset))];
            if names.len() == 3 {
                let scale = *rng.pick(&[-3, -2, -1, 1, 2, 3]);
                out.push(Formula::eq(
                    lin(&[(names[1], scale), (names[2], -1)], 0),
                    c(rng.range_i128(-5, 5)),
                ));
            }
            out.push(atom(&mut rng, names));
            out.push(atom(&mut rng, names));
            out
        }
        _ => {
            let premises = vec![
                Formula::Or(vec![atom(&mut rng, names), atom(&mut rng, names)]),
                Formula::negation(Formula::And(vec![
                    atom(&mut rng, names),
                    atom(&mut rng, &names[..1]),
                ])),
                atom(&mut rng, &["b"]),
            ];
            goal = Some(Formula::Or(vec![
                atom(&mut rng, names),
                atom(&mut rng, names),
            ]));
            premises
        }
    };
    Query {
        id: index,
        family: if goal.is_some() {
            Family::Implication
        } else {
            Family::LinConj
        },
        assumptions,
        goal,
    }
}

fn run_seed(seed: u64) {
    let mut tally = Tally::default();
    for q in fuzz::generate(seed, PER_SEED_FUZZ) {
        if q.family != Family::SmallBox && q.formula().vars().len() <= 3 {
            tally.record(&q, &assert_sound(seed, &q));
        }
    }
    for index in 0..PER_SEED_DEDICATED as u64 {
        let q = dedicated(seed, index);
        tally.record(&q, &assert_sound(seed, &q));
    }

    let mut boxed = Tally::default();
    for q in fuzz::generate_family(seed, Family::SmallBox, PER_SEED_SMALL_BOX) {
        let result = assert_sound(seed, &q);
        if first_satisfying(&q.formula(), -5, 5).is_none() {
            assert!(
                !matches!(result, SatResult::Sat(_)),
                "seed={seed} id={} Sat on an empty box",
                q.id
            );
        }
        boxed.record(&q, &result);
    }

    assert!(
        tally.formulas + boxed.formulas >= 600,
        "{tally:?} {boxed:?}"
    );
    assert!(tally.sat >= 100 && tally.unsat >= 100, "vacuous: {tally:?}");
    assert!(tally.unknown * 20 <= tally.formulas, "undecided: {tally:?}");
    assert_eq!(boxed.formulas, PER_SEED_SMALL_BOX);
    assert!(
        boxed.unknown * 20 <= boxed.formulas,
        "completeness floor: {boxed:?}"
    );
    assert!(boxed.sat >= 50 && boxed.unsat >= 50, "vacuous: {boxed:?}");
}

#[test]
fn brute_force_agrees_on_every_verdict_seed_1() {
    run_seed(1);
}

#[test]
fn brute_force_agrees_on_every_verdict_seed_2026() {
    run_seed(2026);
}

#[test]
fn brute_force_agrees_on_every_verdict_seed_high_bits() {
    run_seed(0xDEAD_BEEF_F00D_CAFE);
}

#[test]
fn boundary_queries_are_never_unsat_when_an_edge_witness_exists() {
    let mut witnessed = 0;
    for q in fuzz::generate_family(7, Family::Boundary, 600) {
        let formula = q.formula();
        let width = formula.vars().len();
        let mut candidates: Vec<i128> = (-3..=3).collect();
        collect_constants(&formula, &mut candidates);
        candidates.sort_unstable();
        candidates.dedup();
        if width > 2 {
            candidates.retain(|v| v.unsigned_abs() <= 3);
        }
        let mut points = vec![Model::new()];
        for name in formula.vars() {
            points = points
                .iter()
                .flat_map(|p| {
                    candidates.iter().map(|&v| {
                        let mut next = p.clone();
                        next.insert(name.clone(), v);
                        next
                    })
                })
                .collect();
        }
        if let Some(witness) = points.iter().find(|p| formula.eval(p) == Some(true)) {
            witnessed += 1;
            assert_ne!(
                fuzz::run(&q),
                SatResult::Unsat,
                "FALSE UNSAT id={}: {witness:?} satisfies {formula:?}",
                q.id
            );
        }
    }
    assert!(
        witnessed >= 200,
        "only {witnessed} witnessed boundary queries"
    );
}

fn collect_constants(f: &Formula, out: &mut Vec<i128>) {
    match f {
        Formula::Le(e) => {
            for base in [e.constant, e.constant.saturating_neg()] {
                out.extend([base.saturating_sub(1), base, base.saturating_add(1)]);
                out.push(base / 2);
            }
        }
        Formula::And(fs) | Formula::Or(fs) => {
            for sub in fs {
                collect_constants(sub, out);
            }
        }
        Formula::Not(inner) => collect_constants(inner, out),
        Formula::True | Formula::False | Formula::Unknown(_) => {}
    }
}
