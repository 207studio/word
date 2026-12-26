use std::collections::BTreeSet;

use crate::fuzz::{self, Family, Query, Rng};
use crate::tests_support::*;
use crate::{Formula, SatResult};

fn printed(queries: &[Query]) -> Vec<String> {
    queries.iter().map(|q| format!("{q:?}")).collect()
}

#[test]
fn rng_is_splitmix64() {
    let mut rng = Rng::new(0);
    assert_eq!(rng.next_u64(), 0xE220_A839_7B1D_CDAF);
    assert_eq!(rng.next_u64(), 0x6E78_9E6A_A1B9_65F4);
}

#[test]
fn rng_ranges_are_inclusive_and_cover_extremes() {
    let mut rng = Rng::new(3);
    let seen: BTreeSet<i128> = (0..200).map(|_| rng.range_i128(-2, 2)).collect();
    assert_eq!(seen.into_iter().collect::<Vec<_>>(), [-2, -1, 0, 1, 2]);
    assert_eq!(rng.range_i128(7, 7), 7);
    let full: Vec<i128> = (0..64)
        .map(|_| rng.range_i128(i128::MIN, i128::MAX))
        .collect();
    assert!(full.iter().any(|&v| v < i128::from(i64::MIN)));
    assert!(full.iter().any(|&v| v > i128::from(i64::MAX)));
    let picked: BTreeSet<u8> = (0..200).map(|_| *rng.pick(&[4, 9])).collect();
    assert_eq!(picked.into_iter().collect::<Vec<_>>(), [4, 9]);
}

#[test]
fn shorter_runs_are_prefixes_of_longer_runs() {
    let short = printed(&fuzz::generate(2026, 200));
    let long = printed(&fuzz::generate(2026, 1000));
    assert_eq!(short.len(), 200);
    assert_eq!(short, long[..200]);
    assert_eq!(short, printed(&fuzz::generate(2026, 200)));
}

#[test]
fn different_seeds_generate_different_queries() {
    let a = printed(&fuzz::generate(1, 160));
    let b = printed(&fuzz::generate(2, 160));
    let differing = a.iter().zip(&b).filter(|(x, y)| x != y).count();
    assert!(differing >= 140, "{differing}");
}

#[test]
fn typed_right_shifts_cover_both_verdicts_with_the_high_bit_set() {
    let rows: Vec<_> = (0..200)
        .map(|i| fuzz::theory::json_line(2026, i, i))
        .collect();
    for width in [8, 16, 32, 64] {
        let high = 1i128 << (width - 1);
        let hex = |n: i128| format!("#x{:0digits$x}", n & (2 * high - 1), digits = width / 4);
        for (prefix, op) in [("i", "bvashr"), ("u", "bvlshr")] {
            let ty = format!("{prefix}{width}");
            let start = format!("fn f(x: {ty}) -> {ty} req x == ");
            let mut verdicts = BTreeSet::new();
            for row in &rows {
                let Some((_, body)) = row.split_once(&start) else {
                    continue;
                };
                let (input, body) = body.split_once(" ens ret == ").unwrap();
                let (expected, body) = body.split_once(" { ret x >> ").unwrap();
                let x: i128 = input
                    .split(" + ")
                    .map(|v| v.parse::<i64>().unwrap() as i128)
                    .sum();
                let expected: i128 = expected.parse().unwrap();
                let k: i128 = body.split_once(" }").unwrap().0.parse().unwrap();
                assert!((1..width as i128).contains(&k));
                if prefix == "i" {
                    assert!((-high..0).contains(&x));
                    assert!((-high..high).contains(&expected));
                } else {
                    assert!((high..2 * high).contains(&x));
                    assert!((0..2 * high).contains(&expected));
                }
                assert!(row.contains(&format!("(declare-const v.x (_ BitVec {width}))")));
                assert!(row.contains(&format!(
                    "(assert (and (= v.x {}) (not (= ({op} v.x {}) {}))))",
                    hex(x),
                    hex(k),
                    hex(expected)
                )));
                verdicts.insert(expected == x >> k);
            }
            assert_eq!(verdicts, BTreeSet::from([false, true]), "{ty}");
        }
    }
}

#[test]
fn every_family_appears_in_any_sixteen_consecutive_ids() {
    let queries = fuzz::generate(9, 100);
    let all: BTreeSet<&str> = Family::ALL.iter().map(|f| f.name()).collect();
    for window in queries.windows(16) {
        let present: BTreeSet<&str> = window.iter().map(|q| q.family.name()).collect();
        assert_eq!(present, all, "from id {}", window[0].id);
    }
    assert!(queries.iter().enumerate().all(|(i, q)| q.id == i as u64));
}

#[test]
fn family_streams_are_subsequences_of_the_mixed_stream() {
    let mixed = fuzz::generate(4, 80);
    for &family in Family::ALL {
        let expected: Vec<Query> = mixed
            .iter()
            .filter(|q| q.family == family)
            .cloned()
            .collect();
        assert_eq!(
            printed(&fuzz::generate_family(4, family, 10)),
            printed(&expected)
        );
    }
}

#[test]
fn family_names_round_trip() {
    let names: Vec<&str> = Family::ALL.iter().map(|f| f.name()).collect();
    assert_eq!(
        names,
        [
            "lin_conj",
            "bool_mix",
            "small_box",
            "cg_gap",
            "branch_bound",
            "fm_chain",
            "boundary",
            "implication"
        ]
    );
    for &f in Family::ALL {
        assert_eq!(Family::from_name(f.name()), Some(f));
    }
    assert_eq!(Family::from_name("lin-conj"), None);
}

#[test]
fn only_implication_queries_carry_a_goal() {
    for q in fuzz::generate(15, 160) {
        assert_eq!(q.goal.is_some(), q.family == Family::Implication);
        let expected = if q.goal.is_some() {
            "implication"
        } else {
            "check_sat"
        };
        assert_eq!(q.kind(), expected);
        let Formula::And(parts) = q.formula() else {
            panic!("formula is a conjunction");
        };
        assert_eq!(
            parts.len(),
            q.assumptions.len() + usize::from(q.goal.is_some())
        );
    }
}

#[test]
fn small_box_queries_bound_every_variable_themselves() {
    for q in fuzz::generate_family(23, Family::SmallBox, 100) {
        let f = q.formula();
        let width = f.vars().len();
        assert!((2..=3).contains(&width), "id={}", q.id);
        for point in box_points(&f, -7, 7) {
            if point.values().any(|v| v.abs() > 5) {
                assert_eq!(f.eval(&point), Some(false), "id={} {point:?}", q.id);
            }
        }
    }
}

#[test]
fn run_maps_implication_outcomes_onto_sat_results() {
    let query = |goal| Query {
        id: 0,
        family: Family::Implication,
        assumptions: vec![Formula::eq(var("x"), c(3))],
        goal: Some(goal),
    };
    assert_eq!(
        fuzz::run(&query(Formula::ge(var("x"), c(3)))),
        SatResult::Unsat
    );
    assert_eq!(
        fuzz::run(&query(Formula::ge(var("x"), c(4)))),
        SatResult::Sat(model(&[("x", 3)]))
    );
    assert_eq!(
        fuzz::run(&query(Formula::Unknown("nl".to_string()))),
        SatResult::Unknown("nl".to_string())
    );
}

fn check(id: u64, family: Family, assumptions: Vec<Formula>) -> Query {
    Query {
        id,
        family,
        assumptions,
        goal: None,
    }
}

fn line(q: &Query) -> String {
    fuzz::json_line(q, &fuzz::run(q))
}

#[test]
fn json_line_for_sat_fills_unconstrained_variables_with_zero() {
    let q = check(
        17,
        Family::LinConj,
        vec![
            Formula::eq(var("y"), c(-4)),
            Formula::Le(lin(&[("free", 0)], 0)),
        ],
    );
    assert_eq!(
        line(&q),
        r#"{"id":17,"family":"lin_conj","kind":"check_sat","vars":["free","y"],"smtlib2":"(set-logic QF_LIA)\n(declare-const v.free Int)\n(declare-const v.y Int)\n(assert (and (and (<= (+ (* 1 v.y) 4) 0) (<= (+ (* (- 1) v.y) (- 4)) 0)) (<= (* 0 v.free) 0)))\n(check-sat)\n","result":"sat","model":{"free":0,"y":-4},"reason":null}"#
    );
}

#[test]
fn json_line_for_unsat_implication_has_no_model_or_reason() {
    let q = Query {
        id: 7,
        family: Family::Implication,
        assumptions: vec![Formula::le(var("x"), c(0))],
        goal: Some(Formula::le(var("x"), c(1))),
    };
    assert_eq!(
        line(&q),
        r#"{"id":7,"family":"implication","kind":"implication","vars":["x"],"smtlib2":"(set-logic QF_LIA)\n(declare-const v.x Int)\n(assert (and (<= (* 1 v.x) 0) (not (<= (+ (* 1 v.x) (- 1)) 0))))\n(check-sat)\n","result":"unsat","model":null,"reason":null}"#
    );
}

#[test]
fn json_line_for_unknown_formula_has_null_script_and_a_reason() {
    let q = check(
        2,
        Family::Boundary,
        vec![Formula::Unknown("bad \"x\"".to_string())],
    );
    assert_eq!(
        line(&q),
        r#"{"id":2,"family":"boundary","kind":"check_sat","vars":[],"smtlib2":null,"result":"unknown","model":null,"reason":"bad \"x\""}"#
    );
}

#[test]
fn json_line_escapes_hostile_variable_names() {
    let name = "q\"\\\n\u{1}é";
    let q = check(3, Family::CgGap, vec![Formula::eq(var(name), c(1))]);
    assert_eq!(
        line(&q),
        "{\"id\":3,\"family\":\"cg_gap\",\"kind\":\"check_sat\",\"vars\":[\"q\\\"\\\\\\n\\u0001é\"],\
         \"smtlib2\":\"(set-logic QF_LIA)\\n(declare-const |v.q\\\"%5C;%A;%1;é| Int)\\n\
         (assert (and (<= (+ (* 1 |v.q\\\"%5C;%A;%1;é|) (- 1)) 0) (<= (+ (* (- 1) |v.q\\\"%5C;%A;%1;é|) 1) 0)))\\n(check-sat)\\n\",\
         \"result\":\"sat\",\"model\":{\"q\\\"\\\\\\n\\u0001é\":1},\"reason\":null}"
    );
}

#[test]
fn json_line_prints_models_beyond_sixty_four_bits_exactly() {
    let q = check(
        4,
        Family::Boundary,
        vec![Formula::eq(var("big"), c(-(1 << 100)))],
    );
    assert!(line(&q).ends_with(
        r#""result":"sat","model":{"big":-1267650600228229401496703205376},"reason":null}"#
    ));
}
