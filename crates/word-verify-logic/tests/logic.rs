use word_ast::ast::{BinOp, Type};
use word_smt::{Formula, LinExpr, ProveErr, SolverConfig};
use word_verify_logic::bits::{bit_bounds, shr_bounds};
use word_verify_logic::confirm::{Model, Term, Terms};
use word_verify_logic::facts::Facts;
use word_verify_logic::integer::product_range;
use word_verify_logic::payload::payload_var;
use word_verify_logic::{prove, replay, Candidate, Definitions, WitnessClass};

#[test]
fn replay_recomputes_derived_values_and_rejects_overflow() {
    let mut terms = Terms::default();
    terms.define("x", Term::Input);
    terms.define(
        "t",
        Term::Binary {
            op: BinOp::Mul,
            lhs: LinExpr::var("x"),
            rhs: LinExpr::constant(2),
            ty: Type::U8,
        },
    );
    let model = Model::from([("x".into(), 127), ("t".into(), 0)]);
    let candidate = Candidate {
        terms: &terms,
        params: &[],
        model: &model,
        facts: &Facts::default(),
        ranges: &[(LinExpr::var("x"), 0, 255)],
        guards: &[Formula::gt(LinExpr::var("x"), LinExpr::constant(0))],
        goal: &Formula::le(LinExpr::var("t"), LinExpr::constant(253)),
    };
    assert_eq!(
        replay(candidate),
        WitnessClass::Real(Model::from([("x".into(), 127), ("t".into(), 254)]))
    );
    let overflow = Model::from([("x".into(), 128), ("t".into(), 255)]);
    assert_eq!(
        replay(Candidate {
            model: &overflow,
            ..candidate
        }),
        WitnessClass::Unconfirmed
    );
    assert_eq!(
        replay(Candidate {
            guards: &[Formula::False],
            ..candidate
        }),
        WitnessClass::Unconfirmed
    );
}

#[test]
fn replay_distinguishes_contract_dependence_from_missing_assumptions() {
    let mut terms = Terms::default();
    terms.define("result", Term::Contract);
    let model = Model::from([("result".into(), 3)]);
    let facts = Facts::default();
    let goal = Formula::eq(LinExpr::var("result"), LinExpr::constant(4));
    let classify = |terms: &Terms| {
        replay(Candidate {
            terms,
            params: &[],
            model: &model,
            facts: &facts,
            ranges: &[],
            guards: &[],
            goal: &goal,
        })
    };
    assert_eq!(classify(&terms), WitnessClass::Contract(model.clone()));
    terms.lose_assumption();
    assert_eq!(classify(&terms), WitnessClass::Unconfirmed);
}

#[test]
fn signed_masks_and_large_shifts_keep_only_justified_bounds() {
    let t = LinExpr::var("t");
    let x = LinExpr::var("x");
    let mask = LinExpr::constant(255);
    let signed = (Some(&x), false);
    let positive = (Some(&mask), true);
    let bounds = bit_bounds(BinOp::BitAnd, &t, signed, positive).unwrap();
    assert!(word_smt::prove_implication(&bounds, &Formula::le(t.clone(), mask.clone())).is_ok());
    assert!(matches!(
        word_smt::prove_implication(&bounds, &Formula::le(t.clone(), x.clone())),
        Err(ProveErr::Counterexample(_))
    ));
    assert!(bit_bounds(BinOp::BitOr, &t, signed, positive).is_none());
    let top = LinExpr::constant(i128::from(u64::MAX));
    let exact = Formula::eq(t.clone(), LinExpr::constant(1));
    assert!(word_smt::prove_implication(&shr_bounds(&t, &top, Some(63)), &exact).is_ok());
    assert!(matches!(
        word_smt::prove_implication(&shr_bounds(&t, &top, Some(64)), &exact),
        Err(ProveErr::Counterexample(_))
    ));
}

#[test]
fn product_range_checks_every_corner() {
    assert_eq!(product_range((-3, 7), (-5, 2)), Some((-35, 15)));
    assert_eq!(product_range((i128::MIN, 0), (-1, 0)), None);
}

#[test]
fn sliced_proofs_follow_definitions_and_payloads_and_preserve_unknown() {
    let mut facts = Facts::default();
    let x = LinExpr::var("x");
    let y = LinExpr::var("y");
    let z = LinExpr::var("z");
    facts.push(Formula::eq(x.clone(), y.clone()));
    facts.push(Formula::eq(LinExpr::var("other"), LinExpr::constant(1)));
    let defs = Definitions::from([("z".into(), Formula::eq(y, z.clone()))]);
    let config = SolverConfig {
        coi_dead_branch_limit: 0,
        ..Default::default()
    };
    let goal = Formula::eq(payload_var(&x).unwrap(), payload_var(&z).unwrap());
    assert!(prove(&facts, &defs, &goal, &config).is_ok());
    assert!(matches!(
        prove(&facts, &Definitions::new(), &goal, &config),
        Err(ProveErr::Unknown(_))
    ));
}
