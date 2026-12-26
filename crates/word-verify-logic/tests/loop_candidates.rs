use std::collections::BTreeMap;
use word_smt::LinExpr;
use word_verify_logic::affine::Affine;
use word_verify_logic::confirm::{Term, TermTable, Terms};

#[test]
fn canonical_affine_terms_cancel_and_encode_as_a_stride_rank() {
    let i = Affine::var("i");
    let n = Affine::var("n");
    let limit = n.checked_add(&Affine::constant(1)).unwrap();
    let rank = limit.checked_sub(&i).unwrap();
    assert_eq!(rank.terms(), &BTreeMap::from([("i", -1), ("n", 1)]));
    assert_eq!(rank.constant_term(), 1);
    assert_eq!(rank.checked_add(&i), Some(limit));
    assert_eq!(rank.checked_mul(0), Some(Affine::constant(0)));
    assert_eq!(
        rank.checked_add(&rank.checked_neg().unwrap()),
        Some(Affine::constant(0))
    );
    let encoded = rank.checked_encode(|p| Some(LinExpr::var(*p))).unwrap();
    assert_eq!(
        encoded.checked_eval(&BTreeMap::from([("i".into(), 8), ("n".into(), 7)])),
        Some(0)
    );
    assert_eq!(
        rank.checked_encode(|_| Some(LinExpr::var("same"))),
        Some(LinExpr::constant(1))
    );
    assert_eq!(rank.checked_encode(|_| None), None);
}

#[test]
fn checked_operations_reject_overflow_in_constants_coefficients_and_substitutions() {
    let x = Affine::var(0);
    for unit in [Affine::constant(1), x.clone()] {
        let max = unit.checked_mul(i128::MAX).unwrap();
        let min = unit.checked_mul(i128::MIN).unwrap();
        assert_eq!(max.checked_add(&unit), None);
        assert_eq!(min.checked_sub(&unit), None);
        assert_eq!(max.checked_mul(2), None);
        assert_eq!(min.checked_neg(), None);
        assert_eq!(min.checked_sub(&min), Some(Affine::constant(0)));
    }
    let scaled = x.checked_mul(i128::MAX).unwrap();
    assert_eq!(scaled.checked_encode(|_| Some(LinExpr::constant(2))), None);
    let sum = scaled.checked_add(&Affine::var(1)).unwrap();
    assert_eq!(sum.checked_encode(|_| Some(LinExpr::var("shared"))), None);
    assert_eq!(sum.checked_encode(|_| Some(LinExpr::constant(1))), None);
}

#[test]
fn isolated_terms_preserve_entry_aliases_across_failed_trials() {
    let entry = TermTable::default();
    let input = LinExpr::var("input");
    entry.borrow_mut().define("x", Term::Linear(input.clone()));
    let trial = Terms::isolated(&entry);
    assert_eq!(trial.borrow().alias_of("x"), Some(input.clone()));
    trial.borrow_mut().forget("x");
    trial
        .borrow_mut()
        .define("temporary", Term::Linear(LinExpr::constant(0)));
    let replay = Terms::isolated(&entry);
    assert_eq!(replay.borrow().alias_of("x"), Some(input));
    assert_eq!(replay.borrow().alias_of("temporary"), None);
}
