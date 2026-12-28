use word_smt::{Formula, LinExpr};
use word_verify_logic::{facts::Facts, interval::extract_lin_bounds};

fn bounds(expr: &LinExpr, conditions: impl IntoIterator<Item = Formula>) -> Option<(i128, i128)> {
    let mut facts = Facts::default();
    facts.extend(conditions);
    extract_lin_bounds(&facts, expr)
}

#[test]
fn nested_branches_merge_only_bounds_shared_by_live_arms() {
    let x = LinExpr::var("x");
    let at = |n| Formula::eq(x.clone(), LinExpr::constant(n));
    let range = Formula::And(vec![
        Formula::ge(x.clone(), LinExpr::constant(0)),
        Formula::le(x.clone(), LinExpr::constant(20)),
    ]);
    let nested = Formula::Or(vec![at(-1), at(3), at(7)]);
    let choice = |other| Formula::Or(vec![nested.clone(), other]);
    assert_eq!(bounds(&x, [range.clone(), choice(at(9))]), Some((3, 9)));
    let upper = Formula::le(x.clone(), LinExpr::constant(5));
    assert_eq!(bounds(&x, [range, choice(upper.clone())]), Some((0, 7)));
    assert_eq!(bounds(&x, [choice(upper)]), None);
}

#[test]
fn direct_bounds_are_inherited_but_stay_local_to_each_branch() {
    let sum = LinExpr::var("a").checked_add(&LinExpr::var("b")).unwrap();
    let z = LinExpr::var("z");
    let total = sum.checked_add(&z).unwrap();
    let lower = |n| Formula::ge(sum.clone(), LinExpr::constant(n));
    let upper = Formula::le(total, LinExpr::constant(11));
    let choice = Formula::Or(vec![
        Formula::And(vec![lower(8), upper.clone()]),
        Formula::Or(vec![
            Formula::And(vec![lower(2), upper.clone()]),
            Formula::False,
        ]),
    ]);
    let zero = Formula::ge(z.clone(), LinExpr::constant(0));
    assert_eq!(
        bounds(&z, [zero.clone(), lower(4), choice.clone()]),
        Some((0, 7))
    );
    assert_eq!(bounds(&z, [zero.clone(), choice]), Some((0, 9)));
    let local = Formula::Or(vec![lower(4), lower(7)]);
    assert_eq!(bounds(&z, [zero, local, upper]), None);
    let ceiling = Formula::le(sum.clone(), LinExpr::constant(6));
    assert_eq!(bounds(&sum, [lower(4), ceiling]), Some((4, 6)));
}

#[test]
fn disjunction_depth_limits_and_empty_choices_are_preserved() {
    let x = LinExpr::var("x");
    let mut condition = Formula::eq(x.clone(), LinExpr::constant(3));
    for _ in 0..8 {
        condition = Formula::Or(vec![condition]);
    }
    assert_eq!(bounds(&x, [condition.clone()]), Some((3, 3)));
    assert_eq!(bounds(&x, [Formula::Or(vec![condition.clone()])]), None);
    assert_eq!(bounds(&x, [condition, Formula::Or(vec![])]), None);
}

#[test]
fn signed_rounding_and_checked_negation_preserve_unknown_bounds() {
    let x = LinExpr::var("x");
    let twice = x.checked_scale(2).unwrap();
    let lower = Formula::ge(twice.clone(), LinExpr::constant(-5));
    let upper = Formula::negation(Formula::ge(twice, LinExpr::constant(6)));
    assert_eq!(bounds(&x, [lower.clone(), upper]), Some((-2, 2)));
    let overflow = Formula::Le(LinExpr {
        coeffs: x.coeffs.clone(),
        constant: i128::MIN,
    });
    assert_eq!(bounds(&x, [lower, overflow]), None);
    let extreme = x.checked_scale(i128::MIN).unwrap();
    assert_eq!(bounds(&extreme, [Formula::Le(extreme.clone())]), None);
}

#[test]
fn first_bounds_do_not_schedule_an_extra_propagation_pass() {
    let x = LinExpr::var("x");
    let y = LinExpr::var("y");
    let lower = Formula::ge(x.clone(), LinExpr::constant(0));
    let relation = Formula::le(x.clone(), y.clone());
    let upper = Formula::le(y, LinExpr::constant(5));
    assert_eq!(
        bounds(&x, [lower.clone(), relation.clone(), upper.clone()]),
        None
    );
    assert_eq!(bounds(&x, [lower, upper, relation]), Some((0, 5)));
}
