use crate::facts::{Cone, Facts};
use crate::float::{settle_ordered, without_float_constraints, FLOAT_ATOM};
use crate::payload::link_payload_equalities;
use std::collections::{BTreeMap, BTreeSet};
use word_ast::ast::BinOp;
use word_smt::{Formula, LinExpr, ProveErr, Solver, SolverConfig};

pub type Definitions = BTreeMap<String, Formula>;

pub fn single_var(value: &LinExpr) -> Option<&str> {
    match (
        value.constant,
        value.coeffs.len(),
        value.coeffs.iter().next(),
    ) {
        (0, 1, Some((name, 1))) => Some(name),
        _ => None,
    }
}

pub fn comparison(op: BinOp, a: LinExpr, b: LinExpr) -> Option<Formula> {
    match op {
        BinOp::Eq => Some(Formula::eq(a, b)),
        BinOp::Ne => Some(Formula::ne(a, b)),
        BinOp::Lt => Some(Formula::lt(a, b)),
        BinOp::Le => Some(Formula::le(a, b)),
        BinOp::Gt => Some(Formula::gt(a, b)),
        BinOp::Ge => Some(Formula::ge(a, b)),
        _ => None,
    }
}

pub fn formula_size(f: &Formula) -> usize {
    let mut stack = vec![f];
    let mut n = 0usize;
    while let Some(cur) = stack.pop() {
        n += 1;
        if n > 128 {
            return n;
        }
        match cur {
            Formula::And(xs) | Formula::Or(xs) => stack.extend(xs.iter()),
            Formula::Not(x) => stack.push(x),
            _ => {}
        }
    }
    n
}

pub fn bool_equality(
    op: BinOp,
    a: (Formula, Formula),
    b: (Formula, Formula),
) -> (Formula, Formula) {
    let is_true = |(y, n): &(Formula, Formula)| matches!((y, n), (Formula::True, Formula::False));
    let is_false = |(y, n): &(Formula, Formula)| matches!((y, n), (Formula::False, Formula::True));
    if is_true(&b) {
        return if op == BinOp::Eq { a } else { (a.1, a.0) };
    }
    if is_false(&b) {
        return if op == BinOp::Eq { (a.1, a.0) } else { a };
    }
    if is_true(&a) {
        return if op == BinOp::Eq { b } else { (b.1, b.0) };
    }
    if is_false(&a) {
        return if op == BinOp::Eq { (b.1, b.0) } else { b };
    }
    let same = Formula::Or(vec![
        Formula::And(vec![a.0.clone(), b.0.clone()]),
        Formula::And(vec![a.1.clone(), b.1.clone()]),
    ]);
    let differ = Formula::Or(vec![
        Formula::And(vec![a.0, b.1]),
        Formula::And(vec![a.1, b.0]),
    ]);
    if op == BinOp::Eq {
        (same, differ)
    } else {
        (differ, same)
    }
}

pub fn formula_vars<'f>(f: &'f Formula, out: &mut Vec<&'f str>) {
    match f {
        Formula::Le(e) => out.extend(e.coeffs.keys().map(String::as_str)),
        Formula::And(fs) | Formula::Or(fs) => fs.iter().for_each(|g| formula_vars(g, out)),
        Formula::Not(g) => formula_vars(g, out),
        Formula::True | Formula::False | Formula::Unknown(_) => {}
    }
}

pub fn same_formula(a: &Formula, b: &Formula) -> bool {
    match (a, b) {
        (Formula::True, Formula::True) | (Formula::False, Formula::False) => true,
        (Formula::Le(x), Formula::Le(y)) => x == y,
        (Formula::And(x), Formula::And(y)) | (Formula::Or(x), Formula::Or(y)) => {
            x.len() == y.len() && x.iter().zip(y).all(|(x, y)| same_formula(x, y))
        }
        (Formula::Not(x), Formula::Not(y)) => same_formula(x, y),
        _ => false,
    }
}

pub fn same_meaning(a: &(Formula, Formula), b: &(Formula, Formula)) -> bool {
    same_formula(&a.0, &b.0) && same_formula(&a.1, &b.1)
}

pub fn referenced_definitions(
    conds: &Facts,
    definitions: &Definitions,
    goal: &Formula,
) -> Vec<Formula> {
    let mut out = Vec::new();
    if definitions.is_empty() {
        return out;
    }
    let mut pending = Vec::new();
    conds
        .iter()
        .chain(std::iter::once(goal))
        .for_each(|f| formula_vars(f, &mut pending));
    let mut seen = BTreeSet::new();
    while let Some(var) = pending.pop() {
        if let Some(def) = definitions.get(var) {
            if seen.insert(var) {
                formula_vars(def, &mut pending);
                out.push(def.clone());
            }
        }
    }
    out
}

pub fn prove(
    conds: &Facts,
    definitions: &Definitions,
    goal: &Formula,
    config: &SolverConfig,
) -> Result<(), ProveErr> {
    let solver = Solver::with_config(*config);
    let Cone { facts, omitted } = if conds.len() > config.coi_dead_branch_limit {
        conds.cone(goal, definitions)
    } else {
        let mut facts = conds.to_vec();
        facts.extend(referenced_definitions(conds, definitions, goal));
        Cone {
            facts,
            omitted: false,
        }
    };
    let linked = link_payload_equalities(&facts, goal);
    let facts = linked.as_deref().unwrap_or(&facts);
    let settled = settle_ordered(facts, goal);
    let facts = settled.as_deref().unwrap_or(facts);
    if without_float_constraints(facts, goal)
        .is_some_and(|weaker| solver.prove_implication(&weaker, goal).is_ok())
    {
        return Ok(());
    }
    match solver.prove_implication(facts, goal) {
        Err(ProveErr::Counterexample(_)) if omitted => Err(ProveErr::Unknown(
            "COI discarded assumptions exceed dead-branch limit".to_string(),
        )),
        outcome => outcome,
    }
}

pub fn mentions_float_atom(conds: &Facts, definitions: &Definitions, goal: &Formula) -> bool {
    std::iter::once(goal.clone())
        .chain(referenced_definitions(conds, definitions, goal))
        .any(|f| format!("{:?}", f).contains(FLOAT_ATOM))
}

pub fn bounded(
    conds: &Facts,
    definitions: &Definitions,
    goal: &Formula,
    config: SolverConfig,
    theory: &word_smt::bounded::Theory,
) -> Option<Result<(), ProveErr>> {
    let mut facts = conds.to_vec();
    facts.extend(referenced_definitions(conds, definitions, goal));
    if !facts
        .iter()
        .chain(std::iter::once(goal))
        .any(|f| f.vars().iter().any(|name| name.starts_with("$smt_")))
    {
        return None;
    }
    let linked = link_payload_equalities(&facts, goal);
    let terms = conds.terms.borrow();
    Some(
        theory.prove_with(linked.as_deref().unwrap_or(&facts), goal, config, |name| {
            terms.binding(name)
        }),
    )
}
