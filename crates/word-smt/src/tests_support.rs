use std::collections::BTreeMap;

use crate::{Formula, LinExpr};

pub type Model = BTreeMap<String, i128>;

pub fn var(name: &str) -> LinExpr {
    LinExpr::var(name)
}

pub fn c(value: i128) -> LinExpr {
    LinExpr::constant(value)
}

pub fn lin(terms: &[(&str, i128)], constant: i128) -> LinExpr {
    LinExpr {
        coeffs: terms.iter().map(|&(n, k)| (n.to_string(), k)).collect(),
        constant,
    }
}

pub fn model(entries: &[(&str, i128)]) -> Model {
    entries.iter().map(|&(n, v)| (n.to_string(), v)).collect()
}

pub fn box_points(formula: &Formula, lo: i128, hi: i128) -> Vec<Model> {
    let mut points = vec![Model::new()];
    for name in formula.vars() {
        points = points
            .iter()
            .flat_map(|p| {
                (lo..=hi).map(|v| {
                    let mut next = p.clone();
                    next.insert(name.clone(), v);
                    next
                })
            })
            .collect();
    }
    points
}

pub fn first_satisfying(formula: &Formula, lo: i128, hi: i128) -> Option<Model> {
    box_points(formula, lo, hi)
        .into_iter()
        .find(|p| formula.eval(p) == Some(true))
}
