use crate::prove::single_var;
use std::collections::{BTreeSet, HashMap};
use word_smt::{Formula, LinExpr};

pub const PAYLOAD: &str = "!p";

pub fn payload_var(value: &LinExpr) -> Option<LinExpr> {
    single_var(value).map(|v| LinExpr::var(format!("{}{}", v, PAYLOAD)))
}

fn var_equality(f: &Formula) -> Option<(&str, &str)> {
    let Formula::And(parts) = f else { return None };
    let [Formula::Le(a), Formula::Le(b)] = parts.as_slice() else {
        return None;
    };
    if a.constant != 0 || b.constant != 0 || a.coeffs.len() != 2 || b.coeffs.len() != 2 {
        return None;
    }
    let mut it = a.coeffs.iter();
    let ((x, cx), (y, cy)) = (it.next()?, it.next()?);
    if (*cx).abs() != 1 || *cx + *cy != 0 {
        return None;
    }
    if b.coeffs.get(x) != Some(&-*cx) || b.coeffs.get(y) != Some(&-*cy) {
        return None;
    }
    Some((x, y))
}

fn scan<'f>(
    f: &'f Formula,
    mentioned: &mut BTreeSet<&'f str>,
    edges: &mut HashMap<&'f str, Vec<&'f str>>,
) {
    if let Some((x, y)) = var_equality(f) {
        edges.entry(x).or_default().push(y);
        edges.entry(y).or_default().push(x);
    }
    match f {
        Formula::Le(e) => {
            mentioned.extend(e.coeffs.keys().filter_map(|k| k.strip_suffix(PAYLOAD)));
        }
        Formula::And(fs) | Formula::Or(fs) => {
            for g in fs {
                scan(g, mentioned, edges);
            }
        }
        Formula::Not(g) => scan(g, mentioned, edges),
        _ => {}
    }
}

fn link(f: &Formula, carriers: &BTreeSet<&str>) -> Formula {
    if let Some((x, y)) = var_equality(f) {
        if carriers.contains(x) {
            let payloads = Formula::eq(
                LinExpr::var(format!("{}{}", x, PAYLOAD)),
                LinExpr::var(format!("{}{}", y, PAYLOAD)),
            );
            return Formula::And(vec![f.clone(), payloads]);
        }
    }
    match f {
        Formula::And(fs) => Formula::And(fs.iter().map(|g| link(g, carriers)).collect()),
        Formula::Or(fs) => Formula::Or(fs.iter().map(|g| link(g, carriers)).collect()),
        Formula::Not(g) => Formula::negation(link(g, carriers)),
        other => other.clone(),
    }
}

pub fn link_payload_equalities(conds: &[Formula], goal: &Formula) -> Option<Vec<Formula>> {
    let mut mentioned = BTreeSet::new();
    let mut edges = HashMap::new();
    for f in conds.iter().chain(std::iter::once(goal)) {
        scan(f, &mut mentioned, &mut edges);
    }
    if mentioned.is_empty() {
        return None;
    }
    let mut stack: Vec<&str> = mentioned.iter().copied().collect();
    while let Some(v) = stack.pop() {
        for next in edges.get(v).into_iter().flatten() {
            if mentioned.insert(next) {
                stack.push(next);
            }
        }
    }
    Some(conds.iter().map(|f| link(f, &mentioned)).collect())
}
