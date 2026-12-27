use crate::{Formula, LinExpr, SatResult, SolverConfig};
use std::collections::{BTreeMap, HashMap};

fn substitute(f: &mut Formula, substitutions: &[(String, LinExpr)]) -> Option<()> {
    match f {
        Formula::Le(e) => {
            for (name, value) in substitutions {
                if e.coeffs.contains_key(name) {
                    *e = crate::checked_substitute_var(e, name, value)?;
                }
            }
            if let Some(n) = e.as_const() {
                *f = if n <= 0 {
                    Formula::True
                } else {
                    Formula::False
                };
            }
        }
        Formula::Or(fs) | Formula::And(fs) => {
            for child in fs {
                substitute(child, substitutions)?;
            }
        }
        Formula::Not(_) | Formula::Unknown(_) => return None,
        _ => {}
    }
    Some(())
}

type Bounds<'a> = HashMap<&'a BTreeMap<String, i128>, i128>;

fn simplify(f: Formula, bounds: &Bounds<'_>) -> Formula {
    let and = matches!(f, Formula::And(_));
    match f {
        Formula::Le(e) => {
            if bounds.get(&e.coeffs).is_some_and(|c| *c >= e.constant) {
                return Formula::True;
            }
            if let Some(neg) = e.checked_scale(-1) {
                if bounds.get(&neg.coeffs).is_some_and(|c| *c > neg.constant) {
                    return Formula::False;
                }
            }
            Formula::Le(e)
        }
        Formula::And(fs) | Formula::Or(fs) => {
            let mut remaining = Vec::new();
            for f in fs {
                match simplify(f, bounds) {
                    Formula::True if and => (),
                    Formula::False if !and => (),
                    result @ (Formula::True | Formula::False) => return result,
                    other => remaining.push(other),
                }
            }
            match remaining.len() {
                0 if and => Formula::True,
                0 => Formula::False,
                1 => remaining.pop().unwrap(),
                _ if and => Formula::And(remaining),
                _ => Formula::Or(remaining),
            }
        }
        other => other,
    }
}

fn propagate(
    active: &mut Vec<crate::LinIneq>,
    splits: &mut Vec<Vec<Formula>>,
    budget: &mut crate::SolveBudget,
) -> crate::FlattenRes {
    use crate::FlattenRes;
    while !splits.is_empty() {
        let mut bounds = Bounds::new();
        for i in active.iter() {
            let c = i.expr.constant;
            let bound = bounds.entry(&i.expr.coeffs).or_insert(c);
            *bound = (*bound).max(c);
        }
        let mut forced = Vec::new();
        for split in splits.iter_mut() {
            match simplify(Formula::Or(std::mem::take(split)), &bounds) {
                Formula::True => (),
                Formula::False => return FlattenRes::Contradiction,
                Formula::Or(parts) => *split = parts,
                other => forced.push(other),
            }
        }
        splits.retain(|split| !split.is_empty());
        if forced.is_empty() {
            break;
        }
        if let Err(reason) = budget.consume_fm(1) {
            return FlattenRes::Unknown(reason);
        }
        for f in forced {
            match crate::flatten_conj(&f, active, splits) {
                FlattenRes::Ok => (),
                result => return result,
            }
        }
    }
    FlattenRes::Ok
}

fn differences(active: &[crate::LinIneq], budget: &mut crate::SolveBudget) -> Option<SatResult> {
    let mut names = HashMap::new();
    let mut edges = Vec::new();
    'next: for constraint in active {
        let mut source = 0;
        let mut target = 0;
        for (name, k) in &constraint.expr.coeffs {
            let next = names.len() + 1;
            let id = *names.entry(name).or_insert(next);
            match *k {
                1 if target == 0 => target = id,
                -1 if source == 0 => source = id,
                _ => continue 'next,
            }
        }
        edges.push((source, target, constraint.expr.constant));
    }
    let mut distance = vec![0i128; names.len() + 1];
    for _ in 0..distance.len() {
        if let Err(reason) = budget.consume_fm(1) {
            return Some(SatResult::Unknown(reason));
        }
        let mut changed = false;
        for &(source, target, c) in &edges {
            let limit = distance[source].checked_sub(c)?;
            if distance[target] > limit {
                distance[target] = limit;
                changed = true;
            }
        }
        if !changed {
            let mut model = BTreeMap::new();
            for (name, id) in names {
                model.insert(name.clone(), distance[id].checked_sub(distance[0])?);
            }
            return active
                .iter()
                .all(|i| i.checked_satisfied_by(&model) == Some(true))
                .then_some(SatResult::Sat(model));
        }
    }
    Some(SatResult::Unsat)
}

fn solve_cases(
    active: Vec<crate::LinIneq>,
    splits: Vec<Vec<Formula>>,
    budget: &mut crate::SolveBudget,
) -> SatResult {
    use crate::FlattenRes;
    let mut pending = vec![(active, splits, vec![Formula::True], 0)];
    let mut incomplete = None;
    while let Some((base, remaining, mut branches, depth)) = pending.pop() {
        let Some(branch) = branches.pop() else {
            continue;
        };
        let (mut active, mut splits) = if branches.is_empty() {
            (base, remaining)
        } else {
            let child = (base.clone(), remaining.clone());
            pending.push((base, remaining, branches, depth));
            child
        };
        match crate::flatten_conj(&branch, &mut active, &mut splits) {
            FlattenRes::Contradiction => continue,
            FlattenRes::Unknown(reason) => {
                incomplete = Some(reason);
                continue;
            }
            FlattenRes::Ok => {}
        }
        let model = match differences(&active, budget)
            .unwrap_or_else(|| crate::solve_conjunction(&active, 0, budget))
        {
            SatResult::Sat(m) => m,
            SatResult::Unsat => continue,
            SatResult::Unknown(reason) => {
                incomplete = Some(reason);
                continue;
            }
        };
        let violated = |disj: &Vec<Formula>| !disj.iter().any(|b| b.eval(&model) == Some(true));
        if !splits.iter().any(violated) {
            return SatResult::Sat(model);
        }
        if depth >= budget.config.max_dpll_depth {
            return SatResult::Unknown("DPLL disjunction split depth exceeded".into());
        }
        if let Err(reason) = budget.consume_dpll() {
            return SatResult::Unknown(reason);
        }
        match propagate(&mut active, &mut splits, budget) {
            FlattenRes::Contradiction => continue,
            FlattenRes::Unknown(reason) => {
                incomplete = Some(reason);
                continue;
            }
            FlattenRes::Ok => {}
        }
        let Some((at, _)) = splits
            .iter()
            .enumerate()
            .filter(|(_, disj)| violated(disj))
            .min_by_key(|(_, disj)| disj.len())
        else {
            pending.push((active, splits, vec![Formula::True], depth));
            continue;
        };
        let mut disj = splits.remove(at);
        disj.reverse();
        pending.push((active, splits, disj, depth + 1));
    }
    incomplete.map_or(SatResult::Unsat, SatResult::Unknown)
}

pub(super) fn solve_ground(query: &Formula, config: SolverConfig) -> SatResult {
    use crate::{EqElimRes, FlattenRes, SolveBudget};
    let mut budget = SolveBudget::new(config);
    let mut inequalities = Vec::new();
    let mut splits = Vec::new();
    match crate::flatten_conj(&query.to_nnf(), &mut inequalities, &mut splits) {
        FlattenRes::Contradiction => return SatResult::Unsat,
        FlattenRes::Unknown(r) => return SatResult::Unknown(r),
        FlattenRes::Ok => {}
    }
    let mut unique = std::collections::HashSet::new();
    inequalities.retain(|i| unique.insert(i.clone()));
    let (active, substitutions) = match crate::eliminate_exact_equalities(inequalities, &mut budget)
    {
        EqElimRes::Ok {
            active,
            substitutions,
            ..
        } => (active, substitutions),
        EqElimRes::Unsat => return SatResult::Unsat,
        EqElimRes::Unknown(r) => return SatResult::Unknown(r),
        EqElimRes::Overflow(r) => return SatResult::Unknown(r.into()),
    };
    for branch in splits.iter_mut().flatten() {
        if substitute(branch, &substitutions).is_none() {
            return SatResult::Unknown("ground substitution overflow".into());
        }
    }
    match solve_cases(active, splits, &mut budget) {
        SatResult::Sat(model) => match crate::reconstruct_model(model, &[], &substitutions, &[]) {
            Ok(model) if query.eval(&model) == Some(true) => SatResult::Sat(model),
            _ => SatResult::Unknown("could not reconstruct ground model".into()),
        },
        outcome => outcome,
    }
}
