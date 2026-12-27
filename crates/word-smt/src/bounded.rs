use crate::{Formula, LinExpr, ProveErr, SatResult, SolverConfig};
use std::collections::{BTreeMap, BTreeSet, HashMap};

const MAX_INSTANCES: usize = 256;
const MAX_READS: usize = 64;
const MAX_LEMMAS: usize = 4096;
const MAX_ROUNDS: usize = 48;
const MAX_DEPTH: usize = 32;

#[derive(Clone, Debug)]
pub struct Range {
    pub lower: LinExpr,
    pub upper: LinExpr,
    pub inclusive: bool,
}

impl Range {
    pub fn contains(&self, i: LinExpr) -> Formula {
        let end = if self.inclusive {
            Formula::le
        } else {
            Formula::lt
        };
        Formula::And(vec![
            Formula::ge(i.clone(), self.lower.clone()),
            end(i, self.upper.clone()),
        ])
    }

    fn last(&self) -> Option<LinExpr> {
        self.upper
            .checked_sub(&LinExpr::constant(i128::from(!self.inclusive)))
    }
}

#[derive(Clone, Debug)]
struct Quantifier {
    forall: bool,
    binder: String,
    range: Range,
    body: Formula,
}

#[derive(Clone, Debug)]
struct Store {
    base: String,
    index: LinExpr,
    value: LinExpr,
}

#[derive(Clone, Debug, Default)]
pub struct Theory {
    next: usize,
    quantifiers: BTreeMap<String, Quantifier>,
    reads: BTreeMap<String, (String, LinExpr)>,
    names: HashMap<(String, LinExpr), String>,
    writes: BTreeMap<String, Store>,
    versions: HashMap<(String, LinExpr, LinExpr), String>,
    vectors: BTreeMap<String, Vec<LinExpr>>,
    snapshots: HashMap<Vec<LinExpr>, String>,
}

impl Theory {
    fn fresh(&mut self, kind: &str) -> String {
        self.next += 1;
        format!("$smt_{kind}{}", self.next)
    }

    pub fn binder(&mut self) -> String {
        self.fresh("bound")
    }

    pub fn quantify(
        &mut self,
        forall: bool,
        binder: String,
        range: Range,
        body: Formula,
    ) -> Formula {
        let name = self.fresh("quant");
        self.quantifiers.insert(
            name.clone(),
            Quantifier {
                forall,
                binder,
                range,
                body,
            },
        );
        Formula::Le(LinExpr::var(name))
    }

    pub fn select(&mut self, array: &str, index: LinExpr) -> LinExpr {
        if array == "$empty_domain" {
            return LinExpr::constant(0);
        }
        let key = (array.to_owned(), index);
        if let Some(name) = self.names.get(&key) {
            return LinExpr::var(name);
        }
        let name = self.fresh("read");
        self.reads.insert(name.clone(), key.clone());
        self.names.insert(key, name.clone());
        LinExpr::var(name)
    }

    pub fn vector(&mut self, values: Vec<LinExpr>) -> String {
        if let Some(name) = self.snapshots.get(&values) {
            return name.clone();
        }
        let name = self.fresh("vector");
        self.vectors.insert(name.clone(), values.clone());
        self.snapshots.insert(values, name.clone());
        name
    }

    pub fn store(&mut self, base: &str, index: LinExpr, value: LinExpr) -> String {
        let key = (base.to_owned(), index.clone(), value.clone());
        if let Some(name) = self.versions.get(&key) {
            return name.clone();
        }
        let name = self.fresh("store");
        self.versions.insert(key, name.clone());
        self.writes.insert(
            name.clone(),
            Store {
                base: base.into(),
                index,
                value,
            },
        );
        name
    }

    pub fn last_store(&self, array: &str) -> Option<(String, LinExpr, LinExpr)> {
        let write = self.writes.get(array)?;
        Some((write.base.clone(), write.index.clone(), write.value.clone()))
    }

    pub fn multiset(&mut self, array: &str, length: LinExpr) -> LinExpr {
        self.select(&format!("$bag:{array}"), length)
    }

    pub fn is_empty(&self) -> bool {
        self.quantifiers.is_empty() && self.reads.is_empty()
    }

    fn check_array_constructors(&self) -> Checked<()> {
        if self.quantifiers.is_empty() || self.vectors.is_empty() && self.writes.is_empty() {
            return Ok(());
        }
        let binders: BTreeSet<_> = self.quantifiers.values().map(|q| &q.binder).collect();
        let mut pending: Vec<_> = self
            .vectors
            .values()
            .flatten()
            .chain(self.writes.values().flat_map(|w| [&w.index, &w.value]))
            .collect();
        let mut seen = BTreeSet::new();
        while let Some(term) = pending.pop() {
            for name in term.coeffs.keys() {
                if binders.contains(name) {
                    return Err(ProveErr::Unknown(
                        "binder-dependent array constructor".into(),
                    ));
                }
                if let Some((_, index)) = self.reads.get(name) {
                    if seen.insert(name) {
                        pending.push(index);
                    }
                }
            }
        }
        Ok(())
    }

    pub fn prove(
        &self,
        facts: &[Formula],
        goal: &Formula,
        config: SolverConfig,
    ) -> Result<(), ProveErr> {
        self.check_array_constructors()?;
        let mut query = Query {
            theory: self.clone(),
            ..Default::default()
        };
        query.run(facts, goal, config)
    }
}

type Env = BTreeMap<String, LinExpr>;
type Checked<T> = Result<T, ProveErr>;

fn exhausted() -> ProveErr {
    ProveErr::Unknown("bounded instantiation budget or arithmetic overflow".into())
}

#[derive(Clone)]
struct Universal {
    quant: Quantifier,
    env: Env,
    negative: bool,
    disabled: Formula,
}

#[derive(Clone, Default)]
struct Query {
    theory: Theory,
    instances: usize,
    universals: Vec<Universal>,
    reads: Vec<String>,
    triggers: Vec<LinExpr>,
    lemmas: Vec<Formula>,
    fixed: Vec<Formula>,
    distinct: Vec<LinExpr>,
    equal: Vec<LinExpr>,
}

fn single(e: &LinExpr) -> Option<&str> {
    if e.constant == 0 && e.coeffs.len() == 1 {
        if let Some((name, 1)) = e.coeffs.first_key_value() {
            return Some(name);
        }
    }
    None
}

fn candidate(out: &mut Vec<LinExpr>, value: LinExpr) {
    if !out.contains(&value) {
        out.push(value);
    }
}

impl Query {
    fn charge_instance(&mut self) -> Checked<()> {
        if self.instances >= MAX_INSTANCES {
            return Err(exhausted());
        }
        self.instances += 1;
        Ok(())
    }

    fn linear(&mut self, e: &LinExpr, env: &Env, depth: usize) -> Checked<LinExpr> {
        if depth > MAX_DEPTH {
            return Err(exhausted());
        }
        let mut result = LinExpr::constant(e.constant);
        for (name, k) in &e.coeffs {
            let value = if let Some(arg) = env.get(name) {
                arg.clone()
            } else if let Some((array, index)) = self.theory.reads.get(name).cloned() {
                let index = self.linear(&index, env, depth + 1)?;
                let value = self.theory.select(&array, index);
                let read = single(&value).ok_or_else(exhausted)?.to_owned();
                if !self.reads.contains(&read) {
                    if self.reads.len() >= MAX_READS {
                        return Err(exhausted());
                    }
                    self.reads.push(read);
                }
                value
            } else {
                LinExpr::var(name)
            };
            result = value
                .checked_scale(*k)
                .and_then(|term| result.checked_add(&term))
                .ok_or_else(exhausted)?;
        }
        Ok(result)
    }

    fn ground(&mut self, f: &Formula, env: &Env, negative: bool, depth: usize) -> Checked<Formula> {
        if depth > 128 {
            return Err(exhausted());
        }
        match f {
            Formula::Not(x) => return self.ground(x, env, !negative, depth + 1),
            Formula::And(xs) | Formula::Or(xs) => {
                let terms = xs
                    .iter()
                    .map(|x| self.ground(x, env, negative, depth + 1))
                    .collect::<Checked<_>>()?;
                return Ok(if matches!(f, Formula::And(_)) != negative {
                    Formula::And(terms)
                } else {
                    Formula::Or(terms)
                });
            }
            Formula::Le(e) => {
                if let Some(mut quant) = single(e)
                    .and_then(|n| self.theory.quantifiers.get(n))
                    .cloned()
                {
                    quant.range.lower = self.linear(&quant.range.lower, env, 0)?;
                    quant.range.upper = self.linear(&quant.range.upper, env, 0)?;
                    if quant.forall != negative {
                        let atom = Formula::Le(LinExpr::var(self.theory.fresh("guard")));
                        self.universals.push(Universal {
                            quant,
                            env: env.clone(),
                            negative,
                            disabled: Formula::negation(atom.clone()),
                        });
                        return Ok(atom);
                    }
                    self.charge_instance()?;
                    let witness = LinExpr::var(self.theory.fresh("witness"));
                    candidate(&mut self.triggers, witness.clone());
                    let mut inner = env.clone();
                    inner.insert(quant.binder, witness.clone());
                    return Ok(Formula::And(vec![
                        quant.range.contains(witness),
                        self.ground(&quant.body, &inner, negative, depth + 1)?,
                    ]));
                }
                let term = Formula::Le(self.linear(e, env, 0)?);
                return Ok(if negative {
                    Formula::negation(term)
                } else {
                    term
                });
            }
            Formula::Unknown(reason) => return Err(ProveErr::Unknown(reason.clone())),
            Formula::True | Formula::False => {}
        }
        Ok(if negative {
            Formula::negation(f.clone())
        } else {
            f.clone()
        })
    }

    fn add(&mut self, lemma: Formula) -> Checked<()> {
        if self.lemmas.len() >= MAX_LEMMAS {
            return Err(exhausted());
        }
        self.lemmas.push(lemma);
        Ok(())
    }

    fn frames(&mut self, start: usize) -> Checked<()> {
        let mut at = start;
        while at < self.reads.len() {
            let name = self.reads[at].clone();
            let (array, index) = self.theory.reads[&name].clone();
            let value = LinExpr::var(name);
            if let Some(write) = self.theory.writes.get(&array).cloned() {
                let prev = self.theory.select(&write.base, index.clone());
                let prev = self.linear(&prev, &Env::new(), 0)?;
                let stored = self.linear(&write.value, &Env::new(), 0)?;
                let key = self.linear(&write.index, &Env::new(), 0)?;
                let diff = index.checked_sub(&key).ok_or_else(exhausted)?;
                if diff.as_const() == Some(0) || self.equal.contains(&diff) {
                    self.fixed.push(Formula::eq(value.clone(), stored));
                } else if diff.as_const().is_some() || self.distinct.contains(&diff) {
                    self.fixed.push(Formula::eq(value.clone(), prev));
                } else {
                    self.add(Formula::Or(vec![
                        Formula::ne(index.clone(), key.clone()),
                        Formula::eq(value.clone(), stored),
                    ]))?;
                    self.add(Formula::Or(vec![
                        Formula::eq(index.clone(), key),
                        Formula::eq(value.clone(), prev),
                    ]))?;
                }
            }
            if let Some(values) = self.theory.vectors.get(&array).cloned() {
                for (k, cell) in values.into_iter().enumerate() {
                    if let Some(at) = index.as_const() {
                        if at == k as i128 {
                            let cell = self.linear(&cell, &Env::new(), 0)?;
                            self.fixed.push(Formula::eq(value.clone(), cell));
                        }
                        continue;
                    }
                    let cell = self.linear(&cell, &Env::new(), 0)?;
                    self.add(Formula::Or(vec![
                        Formula::ne(index.clone(), LinExpr::constant(k as i128)),
                        Formula::eq(value.clone(), cell),
                    ]))?;
                }
            }
            for j in 0..at {
                let other = &self.reads[j];
                let (base, key) = &self.theory.reads[other];
                if *base == array {
                    self.add(Formula::Or(vec![
                        Formula::ne(index.clone(), key.clone()),
                        Formula::eq(value.clone(), LinExpr::var(other)),
                    ]))?;
                }
            }
            at += 1;
        }
        Ok(())
    }

    fn adjacency(&self, u: &Universal) -> Option<String> {
        let Formula::Le(e) = &u.quant.body else {
            return None;
        };
        if u.negative || e.coeffs.len() != 2 || e.constant != 0 {
            return None;
        }
        let operand = |sign| {
            self.theory
                .reads
                .get(e.coeffs.iter().find(|(_, k)| **k == sign)?.0)
        };
        let (a, i) = operand(1)?;
        let (b, j) = operand(-1)?;
        (a == b
            && single(i) == Some(&u.quant.binder)
            && *j == i.checked_add(&LinExpr::constant(1))?)
        .then(|| a.clone())
    }

    fn order(&mut self, u: &Universal, array: &str) -> Checked<()> {
        let reads: Vec<_> = self
            .reads
            .iter()
            .filter(|n| self.theory.reads[*n].0 == array)
            .cloned()
            .collect();
        for x in &reads {
            for y in &reads {
                if x == y {
                    continue;
                }
                let i = self.theory.reads[x].1.clone();
                let j = self.theory.reads[y].1.clone();
                let end = j.checked_sub(&LinExpr::constant(1)).ok_or_else(exhausted)?;
                self.add(Formula::Or(vec![
                    u.disabled.clone(),
                    Formula::lt(i.clone(), u.quant.range.lower.clone()),
                    Formula::gt(i, j),
                    Formula::gt(end, u.quant.range.last().ok_or_else(exhausted)?),
                    Formula::le(LinExpr::var(x), LinExpr::var(y)),
                ]))?;
            }
        }
        Ok(())
    }

    fn instantiate(&mut self, names: &[LinExpr]) -> Checked<()> {
        self.frames(0)?;
        for name in &self.reads {
            candidate(&mut self.triggers, self.theory.reads[name].1.clone());
        }
        let framed = self.reads.len();
        let mut sorted = Vec::new();
        let mut next = 0;
        while next < self.universals.len() {
            let u = self.universals[next].clone();
            next += 1;
            if let Some(array) = self.adjacency(&u) {
                sorted.push((u, array));
                continue;
            }
            let mut indices = self.triggers.clone();
            let r = &u.quant.range;
            candidate(&mut indices, r.lower.clone());
            candidate(&mut indices, r.last().ok_or_else(exhausted)?);
            let vars = u.quant.body.vars();
            let has_read = vars.iter().any(|v| self.theory.reads.contains_key(v));
            if !has_read || u.negative || indices.len() <= 2 {
                for name in names {
                    candidate(&mut indices, name.clone());
                }
            }
            if let (Some(lo), Some(last)) =
                (r.lower.as_const(), r.last().and_then(|x| x.as_const()))
            {
                if last.checked_sub(lo).is_some_and(|d| d < 16) {
                    for k in lo..=last {
                        candidate(&mut indices, LinExpr::constant(k));
                    }
                }
            }
            for index in indices {
                self.charge_instance()?;
                let mut env = u.env.clone();
                env.insert(u.quant.binder.clone(), index.clone());
                let body = self.ground(&u.quant.body, &env, u.negative, 0)?;
                self.add(Formula::Or(vec![
                    u.disabled.clone(),
                    Formula::negation(r.contains(index)),
                    body,
                ]))?;
            }
        }
        for (u, array) in sorted {
            for index in self.triggers.clone() {
                let read = self.theory.select(&array, index);
                self.linear(&read, &Env::new(), 0)?;
            }
            self.order(&u, &array)?;
        }
        self.frames(framed)
    }

    fn run(&mut self, facts: &[Formula], goal: &Formula, config: SolverConfig) -> Checked<()> {
        let mut flat = Vec::new();
        for f in facts {
            super::flatten_top_and_refs(f, &mut flat);
        }
        for f in flat {
            if let Formula::Or(parts) = f {
                if let [Formula::Le(a), Formula::Le(b)] = parts.as_slice() {
                    let one = LinExpr::constant(1);
                    let a = a.checked_sub(&one).ok_or_else(exhausted)?;
                    let b = b.checked_sub(&one).ok_or_else(exhausted)?;
                    if a.checked_scale(-1).as_ref() == Some(&b) {
                        self.distinct.extend([a, b]);
                    }
                }
            }
        }
        let env = Env::new();
        let mut constraints = vec![self.ground(goal, &env, true, 0)?];
        for fact in facts {
            constraints.push(self.ground(fact, &env, false, 0)?);
        }
        let cuts = self.write_boundaries();
        if (2..=5).contains(&cuts.len()) {
            let mut lower = None;
            for split in &cuts {
                let mut gap = constraints.clone();
                if let Some(previous) = lower {
                    gap.push(Formula::gt(previous, LinExpr::constant(0)));
                }
                gap.push(Formula::lt(split.clone(), LinExpr::constant(0)));
                let mut rest = self.clone();
                rest.distinct.extend(cuts.iter().cloned());
                rest.solve(gap, config)?;
                let mut point = self.clone();
                point.equal.push(split.clone());
                point
                    .distinct
                    .extend(cuts.iter().filter(|d| *d != split).cloned());
                let mut hit = constraints.clone();
                hit.push(Formula::eq(split.clone(), LinExpr::constant(0)));
                point.solve(hit, config)?;
                lower = Some(split.clone());
            }
            constraints.push(Formula::gt(
                lower.ok_or_else(exhausted)?,
                LinExpr::constant(0),
            ));
            self.distinct.extend(cuts);
        }
        self.solve(constraints, config)
    }

    fn write_boundaries(&self) -> Vec<LinExpr> {
        let mut cuts: Vec<LinExpr> = Vec::new();
        for name in &self.reads {
            let (array, index) = &self.theory.reads[name];
            if !index.coeffs.keys().any(|k| k.starts_with("$smt_witness")) {
                continue;
            }
            let mut cursor = array;
            while let Some(write) = self.theory.writes.get(cursor) {
                if let Some(diff) = index.checked_sub(&write.index) {
                    if cuts.first().is_none_or(|d| d.coeffs == diff.coeffs) {
                        candidate(&mut cuts, diff);
                    }
                }
                cursor = &write.base;
            }
        }
        cuts.sort_by_key(|d| std::cmp::Reverse(d.constant));
        cuts
    }

    fn solve(&mut self, mut constraints: Vec<Formula>, config: SolverConfig) -> Checked<()> {
        let names: Vec<_> = constraints
            .iter()
            .flat_map(Formula::vars)
            .filter(|name| !name.starts_with("$smt_"))
            .collect::<BTreeSet<_>>()
            .into_iter()
            .take(24)
            .map(LinExpr::var)
            .collect();
        self.instantiate(&names)?;
        constraints.append(&mut self.fixed);
        let mut query = Formula::And(constraints);
        for _ in 0..MAX_ROUNDS {
            let model = match solve_ground(&query, config) {
                SatResult::Unsat => return Ok(()),
                SatResult::Unknown(reason) => return Err(ProveErr::Unknown(reason)),
                SatResult::Sat(model) => model,
            };
            let Some(at) = self
                .lemmas
                .iter()
                .position(|lemma| lemma.eval(&model) != Some(true))
            else {
                if self.theory.quantifiers.is_empty() {
                    if self
                        .reads
                        .iter()
                        .any(|read| self.theory.reads[read].0.starts_with("$bag:"))
                    {
                        return Err(ProveErr::Unknown(
                            "multiset equivalence not established".into(),
                        ));
                    }
                    return Err(ProveErr::Counterexample(model));
                }
                return Err(ProveErr::Unknown("bounded instances insufficient".into()));
            };
            if let Formula::And(parts) = &mut query {
                parts.push(self.lemmas.remove(at));
            }
        }
        Err(exhausted())
    }
}

fn substitute(f: &mut Formula, substitutions: &[(String, LinExpr)]) -> Option<()> {
    match f {
        Formula::Le(e) => {
            for (name, value) in substitutions {
                if e.coeffs.contains_key(name) {
                    *e = super::checked_substitute_var(e, name, value)?;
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

fn solve_ground(query: &Formula, config: SolverConfig) -> SatResult {
    use super::{EqElimRes, FlattenRes, SolveBudget};
    let mut budget = SolveBudget::new(config);
    let mut inequalities = Vec::new();
    let mut splits = Vec::new();
    match super::flatten_conj(&query.to_nnf(), &mut inequalities, &mut splits) {
        FlattenRes::Contradiction => return SatResult::Unsat,
        FlattenRes::Unknown(r) => return SatResult::Unknown(r),
        FlattenRes::Ok => {}
    }
    let mut unique = std::collections::HashSet::new();
    inequalities.retain(|i| unique.insert(i.clone()));
    let (active, substitutions) = match super::eliminate_exact_equalities(inequalities, &mut budget)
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
    match super::solve_with_splits(active, splits, 0, &mut budget) {
        SatResult::Sat(model) => match super::reconstruct_model(model, &[], &substitutions, &[]) {
            Ok(model) if query.eval(&model) == Some(true) => SatResult::Sat(model),
            _ => SatResult::Unknown("could not reconstruct ground model".into()),
        },
        outcome => outcome,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn interval(n: LinExpr) -> Range {
        Range {
            lower: LinExpr::constant(0),
            upper: n,
            inclusive: false,
        }
    }

    #[test]
    fn quantified_array_constructors_cannot_share_reads_between_instances() {
        let mut t = Theory::default();
        let i = t.binder();
        let x = LinExpr::var(&i);
        let zero = LinExpr::constant(0);
        let vector = t.vector(vec![x.clone()]);
        let stored = t.store("a", zero.clone(), x.clone());
        let indexed = t.store("b", x.clone(), zero.clone());
        let nested = t.select("a", x.clone());
        let indirect = t.vector(vec![nested]);
        for array in [vector, stored, indexed, indirect] {
            let body = Formula::ne(t.select(&array, zero.clone()), x.clone());
            let goal = t.quantify(false, i.clone(), interval(LinExpr::constant(2)), body);
            assert!(matches!(
                t.prove(&[], &goal, Default::default()),
                Err(ProveErr::Unknown(_))
            ));
        }
    }

    #[test]
    fn witnesses_and_universal_instances_share_one_budget() {
        let mut t = Theory::default();
        let i = t.binder();
        let r = interval(LinExpr::constant(1));
        let exists = t.quantify(false, i, r.clone(), Formula::True);
        let at_limit = vec![exists.clone(); MAX_INSTANCES];
        assert_eq!(
            t.prove(&at_limit, &Formula::True, Default::default()),
            Ok(())
        );
        let j = t.binder();
        for forall in [false, true] {
            let nested = t.quantify(forall, j.clone(), r.clone(), Formula::And(at_limit.clone()));
            assert!(matches!(
                t.prove(&[nested], &Formula::True, Default::default()),
                Err(ProveErr::Unknown(reason)) if reason.contains("budget")
            ));
        }
    }

    #[test]
    fn budgets_are_inconclusive() {
        let mut t = Theory::default();
        let i = t.binder();
        let r = interval(LinExpr::var("n"));
        let q = t.quantify(
            true,
            i.clone(),
            r.clone(),
            Formula::le(LinExpr::var(i), LinExpr::constant(5)),
        );
        let facts = [q, r.contains(LinExpr::var("k"))];
        let goal = Formula::le(LinExpr::var("k"), LinExpr::constant(5));
        assert_eq!(t.prove(&facts, &goal, Default::default()), Ok(()));
        for config in [
            SolverConfig {
                fm_work_budget: 0,
                ..Default::default()
            },
            SolverConfig {
                dpll_budget: 0,
                ..Default::default()
            },
        ] {
            assert!(matches!(
                t.prove(&facts, &goal, config),
                Err(ProveErr::Unknown(_))
            ));
        }
        let many: Vec<_> = (0..=MAX_READS)
            .map(|i| Formula::Le(t.select("a", LinExpr::constant(i as i128))))
            .collect();
        assert!(matches!(
            t.prove(&many, &Formula::False, Default::default()),
            Err(ProveErr::Unknown(_))
        ));
    }

    #[test]
    fn store_congruence_and_frame_are_conditional() {
        let mut t = Theory::default();
        let i = LinExpr::var("i");
        let j = LinExpr::var("j");
        let val = LinExpr::constant(7);
        let changed = t.store("a", i.clone(), val.clone());
        let read = t.select(&changed, j.clone());
        let same = Formula::eq(read.clone(), val);
        let frame = Formula::eq(read, t.select("a", j.clone()));
        assert_eq!(
            t.prove(
                &[Formula::ne(i.clone(), j.clone())],
                &frame,
                Default::default()
            ),
            Ok(())
        );
        assert_eq!(
            t.prove(&[Formula::eq(i, j)], &same, Default::default()),
            Ok(())
        );
        for goal in [same, frame] {
            assert!(t.prove(&[], &goal, Default::default()).is_err());
        }
    }

    #[test]
    fn no_unconditional_transitivity_or_empty_witness() {
        let mut t = Theory::default();
        let i = t.binder();
        let x = LinExpr::var(&i);
        let y = x.checked_add(&LinExpr::constant(1)).unwrap();
        let body = Formula::le(t.select("a", x), t.select("a", y));
        let q = t.quantify(true, i, interval(LinExpr::var("n")), body);
        let goal = Formula::le(
            t.select("a", LinExpr::constant(0)),
            t.select("a", LinExpr::var("n")),
        );
        let bound = Formula::ge(LinExpr::var("n"), LinExpr::constant(0));
        assert!(t
            .prove(std::slice::from_ref(&q), &goal, Default::default())
            .is_err());
        assert_eq!(t.prove(&[q, bound], &goal, Default::default()), Ok(()));
        let i = t.binder();
        let empty = t.quantify(false, i, interval(LinExpr::constant(0)), Formula::True);
        assert!(t.prove(&[], &empty, Default::default()).is_err());
        assert_eq!(
            t.prove(&[empty], &Formula::False, Default::default()),
            Ok(())
        );
    }
}
