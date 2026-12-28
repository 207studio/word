mod bags;
mod eval;
mod ground;
pub use eval::{cell_default_name, cell_name, Input};
use ground::solve_ground;
mod script;
use crate::{Formula, LinExpr, ProveErr, SatResult, SolverConfig};
pub use script::{Binding, QueryInput, SmtQuery};
use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};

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
    scalars: HashSet<String>,
    quantifiers: BTreeMap<String, Quantifier>,
    reads: BTreeMap<String, (String, LinExpr)>,
    names: HashMap<(String, LinExpr), String>,
    writes: BTreeMap<String, Store>,
    versions: HashMap<(String, LinExpr, LinExpr), String>,
    vectors: BTreeMap<String, Vec<LinExpr>>,
    snapshots: HashMap<Vec<LinExpr>, String>,
    sequence_keys: HashMap<Vec<i128>, i128>,
    choices: BTreeMap<String, (Formula, String, String)>,
    joins: HashMap<(Formula, String, String), String>,
    constants: BTreeMap<String, LinExpr>,
    repetitions: HashMap<LinExpr, String>,
}

fn known_condition(f: &Formula) -> bool {
    match f {
        Formula::Unknown(_) => false,
        Formula::And(parts) | Formula::Or(parts) => parts.iter().all(known_condition),
        Formula::Not(inner) => known_condition(inner),
        _ => true,
    }
}

impl Theory {
    fn fresh(&mut self, kind: &str) -> String {
        self.next += 1;
        format!("$smt_{kind}{}", self.next)
    }

    pub fn scalar(&mut self) -> String {
        let name = self.fresh("scalar");
        self.scalars.insert(name.clone());
        name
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

    pub fn vector_values(&self, id: &str) -> Option<&[LinExpr]> {
        self.vectors.get(id).map(Vec::as_slice)
    }

    pub fn sequence_key(&mut self, array: &str, len: LinExpr) -> LinExpr {
        let prefix = len
            .as_const()
            .and_then(|n| usize::try_from(n).ok())
            .and_then(|n| {
                if n == 0 {
                    return Some(Vec::new());
                }
                self.vector_values(array)?
                    .get(..n)?
                    .iter()
                    .map(LinExpr::as_const)
                    .collect::<Option<Vec<_>>>()
            });
        if let Some(values) = prefix {
            let fresh = self.sequence_keys.len() as i128;
            return LinExpr::constant(*self.sequence_keys.entry(values).or_insert(fresh));
        }
        self.select(&format!("$seq_key:{array}"), len)
    }

    pub fn ite(&mut self, condition: Formula, yes: &str, no: &str) -> String {
        if yes == no {
            return yes.to_owned();
        }
        let key = (condition, yes.to_owned(), no.to_owned());
        if let Some(name) = self.joins.get(&key) {
            return name.clone();
        }
        let name = self.fresh("ite");
        if known_condition(&key.0) {
            self.joins.insert(key.clone(), name.clone());
        }
        self.choices.insert(name.clone(), key);
        name
    }

    pub fn choice(&self, array: &str) -> Option<(Formula, String, String)> {
        self.choices.get(array).cloned()
    }

    pub fn repeat(&mut self, value: LinExpr) -> String {
        if let Some(name) = self.repetitions.get(&value) {
            return name.clone();
        }
        let name = self.fresh("repeat");
        self.constants.insert(name.clone(), value.clone());
        self.repetitions.insert(value, name.clone());
        name
    }

    pub fn store(&mut self, base: &str, index: LinExpr, value: LinExpr) -> String {
        if let Some(var) = single(&value) {
            if self
                .reads
                .get(var)
                .is_some_and(|(a, idx)| a == base && *idx == index)
            {
                return base.to_owned();
            }
        }
        if let Some(k) = index.as_const().and_then(|k| usize::try_from(k).ok()) {
            if self.vectors.get(base).and_then(|vs| vs.get(k)) == Some(&value) {
                return base.to_owned();
            }
        }
        if self.constants.get(base) == Some(&value) {
            return base.to_owned();
        }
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

    pub fn prove(
        &self,
        facts: &[Formula],
        goal: &Formula,
        config: SolverConfig,
    ) -> Result<(), ProveErr> {
        self.prove_with(facts, goal, config, |_| None)
    }

    pub fn prove_with<'a>(
        &'a self,
        facts: &'a [Formula],
        goal: &'a Formula,
        config: SolverConfig,
        resolve: impl Fn(&str) -> Option<Binding<'a>>,
    ) -> Result<(), ProveErr> {
        let reduced = (facts.len() > config.coi_dead_branch_limit)
            .then(|| self.relevant_facts(facts, goal, &resolve))
            .flatten();
        let Some(bindings) = self.ground_bindings(facts, goal, resolve) else {
            return Err(ProveErr::Unknown(
                "binder-dependent constructor or unsupported term".into(),
            ));
        };
        let mut query = Query {
            bindings: &bindings,
            facts: reduced.as_deref().unwrap_or(facts),
            goal,
            completed: Vec::new(),
            source: self,
            generated: Theory {
                next: self.next,
                ..Default::default()
            },
            work: config.fm_work_budget,
            seen_reads: HashSet::new(),
            ordered: Vec::new(),
            universals: VecDeque::new(),
            reads: Vec::new(),
            triggers: Vec::new(),
            lemmas: Vec::new(),
            fixed: Vec::new(),
            distinct: HashSet::new(),
            equal: HashSet::new(),
        };
        match query.run(config) {
            Err(ProveErr::Counterexample(_)) if reduced.is_some() => Err(ProveErr::Unknown(
                "COI discarded assumptions exceed dead-branch limit".into(),
            )),
            result => result,
        }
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
    cursor: usize,
    limit: Option<usize>,
}

#[derive(Clone)]
struct Query<'a> {
    bindings: &'a HashMap<&'a str, Binding<'a>>,
    facts: &'a [Formula],
    goal: &'a Formula,
    completed: Vec<Universal>,
    source: &'a Theory,
    generated: Theory,
    work: usize,
    seen_reads: HashSet<String>,
    ordered: Vec<(Universal, String)>,
    universals: VecDeque<Universal>,
    reads: Vec<String>,
    triggers: Vec<LinExpr>,
    lemmas: Vec<Formula>,
    fixed: Vec<Formula>,
    distinct: HashSet<LinExpr>,
    equal: HashSet<LinExpr>,
}

fn single(e: &LinExpr) -> Option<&str> {
    if e.constant == 0 && e.coeffs.len() == 1 {
        if let Some((name, 1)) = e.coeffs.first_key_value() {
            return Some(name);
        }
    }
    None
}

impl Query<'_> {
    fn charge(&mut self) -> Checked<()> {
        self.work = self.work.checked_sub(1).ok_or_else(exhausted)?;
        Ok(())
    }

    fn select(&mut self, array: &str, index: LinExpr) -> LinExpr {
        if let Some(name) = self.source.names.get(&(array.to_owned(), index.clone())) {
            return LinExpr::var(name);
        }
        self.generated.select(array, index)
    }

    fn lookup(&self, name: &str) -> Option<&(String, LinExpr)> {
        self.source
            .reads
            .get(name)
            .or_else(|| self.generated.reads.get(name))
    }

    fn linear(&mut self, e: &LinExpr, env: &Env) -> Checked<LinExpr> {
        fn rewrite(e: &LinExpr, substitutions: &Env) -> Checked<LinExpr> {
            let mut result = LinExpr::constant(e.constant);
            for (name, k) in &e.coeffs {
                if let Some(value) = substitutions.get(name) {
                    result = value
                        .checked_scale(*k)
                        .and_then(|term| result.checked_add(&term))
                        .ok_or_else(exhausted)?;
                } else {
                    let sum = result
                        .coeffs
                        .get(name)
                        .copied()
                        .unwrap_or(0)
                        .checked_add(*k)
                        .ok_or_else(exhausted)?;
                    if sum == 0 {
                        result.coeffs.remove(name);
                    } else {
                        result.coeffs.insert(name.clone(), sum);
                    }
                }
            }
            Ok(result)
        }
        let mut substitutions = env.clone();
        let mut pending: Vec<_> = e.coeffs.keys().map(|n| (n.clone(), false)).collect();
        let mut visiting = HashSet::new();
        while let Some((name, done)) = pending.pop() {
            if substitutions.contains_key(&name)
                || (env.is_empty() && self.seen_reads.contains(&name))
            {
                continue;
            }
            if self.source.quantifiers.contains_key(&name) {
                return Err(ProveErr::Unknown("quantifier used as an integer".into()));
            }
            let Some((array, index)) = self.lookup(&name) else {
                continue;
            };
            if !done {
                if !visiting.insert(name.clone()) {
                    return Err(exhausted());
                }
                pending.push((name, true));
                pending.extend(index.coeffs.keys().map(|n| (n.clone(), false)));
                continue;
            }
            visiting.remove(&name);
            let value = if env.is_empty() {
                LinExpr::var(&name)
            } else {
                let array = array.clone();
                self.select(&array, rewrite(index, &substitutions)?)
            };
            let read = single(&value).ok_or_else(exhausted)?.to_owned();
            if self.seen_reads.insert(read.clone()) {
                self.reads.push(read);
            }
            substitutions.insert(name, value);
        }
        if env.is_empty() {
            Ok(e.clone())
        } else {
            rewrite(e, &substitutions)
        }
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
                    .and_then(|n| self.source.quantifiers.get(n))
                    .cloned()
                {
                    quant.range.lower = self.linear(&quant.range.lower, env)?;
                    quant.range.upper = self.linear(&quant.range.upper, env)?;
                    if quant.forall != negative {
                        let atom = Formula::lt(
                            LinExpr::var(self.generated.fresh("guard")),
                            LinExpr::constant(0),
                        );
                        self.universals.push_back(Universal {
                            cursor: 0,
                            limit: None,
                            quant,
                            env: env.clone(),
                            negative,
                            disabled: Formula::negation(atom.clone()),
                        });
                        return Ok(atom);
                    }
                    self.charge()?;
                    let witness = LinExpr::var(self.generated.fresh("witness"));
                    self.triggers.push(witness.clone());
                    let mut inner = env.clone();
                    inner.insert(quant.binder, witness.clone());
                    return Ok(Formula::And(vec![
                        quant.range.contains(witness),
                        self.ground(&quant.body, &inner, negative, depth + 1)?,
                    ]));
                }
                let term = Formula::Le(self.linear(e, env)?);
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

    fn read(&mut self, array: &str, index: LinExpr) -> Checked<LinExpr> {
        let read = self.select(array, index);
        self.linear(&read, &Env::new())
    }

    fn frames(&mut self, start: usize) -> Checked<()> {
        let mut at = start;
        let env = Env::new();
        while at < self.reads.len() {
            let name = &self.reads[at];
            let (original, index) = self.lookup(name).ok_or_else(exhausted)?.clone();
            let mut array = original.clone();
            let value = LinExpr::var(name);
            at += 1;
            while let Some(write) = self.source.writes.get(&array).cloned() {
                let diff = index.checked_sub(&write.index).ok_or_else(exhausted)?;
                if diff.as_const() == Some(0) || self.equal.contains(&diff) {
                    let stored = self.linear(&write.value, &env)?;
                    self.fixed.push(Formula::eq(value.clone(), stored));
                    break;
                }
                if diff.as_const().is_some() || self.distinct.contains(&diff) {
                    array = write.base;
                    continue;
                }
                let prev = self.read(&write.base, index.clone())?;
                let stored = self.linear(&write.value, &env)?;
                let key = self.linear(&write.index, &env)?;
                self.lemmas.push(Formula::Or(vec![
                    Formula::ne(index.clone(), key.clone()),
                    Formula::eq(value.clone(), stored),
                ]));
                self.lemmas.push(Formula::Or(vec![
                    Formula::eq(index.clone(), key),
                    Formula::eq(value.clone(), prev),
                ]));
                break;
            }
            if self.source.writes.contains_key(&array) {
                continue;
            }
            if array != original {
                let prev = self.read(&array, index)?;
                self.fixed.push(Formula::eq(value, prev));
            } else if let Some(cell) = self.source.constants.get(&array).cloned() {
                let cell = self.linear(&cell, &env)?;
                self.fixed.push(Formula::eq(value, cell));
            } else if let Some((condition, yes, no)) = self.source.choice(&array) {
                for (branch, negative) in [(yes, true), (no, false)] {
                    let disabled = self.ground(&condition, &env, negative, 0)?;
                    let selected = self.read(&branch, index.clone())?;
                    self.lemmas.push(Formula::Or(vec![
                        disabled,
                        Formula::eq(value.clone(), selected),
                    ]));
                }
            } else if let Some(elems) = self.source.vectors.get(&array) {
                if let Some(cell) = index
                    .as_const()
                    .and_then(|k| usize::try_from(k).ok())
                    .and_then(|k| elems.get(k))
                    .cloned()
                {
                    let cell = self.linear(&cell, &env)?;
                    self.fixed.push(Formula::eq(value, cell));
                } else if !elems.is_empty() {
                    let mut hull: Option<(i128, i128)> = None;
                    let mut all_const = true;
                    for elem in elems {
                        let Some(c) = elem.as_const() else {
                            all_const = false;
                            break;
                        };
                        hull = Some(hull.map_or((c, c), |(lo, hi)| (lo.min(c), hi.max(c))));
                    }
                    if all_const {
                        if let Some((lo, hi)) = hull {
                            let zero = LinExpr::constant(0);
                            let len = LinExpr::constant(elems.len() as i128);
                            self.lemmas.push(Formula::Or(vec![
                                Formula::lt(index.clone(), zero.clone()),
                                Formula::ge(index.clone(), len.clone()),
                                Formula::ge(value.clone(), LinExpr::constant(lo)),
                            ]));
                            self.lemmas.push(Formula::Or(vec![
                                Formula::lt(index.clone(), zero),
                                Formula::ge(index, len),
                                Formula::le(value, LinExpr::constant(hi)),
                            ]));
                        }
                    }
                }
            }
        }
        Ok(())
    }

    fn conflict(&mut self, model: &BTreeMap<String, i128>) -> Checked<Option<Formula>> {
        let mut observed = HashMap::new();
        for name in &self.reads {
            let (array, index) = self.lookup(name).ok_or_else(exhausted)?;
            let k = index.checked_eval(model).ok_or_else(exhausted)?;
            let value = LinExpr::var(name);
            let actual = value.checked_eval(model);
            if let Some(other) = observed.insert((array, k), name) {
                if LinExpr::var(other).checked_eval(model) != actual {
                    return Ok(Some(Formula::Or(vec![
                        Formula::eq(value, LinExpr::var(other)),
                        Formula::ne(
                            index.clone(),
                            self.lookup(other).ok_or_else(exhausted)?.1.clone(),
                        ),
                    ])));
                }
            }
            if index.as_const().is_none() {
                if let Some(cell) = usize::try_from(k)
                    .ok()
                    .and_then(|k| self.source.vectors.get(array)?.get(k))
                {
                    if cell.checked_eval(model) != actual || !self.active(cell) {
                        let cell = cell.clone();
                        let index = index.clone();
                        let before = self.reads.len();
                        let cell = self.linear(&cell, &Env::new())?;
                        self.frames(before)?;
                        return Ok(Some(Formula::Or(vec![
                            Formula::ne(index, LinExpr::constant(k)),
                            Formula::eq(value, cell),
                        ])));
                    }
                }
            }
        }
        for (u, array) in &self.ordered {
            if u.disabled.eval(model) == Some(true) {
                continue;
            }
            let lo = u
                .quant
                .range
                .lower
                .checked_eval(model)
                .ok_or_else(exhausted)?;
            let end = u.quant.range.last().ok_or_else(exhausted)?;
            let hi = end.checked_eval(model).ok_or_else(exhausted)?;
            let mut points = Vec::new();
            for name in &self.reads {
                let (base, index) = self.lookup(name).ok_or_else(exhausted)?;
                if base == array {
                    let k = index.checked_eval(model).ok_or_else(exhausted)?;
                    if k >= lo && k.checked_sub(1).is_none_or(|last| last <= hi) {
                        points.push((k, name, index));
                    }
                }
            }
            points.sort_unstable_by_key(|p| p.0);
            for pair in points.windows(2) {
                let (_, x, i) = pair[0];
                let (_, y, j) = pair[1];
                let ordered = Formula::le(LinExpr::var(x), LinExpr::var(y));
                if ordered.eval(model) != Some(true) {
                    let last = j.checked_sub(&LinExpr::constant(1)).ok_or_else(exhausted)?;
                    return Ok(Some(Formula::Or(vec![
                        u.disabled.clone(),
                        Formula::lt(i.clone(), u.quant.range.lower.clone()),
                        Formula::gt(i.clone(), j.clone()),
                        Formula::gt(last, end),
                        ordered,
                    ])));
                }
            }
        }
        Ok(None)
    }

    fn active(&self, cell: &LinExpr) -> bool {
        cell.coeffs
            .keys()
            .all(|n| !self.source.reads.contains_key(n) || self.seen_reads.contains(n))
    }

    fn adjacency(&self, u: &Universal) -> Option<String> {
        let Formula::Le(e) = &u.quant.body else {
            return None;
        };
        if u.negative || e.coeffs.len() != 2 || e.constant != 0 {
            return None;
        }
        let operand = |sign| {
            self.source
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

    fn prepare(&mut self, constraints: &[Formula]) -> Checked<()> {
        self.frames(0)?;
        if self.universals.is_empty() {
            return Ok(());
        }
        let mut seen: HashSet<_> = self.triggers.iter().cloned().collect();
        for at in 0..self.reads.len() {
            let (array, index) = self.lookup(&self.reads[at]).ok_or_else(exhausted)?;
            if array.starts_with("$bag:") {
                continue;
            }
            let index = index.clone();
            if seen.insert(index.clone()) {
                self.triggers.push(index);
            }
        }
        if !self
            .universals
            .iter()
            .any(|u| u.negative || !u.quant.body.vars().iter().any(|n| self.source.is_atom(n)))
        {
            return Ok(());
        }
        for name in constraints.iter().flat_map(Formula::vars) {
            if !name.starts_with("$smt_") {
                let term = LinExpr::var(name);
                if seen.insert(term.clone()) {
                    self.triggers.push(term);
                }
            }
        }
        Ok(())
    }

    fn instance(&mut self, u: &Universal, index: LinExpr) -> Checked<Formula> {
        self.charge()?;
        let mut env = u.env.clone();
        env.insert(u.quant.binder.clone(), index.clone());
        let body = self.ground(&u.quant.body, &env, u.negative, 0)?;
        Ok(Formula::Or(vec![
            u.disabled.clone(),
            Formula::negation(u.quant.range.contains(index)),
            body,
        ]))
    }

    fn instantiate(&mut self, model: &BTreeMap<String, i128>) -> Checked<Option<Formula>> {
        let mut checked = 0;
        let mut skipped = 0;
        while skipped < self.universals.len() {
            let mut u = self.universals.pop_front().ok_or_else(exhausted)?;
            if u.disabled.eval(model) == Some(true) {
                skipped += 1;
                self.universals.push_back(u);
                continue;
            }
            skipped = 0;
            let framed = self.reads.len();
            let limit = *u.limit.get_or_insert(self.triggers.len());
            if let Some(array) = self.adjacency(&u) {
                self.ordered.push((u, array));
            } else {
                let range = &u.quant.range;
                let last = range.last().ok_or_else(exhausted)?;
                let index = if u.cursor < limit {
                    self.triggers[u.cursor].clone()
                } else if u.cursor == limit {
                    range.lower.clone()
                } else {
                    last
                };
                let instance = self.instance(&u, index)?;
                self.lemmas.push(instance);
                u.cursor += 1;
                if u.cursor <= limit + 1 {
                    self.universals.push_back(u);
                } else {
                    self.completed.push(u);
                }
            }
            self.frames(framed)?;
            if !self.fixed.is_empty() {
                return Ok(Some(Formula::And(std::mem::take(&mut self.fixed))));
            }
            if let Some(at) = self.lemmas[checked..]
                .iter()
                .position(|l| l.eval(model) != Some(true))
            {
                return Ok(Some(self.lemmas.remove(checked + at)));
            }
            checked = self.lemmas.len();
        }
        Ok(None)
    }

    fn run(&mut self, config: SolverConfig) -> Checked<()> {
        let env = Env::new();
        let mut constraints = vec![self.ground(self.goal, &env, true, 0)?.to_nnf()];
        for fact in self.facts {
            constraints.push(self.ground(fact, &env, false, 0)?.to_nnf());
        }
        let mut flat = Vec::new();
        for f in &constraints {
            super::flatten_top_and_refs(f, &mut flat);
        }
        let mut bounds = HashSet::new();
        for f in flat {
            if let Formula::Le(a) = f {
                let b = a.checked_scale(-1).ok_or_else(exhausted)?;
                if bounds.contains(&b) {
                    self.equal.extend([a.clone(), b]);
                }
                bounds.insert(a.clone());
            }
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
        let mut cuts = Vec::new();
        let mut seen = HashSet::new();
        for name in &self.reads {
            let (array, index) = self.lookup(name).ok_or_else(exhausted)?;
            if !index.coeffs.keys().any(|n| n.starts_with("$smt_witness")) {
                continue;
            }
            let mut cursor = array;
            while let Some(write) = self.source.writes.get(cursor) {
                let diff = index.checked_sub(&write.index).ok_or_else(exhausted)?;
                if diff.as_const().is_none()
                    && !self.equal.contains(&diff)
                    && !self.distinct.contains(&diff)
                    && seen.insert(diff.clone())
                {
                    cuts.push(diff);
                }
                cursor = &write.base;
            }
        }
        if cuts.is_empty() {
            return self.solve(constraints, config);
        }
        let mut pending = vec![Vec::new()];
        let mut remaining = config.dpll_budget;
        while let Some(path) = pending.pop() {
            let mut branch = self.clone();
            let mut terms = constraints.clone();
            for (delta, side) in cuts.iter().zip(&path) {
                let zero = LinExpr::constant(0);
                if *side == 0 {
                    branch.equal.insert(delta.clone());
                    terms.push(Formula::eq(delta.clone(), zero));
                } else {
                    branch.distinct.insert(delta.clone());
                    let cmp = if *side < 0 { Formula::lt } else { Formula::gt };
                    terms.push(cmp(delta.clone(), zero));
                }
            }
            match branch.solve(terms, config) {
                Ok(()) => (),
                Err(ProveErr::Unknown(_)) if path.len() < cuts.len() && remaining > 0 => {
                    remaining -= 1;
                    for side in [-1, 1, 0] {
                        let mut next = path.clone();
                        next.push(side);
                        pending.push(next);
                    }
                }
                Err(e) => return Err(e),
            }
        }
        Ok(())
    }

    fn replay(&mut self, mut model: BTreeMap<String, i128>, fuel: &mut usize) -> Checked<Formula> {
        let mut bags = BTreeMap::new();
        for read in &self.reads {
            let (array, index) = self.lookup(read).ok_or_else(exhausted)?;
            if array.starts_with("$bag:") {
                bags.insert(read.clone(), model.remove(read).unwrap_or_default());
                continue;
            }
            let k = index.checked_eval(&model).ok_or_else(exhausted)?;
            if let Some(&value) = model.get(read) {
                model.insert(cell_name(array, k), value);
            }
        }
        self.complete_bags(&bags, &mut model);
        let checks = self
            .facts
            .iter()
            .map(|f| (f, true))
            .chain([(self.goal, false)]);
        let insufficient = || ProveErr::Unknown("bounded instances insufficient".into());
        for (formula, expected) in checks {
            let result = self
                .source
                .evaluate_model(formula, &model, self.bindings, fuel, None)
                .ok_or_else(insufficient)?;
            if result == expected {
                continue;
            }
            let mut failures = eval::Instances::new();
            self.source
                .evaluate_model(formula, &model, self.bindings, fuel, Some(&mut failures))
                .ok_or_else(insufficient)?;
            let framed = self.reads.len();
            let completed = std::mem::take(&mut self.completed);
            let mut instances = Vec::new();
            let mut indices = std::collections::BTreeSet::new();
            for u in &completed {
                let Some(failed) = failures.get(u.quant.binder.as_str()) else {
                    continue;
                };
                for &i in failed {
                    let index = LinExpr::constant(i);
                    if !self.triggers.contains(&index) {
                        instances.push(self.instance(u, index)?);
                        indices.insert(i);
                    }
                }
            }
            self.completed = completed;
            if instances.is_empty() {
                return self.refine_bags(bags, &model)?.ok_or_else(insufficient);
            }
            self.triggers
                .extend(indices.into_iter().map(LinExpr::constant));
            self.frames(framed)?;
            return Ok(Formula::And(instances));
        }
        Err(ProveErr::Counterexample(model))
    }

    fn solve(&mut self, mut constraints: Vec<Formula>, config: SolverConfig) -> Checked<()> {
        self.prepare(&constraints)?;
        constraints.append(&mut self.fixed);
        let mut fuel = config.fm_work_budget;
        let mut query = Formula::And(constraints);
        loop {
            let model = match solve_ground(&query, config) {
                SatResult::Unsat => return Ok(()),
                SatResult::Unknown(reason) => return Err(ProveErr::Unknown(reason)),
                SatResult::Sat(model) => model,
            };
            let next = if let Some(at) = self
                .lemmas
                .iter()
                .position(|lemma| lemma.eval(&model) != Some(true))
            {
                self.lemmas.remove(at)
            } else if let Some(instance) = self.instantiate(&model)? {
                instance
            } else if let Some(conflict) = self.conflict(&model)? {
                conflict
            } else {
                self.replay(model, &mut fuel)?
            };
            self.charge()?;
            if let Formula::And(parts) = &mut query {
                parts.append(&mut self.fixed);
                parts.push(next);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    mod arrays;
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
    fn large_proofs_retain_indirect_array_and_quantifier_dependencies() {
        let mut t = Theory::default();
        let i = t.binder();
        let k = LinExpr::var("k");
        let zero = LinExpr::constant(0);
        let one = LinExpr::constant(1);
        let body = Formula::eq(t.select("xs", LinExpr::var(&i)), one.clone());
        let all = t.quantify(true, i, interval(LinExpr::var("n")), body);
        let config = SolverConfig {
            coi_dead_branch_limit: 2,
            ..Default::default()
        };
        let facts = [
            all,
            Formula::eq(LinExpr::var("n"), one.clone()),
            Formula::eq(k.clone(), zero.clone()),
            Formula::Le(LinExpr::var("unrelated")),
        ];
        let updated = t.store("xs", one.clone(), zero.clone());
        let read = t.select(&updated, k);
        assert_eq!(
            t.prove(&facts, &Formula::eq(read.clone(), one), config),
            Ok(())
        );
        assert!(matches!(
            t.prove(&facts, &Formula::eq(read, zero), config),
            Err(ProveErr::Unknown(_))
        ));
    }

    #[test]
    fn many_ground_reads_and_witnesses_do_not_block_index_reasoning() {
        let mut t = Theory::default();
        let i = t.binder();
        let r = interval(LinExpr::var("n"));
        let body = Formula::Le(t.select("a", LinExpr::var(&i)));
        let all = t.quantify(true, i, r.clone(), body);
        let mut facts: Vec<_> = (0..300)
            .map(|i| Formula::Le(t.select("a", LinExpr::constant(i))))
            .collect();
        let k = LinExpr::var("k");
        facts.extend([all, r.contains(k.clone())]);
        let goal = Formula::Le(t.select("a", k));
        assert_eq!(t.prove(&facts, &goal, Default::default()), Ok(()));
        let j = t.binder();
        let exists = t.quantify(false, j, r, Formula::True);
        assert_eq!(
            t.prove(&vec![exists; 300], &Formula::True, Default::default()),
            Ok(())
        );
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
