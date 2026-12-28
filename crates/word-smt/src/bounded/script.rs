use super::{single, Formula, LinExpr, Quantifier, Theory};
use crate::smtlib2::{integer, Arithmetic};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::fmt::Write;

#[cfg(test)]
mod multisets;

const ARRAY: &str = "(Array Int Int)";
const HISTOGRAM: &str = "(define-fun-rec word_hist ((a (Array Int Int)) (n Int)) (Array Int Int)
  (ite (<= n 0) ((as const (Array Int Int)) 0)
    (let ((h (word_hist a (- n 1))) (v (select a (- n 1))))
      (store h v (+ 1 (select h v))))))
(define-fun word_less ((a (Array Int Int)) (b (Array Int Int))) Bool
  (exists ((k Int)) (and (< (select a k) (select b k))
    (forall ((j Int)) (=> (< j k) (= (select a j) (select b j)))))))
";

pub enum QueryInput {
    Scalar(String),
    Array(String),
}

pub struct SmtQuery {
    pub script: String,
    pub inputs: Vec<(String, QueryInput)>,
}

pub enum Binding<'a> {
    Linear(&'a LinExpr),
    Binary(Arithmetic, &'a LinExpr, &'a LinExpr),
    Branch(&'a Formula, &'a LinExpr, &'a Formula, &'a LinExpr),
    Truth(&'a Formula, &'a Formula),
    Unsupported(&'a LinExpr, &'a LinExpr),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Key<'a> {
    Scalar(&'a str),
    Array(&'a str),
}

use Key::*;

fn variables<'a>(formula: &'a Formula, keys: &mut Vec<Key<'a>>) {
    let mut pending = vec![formula];
    while let Some(f) = pending.pop() {
        match f {
            Formula::Le(e) => operands(e, keys),
            Formula::Not(inner) => pending.push(inner),
            Formula::And(parts) | Formula::Or(parts) => pending.extend(parts),
            _ => {}
        }
    }
}

fn operands<'a>(e: &'a LinExpr, keys: &mut Vec<Key<'a>>) {
    keys.extend(e.coeffs.keys().map(|k| Scalar(k)));
}

struct Plan<'a> {
    order: Vec<Key<'a>>,
    params: HashMap<Key<'a>, BTreeSet<&'a str>>,
    bindings: HashMap<&'a str, Binding<'a>>,
}

impl Theory {
    fn plan<'a>(
        &'a self,
        facts: &'a [Formula],
        goal: &'a Formula,
        resolve: impl Fn(&str) -> Option<Binding<'a>>,
        mut connect: impl FnMut(Key<'a>, &[Key<'a>]),
    ) -> Option<Plan<'a>> {
        let binders: HashSet<_> = self
            .quantifiers
            .values()
            .map(|q| q.binder.as_str())
            .collect();
        let mut plan = Plan {
            order: Vec::new(),
            params: HashMap::new(),
            bindings: HashMap::new(),
        };
        let mut visiting = HashSet::new();
        let mut roots = Vec::new();
        for f in facts.iter().chain([goal]) {
            variables(f, &mut roots);
        }
        let mut stack: Vec<_> = roots
            .into_iter()
            .map(|key| (key, None::<Vec<Key>>))
            .collect();
        while let Some((key, edges)) = stack.pop() {
            if plan.params.contains_key(&key) {
                continue;
            }
            if let Some(edges) = edges {
                visiting.remove(&key);
                let mut params = BTreeSet::new();
                for dep in edges {
                    params.extend(plan.params.get(&dep)?.iter().copied());
                }
                if let Scalar(n) = key {
                    if let Some(q) = self.quantifiers.get(n) {
                        params.remove(q.binder.as_str());
                        for bound in [&q.range.lower, &q.range.upper] {
                            for v in bound.coeffs.keys() {
                                params.extend(plan.params.get(&Scalar(v))?.iter().copied());
                            }
                        }
                    } else if binders.contains(n) {
                        params.insert(n);
                    }
                }
                plan.params.insert(key, params);
                plan.order.push(key);
                continue;
            }
            if !visiting.insert(key) {
                return None;
            }
            let mut deps = Vec::new();
            match key {
                Scalar(n) => {
                    if let Some(q) = self.quantifiers.get(n) {
                        if self.is_atom(&q.binder) || self.scalars.contains(&q.binder) {
                            return None;
                        }
                        deps.push(Scalar(&q.binder));
                        operands(&q.range.lower, &mut deps);
                        operands(&q.range.upper, &mut deps);
                        variables(&q.body, &mut deps);
                    } else if let Some((array, index)) = self.reads.get(n) {
                        deps.push(Array(array.strip_prefix("$bag:").unwrap_or(array)));
                        operands(index, &mut deps);
                    } else if !binders.contains(n) {
                        if let Some(binding) = resolve(n) {
                            match &binding {
                                Binding::Linear(e) => operands(e, &mut deps),
                                Binding::Binary(_, a, b) | Binding::Unsupported(a, b) => {
                                    operands(a, &mut deps);
                                    operands(b, &mut deps);
                                }
                                Binding::Branch(yes, a, no, b) => {
                                    variables(yes, &mut deps);
                                    variables(no, &mut deps);
                                    operands(a, &mut deps);
                                    operands(b, &mut deps);
                                }
                                Binding::Truth(yes, no) => {
                                    variables(yes, &mut deps);
                                    variables(no, &mut deps);
                                }
                            }
                            plan.bindings.insert(n, binding);
                        } else if self.scalars.contains(n) {
                            return None;
                        }
                    }
                }
                Array(n) => {
                    if n.starts_with("$bag:") {
                        return None;
                    } else if let Some(w) = self.writes.get(n) {
                        deps.push(Array(&w.base));
                        operands(&w.index, &mut deps);
                        operands(&w.value, &mut deps);
                    } else if let Some((cond, yes, no)) = self.choices.get(n) {
                        variables(cond, &mut deps);
                        deps.extend([Array(yes), Array(no)]);
                    } else if let Some(c) = self.constants.get(n) {
                        operands(c, &mut deps);
                    } else if let Some(cells) = self.vectors.get(n) {
                        for cell in cells {
                            operands(cell, &mut deps);
                        }
                    }
                }
            }
            connect(key, &deps);
            stack.push((key, Some(deps.clone())));
            stack.extend(deps.into_iter().map(|d| (d, None)));
        }
        Some(plan)
    }

    pub(super) fn relevant_facts<'a>(
        &'a self,
        facts: &'a [Formula],
        goal: &'a Formula,
        resolve: impl Fn(&str) -> Option<Binding<'a>>,
    ) -> Option<Vec<Formula>> {
        let mut edges = HashMap::<Key<'a>, Vec<Key<'a>>>::new();
        let mut connect = |from, deps: &[Key<'a>]| {
            for &to in deps {
                edges.entry(from).or_default().push(to);
                edges.entry(to).or_default().push(from);
            }
        };
        self.plan(facts, goal, resolve, &mut connect)?;
        let mut pending = Vec::new();
        let mut roots = Vec::with_capacity(facts.len());
        for fact in facts {
            pending.clear();
            variables(fact, &mut pending);
            roots.push(pending.first().copied());
            if let Some((&first, rest)) = pending.split_first() {
                connect(first, rest);
            }
        }
        pending.clear();
        variables(goal, &mut pending);
        let mut reached = HashSet::new();
        while let Some(key) = pending.pop() {
            if reached.insert(key) {
                if let Some(next) = edges.get(&key) {
                    pending.extend(next);
                }
            }
        }
        let keep = |root: &Option<Key>| root.is_none_or(|key| reached.contains(&key));
        if roots.iter().all(keep) {
            return None;
        }
        Some(
            facts
                .iter()
                .zip(roots)
                .filter(|(_, root)| keep(root))
                .map(|(f, _)| f.clone())
                .collect(),
        )
    }

    pub(super) fn ground_bindings<'a>(
        &'a self,
        facts: &'a [Formula],
        goal: &'a Formula,
        resolve: impl Fn(&str) -> Option<Binding<'a>>,
    ) -> Option<HashMap<&'a str, Binding<'a>>> {
        if self.quantifiers.is_empty()
            && !self
                .reads
                .values()
                .any(|(array, _)| array.starts_with("$bag:"))
        {
            return Some(HashMap::new());
        }
        let plan = self.plan(facts, goal, resolve, |_, _| {})?;
        plan.params
            .iter()
            .all(|(key, params)| {
                params.is_empty() || matches!(key, Scalar(n) if !plan.bindings.contains_key(n))
            })
            .then_some(plan.bindings)
    }

    pub fn implication_script<'a>(
        &'a self,
        facts: &'a [Formula],
        goal: &'a Formula,
        resolve: impl Fn(&str) -> Option<Binding<'a>>,
    ) -> Option<String> {
        Some(self.implication_query(facts, goal, resolve)?.script)
    }

    pub fn implication_query<'a>(
        &'a self,
        facts: &'a [Formula],
        goal: &'a Formula,
        resolve: impl Fn(&str) -> Option<Binding<'a>>,
    ) -> Option<SmtQuery> {
        let plan = self.plan(facts, goal, resolve, |_, _| {})?;
        let mut inputs = Vec::new();
        let mut out = String::from("(set-logic ALL)\n");
        let mut histograms = false;
        let mut names = Names {
            theory: self,
            terms: HashMap::new(),
        };
        for (id, key) in plan.order.into_iter().enumerate() {
            let params = &plan.params[&key];
            let args = params
                .iter()
                .map(|n| names.get(Scalar(n)))
                .collect::<Option<Vec<_>>>();
            let mut sort = "Int";
            let mut fallback = false;
            let body = match key {
                Scalar(n) => {
                    if let Some(q) = self.quantifiers.get(n) {
                        sort = "Bool";
                        Some(names.quantifier(q)?)
                    } else if let Some((array, index)) = self.reads.get(n) {
                        let index = names.lin(index)?;
                        if let Some(base) = array.strip_prefix("$bag:") {
                            if !histograms {
                                out.push_str(HISTOGRAM);
                                histograms = true;
                            }
                            sort = ARRAY;
                            Some(format!("(word_hist {} {index})", names.get(Array(base))?))
                        } else {
                            Some(format!("(select {} {index})", names.get(Array(array))?))
                        }
                    } else if let Some(binding) = plan.bindings.get(n) {
                        fallback = !matches!(
                            binding,
                            Binding::Linear(_) | Binding::Binary(Arithmetic::Product, _, _)
                        );
                        Some(names.binding(binding)?)
                    } else {
                        None
                    }
                }
                Array(n) => {
                    sort = ARRAY;
                    if let Some(w) = self.writes.get(n) {
                        Some(format!(
                            "(store {} {} {})",
                            names.get(Array(&w.base))?,
                            names.lin(&w.index)?,
                            names.lin(&w.value)?
                        ))
                    } else if let Some((cond, yes, no)) = self.choices.get(n) {
                        Some(format!(
                            "(ite {} {} {})",
                            names.formula(cond)?,
                            names.get(Array(yes))?,
                            names.get(Array(no))?
                        ))
                    } else if let Some(c) = self.constants.get(n) {
                        Some(format!("((as const {ARRAY}) {})", names.lin(c)?))
                    } else if n == "$empty_domain" {
                        Some(format!("((as const {ARRAY}) 0)"))
                    } else if let Some(cells) = self.vectors.get(n) {
                        fallback = true;
                        let mut stores = "(store ".repeat(cells.len());
                        stores.push_str("otherwise");
                        for (k, cell) in cells.iter().enumerate() {
                            write!(stores, " {k} {})", names.lin(cell)?).ok()?;
                        }
                        Some(stores)
                    } else {
                        None
                    }
                }
            };
            let name = format!("t{id}");
            let Some(mut body) = body else {
                writeln!(out, "(declare-const {name} {sort})").ok()?;
                if params.is_empty() {
                    let input = match key {
                        Scalar(n) => QueryInput::Scalar(n.to_owned()),
                        Array(n) => QueryInput::Array(n.to_owned()),
                    };
                    inputs.push((name.clone(), input));
                }
                names.terms.insert(key, name);
                continue;
            };
            let args = args?;
            let params = args
                .iter()
                .map(|arg| format!("({arg} Int)"))
                .collect::<Vec<_>>()
                .join(" ");
            let call = |f: String| {
                if args.is_empty() {
                    f
                } else {
                    format!("({f} {})", args.join(" "))
                }
            };
            if fallback {
                writeln!(
                    out,
                    "(declare-fun u{id} ({}) {sort})",
                    "Int ".repeat(args.len())
                )
                .ok()?;
                body = format!("(let ((otherwise {})) {body})", call(format!("u{id}")));
            }
            writeln!(out, "(define-fun {name} ({params}) {sort} {body})").ok()?;
            names.terms.insert(key, call(name));
        }
        for fact in facts {
            writeln!(out, "(assert {})", names.formula(fact)?).ok()?;
        }
        writeln!(out, "(assert (not {}))\n(check-sat)", names.formula(goal)?).ok()?;
        Some(SmtQuery {
            script: out,
            inputs,
        })
    }
}

struct Names<'a> {
    theory: &'a Theory,
    terms: HashMap<Key<'a>, String>,
}

impl Names<'_> {
    fn get<'b>(&'b self, key: Key<'b>) -> Option<&'b str> {
        self.terms.get(&key).map(String::as_str)
    }

    fn lin(&self, e: &LinExpr) -> Option<String> {
        let mut terms = Vec::new();
        for (n, k) in &e.coeffs {
            if self.theory.quantifiers.contains_key(n) || self.theory.bag(n).is_some() {
                return None;
            }
            let v = self.get(Scalar(n))?;
            terms.push(if *k == 1 {
                v.to_owned()
            } else {
                format!("(* {} {v})", integer(*k))
            });
        }
        if e.constant != 0 || terms.is_empty() {
            terms.push(integer(e.constant));
        }
        Some(if terms.len() == 1 {
            terms.pop()?
        } else {
            format!("(+ {})", terms.join(" "))
        })
    }

    fn formula(&self, f: &Formula) -> Option<String> {
        let mut out = String::new();
        let mut pending = vec![Some(f)];
        while let Some(item) = pending.pop() {
            let Some(f) = item else {
                out.push(')');
                continue;
            };
            if !out.is_empty() {
                out.push(' ');
            }
            match f {
                Formula::True => out.push_str("true"),
                Formula::False => out.push_str("false"),
                Formula::Unknown(_) => return None,
                Formula::Le(e) => {
                    if let Some(n) = single(e).filter(|n| self.theory.quantifiers.contains_key(*n))
                    {
                        out.push_str(self.get(Scalar(n))?);
                    } else if let Some((a, b, strict)) = self.theory.bag_comparison(e) {
                        let (x, y) = (self.get(Scalar(a))?, self.get(Scalar(b))?);
                        if strict {
                            write!(out, "(word_less {x} {y})").ok()?;
                        } else {
                            write!(out, "(not (word_less {y} {x}))").ok()?;
                        }
                    } else {
                        write!(out, "(<= {} 0)", self.lin(e)?).ok()?;
                    }
                }
                Formula::Not(inner) => {
                    out.push_str("(not");
                    pending.extend([None, Some(inner.as_ref())]);
                }
                Formula::And(fs) | Formula::Or(fs) => {
                    if let [Formula::Le(p), Formula::Le(q)] = fs.as_slice() {
                        if let Some((a, b, strict)) = self.theory.bag_comparison(p) {
                            if strict == matches!(f, Formula::Or(_))
                                && self.theory.bag_comparison(q) == Some((b, a, strict))
                            {
                                let op = if strict { "distinct" } else { "=" };
                                write!(
                                    out,
                                    "({op} {} {})",
                                    self.get(Scalar(a))?,
                                    self.get(Scalar(b))?
                                )
                                .ok()?;
                                continue;
                            }
                        }
                    }
                    let (op, unit) = if matches!(f, Formula::And(_)) {
                        ("(and", "true")
                    } else {
                        ("(or", "false")
                    };
                    if fs.is_empty() {
                        out.push_str(unit);
                    } else {
                        out.push_str(op);
                        pending.push(None);
                        pending.extend(fs.iter().rev().map(Some));
                    }
                }
            }
        }
        Some(out)
    }

    fn quantifier(&self, q: &Quantifier) -> Option<String> {
        let (kind, op) = if q.forall {
            ("forall", "=>")
        } else {
            ("exists", "and")
        };
        let cmp = if q.range.inclusive { "<=" } else { "<" };
        let i = self.get(Scalar(&q.binder))?;
        let lo = self.lin(&q.range.lower)?;
        let hi = self.lin(&q.range.upper)?;
        let body = self.formula(&q.body)?;
        Some(format!("(let ((lo {lo}) (hi {hi})) ({kind} (({i} Int)) ({op} (and (<= lo {i}) ({cmp} {i} hi)) {body})))"))
    }

    fn binding(&self, binding: &Binding<'_>) -> Option<String> {
        let branch = |yes, a, no, b| {
            Some(format!(
                "(let ((p {}) (q {})) (ite (xor p q) (ite p {a} {b}) otherwise))",
                self.formula(yes)?,
                self.formula(no)?
            ))
        };
        match binding {
            Binding::Linear(e) => self.lin(e),
            Binding::Branch(yes, a, no, b) => branch(*yes, self.lin(a)?, *no, self.lin(b)?),
            Binding::Truth(yes, no) => branch(*yes, "1".into(), *no, "0".into()),
            Binding::Binary(op, a, b) => {
                Some(op.expression(&self.lin(a)?, &self.lin(b)?, "otherwise"))
            }
            Binding::Unsupported(..) => None,
        }
    }
}
