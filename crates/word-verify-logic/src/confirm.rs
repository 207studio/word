use crate::facts::Facts;
use crate::payload::link_payload_equalities;
use std::cell::RefCell;
use std::collections::hash_map::Entry;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::rc::Rc;
use word_ast::ast::{BinOp, Param, Type};
use word_smt::{Formula, LinExpr};

const MAX_TERM_DEPTH: usize = 128;

#[derive(Debug)]
pub struct Guard {
    pub condition: Formula,
    pub facts: Option<Formula>,
}

#[derive(Debug, Clone)]
pub enum Term {
    Input,
    Contract,
    Loop,
    Linear(LinExpr),
    Binary {
        op: BinOp,
        lhs: LinExpr,
        rhs: LinExpr,
        ty: Type,
    },
    Element {
        base: String,
        index: LinExpr,
        len: LinExpr,
    },
    Truth(Rc<(Formula, Formula)>),
    Branch(Vec<(Rc<Guard>, LinExpr)>),
}

#[derive(Debug, Clone)]
enum Slot {
    Opaque,
    Known(Term),
    Unusable,
}

#[derive(Debug, Clone, Default)]
pub struct Terms {
    slots: HashMap<String, Slot>,
    disturbed: HashSet<String>,
    lost_assumption: bool,
    havocking: bool,
}

pub type TermTable = Rc<RefCell<Terms>>;
pub type Range = (LinExpr, i128, i128);
pub type Model = BTreeMap<String, i128>;

impl Terms {
    pub fn isolated(table: &TermTable) -> TermTable {
        Rc::new(RefCell::new(table.borrow().clone()))
    }

    pub fn issue(&mut self, name: &str) {
        let fresh = if self.havocking {
            Slot::Known(Term::Contract)
        } else {
            Slot::Opaque
        };
        self.slots
            .entry(name.to_string())
            .and_modify(|slot| *slot = Slot::Unusable)
            .or_insert(fresh);
    }

    pub fn set_havocking(&mut self, havocking: bool) {
        self.havocking = havocking;
    }

    pub fn define(&mut self, name: &str, term: Term) {
        match self.slots.entry(name.to_string()) {
            Entry::Vacant(vacant) => {
                vacant.insert(Slot::Known(term));
            }
            Entry::Occupied(mut occupied) => match (occupied.get(), term) {
                (Slot::Known(_), Term::Input) => {}
                (Slot::Opaque | Slot::Known(Term::Input | Term::Contract | Term::Loop), term) => {
                    occupied.insert(Slot::Known(term));
                }
                _ => {
                    occupied.insert(Slot::Unusable);
                }
            },
        }
    }

    pub fn record_element(&mut self, symbol: &str, base: &str, index: LinExpr, len: LinExpr) {
        self.slots.entry(symbol.into()).or_insert_with(|| {
            Slot::Known(Term::Element {
                base: base.into(),
                index,
                len,
            })
        });
    }

    pub fn forget(&mut self, name: &str) {
        self.slots.insert(name.to_string(), Slot::Unusable);
    }

    pub fn alias_of(&self, name: &str) -> Option<LinExpr> {
        match self.slots.get(name) {
            Some(Slot::Known(Term::Linear(value))) => Some(value.clone()),
            _ => None,
        }
    }

    pub fn binary_of(&self, name: &str) -> Option<(BinOp, LinExpr, LinExpr, Type)> {
        match self.slots.get(name) {
            Some(Slot::Known(Term::Binary { op, lhs, rhs, ty })) => {
                Some((*op, lhs.clone(), rhs.clone(), ty.clone()))
            }
            _ => None,
        }
    }

    pub fn implication_script(
        &self,
        facts: &Facts,
        definitions: &crate::Definitions,
        goal: &Formula,
    ) -> Option<String> {
        use word_smt::smtlib2::{arithmetic_implication_script, Arithmetic, Equation};

        let mut assumptions = facts.to_vec();
        let mut pending = goal.vars();
        for fact in &assumptions {
            pending.extend(fact.vars());
        }
        let mut seen = HashSet::new();
        let mut equations = Vec::new();
        while let Some(name) = pending.pop_first() {
            if !seen.insert(name.clone()) {
                continue;
            }
            let relation = if let Some(def) = definitions.get(&name) {
                def.clone()
            } else {
                let Some(Slot::Known(term)) = self.slots.get(&name) else {
                    continue;
                };
                let value = LinExpr::var(&name);
                match term {
                    Term::Linear(rhs) if name.contains('#') => Formula::eq(value, rhs.clone()),
                    Term::Branch(arms) => {
                        let [(yes, a), (no, b)] = arms.as_slice() else {
                            continue;
                        };
                        if yes.facts.is_some() || no.facts.is_some() {
                            continue;
                        }
                        Formula::Or(vec![
                            Formula::And(vec![
                                yes.condition.clone(),
                                Formula::eq(value.clone(), a.clone()),
                            ]),
                            Formula::And(vec![no.condition.clone(), Formula::eq(value, b.clone())]),
                            Formula::Not(Box::new(Formula::Or(vec![
                                yes.condition.clone(),
                                no.condition.clone(),
                            ]))),
                        ])
                    }
                    Term::Binary { op, lhs, rhs, ty } => {
                        let op = match op {
                            BinOp::Mul => Arithmetic::Product,
                            BinOp::Div => Arithmetic::Quotient {
                                min: ty.int_bounds()?.0,
                            },
                            BinOp::Mod => Arithmetic::Remainder {
                                min: ty.int_bounds()?.0,
                            },
                            _ => continue,
                        };
                        pending.extend(lhs.coeffs.keys().cloned());
                        pending.extend(rhs.coeffs.keys().cloned());
                        equations.push(Equation {
                            name,
                            op,
                            lhs: lhs.clone(),
                            rhs: rhs.clone(),
                        });
                        continue;
                    }
                    _ => continue,
                }
            };
            pending.extend(relation.vars());
            assumptions.push(relation);
        }
        arithmetic_implication_script(&assumptions, goal, &equations)
    }

    pub fn lose_assumption(&mut self) {
        self.lost_assumption = true;
    }

    pub fn disturb(&mut self, base: &str) {
        self.disturbed.insert(base.to_string());
    }
}

#[derive(Clone, Copy)]
pub struct Candidate<'a> {
    pub terms: &'a Terms,
    pub params: &'a [Param],
    pub model: &'a Model,
    pub facts: &'a Facts,
    pub ranges: &'a [Range],
    pub guards: &'a [Formula],
    pub goal: &'a Formula,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Replay {
    Inputs,
    Contracts,
    All,
}

struct Exact<'a> {
    candidate: Candidate<'a>,
    replay: Replay,
    read_contract: bool,
    read_loop: bool,
    values: HashMap<String, Option<i128>>,
    elements: HashMap<(String, i128), i128>,
}

impl<'a> Exact<'a> {
    fn new(candidate: Candidate<'a>, replay: Replay) -> Self {
        Self {
            candidate,
            replay,
            read_contract: false,
            read_loop: false,
            values: HashMap::new(),
            elements: HashMap::new(),
        }
    }

    fn input(&self, name: &str) -> Option<i128> {
        let value = self.candidate.model.get(name).copied().unwrap_or(0);
        (value >= i64::MIN as i128 && value <= u64::MAX as i128).then_some(value)
    }

    fn names_a_parameter(&self, name: &str) -> bool {
        if name.contains(['#', '?', ':']) {
            return false;
        }
        let path = name.trim_end_matches(crate::payload::PAYLOAD);
        let root = path.split('.').next().unwrap_or(path);
        self.candidate.params.iter().any(|p| p.name == root)
    }

    fn value(&mut self, name: &str, depth: usize) -> Option<i128> {
        if let Some(known) = self.values.get(name) {
            return *known;
        }
        if depth > MAX_TERM_DEPTH {
            return None;
        }
        self.values.insert(name.to_string(), None);
        let terms = self.candidate.terms;
        let exact = match terms.slots.get(name) {
            Some(Slot::Known(term)) => self.term(name, term, depth + 1),
            Some(Slot::Opaque | Slot::Unusable) => None,
            None => self
                .names_a_parameter(name)
                .then(|| self.input(name))
                .flatten(),
        };
        self.values.insert(name.to_string(), exact);
        exact
    }

    fn term(&mut self, name: &str, term: &Term, depth: usize) -> Option<i128> {
        match term {
            Term::Input => self.input(name),
            Term::Contract => {
                self.read_contract = true;
                if self.replay == Replay::Inputs {
                    None
                } else {
                    self.input(name)
                }
            }
            Term::Loop => {
                self.read_loop = true;
                if self.replay == Replay::All {
                    self.input(name)
                } else {
                    None
                }
            }
            Term::Linear(lin) => self.lin(lin, depth),
            Term::Binary { op, lhs, rhs, ty } => {
                let a = self.lin(lhs, depth)?;
                let b = self.lin(rhs, depth)?;
                apply(*op, a, b, ty)
            }
            Term::Element { base, index, len } => {
                let at = self.lin(index, depth)?;
                let len = self.lin(len, depth)?;
                if at < 0 || at >= len || self.candidate.terms.disturbed.contains(base) {
                    return None;
                }
                let fresh = self.input(name)?;
                Some(*self.elements.entry((base.clone(), at)).or_insert(fresh))
            }
            Term::Truth(meaning) => {
                if self.formula(&meaning.0, depth) == Some(true) {
                    Some(1)
                } else {
                    (self.formula(&meaning.1, depth) == Some(true)).then_some(0)
                }
            }
            Term::Branch(arms) => {
                let (_, value) = arms.iter().find(|(guard, _)| {
                    let test = match self.replay {
                        Replay::Inputs => &guard.condition,
                        _ => guard.facts.as_ref().unwrap_or(&guard.condition),
                    };
                    self.formula(test, depth) == Some(true)
                })?;
                self.lin(value, depth)
            }
        }
    }

    fn lin(&mut self, lin: &LinExpr, depth: usize) -> Option<i128> {
        lin.coeffs
            .iter()
            .try_fold(lin.constant, |sum, (name, coeff)| {
                sum.checked_add(self.value(name, depth)?.checked_mul(*coeff)?)
            })
    }

    fn formula(&mut self, formula: &Formula, depth: usize) -> Option<bool> {
        match formula {
            Formula::True => Some(true),
            Formula::False => Some(false),
            Formula::Unknown(_) => None,
            Formula::Le(lin) => self.lin(lin, depth).map(|v| v <= 0),
            Formula::Not(inner) => self.formula(inner, depth).map(|v| !v),
            Formula::And(parts) => self.junction(parts, false, depth),
            Formula::Or(parts) => self.junction(parts, true, depth),
        }
    }

    fn falsifies(&mut self, guards: &[Formula], goal: &Formula) -> bool {
        guards.iter().all(|g| self.formula(g, 0) == Some(true))
            && self.formula(goal, 0) == Some(false)
    }

    fn junction(&mut self, parts: &[Formula], decisive: bool, depth: usize) -> Option<bool> {
        let mut undecided = false;
        for part in parts {
            match self.formula(part, depth) {
                Some(v) if v == decisive => return Some(decisive),
                Some(_) => {}
                None => undecided = true,
            }
        }
        (!undecided).then_some(!decisive)
    }
}

fn apply(op: BinOp, a: i128, b: i128, ty: &Type) -> Option<i128> {
    let (lo, hi) = ty.int_bounds()?;
    let fits = |v: i128| v >= lo && v <= hi;
    if !fits(a) {
        return None;
    }
    let shift = || {
        u32::try_from(b)
            .ok()
            .filter(|k| ty.bit_width().is_some_and(|w| *k < w))
    };
    let traps = b == 0 || (lo < 0 && a == lo && b == -1);
    let result = match op {
        BinOp::Mul => a.checked_mul(b),
        BinOp::Div if !traps => a.checked_div(b),
        BinOp::Mod if !traps => a.checked_rem(b),
        BinOp::BitAnd if fits(b) => Some(a & b),
        BinOp::BitOr if fits(b) => Some(a | b),
        BinOp::BitXor if fits(b) => Some(a ^ b),
        BinOp::Shl if a >= 0 => shift().and_then(|k| a.checked_mul(1i128.checked_shl(k)?)),
        BinOp::Shr => shift().map(|k| a >> k),
        _ => None,
    };
    result.filter(|v| fits(*v))
}

#[derive(Debug, PartialEq, Eq)]
pub enum WitnessClass {
    Real(Model),
    Contract(Model),
    Loop(Model),
    Unconfirmed,
}

pub fn replay(candidate: Candidate<'_>) -> WitnessClass {
    if candidate.terms.lost_assumption {
        return WitnessClass::Unconfirmed;
    }
    let Candidate {
        facts,
        ranges,
        guards,
        goal,
        ..
    } = candidate;
    let facts = facts.to_vec();
    let assumptions = link_payload_equalities(&facts, goal).unwrap_or(facts);
    let mut exact = Exact::new(candidate, Replay::All);
    let assumed = assumptions
        .iter()
        .all(|fact| exact.formula(fact, 0) == Some(true));
    let in_range = assumed
        && ranges
            .iter()
            .all(|(lin, lo, hi)| exact.lin(lin, 0).is_some_and(|v| v >= *lo && v <= *hi));
    if !in_range || !exact.falsifies(guards, goal) {
        return WitnessClass::Unconfirmed;
    }
    let mut witness = candidate.model.clone();
    witness.extend(
        exact
            .values
            .into_iter()
            .filter_map(|(name, value)| Some((name, value?))),
    );
    if !exact.read_contract && !exact.read_loop {
        return WitnessClass::Real(witness);
    }
    let projected = Candidate {
        model: &witness,
        ..candidate
    };
    let mut direct = Exact::new(projected, Replay::Inputs);
    direct.elements = exact.elements;
    if assumptions
        .iter()
        .any(|fact| direct.formula(fact, 0) == Some(false))
    {
        return WitnessClass::Unconfirmed;
    }
    if direct.falsifies(guards, goal) {
        return WitnessClass::Real(witness);
    }
    if exact.read_loop {
        let mut contracts = Exact::new(projected, Replay::Contracts);
        contracts.elements = direct.elements;
        if !exact.read_contract || !contracts.falsifies(guards, goal) {
            return WitnessClass::Loop(witness);
        }
    }
    WitnessClass::Contract(witness)
}

#[test]
fn shr_matches_floor_division_for_every_valid_count() {
    for (width, signed, unsigned) in [
        (8, Type::I8, Type::U8),
        (16, Type::I16, Type::U16),
        (32, Type::I32, Type::U32),
        (64, Type::I64, Type::U64),
    ] {
        let high = 1i128 << (width - 1);
        for (ty, values) in [
            (signed, [-high, -high + 1, -3, -1, 0, high - 1]),
            (unsigned, [0, 1, high - 1, high, high + 1, 2 * high - 1]),
        ] {
            for count in 0..width {
                for value in values {
                    assert_eq!(
                        apply(BinOp::Shr, value, count, &ty),
                        Some(value.div_euclid(1i128 << count)),
                        "{ty:?}: {value} >> {count}"
                    );
                }
            }
            for count in [-1, width, width + 1, 1i128 << 32] {
                assert_eq!(apply(BinOp::Shr, 1, count, &ty), None, "{ty:?}: {count}");
            }
        }
    }
}
