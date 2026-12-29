use crate::facts::Facts;
use crate::payload::link_payload_equalities;
use std::cell::{Cell, RefCell};
use std::collections::hash_map::Entry;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::rc::Rc;
use word_ast::ast::{BinOp, Param, Type};
use word_smt::{
    bounded::{cell_default_name, cell_name, Binding, Input, Theory},
    smtlib2::Arithmetic,
    Formula, LinExpr,
};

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
    LoopCells {
        elem: Type,
        len: LinExpr,
    },
    ContractCells {
        elem: Type,
        len: LinExpr,
    },
    Load {
        read: LinExpr,
        len: LinExpr,
        elem: Type,
    },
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
                (Slot::Load { .. }, term @ Term::Element { .. })
                | (Slot::Opaque | Slot::Known(Term::Input | Term::Contract | Term::Loop), term) => {
                    occupied.insert(Slot::Known(term));
                }
                _ => {
                    occupied.insert(Slot::Unusable);
                }
            },
        }
    }

    pub fn record_load(&mut self, name: &str, read: &LinExpr, len: LinExpr, elem: &Type) {
        if let Some(slot @ Slot::Opaque) = self.slots.get_mut(name) {
            *slot = Slot::Load {
                read: read.clone(),
                len,
                elem: elem.clone(),
            };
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

    pub fn record_loop_cells(&mut self, name: &str, elem: &Type, len: LinExpr) {
        if let Some(slot @ Slot::Opaque) = self.slots.get_mut(name) {
            *slot = Slot::LoopCells {
                elem: elem.clone(),
                len,
            };
        }
    }

    pub fn record_contract_cells(&mut self, name: &str, elem: &Type, len: LinExpr) {
        self.slots
            .entry(name.to_string())
            .and_modify(|slot| {
                if matches!(slot, Slot::Opaque) {
                    *slot = Slot::ContractCells {
                        elem: elem.clone(),
                        len: len.clone(),
                    };
                }
            })
            .or_insert_with(|| Slot::ContractCells {
                elem: elem.clone(),
                len,
            });
    }

    pub fn is_loop_slot(&self, name: &str) -> bool {
        matches!(
            self.slots.get(name),
            Some(Slot::Known(Term::Loop) | Slot::LoopCells { .. })
        )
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

    pub(crate) fn binding(&self, name: &str) -> Option<Binding<'_>> {
        let Slot::Known(term) = self.slots.get(name)? else {
            return None;
        };
        match term {
            Term::Linear(rhs) if name.contains('#') => Some(Binding::Linear(rhs)),
            Term::Branch(arms) => {
                let [(yes, a), (no, b)] = arms.as_slice() else {
                    return None;
                };
                (yes.facts.is_none() && no.facts.is_none()).then_some(Binding::Branch(
                    &yes.condition,
                    a,
                    &no.condition,
                    b,
                ))
            }
            Term::Truth(pair) => Some(Binding::Truth(&pair.0, &pair.1)),
            Term::Binary { op, lhs, rhs, ty } => {
                let Some((min, _)) = ty.int_bounds() else {
                    return Some(Binding::Unsupported(lhs, rhs));
                };
                let op = match op {
                    BinOp::Mul => Arithmetic::Product,
                    BinOp::Div => Arithmetic::Quotient { min },
                    BinOp::Mod => Arithmetic::Remainder { min },
                    _ => return Some(Binding::Unsupported(lhs, rhs)),
                };
                Some(Binding::Binary(op, lhs, rhs))
            }
            _ => None,
        }
    }

    pub fn implication_script(
        &self,
        facts: &Facts,
        definitions: &crate::Definitions,
        goal: &Formula,
        theory: &Theory,
    ) -> Option<String> {
        Some(
            self.implication_query(facts, definitions, goal, theory)?
                .script,
        )
    }

    pub fn implication_query(
        &self,
        facts: &Facts,
        definitions: &crate::Definitions,
        goal: &Formula,
        theory: &Theory,
    ) -> Option<word_smt::bounded::SmtQuery> {
        let mut assumptions = facts.to_vec();
        assumptions.extend(crate::prove::referenced_definitions(
            facts,
            definitions,
            goal,
        ));
        theory.implication_query(&assumptions, goal, |n| self.binding(n))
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
    theory: &'a Theory,
    fuel: Rc<Cell<usize>>,
    replay: Replay,
    read_contract: bool,
    read_loop: bool,
    values: HashMap<String, Option<i128>>,
    elements: HashMap<(String, i128), i128>,
}

impl<'a> Exact<'a> {
    fn new(candidate: Candidate<'a>, replay: Replay, theory: &'a Theory) -> Self {
        Self {
            candidate,
            replay,
            theory,
            fuel: Rc::new(Cell::new(word_smt::SolverConfig::default().fm_work_budget)),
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
            Some(Slot::Load { read, len, elem }) => {
                let at = self.lin(self.theory.read_index(read)?, depth + 1)?;
                if at < 0 || at >= self.lin(len, depth + 1)? {
                    return None;
                }
                checked_element(elem, self.lin(read, depth + 1)?)
            }
            Some(
                Slot::Opaque | Slot::Unusable | Slot::LoopCells { .. } | Slot::ContractCells { .. },
            ) => None,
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
                if self.candidate.terms.disturbed.contains(base) {
                    return None;
                }
                let array = format!("{base}.$cells");
                self.entry_cell(
                    &array,
                    at,
                    Some(len),
                    self.candidate.model.get(name).copied(),
                )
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
        if lin.coeffs.keys().any(|name| self.theory.is_atom(name)) {
            return self
                .theory
                .evaluate_linear(lin, &self.fuel.clone(), |input| {
                    self.theory_input(input, depth, false)
                });
        }
        lin.coeffs
            .iter()
            .try_fold(lin.constant, |sum, (name, coeff)| {
                sum.checked_add(self.value(name, depth)?.checked_mul(*coeff)?)
            })
    }

    fn theory_input(&mut self, input: Input<'_>, depth: usize, quantified: bool) -> Option<i128> {
        match input {
            Input::Scalar(n) => self.value(n, depth + 1),
            Input::Cell(array, k) => {
                if let Some(Slot::LoopCells { elem, len }) = self.candidate.terms.slots.get(array) {
                    if self.replay != Replay::All || k < 0 || k >= self.lin(len, depth + 1)? {
                        return None;
                    }
                    let value = checked_element(elem, self.cell_input(array, k)?)?;
                    self.read_loop = true;
                    return Some(value);
                }
                if let Some(Slot::ContractCells { elem, len }) =
                    self.candidate.terms.slots.get(array)
                {
                    if self.replay == Replay::Inputs || k < 0 || k >= self.lin(len, depth + 1)? {
                        return None;
                    }
                    let value = checked_element(elem, self.cell_input(array, k)?)?;
                    self.read_contract = true;
                    return Some(value);
                }
                self.entry_cell(array, k, None, quantified.then_some(0))
            }
        }
    }

    fn cell_input(&self, array: &str, index: i128) -> Option<i128> {
        let model = self.candidate.model;
        model
            .get(&cell_name(array, index))
            .or_else(|| model.get(&cell_default_name(array)))
            .copied()
    }

    fn entry_cell(
        &mut self,
        array: &str,
        index: i128,
        expected_len: Option<i128>,
        fallback: Option<i128>,
    ) -> Option<i128> {
        let base = array.strip_suffix(".$cells")?;
        let param = self.candidate.params.iter().find(|p| p.name == base)?;
        let (elem, len) = match &param.ty {
            Type::Array(elem, len) => (elem, *len as i128),
            Type::Slice(elem) if !self.candidate.terms.disturbed.contains(base) => {
                (elem, self.input(&format!("{base}.len"))?)
            }
            _ => return None,
        };
        if index < 0 || index >= len || expected_len.is_some_and(|n| n != len) {
            return None;
        }
        let value = checked_element(elem, self.cell_input(array, index).or(fallback)?)?;
        let actual = *self.elements.entry((base.into(), index)).or_insert(value);
        (actual == value).then_some(actual)
    }

    fn formula(&mut self, formula: &Formula, depth: usize) -> Option<bool> {
        match formula {
            Formula::True => Some(true),
            Formula::False => Some(false),
            Formula::Unknown(_) => None,
            Formula::Le(lin) if lin.coeffs.keys().any(|n| self.theory.is_atom(n)) => {
                let terms = self.candidate.terms;
                let quantified = self.theory.is_quantifier(lin);
                self.theory.evaluate_with(
                    formula,
                    &self.fuel.clone(),
                    |input| self.theory_input(input, depth, quantified),
                    |name| {
                        let Slot::Known(Term::Binary { op, lhs, rhs, ty }) =
                            terms.slots.get(name)?
                        else {
                            return None;
                        };
                        Some((lhs, rhs, move |a, b| apply(*op, a, b, ty)))
                    },
                )
            }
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

fn checked_element(elem: &Type, value: i128) -> Option<i128> {
    let (lo, hi) = if *elem == Type::Bool {
        (0, 1)
    } else {
        elem.int_bounds()?
    };
    (lo..=hi).contains(&value).then_some(value)
}

pub fn apply(op: BinOp, a: i128, b: i128, ty: &Type) -> Option<i128> {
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
    replay_with_theory(candidate, &Theory::default())
}

pub fn replay_with_theory(candidate: Candidate<'_>, theory: &Theory) -> WitnessClass {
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
    let mut exact = Exact::new(candidate, Replay::All, theory);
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
    for ((base, index), value) in &exact.elements {
        witness.insert(format!("{base}.[{index}]"), *value);
    }
    if !exact.read_contract && !exact.read_loop {
        return WitnessClass::Real(witness);
    }
    let projected = Candidate {
        model: &witness,
        ..candidate
    };
    let mut direct = Exact::new(projected, Replay::Inputs, theory);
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
        let mut contracts = Exact::new(projected, Replay::Contracts, theory);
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

#[cfg(test)]
mod tests_script;
