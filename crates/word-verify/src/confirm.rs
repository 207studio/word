use std::cell::RefCell;
use std::collections::hash_map::Entry;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::rc::Rc;
use word_ast::ast::{BinOp, Param, Type};
use word_smt::{Formula, LinExpr};

const MAX_TERM_DEPTH: usize = 128;

#[derive(Debug, Clone)]
pub(crate) enum Term {
    Input,
    Linear(LinExpr),
    Binary { op: BinOp, lhs: LinExpr, rhs: LinExpr, ty: Type },
    Element { base: String, index: LinExpr, len: LinExpr },
    Truth(Rc<(Formula, Formula)>),
    Branch(Vec<(Rc<Formula>, LinExpr)>),
}

#[derive(Debug)]
enum Slot {
    Opaque,
    Known(Term),
    Unusable,
}

#[derive(Debug, Default)]
pub(crate) struct Terms {
    slots: HashMap<String, Slot>,
    disturbed: HashSet<String>,
    lost_assumption: bool,
    havocking: bool,
}

pub(crate) type TermTable = Rc<RefCell<Terms>>;
pub(crate) type Range = (LinExpr, i128, i128);
pub(crate) type Model = BTreeMap<String, i128>;

impl Terms {
    pub(crate) fn issue(&mut self, name: &str) {
        let fresh = if self.havocking { Slot::Known(Term::Input) } else { Slot::Opaque };
        self.slots
            .entry(name.to_string())
            .and_modify(|slot| *slot = Slot::Unusable)
            .or_insert(fresh);
    }

    pub(crate) fn set_havocking(&mut self, havocking: bool) {
        self.havocking = havocking;
    }

    pub(crate) fn define(&mut self, name: &str, term: Term) {
        match self.slots.entry(name.to_string()) {
            Entry::Vacant(vacant) => {
                vacant.insert(Slot::Known(term));
            }
            Entry::Occupied(mut occupied) => match (occupied.get(), term) {
                (Slot::Opaque | Slot::Known(Term::Input), term) => {
                    occupied.insert(Slot::Known(term));
                }
                (Slot::Known(_), Term::Input) => {}
                _ => {
                    occupied.insert(Slot::Unusable);
                }
            },
        }
    }

    pub(crate) fn forget(&mut self, name: &str) {
        self.slots.insert(name.to_string(), Slot::Unusable);
    }

    pub(crate) fn alias_of(&self, name: &str) -> Option<LinExpr> {
        match self.slots.get(name) {
            Some(Slot::Known(Term::Linear(value))) => Some(value.clone()),
            _ => None,
        }
    }

    pub(crate) fn binary_of(&self, name: &str) -> Option<(BinOp, LinExpr, LinExpr, Type)> {
        match self.slots.get(name) {
            Some(Slot::Known(Term::Binary { op, lhs, rhs, ty })) => Some((*op, lhs.clone(), rhs.clone(), ty.clone())),
            _ => None,
        }
    }

    pub(crate) fn lose_assumption(&mut self) {
        self.lost_assumption = true;
    }

    pub(crate) fn disturb(&mut self, base: &str) {
        self.disturbed.insert(base.to_string());
    }
}

#[derive(Clone, Copy)]
pub(crate) struct Candidate<'a> {
    pub(crate) terms: &'a Terms,
    pub(crate) params: &'a [Param],
    pub(crate) model: &'a Model,
}

struct Exact<'a> {
    candidate: Candidate<'a>,
    fall_back_to_model: bool,
    values: HashMap<String, Option<i128>>,
    elements: HashMap<(String, i128), i128>,
}

impl<'a> Exact<'a> {
    fn new(candidate: Candidate<'a>, fall_back_to_model: bool) -> Self {
        Self { candidate, fall_back_to_model, values: HashMap::new(), elements: HashMap::new() }
    }

    fn input(&self, name: &str) -> Option<i128> {
        let value = self.candidate.model.get(name).copied().unwrap_or(0);
        (value >= i64::MIN as i128 && value <= u64::MAX as i128).then_some(value)
    }

    fn names_a_parameter(&self, name: &str) -> bool {
        if name.contains(['#', '?', ':']) {
            return false;
        }
        let path = name.trim_end_matches(crate::enum_eq::PAYLOAD);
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
            None => self.names_a_parameter(name).then(|| self.input(name)).flatten(),
        };
        let value = match exact {
            None if self.fall_back_to_model => self.candidate.model.get(name).copied(),
            exact => exact,
        };
        self.values.insert(name.to_string(), value);
        value
    }

    fn term(&mut self, name: &str, term: &Term, depth: usize) -> Option<i128> {
        match term {
            Term::Input => self.input(name),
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
                let (_, value) = arms.iter().find(|(guard, _)| self.formula(guard, depth) == Some(true))?;
                self.lin(value, depth)
            }
        }
    }

    fn lin(&mut self, lin: &LinExpr, depth: usize) -> Option<i128> {
        lin.coeffs.iter().try_fold(lin.constant, |sum, (name, coeff)| {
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
    let shift = || u32::try_from(b).ok().filter(|k| ty.bit_width().is_some_and(|w| *k < w) && a >= 0);
    let traps = b == 0 || (lo < 0 && a == lo && b == -1);
    let result = match op {
        BinOp::Mul => a.checked_mul(b),
        BinOp::Div if !traps => a.checked_div(b),
        BinOp::Mod if !traps => a.checked_rem(b),
        BinOp::BitAnd if fits(b) => Some(a & b),
        BinOp::BitOr if fits(b) => Some(a | b),
        BinOp::BitXor if fits(b) => Some(a ^ b),
        BinOp::Shl => shift().and_then(|k| a.checked_mul(1i128.checked_shl(k)?)),
        BinOp::Shr => shift().map(|k| a >> k),
        _ => None,
    };
    result.filter(|v| fits(*v))
}

pub(crate) fn falsifying_witness(
    candidate: Candidate<'_>,
    assumptions: &[Formula],
    ranges: &[Range],
    goal: &Formula,
) -> Option<Model> {
    if candidate.terms.lost_assumption {
        return None;
    }
    let mut exact = Exact::new(candidate, false);
    let assumed = assumptions.iter().all(|fact| exact.formula(fact, 0) == Some(true));
    let in_range = assumed
        && ranges
            .iter()
            .all(|(lin, lo, hi)| exact.lin(lin, 0).is_some_and(|v| v >= *lo && v <= *hi));
    if !in_range || exact.formula(goal, 0) != Some(false) {
        return None;
    }
    let mut witness = candidate.model.clone();
    witness.extend(exact.values.into_iter().filter_map(|(name, value)| Some((name, value?))));
    Some(witness)
}

pub(crate) fn model_satisfies(candidate: Candidate<'_>, goal: &Formula) -> bool {
    Exact::new(candidate, true).formula(goal, 0) == Some(true)
}
