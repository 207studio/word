use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::rc::Rc;
use word_smt::{Formula, LinExpr};

use crate::payload::PAYLOAD;
use crate::prove::{formula_vars, Definitions};
use crate::shared::Shared;

pub type Meaning = Rc<(Formula, Formula)>;

const GROUND: u32 = 0;
const NONE: u32 = u32::MAX;

#[derive(Debug, Clone)]
struct Names {
    ids: HashMap<Rc<str>, u32>,
    all: Vec<Rc<str>>,
}

impl Default for Names {
    fn default() -> Self {
        let ground: Rc<str> = Rc::from("");
        Self {
            ids: HashMap::from([(Rc::clone(&ground), GROUND)]),
            all: vec![ground],
        }
    }
}

impl Names {
    fn intern(&mut self, name: &str) -> u32 {
        let name = name.strip_suffix(PAYLOAD).unwrap_or(name);
        if let Some(id) = self.ids.get(name) {
            return *id;
        }
        let id = self.all.len() as u32;
        let name: Rc<str> = Rc::from(name);
        self.all.push(Rc::clone(&name));
        self.ids.insert(name, id);
        id
    }

    fn of(&mut self, f: &Formula) -> Vec<u32> {
        let mut vars = Vec::new();
        formula_vars(f, &mut vars);
        let mut ids: Vec<u32> = vars.into_iter().map(|v| self.intern(v)).collect();
        ids.sort_unstable();
        ids.dedup();
        if ids.is_empty() {
            ids.push(GROUND);
        }
        ids
    }
}

#[derive(Debug, Clone, Copy)]
struct Use {
    var: u32,
    previous: u32,
}

#[derive(Debug)]
struct Fact {
    formula: Formula,
    uses: Box<[Use]>,
}

#[derive(Debug, Clone, Default)]
pub struct Facts {
    pub terms: crate::confirm::TermTable,
    items: Shared<Vec<Rc<Fact>>>,
    latest: Shared<Vec<u32>>,
    names: Rc<RefCell<Names>>,
}

pub struct Cone {
    pub facts: Vec<Formula>,
    pub omitted: bool,
}

impl Extend<Formula> for Facts {
    fn extend<I: IntoIterator<Item = Formula>>(&mut self, facts: I) {
        facts.into_iter().for_each(|f| self.push(f));
    }
}

impl Facts {
    pub fn isolated(&self) -> Self {
        Self {
            terms: crate::confirm::Terms::isolated(&self.terms),
            items: self.items.clone(),
            latest: self.latest.clone(),
            names: Rc::new(RefCell::new(self.names.borrow().clone())),
        }
    }

    pub fn push(&mut self, formula: Formula) {
        let at = self.items.len() as u32;
        let vars = self.names.borrow_mut().of(&formula);
        let latest: &mut Vec<u32> = &mut self.latest;
        let uses = vars
            .into_iter()
            .map(|var| {
                let slot = var as usize;
                if latest.len() <= slot {
                    latest.resize(slot + 1, NONE);
                }
                Use {
                    var,
                    previous: std::mem::replace(&mut latest[slot], at),
                }
            })
            .collect();
        self.items.push(Rc::new(Fact { formula, uses }));
    }

    pub fn len(&self) -> usize {
        self.items.len()
    }

    pub fn is_empty(&self) -> bool {
        self.items.is_empty()
    }

    pub fn truncate(&mut self, len: usize) {
        while self.items.len() > len {
            if let Some(fact) = self.items.pop() {
                for used in fact.uses.iter() {
                    self.latest[used.var as usize] = used.previous;
                }
            }
        }
    }

    pub fn iter(&self) -> impl Iterator<Item = &Formula> {
        self.items.iter().map(|fact| &fact.formula)
    }

    pub fn to_vec(&self) -> Vec<Formula> {
        self.iter().cloned().collect()
    }

    pub fn cone_of_value(&self, value: &LinExpr) -> Cone {
        self.cone(&Formula::Le(value.clone()), &Definitions::new())
    }

    pub fn cone(&self, goal: &Formula, definitions: &Definitions) -> Cone {
        let mut names = self.names.borrow_mut();
        let items: &[Rc<Fact>] = &self.items;
        let mut queue = names.of(goal);
        queue.push(GROUND);
        let mut visited = HashSet::new();
        let mut included = BTreeSet::new();
        let mut defined = Vec::new();
        while let Some(var) = queue.pop() {
            if !visited.insert(var) {
                continue;
            }
            if !definitions.is_empty() {
                let name = Rc::clone(&names.all[var as usize]);
                if let Some(meaning) = definitions.get(&*name) {
                    queue.extend(names.of(meaning));
                    defined.push(meaning.clone());
                }
            }
            let mut at = self.latest.get(var as usize).copied().unwrap_or(NONE);
            while at != NONE {
                let uses = &items[at as usize].uses;
                if included.insert(at) {
                    queue.extend(uses.iter().map(|used| used.var));
                }
                at = uses
                    .binary_search_by_key(&var, |used| used.var)
                    .map_or(NONE, |i| uses[i].previous);
            }
        }
        let omitted = included.len() < items.len();
        let mut facts: Vec<Formula> = included
            .iter()
            .map(|at| items[*at as usize].formula.clone())
            .collect();
        facts.extend(defined);
        Cone { facts, omitted }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn trial_can_intern_and_truncate_while_entry_names_are_borrowed() {
        let mut entry = Facts::default();
        let x = LinExpr::var("x");
        let y = LinExpr::var("y");
        entry.push(Formula::Le(x.clone()));
        let mut trial = entry.isolated();
        {
            let _names = entry.names.borrow();
            trial.push(Formula::eq(x.clone(), y.clone()));
            assert_eq!(trial.cone_of_value(&y).facts.len(), 2);
            trial.truncate(0);
            assert!(trial.cone_of_value(&x).facts.is_empty());
        }
        assert_eq!(entry.cone_of_value(&x).facts.len(), 1);
        assert!(entry.cone_of_value(&y).facts.is_empty());
    }
}
