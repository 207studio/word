use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::rc::Rc;
use word_smt::{Formula, LinExpr};

use crate::enum_eq::PAYLOAD;
use crate::prove::formula_vars;
use crate::shared::Shared;

pub(crate) type Meaning = Rc<(Formula, Formula)>;

const GROUND: u32 = 0;
const NONE: u32 = u32::MAX;

#[derive(Debug)]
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
pub(crate) struct Facts {
    items: Shared<Vec<Rc<Fact>>>,
    latest: Shared<Vec<u32>>,
    names: Rc<RefCell<Names>>,
}

pub(crate) struct Cone {
    pub(crate) facts: Vec<Formula>,
    pub(crate) omitted: bool,
}

impl Extend<Formula> for Facts {
    fn extend<I: IntoIterator<Item = Formula>>(&mut self, facts: I) {
        facts.into_iter().for_each(|f| self.push(f));
    }
}

impl Facts {
    pub(crate) fn push(&mut self, formula: Formula) {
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

    pub(crate) fn len(&self) -> usize {
        self.items.len()
    }

    pub(crate) fn truncate(&mut self, len: usize) {
        while self.items.len() > len {
            if let Some(fact) = self.items.pop() {
                for used in fact.uses.iter() {
                    self.latest[used.var as usize] = used.previous;
                }
            }
        }
    }

    pub(crate) fn iter(&self) -> impl Iterator<Item = &Formula> {
        self.items.iter().map(|fact| &fact.formula)
    }

    pub(crate) fn to_vec(&self) -> Vec<Formula> {
        self.iter().cloned().collect()
    }

    pub(crate) fn cone_of_value(&self, value: &LinExpr) -> Cone {
        self.cone(&Formula::Le(value.clone()), &BTreeMap::new())
    }

    pub(crate) fn cone(&self, goal: &Formula, definitions: &BTreeMap<String, Formula>) -> Cone {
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
