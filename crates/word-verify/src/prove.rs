use crate::confirm::Term;
use crate::float_order::{settle_ordered, without_float_constraints, FLOAT_ATOM};
use std::collections::BTreeSet;
use std::rc::Rc;
use word_smt::{prove_implication, Formula, LinExpr, ProveErr, SolverConfig};

use crate::enum_eq::link_payload_equalities;
use crate::facts::{Cone, Facts};
use crate::smt_bridge::formula_size;
use crate::state::VerifyState;
use crate::Verifier;

const INLINE_MEANING_LIMIT: usize = 32;

pub(crate) fn formula_vars<'f>(f: &'f Formula, out: &mut Vec<&'f str>) {
    match f {
        Formula::Le(e) => out.extend(e.coeffs.keys().map(String::as_str)),
        Formula::And(fs) | Formula::Or(fs) => fs.iter().for_each(|g| formula_vars(g, out)),
        Formula::Not(g) => formula_vars(g, out),
        Formula::True | Formula::False | Formula::Unknown(_) => {}
    }
}

pub(crate) fn same_formula(a: &Formula, b: &Formula) -> bool {
    match (a, b) {
        (Formula::True, Formula::True) | (Formula::False, Formula::False) => true,
        (Formula::Le(x), Formula::Le(y)) => x == y,
        (Formula::And(x), Formula::And(y)) | (Formula::Or(x), Formula::Or(y)) => {
            x.len() == y.len() && x.iter().zip(y).all(|(x, y)| same_formula(x, y))
        }
        (Formula::Not(x), Formula::Not(y)) => same_formula(x, y),
        _ => false,
    }
}

pub(crate) fn same_meaning(a: &(Formula, Formula), b: &(Formula, Formula)) -> bool {
    same_formula(&a.0, &b.0) && same_formula(&a.1, &b.1)
}

impl<'a> Verifier<'a> {
    pub(crate) fn fresh_bool(
        &mut self,
        st: &mut VerifyState,
        meaning: Option<(Formula, Formula)>,
    ) -> LinExpr {
        let name = st.fresh("cond");
        st.assume_bool_range(&name);
        if let Some((yes, no)) = meaning {
            if formula_size(&yes) + formula_size(&no) <= INLINE_MEANING_LIMIT {
                let meaning = Rc::new((yes, no));
                st.define(&name, Term::Truth(Rc::clone(&meaning)));
                st.bool_defs.insert(name.clone(), meaning);
            } else {
                self.named_bools += 1;
                let shared = format!("?bool{}", self.named_bools);
                st.assume_bool_range(&shared);
                let value = LinExpr::var(&shared);
                st.define(&shared, Term::Truth(Rc::new((yes.clone(), no.clone()))));
                self.definitions.insert(
                    shared.clone(),
                    Formula::Or(vec![
                        Formula::And(vec![Formula::eq(value.clone(), LinExpr::constant(1)), yes]),
                        Formula::And(vec![Formula::eq(value.clone(), LinExpr::constant(0)), no]),
                    ]),
                );
                st.equate(&name, value);
                st.bool_defs.insert(
                    name.clone(),
                    Rc::new((
                        Formula::eq(LinExpr::var(&shared), LinExpr::constant(1)),
                        Formula::eq(LinExpr::var(&shared), LinExpr::constant(0)),
                    )),
                );
            }
        }
        LinExpr::var(name)
    }

    fn referenced_definitions(&self, conds: &Facts, goal: &Formula) -> Vec<Formula> {
        let mut out = Vec::new();
        if self.definitions.is_empty() {
            return out;
        }
        let mut pending = Vec::new();
        conds
            .iter()
            .chain(std::iter::once(goal))
            .for_each(|f| formula_vars(f, &mut pending));
        let mut seen = BTreeSet::new();
        while let Some(var) = pending.pop() {
            if let Some(def) = self.definitions.get(var) {
                if seen.insert(var) {
                    formula_vars(def, &mut pending);
                    out.push(def.clone());
                }
            }
        }
        out
    }

    pub(crate) fn prove(&self, conds: &Facts, goal: &Formula) -> Result<(), ProveErr> {
        let Cone { facts, omitted } = if conds.len() > SolverConfig::default().coi_dead_branch_limit
        {
            conds.cone(goal, &self.definitions)
        } else {
            let mut facts = conds.to_vec();
            facts.extend(self.referenced_definitions(conds, goal));
            Cone {
                facts,
                omitted: false,
            }
        };
        let linked = link_payload_equalities(&facts, goal);
        let facts = linked.as_deref().unwrap_or(&facts);
        let settled = settle_ordered(facts, goal);
        let facts = settled.as_deref().unwrap_or(facts);
        if without_float_constraints(facts, goal)
            .is_some_and(|weaker| prove_implication(&weaker, goal).is_ok())
        {
            return Ok(());
        }
        match prove_implication(facts, goal) {
            Err(ProveErr::Counterexample(_)) if omitted => Err(ProveErr::Unknown(
                "COI discarded assumptions exceed dead-branch limit".to_string(),
            )),
            outcome => outcome,
        }
    }

    pub(crate) fn mentions_float_atom(&self, conds: &Facts, goal: &Formula) -> bool {
        std::iter::once(goal.clone())
            .chain(self.referenced_definitions(conds, goal))
            .any(|f| format!("{:?}", f).contains(FLOAT_ATOM))
    }
}
