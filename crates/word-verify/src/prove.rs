use crate::confirm::Term;
use crate::facts::Facts;
use crate::smt_bridge::formula_size;
use crate::state::VerifyState;
use crate::UnitCx;
use std::rc::Rc;
use word_smt::{Formula, LinExpr, ProveErr, SolverConfig};
pub(crate) use word_verify_logic::prove::{formula_vars, same_formula, same_meaning};

const INLINE_MEANING_LIMIT: usize = 32;

impl<'a> UnitCx<'_, 'a> {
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

    pub(crate) fn prove(&self, conds: &Facts, goal: &Formula) -> Result<(), ProveErr> {
        match self.prove_internal(conds, goal) {
            Err(ProveErr::Unknown(reason)) => self.fallback(conds, goal, reason),
            other => other,
        }
    }

    pub(crate) fn fallback(
        &self,
        conds: &Facts,
        goal: &Formula,
        reason: String,
    ) -> Result<(), ProveErr> {
        if self.discovery.in_trial() {
            return Err(ProveErr::Unknown(reason));
        }
        self.options.fallback(reason, &self.fresh_queries, || {
            conds
                .terms
                .borrow()
                .implication_script(conds, &self.definitions, goal)
        })?;
        self.used_z3.set(true);
        Ok(())
    }

    pub(crate) fn prove_internal(&self, conds: &Facts, goal: &Formula) -> Result<(), ProveErr> {
        if !self.discovery_query() {
            return Err(ProveErr::Unknown("loop discovery budget".into()));
        }
        self.fresh_queries.set(self.fresh_queries.get() + 1);
        let config = SolverConfig::default();
        let outcome = word_verify_logic::prove(conds, &self.definitions, goal, &config);
        if outcome.is_ok() || self.theory.borrow().is_empty() {
            outcome
        } else {
            let bounded = word_verify_logic::prove::bounded(
                conds,
                &self.definitions,
                goal,
                config,
                &self.theory.borrow(),
            );
            if bounded.is_some() {
                self.fresh_queries.set(self.fresh_queries.get() + 1);
            }
            bounded.unwrap_or(outcome)
        }
    }

    pub(crate) fn mentions_float_atom(&self, conds: &Facts, goal: &Formula) -> bool {
        word_verify_logic::prove::mentions_float_atom(conds, &self.definitions, goal)
    }
}
