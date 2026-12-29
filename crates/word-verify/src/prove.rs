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
        self.external_proof(conds, goal, reason, None)
    }

    pub(crate) fn external_proof(
        &self,
        conds: &Facts,
        goal: &Formula,
        reason: String,
        replay: Option<&dyn Fn(&crate::confirm::Model) -> bool>,
    ) -> Result<(), ProveErr> {
        use crate::options::SolverVerdict;
        if self.discovery.in_trial() || self.work.exhausted().is_some() {
            return Err(ProveErr::Unknown(reason));
        }
        match self.options.fallback(
            reason,
            &self.fresh_queries,
            || {
                conds.terms.borrow().implication_query(
                    conds,
                    &self.definitions,
                    goal,
                    &self.theory.borrow(),
                )
            },
            replay,
        ) {
            SolverVerdict::Proved => {
                self.used_z3.set(true);
                Ok(())
            }
            SolverVerdict::ConfirmedCounterexample(witness) => {
                Err(ProveErr::Counterexample(witness))
            }
            SolverVerdict::BudgetExceeded(detail) => Err(ProveErr::Unknown(detail)),
        }
    }

    pub(crate) fn prove_internal(&self, conds: &Facts, goal: &Formula) -> Result<(), ProveErr> {
        let span = self.facts.expr.map_or(self.work_span, |e| e.span);
        self.prove_at(conds, goal, span, "logical implication")
    }

    pub(crate) fn prove_at(
        &self,
        conds: &Facts,
        goal: &Formula,
        span: word_ast::Span,
        obligation: &'static str,
    ) -> Result<(), ProveErr> {
        if self.work.exhausted().is_some() {
            return Err(ProveErr::Unknown(
                "verification work budget exceeded".into(),
            ));
        }
        if !self.discovery_query() {
            return Err(ProveErr::Unknown("loop discovery budget".into()));
        }
        if !self
            .work
            .charge(span, obligation, crate::budget::query_work(conds, goal))
        {
            return Err(ProveErr::Unknown(
                "verification work budget exceeded".into(),
            ));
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

#[test]
fn quantified_fallback_records_only_unsat_as_a_proof() {
    let mut options = crate::ProofOptions::default();
    options.enable_z3();
    if options.solver_identity().is_none() {
        return;
    }
    let program = word_ast::ast::Program::default();
    let verifier = crate::Verifier::new(&program).with_options(&options);
    let cx = UnitCx::new(&verifier.frozen);
    let facts = Facts::default();
    let c = LinExpr::constant;
    let goal = {
        let mut t = cx.theory.borrow_mut();
        let name = t.binder();
        let i = LinExpr::var(&name);
        let square = t.scalar();
        facts.terms.borrow_mut().define(
            &square,
            Term::Binary {
                op: word_ast::ast::BinOp::Mul,
                lhs: i.clone(),
                rhs: i.clone(),
                ty: word_ast::ast::Type::I64,
            },
        );
        let init = t.repeat(c(0));
        let updated = t.store(&init, i.clone(), LinExpr::var(square));
        let choice = t.ite(Formula::gt(i.clone(), c(0)), &updated, &init);
        let read = t.select(&choice, i.clone());
        t.quantify(
            true,
            name,
            word_smt::bounded::Range {
                lower: c(0),
                upper: c(100),
                inclusive: true,
            },
            Formula::ge(read, i),
        )
    };
    assert!(matches!(
        cx.prove(&facts, &Formula::negation(goal.clone())),
        Err(ProveErr::Unknown(_))
    ));
    assert_eq!(options.solver_stats().unwrap().sat, 1);
    assert!(!options.used_z3() && !cx.used_z3.get());
    assert_eq!(cx.prove(&facts, &goal), Ok(()));
    assert_eq!(options.solver_stats().unwrap().unsat, 1);
    assert!(options.used_z3() && cx.used_z3.get());
}
