use crate::borrow::budget::{Budget, Exhausted, Limits};
use crate::{DiagCause, Owner, Report, UnitCx};
use std::cell::Cell;
use std::time::{Duration, Instant};
use word_ast::FnDecl;
use word_smt::Formula;

pub(crate) const PROOF_LIMITS: Limits = Limits {
    function: 16_777_216,
    obligation: 65_536,
};

const FUNCTION_SECONDS: usize = 90;

pub(crate) struct WorkBudget {
    work: Budget,
    start: Instant,
    timeout: Cell<Option<Exhausted>>,
}

impl WorkBudget {
    pub(crate) fn new(limits: Limits) -> Self {
        Self {
            work: Budget::new(limits),
            start: Instant::now(),
            timeout: Cell::new(None),
        }
    }

    pub(crate) fn exhausted(&self) -> Option<Exhausted> {
        self.work.exhausted().or(self.timeout.get())
    }

    pub(crate) fn charge(
        &self,
        span: word_ast::Span,
        obligation: &'static str,
        units: usize,
    ) -> bool {
        if self.exhausted().is_some() {
            return false;
        }
        if self.start.elapsed() >= Duration::from_secs(FUNCTION_SECONDS as u64) {
            self.timeout.set(Some(Exhausted {
                span,
                obligation,
                scope: "elapsed time",
                limit: FUNCTION_SECONDS,
            }));
            return false;
        }
        self.work.charge(span, obligation, units)
    }
}

pub(crate) fn query_work(facts: &crate::facts::Facts, goal: &Formula) -> usize {
    if facts.len() >= PROOF_LIMITS.obligation {
        return PROOF_LIMITS.obligation + 1;
    }
    let mut cost = 0usize;
    let mut pending: Vec<_> = facts.iter().chain([goal]).collect();
    while let Some(formula) = pending.pop() {
        cost = cost.saturating_add(1);
        match formula {
            Formula::And(parts) | Formula::Or(parts) => {
                if cost.saturating_add(parts.len()) > PROOF_LIMITS.obligation {
                    return PROOF_LIMITS.obligation + 1;
                }
                pending.extend(parts);
            }
            Formula::Not(inner) => pending.push(inner),
            Formula::Le(linear) => cost = cost.saturating_add(linear.coeffs.len()),
            _ => {}
        }
        if cost > PROOF_LIMITS.obligation {
            break;
        }
    }
    cost
}

impl UnitCx<'_, '_> {
    pub(crate) fn report_limit(&mut self, f: &FnDecl, stop: Exhausted) {
        let Exhausted {
            span,
            obligation,
            scope,
            limit,
        } = stop;
        let units = if scope == "elapsed time" {
            "seconds"
        } else {
            "work units"
        };
        self.emit_diag_structured(Report {
            code: "E_VERIFY_BUDGET",
            cause: DiagCause::SolverBudgetExceeded,
            owner: Owner { function: &f.name, crate_hint: &f.crate_name },
            span: &span,
            message: format!(
                "verification of `{}` exceeded the {scope} budget of {limit} {units} while checking {obligation}",
                f.name
            ),
            violated_contract: Some(obligation.to_owned()),
            counterexample: None,
            known: Vec::new(),
            missing: Some(format!("proof of {obligation}")),
            hint: "split this function into smaller verified helpers or simplify the obligation".into(),
        });
    }
}
