use crate::borrow::budget::{Exhausted, Limits};
use crate::{DiagCause, Owner, Report, UnitCx};
use word_ast::FnDecl;
use word_smt::Formula;

pub(crate) const PROOF_LIMITS: Limits = Limits {
    function: 16_777_216,
    obligation: 65_536,
};

pub(crate) fn query_work(facts: usize, goal: &Formula) -> usize {
    let mut cost = facts;
    let mut pending = vec![goal];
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
        self.emit_diag_structured(Report {
            code: "E_VERIFICATION_BUDGET",
            cause: DiagCause::SolverBudgetExceeded,
            owner: Owner { function: &f.name, crate_hint: &f.crate_name },
            span: &span,
            message: format!(
                "verification of `{}` exceeded the {scope} budget of {limit} work units while checking {obligation}",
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
