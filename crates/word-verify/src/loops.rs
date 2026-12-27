use std::collections::HashSet;
use word_ast::ast::*;
use word_smt::{Formula, LinExpr};

use crate::own::children;
use crate::state::VerifyState;

fn is_var(e: &Expr, prefix: &str) -> bool {
    matches!(&e.kind, ExprKind::Var(n) if n.starts_with(prefix))
}

fn is_last_iteration_test(e: &Expr, counter: &str) -> bool {
    matches!(&e.kind, ExprKind::BinOp(BinOp::Ge, v, h)
        if matches!(&v.kind, ExprKind::Var(n) if n == counter) && is_var(h, "__for_hi_"))
}

fn expr_breaks(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::IfExpr {
            cond,
            then_body,
            else_body,
        } => expr_breaks(cond) || stmts_break(then_body) || stmts_break(else_body),
        ExprKind::MatchExpr { scrutinee, arms } => {
            expr_breaks(scrutinee) || arms.iter().any(|a| stmts_break(&a.body))
        }
        _ => children(e).into_iter().any(expr_breaks),
    }
}

fn stmts_break(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|s| match &s.kind {
        StmtKind::Break => true,
        StmtKind::While {
            test_prefix, cond, ..
        } => stmts_break(test_prefix) || expr_breaks(cond),
        StmtKind::If {
            cond,
            then_body,
            else_body,
        } => expr_breaks(cond) || stmts_break(then_body) || stmts_break(else_body),
        StmtKind::Match { scrutinee, arms }
        | StmtKind::LetMatch {
            scrutinee, arms, ..
        } => expr_breaks(scrutinee) || arms.iter().any(|a| stmts_break(&a.body)),
        StmtKind::GhostLet { value, .. }
        | StmtKind::Let { value, .. }
        | StmtKind::Assign { value, .. }
        | StmtKind::FieldAssign { value, .. }
        | StmtKind::Return(value)
        | StmtKind::Expr(value) => expr_breaks(value),
        StmtKind::PlaceAssign {
            target: index,
            value,
        }
        | StmtKind::IndexAssign { index, value, .. } => expr_breaks(index) || expr_breaks(value),
        StmtKind::Continue | StmtKind::Transition { .. } | StmtKind::Consume { .. } => false,
    })
}

pub(crate) struct BottomExit<'a> {
    pub(crate) prefix: &'a [Stmt],
    pub(crate) exit: &'a Expr,
    pub(crate) step: &'a Stmt,
}

pub(crate) fn bottom_exit<'a>(cond: &Expr, body: &'a [Stmt]) -> Option<BottomExit<'a>> {
    let [prefix @ .., test, step] = body else {
        return None;
    };
    if !matches!(cond.kind, ExprKind::Bool(true)) {
        return None;
    }
    let StmtKind::If {
        cond: exit,
        then_body,
        else_body,
    } = &test.kind
    else {
        return None;
    };
    if !else_body.is_empty()
        || !matches!(
            then_body.as_slice(),
            [Stmt {
                kind: StmtKind::Break,
                ..
            }]
        )
    {
        return None;
    }
    let StmtKind::Assign { name, value } = &step.kind else {
        return None;
    };
    let ExprKind::BinOp(BinOp::Add, v, one) = &value.kind else {
        return None;
    };
    if !matches!(&v.kind, ExprKind::Var(n) if n == name) || !matches!(one.kind, ExprKind::Int(1)) {
        return None;
    }
    let shaped = match &exit.kind {
        ExprKind::BinOp(BinOp::Or, broke, test) => {
            is_var(broke, "__for_broke_") && is_last_iteration_test(test, name)
        }
        _ => is_last_iteration_test(exit, name),
    };
    (shaped && !stmts_break(prefix)).then_some(BottomExit { prefix, exit, step })
}

fn entry_constraints<'a>(fact: &'a Formula, known: &mut HashSet<&'a LinExpr>) {
    match fact {
        Formula::Le(e) => {
            known.insert(e);
        }
        Formula::And(parts) => {
            for part in parts {
                entry_constraints(part, known);
            }
        }
        Formula::Or(parts) if parts.len() == 1 => entry_constraints(&parts[0], known),
        _ => {}
    }
}

fn excluded_on_entry(fact: &Formula, known: &HashSet<&LinExpr>) -> bool {
    match fact {
        Formula::False => true,
        Formula::Le(e) => e.as_const().map_or_else(
            || {
                LinExpr::constant(1)
                    .checked_sub(e)
                    .is_some_and(|opposite| known.contains(&opposite))
            },
            |n| n > 0,
        ),
        Formula::And(parts) => parts.iter().any(|p| excluded_on_entry(p, known)),
        _ => false,
    }
}

fn simplify_entry_fact(fact: &Formula, known: &HashSet<&LinExpr>) -> Option<Formula> {
    let Formula::Or(parts) = fact else {
        return None;
    };
    if parts.iter().any(|p| {
        matches!(p, Formula::True)
            || matches!(p, Formula::Le(e) if e.as_const().is_some_and(|n| n <= 0))
    }) {
        return Some(Formula::True);
    }
    let mut live = parts.iter().filter(|p| !excluded_on_entry(p, known));
    match (live.next(), live.next()) {
        (None, _) => Some(Formula::False),
        (Some(only), None) => Some(only.clone()),
        _ => None,
    }
}

impl VerifyState {
    pub(crate) fn simplify_loop_entry(&mut self) {
        let previous = self.path_conds.clone();
        let Some(start) = previous.iter().position(|f| matches!(f, Formula::Or(_))) else {
            return;
        };
        let mut known = HashSet::new();
        for fact in previous.iter() {
            entry_constraints(fact, &mut known);
        }
        let mut facts = previous.iter().enumerate().skip(start);
        if let Some((index, reduced)) =
            facts.find_map(|(index, f)| simplify_entry_fact(f, &known).map(|fact| (index, fact)))
        {
            self.path_conds.truncate(index);
            self.path_conds.push(reduced);
            self.path_conds.extend(
                facts.map(|(_, f)| simplify_entry_fact(f, &known).unwrap_or_else(|| f.clone())),
            );
        }
    }

    pub(crate) fn drop_scoped_locals(&mut self, outer: &HashSet<String>) {
        let locals: Vec<String> = self
            .var_types
            .keys()
            .filter(|k| !outer.contains(*k))
            .cloned()
            .collect();
        for name in &locals {
            self.var_types.remove(name);
            self.persistent.remove(name);
            self.locals.remove(name);
            self.var_ownership.remove(name);
            self.linear_state.remove(name);
            self.buf_caps.remove(name);
            self.arrays.remove(name);
        }
        self.ssa_map.retain(|k, _| {
            !locals
                .iter()
                .any(|n| k.split('.').next() == Some(n.as_str()))
        });
    }
}
