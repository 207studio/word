use crate::array_ssa::{marked_array, written_marker};
use crate::loop_plan::{Frame, Plan};
use crate::smt_bridge::Obligation;
use crate::state::{ResourceStatus, VerifyState};
use crate::summary::stmts_contain_break;
use crate::UnitCx;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::rc::Rc;
use word_ast::ast::*;
use word_smt::{Formula, LinExpr};

struct Loop<'a> {
    f: &'a FnDecl,
    stmt: &'a Stmt,
    fn_ret_ty: &'a Type,
    assigned: BTreeSet<String>,
    guard_writes: bool,
}

fn body_has_early_exit(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|s| match &s.kind {
        StmtKind::Break | StmtKind::Return(_) => true,
        StmtKind::If {
            then_body,
            else_body,
            ..
        } => body_has_early_exit(then_body) || body_has_early_exit(else_body),
        StmtKind::Match { arms, .. } | StmtKind::LetMatch { arms, .. } => {
            arms.iter().any(|a| body_has_early_exit(&a.body))
        }
        _ => false,
    })
}

fn product_invariant(inv: &Expr) -> bool {
    let mut pending = vec![inv];
    let mut product = false;
    while let Some(e) = pending.pop() {
        match &e.kind {
            ExprKind::BinOp(op, a, b) => {
                product |= *op == BinOp::Mul;
                pending.extend([a.as_ref(), b.as_ref()]);
            }
            ExprKind::UnOp(_, x) | ExprKind::FieldAccess(x, _) => pending.push(x),
            ExprKind::Int(_) | ExprKind::Var(_) | ExprKind::Bool(_) => {}
            _ => return false,
        }
    }
    product
}

fn counted_bounds(cond: &Expr) -> Option<(&Expr, &Expr)> {
    match &cond.kind {
        ExprKind::BinOp(BinOp::Lt, lhs, rhs) => Some((lhs, rhs)),
        ExprKind::UnOp(UnOp::Not, inner) => match &inner.kind {
            ExprKind::BinOp(BinOp::Ge, lhs, rhs) => Some((lhs, rhs)),
            _ => None,
        },
        _ => None,
    }
}

fn counted_step<'a>(cond: &'a Expr, body: &[Stmt]) -> Option<(&'a str, &'a Expr)> {
    let (lhs, rhs) = counted_bounds(cond)?;
    let ExprKind::Var(counter) = &lhs.kind else {
        return None;
    };
    let StmtKind::Assign { name, value } = &body.last()?.kind else {
        return None;
    };
    let ExprKind::BinOp(BinOp::Add, v, step) = &value.kind else {
        return None;
    };
    if name != counter
        || !matches!(&v.kind, ExprKind::Var(cur) if cur == counter)
        || !matches!(step.kind, ExprKind::Int(1))
    {
        return None;
    }
    Some((counter, rhs))
}

fn exact_for_range_counter(test_prefix: &[Stmt], cond: &Expr, body: &[Stmt]) -> Option<String> {
    if !test_prefix.is_empty() || body_has_early_exit(body) {
        return None;
    }
    let (counter, hi) = counted_step(cond, body)?;
    matches!(&hi.kind, ExprKind::Var(name) if name.starts_with("__for_hi_"))
        .then(|| counter.to_owned())
}

fn counted_return(test_prefix: &[Stmt], cond: &Expr, body: &[Stmt]) -> Option<(String, i128)> {
    let (counter, bound) = counted_step(cond, body)?;
    let ExprKind::Var(bound) = &bound.kind else {
        return None;
    };
    if !test_prefix.is_empty() || counter == bound || body.len() != 2 {
        return None;
    }
    let StmtKind::If {
        cond,
        then_body,
        else_body,
    } = &body[0].kind
    else {
        return None;
    };
    let ExprKind::BinOp(BinOp::Eq, at, stop) = &cond.kind else {
        return None;
    };
    if !matches!(&at.kind, ExprKind::Var(v) if v == counter)
        || !else_body.is_empty()
        || !matches!(
            then_body.as_slice(),
            [Stmt {
                kind: StmtKind::Return(_),
                ..
            }]
        )
    {
        return None;
    }
    Some((counter.into(), stop.pattern_integer()?))
}

fn starts_at_zero(prefix: &[Stmt], var: &str) -> bool {
    prefix
        .iter()
        .rev()
        .find_map(|s| match &s.kind {
            StmtKind::Let { name, value, .. } | StmtKind::Assign { name, value } if name == var => {
                Some(matches!(value.kind, ExprKind::Int(0)))
            }
            _ => None,
        })
        .unwrap_or(false)
}

fn counted_loop<'a>(prefix: &'a [Stmt], stmt: &'a Stmt) -> Option<(&'a Stmt, Option<String>)> {
    if matches!(stmt.kind, StmtKind::While { .. }) {
        return Some((stmt, None));
    }
    let StmtKind::If {
        then_body,
        else_body,
        ..
    } = &stmt.kind
    else {
        return None;
    };
    let [binding, inner] = then_body.as_slice() else {
        return None;
    };
    let [.., lo, hi] = prefix else { return None };
    let StmtKind::Let {
        name: lower,
        value: start,
        ..
    } = &lo.kind
    else {
        return None;
    };
    let StmtKind::Let {
        name: upper,
        value: end,
        ..
    } = &hi.kind
    else {
        return None;
    };
    let StmtKind::Let { name, value, .. } = &binding.kind else {
        return None;
    };
    let StmtKind::While { cond, body, .. } = &inner.kind else {
        return None;
    };
    let (counter, bound) = counted_step(cond, body)?;
    (else_body.is_empty()
        && lower.starts_with("__for_lo_")
        && upper.starts_with("__for_hi_")
        && start.pattern_integer() == Some(0)
        && matches!(&value.kind, ExprKind::Var(v) if v == lower)
        && matches!(end.kind, ExprKind::Var(_) | ExprKind::Int(_))
        && counter == name
        && matches!(&bound.kind, ExprKind::Var(v) if v == upper))
    .then(|| (inner, Some(end.to_source())))
}

fn counted_invariants(
    f: &FnDecl,
    st: &VerifyState,
    prefix: &[Stmt],
    stmt: &Stmt,
    range_bound: Option<&str>,
) -> Option<Vec<(Expr, String)>> {
    let StmtKind::While {
        test_prefix,
        cond,
        body,
        invariants,
        ..
    } = &stmt.kind
    else {
        return None;
    };
    let (counter, bound) = counted_step(cond, body)?;
    if !matches!(bound.kind, ExprKind::Var(_) | ExprKind::Int(_)) {
        return None;
    }
    let text = bound.to_source();
    let bound = range_bound.unwrap_or(&text);
    if !test_prefix.is_empty()
        || counter == bound
        || counter.starts_with("__")
        || bound.starts_with("__")
    {
        return None;
    }
    if range_bound.is_none() && !starts_at_zero(prefix, counter) {
        return None;
    }
    let (lhs, rhs) = counted_bounds(cond)?;
    let span = cond.span;
    let binary = |op, a, b| Expr {
        kind: ExprKind::BinOp(op, Box::new(a), Box::new(b)),
        span,
    };
    let lo = binary(
        BinOp::Le,
        Expr {
            kind: ExprKind::Int(0),
            span,
        },
        lhs.clone(),
    );
    let hi = binary(BinOp::Le, lhs.clone(), rhs.clone());
    let inv = binary(BinOp::And, lo, hi);
    let base = (range_bound.is_none()
        && !invariants.iter().any(|e| e.to_source() == inv.to_source()))
    .then_some(inv);
    let mut candidates = Vec::new();
    if let Some(inv) = &base {
        candidates.push((
            inv.clone(),
            format!("0 <= {counter} && {counter} <= {bound}"),
        ));
    }
    for stmt in body {
        let StmtKind::Assign { name, value } = &stmt.kind else {
            continue;
        };
        let ExprKind::BinOp(BinOp::Add, acc, step) = &value.kind else {
            continue;
        };
        if name == counter
            || name == bound
            || name.starts_with("__")
            || !matches!(&acc.kind, ExprKind::Var(v) if v == name)
            || !starts_at_zero(prefix, name)
        {
            continue;
        }
        let low = binary(
            BinOp::Le,
            Expr {
                kind: ExprKind::Int(0),
                span,
            },
            acc.as_ref().clone(),
        );
        let mut add = |bound: Expr| {
            let clause = if let Some(base) = &base {
                binary(BinOp::And, base.clone(), bound)
            } else {
                bound
            };
            let text = clause.to_source();
            if !invariants.iter().any(|e| e.to_source() == text) {
                candidates.push((clause, text));
            }
        };
        add(low.clone());
        let upper = match &step.kind {
            ExprKind::Int(k) => Some(*k),
            ExprKind::Index(base, at) if matches!(&at.kind, ExprKind::Var(v) if v == counter) => {
                let upper = |clauses: &[Expr]| {
                    word_verify_contracts::quantified_upper_bound(clauses, base, bound)
                };
                upper(&f.requires)
                    .or_else(|| upper(invariants))
                    .or_else(|| {
                        prefix.iter().find_map(|stmt| {
                            let StmtKind::Expr(Expr {
                                kind: ExprKind::Call { callee, args, .. },
                                ..
                            }) = &stmt.kind
                            else {
                                return None;
                            };
                            (callee == "assert").then(|| upper(args)).flatten()
                        })
                    })
            }
            ExprKind::Var(v) => {
                let key = if v == counter { bound } else { v.as_str() };
                key.parse::<i64>().ok().or_else(|| {
                    crate::interval::extract_lin_bounds(
                        &st.path_conds,
                        &LinExpr::var(st.current_ssa(key)),
                    )
                    .and_then(|(_, hi)| i64::try_from(hi).ok())
                })
            }
            _ => None,
        };
        if let Some(k) = upper.filter(|&k| k > 0 && k < i64::MAX) {
            let high = binary(
                BinOp::Le,
                acc.as_ref().clone(),
                binary(
                    BinOp::Mul,
                    lhs.clone(),
                    Expr {
                        kind: ExprKind::Int(k),
                        span,
                    },
                ),
            );
            add(binary(BinOp::And, low, high));
        }
        if step.pattern_integer().is_some() {
            add(binary(
                BinOp::Eq,
                acc.as_ref().clone(),
                binary(BinOp::Mul, lhs.clone(), step.as_ref().clone()),
            ));
        }
        break;
    }
    (!candidates.is_empty()).then_some(candidates)
}

impl<'a> UnitCx<'_, 'a> {
    fn breaks_on_entry(&self, st: &VerifyState, cond: &Expr, body: &[Stmt]) -> bool {
        let stop = match body.first().map(|s| &s.kind) {
            Some(StmtKind::Break) => None,
            Some(StmtKind::If {
                cond: stop,
                then_body,
                ..
            }) if matches!(then_body.first().map(|s| &s.kind), Some(StmtKind::Break)) => Some(stop),
            _ => return false,
        };
        let scalar = |expr: &Expr| match &expr.kind {
            ExprKind::Int(_) => true,
            ExprKind::Var(name) => st.var_types.get(name).is_some_and(Type::is_integer),
            _ => false,
        };
        let pure_cmp =
            |test: &Expr| matches!(&test.kind, ExprKind::BinOp(_, a, b) if scalar(a) && scalar(b));
        if !pure_cmp(cond) {
            return false;
        }
        let Some(stop) = stop else {
            return true;
        };
        if !pure_cmp(stop) {
            return false;
        }
        let Some(cond_f) = self.expr_to_formula(cond, st, &HashMap::new()) else {
            return false;
        };
        let Some(stop_f) = self.expr_to_formula(stop, st, &HashMap::new()) else {
            return false;
        };
        let mut entered = st.path_conds.clone();
        entered.push(cond_f);
        self.prove_internal(&entered, &stop_f).is_ok()
    }

    pub(crate) fn replay_invariant(
        &mut self,
        f: &FnDecl,
        st: &VerifyState,
        span: &Span,
    ) -> Option<word_ast::EditCandidate> {
        if self.confirm_cast_postcondition(f, st, span).is_some() {
            return None;
        }
        if let Some(d) = self.diagnostics.last_mut() {
            if !st.loop_entries.is_empty() {
                d.record_loop_products(st);
            }
        }
        let map = self.sourcemap.as_ref()?;
        if self.discovery.in_trial()
            || self.unmodeled_assumption
            || crate::loop_replay::enabled()
            || f.is_proof()
            || f.mono_origin.is_some()
            || self.options.runtime_checks
            || self.diagnostics.len() != 1
        {
            return None;
        }
        let (i, stmt, bound, candidates) =
            f.body.iter().enumerate().rev().find_map(|(i, stmt)| {
                if (stmt.span.line, stmt.span.col) > (span.line, span.col) {
                    return None;
                }
                let prefix = &f.body[..i];
                let (inner, bound) = counted_loop(prefix, stmt)?;
                counted_invariants(f, st, prefix, inner, bound.as_deref())
                    .map(|inv| (i, inner, bound, inv))
            })?;
        candidates.into_iter().find_map(|(inv, text)| {
            let edit = crate::edits::Written::invariant(map, stmt, bound.as_deref(), &text)?;
            self.replay_edit(f, |decl| {
                let target = match &mut decl.body[i].kind {
                    StmtKind::If { then_body, .. } => &mut then_body[1].kind,
                    kind => kind,
                };
                if let StmtKind::While { invariants, .. } = target {
                    invariants.push(inv);
                }
            })
            .filter(Vec::is_empty)
            .map(|_| edit)
        })
    }

    pub(crate) fn for_range(
        &mut self,
        f: &FnDecl,
        stmt: &Stmt,
        st: &mut VerifyState,
        fn_ret_ty: &Type,
    ) -> Option<bool> {
        let StmtKind::If {
            cond,
            then_body,
            else_body,
        } = &stmt.kind
        else {
            return None;
        };
        let ExprKind::BinOp(BinOp::Lt, lo, hi) = &cond.kind else {
            return None;
        };
        let (ExprKind::Var(lo), ExprKind::Var(hi)) = (&lo.kind, &hi.kind) else {
            return None;
        };
        if !else_body.is_empty() || !lo.starts_with("__for_lo_") || !hi.starts_with("__for_hi_") {
            return None;
        }
        let [binding, loop_stmt] = then_body.as_slice() else {
            return None;
        };
        let StmtKind::Let {
            name,
            value,
            ty: Type::I64,
            ownership: Ownership::Copy,
            refinement: None,
        } = &binding.kind
        else {
            return None;
        };
        let StmtKind::While {
            test_prefix,
            cond,
            invariants,
            body,
            ..
        } = &loop_stmt.kind
        else {
            return None;
        };
        let ExprKind::BinOp(BinOp::Lt, index, end) = &cond.kind else {
            return None;
        };
        if !test_prefix.is_empty()
            || st.var_types.contains_key(name)
            || !matches!(&value.kind, ExprKind::Var(v) if v == lo)
            || !matches!(&index.kind, ExprKind::Var(v) if v == name)
            || !matches!(&end.kind, ExprKind::Var(v) if v == hi)
        {
            return None;
        }
        let nonlinear = invariants.iter().skip(2).any(product_invariant);
        let start = LinExpr::var(st.current_ssa(lo));
        let end = LinExpr::var(st.current_ssa(hi));
        let entered = Formula::lt(start.clone(), end.clone());
        if self.prove_internal(&st.path_conds, &entered).is_err() {
            let ordered = Formula::le(start.clone(), end.clone());
            if !nonlinear || self.prove_internal(&st.path_conds, &ordered).is_err() {
                return Some(self.if_stmt(f, stmt, st, fn_ret_ty, true));
            }
            let mut entry = st.isolated();
            entry.var_types.insert(name.clone(), Type::I64);
            entry.bind_ssa(name.clone(), st.current_ssa(lo));
            for inv in &invariants[2..] {
                if self
                    .contract_formula(inv, &mut entry, &HashMap::new())
                    .is_none_or(|goal| self.prove_internal(&entry.path_conds, &goal).is_err())
                {
                    return Some(self.if_stmt(f, stmt, st, fn_ret_ty, true));
                }
            }
        }
        let roots = st.var_types.keys().cloned().collect();
        let returns = self.verify_block(f, then_body, st, fn_ret_ty, &self.facts.path.child(0));
        if nonlinear && !returns && !stmts_contain_break(body) {
            let exit = Formula::eq(LinExpr::var(st.current_ssa(name)), end.clone());
            if self.prove_internal(&st.path_conds, &exit).is_ok() {
                st.path_conds.push(exit);
                let bound = st
                    .terms
                    .borrow()
                    .alias_of(&st.current_ssa(hi))
                    .unwrap_or(end.clone());
                let bound = if self
                    .prove_internal(&st.path_conds, &Formula::eq(bound.clone(), end.clone()))
                    .is_ok()
                {
                    bound
                } else {
                    end
                };
                let subst = HashMap::from([(name.clone(), bound)]);
                for inv in invariants
                    .iter()
                    .skip(2)
                    .filter(|inv| product_invariant(inv))
                {
                    if let Some(fact) = self.contract_formula(inv, st, &subst) {
                        st.path_conds.push(fact);
                    }
                }
            }
        }
        st.drop_scoped_locals(&roots);
        Some(returns)
    }

    #[inline(never)]
    pub(crate) fn while_stmt(
        &mut self,
        f: &FnDecl,
        stmt: &Stmt,
        st: &mut VerifyState,
        fn_ret_ty: &Type,
    ) -> bool {
        let StmtKind::While {
            test_prefix,
            cond,
            body,
            decreases,
            invariants,
        } = &stmt.kind
        else {
            return false;
        };
        let mut assigned = BTreeSet::new();
        self.collect_assigned_vars_deep(
            f,
            test_prefix,
            Some(&self.facts.path.child(0)),
            &mut assigned,
        );
        self.collect_expr_mutated_structs(f, cond, self.facts.expr, &mut assigned);
        let guard_writes = !assigned.is_empty();
        self.collect_assigned_vars_deep(f, body, Some(&self.facts.path.child(1)), &mut assigned);
        let mut pending: Vec<_> = assigned
            .iter()
            .map(|k| marked_array(k).unwrap_or(k).to_string())
            .collect();
        let mut visited = BTreeSet::new();
        while let Some(key) = pending.pop() {
            if !visited.insert(key.clone()) {
                continue;
            }
            if let Some(peers) = st.array_slice_aliases.get(&key) {
                for peer in peers {
                    if st.arrays.contains_key(peer) {
                        assigned.insert(written_marker(peer));
                    }
                    pending.push(peer.clone());
                }
            }
        }
        let context = Loop {
            f,
            stmt,
            fn_ret_ty,
            assigned,
            guard_writes,
        };
        let diverges = f.effects.iter().any(|e| e == "diverge");
        let plan = if let Some(selected) = self.discovery.selected(self, &self.facts.path, st) {
            selected
        } else if crate::loop_replay::written_only() || guard_writes {
            Plan::default()
        } else if self.written_first && !invariants.is_empty() && (decreases.is_some() || diverges)
        {
            self.deferred_discovery = true;
            Plan::default()
        } else {
            let plan = self.discover(&context, st, cond, body, decreases.is_some() || diverges);
            self.discovery.remember(&self.facts.path, &plan);
            plan
        };
        if !self.discovery.in_trial() {
            self.accepted_plans.push(plan.digest(self, st));
        }
        let outer = std::mem::take(&mut self.rejected);
        let returns = self.check_loop(&context, st, Rc::new(plan));
        self.rejected = outer;
        returns
    }

    fn discover(
        &mut self,
        context: &Loop<'_>,
        st: &VerifyState,
        cond: &Expr,
        body: &[Stmt],
        pinned: bool,
    ) -> Plan {
        let limit = self.discovery_limit();
        let entry = st.isolated();
        let (mut plan, candidates) =
            crate::loop_plan::generate(self, context.f, &entry, cond, body, &context.assigned);
        if self.exhausted(limit) {
            plan.discard_clauses();
            if pinned {
                plan.ranks.clear();
            }
            return plan;
        }
        plan.filter_entry(&self.discovery_context(limit), &entry);
        if pinned {
            if !plan.has_clauses() {
                return Plan::default();
            }
            plan.ranks.clear();
        }
        let fallback = !pinned && !candidates.is_empty();
        let ranks = if fallback {
            candidates
        } else {
            std::mem::take(&mut plan.ranks)
        };
        let mut removals = 0;
        for rank in 0..ranks.len().max(1) {
            plan.ranks = ranks.get(rank).cloned().into_iter().collect();
            loop {
                if self.exhausted(limit) {
                    plan.discard_clauses();
                    if fallback {
                        plan.ranks.clear();
                    }
                    return plan;
                }
                let mut trial = self.discovery_context(limit);
                let candidate = Rc::new(plan.clone());
                trial.discovery.observe(&candidate);
                trial.check_loop(context, &mut st.isolated(), candidate);
                if trial.rejected.is_empty() {
                    if let Some(mut extended) = trial.discovery.extend_plan(&plan, &trial, &entry) {
                        while !self.exhausted(limit) {
                            let mut check = self.discovery_context(limit);
                            check.discovery.reuse_nested(&trial.discovery);
                            check.check_loop(
                                context,
                                &mut st.isolated(),
                                Rc::new(extended.clone()),
                            );
                            if check.rejected.is_empty() {
                                if check.diagnostics.is_empty() {
                                    self.discovery.accept_nested(check.discovery);
                                    return extended;
                                }
                                break;
                            }
                            if removals == crate::loop_plan::REMOVALS
                                || !extended.prune_extension(&plan, &check.rejected)
                            {
                                break;
                            }
                            removals += 1;
                        }
                    }
                    if trial.diagnostics.is_empty() {
                        self.discovery.accept_nested(trial.discovery);
                        return plan;
                    }
                    break;
                }
                if removals == crate::loop_plan::REMOVALS {
                    plan.discard_clauses();
                    if fallback {
                        plan.ranks.clear();
                    }
                    return plan;
                }
                plan.prune(&trial.rejected);
                removals += 1;
            }
        }
        if fallback {
            plan.ranks.clear();
        }
        if pinned {
            Plan::default()
        } else {
            plan
        }
    }

    fn replay_measure(
        &self,
        context: &Loop<'_>,
        st: &VerifyState,
    ) -> Option<word_ast::EditCandidate> {
        if self.discovery.in_trial()
            || self.unmodeled_assumption
            || context.guard_writes
            || crate::loop_replay::enabled()
        {
            return None;
        }
        let stmt = context.stmt;
        let StmtKind::While {
            test_prefix,
            cond,
            body,
            ..
        } = &stmt.kind
        else {
            return None;
        };
        if !test_prefix.is_empty() {
            return None;
        }
        let [Stmt {
            kind: StmtKind::Assign { name, value },
            ..
        }] = body.as_slice()
        else {
            return None;
        };
        let (step_op, counter, step) = match &value.kind {
            ExprKind::BinOp(op @ (BinOp::Sub | BinOp::Add), counter, step) => {
                let ExprKind::Int(step) = step.kind else {
                    return None;
                };
                if step <= 0 {
                    return None;
                }
                (*op, counter, step)
            }
            _ => return None,
        };
        let safe_ident = |ident: &str| {
            !ident.starts_with("__")
                && !matches!(
                    ident,
                    "diverge" | "raw_mem" | "ffi" | "trap" | "inout" | "budget"
                )
                && ident
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || b == b'_')
        };
        if !matches!(&counter.kind, ExprKind::Var(v) if v == name)
            || !st.var_types.get(name)?.is_integer()
            || !safe_ident(name)
        {
            return None;
        }
        let comparison = match &cond.kind {
            ExprKind::UnOp(UnOp::Not, inner) => &inner.kind,
            other => other,
        };
        let ExprKind::BinOp(_, left, right) = comparison else {
            return None;
        };
        if !matches!(&left.kind, ExprKind::Var(v) if v == name) {
            return None;
        }
        let (rank_expr, increasing): (Expr, Option<&str>) = match step_op {
            BinOp::Sub => {
                if !matches!(right.kind, ExprKind::Int(_)) {
                    return None;
                }
                (counter.as_ref().clone(), None)
            }
            BinOp::Add => {
                let ExprKind::Var(bound) = &right.kind else {
                    return None;
                };
                if bound == name || !st.var_types.get(bound)?.is_integer() || !safe_ident(bound) {
                    return None;
                }
                let rank = Expr {
                    kind: ExprKind::BinOp(BinOp::Sub, right.clone(), counter.clone()),
                    span: cond.span,
                };
                (rank, Some(bound.as_str()))
            }
            _ => return None,
        };
        let map = self.sourcemap.as_ref()?;
        let mut trial = self.isolated();
        let mut entered = st.isolated();
        let (guard, _) = trial.bool_meaning_of(cond, &entered, &HashMap::new())?;
        entered.assume_guard(guard);
        if !trial.replay_reachable(&entered) {
            return None;
        }
        let mut plan = Plan::default();
        plan.ranks.push(rank_expr);
        trial.check_loop(context, &mut st.isolated(), Rc::new(plan));
        if !trial.diagnostics.is_empty() || trial.unmodeled_assumption {
            return None;
        }
        crate::edits::Written::measure(map, stmt, cond, name, step, increasing)
    }

    fn missing_loop_rank(&mut self, context: &Loop<'_>, st: &VerifyState) {
        let Loop { f, stmt, .. } = *context;
        self.emit_diag_structured(crate::Report {
            code: "E_LOOP_NON_TOTAL",
            cause: crate::DiagCause::InsufficientInvariant,
            owner: crate::Owner {
                function: &f.name,
                crate_hint: &f.crate_name,
            },
            span: &stmt.span,
            message: "while loop has no proved termination variant".into(),
            violated_contract: Some("totality: dec >= 0 && dec' < dec".into()),
            counterexample: None,
            known: Vec::new(),
            missing: Some("a non-negative decreasing expression".into()),
            hint: "provide a decreasing `dec` and sufficient loop invariants".into(),
        });
        if let Some(edit) = self.replay_measure(context, st) {
            self.diagnostics.last_mut().unwrap().edits.push(edit);
        }
    }

    #[inline(never)]
    fn check_loop(&mut self, context: &Loop<'_>, st: &mut VerifyState, plan: Rc<Plan>) -> bool {
        let Loop {
            f,
            stmt,
            fn_ret_ty,
            ref assigned,
            guard_writes,
        } = *context;
        let StmtKind::While {
            test_prefix,
            cond,
            invariants,
            decreases,
            body,
        } = &stmt.kind
        else {
            return false;
        };
        let allows_diverge = f.effects.iter().any(|e| e == "diverge");
        let decreases = decreases.as_ref().or_else(|| plan.ranks.first());
        self.check_candidates(f, st, &plan, &stmt.span, "E_LOOP_INV_ENTRY");
        for inv in invariants {
            self.check_contract_opaque_privacy(f, st, fn_ret_ty, inv);
            match self.contract_formula(inv, st, &HashMap::new()) {
                Some(inv_form) => {
                    self.check_obligation(
                        f,
                        st,
                        &inv_form,
                        Obligation {
                            code: "E_LOOP_INV_ENTRY",
                            msg: &format!(
                                "loop invariant `{}` does not hold on entry",
                                inv.to_source()
                            ),
                            violated: Some(inv.to_source()),
                            span: &stmt.span,
                            hint: "initialize loop variables before the loop to satisfy `inv`",
                        },
                    );
                }
                None => self.push_undecidable(f, inv),
            }
        }

        if let Some(dec_expr) = decreases {
            self.check_contract_opaque_privacy(f, st, fn_ret_ty, dec_expr);
        }
        let body_can_repeat =
            !stmts_always_exit_loop(body) || has_continue(body) || has_continue(test_prefix);
        let needs_rank = decreases.is_none() && !allows_diverge;

        let mut freed_in_cond = BTreeSet::new();
        let mut resized = BTreeSet::new();
        self.collect_freed_bufs_deep(f, test_prefix, &mut freed_in_cond, &mut resized);
        self.collect_expr_freed_bufs(f, cond, &mut freed_in_cond);
        let mut freed_in_loop = freed_in_cond.clone();
        self.collect_freed_bufs_deep(f, body, &mut freed_in_loop, &mut resized);
        let pre_linear = st.linear_state.clone();
        let pre_linear_keys: HashSet<String> = pre_linear.keys().cloned().collect();
        let pre_loop_roots: HashSet<String> = st.var_types.keys().cloned().collect();

        let ranges: Vec<String> = assigned
            .iter()
            .filter(|key| st.persistent.contains_key(*key))
            .cloned()
            .collect();
        let mut pinned = Vec::new();
        for name in ranges {
            if self.check_stored_range(f, st, &name, &stmt.span) {
                pinned.push(name);
            }
        }
        let mut body_st = st.clone();
        body_st.simplify_loop_entry();
        body_st.break_states = Vec::new();
        let exact_counter = exact_for_range_counter(test_prefix, cond, body);
        body_st.active_loop_invs.push(Frame {
            entry: st.ssa_map.clone(),
            return_step: counted_return(test_prefix, cond, body),
            header: Default::default(),
            ranges: pinned.clone(),
            measure: None,
            guard_checked: false,
            exact_counter,
            audit: Rc::new(None),
            written: invariants.to_vec(),
            roots: pre_loop_roots.clone(),
            plan: plan.clone(),
        });
        self.havoc_assigned_set(&mut body_st, assigned);
        for name in &pinned {
            let value = LinExpr::var(body_st.current_ssa(name));
            body_st
                .path_conds
                .push(body_st.persistent[name].contains(&value));
        }
        let pre_body_freed = if body_can_repeat {
            &freed_in_loop
        } else {
            &freed_in_cond
        };
        for b in pre_body_freed {
            if st.var_types.contains_key(b) || st.buf_caps.contains_key(b) {
                body_st.mark_buf_freed(b);
            }
        }
        if body_can_repeat {
            resized.extend(freed_in_loop.iter().cloned());
            self.prescan_while_body_taint(f, [test_prefix, body], st, &resized, &mut body_st);
        }

        plan.assume(self, &mut body_st);
        self.assume_loop_invariants(f, &mut body_st, invariants);
        let dec_before = decreases.and_then(|d| {
            let value = self.contract_measure_on(d, &mut body_st, &HashMap::new());
            if value.is_none() {
                self.push_undecidable_once(f, d);
            }
            value
        });
        let audit = Rc::new(self.loop_audit(f, stmt, &body_st));
        let frame = body_st.active_loop_invs.last_mut().unwrap();
        frame.header = body_st.ssa_map.clone();
        frame.audit = audit.clone();
        frame.measure = decreases.cloned().zip(dec_before.clone());
        let header = body_st.clone();
        if self.verify_block(
            f,
            test_prefix,
            &mut body_st,
            fn_ret_ty,
            &self.facts.path.child(0),
        ) {
            if needs_rank && body_st.break_states.iter().any(|br| br.continuing) {
                self.missing_loop_rank(context, st);
            }
            self.loop_audit_end(f, &audit);
            body_st.active_loop_invs.pop();
            body_st.drop_scoped_locals(&pre_loop_roots);
            let returns = body_st.break_states.iter().all(|br| br.continuing);
            body_st.break_states = std::mem::take(&mut st.break_states);
            *st = body_st;
            return returns;
        }
        let meaning = self.eval_condition(f, cond, &mut body_st);
        if !test_prefix.is_empty() {
            self.check_scoped_leaks(f, &body_st, &pre_linear_keys, &stmt.span);
            body_st.drop_scoped_locals(&pre_loop_roots);
        }
        let mut false_exit = body_st.clone();
        if let Some((entered, exited)) = meaning {
            body_st.assume_guard(entered);
            false_exit.assume_guard(exited);
            if test_prefix.is_empty() && !guard_writes {
                for (key, header) in false_exit.ssa_map.iter() {
                    if let Some(entry) = st.ssa_map.get(key).filter(|v| *v != header) {
                        if false_exit.terms.borrow().is_loop_slot(header) {
                            false_exit
                                .loop_entries
                                .insert(header.clone(), entry.clone());
                        }
                    }
                }
            }
        }
        self.loop_audit_guard(f, &audit, &body_st);
        body_st.active_loop_invs.last_mut().unwrap().guard_checked = true;
        if let Some((d, le)) = decreases.zip(dec_before.as_ref()) {
            self.check_rank_domain(f, &mut body_st, d, le);
        }

        let bottom = crate::loops::bottom_exit(cond, body);
        let iteration = bottom.as_ref().map_or(body.as_slice(), |b| b.prefix);
        let body_returns = self.verify_block(
            f,
            iteration,
            &mut body_st,
            fn_ret_ty,
            &self.facts.path.child(1),
        );
        if needs_rank && (!body_returns || body_st.break_states.iter().any(|br| br.continuing)) {
            self.missing_loop_rank(context, st);
        }
        let mut exit_st = None;
        if let (Some(bottom), false) = (&bottom, body_returns) {
            let node = self
                .facts
                .root_expr(&self.facts.path.child(1).child(iteration.len()));
            let meaning =
                self.with_expr(node, |cx| cx.eval_condition(f, bottom.exit, &mut body_st));
            let mut out = body_st.clone();
            if let Some((leaves, stays)) = meaning {
                out.assume_guard(leaves);
                body_st.assume_guard(stays);
            }
            self.verify_stmt(
                f,
                bottom.step,
                &mut body_st,
                fn_ret_ty,
                self.facts.path.child(1).child(iteration.len() + 1),
            );
            exit_st = Some(out);
        }

        if !body_returns {
            for buf in body_st.freed_bufs.difference(&header.freed_bufs) {
                if st.buf_caps.contains_key(buf) {
                    self.emit_fn_diag(
                        f,
                        "E_USE_AFTER_FREE",
                        &stmt.span,
                        format!("loop releases outer buffer `{buf}` before its next iteration"),
                        Some(format!("buffer `{buf}` remains live")),
                        "move the allocation inside the loop or release it after the loop".into(),
                    );
                }
            }
            self.check_scoped_leaks(f, &body_st, &pre_linear_keys, &stmt.span);
            for (k, (_, _, pre_stat)) in &pre_linear {
                if let Some((_, _, post_stat)) = body_st.linear_state.get(k) {
                    if !pre_stat.same_state(post_stat) {
                        self.emit_fn_diag(
                            f,
                            "E_LINEAR_LOOP_VIOLATION",
                            &stmt.span,
                            format!(
                                "outer linear resource '{}' changed state inside while loop ({:?} -> {:?}); loop may run 0 or N times",
                                k, pre_stat, post_stat
                            ),
                            Some(format!("loop preserves linear state of {}", k)),
                            format!("do not consume/transition outer resource '{}' inside a loop, or create/consume it locally per iteration", k),
                        );
                    }
                }
            }

            self.check_back_edge(f, &mut body_st, &stmt.span);
        }
        body_st.active_loop_invs.pop();

        self.loop_audit_end(f, &audit);
        let header_freed = header.freed_bufs.clone();
        let outer_bufs: HashSet<_> = st.buf_caps.keys().cloned().collect();
        if bottom.is_none()
            && !(test_prefix.is_empty() && !guard_writes && self.breaks_on_entry(st, cond, body))
        {
            let mut out = if body_st.break_states.iter().any(|br| !br.continuing)
                || stmts_contain_break(body)
            {
                if guard_writes
                    || !freed_in_cond.is_empty()
                    || header
                        .ssa_map
                        .iter()
                        .any(|(k, v)| false_exit.ssa_map.get(k) != Some(v))
                {
                    self.emit_fn_diag(
                        f,
                        "E_LOOP_GUARD_EFFECT",
                        &cond.span,
                        "cannot join a mutating loop condition with a break exit".into(),
                        None,
                        "move the state update into the loop body".into(),
                    );
                }
                self.unmodeled_assumption = true;
                let mut joined = header;
                joined.loop_entries = false_exit.loop_entries.clone();
                self.check_exit_candidates(f, &plan, &mut false_exit, &mut joined, &stmt.span);
                joined
            } else {
                false_exit
            };
            out.active_loop_invs.pop();
            out.break_states = std::mem::take(&mut st.break_states);
            *st = out;
        }

        for br in &body_st.break_states {
            let edge = if br.continuing { "continue" } else { "break" };
            if br.continuing {
                for buf in br.freed_bufs.difference(&header_freed) {
                    if outer_bufs.contains(buf) {
                        self.emit_fn_diag(
                            f,
                            "E_USE_AFTER_FREE",
                            &stmt.span,
                            format!("loop releases outer buffer `{buf}` before continue"),
                            None,
                            "release the buffer after the loop".into(),
                        );
                    }
                }
            }
            for (var, (rname, own, status)) in &br.linear_state {
                if !pre_linear_keys.contains(var) {
                    if *own == Ownership::Own {
                        if let ResourceStatus::Live(cur_s) = status {
                            self.emit_fn_diag(
                                f,
                                "E_RESOURCE_LEAK",
                                &stmt.span,
                                format!("linear resource leak on `{edge}`: `{}: {}@{}` was not consumed before `{edge}`", var, rname, cur_s),
                                Some(format!("linear resource {} consumed before {edge}", var)),
                                format!("consume `{}` before `{edge}`", var),
                            );
                        }
                    }
                } else if let Some((_, _, pre_stat)) = pre_linear.get(var) {
                    if !pre_stat.same_state(status) {
                        self.emit_fn_diag(
                            f,
                            "E_LINEAR_LOOP_VIOLATION",
                            &stmt.span,
                            format!("outer linear resource '{}' changed state before `{edge}` ({:?} -> {:?})", var, pre_stat, status),
                            Some(format!("loop preserves linear state of {}", var)),
                            format!("preserve outer resource '{}' state across loop {edge} edges", var),
                        );
                    }
                }
            }
            // Propagate `view` taint, `freed_bufs`, `freed_slices`, and `slice_buf_origin` from `break` exits!
            for v in &br.view_vars {
                if st.var_types.contains_key(v) {
                    st.var_ownership.insert(v.clone(), Ownership::View);
                }
            }
            for v in &br.ro_enum_vars {
                if st.var_types.contains_key(v) {
                    st.ro_enum_vars.insert(v.clone());
                }
            }
            for vf in &br.view_fields {
                let root = vf.split('.').next().unwrap_or(vf);
                if st.var_types.contains_key(root) {
                    st.view_fields.insert(vf.clone());
                }
            }
            for (sk, origins) in &br.slice_buf_origin {
                let root = sk.split('.').next().unwrap_or(sk);
                if st.var_types.contains_key(root) {
                    st.slice_buf_origin
                        .entry(sk.clone())
                        .or_default()
                        .extend(origins.iter().cloned());
                }
            }
            for fs in &br.freed_slices {
                let root = fs.split('.').next().unwrap_or(fs);
                if st.var_types.contains_key(root) {
                    st.freed_slices.insert(fs.clone());
                }
            }
            for ss in &br.stack_slices {
                let root = ss.split('.').next().unwrap_or(ss);
                if st.var_types.contains_key(root) {
                    st.stack_slices.insert(ss.clone());
                }
            }
            for fb in &br.freed_bufs {
                if st.var_types.contains_key(fb) || st.buf_caps.contains_key(fb) {
                    st.mark_buf_freed(fb);
                }
            }
            for (ak, peers) in &br.array_slice_aliases {
                st.array_slice_aliases
                    .entry(ak.clone())
                    .or_default()
                    .extend(peers.iter().cloned());
            }
        }

        // Propagate view ownership, slice origins, and freed buffers from loop body!
        for (k, own) in &body_st.var_ownership {
            if *own == Ownership::View && st.var_types.contains_key(k) {
                st.var_ownership.insert(k.clone(), Ownership::View);
            }
        }
        for v in &body_st.ro_enum_vars {
            if st.var_types.contains_key(v) {
                st.ro_enum_vars.insert(v.clone());
            }
        }
        st.view_fields.extend(body_st.view_fields.iter().cloned());
        for (sk, origins) in &body_st.slice_buf_origin {
            if st.var_types.contains_key(sk) || sk.contains('.') {
                st.slice_buf_origin
                    .entry(sk.clone())
                    .or_default()
                    .extend(origins.iter().cloned());
            }
        }
        for fs in &body_st.freed_slices {
            if st.var_types.contains_key(fs) || fs.contains('.') {
                st.freed_slices.insert(fs.clone());
            }
        }
        for ss in &body_st.stack_slices {
            if st.var_types.contains_key(ss) || ss.contains('.') {
                st.stack_slices.insert(ss.clone());
            }
        }
        for fb in &body_st.freed_bufs {
            if st.var_types.contains_key(fb) || st.buf_caps.contains_key(fb) {
                st.mark_buf_freed(fb);
            }
        }
        for b in &freed_in_loop {
            if st.var_types.contains_key(b) || st.buf_caps.contains_key(b) {
                st.mark_buf_freed(b);
            }
        }
        for (ak, peers) in &body_st.array_slice_aliases {
            st.array_slice_aliases
                .entry(ak.clone())
                .or_default()
                .extend(peers.iter().cloned());
        }

        st.proven_obligations += body_st.proven_obligations - st.proven_obligations;
        st.eliminated_bounds_checks +=
            body_st.eliminated_bounds_checks - st.eliminated_bounds_checks;
        st.eliminated_div_checks += body_st.eliminated_div_checks - st.eliminated_div_checks;
        st.ssa_counter = body_st.ssa_counter;

        if bottom.is_some() {
            let Some(mut out) = exit_st else { return true };
            for b in &freed_in_loop {
                if st.var_types.contains_key(b) || st.buf_caps.contains_key(b) {
                    out.mark_buf_freed(b);
                }
            }
            out.active_loop_invs.pop();
            out.drop_scoped_locals(&st.var_types.keys().cloned().collect());
            out.proven_obligations = st.proven_obligations;
            out.eliminated_bounds_checks = st.eliminated_bounds_checks;
            out.eliminated_div_checks = st.eliminated_div_checks;
            out.ssa_counter = st.ssa_counter;
            out.break_states = std::mem::take(&mut st.break_states);
            *st = out;
            return false;
        }

        false
    }

    fn assume_loop_invariants(&mut self, f: &FnDecl, st: &mut VerifyState, invariants: &[Expr]) {
        let mut pending: Vec<_> = invariants.iter().rev().collect();
        let mut deferred = Vec::new();
        let subst = HashMap::new();
        while let Some(inv) = pending.pop() {
            if let Some(formula) = self.contract_formula(inv, st, &subst) {
                st.path_conds.push(formula);
            } else if let ExprKind::BinOp(BinOp::And, left, right) = &inv.kind {
                pending.push(right);
                pending.push(left);
            } else {
                deferred.push(inv);
            }
        }
        for inv in deferred {
            if let Some(formula) = self.contract_formula(inv, st, &subst) {
                st.path_conds.push(formula);
            } else {
                self.push_undecidable_once(f, inv);
            }
        }
    }

    fn check_rank_domain(&mut self, f: &FnDecl, st: &mut VerifyState, d: &Expr, before: &LinExpr) {
        self.check_obligation(
            f,
            st,
            &Formula::ge(before.clone(), LinExpr::constant(0)),
            Obligation {
                code: "E_LOOP_DEC_NEG",
                msg: &format!(
                    "termination measure `{}` may be negative on entry to an iteration",
                    d.to_source()
                ),
                violated: Some(format!("{} >= 0", d.to_source())),
                span: &d.span,
                hint: "strengthen loop invariant `inv` to prove termination measure >= 0",
            },
        );
    }

    pub(crate) fn check_back_edge(
        &mut self,
        f: &FnDecl,
        st: &mut VerifyState,
        span: &Span,
    ) -> bool {
        let Some(frame) = st.active_loop_invs.last().cloned() else {
            return false;
        };
        for name in &frame.ranges {
            self.check_stored_range(f, st, name, span);
        }
        self.loop_audit_edge(f, &frame.audit, st, &frame.roots);
        self.observe_sequences(&frame, st);
        self.check_candidates(f, st, &frame.plan, span, "E_LOOP_INV_PRESERVE");
        let measure = frame.measure.as_ref().map(|(expr, before)| {
            if !frame.guard_checked {
                self.check_rank_domain(f, st, expr, before);
            }
            (expr, before.clone())
        });
        self.check_loop_preservation(f, st, (&frame.written, measure), &frame.roots);
        true
    }

    fn check_loop_preservation(
        &mut self,
        f: &FnDecl,
        body_st: &mut VerifyState,
        (invariants, measure): (&[Expr], Option<(&Expr, LinExpr)>),
        pre_loop_roots: &HashSet<String>,
    ) {
        let mut loop_scope_st = body_st.scoped_for_contract(pre_loop_roots);
        for inv in invariants {
            if let Some(inv_form) =
                self.contract_formula_in(inv, body_st, &mut loop_scope_st, &HashMap::new())
            {
                self.check_with_fallback(
                    f,
                    body_st,
                    &inv_form,
                    Obligation {
                        code: "E_LOOP_INV_PRESERVE",
                        msg: &format!(
                            "loop invariant `{}` not preserved by loop body",
                            inv.to_source()
                        ),
                        violated: Some(inv.to_source()),
                        span: &inv.span,
                        hint: "adjust loop body updates or strengthen `inv`",
                    },
                    None,
                    Some(crate::smt_bridge::WitnessBinding::Predicate(inv)),
                );
            } else {
                self.push_undecidable_once(f, inv);
            }
        }

        if let Some((d_expr, d_before)) = measure {
            if let Some(d_after) =
                self.contract_measure(d_expr, body_st, &mut loop_scope_st, &HashMap::new())
            {
                let dec_goal = Formula::lt(d_after, d_before);
                self.check_obligation(
                    f,
                    body_st,
                    &dec_goal,
                    Obligation {
                        code: "E_LOOP_NO_PROGRESS",
                        msg: &format!("termination measure `{}` does not strictly decrease (risk of infinite loop)", d_expr.to_source()),
                        violated: Some(format!("{0}' < {0}", d_expr.to_source())),
                        span: &d_expr.span,
                        hint: "ensure loop body makes strict progress toward exit condition",
                    },
                );
            } else {
                self.push_undecidable_once(f, d_expr);
            }
        }
    }

    pub(crate) fn havoc_assigned_set(&self, st: &mut VerifyState, assigned: &BTreeSet<String>) {
        self.invalidate_assigned_cells(st, assigned);
        for v in assigned {
            if let Some(root) = marked_array(v) {
                self.havoc_array(st, root);
                continue;
            }
            self.havoc_array(st, v);
            let hv = st.fresh(v);
            st.define(&hv, crate::confirm::Term::Loop);
            st.bind_ssa(v.clone(), hv.clone());
            st.buf_caps.remove(v);
            self.assume_range_for_ssa_key(st, v, &hv);

            if let Some(ty) = self.resolve_ssa_key_type(st, v) {
                match ty {
                    Type::Slice(_) => {
                        let len_key = format!("{}.len", v);
                        let lhv = st.fresh(&len_key);
                        st.define(&lhv, crate::confirm::Term::Loop);
                        st.bind_ssa(len_key.clone(), lhv.clone());
                        st.slice_len_keys.insert(len_key);
                        st.assume_slice_len_range(&lhv);
                    }
                    Type::Struct(ref sname)
                    | Type::Generic {
                        name: ref sname, ..
                    } if self.structs.get(sname).is_some_and(|fields| {
                        fields
                            .iter()
                            .all(|(field, ..)| assigned.contains(&format!("{v}.{field}")))
                    }) => {}
                    Type::Struct(sname) => {
                        self.havoc_struct_fields(st, v, &sname, 0);
                    }
                    Type::Generic { name: sname, args } if self.structs.contains_key(&sname) => {
                        self.havoc_struct_fields_generic(st, v, &sname, &args, 0);
                    }
                    _ => {}
                }
            }
        }
        for v in assigned {
            if v.rsplit_once('.')
                .is_none_or(|(parent, _)| !assigned.contains(parent))
            {
                self.assume_invariants_along(st, v);
            }
        }
    }
}

fn has_continue(body: &[Stmt]) -> bool {
    body.iter().any(|stmt| match &stmt.kind {
        StmtKind::Continue => true,
        StmtKind::While { .. } => false,
        _ => word_cap::items::child_blocks(stmt)
            .into_iter()
            .any(has_continue),
    })
}

fn stmts_always_exit_loop(stmts: &[Stmt]) -> bool {
    for s in stmts {
        match &s.kind {
            StmtKind::Return(_) | StmtKind::Break => return true,
            StmtKind::If {
                then_body,
                else_body,
                ..
            } => {
                if !else_body.is_empty()
                    && stmts_always_exit_loop(then_body)
                    && stmts_always_exit_loop(else_body)
                {
                    return true;
                }
            }
            StmtKind::Match { arms, .. }
                if arms.iter().any(|a| a.pattern.is_none())
                    && arms.iter().all(|a| stmts_always_exit_loop(&a.body)) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}
