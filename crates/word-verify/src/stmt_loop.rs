use crate::array_ssa::marked_array;
use crate::smt_bridge::Obligation;
use crate::state::{ResourceStatus, VerifyState};
use crate::stmt::has_call;
use crate::summary::stmts_contain_break;
use crate::Verifier;
use std::collections::{BTreeSet, HashMap, HashSet};
use word_ast::ast::*;
use word_smt::{Formula, LinExpr};

impl<'a> Verifier<'a> {
    #[inline(never)]
    pub(crate) fn while_stmt(
        &mut self,
        f: &FnDecl,
        stmt: &Stmt,
        st: &mut VerifyState,
        fn_ret_ty: &Type,
    ) -> bool {
        let StmtKind::While {
            cond,
            invariants,
            decreases,
            body,
        } = &stmt.kind
        else {
            return false;
        };
        let allows_diverge = f.effects.iter().any(|e| e == "diverge");
        let mut eff_invs: Vec<Expr> = invariants.clone();
        let mut eff_dec: Option<Expr> = decreases.clone();
        if !allows_diverge && eff_invs.is_empty() && eff_dec.is_none() {
            if let ExprKind::BinOp(BinOp::Lt, lhs, rhs) = &cond.kind {
                if let ExprKind::Var(_) = &lhs.kind {
                    let sp = stmt.span;
                    let ge_zero = Expr {
                        kind: ExprKind::BinOp(
                            BinOp::Ge,
                            lhs.clone(),
                            Box::new(Expr {
                                kind: ExprKind::Int(0),
                                span: sp,
                            }),
                        ),
                        span: sp,
                    };
                    let le_rhs = Expr {
                        kind: ExprKind::BinOp(BinOp::Le, lhs.clone(), rhs.clone()),
                        span: sp,
                    };
                    eff_invs.push(Expr {
                        kind: ExprKind::BinOp(BinOp::And, Box::new(ge_zero), Box::new(le_rhs)),
                        span: sp,
                    });
                    eff_dec = Some(Expr {
                        kind: ExprKind::BinOp(BinOp::Sub, rhs.clone(), lhs.clone()),
                        span: sp,
                    });
                }
            }
        }
        let invariants = &eff_invs;
        let decreases = &eff_dec;

        // SOUNDNESS FIX (Mythos): Verify `while` condition on entry!
        let _ = self.verify_expr(f, cond, st);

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

        if let Some(ref dec_expr) = decreases {
            self.check_contract_opaque_privacy(f, st, fn_ret_ty, dec_expr);
        }
        if decreases.is_none() && !allows_diverge {
            self.emit_fn_diag(
                f,
                "E_LOOP_NON_TOTAL",
                &stmt.span,
                "while loop missing termination variant `dec <expr>` (totality required)".to_string(),
                Some("totality: dec >= 0 && dec' < dec".to_string()),
                "add `dec <non-negative decreasing expression>` (e.g. `dec n - i`) or declare `eff { diverge }`".to_string(),
            );
        }

        // Collect every variable, struct/slice field mutated, AND buffer freed in BOTH `cond` and `body`!
        let mut assigned = BTreeSet::new();
        self.collect_expr_mutated_structs(f, cond, &mut assigned);
        self.collect_assigned_vars_deep(f, body, &mut assigned);
        let mut freed_in_cond = BTreeSet::new();
        self.collect_expr_freed_bufs(f, cond, &mut freed_in_cond);
        let mut freed_in_loop = freed_in_cond.clone();
        let mut resized = BTreeSet::new();
        self.collect_freed_bufs_deep(f, body, &mut freed_in_loop, &mut resized);
        let body_can_repeat = !stmts_always_exit_loop(body);

        let pre_linear = st.linear_state.clone();
        let pre_linear_keys: HashSet<String> = pre_linear.keys().cloned().collect();
        let pre_loop_roots: HashSet<String> = st.var_types.keys().cloned().collect();

        let mut body_st = st.clone();
        body_st.break_states = Vec::new();
        body_st
            .active_loop_invs
            .push((invariants.to_vec(), pre_loop_roots.clone()));
        self.havoc_assigned_set(&mut body_st, &assigned);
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
            self.prescan_while_body_taint(f, body, st, &resized, &mut body_st);
        }

        for inv in invariants {
            if let Some(inv_form) = self.contract_formula(inv, &mut body_st, &HashMap::new()) {
                body_st.path_conds.push(inv_form);
            }
        }
        if let Some((cond_form, _)) = self.eval_condition(f, cond, &mut body_st) {
            body_st.assume_guard(cond_form);
        }

        let dec_before = decreases.as_ref().and_then(|d| {
            let e = self.contract_measure_on(d, &mut body_st, &HashMap::new());
            if let Some(ref le) = e {
                let non_neg = Formula::ge(le.clone(), LinExpr::constant(0));
                self.check_obligation(
                    f,
                    &mut body_st,
                    &non_neg,
                    Obligation {
                        code: "E_LOOP_DEC_NEG",
                        msg: &format!(
                            "termination measure `{}` may be negative inside loop",
                            d.to_source()
                        ),
                        violated: Some(format!("{} >= 0", d.to_source())),
                        span: &d.span,
                        hint: "strengthen loop invariant `inv` to prove termination measure >= 0",
                    },
                );
            } else {
                self.push_undecidable(f, d);
            }
            e
        });

        let bottom = crate::loops::bottom_exit(cond, body);
        let iteration = bottom.as_ref().map_or(body.as_slice(), |b| b.prefix);
        let body_returns = self.verify_block(f, iteration, &mut body_st, fn_ret_ty);
        body_st.active_loop_invs.pop();

        let mut exit_st = None;
        if let (Some(bottom), false) = (&bottom, body_returns) {
            let meaning = self.eval_condition(f, bottom.exit, &mut body_st);
            let mut out = body_st.clone();
            if let Some((leaves, stays)) = meaning {
                out.assume_guard(leaves);
                body_st.assume_guard(stays);
            }
            self.verify_stmt(f, bottom.step, &mut body_st, fn_ret_ty);
            exit_st = Some(out);
        }

        if !body_returns {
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

            let measure = decreases.as_ref().zip(dec_before);
            self.check_loop_preservation(f, &mut body_st, (invariants, measure), &pre_loop_roots);
        }

        for br in &body_st.break_states {
            for (var, (rname, own, status)) in &br.linear_state {
                if !pre_linear_keys.contains(var) {
                    if *own == Ownership::Own {
                        if let ResourceStatus::Live(cur_s) = status {
                            self.emit_fn_diag(
                                f,
                                "E_RESOURCE_LEAK",
                                &stmt.span,
                                format!("linear resource leak on `break`: `{}: {}@{}` was not consumed before breaking", var, rname, cur_s),
                                Some(format!("linear resource {} consumed before break", var)),
                                format!("consume `{}` before `break`", var),
                            );
                        }
                    }
                } else if let Some((_, _, pre_stat)) = pre_linear.get(var) {
                    if !pre_stat.same_state(status) {
                        self.emit_fn_diag(
                            f,
                            "E_LINEAR_LOOP_VIOLATION",
                            &stmt.span,
                            format!("outer linear resource '{}' changed state before `break` ({:?} -> {:?})", var, pre_stat, status),
                            Some(format!("loop preserves linear state of {}", var)),
                            format!("preserve outer resource '{}' state across loop breaks", var),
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
            out.drop_scoped_locals(&st.var_types.keys().cloned().collect());
            out.proven_obligations = st.proven_obligations;
            out.eliminated_bounds_checks = st.eliminated_bounds_checks;
            out.eliminated_div_checks = st.eliminated_div_checks;
            out.ssa_counter = st.ssa_counter;
            out.break_states = std::mem::take(&mut st.break_states);
            *st = out;
            return false;
        }

        self.havoc_assigned_set(st, &assigned);
        for inv in invariants {
            if let Some(inv_form) = self.contract_formula(inv, st, &HashMap::new()) {
                st.path_conds.push(inv_form);
            }
        }
        let exit_fact = if stmts_contain_break(body) {
            None
        } else {
            self.loop_exit_fact(f, cond, st)
        };
        match exit_fact {
            Some(exited) => st.assume_guard(exited),
            None => self.unmodeled_assumption = true,
        }
        false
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
                self.check_obligation(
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
                );
            } else {
                self.push_undecidable_once(f, inv);
            }
        }

        if let Some((d_expr, d_before)) = measure {
            if let Some(d_after) =
                self.contract_measure(d_expr, body_st, &mut loop_scope_st, &HashMap::new())
            {
                let dec_goal = Formula::And(vec![
                    Formula::lt(d_after.clone(), d_before),
                    Formula::ge(d_after, LinExpr::constant(0)),
                ]);
                self.check_obligation(
                    f,
                    body_st,
                    &dec_goal,
                    Obligation {
                        code: "E_LOOP_NO_PROGRESS",
                        msg: &format!("termination measure `{}` does not strictly decrease (risk of infinite loop)", d_expr.to_source()),
                        violated: Some(format!("{0}' < {0} && {0}' >= 0", d_expr.to_source())),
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
        for v in assigned {
            if let Some(root) = marked_array(v) {
                self.havoc_array(st, root);
                continue;
            }
            self.havoc_array(st, v);
            let hv = st.fresh(v);
            st.bind_ssa(v.clone(), hv.clone());
            st.buf_caps.remove(v);
            self.assume_range_for_ssa_key(st, v, &hv);

            if let Some(ty) = self.resolve_ssa_key_type(st, v) {
                match ty {
                    Type::Slice(_) => {
                        let len_key = format!("{}.len", v);
                        let lhv = st.fresh(&len_key);
                        st.bind_ssa(len_key.clone(), lhv.clone());
                        st.slice_len_keys.insert(len_key);
                        st.assume_slice_len_range(&lhv);
                    }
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
            self.assume_invariants_along(st, v);
        }
    }

    /// What holds after `cond` evaluated to false. A condition with calls is evaluated once more
    /// on the exit state so their postconditions apply; its checks were already made in the body.
    fn loop_exit_fact(&mut self, f: &FnDecl, cond: &Expr, st: &mut VerifyState) -> Option<Formula> {
        if !has_call(cond) {
            return self
                .bool_meaning_of(cond, st, &HashMap::new())
                .map(|(_, no)| no);
        }
        let reported = self.diagnostics.len();
        let linear = st.linear_state.clone();
        let counters = (
            st.proven_obligations,
            st.eliminated_bounds_checks,
            st.eliminated_div_checks,
        );
        let meaning = self.eval_condition(f, cond, st);
        self.diagnostics.truncate(reported);
        st.linear_state = linear;
        (
            st.proven_obligations,
            st.eliminated_bounds_checks,
            st.eliminated_div_checks,
        ) = counters;
        meaning.map(|(_, no)| no)
    }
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
                if !arms.is_empty() && arms.iter().all(|a| stmts_always_exit_loop(&a.body)) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}
