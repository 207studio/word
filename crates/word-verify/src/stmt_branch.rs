use crate::array_ssa::is_element;
use crate::confirm::{Guard, Term};
use crate::state::{ResourceStatus, VerifyState};
use crate::struct_ssa::Scrutinee;
use crate::UnitCx;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::rc::Rc;
use word_ast::ast::*;
use word_smt::{Formula, LinExpr};

impl<'a> UnitCx<'_, 'a> {
    #[inline(never)]
    pub(crate) fn if_stmt(
        &mut self,
        f: &FnDecl,
        stmt: &Stmt,
        st: &mut VerifyState,
        fn_ret_ty: &Type,
    ) -> bool {
        let StmtKind::If {
            cond,
            then_body,
            else_body,
        } = &stmt.kind
        else {
            return false;
        };
        // SOUNDNESS FIX (Mythos): NEVER default opaque condition to Formula::True!
        let meaning = self.eval_condition(f, cond, st);
        let (cond_form, else_form) = meaning.map_or((None, None), |(y, n)| (Some(y), Some(n)));
        let outer_linear_keys: HashSet<String> = st.linear_state.keys().cloned().collect();
        let pre_breaks = st.break_states.len();

        let mut then_st = st.clone();
        if let Some(ref cf) = cond_form {
            then_st.assume_guard(cf.clone());
        } else {
            self.extract_then_conjuncts(cond, st, &mut then_st.path_conds);
        }
        let then_ret = self.verify_block(
            f,
            then_body,
            &mut then_st,
            fn_ret_ty,
            &self.facts.path.child(0),
        );
        if !then_ret {
            self.check_scoped_leaks(f, &then_st, &outer_linear_keys, &stmt.span);
        }

        // Advance ssa_counter before cloning `else_st` so then/else never collide on fresh SSA names!
        let mut else_st = st.clone();
        else_st.ssa_counter = then_st.ssa_counter;
        if let Some(ref ef) = else_form {
            else_st.assume_guard(ef.clone());
        }
        let else_ret = self.verify_block(
            f,
            else_body,
            &mut else_st,
            fn_ret_ty,
            &self.facts.path.child(1),
        );
        if !else_ret {
            self.check_scoped_leaks(f, &else_st, &outer_linear_keys, &stmt.span);
        }

        st.proven_obligations += (then_st.proven_obligations - st.proven_obligations)
            + (else_st.proven_obligations - st.proven_obligations);
        st.eliminated_bounds_checks += (then_st.eliminated_bounds_checks
            - st.eliminated_bounds_checks)
            + (else_st.eliminated_bounds_checks - st.eliminated_bounds_checks);
        st.eliminated_div_checks += (then_st.eliminated_div_checks - st.eliminated_div_checks)
            + (else_st.eliminated_div_checks - st.eliminated_div_checks);

        let mut new_breaks = Vec::new();
        new_breaks.extend(then_st.break_states.iter().skip(pre_breaks).cloned());
        new_breaks.extend(else_st.break_states.iter().skip(pre_breaks).cloned());

        if then_ret && else_ret {
            st.break_states.extend(new_breaks);
            true
        } else if then_ret && !else_ret {
            let obs = st.proven_obligations;
            let bnds = st.eliminated_bounds_checks;
            let divs = st.eliminated_div_checks;
            *st = else_st;
            st.proven_obligations = obs;
            st.eliminated_bounds_checks = bnds;
            st.eliminated_div_checks = divs;
            st.break_states.truncate(pre_breaks);
            st.break_states.extend(new_breaks);
            false
        } else if !then_ret && else_ret {
            let obs = st.proven_obligations;
            let bnds = st.eliminated_bounds_checks;
            let divs = st.eliminated_div_checks;
            *st = then_st;
            st.proven_obligations = obs;
            st.eliminated_bounds_checks = bnds;
            st.eliminated_div_checks = divs;
            st.break_states.truncate(pre_breaks);
            st.break_states.extend(new_breaks);
            false
        } else {
            for (k, (_, _, t_stat)) in &then_st.linear_state {
                if st.linear_state.contains_key(k) {
                    if let Some((_, _, e_stat)) = else_st.linear_state.get(k) {
                        if !t_stat.same_state(e_stat) {
                            self.emit_fn_diag(
                                f,
                                "E_LINEAR_BRANCH_DIVERGE",
                                &stmt.span,
                                format!(
                                    "linear resource '{}' has inconsistent states across if/else branches ({:?} vs {:?})",
                                    k, t_stat, e_stat
                                ),
                                Some(format!("linear state agreement for {}", k)),
                                format!("ensure both branches leave '{}' in the same state or consumed", k),
                            );
                        }
                    }
                }
            }

            // Conservative view propagation across branches
            for (k, own) in &then_st.var_ownership {
                if *own == Ownership::View && st.var_types.contains_key(k) {
                    st.var_ownership.insert(k.clone(), Ownership::View);
                }
            }
            for (k, own) in &else_st.var_ownership {
                if *own == Ownership::View && st.var_types.contains_key(k) {
                    st.var_ownership.insert(k.clone(), Ownership::View);
                }
            }
            for v in then_st
                .ro_enum_vars
                .iter()
                .chain(else_st.ro_enum_vars.iter())
            {
                if st.var_types.contains_key(v) {
                    st.ro_enum_vars.insert(v.clone());
                }
            }
            st.view_fields.extend(then_st.view_fields.iter().cloned());
            st.view_fields.extend(else_st.view_fields.iter().cloned());

            // Mythos #2: Intersect buf_caps and union freed_bufs / derived freed_slices!
            Self::merge_branch_memory_state(st, &[&then_st, &else_st]);
            let depth = st.witness_guards.len();
            let narrowed = then_st.witness_guards.len() > depth + 1
                || else_st.witness_guards.len() > depth + 1;
            if narrowed {
                let paths = [&then_st, &else_st]
                    .map(|arm| Formula::And(arm.witness_guards[depth..].to_vec()));
                st.witness_guards.push(Formula::Or(paths.into()));
            }

            let mut modified = BTreeSet::new();
            for (k, v) in &then_st.ssa_map {
                if st.ssa_map.get(k) != Some(v)
                    && (st.var_types.contains_key(k) || k.contains('.'))
                    && !st.stale_element(k)
                {
                    modified.insert(k.clone());
                }
            }
            for (k, v) in &else_st.ssa_map {
                if st.ssa_map.get(k) != Some(v)
                    && (st.var_types.contains_key(k) || k.contains('.'))
                    && !st.stale_element(k)
                {
                    modified.insert(k.clone());
                }
            }
            st.ssa_counter = then_st.ssa_counter.max(else_st.ssa_counter);
            let pre_path_len = st.path_conds.len();
            let then_new = then_st.join_weight(pre_path_len);
            let else_new = else_st.join_weight(pre_path_len);
            let or_count = st.scalar_or_count();

            let mut merged_pairs: Vec<(String, String, String)> =
                Vec::with_capacity(modified.len());
            for var in modified.clone() {
                let t_ssa = then_st.current_ssa(&var);
                let e_ssa = else_st.current_ssa(&var);
                let merged = st.fresh(&var);
                st.bind_ssa(var.clone(), merged.clone());
                merge_buf_cap(st, &[&then_st, &else_st], &var);
                self.assume_range_for_ssa_key(st, &var, &merged);
                if let (Some(cf), Some(ef)) = (&cond_form, &else_form) {
                    let arms = vec![
                        (
                            Rc::new(Guard {
                                condition: cf.clone(),
                                facts: None,
                            }),
                            LinExpr::var(&t_ssa),
                        ),
                        (
                            Rc::new(Guard {
                                condition: ef.clone(),
                                facts: None,
                            }),
                            LinExpr::var(&e_ssa),
                        ),
                    ];
                    st.define(&merged, Term::Branch(arms));
                }
                merged_pairs.push((merged, t_ssa, e_ssa));
            }
            let element_only = merged_pairs.iter().all(|(merged, ..)| is_element(merged));
            let joined = (element_only || or_count < 8)
                && then_new <= 64
                && else_new <= 64
                && st.admit_join(merged_pairs.iter().map(|p| p.0.as_str()), narrowed);
            let inner_or = |branch: &VerifyState| {
                branch
                    .path_conds
                    .iter()
                    .skip(pre_path_len)
                    .any(|f| matches!(f, Formula::Or(_)))
            };
            self.unmodeled_assumption |= (narrowed || !merged_pairs.is_empty())
                && (!joined || (or_count >= 4 && (inner_or(&then_st) || inner_or(&else_st))));
            if joined {
                let mut then_branch = Vec::new();
                for (merged, t_ssa, _) in &merged_pairs {
                    then_branch.push(Formula::eq(LinExpr::var(merged), LinExpr::var(t_ssa)));
                }
                if let Some(ref cf) = cond_form {
                    then_branch.push(cf.clone());
                }
                let keep_inner_or = or_count < 4;
                then_branch.extend(
                    then_st
                        .path_conds
                        .iter()
                        .skip(pre_path_len)
                        .filter(|f| keep_inner_or || !matches!(f, Formula::Or(_)))
                        .cloned(),
                );
                let mut else_branch = Vec::new();
                for (merged, _, e_ssa) in &merged_pairs {
                    else_branch.push(Formula::eq(LinExpr::var(merged), LinExpr::var(e_ssa)));
                }
                if let Some(ref ef) = else_form {
                    else_branch.push(ef.clone());
                }
                else_branch.extend(
                    else_st
                        .path_conds
                        .iter()
                        .skip(pre_path_len)
                        .filter(|f| keep_inner_or || !matches!(f, Formula::Or(_)))
                        .cloned(),
                );
                st.path_conds.push(Formula::Or(vec![
                    Formula::And(then_branch),
                    Formula::And(else_branch),
                ]));
            }
            for var in &modified {
                self.join_range(st, var, &[&then_st, &else_st]);
                self.assume_invariants_along(st, var);
            }
            for (k, val) in then_st.linear_state.into_inner() {
                if st.linear_state.contains_key(&k) {
                    st.linear_state.insert(k, val);
                }
            }
            st.break_states.extend(new_breaks);
            false
        }
    }

    #[inline(never)]
    pub(crate) fn match_stmt(
        &mut self,
        f: &FnDecl,
        stmt: &Stmt,
        st: &mut VerifyState,
        fn_ret_ty: &Type,
    ) -> bool {
        let StmtKind::Match { scrutinee, arms } = &stmt.kind else {
            return false;
        };
        let scr_info = self.verify_expr_info(f, scrutinee, st);
        let match_ty = scr_info.ty.clone();
        let scr_lin = scr_info.lin.clone();
        let scr_is_view = scr_info.is_view;
        let scr_buf_origins = scr_info.buf_origins;
        let scr_is_freed_slice = scr_info.is_freed_slice;
        let scr_is_linear_enum =
            matches!(&scr_info.ty, Some(Type::Enum(en)) if is_builtin_os_result_enum(en));
        if scr_is_linear_enum {
            if let ExprKind::Var(vname) = &scrutinee.kind {
                if let Some((rname, own, status)) = st.linear_state.get(vname).cloned() {
                    if own == Ownership::View {
                        self.emit_fn_diag(
                            f,
                            "E_VIEW_MOVE",
                            &scrutinee.span,
                            format!(
                                "cannot match-consume borrowed `view` linear result '{}'",
                                vname
                            ),
                            Some(format!("own {}", rname)),
                            format!("match an `own {}` value", rname),
                        );
                    }
                    if let ResourceStatus::Live(_) = status {
                        st.linear_state.insert(
                            vname.clone(),
                            (rname, own, ResourceStatus::Consumed(scrutinee.span.line)),
                        );
                    }
                }
            }
        }
        let outer_linear_keys: HashSet<String> = st.linear_state.keys().cloned().collect();
        let pre_breaks = st.break_states.len();
        let pre_path_len = st.path_conds.len();

        let (scr_enum_name, scr_enum_args): (Option<String>, Vec<Type>) = match &scr_info.ty {
            Some(Type::Enum(en)) => (Some(en.clone()), Vec::new()),
            Some(Type::Generic { name: en, args }) if self.enums.contains_key(en) => {
                (Some(en.clone()), args.clone())
            }
            _ => match &scrutinee.kind {
                ExprKind::Var(v) => match st.var_types.get(v) {
                    Some(Type::Enum(en)) => (Some(en.clone()), Vec::new()),
                    Some(Type::Generic { name: en, args }) if self.enums.contains_key(en) => {
                        (Some(en.clone()), args.clone())
                    }
                    _ => (None, Vec::new()),
                },
                ExprKind::EnumVariant {
                    enum_name,
                    type_args,
                    ..
                } => (Some(enum_name.clone()), type_args.clone()),
                ExprKind::Call { .. } => match self
                    .signature_at(f, scrutinee, self.facts.expr)
                    .map(|s| s.ret_ty.clone())
                {
                    Some(Type::Enum(en)) => (Some(en), Vec::new()),
                    Some(Type::Generic { name: en, args }) if self.enums.contains_key(&en) => {
                        (Some(en), args)
                    }
                    _ => (None, Vec::new()),
                },
                _ => (None, Vec::new()),
            },
        };
        let mut covered_variants: HashSet<String> = HashSet::new();
        let mut seen_true = false;
        let mut seen_false = false;

        let mut all_return = !arms.is_empty();
        let mut narrowed = false;
        let mut has_wildcard = false;
        let mut neg_pats: Vec<Formula> = Vec::new();
        let mut surviving_arms: Vec<VerifyState> = Vec::new();
        let mut new_breaks = Vec::new();

        for (arm_index, arm) in arms.iter().enumerate() {
            let mut arm_st = st.clone();
            for neg in &neg_pats {
                arm_st.assume_guard(neg.clone());
            }
            if let Some(ref pat) = arm.pattern {
                self.check_pattern(f, match_ty.as_ref(), pat);
                if let ExprKind::EnumVariant {
                    enum_name, variant, ..
                } = &pat.kind
                {
                    if let Some(vdecl) = self
                        .enums
                        .get(enum_name)
                        .and_then(|m| m.get(variant))
                        .cloned()
                    {
                        if scr_enum_name.as_deref() == Some(enum_name.as_str()) {
                            covered_variants.insert(variant.clone());
                        }
                        if let Some(ref bname) = arm.binding {
                            if let Some(ref raw_pty) = vdecl.payload {
                                let sub_pty = self.subst_enum_payload(
                                    &f.crate_name,
                                    enum_name,
                                    &scr_enum_args,
                                    raw_pty,
                                );
                                let pty =
                                    self.resolve_type(&sub_pty, &f.name, &f.crate_name, &pat.span);
                                let pty = self
                                    .backend_type(
                                        &f.crate_name,
                                        Some(&pty),
                                        self.facts.payload_ty(arm_index),
                                    )
                                    .unwrap_or(pty);
                                self.bind_match_payload(
                                    &mut arm_st,
                                    bname,
                                    &pty,
                                    Scrutinee {
                                        is_view: scr_is_view,
                                        buf_origins: &scr_buf_origins,
                                        is_freed_slice: scr_is_freed_slice,
                                        is_stack_slice: scr_info.is_stack_slice,
                                        value: scr_info.lin.as_ref(),
                                    },
                                );
                                if arm.inout {
                                    arm_st.var_ownership.insert(bname.clone(), Ownership::Inout);
                                    self.forget_loan_source(f, &mut arm_st, scrutinee);
                                }
                            } else {
                                self.emit_fn_diag(
                                    f,
                                    "E_TYPE_MISMATCH",
                                    &pat.span,
                                    format!(
                                        "enum variant `{}::{}` has no payload to bind to `{}`",
                                        enum_name, variant, bname
                                    ),
                                    None,
                                    format!(
                                        "remove payload binding `({})` from pattern `{}::{}`",
                                        bname, enum_name, variant
                                    ),
                                );
                            }
                        } else if let Some(ref raw_pty) = vdecl.payload {
                            let sub_pty = self.subst_enum_payload(
                                &f.crate_name,
                                enum_name,
                                &scr_enum_args,
                                raw_pty,
                            );
                            let pty =
                                self.resolve_type(&sub_pty, &f.name, &f.crate_name, &pat.span);
                            if pty.is_linear() {
                                self.emit_fn_diag(
                                    f,
                                    "E_RESOURCE_LEAK",
                                    &pat.span,
                                    format!(
                                        "linear resource leak: discarding linear payload `{}` of `{}::{}`",
                                        pty.display(),
                                        enum_name,
                                        variant
                                    ),
                                    Some(format!("bind and consume `{}`", pty.display())),
                                    format!("bind `{}::{}(h)` and close/consume `h`", enum_name, variant),
                                );
                            }
                        }
                    } else {
                        self.emit_fn_diag(
                            f,
                            "E_UNKNOWN_VARIANT",
                            &pat.span,
                            format!(
                                "unknown enum variant `{}::{}` in match pattern",
                                enum_name, variant
                            ),
                            None,
                            format!("check declared variants of enum `{}`", enum_name),
                        );
                    }
                } else if let Some(ref bname) = arm.binding {
                    self.emit_fn_diag(
                        f,
                        "E_TYPE_MISMATCH",
                        &pat.span,
                        format!(
                            "match pattern `{}` cannot bind payload `{}` (not an enum variant)",
                            pat.to_source(),
                            bname
                        ),
                        None,
                        "bind payloads only on payload-carrying enum variant patterns".to_string(),
                    );
                }
                if matches!(pat.kind, ExprKind::Bool(_)) {
                    if match_ty == Some(Type::Bool) {
                        if matches!(pat.kind, ExprKind::Bool(true)) {
                            seen_true = true;
                        } else {
                            seen_false = true;
                        }
                        let bool_mean = self
                            .bool_meaning_of(scrutinee, st, &HashMap::new())
                            .or_else(|| scr_lin.as_ref().map(|sl| st.bool_meaning(sl)));
                        if let Some((yes, no)) = bool_mean {
                            if matches!(pat.kind, ExprKind::Bool(true)) {
                                arm_st.assume_guard(yes);
                                neg_pats.push(no);
                            } else {
                                arm_st.assume_guard(no);
                                neg_pats.push(yes);
                            }
                        } else {
                            self.unmodeled_assumption = true;
                        }
                    }
                } else if let (Some(ref sl), Some(pl)) =
                    (&scr_lin, self.expr_to_lin(pat, st, &HashMap::new()))
                {
                    let eq_f = Formula::eq(sl.clone(), pl);
                    arm_st.assume_guard(eq_f.clone());
                    neg_pats.push(Formula::negation(eq_f));
                } else {
                    self.unmodeled_assumption = true;
                }
            } else {
                has_wildcard = true;
                if scr_is_linear_enum && !covered_variants.contains("Ok") {
                    self.emit_fn_diag(
                        f,
                        "E_RESOURCE_LEAK",
                        &stmt.span,
                        "linear resource leak: wildcard `_` arm would discard an unhandled linear `Ok` handle".to_string(),
                        Some("explicitly match `Ok(h)` and close `h`".to_string()),
                        "match `Ok(h)` explicitly before `_` and close `h`".to_string(),
                    );
                }
            }
            let guard_count = arm_st.witness_guards.len();
            let arm_ret = self.verify_block(
                f,
                &arm.body,
                &mut arm_st,
                fn_ret_ty,
                &self.facts.path.child(arm_index),
            );
            narrowed |= arm_ret || arm_st.witness_guards.len() > guard_count;
            st.proven_obligations += arm_st.proven_obligations - st.proven_obligations;
            st.eliminated_bounds_checks +=
                arm_st.eliminated_bounds_checks - st.eliminated_bounds_checks;
            st.eliminated_div_checks += arm_st.eliminated_div_checks - st.eliminated_div_checks;
            st.ssa_counter = st.ssa_counter.max(arm_st.ssa_counter);
            new_breaks.extend(arm_st.break_states.iter().skip(pre_breaks).cloned());
            if !arm_ret {
                self.check_scoped_leaks(f, &arm_st, &outer_linear_keys, &stmt.span);
                if let Some(ref bname) = arm.binding {
                    arm_st.restore_shadowed_var(st, bname);
                }
                all_return = false;
                surviving_arms.push(arm_st);
            }
        }

        // Exhaustiveness check for enum matches
        let mut is_exhaustive = has_wildcard;
        if let Some(ref ename) = scr_enum_name {
            if !has_wildcard {
                if let Some(all_vars) = self.enum_order.get(ename) {
                    let missing: Vec<String> = all_vars
                        .iter()
                        .filter(|v| !covered_variants.contains(*v))
                        .cloned()
                        .collect();
                    if missing.is_empty() {
                        is_exhaustive = true;
                    } else {
                        self.emit_fn_diag(
                            f,
                            "E_NON_EXHAUSTIVE_MATCH",
                            &stmt.span,
                            format!(
                                "non-exhaustive match on enum `{}`: missing variant(s) {}",
                                ename,
                                missing.join(", ")
                            ),
                            Some(format!("exhaustive match over {}", ename)),
                            format!(
                                "add arms for {} or a wildcard `_ => ...` arm",
                                missing.join(", ")
                            ),
                        );
                    }
                }
            }
        } else if match_ty == Some(Type::Bool) && seen_true && seen_false {
            is_exhaustive = true;
        }

        if !is_exhaustive {
            let mut fallthrough = st.clone();
            for neg in neg_pats {
                fallthrough.assume_guard(neg);
            }
            surviving_arms.push(fallthrough);
            all_return = false;
        }

        st.break_states.extend(new_breaks);

        if all_return && is_exhaustive {
            return true;
        }

        if let Some(first_arm) = surviving_arms.first() {
            for other_arm in surviving_arms.iter().skip(1) {
                for k in &outer_linear_keys {
                    if let (Some((_, _, s1)), Some((_, _, s2))) =
                        (first_arm.linear_state.get(k), other_arm.linear_state.get(k))
                    {
                        if !s1.same_state(s2) {
                            self.emit_fn_diag(
                                f,
                                "E_LINEAR_BRANCH_DIVERGE",
                                &stmt.span,
                                format!(
                                    "linear resource '{}' has inconsistent states across match arms ({:?} vs {:?})",
                                    k, s1, s2
                                ),
                                Some(format!("linear state agreement for {}", k)),
                                format!("ensure all non-returning match arms leave '{}' in the same state", k),
                            );
                        }
                    }
                }
            }

            for arm_st in &surviving_arms {
                for (k, own) in &arm_st.var_ownership {
                    if *own == Ownership::View && st.var_types.contains_key(k) {
                        st.var_ownership.insert(k.clone(), Ownership::View);
                    }
                }
                for v in &arm_st.ro_enum_vars {
                    if st.var_types.contains_key(v) {
                        st.ro_enum_vars.insert(v.clone());
                    }
                }
                st.view_fields.extend(arm_st.view_fields.iter().cloned());
            }

            // Mythos #2: Intersect buf_caps and union freed_bufs / derived freed_slices!
            let arm_refs: Vec<&VerifyState> = surviving_arms.iter().collect();
            Self::merge_branch_memory_state(st, &arm_refs);

            let mut modified = BTreeSet::new();
            for arm_st in &surviving_arms {
                for (k, v) in &arm_st.ssa_map {
                    let root = k.split('.').next().unwrap_or(k);
                    if st.ssa_map.get(k) != Some(v)
                        && st.var_types.contains_key(root)
                        && !st.stale_element(k)
                    {
                        modified.insert(k.clone());
                    }
                }
            }
            let guards = arm_guards(st, &surviving_arms, pre_path_len, narrowed);
            let mut merged_pairs: Vec<(String, String)> = Vec::with_capacity(modified.len());
            for var in modified {
                let merged = st.fresh(&var);
                st.bind_ssa(var.clone(), merged.clone());
                merge_buf_cap(st, &surviving_arms.iter().collect::<Vec<_>>(), &var);
                self.assume_range_for_ssa_key(st, &var, &merged);
                st.define(&merged, joined_value(&guards, &surviving_arms, &var));
                merged_pairs.push((var, merged));
            }
            let joined = surviving_arms.len() <= 8
                && st.admit_join(merged_pairs.iter().map(|p| p.0.as_str()), narrowed);
            self.unmodeled_assumption |= !joined && (narrowed || !merged_pairs.is_empty());
            if joined {
                let mut disj = Vec::new();
                for arm_st in &surviving_arms {
                    let mut branch = Vec::new();
                    for (var, merged) in &merged_pairs {
                        let a_ssa = arm_st.current_ssa(var);
                        branch.push(Formula::eq(LinExpr::var(merged), LinExpr::var(&a_ssa)));
                    }
                    branch.extend(arm_st.path_conds.iter().skip(pre_path_len).cloned());
                    disj.push(Formula::And(branch));
                }
                if !disj.is_empty() {
                    st.path_conds.push(Formula::Or(disj));
                }
            }
            for (var, _) in &merged_pairs {
                self.join_range(st, var, &arm_refs);
                self.assume_invariants_along(st, var);
            }

            for k in &outer_linear_keys {
                if let Some(val) = first_arm.linear_state.get(k).cloned() {
                    st.linear_state.insert(k.clone(), val);
                }
            }
        }
        false
    }

    pub(crate) fn subst_enum_payload(
        &self,
        crate_name: &str,
        enum_name: &str,
        type_args: &[Type],
        raw_pty: &Type,
    ) -> Type {
        if type_args.is_empty() {
            return raw_pty.clone();
        }
        let Some(decl) = self.types.enum_decl(crate_name, enum_name) else {
            return raw_pty.clone();
        };
        let map: HashMap<String, Type> = decl
            .type_params
            .iter()
            .cloned()
            .zip(type_args.iter().cloned())
            .collect();
        subst_stmt_ty(raw_pty, &map)
    }
}

pub(crate) fn arm_guards(
    st: &mut VerifyState,
    arms: &[VerifyState],
    shared: usize,
    narrowed: bool,
) -> Vec<Rc<Guard>> {
    let depth = st.witness_guards.len();
    let guards: Vec<_> = arms
        .iter()
        .map(|arm| {
            Rc::new(Guard {
                condition: Formula::And(arm.witness_guards[depth..].to_vec()),
                facts: Some(Formula::And(
                    arm.path_conds.iter().skip(shared).cloned().collect(),
                )),
            })
        })
        .collect();
    if narrowed {
        st.witness_guards.push(Formula::Or(
            guards.iter().map(|g| g.condition.clone()).collect(),
        ));
    }
    guards
}

pub(crate) fn joined_value(guards: &[Rc<Guard>], arms: &[VerifyState], var: &str) -> Term {
    let values = arms.iter().map(|arm| LinExpr::var(arm.current_ssa(var)));
    Term::Branch(guards.iter().cloned().zip(values).collect())
}

/// A variable reassigned or bound in every surviving branch keeps a capacity they all agree on.
pub(crate) fn merge_buf_cap(st: &mut VerifyState, branches: &[&VerifyState], var: &str) {
    let mut caps = branches.iter().map(|b| b.buf_caps.get(var));
    match caps.next().flatten() {
        Some(first) if caps.all(|c| c == Some(first)) => {
            st.buf_caps.insert(var.to_string(), first.clone());
        }
        _ => {
            st.buf_caps.remove(var);
        }
    }
}

fn subst_stmt_ty(ty: &Type, map: &HashMap<String, Type>) -> Type {
    match ty {
        Type::TypeParam(p) => map.get(p).cloned().unwrap_or_else(|| ty.clone()),
        Type::Slice(e) => Type::Slice(Box::new(subst_stmt_ty(e, map))),
        Type::Array(e, n) => Type::Array(Box::new(subst_stmt_ty(e, map)), *n),
        Type::NamedArray(e, n) => Type::NamedArray(Box::new(subst_stmt_ty(e, map)), n.clone()),
        Type::Generic { name, args } => Type::Generic {
            name: name.clone(),
            args: args.iter().map(|a| subst_stmt_ty(a, map)).collect(),
        },
        other => other.clone(),
    }
}
