use crate::array_ssa::is_element;
use crate::confirm::{Guard, Term};
use crate::interval::extract_lin_bounds;
use crate::prove::{formula_vars, same_formula};
use crate::state::{ResourceStatus, VerifyState};
use crate::struct_ssa::Scrutinee;
use crate::UnitCx;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::rc::Rc;
use word_ast::ast::*;
use word_smt::{Formula, LinExpr};

mod cells;
mod float;
#[cfg(test)]
mod join;

impl VerifyState {
    pub(crate) fn assume_match_arms(
        &mut self,
        arms: &[Self],
        merged: &[(String, String)],
        shared: usize,
    ) {
        let facts = |arm: &Self| {
            merged
                .iter()
                .map(|(var, phi)| {
                    Formula::eq(LinExpr::var(phi), LinExpr::var(arm.current_ssa(var)))
                })
                .chain(arm.path_conds.iter().skip(shared).cloned())
                .collect::<Vec<_>>()
        };
        match arms {
            [] => {}
            [arm] => self.path_conds.extend(facts(arm)),
            _ => self.path_conds.push(Formula::Or(
                arms.iter().map(|arm| Formula::And(facts(arm))).collect(),
            )),
        }
    }

    fn arm_assignment(&self, name: &str, shared: usize) -> Option<(LinExpr, Formula)> {
        let value = self.terms.borrow().alias_of(name)?;
        let equation = Formula::eq(LinExpr::var(name), value.clone());
        self.path_conds
            .iter()
            .skip(shared)
            .any(|fact| same_formula(fact, &equation))
            .then_some((value, equation))
    }

    fn literal<'s>(&self, guard: &'s Formula) -> Option<(&'s str, i128)> {
        let Formula::And(parts) = guard else {
            return None;
        };
        let [Formula::Le(test), Formula::Le(opposite)] = parts.as_slice() else {
            return None;
        };
        let (selector, coefficient) = test.coeffs.first_key_value()?;
        if test.coeffs.len() != 1
            || *coefficient != 1
            || !self.bool_ssas.contains(selector)
            || !matches!(test.constant, -1 | 0)
            || test.checked_scale(-1)? != *opposite
        {
            return None;
        }
        Some((selector, -test.constant))
    }

    fn linear_arm<'s>(
        &self,
        arm: &'s Self,
        modified: &BTreeSet<String>,
    ) -> Option<(&'s Formula, Vec<LinExpr>)> {
        let facts: Vec<_> = arm.path_conds.iter().skip(self.path_conds.len()).collect();
        let guard = *facts.first()?;
        let mut definitions = Vec::new();
        let mut values = Vec::with_capacity(modified.len());
        for key in modified {
            let (lo, hi) = self.var_types.get(key)?.int_bounds()?;
            let name = arm.current_ssa(key);
            let incoming = LinExpr::var(&name);
            if self.current_ssa(key) == name {
                values.push(incoming);
                continue;
            }
            let (value, definition) = arm.arm_assignment(&name, self.path_conds.len())?;
            definitions.push(definition);
            definitions.push(Formula::ge(incoming.clone(), LinExpr::constant(lo)));
            definitions.push(Formula::le(incoming, LinExpr::constant(hi)));
            values.push(value);
        }
        facts
            .iter()
            .all(|fact| {
                same_formula(fact, guard) || definitions.iter().any(|f| same_formula(fact, f))
            })
            .then_some((guard, values))
    }

    fn linear_join(
        &mut self,
        arms: &[&Self],
        modified: &BTreeSet<String>,
        narrowed: bool,
        condition: Option<(usize, &[u32])>,
    ) -> Option<Vec<LinExpr>> {
        let [a, b] = arms else {
            return None;
        };
        if narrowed || modified.is_empty() {
            return None;
        }
        let (yes, left) = self.linear_arm(a, modified)?;
        let (no, right) = self.linear_arm(b, modified)?;
        let (selector, bit, run) = if let Some((name, bit)) = self.literal(yes) {
            if self.literal(no)? != (name, 1 - bit) {
                return None;
            }
            (LinExpr::var(name), bit, None)
        } else {
            let (start, _) = condition?;
            let selector = self.path_conds.iter().skip(start).find_map(|fact| {
                let Formula::Le(bound) = fact else {
                    return None;
                };
                let (name, _) = bound.coeffs.first_key_value()?;
                let pair = self.bool_defs.get(name)?;
                if same_formula(yes, &pair.0) && same_formula(no, &pair.1) {
                    Some(LinExpr::var(name))
                } else if same_formula(yes, &pair.1) && same_formula(no, &pair.0) {
                    LinExpr::constant(1).checked_sub(&LinExpr::var(name))
                } else {
                    None
                }
            })?;
            (selector, 1, condition)
        };
        let (zero, one) = if bit == 0 {
            (left, right)
        } else {
            (right, left)
        };
        let values = zero
            .into_iter()
            .zip(one)
            .map(|(base, high)| {
                let delta = high.checked_sub(&base)?.as_const()?;
                base.checked_add(&selector.checked_scale(delta)?)
            })
            .collect::<Option<Vec<_>>>()?;
        if let Some((start, path)) = run {
            self.join_guards(start, path, selector, yes, no);
        }
        Some(values)
    }

    fn join_guards(
        &mut self,
        start: usize,
        path: &[u32],
        bit: LinExpr,
        yes: &Formula,
        no: &Formula,
    ) {
        let mut taken = vec![Formula::eq(bit.clone(), LinExpr::constant(1)), yes.clone()];
        let mut skipped = vec![Formula::eq(bit, LinExpr::constant(0)), no.clone()];
        let mut exact = vec![Formula::Or(vec![
            Formula::And(taken.clone()),
            Formula::And(skipped.clone()),
        ])];
        for branch in [&mut taken, &mut skipped] {
            if let Formula::Or(parts) = &branch[1] {
                if let Some(first) = parts.first() {
                    branch[1] = first.clone();
                }
            }
        }
        for fact in self.path_conds.iter().skip(start) {
            exact.push(fact.clone());
            let (on_true, on_false) = match fact {
                Formula::Or(parts) if parts.len() == 2 => (&parts[1], &parts[0]),
                _ => (fact, fact),
            };
            taken.push(on_true.clone());
            skipped.push(on_false.clone());
        }
        self.path_conds.truncate(start);
        if let Some((_, at)) = self
            .join_run
            .take()
            .filter(|(next, at)| next == path && *at < start)
        {
            let mut tail = self.path_conds.iter().skip(at);
            if let Some(Formula::Or(paths)) = tail.next() {
                if let [Formula::And(all), Formula::And(none), Formula::And(mixed)] =
                    paths.as_slice()
                {
                    taken.extend(all.iter().cloned());
                    skipped.extend(none.iter().cloned());
                    exact.extend(mixed.iter().cloned());
                    let intervening: Vec<_> = tail.cloned().collect();
                    self.path_conds.truncate(at);
                    self.path_conds.extend(intervening);
                }
            }
        }
        let mut next = path.to_vec();
        if let Some(index) = next.last_mut() {
            *index = index.saturating_add(1);
            self.join_run = Some((next, self.path_conds.len()));
        }
        self.path_conds.push(Formula::Or(vec![
            Formula::And(taken),
            Formula::And(skipped),
            Formula::And(exact),
        ]));
    }

    fn offset_hull(key: &str, arms: &[&Self], shared: usize) -> Option<(LinExpr, LinExpr)> {
        fn definition(fact: &Formula, name: &str) -> Option<LinExpr> {
            let Formula::And(parts) = fact else {
                return None;
            };
            if let [Formula::Le(left), Formula::Le(right)] = parts.as_slice() {
                let coefficient = *left.coeffs.get(name)?;
                if matches!(coefficient, -1 | 1) && left.checked_scale(-1)? == *right {
                    let mut value = left.checked_scale(-coefficient)?;
                    value.coeffs.remove(name);
                    return Some(value);
                }
            }
            parts.iter().find_map(|part| definition(part, name))
        }
        let mut incoming = arms.iter().map(|arm| {
            let name = arm.current_ssa(key);
            arm.arm_assignment(&name, shared)
                .map(|(value, _)| value)
                .or_else(|| {
                    arm.path_conds
                        .iter()
                        .skip(shared)
                        .find_map(|f| definition(f, &name))
                })
                .unwrap_or_else(|| LinExpr::var(name))
        });
        let mut lower = incoming.next()?;
        if lower.coeffs.is_empty() {
            return None;
        }
        let mut upper = lower.clone();
        for value in incoming {
            if value.coeffs != lower.coeffs {
                return None;
            }
            lower.constant = lower.constant.min(value.constant);
            upper.constant = upper.constant.max(value.constant);
        }
        Some((lower, upper))
    }

    fn common_differences(&mut self, pairs: &[(String, String)], arms: &[&Self]) {
        let mut classes = HashMap::<Vec<LinExpr>, (String, i128)>::new();
        for (key, phi) in pairs {
            if !self.var_types.get(key).is_some_and(Type::is_integer) {
                continue;
            }
            let mut values: Vec<_> = arms
                .iter()
                .map(|arm| {
                    let name = arm.current_ssa(key);
                    arm.arm_assignment(&name, 0)
                        .map_or_else(|| LinExpr::var(name), |(v, _)| v)
                })
                .collect();
            let Some(base) = values.first().map(|v| v.constant) else {
                continue;
            };
            if values
                .iter_mut()
                .try_for_each(|value| {
                    value.constant = value.constant.checked_sub(base)?;
                    Some(())
                })
                .is_none()
            {
                continue;
            }
            if let Some((other, offset)) = classes.get(&values) {
                if let Some(delta) = base.checked_sub(*offset) {
                    let mut value = LinExpr::var(other);
                    value.constant = delta;
                    self.path_conds.push(Formula::eq(LinExpr::var(phi), value));
                }
            } else {
                classes.insert(values, (phi.clone(), base));
            }
        }
    }

    fn summarize_phi(
        &mut self,
        cx: &UnitCx<'_, '_>,
        key: &str,
        arms: &[&Self],
        shared: usize,
        linear: Option<&LinExpr>,
    ) {
        let name = self.current_ssa(key);
        let merged = LinExpr::var(&name);
        let limits = cx
            .resolve_ssa_key_type(self, key)
            .and_then(|ty| ty.int_bounds());
        let inferred = linear.and_then(|v| {
            v.coeffs
                .iter()
                .try_fold((v.constant, v.constant), |(lo, hi), (name, c)| {
                    let (a, b) = if self.bool_ssas.contains(name) {
                        (0, 1)
                    } else {
                        *self.join_bounds.get(name)?
                    };
                    let (x, y) = (c.checked_mul(a)?, c.checked_mul(b)?);
                    Some((lo.checked_add(x.min(y))?, hi.checked_add(x.max(y))?))
                })
                .or_else(|| extract_lin_bounds(&self.path_conds, v))
        });
        match (inferred, limits) {
            (Some((lo, hi)), Some((min, max)))
                if !self.slice_len_keys.contains(key) && min <= lo && hi <= max =>
            {
                if min == 0 {
                    self.nonneg.insert(name.clone());
                }
            }
            _ => cx.assume_range_for_ssa_key(self, key, &name),
        }
        if let Some(value) = linear {
            if let Some(bounds) = inferred {
                self.join_bounds.insert(name, bounds);
            }
            self.path_conds.push(Formula::eq(merged, value.clone()));
            return;
        }
        let Some((min, max)) = limits else {
            cx.join_float_bounds(self, key, arms);
            return;
        };
        if let Some((lower, upper)) =
            Self::offset_hull(key, arms, shared).or_else(|| Self::offset_hull(key, arms, 0))
        {
            if lower == upper {
                self.path_conds.push(Formula::eq(merged.clone(), lower));
            } else {
                self.path_conds.push(Formula::ge(merged.clone(), lower));
                self.path_conds.push(Formula::le(merged.clone(), upper));
            }
        }
        let bounds = arms.iter().try_fold((max, min), |(lo, hi), arm| {
            let incoming = arm.current_ssa(key);
            let (l, h) = arm
                .join_bounds
                .get(&incoming)
                .copied()
                .or_else(|| extract_lin_bounds(&arm.path_conds, &LinExpr::var(incoming)))?;
            Some((lo.min(l), hi.max(h)))
        });
        if let Some((lo, hi)) = bounds.filter(|(lo, hi)| lo <= hi) {
            self.join_bounds.insert(name, (lo, hi));
            if lo > min {
                self.path_conds
                    .push(Formula::ge(merged.clone(), LinExpr::constant(lo)));
            }
            if hi < max {
                self.path_conds
                    .push(Formula::le(merged, LinExpr::constant(hi)));
            }
        }
    }
}

impl<'a> UnitCx<'_, 'a> {
    #[inline(never)]
    pub(crate) fn if_stmt(
        &mut self,
        f: &FnDecl,
        stmt: &Stmt,
        st: &mut VerifyState,
        fn_ret_ty: &Type,
        _range_guard: bool,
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
        let start = st.path_conds.len();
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

        for (name, ownership) in &st.var_ownership {
            if *ownership != Ownership::Inout
                || [&then_st, &else_st]
                    .iter()
                    .all(|arm| arm.ssa_map.get(name) == st.ssa_map.get(name))
            {
                continue;
            }
            let Some(source) = self.scalar_writeback(f, st, name) else {
                continue;
            };
            for arm in [&mut then_st, &mut else_st] {
                if arm.ssa_map.get(&source) == st.ssa_map.get(&source)
                    && arm.locals.get(name) == st.locals.get(name)
                {
                    arm.bind_ssa(source.clone(), arm.current_ssa(name));
                }
            }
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
            for key in st.ssa_map.keys().filter(|key| key.ends_with(".$cells")) {
                if !then_st.ssa_map.contains_key(key) || !else_st.ssa_map.contains_key(key) {
                    modified.insert(key.clone());
                }
            }
            st.ssa_counter = then_st.ssa_counter.max(else_st.ssa_counter);
            let pre_path_len = st.path_conds.len();
            let then_new = then_st.join_weight(pre_path_len);
            let else_new = else_st.join_weight(pre_path_len);
            let or_count = st.scalar_or_count();
            let arms = [&then_st, &else_st];
            let condition = cond_form
                .as_ref()
                .map(|_| (start, self.facts.path.ordinals()));
            let linear = st.linear_join(&arms, &modified, narrowed, condition);

            let guards = cond_form.as_ref().zip(else_form.as_ref()).map(|(yes, no)| {
                [yes, no].map(|condition| {
                    Rc::new(Guard {
                        condition: condition.clone(),
                        facts: None,
                    })
                })
            });
            let define_branch = |st: &VerifyState, merged: &str, values: [LinExpr; 2]| {
                if let Some(guards) = &guards {
                    st.define(
                        merged,
                        Term::Branch(guards.iter().cloned().zip(values).collect()),
                    );
                }
            };
            let pre_outer_ssa: HashSet<String> = st
                .ssa_map
                .values()
                .cloned()
                .chain(
                    st.var_types
                        .keys()
                        .filter(|k| !st.ssa_map.contains_key(*k))
                        .cloned(),
                )
                .collect();
            let mut merged_pairs: Vec<(String, String, String)> =
                Vec::with_capacity(modified.len());
            let mut outer_merged_indices: Vec<usize> = Vec::new();
            for (index, var) in modified.iter().enumerate() {
                let root = var.split('.').next().unwrap_or(var.as_str());
                if st.var_types.contains_key(root) {
                    outer_merged_indices.push(index);
                }
                let t_ssa = then_st.current_ssa(var);
                let e_ssa = else_st.current_ssa(var);
                let merged = st.fresh(var);
                st.bind_ssa(var.clone(), merged.clone());
                merge_buf_cap(st, &arms, var);
                st.summarize_phi(
                    self,
                    var,
                    &arms,
                    pre_path_len,
                    linear.as_ref().map(|values| &values[index]),
                );
                define_branch(st, &merged, [LinExpr::var(&t_ssa), LinExpr::var(&e_ssa)]);
                merged_pairs.push((merged, t_ssa, e_ssa));
            }
            let element_only = merged_pairs.iter().all(|(merged, ..)| is_element(merged));
            let allow_join = linear.is_none()
                && (element_only || or_count < 8)
                && st.admit_join(merged_pairs.iter().map(|p| p.0.as_str()), narrowed);
            let full_join = allow_join && then_new <= 64 && else_new <= 64;
            let projected_arms = if allow_join && !full_join {
                let keep_inner_or = or_count < 4;
                let project = |arm: &VerifyState, pick: fn(&(String, String, String)) -> &str| {
                    let new_facts: Vec<&Formula> =
                        arm.path_conds.iter().skip(pre_path_len).collect();
                    let fact_vars: Vec<Vec<&str>> = new_facts
                        .iter()
                        .map(|fact| {
                            let mut vars = Vec::new();
                            formula_vars(fact, &mut vars);
                            vars
                        })
                        .collect();
                    let mut frontier: HashSet<&str> = outer_merged_indices
                        .iter()
                        .map(|&idx| pick(&merged_pairs[idx]))
                        .filter(|v| !pre_outer_ssa.contains(*v))
                        .collect();
                    let mut seen_vars: HashSet<&str> = frontier.clone();
                    let mut kept = vec![false; new_facts.len()];
                    let mut kept_count = 0usize;
                    for _ in 0..4 {
                        if frontier.is_empty() || kept_count >= 64 {
                            break;
                        }
                        let mut next_frontier = HashSet::new();
                        for (idx, (&fact, vars)) in new_facts.iter().zip(&fact_vars).enumerate() {
                            if kept[idx] || (!keep_inner_or && matches!(fact, Formula::Or(_))) {
                                continue;
                            }
                            if !vars.is_empty() && vars.iter().any(|v| frontier.contains(v)) {
                                kept[idx] = true;
                                kept_count += 1;
                                for &v in vars {
                                    if !pre_outer_ssa.contains(v) && seen_vars.insert(v) {
                                        next_frontier.insert(v);
                                    }
                                }
                                if kept_count >= 64 {
                                    break;
                                }
                            }
                        }
                        frontier = next_frontier;
                    }
                    let out: Vec<Formula> = new_facts
                        .iter()
                        .enumerate()
                        .filter(|&(idx, _)| kept[idx])
                        .map(|(_, &fact)| fact.clone())
                        .collect();
                    Some(out)
                };
                project(&then_st, |p| p.1.as_str()).zip(project(&else_st, |p| p.2.as_str()))
            } else {
                None
            };
            let joined = full_join || projected_arms.is_some();
            let inner_or = |branch: &VerifyState| {
                branch
                    .path_conds
                    .iter()
                    .skip(pre_path_len)
                    .any(|f| matches!(f, Formula::Or(_)))
            };
            self.unmodeled_assumption |= linear.is_none()
                && (narrowed || !merged_pairs.is_empty())
                && (!full_join || (or_count >= 4 && (inner_or(&then_st) || inner_or(&else_st))));
            if !joined && linear.is_none() && modified.len() > 1 {
                let pairs = modified
                    .iter()
                    .map(|key| (key.clone(), st.current_ssa(key)))
                    .collect::<Vec<_>>();
                st.common_differences(&pairs, &arms);
            }
            let mut branches = [Vec::new(), Vec::new()];
            let selector = cond_form.clone().unwrap_or_else(|| {
                let condition =
                    Formula::eq(LinExpr::var(st.fresh("$branch")), LinExpr::constant(1));
                branches[0].push(condition.clone());
                branches[1].push(Formula::negation(condition.clone()));
                condition
            });
            self.join_cells(st, arms, &modified, &selector);
            self.join_ghost_models(st, arms, &modified, &selector);
            if joined {
                let [mut then_branch, mut else_branch] = branches;
                for (merged, t_ssa, _) in &merged_pairs {
                    then_branch.push(Formula::eq(LinExpr::var(merged), LinExpr::var(t_ssa)));
                }
                if let Some(ref cf) = cond_form {
                    then_branch.push(cf.clone());
                }
                for (merged, _, e_ssa) in &merged_pairs {
                    else_branch.push(Formula::eq(LinExpr::var(merged), LinExpr::var(e_ssa)));
                }
                if let Some(ref ef) = else_form {
                    else_branch.push(ef.clone());
                }
                if let Some((then_proj, else_proj)) = projected_arms {
                    then_branch.extend(then_proj);
                    else_branch.extend(else_proj);
                } else {
                    let keep_inner_or = or_count < 4;
                    then_branch.extend(
                        then_st
                            .path_conds
                            .iter()
                            .skip(pre_path_len)
                            .filter(|f| keep_inner_or || !matches!(f, Formula::Or(_)))
                            .cloned(),
                    );
                    else_branch.extend(
                        else_st
                            .path_conds
                            .iter()
                            .skip(pre_path_len)
                            .filter(|f| keep_inner_or || !matches!(f, Formula::Or(_)))
                            .cloned(),
                    );
                }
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
                    if own != Ownership::Own {
                        self.emit_fn_diag(
                            f,
                            "E_VIEW_MOVE",
                            &scrutinee.span,
                            format!("cannot match-consume borrowed linear result '{}'", vname),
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
        let mut seen_patterns = HashSet::new();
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
                self.check_pattern(f, st, match_ty.as_ref(), pat, &mut seen_patterns);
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
                } else if let Some(eq_f) =
                    self.pattern_guard(st, scrutinee, match_ty.as_ref(), scr_lin.as_ref(), pat)
                {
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
            let linear = st.linear_join(&arm_refs, &modified, narrowed, None);
            let guards = arm_guards(st, &surviving_arms, pre_path_len, narrowed);
            let mut merged_pairs: Vec<(String, String)> = Vec::with_capacity(modified.len());
            for (index, var) in modified.into_iter().enumerate() {
                let merged = st.fresh(&var);
                st.bind_ssa(var.clone(), merged.clone());
                merge_buf_cap(st, &arm_refs, &var);
                st.summarize_phi(
                    self,
                    &var,
                    &arm_refs,
                    pre_path_len,
                    linear.as_ref().map(|values| &values[index]),
                );
                st.define(&merged, joined_value(&guards, &surviving_arms, &var));
                merged_pairs.push((var, merged));
            }
            let joined = surviving_arms.len() == 1
                || linear.is_none()
                    && surviving_arms.len() <= 8
                    && st.admit_join(merged_pairs.iter().map(|p| p.0.as_str()), narrowed);
            if !joined && linear.is_none() && merged_pairs.len() > 1 {
                st.common_differences(&merged_pairs, &arm_refs);
            }
            self.unmodeled_assumption |=
                linear.is_none() && !joined && (narrowed || !merged_pairs.is_empty());
            if joined {
                st.assume_match_arms(&surviving_arms, &merged_pairs, pre_path_len);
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
