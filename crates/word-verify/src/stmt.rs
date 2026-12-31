use crate::borrow;
use crate::cap::fn_canonical_key;
use crate::smt_bridge::Obligation;
use crate::state::{ExprInfo, ResourceStatus, VerifyState};
use crate::UnitCx;
use std::collections::{BTreeSet, HashMap};
use std::rc::Rc;
use word_ast::ast::*;
use word_smt::{Formula, LinExpr, ProveErr};

fn has_output_arithmetic(f: &FnDecl, expr: &Expr) -> bool {
    let mut pending = vec![(expr, false)];
    while let Some((node, arithmetic)) = pending.pop() {
        if let ExprKind::Var(name) = &node.kind {
            if arithmetic
                && (name == "ret"
                    || f.params
                        .iter()
                        .any(|p| p.ownership == Ownership::Inout && p.name == *name))
            {
                return true;
            }
        }
        let arithmetic = arithmetic
            || matches!(
                node.kind,
                ExprKind::BinOp(
                    BinOp::Div
                        | BinOp::Mod
                        | BinOp::Mul
                        | BinOp::BitAnd
                        | BinOp::BitXor
                        | BinOp::BitOr
                        | BinOp::Shl
                        | BinOp::Shr,
                    ..
                )
            );
        pending.extend(
            crate::own::children(node)
                .into_iter()
                .map(|child| (child, arithmetic)),
        );
    }
    false
}

impl<'a> UnitCx<'_, 'a> {
    pub(crate) fn verify_fn(&mut self, unit: crate::unit::UnitId) -> (usize, usize, usize) {
        let f = unit.declaration(self.frozen);
        let mut aliases = word_hash::ProofTypes::default();
        if is_static_instance_name(&f.name) {
            let specs = word_verify_contracts::specification_callees(self.program);
            if let Some(slots) = self.forwarded_captures(f, &specs) {
                aliases = aliases.with_forwarded_captures(slots);
            }
        }
        self.verify_with_aliases(unit, aliases)
    }

    pub(crate) fn verify_with_aliases(
        &mut self,
        unit: crate::unit::UnitId,
        aliases: word_hash::ProofTypes,
    ) -> (usize, usize, usize) {
        self.aliases = aliases;
        let f = unit.declaration(self.frozen);
        self.work_span = f.span;
        let before = self.diagnostics.len();
        let result = self.verify_body(unit);
        self.work.charge(self.work_span, "function verification", 0);
        if let Some(stop) = self.work.exhausted() {
            self.diagnostics.truncate(before);
            self.runtime_checks.clear();
            self.report_limit(f, stop);
            return (0, 0, 0);
        }
        if self.diagnostics.len() > before {
            let mut function_diags = self.diagnostics.split_off(before);
            let fatal = function_diags.iter().any(|d| d.fatal_semantic_error());
            let mut seen = std::collections::HashSet::new();
            let mut undecidable = None;
            let moved: std::collections::HashSet<_> = function_diags
                .iter()
                .filter(|d| d.code == "E_USE_AFTER_MOVE")
                .map(|d| d.span)
                .collect();
            let detailed_frees: std::collections::HashSet<_> = function_diags
                .iter()
                .filter(|d| {
                    d.code == "E_USE_AFTER_FREE"
                        && d.violated_contract.as_deref() != Some("backing buffer live")
                })
                .map(|d| d.span)
                .collect();
            let detailed_views: std::collections::HashSet<_> = function_diags
                .iter()
                .filter(|d| d.code == "E_VIEW_MUTATE" && d.violated_contract.is_some())
                .map(|d| d.span)
                .collect();
            function_diags.retain(|d| {
                if d.code == "E_USE_AFTER_FREE"
                    && (moved.contains(&d.span)
                        || d.violated_contract.as_deref() == Some("backing buffer live")
                            && detailed_frees.contains(&d.span))
                {
                    return false;
                }
                if fatal && d.proof_failure() {
                    return false;
                }
                if d.code == "E_VIEW_MUTATE"
                    && d.violated_contract.is_none()
                    && detailed_views.contains(&d.span)
                {
                    return false;
                }
                if d.code == "E_CONTRACT_UNDECIDABLE" {
                    undecidable.get_or_insert(d.span);
                } else if let Some(at) = undecidable {
                    let enclosing_assertion = d.code == "E_ASSERT_FAIL"
                        && d.span.file_id == at.file_id
                        && (d.line, d.col) < (at.line, at.col);
                    if !enclosing_assertion
                        && matches!(
                            d.cause,
                            crate::DiagCause::UnconfirmedCounterexample
                                | crate::DiagCause::InsufficientInvariant
                                | crate::DiagCause::UnsupportedTheory
                        )
                    {
                        return false;
                    }
                }
                seen.insert((d.code, d.span, d.message.clone()))
            });
            self.diagnostics.extend(function_diags);
        }
        result
    }

    fn verify_body(&mut self, unit: crate::unit::UnitId) -> (usize, usize, usize) {
        let f = unit.declaration(self.frozen);
        self.defaults.clear();
        self.unmodeled_assumption = false;

        // Per-crate capability budget check on every declared effect of `f`.
        for eff in &f.effects {
            self.check_crate_cap_budget(f, eff, None, &f.span);
        }

        // Resolve function return type (rejecting unresolved NamedArray cleanly).
        let fn_ret_ty = self.resolve_type(&f.ret_ty, &f.name, &f.crate_name, &f.span);

        let mut st = VerifyState::new();
        st.crate_name = f.crate_name.clone();
        if self.report_generic(f) {
            return (0, 0, 0);
        }
        let body = crate::shadow::rename_shadowed(f);
        self.enter_hir(unit, &body);
        st.array_escapes = Some(Rc::new(self.array_escapes(f, &body)));
        self.report_undefined_names(f);
        self.lemma = f.is_proof();
        self.report_seal_purity(f);
        let key = fn_canonical_key(f);
        let needs_measure = self.needs_recursion_measure(f, &key);
        self.report_ownership(f, needs_measure);
        self.report_borrows(f);
        self.report_projections(f);
        self.seed_drop_fields(f, &mut st);

        let forwarded = self.aliases.forwarded_captures(&key);
        for (index, p) in f.params.iter().enumerate() {
            let p_ty = self.resolve_type(&p.ty, &f.name, &f.crate_name, &p.span);
            st.var_types.insert(p.name.clone(), p_ty.clone());
            st.var_ownership.insert(p.name.clone(), p.ownership);
            st.bind_ssa(p.name.clone(), p.name.clone());
            if forwarded.contains(&index) {
                continue;
            }
            match &p_ty {
                t if t.is_numeric() || *t == Type::Bool => {
                    self.assume_range_for_type(&mut st, t, &p.name);
                }
                Type::Slice(_) => {
                    let key = crate::quantified::cells(&p.name);
                    st.bind_ssa(key.clone(), key);
                    let len_key = format!("{}.len", p.name);
                    st.bind_ssa(len_key.clone(), len_key.clone());
                    st.slice_len_keys.insert(len_key.clone());
                    if f.is_extern_c {
                        st.path_conds
                            .push(Formula::ge(LinExpr::var(&len_key), LinExpr::constant(0)));
                        st.path_conds.push(Formula::le(
                            LinExpr::var(&len_key),
                            LinExpr::constant(i64::MAX as i128),
                        ));
                    } else {
                        st.assume_slice_len_range(&len_key);
                    }
                }
                Type::Array(..) => self.track_array_param(&mut st, &p.name, &p_ty),
                Type::Enum(ename) => {
                    self.assume_enum_range(&mut st, &p.name, ename);
                    if is_builtin_os_result_enum(ename) {
                        st.linear_state.insert(
                            p.name.clone(),
                            (
                                ename.clone(),
                                p.ownership,
                                ResourceStatus::Live("Pending".to_string()),
                            ),
                        );
                    }
                }
                Type::Struct(sname) => {
                    self.register_struct_fields_ssa(&mut st, &p.name, sname, 0);
                }
                Type::Generic { name: sname, args } if self.structs.contains_key(sname) => {
                    self.register_struct_fields_ssa_generic(&mut st, &p.name, sname, args, 0);
                }
                Type::Resource { name, state } => {
                    if let Some(valid_states) = self.resource_states.get(name) {
                        if !valid_states.contains(state) {
                            self.emit_fn_diag(
                                f,
                                "E_STATE_INVALID",
                                &p.span,
                                format!("unknown state '{}' for resource '{}'", state, name),
                                None,
                                format!("use a declared state of resource {}", name),
                            );
                        }
                    } else {
                        self.emit_fn_diag(
                            f,
                            "E_RESOURCE_UNKNOWN",
                            &p.span,
                            format!("undeclared resource '{}'", name),
                            None,
                            format!("declare `resource {} [{}]` at top level", name, state),
                        );
                    }
                    st.linear_state.insert(
                        p.name.clone(),
                        (
                            name.clone(),
                            p.ownership,
                            ResourceStatus::Live(state.clone()),
                        ),
                    );
                }
                _ => {}
            }
        }

        let capture = self.capture_facts(&key, &self.aliases);
        let dead_capture = capture.is_some_and(|facts| facts.unreachable);
        let capture_contract = capture.is_some()
            && !dead_capture
            && is_closure_body_name(&f.name)
            && f.effects.iter().any(|effect| effect == "mem");
        if let Some(facts) = capture.filter(|facts| !facts.unreachable) {
            let forms = facts.formulas(|name| Some(LinExpr::var(st.current_ssa(name))));
            st.path_conds.extend(forms);
        }
        self.enter_param_ranges(f, &mut st);
        for p in &f.params {
            for ref_expr in p
                .refinement
                .iter()
                .flat_map(word_verify_contracts::free_predicates)
            {
                let mut subst = HashMap::new();
                subst.insert("v".to_string(), LinExpr::var(&p.name));
                subst.insert(p.name.clone(), LinExpr::var(&p.name));
                match self.contract_formula(ref_expr, &mut st, &subst) {
                    Some(form) => st.path_conds.push(form),
                    None => self.push_undecidable(f, ref_expr),
                }
            }
        }

        let empty_subst = HashMap::new();
        let has_entry_contracts =
            !f.requires.is_empty() || f.params.iter().any(|p| p.refinement.is_some());
        for p in &f.params {
            if let Some(ref r) = p.refinement {
                let p_ty = st.var_types.get(&p.name).cloned();
                self.check_contract_opaque_privacy_with_v(f, &st, &fn_ret_ty, p_ty.as_ref(), r);
            }
        }
        if let Some(ref rr) = f.ret_refinement {
            self.check_contract_opaque_privacy_with_v(f, &st, &fn_ret_ty, Some(&fn_ret_ty), rr);
        }
        for req in word_verify_contracts::requirements(&f.requires) {
            self.check_contract_opaque_privacy(f, &st, &fn_ret_ty, req);
            match self.contract_formula(req, &mut st, &empty_subst) {
                Some(form) => {
                    st.path_conds.push(form);
                    self.assume_sequence_identity(&mut st, req);
                }
                None => self.push_undecidable(f, req),
            }
        }
        for ens in &f.ensures {
            self.check_contract_opaque_privacy(f, &st, &fn_ret_ty, ens);
        }
        self.check_entry_ranges(f, &mut st, &fn_ret_ty);
        let is_external_stub = f.body.is_empty()
            && !f.crate_name.is_empty()
            && !self.cap_policy.crate_name.is_empty()
            && f.crate_name != self.cap_policy.crate_name;
        if (has_entry_contracts || capture_contract) && !is_external_stub {
            self.check_entry_consistency(f, &st);
        }
        if dead_capture {
            st.path_conds.push(Formula::False);
        }

        self.entry_ssa = st
            .ssa_map
            .iter()
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect();
        self.check_old_uses(f, &st);

        // Recursion termination setup (direct & mutual recursion via SCC):
        let missing_measure =
            (needs_measure && f.decreases.is_none()).then_some(self.diagnostics.len());
        if missing_measure.is_some() {
            self.emit_fn_diag(
                f,
                "E_RECURSION_NON_TOTAL",
                &f.span,
                format!(
                    "recursive function '{}' missing termination measure `dec <expr>` (totality required)",
                    f.name
                ),
                Some("totality: dec >= 0 && dec' < dec".to_string()),
                "add `dec <non-negative decreasing expression>` on the function or declare `eff { diverge }`".to_string(),
            );
        }
        if let Some(dec_expr) = f.decreases.as_ref().filter(|_| !self.structural_measure(f)) {
            self.check_contract_opaque_privacy(f, &st, &fn_ret_ty, dec_expr);
            if f.is_proof() && self.proof_arithmetic(dec_expr, &st, &empty_subst).is_none() {
                self.push_undecidable(f, dec_expr);
            } else if let Some(dec_lin) = self.expr_to_lin(dec_expr, &st, &empty_subst) {
                let non_neg = Formula::ge(dec_lin.clone(), LinExpr::constant(0));
                self.check_obligation(
                    f,
                    &mut st,
                    &non_neg,
                    Obligation {
                        code: "E_FN_DEC_NEG",
                        msg: &format!(
                            "function termination measure `{}` may be negative on entry",
                            dec_expr.to_source()
                        ),
                        violated: Some(format!("{} >= 0", dec_expr.to_source())),
                        span: &dec_expr.span,
                        hint: "strengthen `req` preconditions to prove termination measure >= 0",
                    },
                );
                st.fn_dec_entry = Some(dec_lin);
            } else {
                self.push_undecidable(f, dec_expr);
            }
        }

        self.entry_facts = st.path_conds.clone();
        let returned = self.open_dispatch(f)
            || self.is_total_ghost(f, &st)
            || self.verify_block(f, &body, &mut st, &fn_ret_ty, &Default::default());

        if !returned {
            if fn_ret_ty != Type::Unit {
                self.emit_fn_diag(
                    f,
                    "E_MISSING_RETURN",
                    &f.span,
                    format!(
                        "function '{}' can exit without returning {}",
                        f.name,
                        fn_ret_ty.display()
                    ),
                    None,
                    match f.body.last().map(|stmt| &stmt.kind) {
                        Some(StmtKind::Match { .. } | StmtKind::If { .. }) => {
                            "for a tail expression, prefix with `ret match ...` or `ret if ...`"
                        }
                        _ => "add an explicit `ret <expr>` along every control-flow path",
                    }
                    .to_string(),
                );
            } else {
                self.check_no_leaks(f, &st, None, &f.span);
                self.check_function_exit(f, &mut st, None);
                if !f.ensures.is_empty() || f.ret_refinement.is_some() || !st.persistent.is_empty()
                {
                    let unit = Expr {
                        kind: ExprKind::Unit,
                        span: f.span,
                    };
                    self.check_postconditions(
                        f,
                        &mut st,
                        &fn_ret_ty,
                        &ExprInfo::with_ty(Type::Unit),
                        &unit,
                        &f.span,
                    );
                }
            }
        }

        if let Some(index) = missing_measure {
            if let Some(edit) = self.recursive_measure_edit(f) {
                self.diagnostics[index].edits.push(edit);
            }
        }
        (
            st.proven_obligations,
            st.eliminated_bounds_checks,
            st.eliminated_div_checks,
        )
    }

    pub(crate) fn check_entry_consistency(&mut self, f: &FnDecl, st: &VerifyState) {
        if self.inconsistent_entry(f, st) {
            self.emit_fn_diag(
                f,
                "E_REQ_UNSAT",
                &f.span,
                format!(
                    "unsatisfiable precondition/refinement in '{}': entry assumptions are contradictory (vacuous contract)",
                    f.name
                ),
                Some("entry preconditions and parameter refinements must be satisfiable".to_string()),
                "relax contradictory `req` or parameter refinement constraints".to_string(),
            );
        }
    }

    pub(crate) fn verify_extern_contracts(&mut self, filter: &str) {
        let externs = self.items.externs.clone();
        for ext in &externs {
            let f = ext.as_ref();
            if !filter.is_empty() && !f.crate_name.is_empty() && f.crate_name != filter {
                continue;
            }
            let has_reqs =
                !f.requires.is_empty() || f.params.iter().any(|p| p.refinement.is_some());
            if !has_reqs && f.ensures.is_empty() {
                continue;
            }
            self.work = Rc::new(crate::budget::WorkBudget::new(crate::budget::PROOF_LIMITS));
            self.work_span = f.span;
            let mut st = VerifyState::new();
            st.crate_name.clone_from(&f.crate_name);
            for p in &f.params {
                let p_ty = p.ty.clone();
                st.var_types.insert(p.name.clone(), p_ty.clone());
                st.var_ownership.insert(p.name.clone(), p.ownership);
                st.bind_ssa(p.name.clone(), p.name.clone());
                match &p_ty {
                    t if t.is_integer() => self.assume_range_for_ssa_key(&mut st, &p.name, &p.name),
                    Type::Bool => st.assume_bool_range(&p.name),
                    Type::Slice(_) => {
                        let key = crate::quantified::cells(&p.name);
                        st.bind_ssa(key.clone(), key);
                        let len_key = format!("{}.len", p.name);
                        st.bind_ssa(len_key.clone(), len_key.clone());
                        st.slice_len_keys.insert(len_key.clone());
                        st.path_conds
                            .push(Formula::ge(LinExpr::var(&len_key), LinExpr::constant(0)));
                        st.path_conds.push(Formula::le(
                            LinExpr::var(&len_key),
                            LinExpr::constant(i64::MAX as i128),
                        ));
                    }
                    Type::Array(..) => self.track_array_param(&mut st, &p.name, &p_ty),
                    Type::Enum(ename) => self.assume_enum_range(&mut st, &p.name, ename),
                    Type::Struct(sname) => {
                        self.register_struct_fields_ssa(&mut st, &p.name, sname, 0);
                    }
                    Type::Generic { name: sname, args } if self.structs.contains_key(sname) => {
                        self.register_struct_fields_ssa_generic(&mut st, &p.name, sname, args, 0);
                    }
                    _ => {}
                }
            }
            self.enter_param_ranges(f, &mut st);
            for p in &f.params {
                for ref_expr in p
                    .refinement
                    .iter()
                    .flat_map(word_verify_contracts::free_predicates)
                {
                    let mut subst = HashMap::new();
                    subst.insert("v".to_string(), LinExpr::var(&p.name));
                    subst.insert(p.name.clone(), LinExpr::var(&p.name));
                    if let Some(form) = self.contract_formula(ref_expr, &mut st, &subst) {
                        st.path_conds.push(form);
                    }
                }
            }
            let empty_subst = HashMap::new();
            for req in word_verify_contracts::requirements(&f.requires) {
                if let Some(form) = self.contract_formula(req, &mut st, &empty_subst) {
                    st.path_conds.push(form);
                }
            }
            if has_reqs && self.inconsistent_entry(f, &st) {
                self.emit_fn_diag(
                    f,
                    "E_REQ_UNSAT",
                    &f.span,
                    format!(
                        "unsatisfiable precondition/refinement in extern \"C\" fn '{}': entry assumptions are contradictory",
                        f.name
                    ),
                    Some("extern preconditions and parameter refinements must be satisfiable".to_string()),
                    "relax contradictory `req` or parameter refinement constraints on the extern declaration".to_string(),
                );
                continue;
            }
            if f.ensures.is_empty() {
                continue;
            }
            let inputs = st.isolated();
            let input_vars = inputs
                .ssa_map
                .values()
                .cloned()
                .chain(inputs.path_conds.iter().flat_map(Formula::vars))
                .collect::<BTreeSet<_>>();
            let saved_entry = std::mem::take(&mut self.entry_ssa);
            self.entry_ssa = st
                .ssa_map
                .iter()
                .map(|(k, v)| (k.clone(), v.clone()))
                .collect();
            for p in &f.params {
                if p.ownership == Ownership::Inout {
                    let prefix = format!("{}.", p.name);
                    let keys: Vec<String> = st
                        .ssa_map
                        .keys()
                        .filter(|k| *k == &p.name || k.starts_with(&prefix))
                        .cloned()
                        .collect();
                    for key in keys {
                        let fresh = st.fresh(&key);
                        st.bind_ssa(key.clone(), fresh.clone());
                        if let Some(ty) = self.resolve_ssa_key_type(&st, &key) {
                            if ty.is_integer() {
                                self.assume_range_for_ssa_key(&mut st, &key, &fresh);
                            } else if ty == Type::Bool {
                                st.assume_bool_range(&fresh);
                            }
                        }
                    }
                }
            }
            if f.ret_ty != Type::Unit {
                let ret_ty = f.ret_ty.clone();
                st.var_types.insert("ret".to_string(), ret_ty.clone());
                st.bind_ssa("ret".to_string(), "ret".to_string());
                match &ret_ty {
                    t if t.is_integer() => self.assume_range_for_ssa_key(&mut st, "ret", "ret"),
                    Type::Bool => st.assume_bool_range("ret"),
                    Type::Enum(ename) => self.assume_enum_range(&mut st, "ret", ename),
                    Type::Struct(sname) => {
                        self.register_struct_fields_ssa(&mut st, "ret", sname, 0);
                    }
                    _ => {}
                }
            }
            let mut ens_subst = HashMap::new();
            if f.ret_ty.is_integer() || f.ret_ty == Type::Bool || matches!(f.ret_ty, Type::Enum(_))
            {
                ens_subst.insert("ret".to_string(), LinExpr::var("ret"));
            }
            let mut defined = true;
            let mut unmodeled_result = false;
            for ens in &f.ensures {
                let mut old_paths = Vec::new();
                let rewritten = crate::old::rewrite_old(ens, &mut old_paths);
                for path in &old_paths {
                    if let Some(pre) = self.entry_ssa.get(path) {
                        crate::old::bind_old(&mut ens_subst, path, LinExpr::var(pre));
                    }
                }
                let products = st.mul_terms.len();
                let Some(form) = self.contract_formula(&rewritten, &mut st, &ens_subst) else {
                    if has_output_arithmetic(f, &rewritten) {
                        unmodeled_result = true;
                        continue;
                    }
                    defined = false;
                    break;
                };
                defined &= st.mul_terms[products..].iter().all(|(_, _, product)| {
                    st.terms
                        .borrow()
                        .binary_of(product)
                        .is_some_and(|(_, _, _, ty)| {
                            self.in_type_range(&st, &LinExpr::var(product), &ty)
                        })
                });
                st.path_conds.push(form);
                defined &= self.proof_arithmetic(&rewritten, &st, &ens_subst).is_some();
            }
            let result = self.functional_extern(f, &inputs).unwrap_or_else(|| {
                self.extern_bounds_hold(f, &inputs, &st, &input_vars)
                    .map_err(|error| {
                        let ProveErr::Counterexample(model) = error else {
                            return error;
                        };
                        let mut fixed = st.isolated();
                        for name in inputs.ssa_map.values() {
                            fixed.path_conds.push(Formula::eq(
                                LinExpr::var(name),
                                LinExpr::constant(model.get(name).copied().unwrap_or(0)),
                            ));
                        }
                        if let Some(entry) = self.confirm_entry(f, &inputs, &Formula::False, &model)
                        {
                            if self.prove(&fixed.path_conds, &Formula::False).is_ok() {
                                return ProveErr::Counterexample(entry);
                            }
                        }
                        ProveErr::Unknown("unconfirmed extern input".into())
                    })
            });
            if let Some(stop) = self.work.exhausted() {
                self.report_limit(f, stop);
                self.entry_ssa = saved_entry;
                continue;
            }
            if matches!(result, Err(ProveErr::Counterexample(_)))
                || defined && !unmodeled_result && self.inconsistent_entry(f, &st)
            {
                self.emit_fn_diag(
                    f,
                    "E_EXTERN_ENS_UNSAT",
                    &f.span,
                    format!(
                        "unsatisfiable postcondition in extern \"C\" fn '{}': some permitted inputs have no valid result",
                        f.name
                    ),
                    Some("every input satisfying `req` must admit a result satisfying `ens`".to_string()),
                    "fix contradictory `ens` clauses on the `extern \"C\"` declaration".to_string(),
                );
                if let Err(ProveErr::Counterexample(model)) = result {
                    let diag = self.diagnostics.last_mut().unwrap();
                    diag.cause = crate::DiagCause::RealCounterexample;
                    diag.counterexample = Some(
                        inputs
                            .ssa_map
                            .iter()
                            .filter(|(key, _)| !key.starts_with('$'))
                            .filter_map(|(key, name)| Some((key.clone(), *model.get(name)?)))
                            .collect(),
                    );
                }
            } else if !defined || unmodeled_result || matches!(result, Err(ProveErr::Unknown(_))) {
                self.emit_fn_diag(
                    f,
                    "W_EXTERN_ENS_UNKNOWN",
                    &f.span,
                    format!("could not establish that every permitted input to extern \"C\" fn '{}' admits a result satisfying its postconditions", f.name),
                    None,
                    "check the extern specification or provide a simpler result constraint".into(),
                );
            }
            self.entry_ssa = saved_entry;
        }
    }

    fn functional_extern(&self, f: &FnDecl, inputs: &VerifyState) -> Option<Result<(), ProveErr>> {
        let (lo, hi) = f.ret_ty.int_bounds()?;
        if f.params.iter().any(|p| p.ownership == Ownership::Inout) {
            return None;
        }
        let clauses: Vec<_> = word_verify_contracts::requirements(&f.ensures).collect();
        let result = |e: &Expr| matches!(&e.kind, ExprKind::Var(v) if v == "ret");
        let rhs = clauses.iter().find_map(|e| {
            let ExprKind::BinOp(BinOp::Eq, l, r) = &e.kind else {
                return None;
            };
            let value = if result(l) {
                r
            } else if result(r) {
                l
            } else {
                return None;
            };
            let mut stack = vec![value.as_ref()];
            while let Some(node) = stack.pop() {
                if result(node) {
                    return None;
                }
                stack.extend(crate::own::children(node));
            }
            Some(value.as_ref())
        })?;
        let mut state = inputs.isolated();
        if let ExprKind::BinOp(op @ (BinOp::Div | BinOp::Mod | BinOp::Mul), l, r) = &rhs.kind {
            let ty = self.contract_op_ty(*op, l, r, inputs, &HashMap::new())?;
            for model in crate::concrete::inputs(f, &inputs.path_conds, &Default::default()) {
                let Some(entry) = self.confirm_entry(f, inputs, &Formula::False, &model) else {
                    continue;
                };
                let operand = |e: &Expr| match &e.kind {
                    ExprKind::Var(name) => entry.get(name).copied(),
                    _ => e.pattern_integer(),
                };
                if let (Some(a), Some(b)) = (operand(l), operand(r)) {
                    if crate::confirm::apply(*op, a, b, &ty).is_none() {
                        return Some(Err(ProveErr::Counterexample(entry)));
                    }
                }
            }
        }
        let value = self.contract_measure_on(rhs, &mut state, &HashMap::new())?;
        let mut goals = vec![
            Formula::ge(value.clone(), LinExpr::constant(lo)),
            Formula::le(value.clone(), LinExpr::constant(hi)),
        ];
        let subst = HashMap::from([("ret".to_owned(), value)]);
        for e in clauses {
            goals.push(self.contract_formula(e, &mut state, &subst)?);
        }
        let goal = Formula::And(goals);
        let proof = self.prove(&state.path_conds, &goal);
        if proof.is_ok() {
            return Some(Ok(()));
        }
        let proposal = match &proof {
            Err(ProveErr::Counterexample(model)) => model.clone(),
            _ => Default::default(),
        };
        for model in crate::concrete::inputs(f, &inputs.path_conds, &proposal) {
            if let Some(entry) = self.confirm_entry(f, &state, &goal, &model) {
                return Some(Err(ProveErr::Counterexample(entry)));
            }
        }
        Some(self.fallback(&state.path_conds, &goal, "unconfirmed extern result".into()))
    }

    fn extern_bounds_hold(
        &self,
        f: &FnDecl,
        inputs: &VerifyState,
        post: &VerifyState,
        input_vars: &BTreeSet<String>,
    ) -> Result<(), ProveErr> {
        let postconditions = Formula::And(
            post.path_conds
                .iter()
                .skip(inputs.path_conds.len())
                .cloned()
                .collect(),
        )
        .to_nnf();
        let outputs: BTreeSet<_> = postconditions
            .vars()
            .difference(input_vars)
            .cloned()
            .collect();
        let mut incomplete = outputs.iter().any(|name| {
            post.terms.borrow().binary_of(name).is_some()
                || !post.ssa_map.values().any(|v| v == name)
        });
        let mut branches = vec![(vec![&postconditions], Vec::new())];
        let mut projected = Vec::new();
        while let Some((mut pending, mut inequalities)) = branches.pop() {
            let mut possible = true;
            while let Some(clause) = pending.pop() {
                match clause {
                    Formula::True => {}
                    Formula::False => {
                        possible = false;
                        break;
                    }
                    Formula::And(parts) => pending.extend(parts),
                    Formula::Or(parts) => {
                        let Some((first, rest)) = parts.split_first() else {
                            possible = false;
                            break;
                        };
                        if branches.len() + projected.len() + rest.len() >= 64 {
                            return Err(ProveErr::Unknown("extern disjunction limit".into()));
                        }
                        for part in rest {
                            if !self.work.charge(
                                f.span,
                                "extern disjunction",
                                1 + pending.len() + inequalities.len(),
                            ) {
                                return Err(ProveErr::Unknown("extern proof budget".into()));
                            }
                            let mut next = pending.clone();
                            next.push(part);
                            branches.push((next, inequalities.clone()));
                        }
                        pending.push(first);
                    }
                    Formula::Le(expr) => inequalities.push(expr.clone()),
                    _ => incomplete = true,
                }
            }
            if possible {
                projected.push(self.project_extern_branch(
                    f,
                    inputs,
                    outputs.clone(),
                    inequalities,
                )?);
            }
        }
        self.prove(&inputs.path_conds, &Formula::Or(projected))?;
        if incomplete {
            return Err(ProveErr::Unknown(
                "incomplete extern result projection".into(),
            ));
        }
        Ok(())
    }

    fn project_extern_branch(
        &self,
        f: &FnDecl,
        inputs: &VerifyState,
        mut outputs: BTreeSet<String>,
        mut inequalities: Vec<LinExpr>,
    ) -> Result<Formula, ProveErr> {
        let overflow = || ProveErr::Unknown("extern integer projection overflow".into());
        while let Some(name) = outputs
            .iter()
            .min_by_key(|name| {
                inequalities
                    .iter()
                    .any(|e| e.coeffs.get(*name).is_some_and(|c| c.unsigned_abs() > 1))
            })
            .cloned()
        {
            outputs.remove(&name);
            let mut lower = Vec::new();
            let mut upper = Vec::new();
            inequalities.retain_mut(|expr| {
                let Some(scale) = expr.coeffs.remove(&name) else {
                    return true;
                };
                if scale < 0 {
                    lower.push((expr.clone(), scale));
                } else {
                    upper.push((expr.clone(), scale));
                }
                false
            });
            for (lo, a) in lower {
                for (hi, b) in &upper {
                    if !self
                        .work
                        .charge(f.span, "extern projection", 1 + inequalities.len())
                    {
                        return Err(ProveErr::Unknown("extern proof budget".into()));
                    }
                    if a < -1 || *b > 1 {
                        let q = self.theory.borrow_mut().scalar();
                        let mut below = lo.clone();
                        below.coeffs.insert(q.clone(), a);
                        let mut above = hi.clone();
                        above.coeffs.insert(q, *b);
                        above.constant = above.constant.checked_add(*b).ok_or_else(overflow)?;
                        let mut gap = inputs.path_conds.clone();
                        gap.push(Formula::gt(below, LinExpr::constant(0)));
                        gap.push(Formula::gt(above, LinExpr::constant(0)));
                        self.prove(&gap, &Formula::False)?;
                    }
                    let projected = lo
                        .checked_scale(*b)
                        .and_then(|lhs| lhs.checked_sub(&hi.checked_scale(a)?))
                        .ok_or_else(overflow)?;
                    if projected.coeffs.is_empty() {
                        if projected.constant > 0 {
                            return Ok(Formula::False);
                        }
                    } else if !inequalities.contains(&projected) {
                        inequalities.push(projected);
                    }
                }
            }
        }
        Ok(Formula::And(
            inequalities.into_iter().map(Formula::Le).collect(),
        ))
    }

    pub(crate) fn push_undecidable(&mut self, f: &FnDecl, e: &Expr) {
        self.unmodeled_assumption = true;
        let mut hint =
            "express contract using linear arithmetic, comparisons, and boolean logic".to_string();
        let mut pending = vec![e];
        let mut nonlinear = false;
        let mut helper = false;
        while let Some(node) = pending.pop() {
            if let ExprKind::BinOp(op, a, b) = &node.kind {
                nonlinear |= matches!(op, BinOp::Div | BinOp::Mod)
                    || *op == BinOp::Mul
                        && a.pattern_integer().is_none()
                        && b.pattern_integer().is_none();
            }
            if let ExprKind::Call { callee, .. } = &node.kind {
                if !helper
                    && self
                        .view
                        .sig_named(&f.crate_name, callee)
                        .is_some_and(|sig| !sig.is_proof() && !sig.is_extern_c)
                {
                    hint.push_str(&format!(
                        "; for a pure specification-only `{callee}`, mark helper as `ghost fn`"
                    ));
                    helper = true;
                }
            }
            pending.extend(crate::own::children(node));
        }
        if nonlinear && !self.options.z3_enabled() {
            hint.push_str("; retry with `--solver=z3` for nonlinear arithmetic");
        }
        self.emit_fn_diag(
            f,
            "E_CONTRACT_UNDECIDABLE",
            &e.span,
            format!(
                "contract expression `{}` could not be translated with proven bounds and checked arithmetic",
                e.to_source()
            ),
            Some(e.to_source()),
            hint,
        );
    }

    pub(crate) fn push_undecidable_once(&mut self, f: &FnDecl, e: &Expr) {
        let reported = self.diagnostics.iter().any(|d| {
            d.code == "E_CONTRACT_UNDECIDABLE" && d.function == f.name && d.span == e.span
        });
        if !reported {
            self.push_undecidable(f, e);
        }
    }

    pub(crate) fn verify_block(
        &mut self,
        f: &FnDecl,
        stmts: &[Stmt],
        st: &mut VerifyState,
        fn_ret_ty: &Type,
        parent: &word_own::HirPath,
    ) -> bool {
        for (i, stmt) in stmts.iter().enumerate() {
            if self.verify_stmt(f, stmt, st, fn_ret_ty, parent.child(i)) {
                return true;
            }
        }
        false
    }

    pub(crate) fn check_u8_narrowing(
        &mut self,
        f: &FnDecl,
        st: &mut VerifyState,
        val_info: &ExprInfo,
        expr: &Expr,
        span: &Span,
    ) {
        self.check_flow(f, st, &Type::U8, val_info, expr, span);
    }

    pub(crate) fn types_compatible(expected: &Type, actual: &Type) -> bool {
        if expected == actual {
            return true;
        }
        (expected.is_integer() && actual.is_integer()) || (expected.is_float() && actual.is_float())
    }

    pub(crate) fn verify_stmt(
        &mut self,
        f: &FnDecl,
        stmt: &Stmt,
        st: &mut VerifyState,
        fn_ret_ty: &Type,
        path: word_own::HirPath,
    ) -> bool {
        if !self.work.charge(stmt.span, "statement verification", 1) {
            return true;
        }
        self.work_span = stmt.span;
        let expr = self.facts.root_expr(&path);
        let old = std::mem::replace(&mut self.facts.path, path);
        let result = self.with_expr(expr, |cx| cx.verify_stmt_inner(f, stmt, st, fn_ret_ty));
        self.facts.path = old;
        result
    }

    fn verify_stmt_inner(
        &mut self,
        f: &FnDecl,
        stmt: &Stmt,
        st: &mut VerifyState,
        fn_ret_ty: &Type,
    ) -> bool {
        match &stmt.kind {
            StmtKind::GhostLet {
                name,
                ty,
                value,
                update,
            } => {
                if *update {
                    self.assign_ghost(f, st, name, value, &stmt.span);
                    return false;
                }
                let typed = self.facts.binding().map(|(id, ty)| {
                    st.locals.insert(name.clone(), id);
                    ty
                });
                let inferred = match ty {
                    Type::Infer => self.backend_type(&f.crate_name, None, typed),
                    _ => None,
                };
                let ty = inferred.as_ref().unwrap_or(ty);
                if matches!(ty, Type::Generic { name, .. } if matches!(name.as_str(), "Seq" | "Map"))
                {
                    self.check_contract_opaque_privacy(f, st, fn_ret_ty, value);
                    if self.bind_ghost_collection(st, name, ty, value).is_none() {
                        self.push_undecidable(f, value);
                    }
                    return false;
                }
                self.bind_let_value(
                    f,
                    name,
                    Ownership::Copy,
                    ty,
                    typed,
                    (None, None),
                    value,
                    &stmt.span,
                    st,
                );
                false
            }
            StmtKind::Expr(Expr {
                kind: ExprKind::Call { callee, args, .. },
                ..
            }) if callee == "assert" => {
                self.with_child(0, |cx| {
                    cx.prove_assertion(f, st, fn_ret_ty, args, &stmt.span)
                });
                false
            }
            StmtKind::Let {
                name,
                ownership,
                ty,
                refinement,
                value,
            } => {
                let resolved_ty = self.resolve_type(ty, &f.name, &f.crate_name, &stmt.span);
                let typed = self.facts.binding().map(|(_, ty)| ty).cloned();
                if let Some(id) = self.facts.binding().map(|(id, _)| id) {
                    st.locals.insert(name.clone(), id);
                }
                let range =
                    self.freeze_range(f, st, &resolved_ty, refinement.as_ref(), None, Some(stmt));
                let _ = self.bind_let_value(
                    f,
                    name,
                    *ownership,
                    &resolved_ty,
                    typed.as_ref(),
                    (refinement.as_ref(), range.as_ref()),
                    value,
                    &stmt.span,
                    st,
                );
                false
            }
            StmtKind::LetMatch { name, .. } => {
                if let Some(id) = self.facts.binding().map(|(id, _)| id) {
                    st.locals.insert(name.clone(), id);
                }
                self.let_match(f, stmt, st, fn_ret_ty)
            }
            StmtKind::Assign { .. } => self.assign(f, stmt, st),
            StmtKind::FieldAssign { .. } => self.field_assign(f, stmt, st),
            StmtKind::PlaceAssign { target, value } => self.place_assign(f, st, target, value),
            StmtKind::IndexAssign { .. } => self.index_assign(f, stmt, st),
            StmtKind::If { .. } => self
                .for_range(f, stmt, st, fn_ret_ty)
                .unwrap_or_else(|| self.if_stmt(f, stmt, st, fn_ret_ty, false)),
            StmtKind::Match { .. } => self.match_stmt(f, stmt, st, fn_ret_ty),
            StmtKind::While { .. } => self.while_stmt(f, stmt, st, fn_ret_ty),
            StmtKind::Continue => {
                if self.check_back_edge(f, st, &stmt.span) {
                    st.break_states.push(Rc::new(st.snapshot_break_state(true)));
                } else {
                    self.emit_fn_diag(
                        f,
                        "E_CONTINUE_OUTSIDE_LOOP",
                        &stmt.span,
                        "continue outside a loop".into(),
                        None,
                        "use continue inside a loop".into(),
                    );
                }
                true
            }
            StmtKind::Break => {
                if let Some(frame) = st.active_loop_invs.last().cloned() {
                    self.check_candidates(f, st, &frame.plan, &stmt.span, "E_LOOP_INV_BREAK");
                    for name in frame.ranges {
                        self.check_stored_range(f, st, &name, &stmt.span);
                    }
                    let pre_loop_roots = frame.roots;
                    let invs = frame.written;
                    let mut loop_scope_st = st.scoped_for_contract(&pre_loop_roots);
                    for inv in &invs {
                        if let Some(inv_form) =
                            self.contract_formula_in(inv, st, &mut loop_scope_st, &HashMap::new())
                        {
                            self.check_obligation(
                                f,
                                st,
                                &inv_form,
                                Obligation {
                                    code: "E_LOOP_INV_BREAK",
                                    msg: &format!("loop invariant `{}` violated on `break` exit path", inv.to_source()),
                                    violated: Some(inv.to_source()),
                                    span: &stmt.span,
                                    hint: "restore loop invariant before `break` or weaken `inv` to hold on break exits",
                                },
                            );
                        } else {
                            self.push_undecidable_once(f, inv);
                        }
                    }
                }
                st.break_states
                    .push(Rc::new(st.snapshot_break_state(false)));
                true
            }
            StmtKind::Transition { .. } => self.transition_stmt(f, stmt, st),
            StmtKind::Consume { .. } => self.consume_stmt(f, stmt, st),
            StmtKind::Return(_) => self.return_stmt(f, stmt, st, fn_ret_ty),
            StmtKind::Expr(e) if borrow::diverges(e) => {
                self.verify_expr_info(f, e, st);
                true
            }
            StmtKind::Expr(e) => {
                let info = self.verify_expr_info(f, e, st);
                if let Some(ref ty) = info.ty {
                    if ty.is_linear() {
                        self.emit_fn_diag(
                            f,
                            "E_RESOURCE_LEAK",
                            &stmt.span,
                            format!(
                                "linear resource leak: discarding `{}` value from `{}`",
                                ty.display(),
                                e.to_source()
                            ),
                            Some(format!(
                                "linear value `{}` consumed or matched",
                                ty.display()
                            )),
                            "bind with `let` or `match` the Result enum and close the handle"
                                .to_string(),
                        );
                    }
                }
                false
            }
        }
    }

    #[inline(never)]
    fn return_stmt(
        &mut self,
        f: &FnDecl,
        stmt: &Stmt,
        st: &mut VerifyState,
        fn_ret_ty: &Type,
    ) -> bool {
        let StmtKind::Return(expr) = &stmt.kind else {
            return false;
        };
        let mut ret_info = self.verify_value(f, expr, fn_ret_ty, st);

        if let (Type::Slice(ref elem), ExprKind::Str(lit)) = (fn_ret_ty, &expr.kind) {
            if **elem == Type::U8 {
                ret_info.ty = Some(Type::Slice(Box::new(Type::U8)));
                ret_info.slice_len = Some(LinExpr::constant(lit.len() as i128));
                ret_info.is_view = true;
            }
        }

        self.check_flow(f, st, fn_ret_ty, &ret_info, expr, &stmt.span);

        // Stack escape soundness: reject returning any Slice, Struct, or Enum carrying a
        // slice derived from a local stack array (`slice.from_array`).
        if ret_info.is_stack_slice || !ret_info.stack_struct_fields.is_empty() {
            self.emit_fn_diag(
                f,
                "E_STACK_ESCAPE",
                &stmt.span,
                format!(
                    "stack escape: return value `{}` references a local stack array (`slice.from_array`)",
                    expr.to_source()
                ),
                Some("returned value does not reference local stack memory".to_string()),
                "return a fixed array by value, write into a caller-provided slice, or use heap allocation".to_string(),
            );
        }

        let returned_var = if let ExprKind::Var(v) = &expr.kind {
            if let Type::Resource {
                name: exp_r,
                state: exp_s,
            } = fn_ret_ty
            {
                if let Some((rname, own, status)) = st.linear_state.get(v).cloned() {
                    if own != Ownership::Own {
                        self.emit_fn_diag(
                            f,
                            "E_RETURN_VIEW",
                            &stmt.span,
                            format!("cannot transfer ownership of borrowed resource '{}'", v),
                            Some(format!("own {}@{}", exp_r, exp_s)),
                            format!("change '{}' to `own`", v),
                        );
                    }
                    match status {
                        ResourceStatus::Live(cur_s) => {
                            if &rname != exp_r || &cur_s != exp_s {
                                self.emit_fn_diag(
                                    f,
                                    "E_RETURN_STATE_MISMATCH",
                                    &stmt.span,
                                    format!(
                                        "return resource '{}' is in state {}@{}, expected {}@{}",
                                        v, rname, cur_s, exp_r, exp_s
                                    ),
                                    Some(format!("ret: {}@{}", exp_r, exp_s)),
                                    format!("add `transition {} -> {}` before returning", v, exp_s),
                                );
                            }
                        }
                        ResourceStatus::Consumed(line) => {
                            self.emit_fn_diag(
                                f,
                                "E_USE_AFTER_CONSUME",
                                &stmt.span,
                                format!(
                                    "cannot return resource '{}' already consumed at line {}",
                                    v, line
                                ),
                                Some(format!("{} live", v)),
                                format!("do not consume '{}' before returning it", v),
                            );
                        }
                    }
                }
                Some(v.as_str())
            } else if matches!(fn_ret_ty, Type::Enum(en) if is_builtin_os_result_enum(en)) {
                if let Some((rname, own, status)) = st.linear_state.get(v).cloned() {
                    if own != Ownership::Own {
                        self.emit_fn_diag(
                            f,
                            "E_RETURN_VIEW",
                            &stmt.span,
                            format!(
                                "cannot transfer ownership of borrowed linear result '{}'",
                                v
                            ),
                            Some(format!("own {}", rname)),
                            format!("change '{}' to `own`", v),
                        );
                    }
                    if let ResourceStatus::Consumed(line) = status {
                        self.emit_fn_diag(
                            f,
                            "E_USE_AFTER_CONSUME",
                            &stmt.span,
                            format!(
                                "cannot return linear result '{}' already consumed at line {}",
                                v, line
                            ),
                            Some(format!("{} live", v)),
                            format!("do not consume '{}' before returning it", v),
                        );
                    }
                }
                Some(v.as_str())
            } else {
                None
            }
        } else {
            None
        };

        self.check_no_leaks(f, st, returned_var, &stmt.span);
        self.check_function_exit(f, st, Some((stmt, &ret_info)));

        self.check_postconditions(f, st, fn_ret_ty, &ret_info, expr, &stmt.span);
        true
    }

    #[inline(never)]
    fn transition_stmt(&mut self, f: &FnDecl, stmt: &Stmt, st: &mut VerifyState) -> bool {
        let StmtKind::Transition { var, new_state } = &stmt.kind else {
            return false;
        };
        if let Some((rname, own, status)) = st.linear_state.get(var).cloned() {
            if own != Ownership::Own {
                self.emit_fn_diag(
                    f,
                    "E_VIEW_MUTATE",
                    &stmt.span,
                    format!("cannot transition borrowed resource '{}'", var),
                    Some(format!("own {}", var)),
                    format!("change parameter '{}' to `own`", var),
                );
            } else if let ResourceStatus::Consumed(line) = status {
                self.emit_fn_diag(
                    f,
                    "E_USE_AFTER_CONSUME",
                    &stmt.span,
                    format!(
                        "use-after-consume: resource '{}' was already consumed at line {}",
                        var, line
                    ),
                    Some(format!("{} live", var)),
                    format!("remove transition on consumed resource '{}'", var),
                );
            } else {
                if let Some(valid) = self.resource_states.get(&rname) {
                    if !valid.contains(new_state) {
                        self.emit_fn_diag(
                            f,
                            "E_STATE_INVALID",
                            &stmt.span,
                            format!("invalid state '{}' for resource '{}'", new_state, rname),
                            None,
                            format!("transition '{}' to a declared state of {}", var, rname),
                        );
                    }
                }
                st.linear_state.insert(
                    var.clone(),
                    (rname.clone(), own, ResourceStatus::Live(new_state.clone())),
                );
                st.var_types.insert(
                    var.clone(),
                    Type::Resource {
                        name: rname,
                        state: new_state.clone(),
                    },
                );
            }
        } else {
            self.emit_fn_diag(
                f,
                "E_NOT_RESOURCE",
                &stmt.span,
                format!("'{}' is not a linear resource", var),
                None,
                "apply `transition` only to declared resource variables".to_string(),
            );
        }
        false
    }

    #[inline(never)]
    fn consume_stmt(&mut self, f: &FnDecl, stmt: &Stmt, st: &mut VerifyState) -> bool {
        let StmtKind::Consume { var } = &stmt.kind else {
            return false;
        };
        if let Some((rname, own, status)) = st.linear_state.get(var).cloned() {
            if is_builtin_os_resource(&rname)
                || is_builtin_os_result_enum(&rname)
                || rname == crate::thread::THREAD
            {
                self.emit_fn_diag(
                    f,
                    "E_HANDLE_RAW_CONSUME",
                    &stmt.span,
                    format!(
                        "cannot manually `consume` OS handle `{}` of type `{}`",
                        var, rname
                    ),
                    Some(format!("{} closed via OS close intrinsic", var)),
                    "close OS handles with `fs.close(...)` or `net.close(...)` (or `match` a Result enum)".to_string(),
                );
            } else if own != Ownership::Own {
                self.emit_fn_diag(
                    f,
                    "E_VIEW_CONSUME",
                    &stmt.span,
                    format!("cannot consume borrowed resource '{}'", var),
                    Some(format!("own {}", var)),
                    format!("require `own {}` to consume it", var),
                );
            } else if let ResourceStatus::Consumed(line) = status {
                self.emit_fn_diag(
                    f,
                    "E_DOUBLE_CONSUME",
                    &stmt.span,
                    format!(
                        "double-free/double-consume: resource '{}' already consumed at line {}",
                        var, line
                    ),
                    Some(format!("{} consumed exactly once", var)),
                    format!("remove duplicate `consume {}`", var),
                );
            } else {
                st.linear_state.insert(
                    var.clone(),
                    (rname, own, ResourceStatus::Consumed(stmt.span.line)),
                );
            }
        } else {
            self.emit_fn_diag(
                f,
                "E_NOT_RESOURCE",
                &stmt.span,
                format!("'{}' is not a linear resource", var),
                None,
                "apply `consume` only to linear resources".to_string(),
            );
        }
        false
    }
}

pub(crate) fn has_call(e: &Expr) -> bool {
    matches!(e.kind, ExprKind::Call { .. }) || crate::own::children(e).into_iter().any(has_call)
}
