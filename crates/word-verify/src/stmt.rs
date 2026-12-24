use std::collections::{BTreeSet, HashMap, HashSet};
use word_ast::ast::*;
use word_smt::{Formula, LinExpr};
use crate::borrow;
use crate::old::{bind_old, rewrite_old};
use crate::cap::fn_canonical_key;
use crate::state::{ConstVal, ExprInfo, ResourceStatus, VerifyState};
use crate::summary::{field_path, place_root_var, stmts_contain_break};
use crate::escape::StorePath;
use crate::Verifier;

impl<'a> Verifier<'a> {

    pub(crate) fn verify_fn(&mut self, f: &FnDecl) -> (usize, usize, usize) {
        self.ensure_consts_evaluated();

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
        self.report_undefined_names(f);
        self.report_seal_purity(f);
        self.report_ownership(f);
        self.report_borrows(f);
        self.report_projections(f);
        self.seed_drop_fields(f, &mut st);

        for p in &f.params {
            let p_ty = self.resolve_type(&p.ty, &f.name, &f.crate_name, &p.span);
            st.var_types.insert(p.name.clone(), p_ty.clone());
            st.var_ownership.insert(p.name.clone(), p.ownership);
            st.bind_ssa(p.name.clone(), p.name.clone());
            match &p_ty {
                t if t.is_numeric() || *t == Type::Bool => {
                    self.assume_range_for_type(&mut st, t, &p.name);
                }
                Type::Slice(_) => {
                    let len_key = format!("{}.len", p.name);
                    st.bind_ssa(len_key.clone(), len_key.clone());
                    st.slice_len_keys.insert(len_key.clone());
                    if f.is_extern_c {
                        st.path_conds.push(Formula::ge(LinExpr::var(&len_key), LinExpr::constant(0)));
                        st.path_conds
                            .push(Formula::le(LinExpr::var(&len_key), LinExpr::constant(i64::MAX as i128)));
                    } else {
                        st.assume_slice_len_range(&len_key);
                    }
                }
                Type::Enum(ename) => {
                    self.assume_enum_range(&mut st, &p.name, ename);
                    if is_builtin_os_result_enum(ename) {
                        st.linear_state.insert(
                            p.name.clone(),
                            (ename.clone(), p.ownership, ResourceStatus::Live("Pending".to_string())),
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
                            None,
                            format!("declare `resource {} [{}]` at top level", name, state),
                        );
                    }
                    st.linear_state.insert(
                        p.name.clone(),
                        (name.clone(), p.ownership, ResourceStatus::Live(state.clone())),
                    );
                }
                _ => {}
            }
            if let Some(ref_expr) = &p.refinement {
                let mut subst = HashMap::new();
                subst.insert("v".to_string(), LinExpr::var(&p.name));
                subst.insert(p.name.clone(), LinExpr::var(&p.name));
                match self.expr_to_formula(ref_expr, &st, &subst) {
                    Some(form) => st.path_conds.push(form),
                    None => self.push_undecidable(f, ref_expr),
                }
            }
        }

        let empty_subst = HashMap::new();
        let has_entry_contracts = !f.requires.is_empty()
            || f.params.iter().any(|p| p.refinement.is_some());
        for p in &f.params {
            if let Some(ref r) = p.refinement {
                let p_ty = st.var_types.get(&p.name).cloned();
                self.check_contract_opaque_privacy_with_v(f, &st, &fn_ret_ty, p_ty.as_ref(), r);
            }
        }
        if let Some(ref rr) = f.ret_refinement {
            self.check_contract_opaque_privacy_with_v(f, &st, &fn_ret_ty, Some(&fn_ret_ty), rr);
        }
        for req in &f.requires {
            self.check_contract_opaque_privacy(f, &st, &fn_ret_ty, req);
            match self.expr_to_formula(req, &st, &empty_subst) {
                Some(form) => st.path_conds.push(form),
                None => self.push_undecidable(f, req),
            }
        }
        for ens in &f.ensures {
            self.check_contract_opaque_privacy(f, &st, &fn_ret_ty, ens);
        }
        let is_external_stub = f.body.is_empty()
            && !f.crate_name.is_empty()
            && !self.cap_policy.crate_name.is_empty()
            && f.crate_name != self.cap_policy.crate_name;
        if has_entry_contracts
            && !is_external_stub
            && self.prove(&st.path_conds, &Formula::False).is_ok()
        {
            self.emit_fn_diag(
                f,
                "E_REQ_UNSAT",
                &f.span,
                format!(
                    "unsatisfiable precondition/refinement in '{}': entry assumptions are contradictory (vacuous contract)",
                    f.name
                ),
                Some("entry preconditions and parameter refinements must be satisfiable".to_string()),
                None,
                "relax contradictory `req` or parameter refinement constraints".to_string(),
            );
        }

        self.entry_ssa = st.ssa_map.iter().map(|(k, v)| (k.clone(), v.clone())).collect();
        self.check_old_uses(f, &st);

        // Recursion termination setup (direct & mutual recursion via SCC):
        let fn_key = fn_canonical_key(f);
        let allows_diverge = f.effects.iter().any(|e| e == "diverge");
        if self.call_graph.is_recursive(&fn_key) && !allows_diverge && f.decreases.is_none() {
            self.emit_fn_diag(
                f,
                "E_RECURSION_NON_TOTAL",
                &f.span,
                format!(
                    "recursive function '{}' missing termination measure `dec <expr>` (totality required)",
                    f.name
                ),
                Some("totality: dec >= 0 && dec' < dec".to_string()),
                None,
                "add `dec <non-negative decreasing expression>` on the function or declare `eff { diverge }`".to_string(),
            );
        }
        if let Some(ref dec_expr) = f.decreases {
            self.check_contract_opaque_privacy(f, &st, &fn_ret_ty, dec_expr);
            if let Some(dec_lin) = self.expr_to_lin(dec_expr, &st, &empty_subst) {
                let non_neg = Formula::ge(dec_lin.clone(), LinExpr::constant(0));
                self.check_obligation(
                    f,
                    &mut st,
                    &non_neg,
                    "E_FN_DEC_NEG",
                    &format!(
                        "function termination measure `{}` may be negative on entry",
                        dec_expr.to_source()
                    ),
                    Some(format!("{} >= 0", dec_expr.to_source())),
                    &dec_expr.span,
                    "strengthen `req` preconditions to prove termination measure >= 0",
                );
                st.fn_dec_entry = Some(dec_lin);
            } else {
                self.push_undecidable(f, dec_expr);
            }
        }

        let body = crate::shadow::rename_shadowed(f);
        let returned = self.verify_block(f, &body, &mut st, &fn_ret_ty);

        if !returned {
            if fn_ret_ty != Type::Unit {
                self.emit_fn_diag(
                    f,
                    "E_MISSING_RETURN",
                    &f.span,
                    format!("function '{}' can exit without returning {}", f.name, fn_ret_ty.display()),
                    None,
                    None,
                    "add an explicit `ret <expr>` along every control-flow path".to_string(),
                );
            } else {
                self.check_no_leaks(f, &st, None, &f.span);
                if !f.ensures.is_empty() || f.ret_refinement.is_some() {
                    let unit = Expr { kind: ExprKind::Unit, span: f.span };
                    self.check_postconditions(f, &mut st, &fn_ret_ty, &ExprInfo::with_ty(Type::Unit), &unit, &f.span);
                }
            }
        }

        (
            st.proven_obligations,
            st.eliminated_bounds_checks,
            st.eliminated_div_checks,
        )
    }

    pub(crate) fn push_undecidable(&mut self, f: &FnDecl, e: &Expr) {
        self.emit_fn_diag(
            f,
            "E_CONTRACT_UNDECIDABLE",
            &e.span,
            format!("contract expression `{}` is outside decidable QF_LIA fragment", e.to_source()),
            Some(e.to_source()),
            None,
            "express contract using linear arithmetic, comparisons, and boolean logic".to_string(),
        );
    }

    pub(crate) fn verify_block(&mut self, f: &FnDecl, stmts: &[Stmt], st: &mut VerifyState, fn_ret_ty: &Type) -> bool {
        for stmt in stmts {
            if self.verify_stmt(f, stmt, st, fn_ret_ty) {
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

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn bind_let_value(
        &mut self,
        f: &FnDecl,
        name: &str,
        ownership: Ownership,
        resolved_ty: &Type,
        refinement: Option<&Expr>,
        value: &Expr,
        span: &Span,
        st: &mut VerifyState,
    ) -> Type {
        let mut val_info = self.verify_value(f, value, resolved_ty, st);

        // String literal passed where Slice<u8> is expected
        if let (Type::Slice(elem), ExprKind::Str(lit)) = (resolved_ty, &value.kind) {
            if **elem == Type::U8 {
                val_info.ty = Some(Type::Slice(Box::new(Type::U8)));
                val_info.slice_len = Some(LinExpr::constant(lit.len() as i128));
                val_info.is_view = true;
            }
        }
        // Empty ArrayLit zero-init for Slice<T>
        if let (Type::Slice(_), ExprKind::ArrayLit(elems)) = (resolved_ty, &value.kind) {
            if elems.is_empty() {
                val_info.ty = Some(resolved_ty.clone());
                val_info.slice_len = Some(LinExpr::constant(0));
            }
        }

        if val_info.ty == Some(Type::Unit) && *resolved_ty != Type::Unit {
            self.type_mismatch(f, span, format!("`{}` has no value to bind to `{}`", value.to_source(), name));
        }

        let eff_ty = match (resolved_ty, &val_info.ty) {
            (Type::Infer, Some(Type::U8)) => Type::I64,
            (Type::Infer, Some(inferred)) => inferred.clone(),
            (Type::Infer, None) => Type::I64,
            _ => resolved_ty.clone(),
        };

        // Narrowing check for `u8` locals & `[u8; N]` array initializers
        if !matches!(eff_ty, Type::Array(..)) {
            self.check_flow(f, st, &eff_ty, &val_info, value, span);
        } else if let Type::Array(_, exp_n) = eff_ty {
            match &value.kind {
                ExprKind::ArrayRepeat(val_e, n) => {
                    if *n != exp_n {
                        self.emit_fn_diag(
                            f,
                            "E_TYPE_MISMATCH",
                            span,
                            format!(
                                "array repeat length {} does not match expected length {}",
                                n, exp_n
                            ),
                            None,
                            None,
                            format!("use `[{}; {}]` to match declared length", val_e.to_source(), exp_n),
                        );
                    }
                }
                ExprKind::ArrayRepeatConst(_, cname) => {
                    if let Some(ConstVal::Int(n)) = self.const_env.get(cname) {
                        if *n >= 0 && *n != exp_n as i128 {
                            self.emit_fn_diag(
                                f,
                                "E_TYPE_MISMATCH",
                                span,
                                format!(
                                    "array repeat length `{}` ({}) does not match expected length {}",
                                    cname, n, exp_n
                                ),
                                None,
                                None,
                                format!("match array repeat length with declared length {}", exp_n),
                            );
                        }
                    }
                }
                _ => {}
            }
        }

        let eff_own = if eff_ty.is_linear() && ownership == Ownership::Copy {
            Ownership::Own
        } else if matches!(eff_ty, Type::Slice(_)) && val_info.is_view {
            Ownership::View
        } else {
            ownership
        };
        let ssa = st.fresh(name);
        st.var_types.insert(name.to_string(), eff_ty.clone());
        st.var_ownership.insert(name.to_string(), eff_own);
        st.bind_ssa(name.to_string(), ssa.clone());

        if let Some(ref lin) = val_info.lin {
            st.bind_value(&ssa, lin);
        }
        self.assume_range_for_type(st, &eff_ty, &ssa);

        let mut bound_len_ssa: Option<String> = None;
        if matches!(eff_ty, Type::Slice(_)) {
            let len_key = format!("{}.len", name);
            let len_ssa = st.fresh(&len_key);
            st.bind_ssa(len_key.clone(), len_ssa.clone());
            st.slice_len_keys.insert(len_key);
            st.assume_slice_len_range(&len_ssa);
            if let Some(ref slen) = val_info.slice_len {
                st.path_conds.push(Formula::eq(LinExpr::var(&len_ssa), slen.clone()));
            }
            bound_len_ssa = Some(len_ssa);

            if !val_info.buf_origins.is_empty() {
                st.slice_buf_origin
                    .insert(name.to_string(), val_info.buf_origins.clone());
            } else {
                st.slice_buf_origin.remove(name);
            }
            if val_info.is_freed_slice {
                st.freed_slices.insert(name.to_string());
            } else {
                st.freed_slices.remove(name);
            }
            if val_info.is_stack_slice {
                st.stack_slices.insert(name.to_string());
            } else {
                st.stack_slices.remove(name);
            }
            if let ExprKind::Call { callee, args, .. } = &value.kind {
                if callee == "slice.from_array" {
                    if let Some(arg0) = args.first() {
                        if let Some(fp) = field_path(arg0) {
                            st.record_array_slice_alias(&fp, name);
                        } else if let Some(root) = place_root_var(arg0) {
                            st.record_array_slice_alias(root, name);
                        }
                    }
                }
            }
        } else if matches!(eff_ty, Type::Enum(_) | Type::Array(_, _) | Type::NamedArray(_, _))
            || self.is_generic_enum(&eff_ty)
        {
            if val_info.is_view || ownership == Ownership::View {
                st.ro_enum_vars.insert(name.to_string());
            } else {
                st.ro_enum_vars.remove(name);
            }
            if !val_info.buf_origins.is_empty() {
                st.slice_buf_origin
                    .insert(name.to_string(), val_info.buf_origins.clone());
            } else {
                st.slice_buf_origin.remove(name);
            }
            if val_info.is_freed_slice {
                st.freed_slices.insert(name.to_string());
            } else {
                st.freed_slices.remove(name);
            }
            if val_info.is_stack_slice {
                st.stack_slices.insert(name.to_string());
            } else {
                st.stack_slices.remove(name);
            }
        } else {
            st.ro_enum_vars.remove(name);
            st.stack_slices.remove(name);
            if !val_info.buf_origins.is_empty() {
                st.slice_buf_origin
                    .insert(name.to_string(), val_info.buf_origins.clone());
            } else {
                st.slice_buf_origin.remove(name);
            }
        }
        {
            let mut embedded = BTreeSet::new();
            crate::summary::collect_embedded_array_aliases(value, &st.array_slice_aliases, &mut embedded);
            for r in embedded {
                if r != name {
                    st.record_array_slice_alias(&r, name);
                }
            }
        }

        // Track capacity / freed status of buffers allocated via `mem.alloc(cap)`
        st.buf_caps.remove(name);
        st.freed_bufs.remove(name);
        if let ExprKind::Call { callee, args, .. } = &value.kind {
            if callee == "mem.alloc" && args.len() == 1 {
                if let Some(cap_lin) = self.expr_to_lin(&args[0], st, &HashMap::new()) {
                    st.buf_caps.insert(name.to_string(), cap_lin);
                }
            } else if callee == "os.argc" && args.is_empty() {
                st.argc_ssa = Some(ssa.clone());
            }
        } else if let ExprKind::Var(src_v) = &value.kind {
            if st.freed_bufs.contains(src_v) {
                st.freed_bufs.insert(name.to_string());
            }
        }

        match &eff_ty {
            Type::Struct(sname) => {
                self.bind_struct_value_ssa(f, st, name, sname, value, &val_info);
            }
            Type::Generic { name: sname, args } if self.structs.contains_key(sname) => {
                self.bind_struct_value_ssa_generic(f, st, name, sname, args, value, &val_info);
            }
            _ => {}
        }

        if let Some(ref_expr) = refinement {
            self.check_contract_opaque_privacy_with_v(f, st, &f.ret_ty, Some(&eff_ty), ref_expr);
            let mut subst = HashMap::new();
            subst.insert("v".to_string(), LinExpr::var(&ssa));
            subst.insert(name.to_string(), LinExpr::var(&ssa));
            if let Some(ref lssa) = bound_len_ssa {
                subst.insert("v.len".to_string(), LinExpr::var(lssa));
                subst.insert(format!("{}.len", name), LinExpr::var(lssa));
            }
            match self.expr_to_formula(ref_expr, st, &subst) {
                Some(goal) => {
                    self.check_obligation(
                        f,
                        st,
                        &goal,
                        "E_REFINEMENT_FAIL",
                        &format!("refinement `{}` for `{}` not proven", ref_expr.to_source(), name),
                        Some(ref_expr.to_source()),
                        span,
                        &format!("strengthen preconditions or guard value assigned to `{}`", name),
                    );
                    st.path_conds.push(goal);
                }
                None => self.push_undecidable(f, ref_expr),
            }
        }

        if let Type::Enum(ref ename) = eff_ty {
            if is_builtin_os_result_enum(ename) {
                if let ExprKind::Var(src_r) = &value.kind {
                    if let Some((sr, sown, ResourceStatus::Live(_))) =
                        st.linear_state.get(src_r).cloned()
                    {
                        if sown == Ownership::View && eff_own == Ownership::Own {
                            self.emit_fn_diag(
                                f,
                                "E_VIEW_MOVE",
                                span,
                                format!("cannot move `view` linear result '{}' into `own` binding '{}'", src_r, name),
                                Some(format!("own {}", name)),
                                None,
                                format!("bind '{}' from an `own` {}", name, ename),
                            );
                        }
                        if eff_own == Ownership::Own {
                            st.linear_state.insert(
                                src_r.clone(),
                                (sr, sown, ResourceStatus::Consumed(span.line)),
                            );
                        }
                    }
                }
                if let Some((old_r, Ownership::Own, ResourceStatus::Live(old_s))) =
                    st.linear_state.get(name).cloned()
                {
                    self.emit_fn_diag(
                        f,
                        "E_RESOURCE_LEAK",
                        span,
                        format!(
                            "linear resource leak: shadowing unconsumed `{}: {}@{}`",
                            name, old_r, old_s
                        ),
                        Some(format!("linear resource {} consumed before shadowing", name)),
                        None,
                        format!("consume `{}` before rebinding `{}`", name, name),
                    );
                }
                st.linear_state.insert(
                    name.to_string(),
                    (ename.clone(), eff_own, ResourceStatus::Live("Pending".to_string())),
                );
            }
        }
        if let Type::Resource { name: rname, state } = &eff_ty {
            let actual_state = match &value.kind {
                ExprKind::NewResource { name: nr, state: ns } => {
                    if nr != rname || ns != state {
                        self.emit_fn_diag(
                            f,
                            "E_STATE_MISMATCH",
                            span,
                            format!("expected {}@{}, got {}@{}", rname, state, nr, ns),
                            Some(format!("{}@{}", rname, state)),
                            None,
                            format!("construct `new {}@{}` or update annotation", rname, state),
                        );
                    }
                    ns.clone()
                }
                ExprKind::Call { callee, type_args, .. } => {
                    if let Some(sig) = self.resolve_call_sig(f, callee, type_args) {
                        if let Type::Resource { state: rs, .. } = &sig.ret_ty {
                            rs.clone()
                        } else {
                            state.clone()
                        }
                    } else {
                        state.clone()
                    }
                }
                ExprKind::Var(src_r) => {
                    if let Some((sr, sown, ResourceStatus::Live(ss))) =
                        st.linear_state.get(src_r).cloned()
                    {
                        if sown == Ownership::View && eff_own == Ownership::Own {
                            self.emit_fn_diag(
                                f,
                                "E_VIEW_MOVE",
                                span,
                                format!("cannot move `view` resource '{}' into `own` binding '{}'", src_r, name),
                                Some(format!("own {}", name)),
                                None,
                                format!("bind '{}' as `view` or pass an `own` resource", name),
                            );
                        }
                        if &sr != rname || &ss != state {
                            self.emit_fn_diag(
                                f,
                                "E_STATE_MISMATCH",
                                span,
                                format!("expected {}@{}, got {}@{}", rname, state, sr, ss),
                                Some(format!("{}@{}", rname, state)),
                                None,
                                format!("transition `{}` to `{}` first", src_r, state),
                            );
                        }
                        if eff_own == Ownership::Own {
                            st.linear_state.insert(
                                src_r.clone(),
                                (sr, sown, ResourceStatus::Consumed(span.line)),
                            );
                        }
                        ss
                    } else {
                        state.clone()
                    }
                }
                _ => state.clone(),
            };
            if let Some((old_r, Ownership::Own, ResourceStatus::Live(old_s))) =
                st.linear_state.get(name).cloned()
            {
                self.emit_fn_diag(
                    f,
                    "E_RESOURCE_LEAK",
                    span,
                    format!(
                        "linear resource leak: shadowing unconsumed `{}: {}@{}`",
                        name, old_r, old_s
                    ),
                    Some(format!("linear resource {} consumed before shadowing", name)),
                    None,
                    format!("consume `{}` before rebinding `{}`", name, name),
                );
            }
            st.linear_state.insert(
                name.to_string(),
                (rname.clone(), eff_own, ResourceStatus::Live(actual_state)),
            );
        } else if !eff_ty.is_linear() {
            if let Some((old_r, Ownership::Own, ResourceStatus::Live(old_s))) =
                st.linear_state.get(name).cloned()
            {
                self.emit_fn_diag(
                    f,
                    "E_RESOURCE_LEAK",
                    span,
                    format!(
                        "linear resource leak: shadowing unconsumed `{}: {}@{}`",
                        name, old_r, old_s
                    ),
                    Some(format!("linear resource {} consumed before shadowing", name)),
                    None,
                    format!("consume `{}` before rebinding `{}`", name, name),
                );
                st.linear_state.remove(name);
            }
        }

        eff_ty
    }

    pub(crate) fn verify_stmt(&mut self, f: &FnDecl, stmt: &Stmt, st: &mut VerifyState, fn_ret_ty: &Type) -> bool {
        match &stmt.kind {
            StmtKind::Let {
                name,
                ownership,
                ty,
                refinement,
                value,
            } => {
                let resolved_ty = self.resolve_type(ty, &f.name, &f.crate_name, &stmt.span);
                let _ = self.bind_let_value(
                    f,
                    name,
                    *ownership,
                    &resolved_ty,
                    refinement.as_ref(),
                    value,
                    &stmt.span,
                    st,
                );
                false
            }
            StmtKind::LetMatch {
                name,
                ownership,
                ty,
                refinement,
                scrutinee,
                arms,
            } => {
                let resolved_ty = self.resolve_type(ty, &f.name, &f.crate_name, &stmt.span);
                let scr_info = self.verify_expr_info(f, scrutinee, st);
                let match_ty = scr_info.ty.clone();
                let scr_lin = scr_info.lin.clone();
                let scr_is_view = scr_info.is_view;
                let scr_buf_origins = scr_info.buf_origins;
                let scr_is_freed_slice = scr_info.is_freed_slice;
                let scr_is_linear_enum = matches!(&scr_info.ty, Some(Type::Enum(en)) if is_builtin_os_result_enum(en));
                if scr_is_linear_enum {
                    if let ExprKind::Var(vname) = &scrutinee.kind {
                        if let Some((rname, own, status)) = st.linear_state.get(vname).cloned() {
                            if own == Ownership::View {
                                self.emit_fn_diag(
                                    f,
                                    "E_VIEW_MOVE",
                                    &scrutinee.span,
                                    format!("cannot match-consume borrowed `view` linear result '{}'", vname),
                                    Some(format!("own {}", rname)),
                                    None,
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
                let mut scoped_exempt = outer_linear_keys.clone();
                scoped_exempt.insert(name.clone());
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
                        ExprKind::EnumVariant { enum_name, type_args, .. } => {
                            (Some(enum_name.clone()), type_args.clone())
                        }
                        ExprKind::Call { callee, type_args, .. } => match self.resolve_call_sig(f, callee, type_args).map(|s| s.ret_ty.clone()) {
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
                let mut all_diverge = !arms.is_empty();
                let mut has_wildcard = false;
                let mut neg_pats: Vec<Formula> = Vec::new();
                let mut surviving_arms: Vec<VerifyState> = Vec::new();
                let mut new_breaks = Vec::new();
                let mut inferred_ty: Option<Type> = None;

                for arm in arms {
                    let mut arm_st = st.clone();
                    arm_st.path_conds.extend(neg_pats.clone());
                    if let Some(ref pat) = arm.pattern {
                        self.check_pattern(f, match_ty.as_ref(), pat);
                        if let ExprKind::EnumVariant { enum_name, variant, .. } = &pat.kind {
                            if let Some(vdecl) = self.enums.get(enum_name).and_then(|m| m.get(variant)).cloned() {
                                if scr_enum_name.as_deref() == Some(enum_name.as_str()) {
                                    covered_variants.insert(variant.clone());
                                }
                                if let Some(ref bname) = arm.binding {
                                    if let Some(ref raw_pty) = vdecl.payload {
                                        let sub_pty = self.subst_enum_payload(&f.crate_name, enum_name, &scr_enum_args, raw_pty);
                                        let pty = self.resolve_type(&sub_pty, &f.name, &f.crate_name, &pat.span);
                                        self.bind_match_payload(
                                            &mut arm_st,
                                            bname,
                                            &pty,
                                            scr_is_view,
                                            &scr_buf_origins,
                                            scr_is_freed_slice,
                                            scr_info.is_stack_slice,
                                        scr_info.lin.as_ref(),
                                    );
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
                                            None,
                                            format!(
                                                "remove payload binding `({})` from pattern `{}::{}`",
                                                bname, enum_name, variant
                                            ),
                                        );
                                    }
                                } else if let Some(ref raw_pty) = vdecl.payload {
                                    let sub_pty = self.subst_enum_payload(&f.crate_name, enum_name, &scr_enum_args, raw_pty);
                                    let pty = self.resolve_type(&sub_pty, &f.name, &f.crate_name, &pat.span);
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
                                            None,
                                            format!("bind `{}::{}(h)` and close/consume `h`", enum_name, variant),
                                        );
                                    }
                                }
                            } else {
                                self.emit_fn_diag(
                                    f,
                                    "E_UNKNOWN_VARIANT",
                                    &pat.span,
                                    format!("unknown enum variant `{}::{}` in match pattern", enum_name, variant),
                                    None,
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
                                        arm_st.path_conds.push(yes);
                                        neg_pats.push(no);
                                    } else {
                                        arm_st.path_conds.push(no);
                                        neg_pats.push(yes);
                                    }
                                }
                            }
                        } else if let (Some(ref sl), Some(pl)) = (&scr_lin, self.expr_to_lin(pat, st, &HashMap::new())) {
                            let eq_f = Formula::eq(sl.clone(), pl);
                            arm_st.path_conds.push(eq_f.clone());
                            neg_pats.push(Formula::not(eq_f));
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
                                None,
                                "match `Ok(h)` explicitly before `_` and close `h`".to_string(),
                            );
                        }
                    }

                    let arm_diverged = if arm.body.is_empty() {
                        self.emit_fn_diag(
                            f,
                            "E_TYPE_MISMATCH",
                            &stmt.span,
                            format!(
                                "empty match arm in `let {}: {} = match ...` (expected expression or `ret`/`break`)",
                                name,
                                resolved_ty.display()
                            ),
                            None,
                            None,
                            format!("end every non-diverging match arm with a value of type `{}`", resolved_ty.display()),
                        );
                        false
                    } else {
                        let (prefix, last_slice) = arm.body.split_at(arm.body.len() - 1);
                        let last = &last_slice[0];
                        let prefix_div = self.verify_block(f, prefix, &mut arm_st, fn_ret_ty);
                        if prefix_div {
                            true
                        } else if let Some(val_expr) = match &last.kind {
                            StmtKind::Expr(e) if !borrow::diverges(e) => Some(e),
                            _ => None,
                        } {
                            let arm_ty = self.bind_let_value(
                                f,
                                name,
                                *ownership,
                                match (&resolved_ty, &inferred_ty) {
                                    (Type::Infer, Some(first)) => first,
                                    _ => &resolved_ty,
                                },
                                refinement.as_ref(),
                                val_expr,
                                &last.span,
                                &mut arm_st,
                            );
                            if inferred_ty.is_none() {
                                inferred_ty = Some(arm_ty);
                            }
                            false
                        } else {
                            let last_div = self.verify_stmt(f, last, &mut arm_st, fn_ret_ty);
                            if !last_div {
                                self.emit_fn_diag(
                                    f,
                                    "E_TYPE_MISMATCH",
                                    &last.span,
                                    format!(
                                        "match arm in `let {}: {} = match ...` must end with a value expression or diverge (`ret`/`break`)",
                                        name,
                                        resolved_ty.display()
                                    ),
                                    None,
                                    None,
                                    format!("end the match arm with a `{}` expression or `ret`/`break`", resolved_ty.display()),
                                );
                            }
                            last_div
                        }
                    };

                    st.proven_obligations += arm_st.proven_obligations - st.proven_obligations;
                    st.eliminated_bounds_checks += arm_st.eliminated_bounds_checks - st.eliminated_bounds_checks;
                    st.eliminated_div_checks += arm_st.eliminated_div_checks - st.eliminated_div_checks;
                    st.ssa_counter = st.ssa_counter.max(arm_st.ssa_counter);
                    new_breaks.extend(arm_st.break_states.iter().skip(pre_breaks).cloned());

                    if !arm_diverged {
                        self.check_scoped_leaks(f, &arm_st, &scoped_exempt, &stmt.span);
                        if let Some(ref bname) = arm.binding {
                            if bname != name {
                                arm_st.restore_shadowed_var(st, bname);
                            }
                        }
                        all_diverge = false;
                        surviving_arms.push(arm_st);
                    }
                }

                // Exhaustiveness check: enum matches must cover all variants or have `_`;
                // non-enum `let ... = match` must have `_` so `name` is always initialized!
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
                                        "non-exhaustive match on enum `{}` in `let {} = match`: missing variant(s) {}",
                                        ename,
                                        name,
                                        missing.join(", ")
                                    ),
                                    Some(format!("exhaustive match over {}", ename)),
                                    None,
                                    format!("add arms for {} or a wildcard `_ => ...` arm", missing.join(", ")),
                                );
                            }
                        }
                    }
                } else if match_ty == Some(Type::Bool) && seen_true && seen_false {
                    is_exhaustive = true;
                } else if !has_wildcard {
                    self.emit_fn_diag(
                        f,
                        "E_NON_EXHAUSTIVE_MATCH",
                        &stmt.span,
                        format!(
                            "non-exhaustive `let {} = match` requires a wildcard `_ => ...` arm",
                            name
                        ),
                        Some("exhaustive match expression".to_string()),
                        None,
                        "add a wildcard `_ => ...` arm to guarantee initialization".to_string(),
                    );
                }

                st.break_states.extend(new_breaks);

                if all_diverge && is_exhaustive {
                    return true;
                }

                let final_ty = inferred_ty.unwrap_or(resolved_ty);
                let final_own = if surviving_arms
                    .iter()
                    .any(|a| a.var_ownership.get(name) == Some(&Ownership::View))
                {
                    Ownership::View
                } else if final_ty.is_linear() && *ownership == Ownership::Copy {
                    Ownership::Own
                } else {
                    *ownership
                };
                st.var_types.insert(name.clone(), final_ty.clone());
                st.var_ownership.insert(name.clone(), final_own);

                if let Some(first_arm) = surviving_arms.first() {
                    // Check linear agreement for outer resources and newly bound linear `name`
                    for other_arm in surviving_arms.iter().skip(1) {
                        for k in &scoped_exempt {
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
                                        None,
                                        format!("ensure all non-returning match arms leave '{}' in the same state", k),
                                    );
                                }
                            }
                        }
                    }

                    // Conservative view, view_fields, ro_enum_vars, slice_len_keys propagation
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
                        st.slice_len_keys.extend(arm_st.slice_len_keys.iter().cloned());
                    }

                    // Merge buf_caps, freed_bufs, slice_buf_origin, freed_slices across arms
                    let arm_refs: Vec<&VerifyState> = surviving_arms.iter().collect();
                    Self::merge_branch_memory_state(st, &arm_refs);

                    // Collect every modified outer key plus `name` and `name.*`
                    let name_dot = format!("{}.", name);
                    let mut to_merge = BTreeSet::new();
                    to_merge.insert(name.clone());
                    for arm_st in &surviving_arms {
                        for (k, v) in &arm_st.ssa_map {
                            let root = k.split('.').next().unwrap_or(k);
                            if k == name
                                || k.starts_with(&name_dot)
                                || (st.ssa_map.get(k) != Some(v) && st.var_types.contains_key(root))
                            {
                                to_merge.insert(k.clone());
                            }
                        }
                    }

                    let mut merged_pairs: Vec<(String, String)> = Vec::with_capacity(to_merge.len());
                    for var in to_merge {
                        let merged = st.fresh(&var);
                        st.bind_ssa(var.clone(), merged.clone());
                        merge_buf_cap(st, &surviving_arms.iter().collect::<Vec<_>>(), &var);
                        self.assume_range_for_ssa_key(st, &var, &merged);
                        merged_pairs.push((var, merged));
                    }

                    if surviving_arms.len() <= 8 && !merged_pairs.is_empty() {
                        let mut disj = Vec::new();
                        for arm_st in &surviving_arms {
                            let mut branch = Vec::new();
                            for (var, merged) in &merged_pairs {
                                let a_ssa = arm_st.current_ssa(var);
                                branch.push(Formula::eq(
                                    LinExpr::var(merged),
                                    LinExpr::var(&a_ssa),
                                ));
                            }
                            branch.extend(arm_st.path_conds.iter().skip(pre_path_len).cloned());
                            disj.push(Formula::And(branch));
                        }
                        if !disj.is_empty() {
                            st.path_conds.push(Formula::Or(disj));
                        }
                    }
                    for (var, _) in &merged_pairs {
                        self.assume_invariants_along(st, var);
                    }

                    for k in &scoped_exempt {
                        if let Some(val) = first_arm.linear_state.get(k).cloned() {
                            st.linear_state.insert(k.clone(), val);
                        }
                    }
                } else {
                    // Fallback if no arm survived (e.g. non-exhaustive all-diverging match)
                    let ssa = st.fresh(name);
                    st.bind_ssa(name.clone(), ssa.clone());
                    self.assume_range_for_type(st, &final_ty, &ssa);
                }
                false
            }
            StmtKind::Assign { name, value } => {
                let var_ty = st.var_types.get(name).cloned();
                let mut val_info = self.verify_value(f, value, var_ty.as_ref().unwrap_or(&Type::Infer), st);

                // Linear resource leak / move check on assignment
                let is_self_assign = matches!(&value.kind, ExprKind::Var(src) if src == name);
                if !is_self_assign {
                    if let Some((old_r, Ownership::Own, ResourceStatus::Live(old_s))) =
                        st.linear_state.get(name).cloned()
                    {
                        self.emit_fn_diag(
                            f,
                            "E_RESOURCE_LEAK",
                            &stmt.span,
                            format!(
                                "linear resource leak: overwriting unconsumed `{}: {}@{}`",
                                name, old_r, old_s
                            ),
                            Some(format!("linear resource {} consumed before assignment", name)),
                            None,
                            format!("consume `{}` before reassigning it", name),
                        );
                    }
                    if let ExprKind::Var(src) = &value.kind {
                        if let Some((sr, sown, sstat)) = st.linear_state.get(src).cloned() {
                            let target_own = st
                                .var_ownership
                                .get(name)
                                .copied()
                                .unwrap_or(Ownership::Own);
                            if sown == Ownership::View && target_own == Ownership::Own {
                                self.emit_fn_diag(
                                    f,
                                    "E_VIEW_MOVE",
                                    &stmt.span,
                                    format!(
                                        "cannot move `view` resource '{}' into `own` variable '{}'",
                                        src, name
                                    ),
                                    Some(format!("own {}", name)),
                                    None,
                                    format!("assign an `own` resource to '{}'", name),
                                );
                            }
                            if let ResourceStatus::Live(ss) = sstat {
                                if target_own == Ownership::Own {
                                    st.linear_state.insert(
                                        src.clone(),
                                        (sr.clone(), sown, ResourceStatus::Consumed(stmt.span.line)),
                                    );
                                }
                                st.linear_state.insert(
                                    name.clone(),
                                    (sr, target_own, ResourceStatus::Live(ss)),
                                );
                            } else {
                                st.linear_state.insert(
                                    name.clone(),
                                    (sr, target_own, sstat),
                                );
                            }
                        }
                    } else if let Some(Type::Resource { name: rname, state }) = val_info.ty.as_ref() {
                        let target_own = st
                            .var_ownership
                            .get(name)
                            .copied()
                            .unwrap_or(Ownership::Own);
                        st.linear_state.insert(
                            name.clone(),
                            (rname.clone(), target_own, ResourceStatus::Live(state.clone())),
                        );
                    }
                }

                if let (Some(Type::Slice(ref elem)), ExprKind::Str(lit)) = (&var_ty, &value.kind) {
                    if **elem == Type::U8 {
                        val_info.ty = Some(Type::Slice(Box::new(Type::U8)));
                        val_info.slice_len = Some(LinExpr::constant(lit.len() as i128));
                        val_info.is_view = true;
                    }
                }

                if let Some(ref target) = var_ty {
                    self.check_flow(f, st, target, &val_info, value, &stmt.span);
                }

                self.check_caller_store(f, name, StorePath::Whole, &val_info, &stmt.span);

                if matches!(var_ty, Some(Type::Slice(_))) && val_info.is_view {
                    // Prevent laundering a read-only `view` slice into a mutable slice variable!
                    st.var_ownership.insert(name.clone(), Ownership::View);
                }

                let ssa = st.fresh(name);
                st.bind_ssa(name.clone(), ssa.clone());
                // SOUNDNESS FIX (Mythos v1.0.1): Reassigning a buffer var MUST invalidate its old tracked capacity!
                st.buf_caps.remove(name);
                st.freed_bufs.remove(name);
                if let ExprKind::Call { callee, args, .. } = &value.kind {
                    if callee == "mem.alloc" && args.len() == 1 {
                        if let Some(cap_lin) = self.expr_to_lin(&args[0], st, &HashMap::new()) {
                            st.buf_caps.insert(name.clone(), cap_lin);
                        }
                    } else if callee == "os.argc" && args.is_empty() {
                        st.argc_ssa = Some(ssa.clone());
                    }
                } else if let ExprKind::Var(src_v) = &value.kind {
                    if st.freed_bufs.contains(src_v) {
                        st.freed_bufs.insert(name.clone());
                    }
                }
                if let Some(ref lin) = val_info.lin {
                    st.bind_value(&ssa, lin);
                }
                match &var_ty {
                    Some(Type::Slice(_)) => {
                        let len_key = format!("{}.len", name);
                        let len_ssa = st.fresh(&len_key);
                        st.bind_ssa(len_key.clone(), len_ssa.clone());
                        st.slice_len_keys.insert(len_key);
                        st.assume_slice_len_range(&len_ssa);
                        if let Some(ref slen) = val_info.slice_len {
                            st.path_conds.push(Formula::eq(LinExpr::var(&len_ssa), slen.clone()));
                        }
                        if !val_info.buf_origins.is_empty() {
                            st.slice_buf_origin
                                .insert(name.clone(), val_info.buf_origins.clone());
                        } else {
                            st.slice_buf_origin.remove(name);
                        }
                        if val_info.is_freed_slice {
                            st.freed_slices.insert(name.clone());
                        } else {
                            st.freed_slices.remove(name);
                        }
                        if val_info.is_stack_slice {
                            st.stack_slices.insert(name.clone());
                        } else {
                            st.stack_slices.remove(name);
                        }
                        if let ExprKind::Call { callee, args, .. } = &value.kind {
                            if callee == "slice.from_array" {
                                if let Some(arg0) = args.first() {
                                    if let Some(fp) = field_path(arg0) {
                                        st.record_array_slice_alias(&fp, name);
                                    } else if let Some(root) = place_root_var(arg0) {
                                        st.record_array_slice_alias(root, name);
                                    }
                                }
                            }
                        }
                    }
                    Some(Type::Struct(sname)) => {
                        self.bind_struct_value_ssa(f, st, name, sname, value, &val_info);
                        let mut embedded = BTreeSet::new();
                        crate::summary::collect_embedded_array_aliases(value, &st.array_slice_aliases, &mut embedded);
                        for r in embedded {
                            if r != *name {
                                st.record_array_slice_alias(&r, name);
                            }
                        }
                    }
                    Some(Type::Generic { name: sname, args }) if self.structs.contains_key(sname) => {
                        self.bind_struct_value_ssa_generic(f, st, name, sname, args, value, &val_info);
                        let mut embedded = BTreeSet::new();
                        crate::summary::collect_embedded_array_aliases(value, &st.array_slice_aliases, &mut embedded);
                        for r in embedded {
                            if r != *name {
                                st.record_array_slice_alias(&r, name);
                            }
                        }
                    }
                    Some(Type::Enum(ename)) => {
                        self.assume_enum_range(st, &ssa, ename);
                        if val_info.is_view {
                            st.ro_enum_vars.insert(name.clone());
                        } else {
                            st.ro_enum_vars.remove(name);
                        }
                        if !val_info.buf_origins.is_empty() {
                            st.slice_buf_origin
                                .insert(name.clone(), val_info.buf_origins.clone());
                        } else {
                            st.slice_buf_origin.remove(name);
                        }
                        if val_info.is_freed_slice {
                            st.freed_slices.insert(name.clone());
                        } else {
                            st.freed_slices.remove(name);
                        }
                        if val_info.is_stack_slice {
                            st.stack_slices.insert(name.clone());
                        } else {
                            st.stack_slices.remove(name);
                        }
                    }
                    Some(Type::Generic { name: ename, .. }) if self.enums.contains_key(ename) => {
                        self.assume_enum_range(st, &ssa, ename);
                        if val_info.is_view {
                            st.ro_enum_vars.insert(name.clone());
                        } else {
                            st.ro_enum_vars.remove(name);
                        }
                        if !val_info.buf_origins.is_empty() {
                            st.slice_buf_origin
                                .insert(name.clone(), val_info.buf_origins.clone());
                        } else {
                            st.slice_buf_origin.remove(name);
                        }
                        if val_info.is_freed_slice {
                            st.freed_slices.insert(name.clone());
                        } else {
                            st.freed_slices.remove(name);
                        }
                        if val_info.is_stack_slice {
                            st.stack_slices.insert(name.clone());
                        } else {
                            st.stack_slices.remove(name);
                        }
                    }
                    Some(Type::Array(_, _) | Type::NamedArray(_, _)) => {
                        if val_info.is_view {
                            st.ro_enum_vars.insert(name.clone());
                        } else {
                            st.ro_enum_vars.remove(name);
                        }
                        if !val_info.buf_origins.is_empty() {
                            st.slice_buf_origin
                                .insert(name.clone(), val_info.buf_origins.clone());
                        } else {
                            st.slice_buf_origin.remove(name);
                        }
                        if val_info.is_freed_slice {
                            st.freed_slices.insert(name.clone());
                        } else {
                            st.freed_slices.remove(name);
                        }
                        if val_info.is_stack_slice {
                            st.stack_slices.insert(name.clone());
                        } else {
                            st.stack_slices.remove(name);
                        }
                        st.propagate_alias_taint(
                            name,
                            val_info.is_view || !val_info.ro_struct_fields.is_empty(),
                            val_info.is_stack_slice || !val_info.stack_struct_fields.is_empty(),
                            &val_info.buf_origins,
                            val_info.is_freed_slice,
                        );
                    }
                    Some(ty) => {
                        self.assume_range_for_type(st, ty, &ssa);
                        if !val_info.buf_origins.is_empty() {
                            st.slice_buf_origin
                                .insert(name.clone(), val_info.buf_origins.clone());
                        } else {
                            st.slice_buf_origin.remove(name);
                        }
                    }
                    None => st.assume_i64_range(&ssa),
                }
                false
            }
            StmtKind::FieldAssign { target, fields, value } => {
                let full_path = if fields.is_empty() {
                    target.clone()
                } else {
                    format!("{}.{}", target, fields.join("."))
                };
                if st.var_ownership.get(target) == Some(&Ownership::View) {
                    self.emit_fn_diag(
                        f,
                        "E_VIEW_MUTATE",
                        &stmt.span,
                        format!("cannot mutate field `{}` through read-only `view` borrow", full_path),
                        Some(format!("view {}", target)),
                        None,
                        format!("remove `view` from parameter `{}` to allow field mutation", target),
                    );
                }

                // Resolve nested struct field chain and check existence
                let resolved_field_ty = if let Some(root_ty) = st.var_types.get(target).cloned() {
                    let mut cur = root_ty;
                    let mut ok = true;
                    for fld in fields {
                        match cur {
                            Type::Struct(ref sname) => {
                                if let Some(decl_fields) = self.structs.get(sname) {
                                    if let Some((_, fty, _)) = decl_fields.iter().find(|(n, _, _)| n == fld) {
                                        cur = fty.clone();
                                    } else {
                                        self.emit_fn_diag(
                                            f,
                                            "E_UNKNOWN_FIELD",
                                            &stmt.span,
                                            format!("struct `{}` has no field `{}` in assignment `{}`", sname, fld, full_path),
                                            None,
                                            None,
                                            format!("check declared fields of struct `{}`", sname),
                                        );
                                        ok = false;
                                        break;
                                    }
                                } else {
                                    self.emit_fn_diag(
                                        f,
                                        "E_UNKNOWN_STRUCT",
                                        &stmt.span,
                                        format!("unknown struct `{}` in field assignment `{}`", sname, full_path),
                                        None,
                                        None,
                                        format!("declare `struct {}` before mutating its fields", sname),
                                    );
                                    ok = false;
                                    break;
                                }
                            }
                            Type::Generic { ref name, ref args } if self.structs.contains_key(name) => {
                                if let Some(decl_fields) = self.struct_fields_substituted(name, args) {
                                    if let Some((_, fty, _)) = decl_fields.into_iter().find(|(n, _, _)| n == fld) {
                                        cur = fty;
                                    } else {
                                        self.emit_fn_diag(
                                            f,
                                            "E_UNKNOWN_FIELD",
                                            &stmt.span,
                                            format!("struct `{}` has no field `{}` in assignment `{}`", name, fld, full_path),
                                            None,
                                            None,
                                            format!("check declared fields of struct `{}`", name),
                                        );
                                        ok = false;
                                        break;
                                    }
                                } else {
                                    ok = false;
                                    break;
                                }
                            }
                            ref other => {
                                self.emit_fn_diag(
                                    f,
                                    "E_UNKNOWN_FIELD",
                                    &stmt.span,
                                    format!("cannot access field `{}` on non-struct type `{}` in `{}`", fld, other.display(), full_path),
                                    None,
                                    None,
                                    format!("ensure `{}` has a struct type with field `{}`", target, fld),
                                );
                                ok = false;
                                break;
                            }
                        }
                    }
                    if ok { Some(cur) } else { None }
                } else {
                    None
                };

                let expected = resolved_field_ty.clone().unwrap_or(Type::Infer);
                let mut val_info = self.verify_value(f, value, &expected, st);

                if let (Some(Type::Slice(ref elem)), ExprKind::Str(lit)) = (&resolved_field_ty, &value.kind) {
                    if **elem == Type::U8 {
                        val_info.ty = Some(Type::Slice(Box::new(Type::U8)));
                        val_info.slice_len = Some(LinExpr::constant(lit.len() as i128));
                        val_info.is_view = true;
                    }
                }

                if let Some(ref fty) = resolved_field_ty {
                    if fty.is_numeric() || val_info.ty.as_ref().is_some_and(Type::is_float) {
                        self.check_flow(f, st, fty, &val_info, value, &stmt.span);
                    } else if let Some(ref vty) = val_info.ty {
                        if !Self::types_compatible(fty, vty) {
                            self.emit_fn_diag(
                                f,
                                "E_TYPE_MISMATCH",
                                &stmt.span,
                                format!("cannot assign value of type `{}` to field `{}` of type `{}`", vty.display(), full_path, fty.display()),
                                None,
                                None,
                                format!("assign a value of type `{}` to `{}`", fty.display(), full_path),
                            );
                        }
                    }
                }

                self.check_caller_store(f, target, StorePath::Inside, &val_info, &stmt.span);

                let ssa = st.fresh(&full_path);
                st.bind_ssa(full_path.clone(), ssa.clone());
                if let Some(ref lin) = val_info.lin {
                    st.bind_value(&ssa, lin);
                }
                match &resolved_field_ty {
                    Some(Type::Slice(_)) => {
                        let len_key = format!("{}.len", full_path);
                        let len_ssa = st.fresh(&len_key);
                        st.bind_ssa(len_key.clone(), len_ssa.clone());
                        st.slice_len_keys.insert(len_key);
                        st.assume_slice_len_range(&len_ssa);
                        if let Some(ref slen) = val_info.slice_len {
                            st.path_conds.push(Formula::eq(LinExpr::var(&len_ssa), slen.clone()));
                        }
                        if val_info.is_view {
                            st.view_fields.insert(full_path.clone());
                        } else {
                            st.view_fields.remove(&full_path);
                        }
                        if !val_info.buf_origins.is_empty() {
                            st.slice_buf_origin
                                .insert(full_path.clone(), val_info.buf_origins.clone());
                        } else {
                            st.slice_buf_origin.remove(&full_path);
                        }
                        if val_info.is_freed_slice {
                            st.freed_slices.insert(full_path.clone());
                        } else {
                            st.freed_slices.remove(&full_path);
                        }
                        if val_info.is_stack_slice {
                            st.stack_slices.insert(full_path.clone());
                        } else {
                            st.stack_slices.remove(&full_path);
                        }
                    }
                    Some(Type::Struct(sub_sname)) => {
                        self.bind_struct_value_ssa(f, st, &full_path, sub_sname, value, &val_info);
                    }
                    Some(Type::Generic { name: sub_sname, args }) if self.structs.contains_key(sub_sname) => {
                        self.bind_struct_value_ssa_generic(f, st, &full_path, sub_sname, args, value, &val_info);
                    }
                    Some(Type::Enum(ename)) => {
                        self.assume_enum_range(st, &ssa, ename);
                        if val_info.is_view {
                            st.view_fields.insert(full_path.clone());
                        } else {
                            st.view_fields.remove(&full_path);
                        }
                        if !val_info.buf_origins.is_empty() {
                            st.slice_buf_origin
                                .insert(full_path.clone(), val_info.buf_origins.clone());
                        } else {
                            st.slice_buf_origin.remove(&full_path);
                        }
                        if val_info.is_freed_slice {
                            st.freed_slices.insert(full_path.clone());
                        } else {
                            st.freed_slices.remove(&full_path);
                        }
                        if val_info.is_stack_slice {
                            st.stack_slices.insert(full_path.clone());
                        } else {
                            st.stack_slices.remove(&full_path);
                        }
                    }
                    Some(Type::Generic { name: ename, .. }) if self.enums.contains_key(ename) => {
                        self.assume_enum_range(st, &ssa, ename);
                        if val_info.is_view {
                            st.view_fields.insert(full_path.clone());
                        } else {
                            st.view_fields.remove(&full_path);
                        }
                        if !val_info.buf_origins.is_empty() {
                            st.slice_buf_origin
                                .insert(full_path.clone(), val_info.buf_origins.clone());
                        } else {
                            st.slice_buf_origin.remove(&full_path);
                        }
                        if val_info.is_freed_slice {
                            st.freed_slices.insert(full_path.clone());
                        } else {
                            st.freed_slices.remove(&full_path);
                        }
                        if val_info.is_stack_slice {
                            st.stack_slices.insert(full_path.clone());
                        } else {
                            st.stack_slices.remove(&full_path);
                        }
                    }
                    Some(Type::Array(_, _) | Type::NamedArray(_, _)) => {
                        if val_info.is_view {
                            st.view_fields.insert(full_path.clone());
                        } else {
                            st.view_fields.remove(&full_path);
                        }
                        if !val_info.buf_origins.is_empty() {
                            st.slice_buf_origin
                                .insert(full_path.clone(), val_info.buf_origins.clone());
                        } else {
                            st.slice_buf_origin.remove(&full_path);
                        }
                        if val_info.is_freed_slice {
                            st.freed_slices.insert(full_path.clone());
                        } else {
                            st.freed_slices.remove(&full_path);
                        }
                        if val_info.is_stack_slice {
                            st.stack_slices.insert(full_path.clone());
                        } else {
                            st.stack_slices.remove(&full_path);
                        }
                        st.propagate_alias_taint(
                            &full_path,
                            val_info.is_view || !val_info.ro_struct_fields.is_empty(),
                            val_info.is_stack_slice || !val_info.stack_struct_fields.is_empty(),
                            &val_info.buf_origins,
                            val_info.is_freed_slice,
                        );
                    }
                    Some(fty) => self.assume_range_for_type(st, fty, &ssa),
                    None => st.assume_i64_range(&ssa),
                }
                let what = format!("assigning `{}`", full_path);
                self.prove_invariants_above(f, st, &full_path, &what, &stmt.span);
                false
            }
            StmtKind::IndexAssign { array, index, value } => {
                let idx_info = self.verify_expr_info(f, index, st);
                self.require_numeric(f, &idx_info, index);
                let val_info = self.verify_expr_info(f, value, st);
                let arr_ty = st.var_types.get(array).cloned();
                if st.var_ownership.get(array) == Some(&Ownership::View) {
                    self.emit_fn_diag(
                        f,
                        "E_VIEW_MUTATE",
                        &stmt.span,
                        format!("cannot mutate element `{}[{}]` through read-only `view` borrow", array, index.to_source()),
                        Some(format!("view {}", array)),
                        None,
                        format!("remove `view` from `{}` to allow indexed mutation", array),
                    );
                }
                match arr_ty {
                    Some(Type::Array(elem_ty, n)) => {
                        if let Some(idx_e) = idx_info.lin {
                            let bounds_goal = Formula::And(vec![
                                Formula::ge(idx_e.clone(), LinExpr::constant(0)),
                                Formula::lt(idx_e, LinExpr::constant(n as i128)),
                            ]);
                            if self.check_obligation(
                                f,
                                st,
                                &bounds_goal,
                                "E_BOUNDS_UNPROVEN",
                                &format!("array write `{}[{}]` out-of-bounds (len = {})", array, index.to_source(), n),
                                Some(format!("0 <= {} < {}", index.to_source(), n)),
                                &stmt.span,
                                &format!("prove `0 <= {} && {} < {}` via `req`, `inv`, or `if` guard", index.to_source(), index.to_source(), n),
                            ) {
                                st.eliminated_bounds_checks += 1;
                            }
                        } else {
                            self.emit_fn_diag(
                                f,
                                "E_BOUNDS_UNPROVEN",
                                &stmt.span,
                                format!("non-linear array write index `{}` cannot be proven in bounds [0, {})", index.to_source(), n),
                                Some(format!("0 <= {} < {}", index.to_source(), n)),
                                None,
                                "mask or guard index with a decidable linear bound".to_string(),
                            );
                        }
                        self.check_flow(f, st, &elem_ty, &val_info, value, &stmt.span);
                        let writes_ro = val_info.is_view || !val_info.ro_struct_fields.is_empty();
                        let writes_stack = val_info.is_stack_slice || !val_info.stack_struct_fields.is_empty();
                        if writes_ro {
                            st.ro_enum_vars.insert(array.clone());
                        }
                        if !val_info.buf_origins.is_empty() {
                            st.slice_buf_origin
                                .entry(array.clone())
                                .or_default()
                                .extend(val_info.buf_origins.iter().cloned());
                        }
                        if val_info.is_freed_slice {
                            st.freed_slices.insert(array.clone());
                        }
                        if writes_stack {
                            st.stack_slices.insert(array.clone());
                        }
                        self.check_caller_store(f, array, StorePath::Inside, &val_info, &stmt.span);
                        st.propagate_alias_taint(
                            array,
                            writes_ro,
                            writes_stack,
                            &val_info.buf_origins,
                            val_info.is_freed_slice,
                        );
                    }
                    Some(Type::Slice(elem_ty)) => {
                        if st.is_slice_freed(array) {
                            self.emit_fn_diag(
                                f,
                                "E_USE_AFTER_FREE",
                                &stmt.span,
                                format!(
                                    "use-after-free: slice `{}` derives from a buffer freed via `mem.free`",
                                    array
                                ),
                                Some(format!("backing buffer of `{}` live", array)),
                                None,
                                format!("do not write to `{}` after freeing its backing buffer", array),
                            );
                        }
                        self.require_effect(f, "mem", "slice.store", &stmt.span);
                        let len_e = LinExpr::var(st.current_ssa(&format!("{}.len", array)));
                        if let Some(idx_e) = idx_info.lin {
                            let bounds_goal = Formula::And(vec![
                                Formula::ge(idx_e.clone(), LinExpr::constant(0)),
                                Formula::lt(idx_e, len_e),
                            ]);
                            if self.check_obligation(
                                f,
                                st,
                                &bounds_goal,
                                "E_SLICE_BOUNDS",
                                &format!("slice write `{}[{}]` out of bounds (must prove `0 <= idx && idx < {}.len`)", array, index.to_source(), array),
                                Some(format!("0 <= {} && {} < {}.len", index.to_source(), index.to_source(), array)),
                                &stmt.span,
                                &format!("guard `if {0} >= 0 && {0} < {1}.len` or iterate with `for {0} in 0..{1}.len`", index.to_source(), array),
                            ) {
                                st.eliminated_bounds_checks += 1;
                            }
                        } else {
                            self.emit_fn_diag(
                                f,
                                "E_SLICE_BOUNDS",
                                &stmt.span,
                                format!("non-linear slice write index `{}` cannot be proven in [0, {}.len)", index.to_source(), array),
                                Some(format!("0 <= {} && {} < {}.len", index.to_source(), index.to_source(), array)),
                                None,
                                format!("guard index with `0 <= idx && idx < {}.len`", array),
                            );
                        }
                        self.check_flow(f, st, &elem_ty, &val_info, value, &stmt.span);
                        self.check_slice_element_store(f, array, &elem_ty, &val_info, &stmt.span);
                    }
                    Some(_) => self.type_mismatch(f, &stmt.span, format!("`{}` cannot be indexed", array)),
                    None => {}
                }
                false
            }
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                // SOUNDNESS FIX (Mythos): NEVER default opaque condition to Formula::True!
                let meaning = self.eval_condition(f, cond, st);
                let (cond_form, else_form) = meaning.map_or((None, None), |(y, n)| (Some(y), Some(n)));
                let outer_linear_keys: HashSet<String> = st.linear_state.keys().cloned().collect();
                let pre_breaks = st.break_states.len();

                let mut then_st = st.clone();
                if let Some(ref cf) = cond_form {
                    then_st.path_conds.push(cf.clone());
                } else {
                    self.extract_then_conjuncts(cond, st, &mut then_st.path_conds);
                }
                let then_ret = self.verify_block(f, then_body, &mut then_st, fn_ret_ty);
                if !then_ret {
                    self.check_scoped_leaks(f, &then_st, &outer_linear_keys, &stmt.span);
                }

                // Advance ssa_counter before cloning `else_st` so then/else never collide on fresh SSA names!
                let mut else_st = st.clone();
                else_st.ssa_counter = then_st.ssa_counter;
                if let Some(ref ef) = else_form {
                    else_st.path_conds.push(ef.clone());
                }
                let else_ret = self.verify_block(f, else_body, &mut else_st, fn_ret_ty);
                if !else_ret {
                    self.check_scoped_leaks(f, &else_st, &outer_linear_keys, &stmt.span);
                }

                st.proven_obligations += (then_st.proven_obligations - st.proven_obligations)
                    + (else_st.proven_obligations - st.proven_obligations);
                st.eliminated_bounds_checks += (then_st.eliminated_bounds_checks - st.eliminated_bounds_checks)
                    + (else_st.eliminated_bounds_checks - st.eliminated_bounds_checks);
                st.eliminated_div_checks += (then_st.eliminated_div_checks - st.eliminated_div_checks)
                    + (else_st.eliminated_div_checks - st.eliminated_div_checks);

                let mut new_breaks = Vec::new();
                new_breaks.extend(then_st.break_states.iter().skip(pre_breaks).cloned());
                new_breaks.extend(else_st.break_states.iter().skip(pre_breaks).cloned());

                if then_ret && else_ret {
                    st.break_states.extend(new_breaks);
                    return true;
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
                    return false;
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
                    return false;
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
                                        None,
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
                    for v in then_st.ro_enum_vars.iter().chain(else_st.ro_enum_vars.iter()) {
                        if st.var_types.contains_key(v) {
                            st.ro_enum_vars.insert(v.clone());
                        }
                    }
                    st.view_fields.extend(then_st.view_fields.iter().cloned());
                    st.view_fields.extend(else_st.view_fields.iter().cloned());

                    // Mythos #2: Intersect buf_caps and union freed_bufs / derived freed_slices!
                    Self::merge_branch_memory_state(st, &[&then_st, &else_st]);

                    let mut modified = BTreeSet::new();
                    for (k, v) in &then_st.ssa_map {
                        if st.ssa_map.get(k) != Some(v) && (st.var_types.contains_key(k) || k.contains('.')) {
                            modified.insert(k.clone());
                        }
                    }
                    for (k, v) in &else_st.ssa_map {
                        if st.ssa_map.get(k) != Some(v) && (st.var_types.contains_key(k) || k.contains('.')) {
                            modified.insert(k.clone());
                        }
                    }
                    st.ssa_counter = then_st.ssa_counter.max(else_st.ssa_counter);
                    let pre_path_len = st.path_conds.len();
                    let then_new = then_st.path_conds.len().saturating_sub(pre_path_len);
                    let else_new = else_st.path_conds.len().saturating_sub(pre_path_len);
                    let or_count = st.path_conds.iter().filter(|f| matches!(f, Formula::Or(_))).count();

                    let mut merged_pairs: Vec<(String, String, String)> = Vec::with_capacity(modified.len());
                    for var in modified.clone() {
                        let t_ssa = then_st.current_ssa(&var);
                        let e_ssa = else_st.current_ssa(&var);
                        let merged = st.fresh(&var);
                        st.bind_ssa(var.clone(), merged.clone());
                        merge_buf_cap(st, &[&then_st, &else_st], &var);
                        self.assume_range_for_ssa_key(st, &var, &merged);
                        merged_pairs.push((merged, t_ssa, e_ssa));
                    }
                    if !merged_pairs.is_empty() && or_count < 8 && then_new <= 64 && else_new <= 64 {
                        let mut then_branch = Vec::new();
                        for (merged, t_ssa, _) in &merged_pairs {
                            then_branch.push(Formula::eq(LinExpr::var(merged), LinExpr::var(t_ssa)));
                        }
                        if let Some(ref cf) = cond_form {
                            then_branch.push(cf.clone());
                        }
                        let keep_inner_or = or_count < 4;
                        then_branch.extend(
                            then_st.path_conds.iter().skip(pre_path_len)
                                .filter(|f| keep_inner_or || !matches!(f, Formula::Or(_)))
                                .cloned()
                        );
                        let mut else_branch = Vec::new();
                        for (merged, _, e_ssa) in &merged_pairs {
                            else_branch.push(Formula::eq(LinExpr::var(merged), LinExpr::var(e_ssa)));
                        }
                        if let Some(ref ef) = else_form {
                            else_branch.push(ef.clone());
                        }
                        else_branch.extend(
                            else_st.path_conds.iter().skip(pre_path_len)
                                .filter(|f| keep_inner_or || !matches!(f, Formula::Or(_)))
                                .cloned()
                        );
                        st.path_conds.push(Formula::Or(vec![
                            Formula::And(then_branch),
                            Formula::And(else_branch),
                        ]));
                    }
                    for var in &modified {
                        self.assume_invariants_along(st, var);
                    }
                    for (k, val) in then_st.linear_state {
                        if st.linear_state.contains_key(&k) {
                            st.linear_state.insert(k, val);
                        }
                    }
                    st.break_states.extend(new_breaks);
                    false
                }
            }
            StmtKind::Match { scrutinee, arms } => {
                let scr_info = self.verify_expr_info(f, scrutinee, st);
                let match_ty = scr_info.ty.clone();
                let scr_lin = scr_info.lin.clone();
                let scr_is_view = scr_info.is_view;
                let scr_buf_origins = scr_info.buf_origins;
                let scr_is_freed_slice = scr_info.is_freed_slice;
                let scr_is_linear_enum = matches!(&scr_info.ty, Some(Type::Enum(en)) if is_builtin_os_result_enum(en));
                if scr_is_linear_enum {
                    if let ExprKind::Var(vname) = &scrutinee.kind {
                        if let Some((rname, own, status)) = st.linear_state.get(vname).cloned() {
                            if own == Ownership::View {
                                self.emit_fn_diag(
                                    f,
                                    "E_VIEW_MOVE",
                                    &scrutinee.span,
                                    format!("cannot match-consume borrowed `view` linear result '{}'", vname),
                                    Some(format!("own {}", rname)),
                                    None,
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
                        ExprKind::EnumVariant { enum_name, type_args, .. } => {
                            (Some(enum_name.clone()), type_args.clone())
                        }
                        ExprKind::Call { callee, type_args, .. } => match self.resolve_call_sig(f, callee, type_args).map(|s| s.ret_ty.clone()) {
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
                let mut has_wildcard = false;
                let mut neg_pats: Vec<Formula> = Vec::new();
                let mut surviving_arms: Vec<VerifyState> = Vec::new();
                let mut new_breaks = Vec::new();

                for arm in arms {
                    let mut arm_st = st.clone();
                    arm_st.path_conds.extend(neg_pats.clone());
                    if let Some(ref pat) = arm.pattern {
                        self.check_pattern(f, match_ty.as_ref(), pat);
                        if let ExprKind::EnumVariant { enum_name, variant, .. } = &pat.kind {
                            if let Some(vdecl) = self.enums.get(enum_name).and_then(|m| m.get(variant)).cloned() {
                                if scr_enum_name.as_deref() == Some(enum_name.as_str()) {
                                    covered_variants.insert(variant.clone());
                                }
                                if let Some(ref bname) = arm.binding {
                                    if let Some(ref raw_pty) = vdecl.payload {
                                        let sub_pty = self.subst_enum_payload(&f.crate_name, enum_name, &scr_enum_args, raw_pty);
                                        let pty = self.resolve_type(&sub_pty, &f.name, &f.crate_name, &pat.span);
                                        self.bind_match_payload(
                                            &mut arm_st,
                                            bname,
                                            &pty,
                                            scr_is_view,
                                            &scr_buf_origins,
                                            scr_is_freed_slice,
                                            scr_info.is_stack_slice,
                                        scr_info.lin.as_ref(),
                                    );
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
                                            None,
                                            format!(
                                                "remove payload binding `({})` from pattern `{}::{}`",
                                                bname, enum_name, variant
                                            ),
                                        );
                                    }
                                } else if let Some(ref raw_pty) = vdecl.payload {
                                    let sub_pty = self.subst_enum_payload(&f.crate_name, enum_name, &scr_enum_args, raw_pty);
                                    let pty = self.resolve_type(&sub_pty, &f.name, &f.crate_name, &pat.span);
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
                                            None,
                                            format!("bind `{}::{}(h)` and close/consume `h`", enum_name, variant),
                                        );
                                    }
                                }
                            } else {
                                self.emit_fn_diag(
                                    f,
                                    "E_UNKNOWN_VARIANT",
                                    &pat.span,
                                    format!("unknown enum variant `{}::{}` in match pattern", enum_name, variant),
                                    None,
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
                                        arm_st.path_conds.push(yes);
                                        neg_pats.push(no);
                                    } else {
                                        arm_st.path_conds.push(no);
                                        neg_pats.push(yes);
                                    }
                                }
                            }
                        } else if let (Some(ref sl), Some(pl)) = (&scr_lin, self.expr_to_lin(pat, st, &HashMap::new())) {
                            let eq_f = Formula::eq(sl.clone(), pl);
                            arm_st.path_conds.push(eq_f.clone());
                            neg_pats.push(Formula::not(eq_f));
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
                                None,
                                "match `Ok(h)` explicitly before `_` and close `h`".to_string(),
                            );
                        }
                    }
                    let arm_ret = self.verify_block(f, &arm.body, &mut arm_st, fn_ret_ty);
                    st.proven_obligations += arm_st.proven_obligations - st.proven_obligations;
                    st.eliminated_bounds_checks += arm_st.eliminated_bounds_checks - st.eliminated_bounds_checks;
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
                                    None,
                                    format!("add arms for {} or a wildcard `_ => ...` arm", missing.join(", ")),
                                );
                            }
                        }
                    }
                } else if match_ty == Some(Type::Bool) && seen_true && seen_false {
                    is_exhaustive = true;
                }

                if !is_exhaustive {
                    let mut fallthrough = st.clone();
                    fallthrough.path_conds.extend(neg_pats);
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
                                        None,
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
                            if st.ssa_map.get(k) != Some(v) && st.var_types.contains_key(root) {
                                modified.insert(k.clone());
                            }
                        }
                    }
                    let mut merged_pairs: Vec<(String, String)> = Vec::with_capacity(modified.len());
                    for var in modified {
                        let merged = st.fresh(&var);
                        st.bind_ssa(var.clone(), merged.clone());
                        merge_buf_cap(st, &surviving_arms.iter().collect::<Vec<_>>(), &var);
                        self.assume_range_for_ssa_key(st, &var, &merged);
                        merged_pairs.push((var, merged));
                    }
                    if surviving_arms.len() <= 8 && !merged_pairs.is_empty() {
                        let mut disj = Vec::new();
                        for arm_st in &surviving_arms {
                            let mut branch = Vec::new();
                            for (var, merged) in &merged_pairs {
                                let a_ssa = arm_st.current_ssa(var);
                                branch.push(Formula::eq(
                                    LinExpr::var(merged),
                                    LinExpr::var(&a_ssa),
                                ));
                            }
                            branch.extend(arm_st.path_conds.iter().skip(pre_path_len).cloned());
                            disj.push(Formula::And(branch));
                        }
                        if !disj.is_empty() {
                            st.path_conds.push(Formula::Or(disj));
                        }
                    }
                    for (var, _) in &merged_pairs {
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
            StmtKind::While {
                cond,
                invariants,
                decreases,
                body,
            } => {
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
                                    Box::new(Expr { kind: ExprKind::Int(0), span: sp }),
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
                    match self.expr_to_formula(inv, st, &HashMap::new()) {
                        Some(inv_form) => {
                            self.check_obligation(
                                f,
                                st,
                                &inv_form,
                                "E_LOOP_INV_ENTRY",
                                &format!("loop invariant `{}` does not hold on entry", inv.to_source()),
                                Some(inv.to_source()),
                                &stmt.span,
                                "initialize loop variables before `while` to satisfy `inv`",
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
                        None,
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
                self.collect_freed_bufs_deep(f, body, &mut freed_in_loop);
                let body_can_repeat = !stmts_always_exit_loop(body);

                let pre_linear = st.linear_state.clone();
                let pre_linear_keys: HashSet<String> = pre_linear.keys().cloned().collect();
                let pre_loop_roots: HashSet<String> = st.var_types.keys().cloned().collect();

                let mut body_st = st.clone();
                body_st.break_states.clear();
                body_st.active_loop_invs.push((invariants.to_vec(), pre_loop_roots.clone()));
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
                    self.prescan_while_body_taint(f, body, st, &freed_in_loop, &mut body_st);
                }

                for inv in invariants {
                    if let Some(inv_form) = self.expr_to_formula(inv, &body_st, &HashMap::new()) {
                        body_st.path_conds.push(inv_form);
                    }
                }
                if let Some((cond_form, _)) = self.eval_condition(f, cond, &mut body_st) {
                    body_st.path_conds.push(cond_form);
                }

                let dec_before = decreases.as_ref().and_then(|d| {
                    let e = self.expr_to_lin(d, &body_st, &HashMap::new());
                    if let Some(ref le) = e {
                        let non_neg = Formula::ge(le.clone(), LinExpr::constant(0));
                        self.check_obligation(
                            f,
                            &mut body_st,
                            &non_neg,
                            "E_LOOP_DEC_NEG",
                            &format!("termination measure `{}` may be negative inside loop", d.to_source()),
                            Some(format!("{} >= 0", d.to_source())),
                            &d.span,
                            "strengthen loop invariant `inv` to prove termination measure >= 0",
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
                        out.path_conds.push(leaves);
                        body_st.path_conds.push(stays);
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
                                    None,
                                    format!("do not consume/transition outer resource '{}' inside a loop, or create/consume it locally per iteration", k),
                                );
                            }
                        }
                    }

                    let loop_scope_st = body_st.scoped_for_contract(&pre_loop_roots);
                    for inv in invariants {
                        if let Some(inv_form) = self.expr_to_formula(inv, &loop_scope_st, &HashMap::new()) {
                            self.check_obligation(
                                f,
                                &mut body_st,
                                &inv_form,
                                "E_LOOP_INV_PRESERVE",
                                &format!("loop invariant `{}` not preserved by loop body", inv.to_source()),
                                Some(inv.to_source()),
                                &inv.span,
                                "adjust loop body updates or strengthen `inv`",
                            );
                        }
                    }

                    if let (Some(d_expr), Some(d_before)) = (decreases, dec_before) {
                        if let Some(d_after) = self.expr_to_lin(d_expr, &loop_scope_st, &HashMap::new()) {
                            let dec_goal = Formula::And(vec![
                                Formula::lt(d_after.clone(), d_before),
                                Formula::ge(d_after, LinExpr::constant(0)),
                            ]);
                            self.check_obligation(
                                f,
                                &mut body_st,
                                &dec_goal,
                                "E_LOOP_NO_PROGRESS",
                                &format!("termination measure `{}` does not strictly decrease (risk of infinite loop)", d_expr.to_source()),
                                Some(format!("{0}' < {0} && {0}' >= 0", d_expr.to_source())),
                                &d_expr.span,
                                "ensure loop body makes strict progress toward exit condition",
                            );
                        }
                    }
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
                                        None,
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
                                    None,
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
                st.eliminated_bounds_checks += body_st.eliminated_bounds_checks - st.eliminated_bounds_checks;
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
                    if let Some(inv_form) = self.expr_to_formula(inv, st, &HashMap::new()) {
                        st.path_conds.push(inv_form);
                    }
                }
                if !stmts_contain_break(body) {
                    if let Some(exited) = self.loop_exit_fact(f, cond, st) {
                        st.path_conds.push(exited);
                    }
                }
                false
            }
            StmtKind::Break => {
                if let Some((invs, pre_loop_roots)) = st.active_loop_invs.last().cloned() {
                    let loop_scope_st = st.scoped_for_contract(&pre_loop_roots);
                    for inv in &invs {
                        if let Some(inv_form) = self.expr_to_formula(inv, &loop_scope_st, &HashMap::new()) {
                            self.check_obligation(
                                f,
                                st,
                                &inv_form,
                                "E_LOOP_INV_BREAK",
                                &format!("loop invariant `{}` violated on `break` exit path", inv.to_source()),
                                Some(inv.to_source()),
                                &stmt.span,
                                "restore loop invariant before `break` or weaken `inv` to hold on break exits",
                            );
                        }
                    }
                }
                st.break_states.push(st.snapshot_break_state());
                true
            }
            StmtKind::Transition { var, new_state } => {
                if let Some((rname, own, status)) = st.linear_state.get(var).cloned() {
                    if own == Ownership::View {
                        self.emit_fn_diag(
                            f,
                            "E_VIEW_MUTATE",
                            &stmt.span,
                            format!("cannot transition read-only `view` resource '{}'", var),
                            Some(format!("own {}", var)),
                            None,
                            format!("change parameter '{}' from `view` to `own`", var),
                        );
                    } else if let ResourceStatus::Consumed(line) = status {
                        self.emit_fn_diag(
                            f,
                            "E_USE_AFTER_CONSUME",
                            &stmt.span,
                            format!("use-after-consume: resource '{}' was already consumed at line {}", var, line),
                            Some(format!("{} live", var)),
                            None,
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
                        None,
                        "apply `transition` only to declared resource variables".to_string(),
                    );
                }
                false
            }
            StmtKind::Consume { var } => {
                if let Some((rname, own, status)) = st.linear_state.get(var).cloned() {
                    if is_builtin_os_resource(&rname) || is_builtin_os_result_enum(&rname) || rname == crate::thread::THREAD {
                        self.emit_fn_diag(
                            f,
                            "E_HANDLE_RAW_CONSUME",
                            &stmt.span,
                            format!(
                                "cannot manually `consume` OS handle `{}` of type `{}`",
                                var, rname
                            ),
                            Some(format!("{} closed via OS close intrinsic", var)),
                            None,
                            "close OS handles with `fs.close(...)` or `net.close(...)` (or `match` a Result enum)".to_string(),
                        );
                    } else if own == Ownership::View {
                        self.emit_fn_diag(
                            f,
                            "E_VIEW_CONSUME",
                            &stmt.span,
                            format!("cannot consume read-only `view` resource '{}'", var),
                            Some(format!("own {}", var)),
                            None,
                            format!("require `own {}` to consume it", var),
                        );
                    } else if let ResourceStatus::Consumed(line) = status {
                        self.emit_fn_diag(
                            f,
                            "E_DOUBLE_CONSUME",
                            &stmt.span,
                            format!("double-free/double-consume: resource '{}' already consumed at line {}", var, line),
                            Some(format!("{} consumed exactly once", var)),
                            None,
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
                        None,
                        "apply `consume` only to linear resources".to_string(),
                    );
                }
                false
            }
            StmtKind::Return(expr) => {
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
                        None,
                        "return a fixed array by value, write into a caller-provided slice, or use heap allocation".to_string(),
                    );
                }

                let returned_var = if let ExprKind::Var(v) = &expr.kind {
                    if let Type::Resource { name: exp_r, state: exp_s } = fn_ret_ty {
                        if let Some((rname, own, status)) = st.linear_state.get(v).cloned() {
                            if own == Ownership::View {
                                self.emit_fn_diag(
                                    f,
                                    "E_RETURN_VIEW",
                                    &stmt.span,
                                    format!("cannot transfer ownership of `view` resource '{}'", v),
                                    Some(format!("own {}@{}", exp_r, exp_s)),
                                    None,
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
                                            None,
                                            format!("add `transition {} -> {}` before returning", v, exp_s),
                                        );
                                    }
                                }
                                ResourceStatus::Consumed(line) => {
                                    self.emit_fn_diag(
                                        f,
                                        "E_USE_AFTER_CONSUME",
                                        &stmt.span,
                                        format!("cannot return resource '{}' already consumed at line {}", v, line),
                                        Some(format!("{} live", v)),
                                        None,
                                        format!("do not consume '{}' before returning it", v),
                                    );
                                }
                            }
                        }
                        Some(v.as_str())
                    } else if matches!(fn_ret_ty, Type::Enum(en) if is_builtin_os_result_enum(en)) {
                        if let Some((rname, own, status)) = st.linear_state.get(v).cloned() {
                            if own == Ownership::View {
                                self.emit_fn_diag(
                                    f,
                                    "E_RETURN_VIEW",
                                    &stmt.span,
                                    format!("cannot transfer ownership of `view` linear result '{}'", v),
                                    Some(format!("own {}", rname)),
                                    None,
                                    format!("change '{}' to `own`", v),
                                );
                            }
                            if let ResourceStatus::Consumed(line) = status {
                                self.emit_fn_diag(
                                    f,
                                    "E_USE_AFTER_CONSUME",
                                    &stmt.span,
                                    format!("cannot return linear result '{}' already consumed at line {}", v, line),
                                    Some(format!("{} live", v)),
                                    None,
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

                self.check_postconditions(f, st, fn_ret_ty, &ret_info, expr, &stmt.span);
                true
            }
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
                            Some(format!("linear value `{}` consumed or matched", ty.display())),
                            None,
                            "bind with `let` or `match` the Result enum and close the handle".to_string(),
                        );
                    }
                }
                false
            }
        }
    }

    pub(crate) fn subst_enum_payload(&self, crate_name: &str, enum_name: &str, type_args: &[Type], raw_pty: &Type) -> Type {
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

    pub(crate) fn havoc_assigned_set(&self, st: &mut VerifyState, assigned: &BTreeSet<String>) {
        for v in assigned {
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

    pub(crate) fn check_no_leaks(&mut self, f: &FnDecl, st: &VerifyState, returned_var: Option<&str>, span: &Span) {
        let mut leaked: Vec<(String, String, String)> = Vec::new();
        for (var, (rname, own, status)) in &st.linear_state {
            if Some(var.as_str()) == returned_var {
                continue;
            }
            if *own == Ownership::Own {
                if let ResourceStatus::Live(cur_s) = status {
                    leaked.push((var.clone(), rname.clone(), cur_s.clone()));
                }
            }
        }
        leaked.sort();
        for (var, rname, cur_s) in leaked {
            self.emit_fn_diag(
                f,
                "E_RESOURCE_LEAK",
                span,
                format!("linear resource leak: `{}: {}@{}` was never consumed or returned", var, rname, cur_s),
                Some(format!("linear resource {} consumed exactly once", var)),
                None,
                format!("call a closing/consuming function on `{}` or `consume {}` before returning", var, var),
            );
        }
    }

    pub(crate) fn check_scoped_leaks(
        &mut self,
        f: &FnDecl,
        st: &VerifyState,
        outer_keys: &HashSet<String>,
        span: &Span,
    ) {
        let mut leaked: Vec<(String, String, String)> = Vec::new();
        for (var, (rname, own, status)) in &st.linear_state {
            if outer_keys.contains(var) {
                continue;
            }
            if *own == Ownership::Own {
                if let ResourceStatus::Live(cur_s) = status {
                    leaked.push((var.clone(), rname.clone(), cur_s.clone()));
                }
            }
        }
        leaked.sort();
        for (var, rname, cur_s) in leaked {
            self.emit_fn_diag(
                f,
                "E_RESOURCE_LEAK",
                span,
                format!("scoped linear resource leak: `{}: {}@{}` went out of scope unconsumed", var, rname, cur_s),
                Some(format!("linear resource {} consumed before scope exit", var)),
                None,
                format!("consume `{}` before leaving this block/branch/loop", var),
            );
        }
    }

    fn report_generic(&mut self, f: &FnDecl) -> bool {
        if self.can_verify_generic_modular(f) {
            return false;
        }
        let generic = Program {
            functions: vec![f.clone()],
            ..Program::default()
        }
        .has_generics();
        if generic {
            self.emit_fn_diag(
                f,
                "E_TYPE_MISMATCH",
                &f.span,
                format!("`{}` still has generic types; monomorphise before verification", f.name),
                None,
                None,
                "run `monomorphize_program` and verify the instantiated program".to_string(),
            );
        }
        generic
    }

    /// What holds after `cond` evaluated to false. A condition with calls is evaluated once more
    /// on the exit state so their postconditions apply; its checks were already made in the body.
    fn loop_exit_fact(&mut self, f: &FnDecl, cond: &Expr, st: &mut VerifyState) -> Option<Formula> {
        if !has_call(cond) {
            return self.bool_meaning_of(cond, st, &HashMap::new()).map(|(_, no)| no);
        }
        let reported = self.diagnostics.len();
        let linear = st.linear_state.clone();
        let counters = (st.proven_obligations, st.eliminated_bounds_checks, st.eliminated_div_checks);
        let meaning = self.eval_condition(f, cond, st);
        self.diagnostics.truncate(reported);
        st.linear_state = linear;
        (st.proven_obligations, st.eliminated_bounds_checks, st.eliminated_div_checks) = counters;
        meaning.map(|(_, no)| no)
    }

    fn report_ownership(&mut self, f: &FnDecl) {
        let key = fn_canonical_key(f);
        let Some(report) = self.items.own.get(&key) else { return };
        let diags: Vec<_> = report
            .diags
            .iter()
            .map(|d| (d.code, d.span, d.message.clone(), d.hint))
            .collect();
        let drops = report.drops.clone();
        for (code, span, message, hint) in diags {
            self.emit_fn_diag(f, code, &span, message, None, None, hint.to_string());
        }
        let mut seen = BTreeSet::new();
        for (type_key, span) in drops {
            if !seen.insert(type_key.clone()) {
                continue;
            }
            if self.items.generics.is_type_argument(&key, &type_key) {
                continue;
            }
            let effects = self
                .items
                .units
                .iter()
                .find(|u| u.key == type_key)
                .and_then(|u| self.required_from(f, &fn_canonical_key(&u.function)))
                .unwrap_or_default();
            let label = format!("drop of `{}`", type_key);
            for effect in effects {
                self.require_effect(f, &effect, &label, &span);
                self.check_crate_cap_budget(f, &effect, Some(&label), &span);
            }
        }
        let through_drop = !f.effects.iter().any(|e| e == "diverge")
            && self.items.units.iter().any(|u| {
                let node = fn_canonical_key(&u.function);
                node != key
                    && self.call_graph.in_same_recursive_scc(&key, &node)
                    && !u.function.effects.iter().any(|e| e == "diverge")
            });
        if through_drop {
            self.emit_fn_diag(
                f,
                "E_RECURSION_NON_TOTAL",
                &f.span,
                format!("`{}` recurses through an implicit drop, which has no termination measure", f.name),
                None,
                None,
                "move the value out of the cycle or declare `eff { diverge }`".to_string(),
            );
        }
    }

    fn report_seal_purity(&mut self, f: &FnDecl) {
        if !f.is_pub {
            return;
        }
        let owner = self.owning_crate_for(f).to_string();
        let Some(sealed) = self.cap_policy.sealed.get(&owner) else { return };
        let key = fn_canonical_key(f);
        let sources = self.fn_effects.get(&key);
        let hidden = f
            .effects
            .iter()
            .chain(
                sources
                    .into_iter()
                    .flatten()
                    .filter(|(s, _)| s.origin == owner && !self.items.generics.inherited(&key, s))
                    .map(|(s, _)| &s.effect),
            )
            .find(|e| sealed.contains(*e))
            .cloned();
        // Dependents see only the signature of a non-generic item, so foreign effects under a
        // sealed name would be hidden along with the crate's own.
        let foreign = if f.mono_origin.is_some() || self.items.generics.instances.contains_key(&key) {
            None
        } else {
            sources
                .into_iter()
                .flatten()
                .map(|(s, _)| s)
                .find(|s| s.origin != owner && sealed.contains(&s.effect))
                .cloned()
        };
        let pure = hidden.is_some() && f.effects.iter().all(|e| sealed.contains(e));
        if let Some(source) = foreign {
            self.emit_fn_diag(
                f,
                "E_SEAL_FOREIGN",
                &f.span,
                format!(
                    "`{}` reaches effect `{}` of crate `{}`, which the seal of crate `{}` must not hide",
                    f.name, source.effect, source.origin, owner
                ),
                Some("a seal hides only the sealing crate's own effects".to_string()),
                None,
                format!("remove the use of `{}` from `{}`, make it generic over the type, or stop sealing `{}`", source.origin, f.name, source.effect),
            );
        }
        if let (true, Some(hidden)) = (pure, hidden) {
            self.emit_fn_diag(
                f,
                "E_SEAL_PURE",
                &f.span,
                format!("`{}` has the sealed effect `{}` but declares no visible effect, so callers would see it as pure", f.name, hidden),
                Some("a sealed public function declares a non-sealed effect".to_string()),
                None,
                format!("declare a non-sealed effect such as `mem` on `{}`, or make it private", f.name),
            );
        }
    }

    fn report_borrows(&mut self, f: &FnDecl) {
        let report = borrow::analyze(&self.types, &self.fn_frees_params, f);
        self.untracked = report.untracked;
        for (span, message) in report.diags {
            self.emit_fn_diag(
                f,
                "E_USE_AFTER_FREE",
                &span,
                message,
                Some("backing buffer live".to_string()),
                None,
                "keep the buffer alive for as long as any slice of it is used".to_string(),
            );
        }
    }

    fn seed_drop_fields(&mut self, f: &FnDecl, st: &mut VerifyState) {
        let key = fn_canonical_key(f);
        let Some(unit) = self.items.units.iter().find(|u| fn_canonical_key(&u.function) == key) else {
            return;
        };
        let Some(self_name) = unit.function.params.first().map(|p| p.name.clone()) else {
            return;
        };
        for (field, ty) in unit.linear_fields.clone() {
            let name = format!("{}.{}", self_name, field);
            st.var_types.insert(name.clone(), ty.clone());
            st.var_ownership.insert(name.clone(), Ownership::Own);
            st.bind_ssa(name.clone(), name.clone());
            let entry = match &ty {
                Type::Resource { name: r, state } => (r.clone(), ResourceStatus::Live(state.clone())),
                Type::Enum(e) => {
                    self.assume_enum_range(st, &name, e);
                    (e.clone(), ResourceStatus::Live("Pending".to_string()))
                }
                _ => continue,
            };
            st.linear_state.insert(name, (entry.0, Ownership::Own, entry.1));
        }
    }

    pub(crate) fn check_postconditions(
        &mut self,
        f: &FnDecl,
        st: &mut VerifyState,
        fn_ret_ty: &Type,
        ret_info: &ExprInfo,
        expr: &Expr,
        span: &Span,
    ) {
                let mut subst = HashMap::new();
                if fn_ret_ty.is_float() {
                    if let Some(key) = self.float_term(expr, st, &HashMap::new()) {
                        st.float_ssas.insert(key.clone());
                        subst.insert("ret".to_string(), LinExpr::var(&key));
                        subst.insert("v".to_string(), LinExpr::var(key));
                    }
                } else if let Some(ref ret_e) = ret_info.lin {
                    subst.insert("ret".to_string(), ret_e.clone());
                    subst.insert("v".to_string(), ret_e.clone());
                }
                if let Some(ref rlen) = ret_info.slice_len {
                    subst.insert("ret.len".to_string(), rlen.clone());
                    subst.insert("v.len".to_string(), rlen.clone());
                }
                if let Some(path) = field_path(expr) {
                    match self.resolve_ssa_key_type(st, &path) {
                        Some(Type::Struct(sname)) => {
                            self.bind_struct_arg_subst(st, &path, "ret", &sname, &mut subst, 0);
                            self.bind_struct_arg_subst(st, &path, "v", &sname, &mut subst, 0);
                        }
                        Some(Type::Generic { name: sname, args }) if self.structs.contains_key(&sname) => {
                            self.bind_struct_arg_subst_generic(st, &path, "ret", &sname, &args, &mut subst, 0);
                            self.bind_struct_arg_subst_generic(st, &path, "v", &sname, &args, &mut subst, 0);
                        }
                        _ => {}
                    }
                } else if let ExprKind::StructLit { name, fields, type_args } = &expr.kind {
                    if ret_info.struct_field_ssas.is_empty() {
                        let targs = if !type_args.is_empty() {
                            type_args.as_slice()
                        } else if let Type::Generic { args, .. } = fn_ret_ty {
                            args.as_slice()
                        } else {
                            &[]
                        };
                        self.bind_struct_lit_subst_generic(st, "ret", name, targs, fields, &mut subst, 0);
                        self.bind_struct_lit_subst_generic(st, "v", name, targs, fields, &mut subst, 0);
                    } else {
                        for (rel_key, fssa) in &ret_info.struct_field_ssas {
                            subst.insert(format!("ret.{}", rel_key), LinExpr::var(fssa));
                            subst.insert(format!("v.{}", rel_key), LinExpr::var(fssa));
                        }
                    }
                } else if !ret_info.struct_field_ssas.is_empty() {
                    for (rel_key, fssa) in &ret_info.struct_field_ssas {
                        subst.insert(format!("ret.{}", rel_key), LinExpr::var(fssa));
                        subst.insert(format!("v.{}", rel_key), LinExpr::var(fssa));
                    }
                }

                let has_verifiable_ret = !subst.is_empty() || *fn_ret_ty == Type::Unit;
                for p in &f.params {
                    if p.ownership != Ownership::Inout
                        && !matches!(p.ty, Type::Struct(_) | Type::Generic { .. } | Type::TypeParam(_))
                    {
                        let len_key = format!("{}.len", p.name);
                        subst.entry(p.name.clone()).or_insert_with(|| LinExpr::var(&p.name));
                        if matches!(p.ty, Type::Slice(_)) {
                            subst.entry(len_key.clone()).or_insert_with(|| LinExpr::var(len_key));
                        }
                    }
                }
                if has_verifiable_ret {
                    let mut post_roots: HashSet<String> =
                        f.params.iter().map(|p| p.name.clone()).collect();
                    post_roots.insert("ret".to_string());
                    post_roots.insert("v".to_string());
                    let mut post_st = st.scoped_for_contract(&post_roots);
                    post_st.var_types.insert("ret".to_string(), fn_ret_ty.clone());

                    if let Some(ref_expr) = &f.ret_refinement {
                        match self.expr_to_formula(ref_expr, &post_st, &subst) {
                            Some(goal) => {
                                self.check_obligation(
                                    f,
                                    st,
                                    &goal,
                                    "E_POSTCOND_FAIL",
                                    &format!("return refinement `{}` violated", ref_expr.to_source()),
                                    Some(ref_expr.to_source()),
                                    span,
                                    "ensure returned expression satisfies return type refinement or strengthen `req`",
                                );
                            }
                            None => self.push_undecidable(f, ref_expr),
                        }
                    }

                    st.var_types.insert("ret".to_string(), fn_ret_ty.clone());
                    let has_v_param = f.params.iter().any(|p| p.name == "v");
                    let entry_subst: HashMap<String, LinExpr> = self
                        .entry_ssa
                        .iter()
                        .map(|(k, v)| (k.clone(), LinExpr::var(v)))
                        .collect();
                    for ens in &f.ensures {
                        let mut old_paths = Vec::new();
                        let rewritten = rewrite_old(ens, &mut old_paths);
                        let mut ens_subst = subst.clone();
                        if has_v_param {
                            ens_subst.remove("v");
                            ens_subst.remove("v.len");
                            ens_subst.retain(|k, _| !k.starts_with("v."));
                            if let Some(vp) = f.params.iter().find(|p| p.name == "v") {
                                if vp.ownership != Ownership::Inout
                                    && !matches!(vp.ty, Type::Struct(_) | Type::Generic { .. } | Type::TypeParam(_))
                                {
                                    ens_subst.insert("v".to_string(), LinExpr::var("v"));
                                    if matches!(vp.ty, Type::Slice(_)) {
                                        ens_subst.insert("v.len".to_string(), LinExpr::var("v.len"));
                                    }
                                }
                            }
                        }
                        for path in &old_paths {
                            let val = if let Some((_, expanded)) =
                                self.resolve_model_path(&post_st, Some(&fn_ret_ty), path, *span)
                            {
                                self.expr_to_lin(&expanded, &post_st, &entry_subst)
                                    .unwrap_or_else(|| LinExpr::var(self.entry_ssa.get(path).unwrap_or(path)))
                            } else {
                                LinExpr::var(self.entry_ssa.get(path).unwrap_or(path))
                            };
                            bind_old(&mut ens_subst, path, val);
                        }
                        match self.expr_to_formula(&rewritten, &post_st, &ens_subst) {
                            Some(goal) => {
                                self.check_obligation(
                                    f,
                                    st,
                                    &goal,
                                    "E_POSTCOND_FAIL",
                                    &format!("postcondition `ens {}` violated", ens.to_source()),
                                    Some(format!("ens {}", ens.to_source())),
                                    span,
                                    "fix implementation logic or add missing precondition `req`",
                                );
                            }
                            None => self.push_undecidable(f, ens),
                        }
                    }
                } else if !f.ensures.is_empty() || f.ret_refinement.is_some() {
                    self.emit_fn_diag(
                        f,
                        "E_POSTCOND_UNPROVEN",
                        span,
                        "return value is non-linear/opaque and cannot prove declared postconditions".to_string(),
                        f.ensures.first().map(|e| e.to_source()),
                        None,
                        "return a verifiable expression or bind intermediate variable with contract".to_string(),
                    );
                }
    }
}

/// A variable reassigned or bound in every surviving branch keeps a capacity they all agree on.
fn merge_buf_cap(st: &mut VerifyState, branches: &[&VerifyState], var: &str) {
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

pub(crate) fn has_call(e: &Expr) -> bool {
    matches!(e.kind, ExprKind::Call { .. }) || crate::own::children(e).into_iter().any(has_call)
}

fn stmts_always_exit_loop(stmts: &[Stmt]) -> bool {
    for s in stmts {
        match &s.kind {
            StmtKind::Return(_) | StmtKind::Break => return true,
            StmtKind::If { then_body, else_body, .. } => {
                if !else_body.is_empty()
                    && stmts_always_exit_loop(then_body)
                    && stmts_always_exit_loop(else_body)
                {
                    return true;
                }
            }
            StmtKind::Match { arms, .. } => {
                if !arms.is_empty() && arms.iter().all(|a| stmts_always_exit_loop(&a.body)) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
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
