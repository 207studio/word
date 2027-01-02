use crate::borrow;
use crate::quantified::SliceLoan;
use crate::smt_bridge::Obligation;
use crate::state::{ConstVal, ResourceStatus, VerifyState};
use crate::stmt_branch::{arm_guards, joined_value, merge_buf_cap};
use crate::struct_ssa::Scrutinee;
use crate::struct_ssa::StructTy;
use crate::summary::{field_path, place_root_var};
use crate::UnitCx;
use std::collections::{BTreeSet, HashMap, HashSet};
use word_ast::ast::*;
use word_hir::HirTy;
use word_smt::{Formula, LinExpr};

struct LetMatchCoverage<'a> {
    scr_enum_name: Option<&'a str>,
    match_ty: Option<&'a Type>,
    covered_variants: &'a HashSet<String>,
    has_wildcard: bool,
    seen_true: bool,
    seen_false: bool,
}

struct LetMatchJoin<'a> {
    name: &'a String,
    ownership: Ownership,
    final_ty: Type,
    surviving_arms: Vec<VerifyState>,
    scoped_exempt: HashSet<String>,
    pre_path_len: usize,
    narrowed: bool,
}

impl<'a> UnitCx<'_, 'a> {
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn bind_let_value(
        &mut self,
        f: &FnDecl,
        name: &str,
        ownership: Ownership,
        resolved_ty: &Type,
        typed: Option<&HirTy>,
        (refinement, range): (Option<&Expr>, Option<&crate::ranges::FrozenRange>),
        value: &Expr,
        span: &Span,
        st: &mut VerifyState,
    ) -> Type {
        if matches!(value.kind, ExprKind::Call { .. }) {
            self.snapshot_nullary_capture(st);
        }
        let mut val_info = self.verify_value(f, value, resolved_ty, st);
        let verified = range.filter(|range| {
            self.check_range_assignment(f, st, range, val_info.lin.as_ref(), span, Some(value))
        });

        if let ExprKind::Str(lit) = &value.kind {
            if *resolved_ty == Type::Infer
                || matches!(resolved_ty, Type::Slice(elem) if **elem == Type::U8)
            {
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
            self.type_mismatch(
                f,
                span,
                format!("`{}` has no value to bind to `{}`", value.to_source(), name),
            );
        }

        let eff_ty = match resolved_ty {
            Type::Infer if val_info.ty == Some(Type::U8) => Type::U8,
            Type::Infer => self
                .backend_type(&f.crate_name, val_info.ty.as_ref(), typed)
                .or_else(|| val_info.ty.clone())
                .unwrap_or(Type::I64),
            _ => resolved_ty.clone(),
        };

        // Narrowing check for `u8` locals & `[u8; N]` array initializers
        let literal_array = matches!(
            value.kind,
            ExprKind::ArrayLit(_) | ExprKind::ArrayRepeat(..) | ExprKind::ArrayRepeatConst(..)
        );
        if !literal_array || !matches!(eff_ty, Type::Array(..)) {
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
                            format!(
                                "use `[{}; {}]` to match declared length",
                                val_e.to_source(),
                                exp_n
                            ),
                        );
                    }
                }
                ExprKind::ArrayRepeatConst(_, cname) => {
                    if let Some(ConstVal::Int(n)) = self.const_value(&f.crate_name, cname) {
                        if n >= 0 && n != exp_n as i128 {
                            self.emit_fn_diag(
                                f,
                                "E_TYPE_MISMATCH",
                                span,
                                format!(
                                    "array repeat length `{}` ({}) does not match expected length {}",
                                    cname, n, exp_n
                                ),
                                None,
                                format!("match array repeat length with declared length {}", exp_n),
                            );
                        }
                    }
                }
                _ => {}
            }
        }

        let projected_borrow = matches!(&value.kind, ExprKind::FieldAccess(base, _)
            if matches!(&base.kind, ExprKind::Var(temp) if unpack_arity(temp).is_some() && st.var_ownership.get(temp) == Some(&Ownership::View)))
            && self.drop_info.is_move_only(&eff_ty);
        let ownership = if ownership == Ownership::Copy {
            self.projection_kind(f, value).unwrap_or(ownership)
        } else {
            ownership
        };
        let eff_own = if eff_ty.is_linear() && ownership == Ownership::Copy {
            Ownership::Own
        } else if projected_borrow || matches!(eff_ty, Type::Slice(_)) && val_info.is_view {
            Ownership::View
        } else {
            ownership
        };
        let loan = if eff_own == Ownership::Inout && place_root_var(value).is_some() {
            let loan = SliceLoan::capture(st, value);
            self.forget_loan_source(f, st, value);
            if eff_ty.is_integer() || eff_ty == Type::Bool {
                if let (Some((id, _)), ExprKind::Var(source)) = (self.facts.binding(), &value.kind)
                {
                    if name != source && st.var_types.get(source) == Some(&eff_ty) {
                        st.bind_ssa(format!("$scalar_loan:{}", id.0), source.clone());
                        st.bind_ssa(format!("$scalar_origin:{}", id.0), st.current_ssa(source));
                    }
                }
            }
            loan
        } else {
            None
        };
        let ssa = st.fresh(name);
        st.var_types.insert(name.to_string(), eff_ty.clone());
        st.var_ownership.insert(name.to_string(), eff_own);
        st.bind_ssa(name.to_string(), ssa.clone());

        if let Some(ref lin) = val_info.lin {
            self.bind_local_value(st, &ssa, lin, Some(&eff_ty));
        }
        self.declare_value(st, &eff_ty, &ssa, &val_info);
        let inherited = if eff_own == Ownership::Inout {
            if let ExprKind::FieldAccess(base, field) = &value.kind {
                match self.place_type(st, base) {
                    Some(Type::Struct(n) | Type::Generic { name: n, .. }) => {
                        self.field_range(&f.crate_name, &n, field)
                    }
                    _ => None,
                }
            } else {
                field_path(value).and_then(|p| st.persistent.get(&p).cloned())
            }
        } else {
            None
        };
        if inherited.is_some() && verified.is_some() {
            self.type_mismatch(f, span, "cannot replace a borrowed place's range".into());
        }
        if let Some(range) = inherited.as_ref().or(verified) {
            st.persistent.insert(name.to_string(), range.clone());
            st.path_conds.push(range.contains(&LinExpr::var(&ssa)));
        } else if !st.persistent.is_empty() {
            st.persistent.remove(name);
        }

        self.bind_cells(st, name, &eff_ty, value, &val_info);
        if let Some(loan) = loan {
            loan.bind(st, name);
        }
        let mut bound_len_ssa: Option<String> = None;
        if matches!(eff_ty, Type::Slice(_)) {
            let len_key = format!("{}.len", name);
            let len_ssa = st.fresh(&len_key);
            st.bind_ssa(len_key.clone(), len_ssa.clone());
            st.slice_len_keys.insert(len_key);
            st.assume_slice_len_range(&len_ssa);
            if let Some(ref slen) = val_info.slice_len {
                st.equate(&len_ssa, slen.clone());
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
        } else if matches!(
            eff_ty,
            Type::Enum(_) | Type::Array(_, _) | Type::NamedArray(_, _)
        ) || self.is_generic_enum(&eff_ty)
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
            crate::summary::collect_embedded_array_aliases(
                value,
                &st.array_slice_aliases,
                &mut embedded,
            );
            for r in embedded {
                if r != name {
                    st.record_array_slice_alias(&r, name);
                }
            }
        }

        st.buf_caps.remove(name);
        st.freed_bufs.remove(name);
        if let ExprKind::Call { callee, args, .. } = &value.kind {
            if let Some(cap) = &val_info.alloc_bytes {
                st.buf_caps.insert(name.to_string(), cap.clone());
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
                self.bind_struct_value_ssa_generic(
                    f,
                    st,
                    name,
                    StructTy { name: sname, args },
                    value,
                    &val_info,
                );
            }
            _ => self.bind_array_value(st, name, &eff_ty, &val_info),
        }

        for ref_expr in refinement
            .into_iter()
            .flat_map(word_verify_contracts::free_predicates)
        {
            self.check_contract_opaque_privacy_with_v(f, st, &f.ret_ty, Some(&eff_ty), ref_expr);
            let mut subst = HashMap::new();
            subst.insert("v".to_string(), LinExpr::var(&ssa));
            subst.insert(name.to_string(), LinExpr::var(&ssa));
            if let Some(ref lssa) = bound_len_ssa {
                subst.insert("v.len".to_string(), LinExpr::var(lssa));
                subst.insert(format!("{}.len", name), LinExpr::var(lssa));
            }
            match self.contract_formula(ref_expr, st, &subst) {
                Some(goal) => {
                    self.check_obligation(
                        f,
                        st,
                        &goal,
                        Obligation {
                            code: "E_REFINEMENT_FAIL",
                            msg: &format!(
                                "refinement `{}` for `{}` not proven",
                                ref_expr.to_source(),
                                name
                            ),
                            violated: Some(ref_expr.to_source()),
                            span,
                            hint: &format!(
                                "strengthen preconditions or guard value assigned to `{}`",
                                name
                            ),
                        },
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
                        if sown != Ownership::Own && eff_own == Ownership::Own {
                            self.emit_fn_diag(
                                f,
                                "E_VIEW_MOVE",
                                span,
                                format!(
                                    "cannot move borrowed linear result '{}' into `own` binding '{}'",
                                    src_r, name
                                ),
                                Some(format!("own {}", name)),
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
                        Some(format!(
                            "linear resource {} consumed before shadowing",
                            name
                        )),
                        format!("consume `{}` before rebinding `{}`", name, name),
                    );
                }
                st.linear_state.insert(
                    name.to_string(),
                    (
                        ename.clone(),
                        eff_own,
                        ResourceStatus::Live("Pending".to_string()),
                    ),
                );
            }
        }
        if let Type::Resource { name: rname, state } = &eff_ty {
            let actual_state = match &value.kind {
                ExprKind::NewResource {
                    name: nr,
                    state: ns,
                } => {
                    if nr != rname || ns != state {
                        self.emit_fn_diag(
                            f,
                            "E_STATE_MISMATCH",
                            span,
                            format!("expected {}@{}, got {}@{}", rname, state, nr, ns),
                            Some(format!("{}@{}", rname, state)),
                            format!("construct `new {}@{}` or update annotation", rname, state),
                        );
                    }
                    ns.clone()
                }
                ExprKind::Call { .. } => {
                    if let Some(sig) = self.signature_at(f, value, self.facts.expr) {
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
                        if sown != Ownership::Own && eff_own == Ownership::Own {
                            self.emit_fn_diag(
                                f,
                                "E_VIEW_MOVE",
                                span,
                                format!(
                                    "cannot move borrowed resource '{}' into `own` binding '{}'",
                                    src_r, name
                                ),
                                Some(format!("own {}", name)),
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
                    Some(format!(
                        "linear resource {} consumed before shadowing",
                        name
                    )),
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
                    Some(format!(
                        "linear resource {} consumed before shadowing",
                        name
                    )),
                    format!("consume `{}` before rebinding `{}`", name, name),
                );
                st.linear_state.remove(name);
            }
        }

        if eff_own == Ownership::Inout && eff_ty.is_integer() {
            if let Some((root, value)) = self.scalar_loan_output(f, st, name) {
                st.bind_value(&root, &LinExpr::constant(value));
            }
        }
        eff_ty
    }

    fn scalar_loan_output(
        &self,
        f: &FnDecl,
        st: &VerifyState,
        name: &str,
    ) -> Option<(String, i128)> {
        use word_hir::{HirCallTarget, HirExprKind, HirStmtKind, HirVarRef};
        let (at, parent) = self.facts.path.ordinals().split_last()?;
        let path = parent
            .iter()
            .fold(word_own::HirPath::default(), |p, &i| p.child(i as usize))
            .child(*at as usize + 1);
        let HirStmtKind::Expr(call) = self.facts.stmt(&path)? else {
            return None;
        };
        let HirExprKind::Call {
            target: HirCallTarget::Direct(def, _),
            args,
        } = &call.kind
        else {
            return None;
        };
        let [arg] = args.as_slice() else { return None };
        if !matches!(&arg.kind, HirExprKind::Var { res: HirVarRef::Local(id), .. } if Some(id) == st.locals.get(name))
        {
            return None;
        }
        let source = self.scalar_writeback_at(f, st, name, &path)?;
        let entry = self.view.program.defs.get(*def);
        let sig = self
            .view
            .contracts()
            .function(&entry.crate_name, &entry.name)?;
        let [param] = sig.params.as_slice() else {
            return None;
        };
        if param.ownership != Ownership::Inout
            || st.var_types.get(name) != Some(&param.ty)
            || sig.is_extern_c
            || sig.is_proof()
        {
            return None;
        }
        let (lo, hi) = param.ty.int_bounds()?;
        let mut clauses: Vec<_> = sig.ensures.iter().collect();
        while let Some(clause) = clauses.pop() {
            match &clause.kind {
                ExprKind::BinOp(BinOp::And, a, b) => clauses.extend([&**a, &**b]),
                ExprKind::BinOp(BinOp::Eq, a, b) => {
                    for (target, rhs) in [(a, b), (b, a)] {
                        if matches!(&target.kind, ExprKind::Var(n) if n == &param.name) {
                            if let Some(value) =
                                rhs.pattern_integer().filter(|v| (lo..=hi).contains(v))
                            {
                                return Some((st.current_ssa(&source), value));
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        None
    }

    #[inline(never)]
    pub(crate) fn let_match(
        &mut self,
        f: &FnDecl,
        stmt: &Stmt,
        st: &mut VerifyState,
        fn_ret_ty: &Type,
    ) -> bool {
        let StmtKind::LetMatch {
            name,
            ownership,
            ty,
            refinement,
            scrutinee,
            arms,
        } = &stmt.kind
        else {
            return false;
        };
        let resolved_ty = self.resolve_type(ty, &f.name, &f.crate_name, &stmt.span);
        let range = self.freeze_range(f, st, &resolved_ty, refinement.as_ref(), None, Some(stmt));
        if matches!(scrutinee.kind, ExprKind::Call { .. }) {
            self.snapshot_nullary_capture(st);
        }
        let scr_info = self.verify_expr_info(f, scrutinee, st);
        if matches!(scrutinee.kind, ExprKind::Call { .. }) {
            self.bind_capture_return(st, scrutinee, &scr_info);
        }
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
        let mut all_diverge = !arms.is_empty();
        let mut narrowed = false;
        let mut has_wildcard = false;
        let mut neg_pats: Vec<Formula> = Vec::new();
        let mut surviving_arms: Vec<VerifyState> = Vec::new();
        let mut new_breaks = Vec::new();
        let mut inferred_ty: Option<Type> = match resolved_ty {
            Type::Infer => {
                self.backend_type(&f.crate_name, None, self.facts.binding().map(|(_, ty)| ty))
            }
            _ => None,
        };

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
            let arm_diverged = if arm.body.is_empty() {
                self.emit_fn_diag(
                    f,
                    "E_TYPE_MISMATCH",
                    &stmt.span,
                    format!(
                        "empty match arm in `let {}: {} = match ...` (expected expression or `ret`/`break`/`continue`)",
                        name,
                        resolved_ty.display()
                    ),
                    None,
                    format!("end every non-diverging match arm with a value of type `{}`", resolved_ty.display()),
                );
                false
            } else {
                let (prefix, last_slice) = arm.body.split_at(arm.body.len() - 1);
                let last = &last_slice[0];
                let prefix_div = self.verify_block(
                    f,
                    prefix,
                    &mut arm_st,
                    fn_ret_ty,
                    &self.facts.path.child(arm_index),
                );
                if prefix_div {
                    true
                } else if let Some(val_expr) = match &last.kind {
                    StmtKind::Expr(e) if !borrow::diverges(e) => Some(e),
                    _ => None,
                } {
                    let node = self
                        .facts
                        .root_expr(&self.facts.path.child(arm_index).child(prefix.len()));
                    let arm_ty = self.with_expr(node, |cx| {
                        cx.bind_let_value(
                            f,
                            name,
                            *ownership,
                            match (&resolved_ty, &inferred_ty) {
                                (Type::Infer, Some(first)) => first,
                                _ => &resolved_ty,
                            },
                            None,
                            (refinement.as_ref(), range.as_ref()),
                            val_expr,
                            &last.span,
                            &mut arm_st,
                        )
                    });
                    if inferred_ty.is_none() {
                        inferred_ty = Some(arm_ty);
                    }
                    false
                } else {
                    let last_div = self.verify_stmt(
                        f,
                        last,
                        &mut arm_st,
                        fn_ret_ty,
                        self.facts.path.child(arm_index).child(prefix.len()),
                    );
                    if !last_div {
                        self.emit_fn_diag(
                            f,
                            "E_TYPE_MISMATCH",
                            &last.span,
                            format!(
                                "match arm in `let {}: {} = match ...` must end with a value expression or diverge (`ret`/`break`/`continue`)",
                                name,
                                resolved_ty.display()
                            ),
                            None,
                            format!("end the match arm with a `{}` expression or `ret`/`break`/`continue`", resolved_ty.display()),
                        );
                    }
                    last_div
                }
            };

            st.proven_obligations += arm_st.proven_obligations - st.proven_obligations;
            st.eliminated_bounds_checks +=
                arm_st.eliminated_bounds_checks - st.eliminated_bounds_checks;
            st.eliminated_div_checks += arm_st.eliminated_div_checks - st.eliminated_div_checks;
            st.ssa_counter = st.ssa_counter.max(arm_st.ssa_counter);
            new_breaks.extend(arm_st.break_states.iter().skip(pre_breaks).cloned());

            narrowed |= arm_diverged || arm_st.witness_guards.len() > guard_count;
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

        let coverage = LetMatchCoverage {
            scr_enum_name: scr_enum_name.as_deref(),
            match_ty: match_ty.as_ref(),
            covered_variants: &covered_variants,
            has_wildcard,
            seen_true,
            seen_false,
        };
        let is_exhaustive = self.check_let_match_exhaustive(f, stmt, name, coverage);

        st.break_states.extend(new_breaks);

        if all_diverge && is_exhaustive {
            return true;
        }

        if match_ty == Some(Type::Bool) && arms.len() == 2 && surviving_arms.len() == 2 {
            if let (Some(ExprKind::Bool(first)), Some(value)) = (
                arms[0].pattern.as_ref().map(|p| &p.kind),
                scr_lin
                    .as_ref()
                    .and_then(|v| crate::numeric::fixed_int(st, v)),
            ) {
                surviving_arms.remove(usize::from(i128::from(*first) == value));
            }
        }
        if is_exhaustive && surviving_arms.len() == 1 {
            let mut arm = surviving_arms.pop().unwrap();
            let mut roots: HashSet<_> = st.var_types.keys().cloned().collect();
            roots.insert(name.clone());
            arm.drop_scoped_locals(&roots);
            arm.ssa_counter = st.ssa_counter;
            arm.proven_obligations = st.proven_obligations;
            arm.eliminated_bounds_checks = st.eliminated_bounds_checks;
            arm.eliminated_div_checks = st.eliminated_div_checks;
            arm.break_states = std::mem::take(&mut st.break_states);
            *st = arm;
            return false;
        }
        let final_ty = inferred_ty.unwrap_or(resolved_ty);
        if let Some(range) = range {
            st.persistent.insert(name.clone(), range);
        } else if !st.persistent.is_empty() {
            st.persistent.remove(name);
        }
        let join = LetMatchJoin {
            name,
            ownership: *ownership,
            final_ty,
            surviving_arms,
            scoped_exempt,
            pre_path_len,
            narrowed,
        };
        self.join_let_match_arms(f, stmt, st, join)
    }

    fn check_let_match_exhaustive(
        &mut self,
        f: &FnDecl,
        stmt: &Stmt,
        name: &str,
        coverage: LetMatchCoverage<'_>,
    ) -> bool {
        let LetMatchCoverage {
            scr_enum_name,
            match_ty,
            covered_variants,
            has_wildcard,
            seen_true,
            seen_false,
        } = coverage;
        // Exhaustiveness check: enum matches must cover all variants or have `_`;
        // non-enum `let ... = match` must have `_` so `name` is always initialized!
        let mut is_exhaustive = has_wildcard;
        if let Some(ename) = scr_enum_name {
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
                            format!("add arms for {} or a wildcard `_ => ...` arm", missing.join(", ")),
                        );
                    }
                }
            }
        } else if match_ty == Some(&Type::Bool) && seen_true && seen_false {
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
                "add a wildcard `_ => ...` arm to guarantee initialization".to_string(),
            );
        }
        is_exhaustive
    }

    fn join_let_match_arms(
        &mut self,
        f: &FnDecl,
        stmt: &Stmt,
        st: &mut VerifyState,
        join: LetMatchJoin<'_>,
    ) -> bool {
        let LetMatchJoin {
            name,
            ownership,
            final_ty,
            surviving_arms,
            scoped_exempt,
            pre_path_len,
            narrowed,
        } = join;
        let final_own = if surviving_arms
            .iter()
            .any(|a| a.var_ownership.get(name) == Some(&Ownership::View))
        {
            Ownership::View
        } else if final_ty.is_linear() && ownership == Ownership::Copy {
            Ownership::Own
        } else {
            ownership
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
                st.slice_len_keys
                    .extend(arm_st.slice_len_keys.iter().cloned());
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
                        || (st.ssa_map.get(k) != Some(v)
                            && st.var_types.contains_key(root)
                            && !st.stale_element(k))
                    {
                        to_merge.insert(k.clone());
                    }
                }
            }

            let guards = arm_guards(st, &surviving_arms, pre_path_len, narrowed);
            let mut merged_pairs: Vec<(String, String)> = Vec::with_capacity(to_merge.len());
            for var in to_merge {
                let merged = st.fresh(&var);
                st.bind_ssa(var.clone(), merged.clone());
                merge_buf_cap(st, &arm_refs, &var);
                self.assume_range_for_ssa_key(st, &var, &merged);
                st.define(&merged, joined_value(&guards, &surviving_arms, &var));
                merged_pairs.push((var, merged));
            }

            let joined = surviving_arms.len() <= 8 && (narrowed || !merged_pairs.is_empty());
            self.unmodeled_assumption |= !joined && (narrowed || !merged_pairs.is_empty());
            if joined {
                st.assume_match_arms(&surviving_arms, &merged_pairs, pre_path_len);
            }
            for (var, _) in &merged_pairs {
                self.join_range(st, var, &arm_refs);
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
}
