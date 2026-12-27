use crate::array_ssa::flat_element;
use crate::smt_bridge::Obligation;
use crate::state::{single_var, ExprInfo, VerifyState};
use crate::UnitCx;
use std::collections::HashMap;
use word_ast::ast::*;
use word_smt::{bounded::Range, Formula, LinExpr};

pub(crate) fn cells(name: &str) -> String {
    format!("{name}.$cells")
}

impl UnitCx<'_, '_> {
    pub(crate) fn select(&self, array: &str, index: LinExpr) -> LinExpr {
        self.theory.borrow_mut().select(array, index)
    }

    pub(crate) fn store(&self, array: &str, index: LinExpr, value: LinExpr) -> String {
        self.theory.borrow_mut().store(array, index, value)
    }

    pub(crate) fn invalidate_cells(&self, st: &mut VerifyState) {
        let mut keys: Vec<_> = st
            .ssa_map
            .keys()
            .filter(|k| k.ends_with(".$cells"))
            .cloned()
            .collect();
        keys.sort();
        for key in keys {
            let next = st.fresh(&key);
            st.bind_ssa(key, next);
        }
    }

    pub(crate) fn bind_cells(
        &self,
        st: &mut VerifyState,
        name: &str,
        ty: &Type,
        expr: &Expr,
        info: &ExprInfo,
    ) {
        if !matches!(ty, Type::Array(t, _) | Type::Slice(t) if flat_element(t)) {
            return;
        }
        let key = cells(name);
        let array = match &expr.kind {
            ExprKind::Call { callee, args, .. }
                if callee == "slice.from_array"
                    && matches!(args.get(1).map(|x| &x.kind), Some(ExprKind::Int(0))) =>
            {
                args.first().and_then(|e| match &e.kind {
                    ExprKind::Var(n) => st.ssa_map.get(&cells(n)).cloned(),
                    _ => None,
                })
            }
            ExprKind::ArrayLit(_) | ExprKind::ArrayRepeat(..) | ExprKind::ArrayRepeatConst(..) => {
                info.elements
                    .as_ref()
                    .and_then(|es| {
                        es.iter()
                            .map(|(v, _)| v.clone())
                            .collect::<Option<Vec<_>>>()
                    })
                    .map(|vs| self.theory.borrow_mut().vector(vs))
            }
            _ => None,
        }
        .unwrap_or_else(|| st.fresh(&key));
        st.bind_ssa(key, array);
    }

    pub(crate) fn write_cells(
        &self,
        st: &mut VerifyState,
        name: Option<&str>,
        at: Option<&LinExpr>,
        info: &ExprInfo,
    ) {
        let write = name.zip(at).zip(info.lin.as_ref()).and_then(|((n, i), v)| {
            let key = cells(n);
            let array = st.ssa_map.get(&key)?;
            Some((key, self.store(array, i.clone(), v.clone())))
        });
        self.invalidate_cells(st);
        if let Some((key, array)) = write {
            st.bind_ssa(key, array);
        }
    }

    pub(crate) fn link_read(
        &self,
        st: &mut VerifyState,
        base: &Expr,
        at: Option<&LinExpr>,
        info: &ExprInfo,
    ) {
        if !info.ty.as_ref().is_some_and(flat_element) {
            return;
        }
        if let (Some(index), Some(value)) = (at, info.lin.as_ref()) {
            if let Some(read) = self.contract_read(base, index.clone(), st, &HashMap::new()) {
                if let (ExprKind::Var(name), Some(symbol)) = (&base.kind, single_var(&read)) {
                    if symbol.starts_with("$smt_read")
                        && st.ssa_map.get(&cells(name)) == Some(&cells(name))
                        && st.var_ownership.get(name) == Some(&Ownership::View)
                    {
                        st.terms.borrow_mut().record_element(
                            symbol,
                            name,
                            index.clone(),
                            LinExpr::var(st.current_ssa(&format!("{name}.len"))),
                        );
                    }
                }
                st.path_conds.push(Formula::eq(value.clone(), read));
            }
        }
    }

    pub(crate) fn contract_read(
        &self,
        base: &Expr,
        index: LinExpr,
        st: &VerifyState,
        subst: &HashMap<String, LinExpr>,
    ) -> Option<LinExpr> {
        let ExprKind::Var(name) = &base.kind else {
            return None;
        };
        let ty = st.var_types.get(name)?;
        if subst.contains_key(crate::content::ENTRY_ONLY) {
            match ty {
                Type::Array(..) if subst.contains_key(name) => {}
                Type::Slice(_) if subst.contains_key(&cells(name)) => {}
                _ => return None,
            }
        }
        let (array, len) = match ty {
            Type::Array(elem, len) if flat_element(elem) => {
                if let Some(at) = index.as_const() {
                    if at < 0 || at >= *len as i128 {
                        return None;
                    }
                    if subst.contains_key(name)
                        || subst.contains_key(&crate::array_ssa::element_key(name, at as usize))
                        || !self.symbolic_write(st, name)
                    {
                        return st.contract_element(base, at, subst);
                    }
                }
                if *len > crate::array_ssa::MAX_TRACKED_LEN {
                    return None;
                }
                let array = if subst.contains_key(name)
                    || subst.contains_key(&crate::array_ssa::element_key(name, 0))
                {
                    let elements = (0..*len)
                        .map(|k| st.contract_element(base, k as i128, subst))
                        .collect::<Option<Vec<_>>>()?;
                    self.theory.borrow_mut().vector(elements)
                } else {
                    self.array_snapshot(st, name)?
                };
                (array, LinExpr::constant(*len as i128))
            }
            Type::Slice(elem) if flat_element(elem) && !st.is_slice_freed(name) => {
                let key = cells(name);
                let len = format!("{name}.len");
                if let Some(id) = subst.get(&key) {
                    (single_var(id)?.to_owned(), subst.get(&len)?.clone())
                } else {
                    (
                        st.ssa_map.get(&key)?.clone(),
                        subst
                            .get(&len)
                            .cloned()
                            .or_else(|| st.ssa_map.get(&len).map(LinExpr::var))?,
                    )
                }
            }
            _ => return None,
        };
        let bounds = Range {
            lower: LinExpr::constant(0),
            upper: len,
            inclusive: false,
        };
        self.prove(&st.path_conds, &bounds.contains(index.clone()))
            .ok()?;
        Some(self.select(&array, index))
    }

    pub(crate) fn quantified(
        &self,
        e: &Expr,
        st: &VerifyState,
        subst: &HashMap<String, LinExpr>,
    ) -> Option<Formula> {
        let ExprKind::Quantifier {
            forall,
            binder,
            lower,
            upper,
            inclusive,
            body,
        } = &e.kind
        else {
            return None;
        };
        if self.is_bool_expr(lower, st, subst) || self.is_bool_expr(upper, st, subst) {
            return None;
        }
        let range = Range {
            lower: self.expr_to_lin(lower, st, subst)?,
            upper: self.expr_to_lin(upper, st, subst)?,
            inclusive: *inclusive,
        };
        if !self.in_type_range(st, &range.lower, &Type::I64)
            || !self.in_type_range(st, &range.upper, &Type::I64)
        {
            return None;
        }
        self.proof_arithmetic(lower, st, subst)?;
        self.proof_arithmetic(upper, st, subst)?;
        let mut inner = st.clone();
        let fresh = self.theory.borrow_mut().binder();
        inner.var_types.insert(binder.clone(), Type::I64);
        inner.bind_ssa(binder.clone(), fresh.clone());
        let mut scoped = subst.clone();
        scoped.insert(binder.clone(), LinExpr::var(&fresh));
        scoped.insert(format!("$binder:{binder}"), LinExpr::constant(1));
        inner.path_conds.push(range.contains(LinExpr::var(&fresh)));
        if let (Some(lo), Some(hi)) = (range.lower.as_const(), range.upper.as_const()) {
            let n = (hi - lo + i128::from(*inclusive)).max(0);
            let size = subst
                .get("$expand")
                .and_then(LinExpr::as_const)
                .unwrap_or(1)
                .checked_mul(n)?;
            if n > 0 && n <= 8 && size <= 64 {
                scoped.insert("$expand".into(), LinExpr::constant(size));
                let mut forms = Vec::new();
                for k in lo..lo + n {
                    scoped.insert(binder.clone(), LinExpr::constant(k));
                    self.proof_arithmetic(body, &inner, &scoped)?;
                    forms.push(self.expr_to_formula(body, &inner, &scoped)?);
                }
                return Some(if *forall {
                    Formula::And(forms)
                } else {
                    Formula::Or(forms)
                });
            }
        }
        self.proof_arithmetic(body, &inner, &scoped)?;
        let formula = self.expr_to_formula(body, &inner, &scoped)?;
        Some(
            self.theory
                .borrow_mut()
                .quantify(*forall, fresh, range, formula),
        )
    }

    pub(crate) fn proof_arithmetic(
        &self,
        e: &Expr,
        st: &VerifyState,
        subst: &HashMap<String, LinExpr>,
    ) -> Option<()> {
        match &e.kind {
            ExprKind::Quantifier { .. } => return Some(()),
            ExprKind::BinOp(op @ (BinOp::And | BinOp::Or), l, r) => {
                self.proof_arithmetic(l, st, subst)?;
                let (yes, no) = self.bool_meaning_of(l, st, subst)?;
                let mut scoped = st.clone();
                scoped
                    .path_conds
                    .push(if *op == BinOp::And { yes } else { no });
                return self.proof_arithmetic(r, &scoped, subst);
            }
            ExprKind::BinOp(
                op @ (BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod),
                l,
                r,
            ) => {
                let value = self.expr_to_lin(e, st, subst)?;
                let ty = self
                    .contract_op_ty(*op, l, r, st, subst)
                    .unwrap_or(Type::I64);
                if !self.in_type_range(st, &value, &ty) {
                    return None;
                }
            }
            ExprKind::UnOp(UnOp::Neg, _)
                if !self.in_type_range(st, &self.expr_to_lin(e, st, subst)?, &Type::I64) =>
            {
                return None;
            }
            _ => {}
        }
        for child in crate::own::children(e) {
            self.proof_arithmetic(child, st, subst)?;
        }
        Some(())
    }

    pub(crate) fn prove_assertion(
        &mut self,
        f: &FnDecl,
        st: &mut VerifyState,
        ret_ty: &Type,
        args: &[Expr],
        span: &Span,
    ) {
        let [arg] = args else {
            self.type_mismatch(f, span, "assert expects one proposition".into());
            return;
        };
        self.prove_conjunct(f, st, ret_ty, arg, span);
    }

    fn prove_conjunct(
        &mut self,
        f: &FnDecl,
        st: &mut VerifyState,
        ret_ty: &Type,
        arg: &Expr,
        span: &Span,
    ) {
        if let ExprKind::BinOp(BinOp::And, left, right) = &arg.kind {
            self.with_child(0, |cx| cx.prove_conjunct(f, st, ret_ty, left, span));
            self.with_child(1, |cx| cx.prove_conjunct(f, st, ret_ty, right, span));
            return;
        }
        self.check_contract_opaque_privacy(f, st, ret_ty, arg);
        let subst = HashMap::new();
        let goal = if let Some(goal) = self.contract_formula(arg, st, &subst) {
            if self.proof_arithmetic(arg, st, &subst).is_none() {
                self.push_undecidable(f, arg);
                return;
            }
            goal
        } else if let Some((goal, _)) = self.eval_condition(f, arg, st) {
            goal
        } else {
            self.push_undecidable(f, arg);
            return;
        };
        if self.check_obligation(
            f,
            st,
            &goal,
            Obligation {
                code: "E_ASSERT_FAIL",
                msg: "assertion is not established",
                violated: Some(arg.to_source()),
                span,
                hint: "prove the assertion on every incoming path",
            },
        ) {
            st.path_conds.push(goal);
        }
    }

    pub(crate) fn proof_bool(&mut self, f: &FnDecl, st: &mut VerifyState, e: &Expr) -> ExprInfo {
        let Some(goal) = self.contract_formula(e, st, &HashMap::new()) else {
            self.push_undecidable(f, e);
            return ExprInfo::none();
        };
        let negation = Formula::negation(goal.clone());
        let value = self.fresh_bool(st, Some((goal, negation)));
        ExprInfo::with_lin(value, Type::Bool)
    }
}
