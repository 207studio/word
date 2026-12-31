use crate::array_ssa::flat_element;
use crate::smt_bridge::Obligation;
use crate::state::{single_var, ExprInfo, VerifyState};
use crate::summary::field_path;
use crate::UnitCx;
use std::collections::{BTreeSet, HashMap};
use word_ast::ast::*;
use word_smt::{bounded::Range, Formula, LinExpr};

pub(crate) fn cells(name: &str) -> String {
    format!("{name}.$cells")
}

#[derive(PartialEq, Eq)]
enum Storage {
    Local(String),
    Incoming,
}

fn origin_key(st: &VerifyState, name: &str) -> String {
    format!("$storage:{}", st.current_ssa(name))
}

pub(crate) struct SliceLoan<'a> {
    source: &'a str,
    group: String,
    version: String,
}

impl<'a> SliceLoan<'a> {
    fn key(st: &VerifyState, name: &str) -> String {
        format!("$slice_loan:{}", st.current_ssa(name))
    }

    fn group<'s>(st: &'s VerifyState, name: &str) -> Option<&'s String> {
        st.ssa_map.get(&Self::key(st, name))
    }

    pub(crate) fn capture(st: &VerifyState, value: &'a Expr) -> Option<Self> {
        let ExprKind::Var(source) = &value.kind else {
            return None;
        };
        if !matches!(st.var_types.get(source), Some(Type::Slice(t)) if flat_element(t)) {
            return None;
        }
        Some(Self {
            source,
            group: Self::group(st, source)
                .cloned()
                .unwrap_or_else(|| st.current_ssa(source)),
            version: st.ssa_map.get(&cells(source))?.clone(),
        })
    }

    pub(crate) fn bind(self, st: &mut VerifyState, name: &str) {
        st.bind_ssa(Self::key(st, self.source), self.group.clone());
        st.bind_ssa(Self::key(st, name), self.group);
        Self::write(st, name, self.version);
    }

    fn write(st: &mut VerifyState, name: &str, version: String) {
        if let Some(group) = Self::group(st, name) {
            let aliases: Vec<_> = st
                .var_types
                .iter()
                .filter(|(alias, ty)| {
                    alias.as_str() != name
                        && matches!(ty, Type::Slice(_))
                        && Self::group(st, alias) == Some(group)
                })
                .map(|(alias, _)| cells(alias))
                .collect();
            for alias in aliases {
                st.bind_ssa(alias, version.clone());
            }
        }
        st.bind_ssa(cells(name), version);
    }
}

impl UnitCx<'_, '_> {
    pub(crate) fn select(&self, array: &str, index: LinExpr) -> LinExpr {
        if let Some((source, offset)) = self.slice_offsets.get(array) {
            if let Some(at) = offset.checked_add(&index) {
                return self.theory.borrow_mut().select(source, at);
            }
        }
        self.theory.borrow_mut().select(array, index)
    }

    pub(crate) fn store(&self, array: &str, index: LinExpr, value: LinExpr) -> String {
        self.theory.borrow_mut().store(array, index, value)
    }

    fn storage(&self, st: &VerifyState, name: &str) -> Option<Storage> {
        match st.var_types.get(name)? {
            Type::Array(..) if st.var_ownership.get(name) == Some(&Ownership::Copy) => {
                Some(Storage::Local(name.to_owned()))
            }
            Type::Slice(_) => {
                if let Some(source) = st.ssa_map.get(&origin_key(st, name)) {
                    return Some(Storage::Local(source.clone()));
                }
                if self
                    .entry_ssa
                    .get(name)
                    .is_some_and(|id| st.ssa_map.get(name) == Some(id))
                {
                    return Some(Storage::Incoming);
                }
                None
            }
            _ => None,
        }
    }

    pub(crate) fn invalidate_assigned_cells(
        &self,
        st: &mut VerifyState,
        assigned: &BTreeSet<String>,
    ) {
        let targets: Vec<_> = assigned
            .iter()
            .filter_map(|key| {
                crate::array_ssa::marked_array(key).or_else(|| {
                    (matches!(
                        self.resolve_ssa_key_type(st, key),
                        Some(Type::Array(..) | Type::Slice(_))
                    ) || st.ssa_map.keys().any(|path| {
                        path.strip_suffix(".$cells")
                            .is_some_and(|base| crate::summary::paths_overlap(base, key))
                    }))
                    .then_some(key.as_str())
                })
            })
            .collect();
        for key in self.invalidate_targets(st, targets.into_iter()) {
            let Some(name) = key.strip_suffix(".$cells") else {
                continue;
            };
            if assigned.contains(name)
                || !assigned.contains(&crate::array_ssa::written_marker(name))
            {
                continue;
            }
            let (elem, len) = match st.var_types.get(name) {
                Some(Type::Array(elem, len)) => (elem, LinExpr::constant(*len as i128)),
                Some(Type::Slice(elem)) if !st.is_slice_freed(name) => {
                    (elem, LinExpr::var(st.current_ssa(&format!("{name}.len"))))
                }
                _ => continue,
            };
            if flat_element(elem) {
                st.terms
                    .borrow_mut()
                    .record_loop_cells(&st.current_ssa(&key), elem, len);
            }
        }
    }

    pub(crate) fn invalidate_cells(&self, st: &mut VerifyState) {
        self.invalidate_storage(st, None);
    }

    fn invalidate_targets<'a>(
        &self,
        st: &mut VerifyState,
        targets: impl Iterator<Item = &'a str>,
    ) -> Vec<String> {
        let writes = targets
            .filter(|name| st.tracked(name).is_none() || st.array_slice_aliases.contains_key(*name))
            .map(|name| self.storage(st, name))
            .collect::<Option<Vec<_>>>();
        self.invalidate_storage(st, writes)
    }

    fn invalidate_storage(
        &self,
        st: &mut VerifyState,
        writes: Option<Vec<Storage>>,
    ) -> Vec<String> {
        if writes.as_ref().is_some_and(Vec::is_empty) {
            return Vec::new();
        }
        let mut keys: Vec<_> = st
            .ssa_map
            .keys()
            .filter(|key| {
                let Some(name) = key.strip_suffix(".$cells") else {
                    return false;
                };
                if st.tracked(name).is_some() {
                    return false;
                }
                match (&writes, self.storage(st, name)) {
                    (Some(targets), Some(source)) => targets.contains(&source),
                    _ => true,
                }
            })
            .cloned()
            .collect();
        keys.sort();
        for key in &keys {
            let next = st.fresh(key);
            st.bind_ssa(key.clone(), next);
        }
        keys
    }

    pub(crate) fn byte_cells(&self, expr: &Expr) -> Option<String> {
        let literal = match &expr.kind {
            ExprKind::Str(text) => text,
            ExprKind::Call { callee, args, .. } if callee == "slice.from_str" => {
                let [Expr {
                    kind: ExprKind::Str(text),
                    ..
                }] = args.as_slice()
                else {
                    return None;
                };
                text
            }
            _ => return None,
        };
        Some(
            self.theory.borrow_mut().vector(
                literal
                    .bytes()
                    .map(|v| LinExpr::constant(i128::from(v)))
                    .collect(),
            ),
        )
    }

    pub(crate) fn literal_cells(&self, info: &ExprInfo) -> Option<String> {
        let Type::Array(elem, len) = info.ty.as_ref()? else {
            return None;
        };
        if !flat_element(elem) {
            return None;
        }
        let elements = info.elements.as_deref()?;
        if let [(Some(value), _)] = elements.as_slice() {
            return Some(self.theory.borrow_mut().repeat(value.clone()));
        }
        if elements.len() != *len {
            return None;
        }
        let values = elements
            .iter()
            .map(|(v, _)| v.clone())
            .collect::<Option<Vec<_>>>()?;
        Some(self.theory.borrow_mut().vector(values))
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
        let source = match &expr.kind {
            ExprKind::Call { callee, args, .. } if callee == "slice.from_array" => {
                args.first().and_then(field_path)
            }
            _ => field_path(expr),
        };
        if matches!(ty, Type::Slice(_)) {
            if let Some(Storage::Local(root)) =
                source.as_ref().and_then(|name| self.storage(st, name))
            {
                st.bind_ssa(origin_key(st, name), root);
            }
        }
        let array = field_path(expr)
            .and_then(|path| st.ssa_map.get(&cells(&path)).cloned())
            .or_else(|| info.struct_field_ssas.get("$cells").cloned())
            .or_else(|| self.byte_cells(expr))
            .or_else(|| self.literal_cells(info))
            .unwrap_or_else(|| st.fresh(&key));
        if matches!(ty, Type::Array(..))
            && (st.ssa_map.contains_key(&key) || st.array_slice_aliases.contains_key(name))
        {
            self.havoc_aliases(st, name);
            self.invalidate_targets(st, std::iter::once(name));
        }
        st.bind_ssa(key, array);
    }

    pub(crate) fn write_place_cells(
        &self,
        st: &mut VerifyState,
        target: &Expr,
        at: Option<LinExpr>,
        value: &ExprInfo,
    ) {
        let name = match &target.kind {
            ExprKind::Index(base, _) => field_path(base),
            _ => None,
        };
        self.write_cells(st, name.as_deref(), at.as_ref(), value);
    }

    fn stored_value(&self, st: &VerifyState, value: &LinExpr) -> LinExpr {
        let Some(mut name) = single_var(value) else {
            return value.clone();
        };
        let mut aliases = HashMap::new();
        for fact in st.path_conds.iter() {
            let Formula::And(terms) = fact else {
                continue;
            };
            let [Formula::Le(a), Formula::Le(b)] = terms.as_slice() else {
                continue;
            };
            if a.coeffs.len() != 2 || a.constant != 0 || a.checked_scale(-1).as_ref() != Some(b) {
                continue;
            }
            let mut vars = a.coeffs.iter();
            if let (Some((x, xc)), Some((y, yc))) = (vars.next(), vars.next()) {
                match (*xc, *yc) {
                    (1, -1) => {
                        aliases.insert(x.as_str(), y.as_str());
                    }
                    (-1, 1) => {
                        aliases.insert(y.as_str(), x.as_str());
                    }
                    _ => {}
                }
            }
        }
        while let Some(next) = aliases.remove(name) {
            if next.starts_with("$smt_read") {
                return LinExpr::var(next);
            }
            name = next;
        }
        value.clone()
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
            Some((n, self.store(array, i.clone(), self.stored_value(st, v))))
        });
        if let Some(name) = name {
            self.invalidate_targets(st, std::iter::once(name));
        } else {
            self.invalidate_cells(st);
        }
        if let Some((name, array)) = write {
            SliceLoan::write(st, name, array);
        } else if let Some(n) = name {
            self.havoc_array(st, n);
        }
    }

    pub(crate) fn link_read(
        &self,
        st: &mut VerifyState,
        base: &Expr,
        at: Option<&LinExpr>,
        info: &ExprInfo,
    ) {
        let Some(elem) = info.ty.as_ref().filter(|t| flat_element(t)) else {
            return;
        };
        if let (Some(index), Some(value)) = (at, info.lin.as_ref()) {
            if let Some((read, len, source)) =
                self.checked_read(base, index.clone(), st, &HashMap::new())
            {
                if let Some(load) = single_var(value).filter(|_| elem == &source) {
                    st.terms
                        .borrow_mut()
                        .record_load(load, &read, len.clone(), elem);
                }
                if let (ExprKind::Var(name), Some(symbol)) = (&base.kind, single_var(&read)) {
                    if symbol.starts_with("$smt_read")
                        && st.ssa_map.get(&cells(name)) == Some(&cells(name))
                        && st.var_ownership.get(name) == Some(&Ownership::View)
                    {
                        st.terms
                            .borrow_mut()
                            .record_element(symbol, name, index.clone(), len);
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
        self.checked_read(base, index, st, subst)
            .map(|(read, ..)| read)
    }

    fn checked_read(
        &self,
        base: &Expr,
        index: LinExpr,
        st: &VerifyState,
        subst: &HashMap<String, LinExpr>,
    ) -> Option<(LinExpr, LinExpr, Type)> {
        let path = field_path(base)?;
        let elem = match self.resolve_ssa_key_type(st, &path)? {
            Type::Array(elem, _) | Type::Slice(elem) => *elem,
            _ => return None,
        };
        let (array, len) = self.sequence_model(base, st, subst)?;
        let bounds = Range {
            lower: LinExpr::constant(0),
            upper: len,
            inclusive: false,
        };
        self.prove(&st.path_conds, &bounds.contains(index.clone()))
            .ok()?;
        Some((self.select(&array, index), bounds.upper, elem))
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
        let formula = self.scoped_formula(body, &mut inner, &scoped)?;
        let nonlinear = self.nonlinear_goal(&inner, &formula);
        let result = self
            .theory
            .borrow_mut()
            .quantify(*forall, fresh, range, formula);
        if nonlinear {
            self.nonlinear_quantifiers
                .borrow_mut()
                .extend(result.vars());
        }
        Some(result)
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
                op @ (BinOp::Add
                | BinOp::Sub
                | BinOp::Mul
                | BinOp::Div
                | BinOp::Mod
                | BinOp::BitAnd
                | BinOp::BitOr
                | BinOp::BitXor
                | BinOp::Shl
                | BinOp::Shr),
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
            ExprKind::UnOp(UnOp::Neg, _) if !self.float_operand(e, st, subst) => {
                let ty = self.contract_integer_ty(e, st, subst)?;
                if !self.in_type_range(st, &self.expr_to_lin(e, st, subst)?, &ty) {
                    return None;
                }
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
        if self.check_with_fallback(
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
            None,
            Some(crate::smt_bridge::WitnessBinding::Predicate(arg)),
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
