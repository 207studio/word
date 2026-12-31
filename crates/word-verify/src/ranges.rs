use crate::call_user::UserCall;
use crate::smt_bridge::{Obligation, WitnessBinding};
use crate::state::{ConstVal, VerifyState};
use crate::summary::{field_path, paths_overlap};
use crate::UnitCx;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use word_ast::ast::*;
use word_smt::{Formula, LinExpr};

type Values = HashMap<String, LinExpr>;

#[derive(Debug, Clone)]
struct Interval {
    lower: LinExpr,
    upper: LinExpr,
    closed: bool,
}

#[derive(Debug, Clone)]
pub(crate) struct FrozenRange {
    intervals: Vec<Interval>,
    field: Option<String>,
    source: String,
    ty: Type,
}

impl FrozenRange {
    fn fixed_bounds(&self) -> Option<(i128, i128)> {
        let mut lower = i128::MIN;
        let mut upper = i128::MAX;
        for part in &self.intervals {
            lower = lower.max(part.lower.as_const()?);
            upper = upper.min(
                part.upper
                    .as_const()?
                    .checked_sub(i128::from(!part.closed))?,
            );
        }
        (lower <= upper && !self.intervals.is_empty()).then_some((lower, upper))
    }

    fn closest_literal(&self, value: i128) -> Option<i64> {
        let (lower, upper) = self.fixed_bounds()?;
        if (lower..=upper).contains(&value) {
            return None;
        }
        i64::try_from(value.clamp(lower, upper)).ok()
    }

    pub(crate) fn contains(&self, value: &LinExpr) -> Formula {
        let mut clauses = Vec::new();
        for part in &self.intervals {
            clauses.push(Formula::le(part.lower.clone(), value.clone()));
            clauses.push(if part.closed {
                Formula::le(value.clone(), part.upper.clone())
            } else {
                Formula::lt(value.clone(), part.upper.clone())
            });
        }
        Formula::And(clauses)
    }
}

impl<'p> UnitCx<'_, 'p> {
    fn range_endpoint(
        &self,
        view: &VerifyState,
        e: &Expr,
        actuals: Option<&Values>,
        closed_alias: bool,
        paths: &mut BTreeSet<String>,
    ) -> Option<LinExpr> {
        match &e.kind {
            ExprKind::Int(n) => return Some(LinExpr::constant(i128::from(*n))),
            ExprKind::SpecInt(n) => return Some(LinExpr::constant(n.0)),
            ExprKind::UnOp(UnOp::Neg, inner) => {
                return self
                    .range_endpoint(view, inner, actuals, closed_alias, paths)?
                    .checked_scale(-1)
            }
            ExprKind::EnumVariant {
                enum_name,
                variant,
                payload: None,
                ..
            } => {
                let ConstVal::Int(n) =
                    self.const_value(&view.crate_name, &format!("{enum_name}::{variant}"))?
                else {
                    return None;
                };
                return Some(LinExpr::constant(n));
            }
            _ => {}
        }
        let path = field_path(e)?;
        let expanded = self.resolve_model_path(view, None, &path, e.span);
        let bound = expanded.as_ref().map_or(e, |(_, expr)| expr);
        let mut pending = vec![bound];
        let mut subst = HashMap::new();
        while let Some(node) = pending.pop() {
            if let Some(key) = field_path(node) {
                let root = key.split('.').next()?;
                let value = if !closed_alias && view.var_types.contains_key(root) {
                    paths.insert(key.clone());
                    match actuals {
                        Some(map) => map.get(&key)?.clone(),
                        None => LinExpr::var(view.current_ssa(&key)),
                    }
                } else if let Some(ConstVal::Int(n)) = self.const_value(&view.crate_name, &key) {
                    LinExpr::constant(n)
                } else {
                    return None;
                };
                subst.insert(key, value);
            } else {
                pending.extend(crate::own::children(node));
            }
        }
        self.expr_to_lin(bound, view, &subst)
    }

    fn declared_field_range(&self, decl: &StructDecl, index: usize) -> Option<FrozenRange> {
        let expr = decl.field_ranges.get(index)?.as_ref()?;
        let (field, ty) = decl.fields.get(index)?;
        if !ty.is_integer() {
            return None;
        }
        let mut view = VerifyState::new();
        view.crate_name = decl.crate_name.clone();
        let mut parts = vec![expr];
        let mut intervals = Vec::new();
        while let Some(node) = parts.pop() {
            if let Some(spec) = node.range_spec() {
                let endpoint = |e| {
                    let value = self.range_endpoint(&view, e, None, true, &mut BTreeSet::new())?;
                    self.in_type_range(&view, &value, ty).then_some(value)
                };
                intervals.push(Interval {
                    lower: endpoint(spec.lower)?,
                    upper: endpoint(spec.upper)?,
                    closed: spec.upper_closed,
                });
            } else if let ExprKind::BinOp(BinOp::And, left, right) = &node.kind {
                parts.extend([right.as_ref(), left.as_ref()]);
            } else {
                return None;
            }
        }
        Some(FrozenRange {
            intervals,
            field: Some(field.clone()),
            ty: ty.clone(),
            source: expr.to_source(),
        })
    }

    pub(crate) fn field_range_errors(&self) -> Vec<word_verify_contracts::ItemIssue> {
        let mut errors = Vec::new();
        for decl in &self.program.structs {
            for (i, predicate) in decl.field_ranges.iter().enumerate() {
                if let Some(expr) = predicate {
                    if self.declared_field_range(decl, i).is_none() {
                        let message = format!("field range `{}` requires constant endpoints in the declared integer type", expr.to_source());
                        errors.push((
                            "E_RANGE_BOUND",
                            decl.name.clone(),
                            decl.crate_name.clone(),
                            expr.span,
                            message,
                        ));
                    }
                }
            }
        }
        errors
    }

    pub(crate) fn field_range(&self, owner: &str, name: &str, field: &str) -> Option<FrozenRange> {
        let decl = self.types.struct_decl(owner, name)?;
        if decl.field_ranges.is_empty() {
            return None;
        }
        let i = decl.fields.iter().position(|(key, _)| key == field)?;
        self.declared_field_range(decl, i)
    }

    pub(crate) fn place_type(&self, st: &VerifyState, expr: &Expr) -> Option<Type> {
        match &expr.kind {
            ExprKind::Var(name) => st.var_types.get(name).cloned(),
            ExprKind::Index(base, _) => match self.place_type(st, base)? {
                Type::Array(elem, _) | Type::NamedArray(elem, _) | Type::Slice(elem) => Some(*elem),
                _ => None,
            },
            ExprKind::FieldAccess(base, field) => self
                .resolve_field_chain_type(&self.place_type(st, base)?, std::slice::from_ref(field)),
            ExprKind::Call { callee, .. } => self
                .view
                .sig_named(&st.crate_name, callee)
                .map(|sig| sig.ret_ty.clone()),
            ExprKind::SpecInt(_) => Some(Type::U64),
            ExprKind::Int(_) => Some(Type::I64),
            ExprKind::Cast(_, ty) => Some(ty.clone()),
            _ => None,
        }
    }

    pub(crate) fn check_indexed_writebacks(
        &mut self,
        call: &UserCall<'_>,
        st: &mut VerifyState,
        post: &Values,
    ) {
        for (param, arg) in call.sig.params.iter().zip(call.cx.args) {
            if param.ownership != Ownership::Inout || field_path(arg).is_some() {
                continue;
            }
            let ExprKind::FieldAccess(base, field) = &arg.kind else {
                continue;
            };
            let Some(Type::Struct(name) | Type::Generic { name, .. }) = self.place_type(st, base)
            else {
                continue;
            };
            if let Some(range) = self.field_range(&st.crate_name, &name, field) {
                self.check_range_value(
                    call.cx.f,
                    st,
                    &range,
                    post.get(&param.name),
                    &arg.span,
                    "E_RANGE_WRITE",
                );
            }
        }
    }

    pub(crate) fn range_at_path(&self, st: &VerifyState, path: &str) -> Option<FrozenRange> {
        let (prefix, field) = path.rsplit_once('.')?;
        match self.resolve_ssa_key_type(st, prefix)? {
            Type::Struct(name) | Type::Generic { name, .. } => {
                self.field_range(&st.crate_name, &name, field)
            }
            _ => None,
        }
    }

    pub(crate) fn assume_field_ranges(
        &self,
        st: &mut VerifyState,
        name: &str,
        prefix: &str,
        ssas: Option<&BTreeMap<String, String>>,
    ) {
        let Some(decl) = self.types.struct_decl(&st.crate_name, name) else {
            return;
        };
        for (i, (field, _)) in decl.fields.iter().enumerate().take(decl.field_ranges.len()) {
            if let Some(range) = self.declared_field_range(decl, i) {
                let key = if prefix.is_empty() {
                    field.clone()
                } else {
                    format!("{prefix}.{field}")
                };
                let value = match ssas {
                    Some(map) => match map.get(&key) {
                        Some(ssa) => LinExpr::var(ssa),
                        None => continue,
                    },
                    None => LinExpr::var(st.current_ssa(&key)),
                };
                st.path_conds.push(range.contains(&value));
            }
        }
    }

    pub(crate) fn freeze_range(
        &mut self,
        f: &FnDecl,
        view: &VerifyState,
        ty: &Type,
        refinement: Option<&Expr>,
        actuals: Option<&Values>,
        initializer: Option<&Stmt>,
    ) -> Option<FrozenRange> {
        let expr = refinement.filter(|e| e.has_range())?;
        let mut pending = vec![expr];
        let mut intervals = Vec::new();
        let mut paths = BTreeSet::new();
        while let Some(node) = pending.pop() {
            if let Some(spec) = node.range_spec() {
                let mut endpoint = |bound: &Expr| {
                    let value = self.range_endpoint(
                        view,
                        bound,
                        actuals,
                        spec.subject == Subject::AliasParam,
                        &mut paths,
                    );
                    if value.is_none() {
                        self.emit_fn_diag(
                            f,
                            "E_RANGE_BOUND",
                            &bound.span,
                            format!(
                                "cannot map range endpoint `{}` to a value",
                                bound.to_source()
                            ),
                            Some(node.to_source()),
                            "bind the endpoint to a known integer before use".into(),
                        );
                    }
                    value
                };
                intervals.push(Interval {
                    lower: endpoint(spec.lower)?,
                    upper: endpoint(spec.upper)?,
                    closed: spec.upper_closed,
                });
            } else if let ExprKind::BinOp(BinOp::And, left, right) = &node.kind {
                pending.extend([right.as_ref(), left.as_ref()]);
            }
        }
        if let Some(stmt) = initializer {
            let mut writes = BTreeSet::new();
            self.collect_stmt_mutations(f, stmt, Some(&self.facts.path), &mut writes);
            if let Some(path) = paths
                .iter()
                .find(|p| writes.iter().any(|w| paths_overlap(p, w)))
            {
                self.emit_fn_diag(
                    f,
                    "E_RANGE_WRITE",
                    &stmt.span,
                    format!("initializer may change range endpoint `{path}`"),
                    Some(expr.to_source()),
                    "evaluate the initializer in a separate binding first".into(),
                );
                return None;
            }
            self.check_contract_opaque_privacy(f, view, &f.ret_ty, expr);
        }
        let range = FrozenRange {
            intervals,
            field: None,
            ty: ty.clone(),
            source: expr.to_source(),
        };
        if let Some(stmt) = initializer {
            if !self.check_range_bounds(f, view, &range, &stmt.span) {
                return None;
            }
        }
        Some(range)
    }

    fn check_range_bounds(
        &mut self,
        f: &FnDecl,
        st: &VerifyState,
        range: &FrozenRange,
        span: &Span,
    ) -> bool {
        for part in &range.intervals {
            for value in [&part.lower, &part.upper] {
                if !self.in_type_range(st, value, &range.ty) {
                    self.emit_fn_diag(
                        f,
                        "E_RANGE_BOUND",
                        span,
                        format!(
                            "cannot prove both endpoints of `{}` fit in `{}`",
                            range.source,
                            range.ty.display()
                        ),
                        Some(range.source.clone()),
                        "constrain both endpoints to the target integer domain".into(),
                    );
                    return false;
                }
            }
        }
        true
    }

    pub(crate) fn check_range_value(
        &mut self,
        f: &FnDecl,
        st: &mut VerifyState,
        range: &FrozenRange,
        value: Option<&LinExpr>,
        span: &Span,
        code: &'static str,
    ) -> bool {
        self.check_range_at(f, st, range, value, (span, code), None)
    }

    fn range_witness<'b>(
        &self,
        call: &'b UserCall<'b>,
        range: &'b FrozenRange,
        value: &'b LinExpr,
    ) -> WitnessBinding<'b>
    where
        'p: 'b,
    {
        if let [Interval {
            lower,
            upper,
            closed: false,
        }] = range.intervals.as_slice()
        {
            if lower.as_const() == Some(0) {
                if let Some(guard) = word_ast::index_guard::resolve(call.sig, |owner, name| {
                    self.types.struct_decl(owner, name)
                }) {
                    return WitnessBinding::SequenceIndex(call, value, upper, guard.upper);
                }
            }
        }
        WitnessBinding::Arguments(call)
    }

    fn check_range_at(
        &mut self,
        f: &FnDecl,
        st: &mut VerifyState,
        range: &FrozenRange,
        value: Option<&LinExpr>,
        (span, code): (&Span, &'static str),
        call: Option<&UserCall<'_>>,
    ) -> bool {
        let Some(value) = value else {
            self.emit_fn_diag(
                f,
                code,
                span,
                format!(
                    "cannot establish range `{}` for an unknown value",
                    range.source
                ),
                Some(range.source.clone()),
                "provide a verifiable value or a stronger contract".into(),
            );
            return false;
        };
        self.check_with_fallback(
            f,
            st,
            &range.contains(value),
            Obligation {
                code,
                span,
                msg: &format!("value may be outside range `{}`", range.source),
                violated: Some(range.source.clone()),
                hint: "guard the value or supply a contract that preserves its range",
            },
            None,
            if matches!(code, "E_POSTCOND_FAIL" | "E_RANGE_WRITE") && call.is_none() {
                let name = if code == "E_POSTCOND_FAIL" {
                    "ret"
                } else {
                    "value"
                };
                Some(match range.fixed_bounds() {
                    Some((lo, hi)) => WitnessBinding::Bounded(name, value, lo, hi),
                    None => WitnessBinding::Operand(name, value),
                })
            } else {
                call.map(|call| self.range_witness(call, range, value))
            },
        )
    }

    pub(crate) fn check_range_assignment(
        &mut self,
        f: &FnDecl,
        st: &mut VerifyState,
        range: &FrozenRange,
        value: Option<&LinExpr>,
        span: &Span,
        source: Option<&Expr>,
    ) -> bool {
        let first = self.diagnostics.len();
        if self.check_range_value(f, st, range, value, span, "E_RANGE_WRITE") {
            return true;
        }
        let suggestion = || {
            let source = source?;
            if self.discovery.in_trial() || source.span.file_id != span.file_id {
                return None;
            }
            match &source.kind {
                ExprKind::Int(_) => {}
                ExprKind::UnOp(UnOp::Neg, inner) if matches!(inner.kind, ExprKind::Int(_)) => {}
                _ => return None,
            }
            let literal = value?.as_const()?;
            let proposed = range.closest_literal(literal)?;
            crate::edits::Written::at(self.sourcemap.as_ref()?, source.span)?
                .literal(literal, proposed)
        };
        let edit = suggestion();
        if let Some(diagnostic) = self.diagnostics[first..]
            .iter_mut()
            .find(|d| d.code == "E_RANGE_WRITE" && d.span == *span)
        {
            diagnostic.edits.extend(edit);
            if let (Some(field), Some(literal), Some(model)) = (
                &range.field,
                value.and_then(LinExpr::as_const),
                &mut diagnostic.counterexample,
            ) {
                model.entry(field.clone()).or_insert(literal);
            }
        }
        false
    }

    pub(crate) fn check_range_write(
        &mut self,
        f: &FnDecl,
        st: &mut VerifyState,
        name: &str,
        value: Option<&LinExpr>,
        span: &Span,
        source: Option<&Expr>,
    ) -> bool {
        let Some(range) = st
            .persistent
            .get(name)
            .cloned()
            .or_else(|| self.range_at_path(st, name))
        else {
            return true;
        };
        self.check_range_assignment(f, st, &range, value, span, source)
    }

    pub(crate) fn check_stored_range(
        &mut self,
        f: &FnDecl,
        st: &mut VerifyState,
        name: &str,
        span: &Span,
    ) -> bool {
        if !name.contains('.') && !st.persistent.contains_key(name) {
            return true;
        }
        let value = LinExpr::var(st.current_ssa(name));
        self.check_range_write(f, st, name, Some(&value), span, None)
    }

    pub(crate) fn join_range(&self, st: &mut VerifyState, name: &str, arms: &[&VerifyState]) {
        if let Some(range) = st.persistent.get(name) {
            if !arms.is_empty()
                && arms.iter().all(|arm| {
                    let value = LinExpr::var(arm.current_ssa(name));
                    self.prove(&arm.path_conds, &range.contains(&value)).is_ok()
                })
            {
                let fact = range.contains(&LinExpr::var(st.current_ssa(name)));
                st.path_conds.push(fact);
            }
        }
    }

    pub(crate) fn enter_param_ranges(&mut self, f: &FnDecl, st: &mut VerifyState) {
        for param in &f.params {
            let Some(ty) = st.var_types.get(&param.name) else {
                continue;
            };
            if let Some(range) = self.freeze_range(f, st, ty, param.refinement.as_ref(), None, None)
            {
                st.path_conds
                    .push(range.contains(&LinExpr::var(&param.name)));
                st.persistent.insert(param.name.clone(), range);
            }
        }
    }

    pub(crate) fn check_entry_ranges(&mut self, f: &FnDecl, st: &mut VerifyState, ret_ty: &Type) {
        for param in &f.params {
            if let Some(range) = st.persistent.get(&param.name) {
                self.check_range_bounds(f, st, range, &param.span);
            }
        }
        if let Some(range) = self.freeze_range(f, st, ret_ty, f.ret_refinement.as_ref(), None, None)
        {
            if self.check_range_bounds(f, st, &range, &f.span) {
                st.result_range = Some(range.into());
            }
        }
    }

    pub(crate) fn call_ranges(
        &mut self,
        call: &UserCall<'_>,
        st: &mut VerifyState,
        subst: &Values,
    ) -> BTreeMap<String, FrozenRange> {
        let f = call.cx.f;
        let sig = call.sig;
        let mut results = BTreeMap::new();
        if !sig
            .params
            .iter()
            .any(|p| p.refinement.as_ref().is_some_and(Expr::has_range))
            && !sig.ret_refinement.as_ref().is_some_and(Expr::has_range)
        {
            return results;
        }
        let imported = matches!(call.cx.target, crate::hir_view::Callee::Direct(id)
            if self.view.program.defs.get(*id).kind == word_hir::DefKind::ExternFn);
        let mut actuals = subst.clone();
        let mut view = VerifyState::new();
        view.crate_name = sig.crate_name.clone();
        for (i, ((p, arg), info)) in sig
            .params
            .iter()
            .zip(call.cx.args)
            .zip(call.cx.arg_infos)
            .enumerate()
        {
            if field_path(arg).is_none() {
                for (field, ssa) in &info.struct_field_ssas {
                    actuals.insert(format!("{}.{field}", p.name), LinExpr::var(ssa));
                }
            }
            let ty = self.resolve_type(&p.ty, &sig.name, &sig.crate_name, &p.span);
            view.var_types.insert(p.name.clone(), ty.clone());
            if let Some(range) =
                self.freeze_range(f, &view, &ty, p.refinement.as_ref(), Some(&actuals), None)
            {
                if !self.check_range_bounds(f, st, &range, &arg.span) {
                    continue;
                }
                if i == 1 && self.model_index_range(call, &view) {
                    let site = crate::hir_view::CheckAt::VecIndex;
                    let span = &call.cx.expr.span;
                    if let Some(value) = actuals.get(&p.name) {
                        self.check_with_fallback(
                            f,
                            st,
                            &range.contains(value),
                            Obligation {
                                code: "E_PRECOND_FAIL",
                                span,
                                msg: "index may be outside its declared bounds",
                                violated: Some(range.source.clone()),
                                hint: "prove 0 <= index < sequence length",
                            },
                            Some(site),
                            Some(self.range_witness(call, &range, value)),
                        );
                        continue;
                    }
                    if self.defer_check(site, span) {
                        continue;
                    }
                }
                if self.check_range_at(
                    f,
                    st,
                    &range,
                    actuals.get(&p.name),
                    (&arg.span, "E_PRECOND_FAIL"),
                    Some(call),
                ) && p.ownership == Ownership::Inout
                    && !imported
                {
                    results.insert(p.name.clone(), range);
                }
            }
        }
        let ret_ty = self.resolve_type(&sig.ret_ty, &sig.name, &sig.crate_name, &sig.span);
        if let Some(range) = self.freeze_range(
            f,
            &view,
            &ret_ty,
            sig.ret_refinement.as_ref(),
            Some(&actuals),
            None,
        ) {
            if self.check_range_bounds(f, st, &range, &call.cx.expr.span) {
                results.insert("ret".into(), range);
            }
        }
        results
    }
}
