use crate::call_user::UserCall;
use crate::smt_bridge::Obligation;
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
    source: String,
    ty: Type,
}

impl FrozenRange {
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

impl UnitCx<'_, '_> {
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
            self.collect_assigned_vars_deep(f, std::slice::from_ref(stmt), &mut writes);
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
        self.check_obligation(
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
        )
    }

    pub(crate) fn check_range_write(
        &mut self,
        f: &FnDecl,
        st: &mut VerifyState,
        name: &str,
        value: Option<&LinExpr>,
        span: &Span,
    ) -> bool {
        let Some(range) = st.persistent.get(name).cloned() else {
            return true;
        };
        self.check_range_value(f, st, &range, value, span, "E_RANGE_WRITE")
    }

    pub(crate) fn check_stored_range(
        &mut self,
        f: &FnDecl,
        st: &mut VerifyState,
        name: &str,
        span: &Span,
    ) -> bool {
        if !st.persistent.contains_key(name) {
            return true;
        }
        let value = LinExpr::var(st.current_ssa(name));
        self.check_range_write(f, st, name, Some(&value), span)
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

    pub(crate) fn enter_ranges(&mut self, f: &FnDecl, st: &mut VerifyState, ret_ty: &Type) {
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
        for ((p, arg), info) in sig.params.iter().zip(call.cx.args).zip(call.cx.arg_infos) {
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
                if self.check_range_bounds(f, st, &range, &arg.span)
                    && self.check_range_value(
                        f,
                        st,
                        &range,
                        actuals.get(&p.name),
                        &arg.span,
                        "E_PRECOND_FAIL",
                    )
                    && p.ownership == Ownership::Inout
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
