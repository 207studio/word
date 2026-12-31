use crate::array_ssa::flat_element;
use crate::own::children;
use crate::quantified::cells;
use crate::shapes::type_key;
use crate::smt_bridge::Obligation;
use crate::state::{single_var, VerifyState};
use crate::struct_ssa::RetFields;
use crate::struct_ssa::StructTy;
use crate::summary::{field_path, field_root};
use crate::UnitCx;
use std::collections::{BTreeMap, HashMap};
use word_ast::ast::*;
use word_smt::{Formula, LinExpr};

type InvariantValue<'a> = dyn Fn(&VerifyState, &str) -> Option<LinExpr> + 'a;

mod spec;
pub(crate) use spec::has_definition;

#[cfg(test)]
mod tests;

pub(crate) fn nonzero_guard(e: &Expr) -> Option<(&Expr, &Expr)> {
    let ExprKind::BinOp(BinOp::Or, a, b) = &e.kind else {
        return None;
    };
    let ExprKind::BinOp(left @ (BinOp::Lt | BinOp::Gt), x, zero) = &a.kind else {
        return None;
    };
    let ExprKind::BinOp(right @ (BinOp::Lt | BinOp::Gt), y, other) = &b.kind else {
        return None;
    };
    if left == right
        || zero.pattern_integer() != Some(0)
        || other.pattern_integer() != Some(0)
        || field_path(x)? != field_path(y)?
    {
        return None;
    }
    Some((x, zero))
}

fn join(prefix: &str, field: &str) -> String {
    if prefix.is_empty() {
        field.to_string()
    } else {
        format!("{}.{}", prefix, field)
    }
}

impl<'a> UnitCx<'_, 'a> {
    pub(crate) fn contracts(&self) -> word_verify_contracts::Contracts<'_, 'a> {
        self.view.contracts()
    }

    pub(crate) fn resolve_model_path(
        &self,
        st: &VerifyState,
        ret_ty: Option<&Type>,
        path: &str,
        span: Span,
    ) -> Option<(Type, Expr)> {
        self.contracts()
            .resolve_model_path(&st.crate_name, &st.var_types, ret_ty, path, span)
    }

    pub(crate) fn check_contract_opaque_privacy(
        &mut self,
        f: &FnDecl,
        st: &VerifyState,
        ret_ty: &Type,
        expr: &Expr,
    ) {
        self.check_contract_opaque_privacy_with_v(f, st, ret_ty, None, expr);
    }

    pub(crate) fn check_contract_opaque_privacy_with_v(
        &mut self,
        f: &FnDecl,
        st: &VerifyState,
        ret_ty: &Type,
        v_ty: Option<&Type>,
        expr: &Expr,
    ) {
        let issues = self.contracts().check_privacy(
            f,
            &st.var_types,
            ret_ty,
            v_ty,
            expr,
            word_verify_contracts::privacy::Queries {
                typed: &|e| self.place_type(st, e),
                comparison: &|op, l, r| {
                    if crate::content::model_comparison(op, l.1, r.1)
                        || (matches!(op, BinOp::Eq | BinOp::Ne)
                            && l.0 == r.0
                            && l.0
                                .is_some_and(|ty| self.key_model(&f.crate_name, ty).is_some()))
                    {
                        return None;
                    }
                    if let Some(Err(why)) = self.struct_comparison(&f.crate_name, op, l.0, r.0) {
                        return Some((why.into(), "compare supported fields explicitly"));
                    }
                    self.enum_comparison_error(&f.crate_name, op, l, r, true)
                },
            },
        );
        for issue in issues {
            self.emit_fn_diag(
                f,
                issue.code,
                &issue.span,
                issue.message,
                issue.contract,
                issue.hint,
            );
        }
    }

    fn bind_invariant_paths<'e>(
        &self,
        st: &VerifyState,
        e: &'e Expr,
        paths: &mut BTreeMap<String, Type>,
        bound: &mut Vec<&'e str>,
    ) -> Option<()> {
        if let Some(path) = field_path(e) {
            if bound.contains(&field_root(e)?) {
                return matches!(e.kind, ExprKind::Var(_)).then_some(());
            }
            if let Some(base) = path.strip_suffix(".len") {
                if matches!(self.resolve_ssa_key_type(st, base), Some(Type::Array(..))) {
                    return Some(());
                }
            }
            if let Some(ty) = self.resolve_ssa_key_type(st, &path) {
                if !flat_element(&ty) {
                    return None;
                }
                paths.insert(path, ty);
                return Some(());
            }
            return (matches!(e.kind, ExprKind::Var(_))
                && self.const_value(&st.crate_name, &path).is_some())
            .then_some(());
        }
        match &e.kind {
            ExprKind::Quantifier {
                binder,
                lower,
                upper,
                body,
                ..
            } => {
                self.bind_invariant_paths(st, lower, paths, bound)?;
                self.bind_invariant_paths(st, upper, paths, bound)?;
                bound.push(binder);
                self.bind_invariant_paths(st, body, paths, bound)?;
                bound.pop();
                Some(())
            }
            ExprKind::Index(base, index) => {
                let path = field_path(base)?;
                let ty = self.resolve_ssa_key_type(st, &path)?;
                if bound.contains(&field_root(base)?)
                    || !matches!(&ty, Type::Array(t, _) if flat_element(t))
                {
                    return None;
                }
                paths.insert(cells(&path), ty);
                self.bind_invariant_paths(st, index, paths, bound)
            }
            ExprKind::Call { callee, args, .. } => {
                let (base, rest) = args.split_first()?;
                let path = field_path(base)?;
                let ty = self.resolve_ssa_key_type(st, &path)?;
                if bound.contains(&field_root(base)?) {
                    return None;
                }
                match (callee.as_str(), rest) {
                    ("seq_len", []) if ty.collection_kind() == Some(CollectionKind::Vector) => {}
                    ("map_len_spec", []) if ty.collection_kind() == Some(CollectionKind::Map) => {}
                    (_, [key]) => {
                        let read = SpecRead::parse(callee)?;
                        if SpecRead::model_only(callee)
                            || !flat_element(&read.result(Some(ty.clone()))?)
                        {
                            return None;
                        }
                        self.bind_invariant_paths(st, key, paths, bound)?;
                    }
                    _ => return None,
                }
                paths.insert(path, ty);
                Some(())
            }
            ExprKind::BinOp(..)
            | ExprKind::UnOp(..)
            | ExprKind::Cast(..)
            | ExprKind::Int(_)
            | ExprKind::SpecInt(_)
            | ExprKind::Bool(_) => children(e)
                .into_iter()
                .try_for_each(|c| self.bind_invariant_paths(st, c, paths, bound)),
            _ => None,
        }
    }

    fn invariant_formulas(
        &self,
        st: &mut VerifyState,
        decl: &StructDecl,
        value: Option<&InvariantValue<'_>>,
    ) -> Option<Vec<(Expr, Formula)>> {
        let mut view = st.clone();
        view.crate_name = decl.crate_name.clone();
        view.var_types = Default::default();
        view.ssa_map = Default::default();
        view.var_types.extend(decl.fields.iter().cloned());
        view.var_types.extend(
            decl.models
                .iter()
                .filter(|m| m.is_ghost)
                .map(|m| (m.name.clone(), m.ty.clone())),
        );
        decl.invariants
            .iter()
            .map(|inv| {
                let with_models = self.contracts().expand_decl_models(decl, inv, 0)?;
                let without_calls = self.expand_calls(&with_models, &decl.crate_name, 0)?;
                let expanded = self
                    .contracts()
                    .expand_decl_models(decl, &without_calls, 0)?;
                let mut paths = BTreeMap::new();
                self.bind_invariant_paths(&view, &expanded, &mut paths, &mut Vec::new())?;
                let mut subst = HashMap::new();
                let mut collection = false;
                for (path, ty) in paths {
                    let term = if let Some(value) = value {
                        value(st, &path)?
                    } else {
                        self.assume_range_for_type(st, &ty, &path);
                        LinExpr::var(&path)
                    };
                    if ty == Type::Bool {
                        view.bool_ssas.insert(single_var(&term)?.to_owned());
                    }
                    collection |= matches!(ty, Type::Array(..)) || ty.collection_kind().is_some();
                    subst.insert(path, term);
                }
                view.path_conds = st.path_conds.clone();
                let formula = if collection {
                    self.contract_formula_in(&expanded, st, &mut view, &subst)?
                } else {
                    self.expr_to_formula(&expanded, &view, &subst)?
                };
                Some((inv.clone(), formula))
            })
            .collect()
    }

    fn push_path_invariants(
        &self,
        st: &mut VerifyState,
        prefix: &str,
        sname: &str,
        ssas: Option<&BTreeMap<String, String>>,
    ) {
        self.assume_field_ranges(st, sname, prefix, ssas);
        let Some(decl) = self.contracts().invariant_decl(&st.crate_name, sname) else {
            return;
        };
        let facts = self.invariant_formulas(
            st,
            decl,
            Some(&|st, rel| {
                let path = join(prefix, rel);
                match ssas {
                    Some(map) => map.get(&path).map(LinExpr::var),
                    None => Some(LinExpr::var(st.current_ssa(&path))),
                }
            }),
        );
        if facts.is_none() {
            st.terms.borrow_mut().lose_assumption();
        }
        st.path_conds
            .extend(facts.into_iter().flatten().map(|(_, f)| f));
    }

    pub(crate) fn assume_invariants_at(
        &self,
        st: &mut VerifyState,
        prefix: &str,
        sname: &str,
        _depth: usize,
    ) {
        self.assume_invariants_at_generic(st, prefix, sname, &[]);
    }

    pub(crate) fn assume_invariants_at_generic(
        &self,
        st: &mut VerifyState,
        prefix: &str,
        sname: &str,
        type_args: &[Type],
    ) {
        let mut visiting = Vec::new();
        self.assume_invariants_at_inner(st, prefix, sname, type_args, &mut visiting);
    }

    fn enter_invariant_scope(
        &self,
        sname: &str,
        type_args: &[Type],
        visiting: &mut Vec<String>,
    ) -> bool {
        let key = type_key(sname, type_args);
        let nested = !visiting.is_empty();
        if visiting.contains(&key)
            || (nested
                && !(self.struct_shape(sname, type_args).invariants
                    && self.expands(sname, type_args)))
        {
            return false;
        }
        visiting.push(key);
        true
    }

    fn assume_invariants_at_inner(
        &self,
        st: &mut VerifyState,
        prefix: &str,
        sname: &str,
        type_args: &[Type],
        visiting: &mut Vec<String>,
    ) {
        if !self.enter_invariant_scope(sname, type_args, visiting) {
            return;
        }
        if let Some(fields) = self.struct_fields_substituted(sname, type_args) {
            for (field, ty, _) in fields {
                match &ty {
                    Type::Struct(sub) => {
                        self.assume_invariants_at_inner(
                            st,
                            &join(prefix, &field),
                            sub,
                            &[],
                            visiting,
                        );
                    }
                    Type::Generic { name: sub, args } => {
                        self.assume_invariants_at_inner(
                            st,
                            &join(prefix, &field),
                            sub,
                            args,
                            visiting,
                        );
                    }
                    _ => {}
                }
            }
        }
        self.push_path_invariants(st, prefix, sname, None);
        visiting.pop();
    }

    fn assume_invariants_in_inner(
        &self,
        st: &mut VerifyState,
        sname: &str,
        type_args: &[Type],
        ssas: &BTreeMap<String, String>,
        prefix: &str,
        visiting: &mut Vec<String>,
    ) {
        if !self.enter_invariant_scope(sname, type_args, visiting) {
            return;
        }
        if let Some(fields) = self.struct_fields_substituted(sname, type_args) {
            for (field, ty, _) in fields {
                match &ty {
                    Type::Struct(sub) => {
                        self.assume_invariants_in_inner(
                            st,
                            sub,
                            &[],
                            ssas,
                            &join(prefix, &field),
                            visiting,
                        );
                    }
                    Type::Generic { name: sub, args } => {
                        self.assume_invariants_in_inner(
                            st,
                            sub,
                            args,
                            ssas,
                            &join(prefix, &field),
                            visiting,
                        );
                    }
                    _ => {}
                }
            }
        }
        self.push_path_invariants(st, prefix, sname, Some(ssas));
        visiting.pop();
    }

    pub(crate) fn assume_invariants_of(
        &self,
        st: &mut VerifyState,
        sname: &str,
        ssas: &BTreeMap<String, String>,
    ) {
        self.assume_invariants_of_generic(st, sname, &[], ssas);
    }

    pub(crate) fn assume_invariants_of_generic(
        &self,
        st: &mut VerifyState,
        sname: &str,
        type_args: &[Type],
        ssas: &BTreeMap<String, String>,
    ) {
        let mut visiting = Vec::new();
        self.assume_invariants_in_inner(st, sname, type_args, ssas, "", &mut visiting);
    }

    pub(crate) fn fresh_struct_ssas_generic(
        &self,
        st: &mut VerifyState,
        stem: &str,
        sname: &str,
        type_args: &[Type],
    ) -> BTreeMap<String, String> {
        let mut unused = HashMap::new();
        let mut fields = BTreeMap::new();
        self.create_ret_struct_field_ssas_generic(
            st,
            RetFields {
                ret_var: stem,
                ens_subst: &mut unused,
                out_field_ssas: &mut fields,
            },
            "",
            StructTy {
                name: sname,
                args: type_args,
            },
        );
        self.assume_invariants_of_generic(st, sname, type_args, &fields);
        fields
    }

    pub(crate) fn assume_invariants_along(&self, st: &mut VerifyState, key: &str) {
        let segments: Vec<&str> = key.split('.').collect();
        for end in 1..segments.len() {
            let prefix = segments[..end].join(".");
            match self.resolve_ssa_key_type(st, &prefix) {
                Some(Type::Struct(sname)) | Some(Type::Generic { name: sname, .. }) => {
                    self.push_path_invariants(st, &prefix, &sname, None);
                }
                _ => {}
            }
        }
        match self.resolve_ssa_key_type(st, key) {
            Some(Type::Struct(sname)) => self.assume_invariants_at(st, key, &sname, 0),
            Some(Type::Generic { name: sname, args }) => {
                self.assume_invariants_at_generic(st, key, &sname, &args);
            }
            _ => {}
        }
    }

    pub(crate) fn prove_invariants(
        &mut self,
        f: &FnDecl,
        st: &mut VerifyState,
        sname: &str,
        value: &dyn Fn(&VerifyState, &str) -> Option<LinExpr>,
        what: &str,
        span: &Span,
    ) {
        let Some(decl) = self.contracts().invariant_decl(&f.crate_name, sname) else {
            return;
        };
        let Some(goals) = self.invariant_formulas(st, decl, Some(value)) else {
            self.emit_fn_diag(
                f,
                "E_TYPE_INV",
                span,
                format!(
                    "type invariants of `{}` cannot be established after {}",
                    decl.name, what
                ),
                None,
                "give every field named by the invariant a linear value".to_string(),
            );
            return;
        };
        for (inv, goal) in goals {
            self.check_obligation(
                f,
                st,
                &goal,
                Obligation {
                    code: "E_TYPE_INV",
                    msg: &format!(
                        "type invariant `{}` of `{}` does not hold after {}",
                        inv.to_source(),
                        decl.name,
                        what
                    ),
                    violated: Some(inv.to_source()),
                    span,
                    hint: "keep the invariant true after every statement that touches the struct",
                },
            );
        }
    }

    /// Proves the invariants of every struct that strictly contains the mutated `path`.
    pub(crate) fn prove_invariants_above(
        &mut self,
        f: &FnDecl,
        st: &mut VerifyState,
        path: &str,
        what: &str,
        span: &Span,
    ) {
        let segments: Vec<&str> = path.split('.').collect();
        for end in (1..segments.len()).rev() {
            let prefix = segments[..end].join(".");
            let sname_opt = match self.resolve_ssa_key_type(st, &prefix) {
                Some(Type::Struct(sname)) | Some(Type::Generic { name: sname, .. }) => Some(sname),
                _ => None,
            };
            if let Some(sname) = sname_opt {
                let value = |st: &VerifyState, rel: &str| {
                    Some(LinExpr::var(st.current_ssa(&join(&prefix, rel))))
                };
                self.prove_invariants(f, st, &sname, &value, what, span);
            }
        }
    }

    pub(crate) fn invariant_owner(&self, st: &VerifyState, place: &Expr) -> Option<String> {
        let mut part = place;
        while let ExprKind::FieldAccess(parent, _) | ExprKind::Index(parent, _) = &part.kind {
            if let Some(Type::Struct(name) | Type::Generic { name, .. }) =
                self.place_type(st, parent)
            {
                if self
                    .contracts()
                    .invariant_decl(&st.crate_name, &name)
                    .is_some()
                {
                    return Some(name);
                }
            }
            part = parent;
        }
        None
    }

    pub(crate) fn invariant_item_errors(&self) -> Vec<word_verify_contracts::ItemIssue> {
        self.contracts().invariant_item_errors(|s| {
            self.invariant_formulas(&mut VerifyState::new(), s, None)
                .is_some()
        })
    }
}
