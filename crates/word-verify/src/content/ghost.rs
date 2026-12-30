use super::{entry_bindings, previous, storage_extent, Column, Subst, ENTRY_ONLY};
use crate::array_ssa::flat_element;
use crate::old::old_path;
use crate::quantified::cells;
use crate::state::{single_var, VerifyState};
use crate::summary::field_path;
use crate::UnitCx;
use word_ast::{BinOp, Expr, ExprKind, FnDecl, Ownership, StmtKind, Type};
use word_smt::{bounded::Range, Formula, LinExpr};

#[derive(Clone, Debug)]
pub(super) struct Map {
    pub(super) domain: String,
    pub(super) values: String,
    pub(super) len: LinExpr,
}

pub(super) fn lookup(st: &VerifyState, subst: &Subst, path: &str) -> Option<LinExpr> {
    if let Some(value) = subst.get(path) {
        return Some(value.clone());
    }
    if subst.contains_key(ENTRY_ONLY)
        || old_path(path).is_some()
        || crate::shapes::hidden_by_truncation(subst, path)
    {
        return None;
    }
    st.ssa_map.get(path).map(LinExpr::var)
}

fn version(st: &VerifyState, subst: &Subst, path: &str) -> Option<String> {
    single_var(&lookup(st, subst, path)?).map(str::to_owned)
}

#[derive(Clone)]
pub(super) struct Location {
    pub(super) ty: Type,
    pub(super) id: String,
}

impl UnitCx<'_, '_> {
    pub(crate) fn returned_slice_cells(
        &self,
        sig: &FnDecl,
        args: &[Expr],
        st: &VerifyState,
        depth: usize,
    ) -> Option<String> {
        if depth >= 8
            || sig.body.len() != 1
            || sig.params.len() != args.len()
            || sig.params.first()?.ownership != Ownership::View
            || sig
                .params
                .iter()
                .skip(1)
                .any(|p| p.ownership != Ownership::Copy || !p.ty.is_integer())
        {
            return None;
        }
        let StmtKind::Return(body) = &sig.body[0].kind else {
            return None;
        };
        let actual = |e: &Expr| {
            if let ExprKind::Int(_) = e.kind {
                return Some(e.clone());
            }
            let path = field_path(e)?;
            let mut fields = path.split('.');
            let root = fields.next()?;
            let at = sig.params.iter().position(|p| p.name == root)?;
            let mut value = args[at].clone();
            for field in fields {
                value = Expr {
                    kind: ExprKind::FieldAccess(Box::new(value), field.into()),
                    span: e.span,
                };
            }
            Some(value)
        };
        let ExprKind::Call {
            callee,
            args: inner,
            ..
        } = &body.kind
        else {
            let source = actual(body)?;
            return st.ssa_map.get(&cells(&field_path(&source)?)).cloned();
        };
        if callee == "mem.slice" {
            if !self
                .cap_policy
                .sealed
                .get(&sig.crate_name)
                .is_some_and(|effects| effects.contains("raw_mem"))
            {
                return None;
            }
            let [ptr, offset, length] = inner.as_slice() else {
                return None;
            };
            let ExprKind::FieldAccess(base, _) = &ptr.kind else {
                return None;
            };
            let offset = match &offset.kind {
                ExprKind::BinOp(BinOp::Mul, index, _) => index,
                _ => offset,
            };
            if actual(offset)?.pattern_integer() != Some(0) {
                return None;
            }
            let source = actual(base)?;
            let (ty, expanded) = self.declared_model(st, &source)?;
            if ty.collection_kind() != Some(word_ast::CollectionKind::Vector)
                || !matches!((&sig.ret_ty, &ty), (Type::Slice(elem), Type::Generic {args, ..}) if args.first() == Some(elem.as_ref()))
                || field_path(storage_extent(&expanded)?)? != field_path(&actual(length)?)?
            {
                return None;
            }
            return self
                .sequence_model(&source, st, &Subst::new())
                .map(|(id, _)| id);
        }
        let forwarded = inner.iter().map(actual).collect::<Option<Vec<_>>>()?;
        let next = self.resolve_call_sig(sig, body)?;
        self.returned_slice_cells(&next, &forwarded, st, depth + 1)
    }

    pub(crate) fn bind_ghost_collection(
        &mut self,
        st: &mut VerifyState,
        name: &str,
        ty: &Type,
        value: &Expr,
    ) -> Option<()> {
        let id = st.fresh(name);
        self.init_ghost(st, &id, ty, value, &Subst::new())?;
        st.var_types.insert(name.into(), ty.clone());
        st.var_ownership.insert(name.into(), Ownership::Copy);
        st.bind_ssa(name.into(), id);
        Some(())
    }

    pub(super) fn declared_model(&self, st: &VerifyState, e: &Expr) -> Option<(Type, Expr)> {
        let path = field_path(e)?;
        let path = old_path(&path).unwrap_or(&path);
        let ty = self.resolve_ssa_key_type(st, path);
        let ret = st.var_types.get("ret");
        let model = |p: &str| self.resolve_model_path(st, ret, p, e.span);
        match ty {
            Some(ty @ (Type::Array(..) | Type::Slice(..))) => Some((ty, e.clone())),
            Some(Type::Generic { name, args }) if matches!(name.as_str(), "Seq" | "Map") => {
                Some((Type::Generic { name, args }, e.clone()))
            }
            Some(Type::Struct(name) | Type::Generic { name, .. }) => {
                let decl = self.types.struct_decl(&st.crate_name, &name)?;
                decl.collection_kind()?;
                let field = decl.models.iter().find(|m| matches!(&m.ty,Type::Generic{name,..} if matches!(name.as_str(),"Seq"|"Map")))?;
                model(&format!("{path}.{}", field.name))
            }
            _ => model(path),
        }
    }

    pub(super) fn model_type(&self, st: &VerifyState, e: &Expr) -> Option<Type> {
        self.declared_model(st, e).map(|(ty, _)| ty)
    }

    pub(super) fn location(&self, e: &Expr, st: &VerifyState, subst: &Subst) -> Option<Location> {
        let (ty, expanded) = self.declared_model(st, e)?;
        let path = field_path(storage_extent(&expanded).unwrap_or(&expanded))?;
        let root = old_path(&path).unwrap_or(&path);
        let entry;
        let binds = if field_path(e).as_deref().and_then(old_path).is_some() {
            entry = entry_bindings(subst)?;
            &entry
        } else {
            subst
        };
        let id = version(st, binds, root)?;
        Some(Location { ty, id })
    }

    pub(super) fn position(
        &self,
        e: &Expr,
        len: &LinExpr,
        inclusive: bool,
        st: &VerifyState,
        subst: &Subst,
    ) -> Option<LinExpr> {
        let index = self.expr_to_lin(e, st, subst)?;
        let range = Range {
            lower: LinExpr::constant(0),
            upper: len.clone(),
            inclusive,
        };
        self.prove(&st.path_conds, &range.contains(index.clone()))
            .ok()?;
        Some(index)
    }

    pub(crate) fn sequence_model(
        &self,
        e: &Expr,
        st: &VerifyState,
        subst: &Subst,
    ) -> Option<(String, LinExpr)> {
        let args = self.model_arguments(e, st, subst);
        self.typed_sequence(e, st, subst, args.last())
    }

    pub(super) fn typed_sequence(
        &self,
        e: &Expr,
        st: &VerifyState,
        subst: &Subst,
        element: Option<&Type>,
    ) -> Option<(String, LinExpr)> {
        if let Some(inner) = previous(e) {
            return self.typed_sequence(inner, st, &entry_bindings(subst)?, element);
        }
        if super::access(e).is_some() {
            return self.nested_sequence(e, st, subst);
        }
        if let Some(id) = self.byte_cells(e) {
            let n = self.theory.borrow().vector_values(&id)?.len();
            return Some((id, LinExpr::constant(n as i128)));
        }
        if let ExprKind::Call { callee, args, .. } = &e.kind {
            if callee == "seq_empty" && args.is_empty() {
                return Some(("$empty_sequence".into(), LinExpr::constant(0)));
            }
            let (base, args) = args.split_first()?;
            let (array, len) = self.typed_sequence(base, st, subst, element)?;
            let pos = |i| self.position(i, &len, false, st, subst);
            let lin = |v| self.model_value(v, st, subst, element);
            let one = LinExpr::constant(1);
            return Some(match (callee.as_str(), args) {
                ("seq_view", []) => (array, len),
                ("seq_view", [n]) => (array, self.position(n, &len, true, st, subst)?),
                ("seq_set", [i, value]) => (self.store(&array, pos(i)?, lin(value)?), len),
                ("seq_swap", [i, j]) => {
                    let (i, j) = (pos(i)?, pos(j)?);
                    if i == j {
                        return Some((array, len));
                    }
                    let (a, b) = (
                        self.select(&array, i.clone()),
                        self.select(&array, j.clone()),
                    );
                    let first = self.store(&array, i, b);
                    (self.store(&first, j, a), len)
                }
                ("seq_push", [value]) => {
                    let next = len.checked_add(&one)?;
                    if !self.in_type_range(st, &next, &Type::I64) {
                        return None;
                    }
                    (self.store(&array, len, lin(value)?), next)
                }
                ("seq_pop", []) => {
                    self.prove(&st.path_conds, &Formula::ge(len.clone(), one.clone()))
                        .ok()?;
                    (array, len.checked_sub(&one)?)
                }
                _ => return None,
            });
        }
        let path = field_path(e)?;
        let root = old_path(&path).unwrap_or(&path);
        let entry;
        let subst = if root != path {
            entry = entry_bindings(subst)?;
            &entry
        } else {
            subst
        };
        let (ty, expanded) = self.declared_model(st, e)?;
        if storage_extent(&expanded).is_none() && matches!(&expanded.kind, ExprKind::Call { .. }) {
            return self.typed_sequence(&expanded, st, subst, element);
        }
        match ty {
            Type::Slice(t) if flat_element(&t) && !st.is_slice_freed(root) => {
                let id = version(st, subst, &cells(root))?;
                let len = lookup(st, subst, &format!("{root}.len"))?;
                Some((id, len))
            }
            Type::Array(t, n) if flat_element(&t) => {
                let source = subst
                    .get(&cells(root))
                    .and_then(single_var)
                    .map(str::to_owned)
                    .or_else(|| {
                        (!subst.contains_key(ENTRY_ONLY) && !subst.contains_key(root))
                            .then(|| self.array_snapshot(st, root))
                            .flatten()
                    })?;
                Some((source, LinExpr::constant(n as i128)))
            }
            Type::Generic { name, args } if name == "Seq" => {
                let model = if path == root {
                    e.clone()
                } else {
                    Expr {
                        kind: ExprKind::Var(root.into()),
                        span: e.span,
                    }
                };
                let id = self.location(&model, st, subst)?.id;
                let (array, len) = st.sequence_at(&id);
                if let Some(elem) = args.first().filter(|t| flat_element(t)) {
                    st.terms
                        .borrow_mut()
                        .record_contract_cells(&array, elem, len.clone());
                }
                Some((array, len))
            }
            _ => None,
        }
    }

    pub(crate) fn choose_value(&self, guard: Formula, yes: LinExpr, no: LinExpr) -> LinExpr {
        if yes == no {
            return yes;
        }
        match guard {
            Formula::True => yes,
            Formula::False => no,
            condition => {
                let mut theory = self.theory.borrow_mut();
                let left = theory.repeat(yes);
                let right = theory.repeat(no);
                let array = theory.ite(condition, &left, &right);
                theory.select(&array, LinExpr::constant(0))
            }
        }
    }

    pub(crate) fn map_key(
        &self,
        e: &Expr,
        st: &VerifyState,
        subst: &Subst,
        expected: Option<&Type>,
    ) -> Option<LinExpr> {
        let ty = field_path(e)
            .and_then(|path| self.resolve_ssa_key_type(st, old_path(&path).unwrap_or(&path)));
        let ty = ty.as_ref().or(expected);
        let projected = match ty {
            Some(ty @ (Type::Struct(_) | Type::Generic { .. })) => {
                match self.key_projection(&st.crate_name, ty) {
                    Some(field) if field.ty.collection_kind().is_none() => {
                        return self.scalar_key(e, ty, field, st, subst)
                    }
                    projection => projection.is_some(),
                }
            }
            Some(Type::Slice(_)) => true,
            _ => matches!(e.kind, ExprKind::Str(_)),
        };
        if projected {
            let (array, len) = self.sequence_model(e, st, subst)?;
            return Some(self.sequence_atom(st, &array, len));
        }
        let value = if let Some(ty) = ty.filter(|t| self.record_type(t) && field_path(e).is_some())
        {
            let (name, args) = match ty {
                Type::Struct(name) => (name, &[][..]),
                Type::Generic { name, args } => (name, args.as_slice()),
                _ => return None,
            };
            if !self.expands(name, args) {
                return None;
            }
            let mut parts = Vec::new();
            for (name, field_ty, _) in self.struct_fields_substituted(name, args)? {
                let field = Expr {
                    kind: ExprKind::FieldAccess(Box::new(e.clone()), name),
                    span: e.span,
                };
                let value = self.map_key(&field, st, subst, Some(&field_ty))?;
                parts.push(crate::numeric::pinned(st, value));
            }
            let id = self.theory.borrow_mut().vector(parts);
            LinExpr::var(format!("$record:{}:{id}", ty.display()))
        } else {
            self.model_value(e, st, subst, expected)?
        };
        if let Some(
            ty @ (Type::Struct(_) | Type::Enum(_) | Type::Generic { .. } | Type::TypeParam(_)),
        ) = ty
        {
            return Some(self.select(&format!("$key:{}", ty.display()), value));
        }
        Some(value)
    }

    pub(super) fn map_model(&self, e: &Expr, st: &VerifyState, subst: &Subst) -> Option<Map> {
        let types = self.model_arguments(e, st, subst);
        self.typed_map(e, st, subst, &types)
    }

    pub(super) fn typed_map(
        &self,
        e: &Expr,
        st: &VerifyState,
        subst: &Subst,
        types: &[Type],
    ) -> Option<Map> {
        if let Some(inner) = previous(e) {
            return self.typed_map(inner, st, &entry_bindings(subst)?, types);
        }
        if let ExprKind::Call { callee, args, .. } = &e.kind {
            if callee == "map_empty" && args.is_empty() {
                return Some(Map {
                    domain: "$empty_domain".into(),
                    values: "$empty_values".into(),
                    len: LinExpr::constant(0),
                });
            }
            let [base, key, rest @ ..] = args.as_slice() else {
                return None;
            };
            let mut map = self.typed_map(base, st, subst, types)?;
            let key = self.map_key(key, st, subst, types.first())?;
            let exists = self.map_read(st, map.domain.clone(), key.clone());
            let guard = match exists.as_const() {
                Some(1) => Formula::True,
                Some(_) => Formula::False,
                None => Formula::eq(exists, LinExpr::constant(1)),
            };
            let bit = match (callee.as_str(), rest) {
                ("map_put" | "map_put_if_absent" | "map_update_at", [v]) => {
                    let mut value = self.model_value(v, st, subst, types.get(1))?;
                    if callee == "map_update_at" {
                        map.values = self.store(&map.values, key, value);
                        return Some(map);
                    }
                    if callee == "map_put_if_absent" {
                        let old = self.map_read(st, map.values.clone(), key.clone());
                        value = self.choose_value(guard.clone(), old, value);
                    }
                    map.values = self.store(&map.values, key.clone(), value);
                    1
                }
                ("map_del", []) => {
                    map.values = self.store(
                        &map.values,
                        key.clone(),
                        self.select("$empty_values", key.clone()),
                    );
                    0
                }
                _ => return None,
            };
            let delta =
                self.choose_value(guard, LinExpr::constant(bit - 1), LinExpr::constant(bit));
            map.len = map.len.checked_add(&delta)?;
            map.domain = self.store(&map.domain, key, LinExpr::constant(bit));
            Some(map)
        } else {
            let Location { ty, id } = self.location(e, st, subst)?;
            if !matches!(ty, Type::Generic{name,..} if name=="Map") {
                return None;
            }
            let len = LinExpr::var(&id);
            let domain = Column::Present.array(st, &id);
            Some(Map {
                domain,
                values: Column::Values.array(st, &id),
                len,
            })
        }
    }
}
