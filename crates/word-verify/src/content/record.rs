use super::{access, previous, storage_extent, Column, Subst};
use crate::enum_eq::payload_var;
use crate::quantified::cells;
use crate::state::{single_var, ExprInfo, KeySource, PayloadRecord, VerifyState};
use crate::summary::field_path;
use crate::UnitCx;
use std::collections::BTreeMap;
use word_ast::{BinOp, CollectionKind, Expr, ExprKind, ModelField, Type};
use word_smt::{Formula, LinExpr};
use word_verify_logic::float::Width;

struct Record {
    value: LinExpr,
    fields: BTreeMap<String, LinExpr>,
    key: Option<(Type, String)>,
}

struct KeyPath {
    extent: String,
    storage: Option<String>,
}

impl KeyPath {
    fn hidden(&self, path: &str) -> bool {
        self.extent != path && self.storage.as_ref().is_some_and(|p| path.starts_with(p))
    }
}

fn read(e: &Expr) -> bool {
    access(previous(e).unwrap_or(e)).is_some()
}

fn snapshot_token(value: &LinExpr) -> Option<std::borrow::Cow<'_, str>> {
    single_var(value)
        .map(std::borrow::Cow::Borrowed)
        .or_else(|| value.as_const().map(|n| format!("$const:{n}").into()))
}

pub(crate) fn model_comparison(op: BinOp, left: &Expr, right: &Expr) -> bool {
    matches!(op, BinOp::Eq | BinOp::Ne)
        && [left, right].iter().any(|e| {
            read(e) || matches!(&e.kind, ExprKind::EnumVariant { payload: Some(p), .. } if read(p))
        })
}

impl UnitCx<'_, '_> {
    pub(crate) fn key_model(&self, krate: &str, ty: &Type) -> Option<&ModelField> {
        let (Type::Struct(name) | Type::Generic { name, .. }) = ty else {
            return None;
        };
        let decl = self.types.struct_decl(krate, name)?;
        decl.models
            .iter()
            .find(|m| m.is_key && m.ty.collection_kind() == Some(CollectionKind::Vector))
    }

    pub(crate) fn key_projection(&self, krate: &str, ty: &Type) -> Option<&ModelField> {
        let (Type::Struct(name) | Type::Generic { name, .. }) = ty else {
            return None;
        };
        let decl = self.types.struct_decl(krate, name)?;
        decl.models.iter().find(|m| m.is_key).or_else(|| {
            if !decl.is_opaque || decl.collection_kind() != Some(CollectionKind::Vector) {
                return None;
            }
            decl.models
                .iter()
                .find(|m| !m.is_ghost && m.ty.collection_kind() == Some(CollectionKind::Vector))
        })
    }

    fn record_sequence(&self, krate: &str, ty: &Type) -> Option<&ModelField> {
        self.key_projection(krate, ty)
            .filter(|field| field.ty.collection_kind() == Some(CollectionKind::Vector))
    }

    pub(super) fn scalar_key(
        &self,
        e: &Expr,
        ty: &Type,
        field: &ModelField,
        st: &VerifyState,
        subst: &Subst,
    ) -> Option<LinExpr> {
        let (_, projected) =
            self.contracts()
                .expand_model_chain(&st.crate_name, ty, e, &[&field.name], 0)?;
        self.expr_to_lin(&projected, st, subst)
    }

    pub(crate) fn same_key(
        &self,
        a: &Expr,
        b: &Expr,
        st: &VerifyState,
        subst: &Subst,
    ) -> Option<Formula> {
        let ty = self.place_type(st, a).or_else(|| self.place_type(st, b))?;
        if let Some(model) = self.key_projection(&st.crate_name, &ty) {
            if model.ty.collection_kind().is_none() {
                let project = |e| self.scalar_key(e, &ty, model, st, subst);
                return Some(Formula::eq(project(a)?, project(b)?));
            }
            return self.sequence_equality(a, b, st, subst);
        }
        if matches!(ty, Type::Slice(_) | Type::Array(..)) {
            return self.sequence_equality(a, b, st, subst);
        }
        if matches!(ty, Type::TypeParam(_)) {
            let key = |e| self.map_key(e, st, subst, Some(&ty));
            return Some(Formula::eq(key(a)?, key(b)?));
        }
        if self.is_payload_enum_ty(&ty)
            && self.payload_enum_ctor(a).is_none()
            && self.payload_enum_ctor(b).is_none()
        {
            return self.enum_key(&ty, a, b, st, subst);
        }
        if !self.record_type(&ty) {
            return self.same_value(a, b, st, subst);
        }
        let (name, args) = match &ty {
            Type::Struct(name) => (name, &[][..]),
            Type::Generic { name, args } => (name, args.as_slice()),
            _ => return None,
        };
        if !self.expands(name, args) {
            return None;
        }
        let mut parts = Vec::new();
        for (name, _, _) in self.struct_fields_substituted(name, args)? {
            let field = |base: &Expr| Expr {
                kind: ExprKind::FieldAccess(Box::new(base.clone()), name.clone()),
                span: base.span,
            };
            parts.push(self.same_key(&field(a), &field(b), st, subst)?);
        }
        Some(Formula::And(parts))
    }

    fn key_path(&self, st: &VerifyState, ty: &Type, field: &ModelField) -> Option<KeyPath> {
        let mut view = st.clone();
        view.var_types.insert("$item".into(), ty.clone());
        let (_, expanded) =
            self.resolve_model_path(&view, None, &format!("$item.{}", field.name), field.span)?;
        let raw = storage_extent(&expanded);
        let extent = field_path(raw.unwrap_or(&expanded))?
            .strip_prefix("$item.")?
            .to_owned();
        let storage = raw.map(|_| extent.rfind('.').map_or("", |at| &extent[..=at]).to_owned());
        Some(KeyPath { extent, storage })
    }

    pub(crate) fn sequence_atom(&self, st: &VerifyState, array: &str, n: LinExpr) -> LinExpr {
        let len = crate::numeric::pinned(st, n);
        let alias = single_var(&len).and_then(|id| st.content.get(&format!("$origin:{id}")));
        let len = alias.map_or(len, LinExpr::var);
        self.theory.borrow_mut().sequence_key(array, len)
    }

    pub(crate) fn record_type(&self, ty: &Type) -> bool {
        matches!(ty, Type::Struct(name) | Type::Generic {name,..} if self.structs.contains_key(name))
    }

    pub(crate) fn record_paths(&self, ty: &Type) -> Option<Vec<(String, Type)>> {
        let mut pending = vec![(String::new(), ty.clone())];
        let mut paths = Vec::new();
        while let Some((prefix, ty)) = pending.pop() {
            if !self.record_type(&ty) {
                if matches!(ty, Type::Slice(_)) {
                    paths.push((format!("{prefix}.len"), Type::I64));
                }
                if matches!(ty, Type::Slice(_) | Type::Array(..)) {
                    paths.push((cells(&prefix), ty));
                } else {
                    paths.push((prefix, ty));
                }
                continue;
            }
            let (name, args) = match &ty {
                Type::Struct(n) => (n, &[][..]),
                Type::Generic { name, args } => (name, args.as_slice()),
                _ => return None,
            };
            if !self.expands(name, args) {
                return None;
            }
            for (field, ty, _) in self.ssa_fields(name, args)? {
                let path = if prefix.is_empty() {
                    field
                } else {
                    format!("{prefix}.{field}")
                };
                pending.push((path, ty));
            }
        }
        Some(paths)
    }

    fn record(
        &self,
        ty: &Type,
        st: &VerifyState,
        lookup: impl Fn(&str) -> Option<LinExpr>,
    ) -> Option<Record> {
        if !self.record_type(ty) {
            return None;
        }
        let mut fields = BTreeMap::new();
        let key_path = match self.record_sequence(&st.crate_name, ty) {
            Some(field) => Some(self.key_path(st, ty, field)?),
            None => None,
        };
        for (path, field_ty) in self.record_paths(ty)? {
            if key_path
                .as_ref()
                .is_some_and(|key| key.extent == path || key.hidden(&path))
            {
                continue;
            }
            let mut term = lookup(&path)?;
            if self.is_payload_enum_ty(&field_ty) {
                let key = format!("{path}.$payload");
                let payload = if self.ty_can_carry_slice(&field_ty) {
                    None
                } else {
                    lookup(&key).or_else(|| payload_var(&term))
                };
                fields.insert(key, payload.unwrap_or_else(|| self.opaque_value()));
            }
            if let Some(width) = Width::of(&field_ty) {
                if let Some(float) = single_var(&term).and_then(|id| st.floats.get(id)) {
                    term = crate::float_order::storage_term(float, Some(width))?;
                }
            }
            let origin = single_var(&term).and_then(|id| st.content.get(&format!("$origin:{id}")));
            fields.insert(path, origin.map_or(term, LinExpr::var));
        }
        let mut signature: Vec<_> = fields.values().cloned().collect();
        let mut key = None;
        if let Some(path) = key_path {
            let extent = lookup(&path.extent)?;
            let id = single_var(&extent)?;
            let (array, n) = st.sequence_at(id);
            let value = self.sequence_atom(st, &array, n);
            key = Some((ty.clone(), id.to_owned()));
            fields.insert(path.extent, extent.clone());
            if signature.is_empty() {
                return Some(Record { value, fields, key });
            }
            let origin = st.content.get(&format!("$origin:{id}"));
            signature.push(origin.map_or(extent, LinExpr::var));
            fields.insert("$key".into(), value);
        }
        let snapshot = self.theory.borrow_mut().vector(signature);
        let value = LinExpr::var(format!("$record:{}:{snapshot}", ty.display()));
        Some(Record { value, fields, key })
    }

    fn record_at(&self, e: &Expr, st: &VerifyState, subst: &Subst) -> Option<Record> {
        if let ExprKind::StructLit {
            name,
            fields,
            type_args,
        } = &e.kind
        {
            let ty = if type_args.is_empty() {
                Type::Struct(name.clone())
            } else {
                Type::Generic {
                    name: name.clone(),
                    args: type_args.clone(),
                }
            };
            return self.record(&ty, st, |path| {
                let mut fields = fields;
                let payload = path.strip_suffix(".$payload");
                let mut parts = payload.unwrap_or(path).split('.').peekable();
                while let Some(field) = parts.next() {
                    let (_, value) = fields.iter().find(|(n, _)| n == field)?;
                    if parts.peek().is_none() {
                        if payload.is_some() {
                            let (_, _, arg, _) = self.payload_enum_ctor(value)?;
                            return match arg {
                                None => Some(LinExpr::constant(0)),
                                Some(inner) => self.model_value(inner, st, subst, None),
                            };
                        }
                        if self.payload_enum_ctor(value).is_some() {
                            return self.expr_to_lin(value, st, subst);
                        }
                        return self.model_value(value, st, subst, None);
                    }
                    let ExprKind::StructLit { fields: nested, .. } = &value.kind else {
                        return None;
                    };
                    fields = nested;
                }
                None
            });
        }
        let root = field_path(e)?;
        let ty = self.resolve_ssa_key_type(st, crate::old::old_path(&root).unwrap_or(&root))?;
        self.record(&ty, st, |path| {
            super::ghost::lookup(st, subst, &format!("{root}.{path}"))
        })
    }

    pub(crate) fn projection(&self, token: &LinExpr, path: &str) -> LinExpr {
        self.select(&format!("$field:{path}"), token.clone())
    }

    fn observe_record(&self, st: &mut VerifyState, record: &Record) {
        if let Some((ty, id)) = &record.key {
            let (array, length) = st.sequence_at(id);
            let token = self.sequence_atom(st, &array, length.clone());
            st.key_sources.entry(ty.clone()).or_default().insert(
                id.clone(),
                KeySource {
                    guard: Formula::True,
                    token,
                    array,
                    length,
                },
            );
        }
        let token = snapshot_token(&record.value);
        for (path, value) in &record.fields {
            if let (Some(token), Some(id)) = (&token, single_var(value)) {
                if st.sequences.contains_key(id) {
                    st.content
                        .insert(format!("$snapshot:{token}:{path}"), id.to_owned());
                }
            }
            let field = self.projection(&record.value, path);
            st.path_conds.push(Formula::eq(field, value.clone()));
        }
    }

    pub(crate) fn restore_result_key(
        &self,
        st: &mut VerifyState,
        ty: &Type,
        fields: &BTreeMap<String, String>,
    ) {
        if !st.key_sources.contains_key(ty) {
            return;
        }
        if let Some(id) = self
            .record_sequence(&st.crate_name, ty)
            .and_then(|key| self.key_path(st, ty, key))
            .and_then(|path| fields.get(&path.extent))
        {
            self.restore_key_sequence(st, ty, id);
        }
    }

    fn restore_key_sequence(&self, st: &mut VerifyState, ty: &Type, id: &str) {
        let Some(sources) = st.key_sources.get(ty) else {
            return;
        };
        if st.sequences.contains_key(id) {
            return;
        }
        let length = LinExpr::var(id);
        if crate::numeric::fixed_int(st, &length) == Some(0) {
            return;
        }
        let initial = Column::Items.array(st, id);
        let token = self.sequence_atom(st, &initial, length.clone());
        let mut array = initial.clone();
        for (origin, source) in sources {
            if origin == id {
                continue;
            }
            let same = Formula::eq(token.clone(), source.token.clone());
            let guard = match &source.guard {
                Formula::True => same,
                active => Formula::And(vec![active.clone(), same]),
            };
            let size = Formula::eq(length.clone(), source.length.clone());
            if matches!(source.guard, Formula::True) && token == source.token
                || sources.len() == 1 && self.prove_internal(&st.path_conds, &guard).is_ok()
            {
                st.path_conds.push(size);
                st.sequences
                    .insert(id.into(), (source.array.clone(), source.length.clone()));
                return;
            }
            array = self.join_sequence(&guard, &source.array, &array);
            st.path_conds
                .push(Formula::Or(vec![Formula::negation(guard), size]));
        }
        if array != initial {
            let merged = self.sequence_atom(st, &array, length.clone());
            st.path_conds.push(Formula::eq(merged, token));
            st.sequences.insert(id.into(), (array, length));
        }
    }

    pub(crate) fn observe_stored_records(
        &self,
        e: &Expr,
        st: &mut VerifyState,
        view: &VerifyState,
        subst: &Subst,
    ) {
        let mut pending = vec![e];
        while let Some(term) = pending.pop() {
            if let ExprKind::EnumVariant {
                payload: Some(value),
                ..
            } = &term.kind
            {
                if let Some(record) = self.record_at(value, view, subst) {
                    self.observe_record(st, &record);
                } else if self
                    .place_type(view, value)
                    .is_some_and(|ty| self.is_payload_enum_ty(&ty))
                {
                    if let Some(tag) = self.expr_to_lin(value, view, subst) {
                        self.observe_enum_value(st, &tag);
                    }
                }
            }
            if let ExprKind::Call { callee, args, .. } = &term.kind {
                let operand = match (callee.as_str(), args.as_slice()) {
                    ("seq_push", [_, value])
                    | (
                        "seq_set" | "map_put" | "map_update_at" | "map_put_if_absent",
                        [_, _, value],
                    ) => Some(value),
                    _ => None,
                };
                if let Some(value) = operand {
                    if let Some(record) = self.record_at(value, view, subst) {
                        self.observe_record(st, &record);
                    }
                }
            }
            pending.extend(crate::own::children(term));
        }
    }

    pub(crate) fn record_payload(
        &self,
        st: &mut VerifyState,
        e: &Expr,
        info: &ExprInfo,
        ty: &Type,
    ) -> Option<LinExpr> {
        let record = if info.struct_field_ssas.is_empty() {
            self.record_at(e, st, &Subst::new())?
        } else {
            self.record(ty, st, |path| {
                info.struct_field_ssas.get(path).map(LinExpr::var)
            })?
        };
        self.observe_record(st, &record);
        Some(record.value)
    }

    pub(crate) fn bind_record_payload(
        &self,
        st: &mut VerifyState,
        root: &str,
        ty: &Type,
        payload: &LinExpr,
    ) {
        if let Some(id) = single_var(payload) {
            let prefix = format!("{root}.");
            let fields = st
                .ssa_map
                .iter()
                .filter_map(|(path, version)| {
                    Some((path.strip_prefix(&prefix)?.to_owned(), version.clone()))
                })
                .collect();
            st.payload_records.insert(
                id.to_owned(),
                PayloadRecord {
                    ty: ty.clone(),
                    fields,
                },
            );
        }
        let Some(record) = self.record(ty, st, |path| {
            st.ssa_map.get(&format!("{root}.{path}")).map(LinExpr::var)
        }) else {
            return;
        };
        st.path_conds
            .push(Formula::eq(record.value.clone(), payload.clone()));
        self.observe_record(st, &record);
        if let Some((_, id)) = &record.key {
            self.restore_key_sequence(st, ty, id);
        }
    }

    pub(crate) fn payload_record_identity(
        &self,
        st: &VerifyState,
        ty: &Type,
        x: &LinExpr,
        y: &LinExpr,
        key: bool,
    ) -> Option<Formula> {
        let left = st.payload_records.get(single_var(x)?)?;
        let right = st.payload_records.get(single_var(y)?)?;
        if &left.ty != ty || &right.ty != ty {
            return None;
        }
        let mut view = st.clone();
        let mut fields = Subst::new();
        let mut operand = |root: &str, record: &PayloadRecord| {
            view.var_types.insert(root.into(), ty.clone());
            for (path, id) in &record.fields {
                fields.insert(format!("{root}.{path}"), LinExpr::var(id));
            }
            Expr {
                kind: ExprKind::Var(root.into()),
                span: word_ast::Span::new(0, 0),
            }
        };
        let a = operand("$left", left);
        let b = operand("$right", right);
        if key {
            self.same_key(&a, &b, &view, &fields)
        } else {
            self.record_identity(&a, &b, &view, &fields)?
        }
    }

    pub(crate) fn model_value(
        &self,
        e: &Expr,
        st: &VerifyState,
        subst: &Subst,
        expected: Option<&Type>,
    ) -> Option<LinExpr> {
        let width = expected.and_then(Width::of);
        if width.is_some() || self.float_operand(e, st, subst) {
            return self.float_storage(e, st, subst, width);
        }
        if read(e) {
            return self.content_lin(e, st, subst);
        }
        if self.payload_enum_ctor(e).is_some()
            || expected.is_some_and(|ty| self.is_payload_enum_ty(ty))
        {
            return self.stored_enum(e, st, subst);
        }
        if matches!(e.kind, ExprKind::Str(_))
            || matches!(expected, Some(Type::Slice(_) | Type::Array(..))) && !read(e)
        {
            let (array, len) = self.sequence_model(e, st, subst)?;
            return Some(self.sequence_atom(st, &array, len));
        }
        if let Some(ty) = field_path(e).and_then(|key| {
            self.resolve_ssa_key_type(st, crate::old::old_path(&key).unwrap_or(&key))
        }) {
            if self.record_type(&ty) {
                return Some(self.record_at(e, st, subst)?.value);
            }
        }
        if matches!(e.kind, ExprKind::StructLit { .. }) {
            return Some(self.record_at(e, st, subst)?.value);
        }
        self.expr_to_lin(e, st, subst)
    }

    pub(crate) fn record_field(
        &self,
        e: &Expr,
        st: &VerifyState,
        subst: &Subst,
    ) -> Option<(Type, LinExpr)> {
        let mut fields = Vec::new();
        let mut base = e;
        while let ExprKind::FieldAccess(parent, name) = &base.kind {
            fields.push(name.clone());
            base = parent;
        }
        if fields.is_empty() || !read(base) {
            return None;
        }
        fields.reverse();
        let ty = self.content_type(base, st, subst)?;
        let token = self.content_lin(base, st, subst)?;
        let mut path = fields.join(".");
        let field_ty = if let Some(field_ty) = self.resolve_field_chain_type(&ty, &fields) {
            field_ty
        } else {
            let mut view = st.clone();
            view.var_types.insert("$item".into(), ty.clone());
            let (field_ty, expanded) =
                self.resolve_model_path(&view, None, &format!("$item.{path}"), e.span)?;
            path = field_path(&expanded)?.strip_prefix("$item.")?.to_owned();
            field_ty
        };
        if let Some(key) = self.record_sequence(&st.crate_name, &ty) {
            if self.key_path(st, &ty, key)?.hidden(&path) {
                return None;
            }
        }
        Some((field_ty, self.projection(&token, &path)))
    }

    pub(crate) fn record_equality(
        &self,
        op: BinOp,
        left: &Expr,
        right: &Expr,
        st: &VerifyState,
        subst: &Subst,
    ) -> Option<Option<(Formula, Formula)>> {
        self.record_comparison(op, left, right, st, subst, false)
    }

    pub(crate) fn record_identity(
        &self,
        left: &Expr,
        right: &Expr,
        st: &VerifyState,
        subst: &Subst,
    ) -> Option<Option<Formula>> {
        self.record_comparison(BinOp::Eq, left, right, st, subst, true)
            .map(|pair| pair.map(|(yes, _)| yes))
    }

    fn record_comparison(
        &self,
        op: BinOp,
        left: &Expr,
        right: &Expr,
        st: &VerifyState,
        subst: &Subst,
        storage: bool,
    ) -> Option<Option<(Formula, Formula)>> {
        if !matches!(op, BinOp::Eq | BinOp::Ne) {
            return None;
        }
        if !read(left) && !read(right) {
            let ty = |e| {
                field_path(e).and_then(|p| {
                    self.resolve_ssa_key_type(st, crate::old::old_path(&p).unwrap_or(&p))
                })
            };
            let a = ty(left)?;
            if ty(right)? != a {
                return None;
            }
            if !self.record_type(&a) {
                return None;
            }
            if !storage {
                self.key_model(&st.crate_name, &a)?;
                if self.equality_fields(&st.crate_name, &a).is_some() {
                    return None;
                }
            }
            let same = || {
                if !storage && self.record_paths(&a)?.iter().any(|(_, ty)| ty.is_float()) {
                    return None;
                }
                let l = self.record_at(left, st, subst)?;
                let r = self.record_at(right, st, subst)?;
                let mut parts = l
                    .fields
                    .into_iter()
                    .filter(|(key, _)| key != "$key")
                    .map(|(key, term)| Some(Formula::eq(term, r.fields.get(&key)?.clone())))
                    .collect::<Option<Vec<_>>>()?;
                let sequence = match &a {
                    Type::Struct(name) | Type::Generic { name, .. } => {
                        self.types
                            .struct_decl(&st.crate_name, name)
                            .and_then(word_ast::StructDecl::collection_kind)
                            == Some(word_ast::CollectionKind::Vector)
                    }
                    _ => false,
                };
                if l.key.is_some() || storage && sequence {
                    parts.push(self.sequence_equality(left, right, st, subst)?);
                }
                let yes = Formula::And(parts);
                let no = Formula::negation(yes.clone());
                Some(if op == BinOp::Eq {
                    (yes, no)
                } else {
                    (no, yes)
                })
            };
            return Some(same());
        }
        let (read_side, other) = [(left, right), (right, left)]
            .into_iter()
            .find(|(e, _)| read(e))?;
        let ty = self.content_type(read_side, st, subst)?;
        if !self.record_type(&ty) {
            return None;
        }
        let equality = || {
            let value = self.content_lin(read_side, st, subst)?;
            let mut parts = Vec::new();
            if !storage {
                let paths = self.record_paths(&ty)?;
                if paths.iter().any(|(_, field)| field.is_float()) {
                    let other = if read(other) {
                        let token = self.content_lin(other, st, subst)?;
                        paths
                            .iter()
                            .map(|(path, _)| (path.clone(), self.projection(&token, path)))
                            .collect()
                    } else {
                        self.record_at(other, st, subst)?.fields
                    };
                    for (path, field) in paths {
                        let a = self.projection(&value, &path);
                        let b = other.get(&path)?;
                        if let Some(width) = Width::of(&field) {
                            let number = |term: &LinExpr| {
                                if let Some(bits) = term.as_const() {
                                    Some(crate::float_order::FloatValue::Constant(
                                        f64::from_bits(bits.try_into().ok()?),
                                        width,
                                    ))
                                } else {
                                    Some(crate::float_order::FloatValue::Symbol(
                                        single_var(term)?.to_owned(),
                                        Some(width),
                                    ))
                                }
                            };
                            parts.push(crate::float_order::compare(
                                BinOp::Eq,
                                &number(&a)?,
                                &number(b)?,
                            )?);
                        } else if field.is_integer() || matches!(field, Type::Bool) {
                            parts.push(Formula::eq(a, b.clone()));
                        } else {
                            return None;
                        }
                    }
                    let same = Formula::And(parts);
                    let not = Formula::negation(same.clone());
                    return Some(if op == BinOp::Eq {
                        (same, not)
                    } else {
                        (not, same)
                    });
                }
            }
            if read(other) {
                parts.push(Formula::eq(value, self.content_lin(other, st, subst)?));
            } else {
                let record = self.record_at(other, st, subst)?;
                if value != record.value {
                    parts.push(Formula::eq(value.clone(), record.value));
                    for (key, term) in record.fields {
                        parts.push(Formula::eq(self.projection(&value, &key), term));
                    }
                }
            }
            let same = Formula::And(parts);
            let not = Formula::negation(same.clone());
            Some(if op == BinOp::Eq {
                (same, not)
            } else {
                (not, same)
            })
        };
        Some(equality())
    }
}

mod slot;
pub(crate) use slot::Slot;

#[cfg(test)]
mod tests;
