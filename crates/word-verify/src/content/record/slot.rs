use super::*;
use crate::call_user::UserCall;
use crate::hir_view::Callee;
use std::rc::Rc;
use word_ast::Ownership;

type Fields = BTreeMap<String, String>;

pub(crate) enum Update {
    Scalar(LinExpr),
    Record(Fields),
    Unknown,
}

#[derive(Debug)]
enum Element {
    Integer,
    Record(Type),
    Opaque,
}

#[derive(Debug)]
pub(crate) struct Slot {
    parent: Option<Rc<Slot>>,
    root: String,
    extent: String,
    fields: Fields,
    element: Element,
    array: String,
    length: LinExpr,
    index: LinExpr,
}

impl Slot {
    pub(crate) fn invalidate(&self, st: &mut VerifyState) {
        let version = st.fresh(&self.root);
        st.equate(&version, self.outer().length.clone());
        st.bind_ssa(self.root.clone(), version);
    }

    fn outer(&self) -> &Self {
        let mut slot = self;
        while let Some(parent) = &slot.parent {
            slot = parent;
        }
        slot
    }
}

impl UnitCx<'_, '_> {
    pub(crate) fn project_slot(
        &self,
        call: &UserCall<'_>,
        st: &VerifyState,
        subst: &Subst,
    ) -> Option<Slot> {
        let Callee::Direct(id) = *call.cx.target else {
            return None;
        };
        let base = call.cx.arg_infos.first()?;
        let ty = &call.sig.ret_ty;
        let element = if self.record_type(ty)
            && self
                .key_model(&call.sig.crate_name, &call.sig.ret_ty)
                .is_none()
        {
            Element::Record(ty.clone())
        } else if base.projection.is_none() {
            return None;
        } else if ty.is_integer() {
            Element::Integer
        } else {
            Element::Opaque
        };
        let extent = self.indexed_extent(id)?;
        let [receiver, position] = call.sig.params.as_slice() else {
            return None;
        };
        let version = single_var(subst.get(&format!("{}.{extent}", receiver.name))?)?;
        let (array, length) = st.sequence_at(version);
        let mut index = subst.get(&position.name)?.clone();
        if let Some(alias) = single_var(&index).and_then(|v| st.terms.borrow().alias_of(v)) {
            if self
                .prove(&st.path_conds, &Formula::eq(index.clone(), alias.clone()))
                .is_ok()
            {
                index = alias;
            }
        }
        let range = word_smt::bounded::Range {
            lower: LinExpr::constant(0),
            upper: length.clone(),
            inclusive: false,
        };
        self.prove(&st.path_conds, &range.contains(index.clone()))
            .ok()?;
        let parent = base.projection.clone();
        let root = if let Some(source) = &parent {
            source.root.clone()
        } else if let Some(path) = field_path(call.cx.args.first()?) {
            format!("{path}.{extent}")
        } else if call.sig.ret_ownership == Ownership::View {
            String::new()
        } else {
            return None;
        };
        Some(Slot {
            parent,
            root,
            extent,
            fields: base.struct_field_ssas.clone(),
            element,
            array,
            length,
            index,
        })
    }

    pub(crate) fn stored_field(
        &self,
        st: &VerifyState,
        version: &str,
        index: LinExpr,
        path: &str,
    ) -> LinExpr {
        let (array, _) = st.sequence_at(version);
        self.projection(&self.map_read(st, array, index), path)
    }

    fn slot_value(&self, st: &VerifyState, array: &str, at: &LinExpr) -> LinExpr {
        let mut name = array.to_owned();
        let last = |id: &str| self.theory.borrow().last_store(id);
        while let Some((base, index, item)) = last(&name) {
            if &index == at
                || self
                    .prove(&st.path_conds, &Formula::eq(index.clone(), at.clone()))
                    .is_ok()
            {
                return item;
            }
            if self
                .prove(&st.path_conds, &Formula::ne(index, at.clone()))
                .is_err()
            {
                break;
            }
            name = base;
        }
        self.map_read(st, array.to_owned(), at.clone())
    }

    pub(in crate::content) fn nested_model(
        &self,
        e: &Expr,
        st: &VerifyState,
        subst: &Subst,
    ) -> Option<(Type, String)> {
        let ty = self.content_type(e, st, subst)?;
        if self.key_model(&st.crate_name, &ty).is_some() {
            return None;
        }
        let mut view = st.clone();
        view.var_types.insert("$item".into(), ty);
        let item = Expr {
            kind: ExprKind::Var("$item".into()),
            span: e.span,
        };
        let (model, expanded) = self.declared_model(&view, &item)?;
        let extent = field_path(storage_extent(&expanded)?)?;
        Some((model, extent.strip_prefix("$item.")?.to_owned()))
    }

    pub(in crate::content) fn nested_sequence(
        &self,
        e: &Expr,
        st: &VerifyState,
        subst: &Subst,
    ) -> Option<(String, LinExpr)> {
        let (Column::Items, receiver, index) = access(e)? else {
            return None;
        };
        let (model, path) = self.nested_model(e, st, subst)?;
        if model.collection_kind() != Some(word_ast::CollectionKind::Vector) {
            return None;
        }
        let (array, len) = self.sequence_model(receiver, st, subst)?;
        let index = self.position(index, &len, false, st, subst)?;
        let value = self.slot_value(st, &array, &index);
        let token = snapshot_token(&value)?;
        if let Some(source) = st.content.get(&format!("$snapshot:{token}:{path}")) {
            return Some(st.sequence_at(source));
        }
        Some((
            format!("$elements:{token}:{path}"),
            self.projection(&value, &path),
        ))
    }

    pub(crate) fn read_slot(&self, st: &mut VerifyState, slot: &Slot, info: &ExprInfo) {
        if matches!(slot.element, Element::Opaque) {
            return;
        }
        let value = self.slot_value(st, &slot.array, &slot.index);
        if matches!(slot.element, Element::Integer) {
            if let Some(result) = &info.lin {
                st.path_conds.push(Formula::eq(result.clone(), value));
            }
            return;
        }
        let index = single_var(&slot.index).and_then(|ssa| {
            st.ssa_map
                .iter()
                .filter(|(_, v)| v.as_str() == ssa)
                .map(|(k, _)| k.clone())
                .min()
        });
        let Element::Record(ty) = &slot.element else {
            return;
        };
        let sequence = self
            .record_sequence(&st.crate_name, ty)
            .and_then(|field| self.key_path(st, ty, field));
        let token = snapshot_token(&value);
        for (path, id) in &info.struct_field_ssas {
            if sequence.as_ref().is_some_and(|key| key.hidden(path)) {
                continue;
            }
            if let Some(key) = &index {
                if slot.parent.is_none() && !slot.root.is_empty() {
                    st.observed_fields
                        .insert((slot.root.clone(), key.clone(), path.clone()));
                }
            }
            let term = self.projection(&value, path);
            st.path_conds.push(Formula::eq(LinExpr::var(id), term));
            if let Some(source) = token
                .as_ref()
                .and_then(|token| st.content.get(&format!("$snapshot:{token}:{path}")))
                .cloned()
            {
                st.carry_models(id, &source);
            } else if let Some(token) = &token {
                st.content
                    .insert(Column::Items.key(id), format!("$elements:{token}:{path}"));
            }
        }
        if sequence.is_some() {
            if let Some(record) = self.record(ty, st, |path| {
                info.struct_field_ssas.get(path).map(LinExpr::var)
            }) {
                st.path_conds.push(Formula::eq(record.value, value));
            }
        }
    }

    pub(crate) fn projected_outputs<'a>(
        &self,
        call: &'a UserCall<'_>,
        st: &mut VerifyState,
        post: &mut Subst,
    ) -> Vec<(&'a Slot, Update)> {
        let mut writes = Vec::new();
        for ((p, info), arg) in call
            .sig
            .params
            .iter()
            .zip(call.cx.arg_infos)
            .zip(call.cx.args)
        {
            if p.ownership != Ownership::Inout || call.sig.ret_ownership != Ownership::Copy {
                continue;
            }
            if !matches!(arg.kind, ExprKind::Call { .. }) {
                continue;
            }
            let update = if p.ty.is_integer() {
                post.get(&p.name).cloned().map(Update::Scalar)
            } else if !info.struct_field_ssas.is_empty() {
                let (name, args) = match &p.ty {
                    Type::Struct(n) => (n, &[][..]),
                    Type::Generic { name, args } => (name, args.as_slice()),
                    _ => continue,
                };
                let fields = self.fresh_struct_ssas_generic(st, &p.name, name, args);
                for (path, id) in &fields {
                    post.insert(format!("{}.{path}", p.name), LinExpr::var(id));
                }
                Some(Update::Record(fields))
            } else {
                None
            };
            if let Some(slot) = info.projection.as_deref() {
                writes.push((slot, update.unwrap_or(Update::Unknown)));
            }
        }
        if writes.len() > 1 {
            let mut multiplicity = BTreeMap::new();
            for (slot, _) in &writes {
                *multiplicity.entry(&slot.root).or_insert(0usize) += 1;
            }
            writes.retain(|(slot, _)| multiplicity[&slot.root] == 1);
        }
        writes
    }

    pub(crate) fn commit_slot(&self, st: &mut VerifyState, mut slot: &Slot, mut update: Update) {
        loop {
            let item = match (&slot.element, update) {
                (Element::Integer, Update::Scalar(value)) => value,
                (Element::Record(ty), Update::Record(fields)) => {
                    let Some(record) =
                        self.record(ty, st, |path| fields.get(path).map(LinExpr::var))
                    else {
                        return;
                    };
                    self.observe_record(st, &record);
                    record.value
                }
                _ => LinExpr::var(st.fresh("$element")),
            };
            let array = self.store(&slot.array, slot.index.clone(), item);
            let version = st.fresh(&slot.extent);
            st.equate(&version, slot.length.clone());
            st.sequences
                .insert(version.clone(), (array, slot.length.clone()));
            let Some(parent) = &slot.parent else {
                st.bind_ssa(slot.root.clone(), version);
                break;
            };
            let mut fields = slot.fields.clone();
            fields.insert(slot.extent.clone(), version);
            update = Update::Record(fields);
            slot = parent;
        }
    }
}
