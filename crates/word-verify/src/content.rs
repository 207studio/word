mod ghost;
mod record;
pub(crate) use record::model_comparison;
pub(crate) use record::Slot;
mod relation;
mod state;
use crate::old::old_path;
use crate::state::VerifyState;
use crate::summary::field_path;
use crate::UnitCx;
pub(crate) use relation::trusted_clause;
use std::collections::HashMap;
use word_ast::{Expr, ExprKind, SpecRead, Type};
use word_smt::{Formula, LinExpr};

type Subst = HashMap<String, LinExpr>;

pub(crate) const ENTRY_ONLY: &str = "$entry";

pub(crate) fn entry_bindings(subst: &Subst) -> Option<Subst> {
    let mut entry = Subst::from([(ENTRY_ONLY.into(), LinExpr::constant(1))]);
    for (key, value) in subst {
        if let Some(name) = old_path(key) {
            entry.insert(name.into(), value.clone());
        }
    }
    for name in subst.keys().filter_map(|key| key.strip_prefix("$binder:")) {
        entry.insert(name.into(), subst.get(name)?.clone());
    }
    Some(entry)
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Column {
    Items,
    Present,
    Values,
}

impl Column {
    fn key(self, version: &str) -> String {
        let prefix = match self {
            Self::Items => "$items",
            Self::Present => "$present",
            Self::Values => "$values",
        };
        format!("{prefix}:{version}")
    }

    fn array(self, st: &VerifyState, version: &str) -> String {
        let key = self.key(version);
        if let Some(array) = st.content.get(&key) {
            return array.clone();
        }
        if self == Column::Present
            && crate::numeric::pinned(st, LinExpr::var(version)).as_const() == Some(0)
        {
            return "$empty_domain".into();
        }
        st.content
            .get(&format!("$origin:{version}"))
            .map_or(key, |base| self.key(base))
    }
}

pub(crate) fn access(e: &Expr) -> Option<(Column, &Expr, &Expr)> {
    let ExprKind::Call { callee, args, .. } = &e.kind else {
        return None;
    };
    let [receiver, index] = args.as_slice() else {
        return None;
    };
    let column = match SpecRead::parse(callee)? {
        SpecRead::Sequence => Column::Items,
        SpecRead::Membership => Column::Present,
        SpecRead::Value | SpecRead::CheckedValue => Column::Values,
    };
    Some((column, receiver, index))
}

fn previous(e: &Expr) -> Option<&Expr> {
    if let ExprKind::Call { callee, args, .. } = &e.kind {
        if let ("old", [inner]) = (callee.as_str(), args.as_slice()) {
            return Some(inner);
        }
    }
    None
}

pub(crate) fn is_membership(e: &Expr) -> bool {
    matches!(
        access(previous(e).unwrap_or(e)),
        Some((Column::Present, ..))
    )
}

impl UnitCx<'_, '_> {
    fn map_read(&self, st: &VerifyState, mut array: String, key: LinExpr) -> LinExpr {
        let last = |array: &str| self.theory.borrow().last_store(array);
        while let Some((base, written, value)) = last(&array) {
            if written == key {
                return value;
            }
            let mut source = base.clone();
            while let Some((parent, index, _)) = last(&source) {
                if index != written {
                    break;
                }
                source = parent;
            }
            let distinct = Formula::ne(written.clone(), key.clone());
            if !(written.as_const().is_some() && key.as_const().is_some()
                || st
                    .path_conds
                    .iter()
                    .any(|fact| crate::prove::same_formula(fact, &distinct)))
            {
                let mut cursor = source.clone();
                while let Some((parent, index, prior)) = last(&cursor) {
                    if prior != value {
                        break;
                    }
                    if index == key {
                        return value;
                    }
                    cursor = parent;
                }
                if source != base {
                    array = self.store(&source, written, value);
                }
                break;
            }
            array = source;
        }
        self.select(&array, key)
    }

    pub(crate) fn content_lin(&self, e: &Expr, st: &VerifyState, subst: &Subst) -> Option<LinExpr> {
        if let Some(inner) = previous(e) {
            return self.content_lin(inner, st, &entry_bindings(subst)?);
        }
        if let ExprKind::Call { callee, args, .. } = &e.kind {
            if let [base] = args.as_slice() {
                match callee.as_str() {
                    "seq_len" => return Some(self.sequence_model(base, st, subst)?.1),
                    "map_len_spec" => return Some(self.map_model(base, st, subst)?.len),
                    _ => {}
                }
            }
        }
        let (column, receiver, index) = access(e)?;
        if column == Column::Items {
            let (array, len) = self.sequence_model(receiver, st, subst)?;
            let index = self.position(index, &len, false, st, subst)?;
            return Some(self.map_read(st, array, index));
        }
        let types = self.model_arguments(receiver, st, subst);
        let map = self.typed_map(receiver, st, subst, &types)?;
        let key = self.map_key(index, st, subst, types.first())?;
        let has = self.map_read(st, map.domain, key.clone());
        if column == Column::Present {
            return Some(has);
        }
        if matches!(&e.kind, ExprKind::Call {callee,..} if SpecRead::parse(callee)==Some(SpecRead::CheckedValue))
        {
            self.prove(&st.path_conds, &Formula::eq(has, LinExpr::constant(1)))
                .ok()?;
        }
        Some(self.map_read(st, map.values, key))
    }

    pub(crate) fn content_type(&self, e: &Expr, st: &VerifyState, subst: &Subst) -> Option<Type> {
        let e = previous(e).unwrap_or(e);
        if let ExprKind::Call { callee, .. } = &e.kind {
            if matches!(callee.as_str(), "seq_len" | "map_len_spec") {
                return Some(Type::I64);
            }
        }
        let (column, base, _) = access(e)?;
        if column == Column::Present {
            return Some(Type::Bool);
        }
        self.model_arguments(base, st, subst).pop()
    }

    fn model_arguments(&self, mut base: &Expr, st: &VerifyState, subst: &Subst) -> Vec<Type> {
        let mut items = &[][..];
        while let ExprKind::Call { callee, args, .. } = &base.kind {
            match (callee.as_str(), args.as_slice()) {
                ("seq_push" | "seq_set", [next, .., value]) => {
                    items = std::slice::from_ref(value);
                    base = next;
                }
                ("map_put" | "map_put_if_absent" | "map_update_at", [next, _, _]) => {
                    items = &args[1..];
                    base = next;
                }
                ("seq_view" | "seq_pop" | "seq_swap" | "map_del" | "old", [next, ..]) => {
                    base = next
                }
                ("seq_empty" | "map_empty", []) => {
                    return items
                        .iter()
                        .map(|value| {
                            if let Some(ty) = self.content_type(value, st, subst) {
                                return ty;
                            }
                            if self.is_bool_expr(value, st, subst) {
                                return Type::Bool;
                            }
                            if self.float_operand(value, st, subst) {
                                return match self
                                    .float_value(value, st, subst)
                                    .and_then(|v| v.width())
                                {
                                    Some(word_verify_logic::float::Width::Single) => Type::F32,
                                    _ => Type::F64,
                                };
                            }
                            self.place_type(st, value).unwrap_or(Type::Infer)
                        })
                        .collect();
                }
                _ if access(base).is_some() => {
                    return match self.nested_model(base, st, subst) {
                        Some((Type::Generic { args, .. }, _)) => args,
                        _ => Vec::new(),
                    }
                }
                _ => return Vec::new(),
            }
        }
        match self.model_type(st, base) {
            Some(Type::Slice(t) | Type::Array(t, _)) => vec![*t],
            Some(Type::Generic { args, .. }) => args,
            _ => Vec::new(),
        }
    }

    pub(crate) fn boolean_content(&self, e: &Expr, st: &VerifyState, subst: &Subst) -> bool {
        self.content_type(e, st, subst) == Some(Type::Bool)
    }

    pub(crate) fn forget_projected_contents(
        &self,
        st: &mut VerifyState,
        root: &str,
        projected: &Type,
    ) {
        if self.resolve_ssa_key_type(st, root).as_ref() == Some(projected) {
            match projected {
                Type::Struct(name) => self.havoc_struct_fields(st, root, name, 0),
                Type::Generic { name, args } => {
                    self.havoc_struct_fields_generic(st, root, name, args, 0)
                }
                _ => {}
            }
            return;
        }
        let prefix = format!("{root}.");
        let mut fields: Vec<_> = st
            .ssa_map
            .keys()
            .filter(|k| k.starts_with(&prefix))
            .filter(|k| self.storage_type(st, k).is_some())
            .cloned()
            .collect();
        fields.sort();
        for key in fields {
            let preserve_len = self
                .resolve_ssa_key_type(st, &key)
                .is_some_and(|ty| ty.is_integer());
            let old = preserve_len.then(|| st.current_ssa(&key));
            let next = st.fresh(&key);
            if let Some(old) = old {
                st.equate(&next, LinExpr::var(&old));
            }
            st.bind_ssa(key, next);
        }
    }

    pub(crate) fn storage_type(&self, st: &VerifyState, key: &str) -> Option<Type> {
        if let Some(ty) = self
            .resolve_ssa_key_type(st, key)
            .filter(|ty| ty.collection_kind().is_some())
        {
            return Some(ty);
        }
        let mut place = key;
        while let Some((parent, _)) = place.rsplit_once('.') {
            let Some(Type::Struct(ref name) | Type::Generic { ref name, .. }) =
                self.resolve_ssa_key_type(st, parent)
            else {
                break;
            };
            if let Some(decl) = self.types.struct_decl(&st.crate_name, name) {
                for model in &decl.models {
                    let path = format!("{parent}.{}", model.name);
                    if model.is_ghost && path == key {
                        return Some(model.ty.clone());
                    }
                    if model.ty.collection_kind().is_none() {
                        continue;
                    }
                    if let Some((ty, e)) = self.resolve_model_path(st, None, &path, model.span) {
                        if storage_extent(&e).and_then(field_path).as_deref() == Some(key) {
                            return Some(ty);
                        }
                    }
                }
            }
            place = parent;
        }
        None
    }
}

fn storage_extent(e: &Expr) -> Option<&Expr> {
    let ExprKind::Call { callee, args, .. } = &e.kind else {
        return None;
    };
    let [length] = args.as_slice() else {
        return None;
    };
    (callee == "trusted_model").then_some(length)
}

#[cfg(test)]
mod tests_quantified;
