mod ghost;
mod table;
mod vector;
use crate::call_user::UserCall;
use crate::enum_eq::payload_var;
use crate::old::old_path;
use crate::state::{single_var, VerifyState};
use crate::summary::field_path;
use crate::UnitCx;
use std::collections::HashMap;
use word_ast::{Expr, ExprKind, FnDecl, Ownership, StmtKind, Type};
use word_smt::{bounded::Range, Formula, LinExpr};

type Subst = HashMap<String, LinExpr>;

pub(crate) const ENTRY_ONLY: &str = "$entry";

fn scalar_type(suffix: &str) -> Option<Type> {
    let ty = match suffix {
        "bool" => Type::Bool,
        "i64" => Type::I64,
        "u8" => Type::U8,
        other => Type::from_contextual_numeric(other)?,
    };
    crate::array_ssa::flat_element(&ty).then_some(ty)
}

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
enum Operation {
    Push,
    Pop,
    Get,
    Set,
    Replace,
    Insert,
    Find,
    Contains,
    Remove,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Column {
    Items,
    Present,
    Values,
}

impl Column {
    fn field(self, receiver: &str) -> String {
        match self {
            Self::Items => format!("{receiver}.buf.init"),
            Self::Present | Self::Values => format!("{receiver}.table.init"),
        }
    }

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
        st.content.get(&key).cloned().unwrap_or(key)
    }
}

pub(crate) fn access(e: &Expr) -> Option<(Column, &Expr, &Expr)> {
    let ExprKind::Call { callee, args, .. } = &e.kind else {
        return None;
    };
    let [receiver, index] = args.as_slice() else {
        return None;
    };
    let column = match callee.as_str() {
        "vec_at" | "std_collections__vec_at" => Column::Items,
        "map_has" => Column::Present,
        "map_value" => Column::Values,
        _ => return None,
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

fn map_length_change(
    length: LinExpr,
    after: &str,
    present: Formula,
    delta: i128,
) -> Option<Formula> {
    let changed = length.checked_add(&LinExpr::constant(delta))?;
    let same = Formula::eq(LinExpr::var(after), length);
    let different = Formula::eq(LinExpr::var(after), changed);
    let unchanged = match present {
        Formula::True => return Some(if delta > 0 { same } else { different }),
        Formula::False => return Some(if delta > 0 { different } else { same }),
        _ if delta < 0 => Formula::negation(present),
        _ => present,
    };
    Some(Formula::Or(vec![
        Formula::And(vec![unchanged.clone(), same]),
        Formula::And(vec![Formula::negation(unchanged), different]),
    ]))
}

impl UnitCx<'_, '_> {
    pub(crate) fn join_map_insert(
        &self,
        st: &mut VerifyState,
        mut arms: [&VerifyState; 2],
        field: &str,
        before: &str,
        mut phi: impl FnMut(&mut VerifyState, [LinExpr; 2]) -> LinExpr,
    ) -> Option<()> {
        let after = st.ssa_map.get(field)?.clone();
        let reverse = arms[0].ssa_map.get(field)? == before;
        if reverse {
            arms.swap(0, 1);
        }
        let [write, other] = arms;
        let version = write.ssa_map.get(field)?;
        let domain = write.content.get(&Column::Present.key(version))?;
        let values = write.content.get(&Column::Values.key(version))?;
        let (array, key, left) = self.theory.borrow().last_store(values)?;
        let (base, written, bit) = self.theory.borrow().last_store(domain)?;
        if written != key
            || bit != LinExpr::constant(1)
            || array != Column::Values.array(st, before)
            || base != self.map_domain(st, before)
        {
            return None;
        }
        let version = other.ssa_map.get(field)?;
        let ordered = |a, b| if reverse { [b, a] } else { [a, b] };
        let (domain, merged) = if version == before {
            if Column::Values.array(other, version) != array
                || self.map_domain(other, version) != base
            {
                return None;
            }
            let has = self.map_read(st, base.clone(), key.clone());
            let old = self.map_read(st, array.clone(), key.clone());
            let present = phi(st, ordered(bit, has));
            let joined = self.store(&base, key.clone(), present);
            let merged = self.store(&array, key.clone(), phi(st, ordered(left, old)));
            let prior = self.theory.borrow().last_store(&base);
            if let Some((_, index, value)) = prior {
                if index != key && value == LinExpr::constant(1) {
                    let updated = self.map_read(write, values.clone(), index.clone());
                    let previous = self.map_read(other, array, index.clone());
                    let retained = phi(st, ordered(updated, previous));
                    st.path_conds
                        .push(Formula::eq(self.select(&joined, index.clone()), value));
                    st.path_conds
                        .push(Formula::eq(self.select(&merged, index), retained));
                }
            }
            (joined, merged)
        } else {
            let other_domain = other.content.get(&Column::Present.key(version))?;
            let other_values = other.content.get(&Column::Values.key(version))?;
            let (source, index, right) = self.theory.borrow().last_store(other_values)?;
            if domain != other_domain || array != source || key != index {
                return None;
            }
            let present = self.map_presence(st, &base, &key);
            let change = map_length_change(LinExpr::var(before), &after, present, 1)?;
            st.path_conds.push(change);
            let merged = self.store(&array, key, phi(st, [left, right]));
            (domain.clone(), merged)
        };
        st.content.insert(Column::Present.key(&after), domain);
        st.content.insert(Column::Values.key(&after), merged);
        Some(())
    }

    fn map_domain(&self, st: &VerifyState, version: &str) -> String {
        let key = Column::Present.key(version);
        if let Some(domain) = st.content.get(&key) {
            return domain.clone();
        }
        let empty = Formula::eq(LinExpr::var(version), LinExpr::constant(0));
        if self.prove(&st.path_conds, &empty).is_ok() {
            return "$empty_domain".into();
        }
        key
    }

    fn map_presence(&self, st: &VerifyState, domain: &str, key: &LinExpr) -> Formula {
        let has = self.map_read(st, domain.to_owned(), key.clone());
        match has.as_const() {
            Some(0) => return Formula::False,
            Some(1) => return Formula::True,
            _ => {}
        }
        if let Some((base, written, bit)) = self.theory.borrow().last_store(domain) {
            if base == "$empty_domain" && bit.as_const() == Some(1) {
                return Formula::eq(key.clone(), written);
            }
        }
        let present = Formula::eq(has, LinExpr::constant(1));
        if st
            .path_conds
            .iter()
            .any(|fact| crate::prove::same_formula(fact, &present))
        {
            Formula::True
        } else {
            present
        }
    }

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
            if self.prove(&st.path_conds, &distinct).is_err() {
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
        if let Some(value) = self.ghost_read(e, st, subst) {
            return Some(value);
        }
        let old = previous(e);
        let (column, receiver, index) = access(old.unwrap_or(e))?;
        let path = field_path(receiver)?;
        let key = column.field(&path);
        let entry;
        let bindings = if old.is_some() {
            entry = entry_bindings(subst)?;
            &entry
        } else {
            subst
        };
        let version = if let Some(value) = bindings.get(&key) {
            single_var(value)?.to_string()
        } else if bindings.contains_key(ENTRY_ONLY) {
            return None;
        } else {
            st.ssa_map.get(&key)?.clone()
        };
        let i = self.expr_to_lin(index, st, bindings)?;
        if column == Column::Items {
            let bounds = Range {
                lower: LinExpr::constant(0),
                upper: LinExpr::var(&version),
                inclusive: false,
            };
            self.prove(&st.path_conds, &bounds.contains(i.clone()))
                .ok()?;
            return Some(self.select(&column.array(st, &version), i));
        }
        let array = if column == Column::Present {
            self.map_domain(st, &version)
        } else {
            column.array(st, &version)
        };
        Some(self.map_read(st, array, i))
    }

    fn projects_buffer_element(&self, sig: &FnDecl, suffix: &str, depth: usize) -> Option<()> {
        if depth > 16 || sig.ret_ownership != Ownership::Inout || sig.body.len() != 1 {
            return None;
        }
        let first = sig
            .params
            .first()
            .filter(|p| p.ownership == Ownership::Inout)?;
        let StmtKind::Return(expr) = &sig.body[0].kind else {
            return None;
        };
        let ExprKind::Call {
            callee,
            args,
            type_args,
        } = &expr.kind
        else {
            return None;
        };
        let ptr = format!("{}{suffix}", first.name);
        let source = field_path(args.first()?)?;
        if callee == crate::own::PLACE {
            return (source == ptr && type_args.as_slice() == std::slice::from_ref(&sig.ret_ty))
                .then_some(());
        }
        let next = self.resolve_callee_sig(sig, callee)?;
        let remaining = ptr.strip_prefix(&source)?;
        if !remaining.starts_with('.') || next.ret_ty != sig.ret_ty {
            return None;
        }
        self.projects_buffer_element(&next, remaining, depth + 1)
    }

    pub(crate) fn forget_projected_contents(
        &self,
        st: &mut VerifyState,
        root: &str,
        call: &UserCall<'_>,
    ) {
        let element_only = call.cx.args.first().and_then(field_path).as_deref() == Some(root)
            && call
                .sig
                .params
                .first()
                .is_some_and(|p| p.ty != call.sig.ret_ty)
            && self
                .projects_buffer_element(call.sig, ".buf.ptr", 0)
                .is_some();
        let prefix = format!("{root}.");
        let mut fields: Vec<_> = st
            .ssa_map
            .iter()
            .filter(|(key, _)| {
                key.starts_with(&prefix)
                    && (key.ends_with(".buf.init") || key.ends_with(".table.init"))
            })
            .map(|(key, version)| (key.clone(), version.clone()))
            .collect();
        fields.sort();
        for (key, version) in fields {
            let fresh = st.fresh(&key);
            if element_only && key == Column::Items.field(root) {
                st.equate(&fresh, LinExpr::var(version));
            }
            st.bind_ssa(key, fresh);
        }
    }

    fn collection_operation(&self, f: &FnDecl) -> Option<Operation> {
        let direct = |sig| {
            self.vector_operation(sig)
                .or_else(|| self.table_operation(sig))
        };
        if f.crate_name != "std-collections" || f.method_name.is_none() {
            return direct(f);
        }
        let [stmt] = f.body.as_slice() else {
            return None;
        };
        let call = match &stmt.kind {
            StmtKind::Return(e) => e,
            StmtKind::Expr(e) if f.ret_ty == Type::Unit => e,
            _ => return None,
        };
        let ExprKind::Call { args, .. } = &call.kind else {
            return None;
        };
        let target = self.resolve_call_sig(f, call)?;
        if target.ret_ty != f.ret_ty
            || target.ret_ownership != f.ret_ownership
            || args.len() != f.params.len()
            || target.params.len() != f.params.len()
            || !f
                .params
                .iter()
                .zip(args)
                .zip(&target.params)
                .all(|((p, a), q)| {
                    vector::var(a, &p.name) && p.ty == q.ty && p.ownership == q.ownership
                })
        {
            return None;
        }
        direct(&target)
    }

    pub(crate) fn model_collection_call(
        &self,
        call: &UserCall<'_>,
        st: &mut VerifyState,
        pre: &Subst,
        post: &Subst,
    ) {
        use Operation::*;
        let Some(first) = call.sig.params.first() else {
            return;
        };
        let raw = self.buffer_element(&call.sig.crate_name, &first.ty);
        let Some(operation) = raw
            .as_ref()
            .and_then(|ty| self.buffer_operation(call.sig, ty))
            .or_else(|| self.collection_operation(call.sig))
        else {
            return;
        };
        let column = match operation {
            Push | Pop | Get | Set | Replace => Column::Items,
            Insert | Find | Contains | Remove => Column::Values,
        };
        let field = if raw.is_some() {
            format!("{}.init", first.name)
        } else {
            column.field(&first.name)
        };
        let Some(before) = pre.get(&field).and_then(single_var) else {
            return;
        };
        let Some(after) = post.get(&field).and_then(single_var) else {
            return;
        };
        if first.ownership == Ownership::Inout && before == after {
            return;
        }
        let arg = |i: usize| call.cx.arg_lins.get(i).cloned().flatten();
        let Some(ret) = post.get("ret") else { return };
        let array = column.array(st, before);
        let length = LinExpr::var(before);
        let select = |key| self.select(&array, key);
        if matches!(operation, Get | Replace | Set) {
            let Some(index) = arg(1) else { return };
            let bounds = Range {
                lower: LinExpr::constant(0),
                upper: length.clone(),
                inclusive: false,
            };
            if self.prove(&st.path_conds, &bounds.contains(index)).is_err() {
                return;
            }
        }
        match operation {
            Push => {
                if let Some(value) = arg(1) {
                    let next = self.store(&array, length, value);
                    st.content
                        .insert(format!("$append:{next}"), before.to_owned());
                    st.content.insert(column.key(after), next);
                }
            }
            Get => {
                if let Some(i) = arg(1) {
                    st.path_conds.push(Formula::eq(ret.clone(), select(i)));
                }
            }
            Replace | Set => {
                if let (Some(i), Some(value)) = (arg(1), arg(2)) {
                    if operation == Replace {
                        st.path_conds
                            .push(Formula::eq(ret.clone(), select(i.clone())));
                    }
                    st.content
                        .insert(column.key(after), self.store(&array, i, value));
                }
            }
            Pop => {
                let Some(index) = length.checked_sub(&LinExpr::constant(1)) else {
                    return;
                };
                let nonempty = Formula::gt(length, LinExpr::constant(0));
                if raw.is_some() {
                    if self.prove(&st.path_conds, &nonempty).is_err() {
                        return;
                    }
                    st.path_conds.push(Formula::eq(ret.clone(), select(index)));
                } else {
                    self.option_result(st, &call.sig.ret_ty, ret, nonempty, select(index));
                }
                st.content.insert(column.key(after), array);
            }
            Insert | Find | Contains | Remove => {
                let Some(key) = arg(1) else { return };
                let domain = self.map_domain(st, before);
                let present = self.map_presence(st, &domain, &key);
                let nonempty = Formula::gt(length.clone(), LinExpr::constant(0));
                match present {
                    Formula::True => st.path_conds.push(nonempty),
                    Formula::False => {}
                    _ => st.path_conds.push(Formula::Or(vec![
                        nonempty,
                        Formula::negation(present.clone()),
                    ])),
                }
                if operation == Contains {
                    if matches!(present, Formula::True | Formula::False) {
                        let bit = i128::from(matches!(present, Formula::True));
                        st.path_conds
                            .push(Formula::eq(ret.clone(), LinExpr::constant(bit)));
                        return;
                    }
                    st.path_conds.push(Formula::Or(vec![
                        Formula::And(vec![
                            present.clone(),
                            Formula::eq(ret.clone(), LinExpr::constant(1)),
                        ]),
                        Formula::And(vec![
                            Formula::negation(present),
                            Formula::eq(ret.clone(), LinExpr::constant(0)),
                        ]),
                    ]));
                    return;
                }
                if matches!(operation, Insert | Remove) {
                    let delta = if operation == Insert { 1 } else { -1 };
                    let Some(change) = map_length_change(length, after, present.clone(), delta)
                    else {
                        return;
                    };
                    st.path_conds.push(change);
                }
                let previous = self.map_read(st, array.clone(), key.clone());
                self.option_result(st, &call.sig.ret_ty, ret, present, previous);
                if matches!(operation, Insert | Remove) {
                    let (bit, value) = if operation == Remove {
                        (0, LinExpr::var(st.fresh("$removed")))
                    } else {
                        let Some(value) = arg(2) else { return };
                        (1, value)
                    };
                    st.content.insert(
                        Column::Present.key(after),
                        self.store(&domain, key.clone(), LinExpr::constant(bit)),
                    );
                    st.content
                        .insert(column.key(after), self.store(&array, key, value));
                }
            }
        }
    }

    fn option_variants(
        &self,
        ty: &Type,
    ) -> Option<(&word_ast::EnumVariantDecl, &word_ast::EnumVariantDecl)> {
        let name = match ty {
            Type::Enum(name) | Type::Generic { name, .. } => name,
            _ => return None,
        };
        let variants = self.enums.get(name)?;
        let some = variants.get("Some")?;
        let none = variants.get("None")?;
        (variants.len() == 2
            && some.payload.is_some()
            && none.payload.is_none()
            && some.discriminant != none.discriminant)
            .then_some((some, none))
    }

    fn option_result(
        &self,
        st: &mut VerifyState,
        ty: &Type,
        ret: &LinExpr,
        present: Formula,
        value: LinExpr,
    ) {
        let (Some((some, none)), Some(payload)) = (self.option_variants(ty), payload_var(ret))
        else {
            return;
        };
        let tag = |n: i64| Formula::eq(ret.clone(), LinExpr::constant(i128::from(n)));
        let some = tag(some.discriminant);
        let none = tag(none.discriminant);
        let payload = Formula::eq(payload, value);
        st.path_conds.push(match present {
            Formula::False => none,
            Formula::True => Formula::And(vec![some, payload]),
            _ => Formula::Or(vec![
                Formula::And(vec![present.clone(), some, payload]),
                Formula::And(vec![Formula::negation(present), none]),
            ]),
        });
    }
}

#[cfg(test)]
mod tests_quantified;
