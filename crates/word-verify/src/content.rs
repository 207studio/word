use crate::call_user::UserCall;
use crate::enum_eq::payload_var;
use crate::old::{bind_old, old_path};
use crate::state::{single_var, VerifyState};
use crate::summary::field_path;
use crate::UnitCx;
use std::collections::HashMap;
use word_ast::{Expr, ExprKind, FnDecl, Ownership, Program, SourceMap, StmtKind, Type};
use word_smt::{bounded::Range, Formula, LinExpr};

type Subst = HashMap<String, LinExpr>;

pub(crate) const ENTRY_ONLY: &str = "$entry";

fn entry_bindings(subst: &Subst) -> Option<Subst> {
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

pub(crate) fn standard_models(program: &Program, sources: &SourceMap) -> bool {
    let source = |owner: &str, expected: &str| {
        program
            .structs
            .iter()
            .find(|s| s.crate_name == owner)
            .is_some_and(|s| {
                sources
                    .snapshot(s.span.file_id)
                    .is_some_and(|snapshot| snapshot.text().as_ref() == expected)
            })
    };
    source(
        "std-collections",
        include_str!("../../../std/word-std/crates/std-collections/src/lib.word"),
    ) && source(
        "std-alloc",
        include_str!("../../../std/word-std/crates/std-alloc/src/lib.word"),
    )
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

pub(crate) fn bind_entry(ens: &Expr, entry: &Subst, subst: &mut Subst) {
    let mut uses = Vec::new();
    word_verify_contracts::old::find_old(ens, &mut uses);
    if uses.iter().any(|e| previous(e).and_then(access).is_some()) {
        for (name, value) in entry {
            bind_old(subst, name, value.clone());
        }
    }
}

impl UnitCx<'_, '_> {
    pub(crate) fn content_lin(&self, e: &Expr, st: &VerifyState, subst: &Subst) -> Option<LinExpr> {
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
        }
        Some(self.select(&column.array(st, &version), i))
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

    pub(crate) fn model_collection_call(
        &self,
        call: &UserCall<'_>,
        st: &mut VerifyState,
        pre: &Subst,
        post: &Subst,
    ) {
        if !self.collection_models || call.sig.crate_name != "std-collections" {
            return;
        }
        let Some(first) = call.sig.params.first() else {
            return;
        };
        let Some(origin) = call
            .sig
            .mono_origin
            .as_deref()
            .unwrap_or(&call.sig.name)
            .strip_prefix("std_collections__")
        else {
            return;
        };
        let (column, key_ty) = match origin {
            "vec_push" | "vec_get" | "vec_set" | "vec_replace" | "vec_pop" => (Column::Items, None),
            "map_insert" | "map_get" | "map_insert_i64" | "map_get_i64" | "map_insert_u64"
            | "map_get_u64" => (Column::Values, call.sig.params.get(1).map(|p| &p.ty)),
            _ => return,
        };
        if key_ty.is_some_and(|t| !matches!(t, Type::I64 | Type::U64)) {
            return;
        }
        let field = column.field(&first.name);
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
        match origin {
            "vec_push" => {
                if let Some(value) = arg(1) {
                    st.content
                        .insert(column.key(after), self.store(&array, length, value));
                }
            }
            "vec_get" => {
                if let Some(i) = arg(1) {
                    st.path_conds.push(Formula::eq(ret.clone(), select(i)));
                }
            }
            "vec_replace" | "vec_set" => {
                if let (Some(i), Some(value)) = (arg(1), arg(2)) {
                    if origin == "vec_replace" {
                        st.path_conds
                            .push(Formula::eq(ret.clone(), select(i.clone())));
                    }
                    st.content
                        .insert(column.key(after), self.store(&array, i, value));
                }
            }
            "vec_pop" => {
                let Some(index) = length.checked_sub(&LinExpr::constant(1)) else {
                    return;
                };
                self.option_result(
                    st,
                    &call.sig.ret_ty,
                    ret,
                    Formula::gt(length, LinExpr::constant(0)),
                    select(index),
                );
                st.content.insert(column.key(after), array);
            }
            _ => {
                let Some(key) = arg(1) else { return };
                let domain = Column::Present.array(st, before);
                let present = Formula::eq(self.select(&domain, key.clone()), LinExpr::constant(1));
                st.path_conds.push(Formula::Or(vec![
                    Formula::gt(length, LinExpr::constant(0)),
                    Formula::negation(present.clone()),
                ]));
                self.option_result(st, &call.sig.ret_ty, ret, present, select(key.clone()));
                if let Some(value) = arg(2) {
                    st.content.insert(
                        Column::Present.key(after),
                        self.store(&domain, key.clone(), LinExpr::constant(1)),
                    );
                    st.content
                        .insert(column.key(after), self.store(&array, key, value));
                }
            }
        }
    }

    fn option_result(
        &self,
        st: &mut VerifyState,
        ty: &Type,
        ret: &LinExpr,
        present: Formula,
        value: LinExpr,
    ) {
        let name = match ty {
            Type::Enum(name) | Type::Generic { name, .. } => name,
            _ => return,
        };
        let Some(variants) = self.enums.get(name) else {
            return;
        };
        let (Some(some), Some(none), Some(payload)) =
            (variants.get("Some"), variants.get("None"), payload_var(ret))
        else {
            return;
        };
        let tag = |n: i64| Formula::eq(ret.clone(), LinExpr::constant(i128::from(n)));
        st.path_conds.push(Formula::Or(vec![
            Formula::And(vec![
                present.clone(),
                tag(some.discriminant),
                Formula::eq(payload, value),
            ]),
            Formula::And(vec![Formula::negation(present), tag(none.discriminant)]),
        ]));
    }
}
