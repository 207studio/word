use super::{Column, Subst};
use crate::state::VerifyState;
use crate::UnitCx;
use std::collections::{BTreeMap, BTreeSet};
use word_ast::{CollectionKind, Expr, FnDecl, Span, Type};
use word_smt::{Formula, LinExpr};

impl UnitCx<'_, '_> {
    pub(crate) fn assign_ghost(
        &mut self,
        f: &FnDecl,
        st: &mut VerifyState,
        name: &str,
        value: &Expr,
        span: &Span,
    ) {
        self.check_contract_opaque_privacy(f, st, &f.ret_ty, value);
        let target = self.resolve_ssa_key_type(st, name).or_else(|| {
            self.resolve_model_path(st, None, name, *span)
                .map(|(ty, _)| ty)
        });
        let Some(ty) = target else {
            self.push_undecidable(f, value);
            return;
        };
        let next = st.fresh(name);
        if self
            .init_ghost(st, &next, &ty, value, &Subst::new())
            .is_none()
        {
            self.push_undecidable(f, value);
            return;
        }
        st.bind_ssa(name.to_string(), next);
        self.prove_invariants_above(f, st, name, "ghost assignment", span);
    }

    pub(super) fn init_ghost(
        &mut self,
        st: &mut VerifyState,
        id: &str,
        ty: &Type,
        value: &Expr,
        subst: &Subst,
    ) -> Option<()> {
        self.checked_proof_arguments(value, st, subst)?;
        if matches!(ty, Type::Generic { .. }) {
            self.observe_stored_records(value, st, &st.clone(), subst);
        }
        match ty {
            Type::Generic { name, args } if name == "Seq" => {
                let (array, len) = self.typed_sequence(value, st, subst, args.first())?;
                st.define(id, crate::confirm::Term::Linear(len.clone()));
                self.definitions
                    .insert(id.to_owned(), Formula::eq(LinExpr::var(id), len.clone()));
                st.sequences.insert(id.into(), (array, len));
            }
            Type::Generic { name, args } if name == "Map" => {
                let map = self.typed_map(value, st, subst, args)?;
                st.equate(id, map.len);
                st.content.insert(Column::Present.key(id), map.domain);
                st.content.insert(Column::Values.key(id), map.values);
            }
            Type::Bool => {
                let meaning = self.bool_meaning_of(value, st, subst)?;
                let result = self.fresh_bool(st, Some(meaning));
                st.assume_bool_range(id);
                st.bind_value(id, &result);
            }
            t if t.is_float() => {
                let float = self.float_value(value, st, subst)?;
                st.declare_float(id, t);
                st.assign_float(id, Some(&float));
            }
            t if t.is_integer() => {
                let term = self.expr_to_lin(value, st, subst)?;
                if !self.in_type_range(st, &term, t) {
                    return None;
                }
                st.bind_value(id, &term);
            }
            _ => return None,
        }
        Some(())
    }

    pub(crate) fn init_ghost_fields(
        &mut self,
        f: &FnDecl,
        st: &mut VerifyState,
        sname: &str,
        out: &mut BTreeMap<String, String>,
    ) {
        let Some(decl) = self.types.struct_decl(&f.crate_name, sname) else {
            return;
        };
        for field in decl.models.iter().filter(|field| field.is_ghost) {
            let subst = out
                .iter()
                .map(|(name, id)| (name.clone(), LinExpr::var(id)))
                .collect();
            let id = st.fresh(&field.name);
            if self
                .init_ghost(st, &id, &field.ty, &field.expr, &subst)
                .is_none()
            {
                self.push_undecidable(f, &field.expr);
            }
            out.insert(field.name.clone(), id);
        }
    }

    pub(crate) fn join_ghost_models(
        &self,
        st: &mut VerifyState,
        arms: [&VerifyState; 2],
        modified: &BTreeSet<String>,
        condition: &Formula,
    ) {
        for (branch, arm) in arms.into_iter().enumerate() {
            for (ty, keys) in &arm.key_sources {
                for (id, source) in keys {
                    if st
                        .key_sources
                        .get(ty)
                        .is_some_and(|known| known.contains_key(id))
                    {
                        continue;
                    }
                    let selected = if branch == 0 {
                        condition.clone()
                    } else {
                        Formula::negation(condition.clone())
                    };
                    let mut source = source.clone();
                    source.guard = Formula::And(vec![selected, source.guard]);
                    st.key_sources
                        .entry(ty.clone())
                        .or_default()
                        .insert(id.clone(), source);
                }
            }
        }
        for field in modified {
            let versions = arms.map(|arm| arm.current_ssa(field));
            let after = st.current_ssa(field);
            let kind = self
                .storage_type(st, field)
                .and_then(|t| t.collection_kind());
            let arrays = [0, 1].map(|i| arms[i].sequences.get(&versions[i]));
            if kind == Some(CollectionKind::Vector) || arrays.iter().any(Option::is_some) {
                let [yes, no] = [0, 1].map(|i| {
                    arrays[i]
                        .map(|(a, _)| a.clone())
                        .unwrap_or_else(|| Column::Items.key(&versions[i]))
                });
                let array = self.join_sequence(condition, &yes, &no);
                st.sequences
                    .insert(after.clone(), (array, LinExpr::var(&after)));
            }
            for column in [Column::Present, Column::Values] {
                if kind != Some(CollectionKind::Map)
                    && [0, 1]
                        .into_iter()
                        .all(|i| !arms[i].content.contains_key(&column.key(&versions[i])))
                {
                    continue;
                }
                let [yes, no] = [0, 1].map(|i| column.array(arms[i], &versions[i]));
                let array = self.join_sequence(condition, &yes, &no);
                st.content.insert(column.key(&after), array);
            }
        }
    }
}

impl VerifyState {
    pub(super) fn sequence_at(&self, id: &str) -> (String, LinExpr) {
        self.sequences
            .get(id)
            .cloned()
            .unwrap_or_else(|| (Column::Items.array(self, id), LinExpr::var(id)))
    }

    pub(crate) fn carry_models(&mut self, to: &str, source: &str) {
        let origin = self
            .content
            .get(&format!("$origin:{source}"))
            .cloned()
            .unwrap_or_else(|| source.to_owned());
        self.content.insert(format!("$origin:{to}"), origin);
        if let Some(snapshot) = self.sequences.get(source).cloned() {
            self.sequences.insert(to.to_owned(), snapshot);
        }
        for column in [Column::Items, Column::Present, Column::Values] {
            if let Some(array) = self.content.get(&column.key(source)).cloned() {
                self.content.insert(column.key(to), array);
            }
        }
    }
}
