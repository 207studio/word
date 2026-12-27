use super::{entry_bindings, previous, Column, Subst, ENTRY_ONLY};
use crate::array_ssa::{element_key, flat_element};
use crate::old::old_path;
use crate::quantified::cells;
use crate::state::{single_var, VerifyState};
use crate::summary::field_path;
use crate::UnitCx;
use word_ast::{Expr, ExprKind, Ownership, Type};
use word_smt::{bounded::Range, Formula, LinExpr};

struct Map {
    domain: String,
    values: String,
}

fn lookup(st: &VerifyState, subst: &Subst, path: &str) -> Option<LinExpr> {
    if let Some(value) = subst.get(path) {
        return Some(value.clone());
    }
    if subst.contains_key(ENTRY_ONLY) || old_path(path).is_some() {
        return None;
    }
    st.ssa_map.get(path).map(LinExpr::var)
}

fn version(st: &VerifyState, subst: &Subst, path: &str) -> Option<String> {
    single_var(&lookup(st, subst, path)?).map(str::to_owned)
}

impl UnitCx<'_, '_> {
    pub(crate) fn bind_ghost_collection(
        &self,
        st: &mut VerifyState,
        name: &str,
        ty: &Type,
        value: &Expr,
    ) -> Option<()> {
        let Type::Generic { name: kind, args } = ty else {
            return None;
        };
        let subst = Subst::new();
        self.proof_arithmetic(value, st, &subst)?;
        let ssa = st.fresh(name);
        match (kind.as_str(), args.as_slice()) {
            ("Seq", [t]) if flat_element(t) => {
                let (array, length) = self.sequence_model(value, st, &subst)?;
                st.content.insert(Column::Items.key(&ssa), array);
                let len = if let Some(symbol) = single_var(&length) {
                    symbol.to_owned()
                } else {
                    let symbol = st.fresh("$length");
                    st.equate(&symbol, length);
                    symbol
                };
                st.content.insert(format!("$length:{ssa}"), len);
            }
            ("Map", [k, v]) if flat_element(k) && flat_element(v) => {
                let map = self.map_model(value, st, &subst)?;
                st.content.insert(Column::Present.key(&ssa), map.domain);
                st.content.insert(Column::Values.key(&ssa), map.values);
            }
            _ => return None,
        }
        st.var_types.insert(name.into(), ty.clone());
        st.var_ownership.insert(name.into(), Ownership::Copy);
        st.bind_ssa(name.into(), ssa);
        Some(())
    }

    fn position(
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
        if let Some(inner) = previous(e) {
            return self.sequence_model(inner, st, &entry_bindings(subst)?);
        }
        if let ExprKind::Call { callee, args, .. } = &e.kind {
            if callee == "seq_empty" && args.is_empty() {
                return Some(("$empty_sequence".into(), LinExpr::constant(0)));
            }
            let (base, args) = args.split_first()?;
            let (array, len) = self.sequence_model(base, st, subst)?;
            let pos = |i| self.position(i, &len, false, st, subst);
            let lin = |v| self.expr_to_lin(v, st, subst);
            let one = LinExpr::constant(1);
            return Some(match (callee.as_str(), args) {
                ("seq_view", []) => (array, len),
                ("seq_view", [n]) => (array, self.position(n, &len, true, st, subst)?),
                ("seq_set", [i, value]) => (self.store(&array, pos(i)?, lin(value)?), len),
                ("seq_swap", [i, j]) => {
                    let (i, j) = (pos(i)?, pos(j)?);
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
        match self.resolve_ssa_key_type(st, root)? {
            Type::Generic { name, .. } if name == "Seq" => {
                let id = version(st, subst, &path)?;
                let array = st.content.get(&Column::Items.key(&id))?;
                Some((
                    array.clone(),
                    LinExpr::var(st.content.get(&format!("$length:{id}"))?),
                ))
            }
            ty @ (Type::Struct(_) | Type::Generic { .. }) => {
                let key = if self.buffer_element(&st.crate_name, &ty).is_some() {
                    format!("{path}.init")
                } else {
                    self.vector_element(&st.crate_name, &ty)?;
                    Column::Items.field(&path)
                };
                let id = version(st, subst, &key)?;
                Some((Column::Items.array(st, &id), LinExpr::var(id)))
            }
            Type::Slice(t) if flat_element(&t) && !st.is_slice_freed(root) => {
                let id = version(st, subst, &cells(&path))?;
                let len = lookup(st, subst, &format!("{path}.len"))?;
                Some((id, len))
            }
            Type::Array(t, n) if flat_element(&t) => {
                let array = if let Some(id) = subst.get(&cells(&path)) {
                    single_var(id)?.to_owned()
                } else if subst.contains_key(&element_key(&path, 0)) {
                    let values = (0..n)
                        .map(|i| subst.get(&element_key(&path, i)).cloned())
                        .collect::<Option<Vec<_>>>()?;
                    self.theory.borrow_mut().vector(values)
                } else if subst.contains_key(ENTRY_ONLY)
                    || subst.contains_key(&path)
                    || path != root
                {
                    return None;
                } else {
                    self.array_snapshot(st, &path)?
                };
                Some((array, LinExpr::constant(n as i128)))
            }
            _ => None,
        }
    }

    fn map_model(&self, e: &Expr, st: &VerifyState, subst: &Subst) -> Option<Map> {
        if let ExprKind::Call { callee, args, .. } = &e.kind {
            if callee == "map_empty" && args.is_empty() {
                return Some(Map {
                    domain: "$empty_domain".into(),
                    values: "$empty_values".into(),
                });
            }
            let [base, key, rest @ ..] = args.as_slice() else {
                return None;
            };
            let mut map = self.map_model(base, st, subst)?;
            let k = self.expr_to_lin(key, st, subst)?;
            let present = match (callee.as_str(), rest) {
                ("map_put", [value]) => {
                    map.values =
                        self.store(&map.values, k.clone(), self.expr_to_lin(value, st, subst)?);
                    1
                }
                ("map_del", []) => 0,
                _ => return None,
            };
            map.domain = self.store(&map.domain, k, LinExpr::constant(present));
            return Some(map);
        }
        let path = field_path(e)?;
        let id = version(st, subst, &path)?;
        Some(Map {
            domain: st.content.get(&Column::Present.key(&id))?.clone(),
            values: st.content.get(&Column::Values.key(&id))?.clone(),
        })
    }

    pub(super) fn ghost_read(&self, e: &Expr, st: &VerifyState, subst: &Subst) -> Option<LinExpr> {
        let ExprKind::Call { callee, args, .. } = &e.kind else {
            return None;
        };
        match (callee.as_str(), args.as_slice()) {
            ("seq_len", [base]) => Some(self.sequence_model(base, st, subst)?.1),
            ("seq_get", [base, i]) => {
                let (array, len) = self.sequence_model(base, st, subst)?;
                Some(self.select(&array, self.position(i, &len, false, st, subst)?))
            }
            ("map_has" | "map_get", [base, key]) => {
                let map = self.map_model(base, st, subst)?;
                let k = self.expr_to_lin(key, st, subst)?;
                let has = self.select(&map.domain, k.clone());
                if callee == "map_has" {
                    return Some(has);
                }
                self.prove(&st.path_conds, &Formula::eq(has, LinExpr::constant(1)))
                    .ok()?;
                Some(self.select(&map.values, k))
            }
            _ => None,
        }
    }
}

impl UnitCx<'_, '_> {
    pub(crate) fn boolean_content(&self, e: &Expr, st: &VerifyState, subst: &Subst) -> bool {
        let ExprKind::Call { callee, args, .. } = &previous(e).unwrap_or(e).kind else {
            return false;
        };
        let position = match callee.as_str() {
            "seq_get" | "vec_at" | "std_collections__vec_at" => 0,
            "map_get" | "map_value" => 1,
            _ => return false,
        };
        let Some(mut base) = args.first() else {
            return false;
        };
        while let ExprKind::Call { callee, args, .. } = &base.kind {
            match (callee.as_str(), args.as_slice()) {
                ("seq_push", [_, v]) | ("map_put" | "seq_set", [_, _, v]) => {
                    return self.is_bool_expr(v, st, subst)
                }
                ("seq_view" | "seq_pop" | "seq_swap" | "map_del" | "old", [next, ..]) => {
                    base = next
                }
                _ => return false,
            }
        }
        let Some(root) = field_path(base) else {
            return false;
        };
        match self.resolve_ssa_key_type(st, old_path(&root).unwrap_or(&root)) {
            Some(Type::Slice(t) | Type::Array(t, _)) => *t == Type::Bool,
            Some(Type::Generic { args, .. }) => args.get(position) == Some(&Type::Bool),
            Some(ty @ Type::Struct(_)) if position == 0 => {
                self.vector_element(&st.crate_name, &ty)
                    .or_else(|| self.buffer_element(&st.crate_name, &ty))
                    == Some(Type::Bool)
            }
            _ => false,
        }
    }
}
