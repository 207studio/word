use std::collections::{BTreeMap, HashMap};
use std::rc::Rc;
use word_ast::ast::Type;
use word_smt::{Formula, LinExpr};

use crate::interval::extract_lin_bounds;
use crate::numeric::pinned;
use crate::prove::formula_vars;
use crate::quantified::cells;
use crate::state::{single_var, ExprInfo, VerifyState};
use crate::UnitCx;

pub(crate) const MAX_PER_KEY_LEN: usize = 16;
pub(crate) const MAX_ELEMENT_JOINS: usize = 4;
const ELEMENT_MARK: &str = ".[";

pub(crate) type Element = (Option<LinExpr>, Option<Type>);

#[derive(Debug, Clone)]
pub(crate) struct ArrayState {
    len: usize,
    elem: Type,
}

pub(crate) fn element_key(array: &str, at: usize) -> String {
    format!("{array}{ELEMENT_MARK}{at}]")
}

pub(crate) fn is_element(key: &str) -> bool {
    key.contains(ELEMENT_MARK)
}

fn element_root(key: &str) -> Option<&str> {
    key.split_once(ELEMENT_MARK).map(|(root, _)| root)
}

pub(crate) fn written_marker(array: &str) -> String {
    format!("{array}{ELEMENT_MARK}]")
}

pub(crate) fn marked_array(key: &str) -> Option<&str> {
    key.strip_suffix(".[]")
}

pub(crate) fn source_name(key: &str) -> String {
    key.replace(ELEMENT_MARK, "[")
}

pub(crate) fn flat_element(ty: &Type) -> bool {
    ty.is_integer() || *ty == Type::Bool
}

fn tracked_shape(ty: &Type) -> Option<(&Type, usize)> {
    match ty {
        Type::Array(elem, len) if flat_element(elem) => Some((elem, *len)),
        _ => None,
    }
}

pub(crate) fn element_of(info: &ExprInfo) -> Element {
    (info.lin.clone(), info.ty.clone())
}

pub(crate) fn repeated_element(element: Element, len: usize) -> Option<Rc<Vec<Element>>> {
    Some(Rc::new(vec![element; usize::from(len != 0)]))
}

pub(crate) fn repeated(info: &ExprInfo, len: usize) -> Option<Rc<Vec<Element>>> {
    repeated_element(element_of(info), len)
}

impl VerifyState {
    pub(crate) fn may_track(&self, name: &str) -> bool {
        self.array_escapes
            .as_ref()
            .is_some_and(|escaped| !escaped.contains(name))
    }

    pub(crate) fn tracked(&self, name: &str) -> Option<&ArrayState> {
        let info = self.arrays.get(name)?;
        matches!(self.var_types.get(name), Some(Type::Array(_, len)) if *len == info.len)
            .then_some(info)
    }

    fn element_keys(&self, name: &str, len: usize) -> Vec<String> {
        (0..len)
            .map(|k| self.current_ssa(&element_key(name, k)))
            .collect()
    }

    pub(crate) fn array_elements(&self, name: &str) -> Option<Rc<Vec<Element>>> {
        let info = self.tracked(name)?;
        if info.len > MAX_PER_KEY_LEN || !self.ssa_map.contains_key(&element_key(name, 0)) {
            return None;
        }
        let keys = self.element_keys(name, info.len);
        Some(Rc::new(
            keys.into_iter()
                .map(|ssa| (Some(LinExpr::var(ssa)), Some(info.elem.clone())))
                .collect(),
        ))
    }

    fn forget_array(&mut self, name: &str) {
        let Some(len) = self.arrays.get(name).map(|info| info.len) else {
            return;
        };
        self.arrays.remove(name);
        for k in 0..len.min(MAX_PER_KEY_LEN) {
            self.ssa_map.remove(&element_key(name, k));
        }
    }

    pub(crate) fn element_type(&self, key: &str) -> Option<Type> {
        self.arrays
            .get(element_root(key)?)
            .map(|info| info.elem.clone())
    }

    pub(crate) fn stale_element(&self, key: &str) -> bool {
        element_root(key).is_some_and(|root| self.tracked(root).is_none())
    }

    pub(crate) fn join_weight(&self, from: usize) -> usize {
        let element_only = |f: &&Formula| {
            let mut vars = Vec::new();
            formula_vars(f, &mut vars);
            !vars.is_empty() && vars.into_iter().all(is_element)
        };
        self.path_conds
            .iter()
            .skip(from)
            .filter(|f| !element_only(f) && !self.proved_by_join_bounds(f))
            .count()
    }

    pub(crate) fn scalar_or_count(&self) -> usize {
        let all = self
            .path_conds
            .iter()
            .filter(|f| matches!(f, Formula::Or(_)))
            .count();
        all.saturating_sub(self.element_joins)
    }

    pub(crate) fn admit_join<'k>(
        &mut self,
        mut merged: impl ExactSizeIterator<Item = &'k str>,
        narrowed: bool,
    ) -> bool {
        if merged.len() == 0 {
            return narrowed && self.scalar_or_count() < 8;
        }
        if merged.any(|key| !is_element(key)) {
            return true;
        }
        let room = self.element_joins < MAX_ELEMENT_JOINS;
        self.element_joins += usize::from(room);
        room
    }

    pub(crate) fn entry_elements(
        &self,
        name: &str,
        entry: &HashMap<String, String>,
        subst: &mut HashMap<String, LinExpr>,
    ) {
        let key = cells(name);
        if self.tracked(name).is_some() {
            if let Some(id) = entry.get(&key) {
                subst.insert(key, LinExpr::var(id));
            }
        }
    }
}

impl<'a> UnitCx<'_, 'a> {
    pub(crate) fn resolve_ssa_key_type(&self, st: &VerifyState, key: &str) -> Option<Type> {
        if let Some(ty) = st.var_types.get(key) {
            return Some(ty.clone());
        }
        if is_element(key) {
            return st.element_type(key);
        }
        if let Some((root, rest)) = key.split_once('.') {
            let root_ty = st.var_types.get(root)?;
            let fields: Vec<String> = rest.split('.').map(String::from).collect();
            self.resolve_field_chain_type(root_ty, &fields)
        } else {
            None
        }
    }

    pub(crate) fn track_array_param(&self, st: &mut VerifyState, name: &str, ty: &Type) {
        let Some((elem, len)) = tracked_shape(ty) else {
            return;
        };
        if !st.may_track(name) {
            return;
        }
        let key = cells(name);
        st.bind_ssa(key.clone(), key);
        st.arrays.insert(
            name.to_string(),
            ArrayState {
                len,
                elem: elem.clone(),
            },
        );
    }

    pub(crate) fn bind_array_value(
        &self,
        st: &mut VerifyState,
        name: &str,
        ty: &Type,
        value: &ExprInfo,
    ) {
        let cached = st.ssa_map.contains_key(&element_key(name, 0));
        st.forget_array(name);
        let Some((elem, len)) = tracked_shape(ty) else {
            return;
        };
        if !st.may_track(name) {
            return;
        }
        let elements = value
            .elements
            .as_deref()
            .filter(|es| es.len() == len || es.len() == 1);
        if len <= MAX_PER_KEY_LEN && (cached || elements.is_some()) {
            let mut pool = BTreeMap::new();
            for k in 0..len {
                let key = element_key(name, k);
                let ssa = self.element_ssa(
                    st,
                    &key,
                    elem,
                    elements.and_then(|es| es.get(k).or_else(|| es.first())),
                    &mut pool,
                );
                st.bind_ssa(key, ssa);
            }
        }
        st.arrays.insert(
            name.to_string(),
            ArrayState {
                len,
                elem: elem.clone(),
            },
        );
    }

    fn element_ssa(
        &self,
        st: &mut VerifyState,
        key: &str,
        elem: &Type,
        value: Option<&Element>,
        pool: &mut BTreeMap<i128, String>,
    ) -> String {
        let held = value.and_then(|(lin, ty)| {
            let lin = lin.as_ref()?;
            let exact = ty.as_ref() == Some(elem);
            if *elem == Type::Bool {
                return (exact && single_var(lin).is_some()).then_some((lin, exact));
            }
            let integral = ty.as_ref().is_some_and(Type::is_integer);
            let fits = exact
                || integral && {
                    let (lo, hi) = elem.int_bounds()?;
                    let range = lin
                        .as_const()
                        .map(|c| (c, c))
                        .or_else(|| extract_lin_bounds(&st.path_conds, lin));
                    range.is_some_and(|(min, max)| min >= lo && max <= hi)
                };
            fits.then_some((lin, exact))
        });
        match held {
            Some((lin, exact)) => {
                if let Some(var) = single_var(lin) {
                    return var.to_string();
                }
                if let Some(c) = lin.as_const() {
                    return pool
                        .entry(c)
                        .or_insert_with(|| {
                            let ssa = st.fresh(key);
                            st.equate(&ssa, LinExpr::constant(c));
                            ssa
                        })
                        .clone();
                }
                let ssa = st.fresh(key);
                st.bind_value(&ssa, lin);
                if exact {
                    self.assume_range_for_type(st, elem, &ssa);
                }
                ssa
            }
            None => {
                let ssa = st.fresh(key);
                self.assume_range_for_type(st, elem, &ssa);
                ssa
            }
        }
    }

    pub(crate) fn havoc_aliases(&self, st: &mut VerifyState, name: &str) {
        let mut visited = std::collections::BTreeSet::new();
        let mut queue = vec![name.to_string()];
        while let Some(root) = queue.pop() {
            if !visited.insert(root.clone()) {
                continue;
            }
            if let Some(peers) = st.array_slice_aliases.get(&root) {
                queue.extend(peers.iter().cloned());
            }
            if root != name {
                self.havoc_array(st, &root);
                st.terms.borrow_mut().disturb(&root);
            }
        }
    }

    pub(crate) fn havoc_array(&self, st: &mut VerifyState, name: &str) {
        if st.tracked(name).is_none() {
            return;
        }
        let key = cells(name);
        let next = st.fresh(&key);
        self.refresh_element_cache(st, name, Some(&next));
        st.bind_ssa(key, next);
    }

    fn refresh_element_cache(&self, st: &mut VerifyState, name: &str, snapshot: Option<&str>) {
        if let Some(info) = st
            .tracked(name)
            .filter(|a| a.len <= MAX_PER_KEY_LEN)
            .cloned()
        {
            for k in 0..info.len {
                let key = element_key(name, k);
                if st.ssa_map.contains_key(&key) {
                    let next = st.fresh(&key);
                    self.assume_range_for_type(st, &info.elem, &next);
                    if let Some(array) = snapshot {
                        st.equate(&next, self.select(array, LinExpr::constant(k as i128)));
                    }
                    st.bind_ssa(key, next);
                }
            }
        }
    }

    pub(crate) fn read_element(
        &self,
        st: &VerifyState,
        name: &str,
        index: &LinExpr,
    ) -> Option<LinExpr> {
        let info = st.tracked(name)?;
        let index = pinned(st, index.clone());
        if let Some(at) = index.as_const() {
            let at = usize::try_from(at).ok().filter(|at| *at < info.len)?;
            return st.ssa_map.get(&element_key(name, at)).map(LinExpr::var);
        }
        let array = self.array_snapshot(st, name)?;
        let (_, written, value) = self.theory.borrow().last_store(&array)?;
        (written == index).then_some(value)
    }

    pub(crate) fn bound_by_elements(&self, st: &mut VerifyState, name: &str, loaded: &LinExpr) {
        let Some(len) = st
            .tracked(name)
            .map(|info| info.len)
            .filter(|len| *len <= MAX_PER_KEY_LEN)
        else {
            return;
        };
        if !st.ssa_map.contains_key(&element_key(name, 0)) {
            return;
        }
        let mut hull: Option<(i128, i128)> = None;
        for key in st.element_keys(name, len) {
            let Some((lo, hi)) = extract_lin_bounds(&st.path_conds, &LinExpr::var(key)) else {
                return;
            };
            hull = Some(hull.map_or((lo, hi), |(a, b)| (a.min(lo), b.max(hi))));
        }
        let Some((lo, hi)) = hull else { return };
        st.path_conds
            .push(Formula::ge(loaded.clone(), LinExpr::constant(lo)));
        st.path_conds
            .push(Formula::le(loaded.clone(), LinExpr::constant(hi)));
    }

    pub(crate) fn write_element(
        &self,
        st: &mut VerifyState,
        name: &str,
        index: Option<&LinExpr>,
        value: &ExprInfo,
    ) {
        let Some((len, elem)) = st.tracked(name).map(|info| (info.len, info.elem.clone())) else {
            return;
        };
        if len > MAX_PER_KEY_LEN || !st.ssa_map.contains_key(&element_key(name, 0)) {
            return;
        }
        let Some(at) = index
            .and_then(|i| pinned(st, i.clone()).as_const())
            .and_then(|at| usize::try_from(at).ok())
            .filter(|at| *at < len)
        else {
            self.refresh_element_cache(st, name, None);
            return;
        };
        let key = element_key(name, at);
        let ssa = self.element_ssa(
            st,
            &key,
            &elem,
            Some(&element_of(value)),
            &mut BTreeMap::new(),
        );
        st.bind_ssa(key, ssa);
    }

    pub(crate) fn symbolic_write(&self, st: &VerifyState, name: &str) -> bool {
        self.array_snapshot(st, name).is_some()
    }

    pub(crate) fn array_snapshot(&self, st: &VerifyState, name: &str) -> Option<String> {
        if !name.contains('.') {
            st.tracked(name)?;
        }
        st.ssa_map.get(&cells(name)).cloned()
    }
}
