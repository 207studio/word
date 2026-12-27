use std::collections::{BTreeMap, HashMap};
use std::rc::Rc;
use word_ast::ast::{Expr, ExprKind, Ownership, Type};
use word_smt::{Formula, LinExpr};

use crate::confirm::Term;
use crate::interval::extract_lin_bounds;
use crate::numeric::pinned;
use crate::prove::formula_vars;
use crate::state::{single_var, ExprInfo, VerifyState};
use crate::UnitCx;

pub(crate) const MAX_TRACKED_LEN: usize = 64;
pub(crate) const MAX_PER_KEY_LEN: usize = 16;
pub(crate) const MAX_ELEMENT_JOINS: usize = 4;
const MAX_STORE_LOG: usize = 4;

const ELEMENT_MARK: &str = ".[";

pub(crate) type Element = (Option<LinExpr>, Option<Type>);

#[derive(Debug, Clone)]
pub(crate) struct ArrayState {
    len: usize,
    elem: Type,
    log: Option<StoreLog>,
}

#[derive(Debug, Clone)]
struct StoreLog {
    before: Option<Vec<String>>,
    writes: Vec<(LinExpr, LinExpr)>,
    after: Vec<String>,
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
        Type::Array(elem, len) if *len <= MAX_TRACKED_LEN && flat_element(elem) => {
            Some((elem, *len))
        }
        _ => None,
    }
}

pub(crate) fn element_of(info: &ExprInfo) -> Element {
    (info.lin.clone(), info.ty.clone())
}

pub(crate) fn repeated_element(element: Element, len: usize) -> Option<Rc<Vec<Element>>> {
    (len <= MAX_TRACKED_LEN).then(|| Rc::new(vec![element; len]))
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
        for k in 0..len {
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

    pub(crate) fn contract_element(
        &self,
        base: &Expr,
        at: i128,
        subst: &HashMap<String, LinExpr>,
    ) -> Option<LinExpr> {
        let ExprKind::Var(name) = &base.kind else {
            return None;
        };
        let key = element_key(name, usize::try_from(at).ok()?);
        if let Some(value) = subst.get(&key) {
            return Some(value.clone());
        }
        if subst.contains_key(name) || self.tracked(name).is_none() {
            return None;
        }
        self.ssa_map.get(&key).map(LinExpr::var)
    }

    pub(crate) fn entry_elements(
        &self,
        name: &str,
        entry: &HashMap<String, String>,
        subst: &mut HashMap<String, LinExpr>,
    ) {
        let Some(len) = self.tracked(name).map(|info| info.len) else {
            return;
        };
        for k in 0..len {
            let key = element_key(name, k);
            if let Some(ssa) = entry.get(&key) {
                subst.insert(key, LinExpr::var(ssa));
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
        for k in 0..len {
            let key = element_key(name, k);
            st.bind_ssa(key.clone(), key.clone());
            self.assume_range_for_type(st, elem, &key);
            let input = if st.var_ownership.get(name) == Some(&Ownership::Inout) {
                Term::Input
            } else {
                Term::Element {
                    base: name.to_string(),
                    index: LinExpr::constant(k as i128),
                    len: LinExpr::constant(len as i128),
                }
            };
            st.define(&key, input);
        }
        st.arrays.insert(
            name.to_string(),
            ArrayState {
                len,
                elem: elem.clone(),
                log: None,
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
        st.forget_array(name);
        let Some((elem, len)) = tracked_shape(ty) else {
            return;
        };
        if !st.may_track(name) {
            return;
        }
        let elements = value.elements.as_deref().filter(|e| e.len() == len);
        let mut pool = BTreeMap::new();
        for k in 0..len {
            let key = element_key(name, k);
            let ssa = self.element_ssa(st, &key, elem, elements.and_then(|e| e.get(k)), &mut pool);
            st.bind_ssa(key, ssa);
        }
        st.arrays.insert(
            name.to_string(),
            ArrayState {
                len,
                elem: elem.clone(),
                log: None,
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

    fn havoc_element(&self, st: &mut VerifyState, name: &str, at: usize, elem: &Type) {
        let key = element_key(name, at);
        let ssa = st.fresh(&key);
        self.assume_range_for_type(st, elem, &ssa);
        st.bind_ssa(key, ssa);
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
        let Some((len, elem)) = st.tracked(name).map(|info| (info.len, info.elem.clone())) else {
            return;
        };
        for k in 0..len {
            self.havoc_element(st, name, k, &elem);
        }
    }

    fn valid_log(&self, st: &VerifyState, name: &str) -> Option<StoreLog> {
        let info = st.tracked(name)?;
        info.log
            .clone()
            .filter(|log| log.after == st.element_keys(name, info.len))
    }

    fn log_write(
        &self,
        st: &mut VerifyState,
        name: &str,
        earlier: (Option<StoreLog>, Vec<String>),
        write: (LinExpr, LinExpr),
    ) {
        let Some(mut info) = st.arrays.get(name).cloned() else {
            return;
        };
        let after = st.element_keys(name, info.len);
        let (log, before) = earlier;
        let mut log = log.unwrap_or_else(|| StoreLog {
            before: Some(before),
            writes: Vec::new(),
            after: Vec::new(),
        });
        log.writes.push(write);
        if log.writes.len() > MAX_STORE_LOG {
            log.writes.remove(0);
            log.before = None;
        }
        log.after = after;
        info.log = Some(log);
        st.arrays.insert(name.to_string(), info);
    }

    pub(crate) fn read_element(
        &self,
        st: &VerifyState,
        name: &str,
        index: &LinExpr,
    ) -> Option<LinExpr> {
        let info = st.tracked(name)?;
        let index = pinned(st, index.clone());
        let const_idx = index
            .as_const()
            .and_then(|at| usize::try_from(at).ok())
            .filter(|at| *at < info.len);
        if index.as_const().is_some() && const_idx.is_none() {
            return None;
        }
        let uniform = |keys: &[String]| {
            let first = keys.first()?;
            keys.iter().all(|k| k == first).then(|| LinExpr::var(first))
        };
        let current = const_idx
            .map(|at| LinExpr::var(st.current_ssa(&element_key(name, at))))
            .or_else(|| uniform(&st.element_keys(name, info.len)));
        let Some(log) = self
            .valid_log(st, name)
            .filter(|_| const_idx.is_some() || current.is_none())
        else {
            return current;
        };
        for (at, value) in log.writes.iter().rev() {
            if *at == index
                || self
                    .prove(&st.path_conds, &Formula::eq(index.clone(), at.clone()))
                    .is_ok()
            {
                return Some(value.clone());
            }
            if self
                .prove(&st.path_conds, &Formula::ne(index.clone(), at.clone()))
                .is_err()
            {
                return current;
            }
        }
        log.before
            .as_deref()
            .and_then(|before| {
                const_idx
                    .and_then(|at| before.get(at).cloned().map(LinExpr::var))
                    .or_else(|| uniform(before))
            })
            .or(current)
    }

    pub(crate) fn bound_by_elements(&self, st: &mut VerifyState, name: &str, loaded: &LinExpr) {
        let Some(len) = st
            .tracked(name)
            .map(|info| info.len)
            .filter(|len| *len <= MAX_PER_KEY_LEN)
        else {
            return;
        };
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
        let Some(index) = index.map(|i| pinned(st, i.clone())) else {
            self.havoc_array(st, name);
            return;
        };
        let value = (value.lin.clone(), value.ty.clone());
        let mut pool = BTreeMap::new();
        let earlier = (self.valid_log(st, name), st.element_keys(name, len));
        if let Some(at) = index.as_const() {
            let Some(at) = usize::try_from(at).ok().filter(|at| *at < len) else {
                return;
            };
            let key = element_key(name, at);
            let ssa = self.element_ssa(st, &key, &elem, Some(&value), &mut pool);
            st.bind_ssa(key, ssa.clone());
            self.log_write(st, name, earlier, (index, LinExpr::var(ssa)));
            return;
        }
        let stored_key = element_key(name, len);
        let written = self.element_ssa(st, &stored_key, &elem, Some(&value), &mut pool);
        let range = extract_lin_bounds(&st.path_conds, &index);
        for k in 0..len {
            let at = k as i128;
            if len <= MAX_PER_KEY_LEN {
                if range.is_some_and(|(lo, hi)| at < lo || at > hi)
                    || self
                        .prove(
                            &st.path_conds,
                            &Formula::ne(index.clone(), LinExpr::constant(at)),
                        )
                        .is_ok()
                {
                    continue;
                }
                if self
                    .prove(
                        &st.path_conds,
                        &Formula::eq(index.clone(), LinExpr::constant(at)),
                    )
                    .is_ok()
                {
                    st.bind_ssa(element_key(name, k), written.clone());
                    continue;
                }
            }
            self.havoc_element(st, name, k, &elem);
        }
        self.log_write(st, name, earlier, (index, LinExpr::var(written)));
    }
}

impl UnitCx<'_, '_> {
    pub(crate) fn symbolic_write(&self, st: &VerifyState, name: &str) -> bool {
        self.valid_log(st, name).is_some_and(|log| {
            log.before.is_some() && log.writes.iter().any(|(i, _)| i.as_const().is_none())
        })
    }

    pub(crate) fn array_snapshot(&self, st: &VerifyState, name: &str) -> Option<String> {
        let len = st.tracked(name)?.len;
        let mut theory = self.theory.borrow_mut();
        if let Some(log) = self.valid_log(st, name) {
            if let Some(before) = log.before {
                let mut array = theory.vector(before.into_iter().map(LinExpr::var).collect());
                for (index, value) in log.writes {
                    array = theory.store(&array, index, value);
                }
                return Some(array);
            }
        }
        Some(
            theory.vector(
                st.element_keys(name, len)
                    .into_iter()
                    .map(LinExpr::var)
                    .collect(),
            ),
        )
    }
}
