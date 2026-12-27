use crate::state::{single_var, VerifyState};
use crate::UnitCx;
use std::cell::Cell;
use std::collections::HashMap;
use word_ast::Expr;
use word_smt::{bounded::Range, Formula, LinExpr};

const MAX_SYMBOLIC_STORES: usize = 32;
const MAX_PROOFS_PER_BASE: usize = 16;
const MAX_SEQUENCE_STORES: usize = 65_536;

#[derive(Default)]
struct Changes {
    added: Vec<LinExpr>,
    removed: Vec<LinExpr>,
}

impl Changes {
    fn insert(
        group: &mut Vec<LinExpr>,
        opposite: &mut Vec<LinExpr>,
        value: LinExpr,
        equal: &impl Fn(&LinExpr, &LinExpr) -> bool,
    ) {
        let matched = opposite
            .iter()
            .position(|item| *item == value)
            .or_else(|| opposite.iter().position(|item| equal(item, &value)));
        if let Some(at) = matched {
            opposite.swap_remove(at);
        } else {
            group.push(value);
        }
    }

    fn replace(&mut self, from: LinExpr, to: LinExpr, equal: &impl Fn(&LinExpr, &LinExpr) -> bool) {
        Self::insert(&mut self.removed, &mut self.added, from, equal);
        Self::insert(&mut self.added, &mut self.removed, to, equal);
    }
}

impl UnitCx<'_, '_> {
    fn swap_base(&self, array: &str) -> Option<(String, LinExpr, LinExpr)> {
        let mut theory = self.theory.borrow_mut();
        let (first, j, a) = theory.last_store(array)?;
        let (base, i, b) = theory.last_store(&first)?;
        if !single_var(&a)?.starts_with("$smt_read") || !single_var(&b)?.starts_with("$smt_read") {
            return None;
        }
        (a == theory.select(&base, i.clone()) && b == theory.select(&base, j.clone()))
            .then_some((base, i, j))
    }

    pub(crate) fn multiset_base(&self, st: &VerifyState, array: &str, len: &LinExpr) -> String {
        let range = Range {
            lower: LinExpr::constant(0),
            upper: len.clone(),
            inclusive: false,
        };
        let remaining = Cell::new(MAX_PROOFS_PER_BASE);
        let prove = |goal: Formula| {
            let Some(next) = remaining.get().checked_sub(1) else {
                return false;
            };
            remaining.set(next);
            self.prove_internal(&st.path_conds, &goal).is_ok()
        };
        let equal = |a: &LinExpr, b: &LinExpr| prove(Formula::eq(a.clone(), b.clone()));
        let mut changes = Changes::default();
        let mut canonical = array.to_owned();
        while let Some((base, i, j)) = self.swap_base(&canonical) {
            if !prove(Formula::And(vec![range.contains(i), range.contains(j)])) {
                break;
            }
            canonical = base;
        }
        let mut cursor = canonical.clone();
        let mut writes = Vec::new();
        while let Some((base, index, value)) = self.theory.borrow().last_store(&cursor) {
            if st.content.contains_key(&format!("$append:{cursor}"))
                || single_var(&value).is_some_and(|v| v.starts_with("$cell_phi#"))
            {
                break;
            }
            if writes.len() == MAX_SYMBOLIC_STORES {
                return canonical;
            }
            cursor.clone_from(&base);
            writes.push((base, index, value));
        }
        for (base, index, value) in writes {
            if remaining.get() == 0 {
                break;
            }
            if prove(range.contains(index.clone())) {
                changes.replace(self.select(&base, index), value, &equal);
            } else if !prove(Formula::ge(index, len.clone())) {
                break;
            }
            if changes.added.is_empty() && changes.removed.is_empty() {
                canonical = base;
            }
        }
        canonical
    }

    fn sequence_values(&self, st: &VerifyState, array: &str, count: usize) -> Option<Vec<LinExpr>> {
        if count > MAX_SEQUENCE_STORES {
            return None;
        }
        let mut values = vec![None; count];
        let mut missing = count;
        let mut cursor = array.to_owned();
        for _ in 0..MAX_SEQUENCE_STORES {
            if missing == 0 {
                break;
            }
            let (base, index, value) = self.theory.borrow().last_store(&cursor)?;
            let at = usize::try_from(crate::numeric::pinned(st, index).as_const()?).ok()?;
            if let Some(slot @ None) = values.get_mut(at) {
                *slot = Some(value);
                missing -= 1;
            }
            cursor = base;
        }
        values.into_iter().collect()
    }

    fn compare_sequences(
        &self,
        st: &VerifyState,
        left: &str,
        right: &str,
        count: usize,
    ) -> Option<Formula> {
        let mut counts = HashMap::new();
        for (array, delta) in [(left, 1), (right, -1)] {
            for value in self.sequence_values(st, array, count)? {
                let value = crate::numeric::pinned(st, value);
                *counts.entry(value).or_insert(0_i64) += delta;
            }
        }
        counts.retain(|_, n| *n != 0);
        if counts.is_empty() {
            return Some(Formula::True);
        }
        if counts.keys().all(|v| v.as_const().is_some()) {
            return Some(Formula::False);
        }
        if counts.len() == 2 {
            let mut entries = counts.into_iter();
            let (a, delta) = entries.next()?;
            let (b, _) = entries.next()?;
            return Some(if delta > 0 {
                Formula::eq(a, b)
            } else {
                Formula::eq(b, a)
            });
        }
        None
    }

    pub(crate) fn permutation_formula(
        &self,
        a: &Expr,
        b: &Expr,
        st: &VerifyState,
        subst: &HashMap<String, LinExpr>,
    ) -> Option<Formula> {
        if subst.keys().any(|key| key.starts_with("$binder:")) {
            return None;
        }
        let (left, n) = self.sequence_model(a, st, subst)?;
        let (right, m) = self.sequence_model(b, st, subst)?;
        let lengths = Formula::eq(n.clone(), m.clone());
        if left == right || n.as_const() == Some(0) || m.as_const() == Some(0) {
            return Some(lengths);
        }
        if let (Some(a), Some(b)) = (
            crate::numeric::pinned(st, n.clone()).as_const(),
            crate::numeric::pinned(st, m.clone()).as_const(),
        ) {
            if a != b {
                return Some(Formula::False);
            }
            if let Some(result) =
                self.compare_sequences(st, &left, &right, usize::try_from(a).ok()?)
            {
                return Some(result);
            }
        }
        let left = self.multiset_base(st, &left, &n);
        let right = self.multiset_base(st, &right, &m);
        if left == right {
            return Some(lengths);
        }
        for (after, before) in [(&left, &right), (&right, &left)] {
            let Some((base, index, value)) = self.theory.borrow().last_store(after) else {
                continue;
            };
            if base == *before {
                let inside = Range {
                    lower: LinExpr::constant(0),
                    upper: n.clone(),
                    inclusive: false,
                }
                .contains(index.clone());
                let unchanged = Formula::eq(self.select(before, index), value);
                return Some(Formula::And(vec![
                    lengths,
                    Formula::Or(vec![Formula::negation(inside), unchanged]),
                ]));
            }
        }
        let mut theory = self.theory.borrow_mut();
        let x = theory.multiset(&left, m.clone());
        let y = theory.multiset(&right, m);
        Some(Formula::And(vec![lengths, Formula::eq(x, y)]))
    }
}
