use crate::state::VerifyState;
use crate::UnitCx;
use std::collections::HashMap;
use word_ast::Expr;
use word_smt::{bounded::Range, Formula, LinExpr};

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
    fn multiset_base(&self, st: &VerifyState, array: &str, len: &LinExpr) -> String {
        let range = Range {
            lower: LinExpr::constant(0),
            upper: len.clone(),
            inclusive: false,
        };
        let equal = |a: &LinExpr, b: &LinExpr| {
            self.prove(&st.path_conds, &Formula::eq(a.clone(), b.clone()))
                .is_ok()
        };
        let mut changes = Changes::default();
        let mut canonical = array.to_owned();
        let mut cursor = canonical.clone();
        for _ in 0..32 {
            if st.content.contains_key(&format!("$append:{cursor}")) {
                break;
            }
            let Some((base, index, value)) = self.theory.borrow().last_store(&cursor) else {
                break;
            };
            if self
                .prove(&st.path_conds, &range.contains(index.clone()))
                .is_ok()
            {
                changes.replace(self.select(&base, index), value, &equal);
            } else if self
                .prove(&st.path_conds, &Formula::ge(index, len.clone()))
                .is_err()
            {
                break;
            }
            cursor = base;
            if changes.added.is_empty() && changes.removed.is_empty() {
                canonical.clone_from(&cursor);
            }
        }
        canonical
    }

    fn concrete_multiset(
        &self,
        st: &VerifyState,
        array: &str,
        length: &LinExpr,
    ) -> Option<Vec<i128>> {
        let count = usize::try_from(crate::numeric::pinned(st, length.clone()).as_const()?).ok()?;
        if count > 64 {
            return None;
        }
        let mut values = vec![None; count];
        let mut cursor = array.to_owned();
        for _ in 0..64 {
            if values.iter().all(Option::is_some) {
                break;
            }
            let (base, index, value) = self.theory.borrow().last_store(&cursor)?;
            let at = usize::try_from(crate::numeric::pinned(st, index).as_const()?).ok()?;
            if let Some(slot @ None) = values.get_mut(at) {
                *slot = Some(crate::numeric::pinned(st, value).as_const()?);
            }
            cursor = base;
        }
        let mut elements: Vec<_> = values.into_iter().collect::<Option<_>>()?;
        elements.sort_unstable();
        Some(elements)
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
        if let Some(a) = self.concrete_multiset(st, &left, &n) {
            if let Some(b) = self.concrete_multiset(st, &right, &m) {
                return Some(if a == b {
                    Formula::True
                } else {
                    Formula::False
                });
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
