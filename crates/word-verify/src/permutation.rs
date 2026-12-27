use crate::numeric::pinned;
use crate::state::VerifyState;
use crate::UnitCx;
use std::collections::{HashMap, HashSet};
use word_ast::Expr;
use word_smt::{bounded::Range, Formula, LinExpr};

#[derive(Default)]
struct Changes {
    added: Vec<LinExpr>,
    removed: Vec<LinExpr>,
}

struct Reduction {
    canonical: String,
    base: String,
    changes: Changes,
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
        if from == to {
            return;
        }
        Self::insert(&mut self.removed, &mut self.added, from, equal);
        Self::insert(&mut self.added, &mut self.removed, to, equal);
    }
}

impl UnitCx<'_, '_> {
    fn shared_version(&self, left: &str, right: &str) -> Option<String> {
        let theory = self.theory.borrow();
        let previous = |id: &String| theory.last_store(id).map(|(base, ..)| base);
        let history = |version: &str| std::iter::successors(Some(version.to_owned()), previous);
        let versions: HashSet<_> = history(left).collect();
        history(right).find(|id| versions.contains(id))
    }

    fn visible_writes(&self, array: &str, base: &str) -> Option<Vec<(LinExpr, LinExpr)>> {
        let theory = self.theory.borrow();
        let mut cursor = array.to_owned();
        let mut seen = HashSet::new();
        let mut writes = Vec::new();
        while cursor != base {
            let (parent, index, value) = theory.last_store(&cursor)?;
            if seen.insert(index.clone()) {
                writes.push((index, value));
            }
            cursor = parent;
        }
        Some(writes)
    }

    fn transposition(
        &self,
        array: &str,
        stop: Option<&str>,
        equal: &impl Fn(&LinExpr, &LinExpr) -> bool,
    ) -> Option<(String, LinExpr, LinExpr)> {
        let (base, i, j, a, b) = {
            let theory = self.theory.borrow();
            let (first, j, a) = theory.last_store(array)?;
            if stop == Some(first.as_str()) {
                return None;
            }
            let (base, i, b) = theory.last_store(&first)?;
            (base, i, j, a, b)
        };
        let x = self.select(&base, i.clone());
        let y = self.select(&base, j.clone());
        (equal(&a, &x) && equal(&b, &y)).then_some((base, i, j))
    }

    fn reduce_writes(
        &self,
        st: &VerifyState,
        array: &str,
        len: &LinExpr,
        stop: Option<&str>,
    ) -> Reduction {
        let range = Range {
            lower: LinExpr::constant(0),
            upper: len.clone(),
            inclusive: false,
        };
        let prove = |goal: Formula| self.prove_internal(&st.path_conds, &goal).is_ok();
        let equal = |a: &LinExpr, b: &LinExpr| a == b || prove(Formula::eq(a.clone(), b.clone()));
        let inside = |index: &LinExpr| {
            if let (Some(i), Some(n)) = (index.as_const(), len.as_const()) {
                i >= 0 && i < n
            } else {
                prove(range.contains(index.clone()))
            }
        };
        let mut changes = Changes::default();
        let mut canonical = array.to_owned();
        let mut cursor = canonical.clone();
        while stop != Some(cursor.as_str()) {
            if st.content.contains_key(&format!("$append:{cursor}")) {
                break;
            }
            if let Some((base, _, _)) = self
                .transposition(&cursor, stop, &equal)
                .filter(|(_, i, j)| inside(i) && inside(j))
            {
                cursor = base;
            } else {
                let write = self.theory.borrow().last_store(&cursor);
                let Some((base, index, value)) = write else {
                    break;
                };
                if inside(&index) {
                    changes.replace(self.select(&base, index), value, &equal);
                } else if !prove(Formula::Or(vec![
                    Formula::lt(index.clone(), LinExpr::constant(0)),
                    Formula::ge(index, len.clone()),
                ])) {
                    break;
                }
                cursor = base;
            }
            if changes.added.is_empty() && changes.removed.is_empty() {
                canonical.clone_from(&cursor);
            }
        }
        Reduction {
            canonical,
            base: cursor,
            changes,
        }
    }

    fn join_origin(
        &self,
        st: &VerifyState,
        base: &str,
        stop: &str,
        len: &LinExpr,
    ) -> Option<String> {
        let mut pending = vec![base.to_owned()];
        let mut visited = HashSet::new();
        let mut origin = None;
        while let Some(version) = pending.pop() {
            if !visited.insert(version.clone()) {
                continue;
            }
            if version != stop {
                let choice = self.theory.borrow().choice(&version);
                if let Some((_, yes, no)) = choice {
                    for arm in [yes, no] {
                        pending.push(self.reduce_writes(st, &arm, len, Some(stop)).canonical);
                    }
                    continue;
                }
            }
            if origin.replace(version).is_some() {
                return None;
            }
        }
        origin
    }

    fn conditional(condition: Formula, yes: Formula, no: Formula) -> Formula {
        if crate::prove::same_formula(&yes, &no) {
            return yes;
        }
        Formula::Or(vec![
            Formula::And(vec![condition.clone(), yes]),
            Formula::And(vec![Formula::negation(condition), no]),
        ])
    }

    fn joined_writes(
        &self,
        st: &VerifyState,
        array: &str,
        base: &str,
        other: &str,
        len: &LinExpr,
    ) -> Option<Formula> {
        if array == base {
            return None;
        }
        let (condition, yes, no) = self.theory.borrow().choice(base)?;
        let writes = self.visible_writes(array, base)?;
        let compare = |arm: String| {
            let common = self.shared_version(&arm, other)?;
            let version = writes.iter().rev().fold(arm, |id, (index, value)| {
                self.store(&id, index.clone(), value.clone())
            });
            let x = self.reduce_writes(st, &version, len, Some(&common));
            let y = self.reduce_writes(st, other, len, Some(&common));
            (x.base == y.base).then(|| self.compare_changes(st, x.changes, y.changes))
        };
        Some(Self::conditional(condition, compare(yes)?, compare(no)?))
    }

    fn compare_changes(&self, st: &VerifyState, mut left: Changes, right: Changes) -> Formula {
        let equal = |a: &LinExpr, b: &LinExpr| {
            self.prove_internal(&st.path_conds, &Formula::eq(a.clone(), b.clone()))
                .is_ok()
        };
        for (added, removed) in right.added.into_iter().zip(right.removed) {
            left.replace(added, removed, &equal);
        }
        match (left.added.as_slice(), left.removed.as_slice()) {
            ([], []) => Formula::True,
            ([a], [b]) => Formula::eq(a.clone(), b.clone()),
            _ => {
                let len = LinExpr::constant(left.added.len() as i128);
                let a = self.theory.borrow_mut().vector(left.added);
                let b = self.theory.borrow_mut().vector(left.removed);
                self.bag_equality(&a, &b, &len)
            }
        }
    }

    fn sequence_values(&self, st: &VerifyState, array: &str, count: usize) -> Option<Vec<LinExpr>> {
        let mut values = HashMap::new();
        let mut cursor = array.to_owned();
        let theory = self.theory.borrow();
        while values.len() < count {
            if let Some(vector) = theory.vector_values(&cursor) {
                return Some(
                    vector
                        .get(..count)?
                        .iter()
                        .enumerate()
                        .map(|(i, v)| values.remove(&i).unwrap_or_else(|| v.clone()))
                        .collect(),
                );
            }
            let (base, index, value) = theory.last_store(&cursor)?;
            let at = usize::try_from(pinned(st, index).as_const()?).ok()?;
            if at < count {
                values.entry(at).or_insert(value);
            }
            cursor = base;
        }
        Some(values.into_values().collect())
    }

    fn compare_sequences(
        &self,
        st: &VerifyState,
        left: &str,
        right: &str,
        count: usize,
    ) -> Option<Formula> {
        let mut raw = HashMap::new();
        for (array, delta) in [(left, 1), (right, -1)] {
            for value in self.sequence_values(st, array, count)? {
                *raw.entry(value).or_insert(0_i64) += delta;
            }
        }
        let mut counts = HashMap::new();
        for (value, delta) in raw {
            if delta != 0 {
                *counts.entry(pinned(st, value)).or_insert(0_i64) += delta;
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
        if counts
            .keys()
            .any(|value| value.coeffs.keys().any(|key| key.starts_with("$smt_read")))
        {
            return None;
        }
        Some(self.bag_equality(left, right, &LinExpr::constant(count as i128)))
    }

    fn bag_equality(&self, left: &str, right: &str, len: &LinExpr) -> Formula {
        let mut theory = self.theory.borrow_mut();
        let x = theory.multiset(left, len.clone());
        let y = theory.multiset(right, len.clone());
        Formula::eq(x, y)
    }

    fn equal_prefix(&self, st: &VerifyState, left: &str, right: &str, n: &LinExpr) -> bool {
        if ![left, right]
            .iter()
            .all(|id| self.theory.borrow().has_element_data(id))
        {
            return false;
        }
        let binder = self.theory.borrow_mut().binder();
        let index = LinExpr::var(&binder);
        let body = Formula::eq(self.select(left, index.clone()), self.select(right, index));
        let range = Range {
            lower: LinExpr::constant(0),
            upper: n.clone(),
            inclusive: false,
        };
        let equal = self.theory.borrow_mut().quantify(true, binder, range, body);
        self.prove_internal(&st.path_conds, &equal).is_ok()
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
        let left_len = pinned(st, n.clone());
        let right_len = pinned(st, m.clone());
        let count = match (left_len.as_const(), right_len.as_const()) {
            (Some(x), Some(y)) if x != y => return Some(Formula::False),
            (Some(x), Some(_)) => usize::try_from(x).ok(),
            _ => None,
        };
        let equal = self.same_multiset(st, &left, &right, &n, &m, count);
        Some(Formula::And(vec![lengths, equal]))
    }

    fn same_multiset(
        &self,
        st: &VerifyState,
        left: &str,
        right: &str,
        n: &LinExpr,
        m: &LinExpr,
        count: Option<usize>,
    ) -> Formula {
        if left == right {
            return Formula::True;
        }
        if let Some(result) = count.and_then(|k| self.compare_sequences(st, left, right, k)) {
            return result;
        }
        let shared = self.shared_version(left, right);
        if let Some(base) = shared.as_deref().filter(|&s| s != left && s != right) {
            if self
                .visible_writes(left, base)
                .zip(self.visible_writes(right, base))
                .is_some_and(|(a, b)| a == b)
            {
                return Formula::True;
            }
        }
        let x = self.reduce_writes(st, left, n, shared.as_deref());
        let y = self.reduce_writes(st, right, m, shared.as_deref());
        let (left, right) = (x.canonical, y.canonical);
        if left == right {
            return Formula::True;
        }
        if x.base == y.base {
            return self.compare_changes(st, x.changes, y.changes);
        }
        if left != x.base || right != y.base {
            let a = self.join_origin(st, &x.base, &right, n);
            if a.as_ref() == Some(&right) {
                return self.compare_changes(st, x.changes, Changes::default());
            }
            let b = self.join_origin(st, &y.base, &left, m);
            if b.as_ref() == Some(&left) {
                return self.compare_changes(st, Changes::default(), y.changes);
            }
            if a.is_some() && a == b {
                return self.compare_changes(st, x.changes, y.changes);
            }
            if let Some(equal) = self
                .joined_writes(st, &left, &x.base, &right, n)
                .or_else(|| self.joined_writes(st, &right, &y.base, &left, m))
            {
                return equal;
            }
        }
        for (after, before) in [(&left, &right), (&right, &left)] {
            let choice = self.theory.borrow().choice(after);
            if let Some((condition, yes, no)) = choice {
                let [yes, no] = [yes, no]
                    .map(|version| self.reduce_writes(st, &version, n, Some(before)).canonical);
                if yes == no {
                    return self.same_multiset(st, &yes, before, n, m, count);
                }
                let [yes, no] =
                    [yes, no].map(|version| self.same_multiset(st, &version, before, n, m, count));
                return Self::conditional(condition, yes, no);
            }
            let write = self.theory.borrow().last_store(after);
            if let Some((base, index, value)) = write.filter(|(base, ..)| base == before) {
                let inside = Range {
                    lower: LinExpr::constant(0),
                    upper: n.clone(),
                    inclusive: false,
                }
                .contains(index.clone());
                let unchanged = Formula::eq(self.select(&base, index), value);
                return Formula::Or(vec![Formula::negation(inside), unchanged]);
            }
        }
        if self.equal_prefix(st, &left, &right, n) {
            return Formula::True;
        }
        self.bag_equality(&left, &right, m)
    }
}
