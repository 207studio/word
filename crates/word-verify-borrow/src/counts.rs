use super::{is_exact, portable, Flow, Origin, Placement, Val};
use std::collections::BTreeSet;
use word_ast::ast::{BinOp, Span, UnOp};

pub(crate) type Cell = (Origin, i64);
pub(crate) type Location = (usize, String, i64);
pub(crate) type Decrement = (Cell, Span);

#[derive(Clone, Copy, Default, PartialEq)]
pub(crate) enum Counter {
    #[default]
    Unknown,
    Number(i64),
    Before(Decrement, i64),
    Last(Decrement, bool),
}

impl Counter {
    pub(crate) fn unary(self, op: UnOp) -> Self {
        match (self, op) {
            (Self::Number(n), UnOp::Neg) => n.checked_neg().map_or(Self::Unknown, Self::Number),
            (Self::Last(c, truth), UnOp::Not) => Self::Last(c, !truth),
            _ => Self::Unknown,
        }
    }

    pub(crate) fn binary(self, op: BinOp, rhs: Self) -> Self {
        use Counter::{Before, Last, Number, Unknown};
        match (self, op, rhs) {
            (Number(a), BinOp::Add, Number(b)) => a.checked_add(b).map_or(Unknown, Number),
            (Number(a), BinOp::Sub, Number(b)) => a.checked_sub(b).map_or(Unknown, Number),
            (Before(c, n), BinOp::Add, Number(k)) | (Number(k), BinOp::Add, Before(c, n)) => {
                n.checked_add(k).map_or(Unknown, |v| Before(c, v))
            }
            (Before(c, n), BinOp::Sub, Number(k)) => {
                n.checked_sub(k).map_or(Unknown, |v| Before(c, v))
            }
            (Before(c, n), BinOp::Eq | BinOp::Ne, Number(k))
            | (Number(k), BinOp::Eq | BinOp::Ne, Before(c, n))
                if n == k =>
            {
                Last(c, op == BinOp::Eq)
            }
            _ => Unknown,
        }
    }

    pub(crate) fn release(self, truth: bool) -> Option<Decrement> {
        match self {
            Self::Last(cell, last) if truth == last => Some(cell),
            _ => None,
        }
    }
}

#[derive(Clone, Copy)]
enum Transfer {
    Balanced,
    Release,
    Retain,
}

impl Flow<'_, '_> {
    fn invalidate_count(&mut self, origin: Origin, offset: Option<i64>) {
        self.st
            .credits
            .retain(|(o, n)| *o != origin || offset.is_some_and(|at| n.abs_diff(at) >= 8));
        if let Some((index, field)) = self.ids.entry(origin) {
            self.out.overwrites.insert((index, portable(field), offset));
        }
    }

    pub(crate) fn counter_write(&mut self, addr: &Val, offset: Counter) {
        let at = match offset {
            Counter::Number(n) => Some(n),
            _ => None,
        };
        for o in addr.scalar().into_keys() {
            self.invalidate_count(o, at);
        }
    }

    pub(crate) fn counter_change(
        &mut self,
        addr: &Val,
        offset: Counter,
        change: Counter,
        span: Span,
    ) -> Counter {
        let pointers = addr.scalar();
        let Some(&pointer) = pointers.keys().next() else {
            return Counter::Unknown;
        };
        let Counter::Number(offset) = offset else {
            self.counter_write(addr, Counter::Unknown);
            return Counter::Unknown;
        };
        let cell = (pointer, offset);
        if pointers.len() != 1 || pointer.1 || pointers[&pointer] != 0 {
            for o in pointers.into_keys() {
                self.invalidate_count(o, Some(offset));
            }
            return Counter::Unknown;
        }
        match change {
            Counter::Number(1) => {
                self.st.credits.insert(cell);
            }
            Counter::Number(-1) => {
                let decrement = (cell, span);
                if !self.st.credits.remove(&cell) {
                    self.decrements.insert(decrement);
                }
                return Counter::Before(decrement, 1);
            }
            Counter::Number(0) => {}
            _ => self.invalidate_count(pointer, Some(offset)),
        }
        Counter::Unknown
    }

    pub(crate) fn count_effects(
        &mut self,
        callee: &Placement,
        at: &dyn Fn(usize) -> Option<(usize, String)>,
    ) {
        for (i, path, offset) in &callee.overwrites {
            let Some((v, rel)) = at(*i) else { continue };
            let value = self.st.vars[v].1.clone();
            let projected = self.project(&value.prov, &format!("{rel}{path}"), value.sweep);
            if let Some(slot) = projected.get("") {
                for &origin in slot.keys() {
                    self.invalidate_count(origin, *offset);
                }
            }
        }
        for (kind, effects) in [
            (Transfer::Balanced, &callee.balanced),
            (Transfer::Release, &callee.counted),
            (Transfer::Retain, &callee.retains),
        ] {
            for (i, path, offset) in effects {
                let Some((v, rel)) = at(*i) else { continue };
                let value = self.st.vars[v].1.clone();
                let projection = format!("{rel}{path}");
                let projected = self.project(&value.prov, &projection, value.sweep);
                let Some(slot) = projected.get("") else {
                    continue;
                };
                for (&origin, &mask) in slot {
                    let Some((p, field)) = self.ids.entry(origin) else {
                        continue;
                    };
                    let cell = (origin, *offset);
                    let key = (p, portable(field), *offset);
                    let exact = slot.len() == 1 && !origin.1 && mask == 0 && is_exact(&projection);
                    match kind {
                        Transfer::Retain if exact => {
                            self.st.credits.insert(cell);
                        }
                        Transfer::Retain => {}
                        Transfer::Balanced if exact => {
                            self.out.balanced.insert(key);
                        }
                        Transfer::Release if exact && self.st.credits.remove(&cell) => {
                            self.out.balanced.insert(key);
                        }
                        _ => {
                            self.out.counted.insert(key);
                        }
                    }
                }
            }
        }
    }

    pub(crate) fn export_counts(&mut self, credits: &BTreeSet<Cell>) {
        for &((origin, offset), _) in &self.decrements {
            if let Some((index, field)) = self.ids.entry(origin) {
                self.out
                    .overwrites
                    .insert((index, portable(field), Some(offset)));
            }
        }
        for &(origin, offset) in credits {
            if let Some((index, field)) = self.ids.entry(origin) {
                self.out.retains.insert((index, portable(field), offset));
            }
        }
    }
}
