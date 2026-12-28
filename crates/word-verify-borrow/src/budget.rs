use std::cell::Cell;
use word_ast::Span;

#[derive(Clone, Copy)]
pub struct Limits {
    pub function: usize,
    pub obligation: usize,
}

#[derive(Clone, Copy, Debug)]
pub struct Exhausted {
    pub span: Span,
    pub obligation: &'static str,
    pub scope: &'static str,
    pub limit: usize,
}

pub struct Budget {
    limits: Limits,
    remaining: Cell<usize>,
    exhausted: Cell<Option<Exhausted>>,
}

impl Budget {
    pub fn new(limits: Limits) -> Self {
        Self {
            limits,
            remaining: Cell::new(limits.function),
            exhausted: Cell::new(None),
        }
    }

    pub fn exhausted(&self) -> Option<Exhausted> {
        self.exhausted.get()
    }

    pub fn charge(&self, span: Span, obligation: &'static str, work: usize) -> bool {
        if self.exhausted.get().is_some() {
            return false;
        }
        let (scope, limit) = if work > self.limits.obligation {
            ("obligation", self.limits.obligation)
        } else if let Some(left) = self.remaining.get().checked_sub(work) {
            self.remaining.set(left);
            return true;
        } else {
            ("function", self.limits.function)
        };
        self.exhausted.set(Some(Exhausted {
            span,
            obligation,
            scope,
            limit,
        }));
        false
    }
}
