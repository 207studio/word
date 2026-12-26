use crate::overlaps;
use word_ast::{CallableKind, Ownership};

#[derive(Clone)]
pub struct Loan {
    pub root: usize,
    pub fields: Vec<String>,
    pub exclusive: bool,
}

#[derive(Clone, Default)]
pub struct Environment {
    loans: Vec<Loan>,
    exclusive: bool,
    readers: usize,
    may_be_consumed: bool,
    definitely_consumed: bool,
    linear: bool,
}

impl Environment {
    pub fn borrow(&mut self, loan: Loan) -> Result<(), &'static str> {
        self.access(loan.root, &loan.fields, loan.exclusive)?;
        self.loans.push(loan);
        Ok(())
    }

    pub fn access(&self, root: usize, fields: &[String], write: bool) -> Result<(), &'static str> {
        if self.loans.iter().any(|loan| {
            loan.root == root && (write || loan.exclusive) && overlaps(fields, &loan.fields)
        }) {
            return Err("E_CLOSURE_ALIAS: conflicting access to a captured place");
        }
        Ok(())
    }

    pub fn move_into(
        &mut self,
        ownership: Ownership,
        partial: bool,
        linear: bool,
    ) -> Result<(), &'static str> {
        if matches!(ownership, Ownership::View | Ownership::Inout) {
            return Err("E_STACK_ESCAPE: cannot move a borrowed capture");
        }
        if partial {
            return Err("E_PARTIAL_MOVE: cannot move a field out of its owner");
        }
        self.linear |= linear;
        Ok(())
    }

    pub fn begin(
        &mut self,
        actual: CallableKind,
        required: CallableKind,
    ) -> Result<(), &'static str> {
        if actual > required {
            return Err("E_CLOSURE_KIND: incompatible callable kind");
        }
        if self.may_be_consumed {
            return Err("E_CLOSURE_ONCE: FnOnce receiver may already have been consumed");
        }
        if self.exclusive || self.readers != 0 && required != CallableKind::Fn {
            return Err("E_CLOSURE_ALIAS: overlapping or reentrant mutable receiver");
        }
        self.exclusive = required != CallableKind::Fn;
        if !self.exclusive {
            self.readers += 1;
        }
        if required == CallableKind::FnOnce {
            self.may_be_consumed = true;
        }
        Ok(())
    }

    pub fn finish(&mut self) {
        if self.exclusive {
            self.exclusive = false;
        } else {
            self.readers -= 1;
        }
        if self.may_be_consumed {
            self.definitely_consumed = true;
            self.end_loans();
        }
    }

    pub fn borrowed_roots(&self) -> impl Iterator<Item = usize> + '_ {
        self.loans.iter().map(|loan| loan.root)
    }

    pub fn end_loans(&mut self) {
        self.loans.clear();
    }

    pub fn defer_consumption(&mut self) {
        self.linear = false;
    }

    pub fn needs_consumption(&self) -> bool {
        self.linear && !self.definitely_consumed
    }

    pub fn consumed(&self) -> bool {
        self.definitely_consumed
    }

    pub fn join(&mut self, other: &Self) {
        self.may_be_consumed |= other.may_be_consumed;
        self.definitely_consumed &= other.definitely_consumed;
        if self.loans.is_empty() {
            self.loans.clone_from(&other.loans);
        }
    }

    pub fn check_back_edge(&self, before: &Self) -> Result<(), &'static str> {
        if self.may_be_consumed && !before.may_be_consumed {
            return Err("E_CLOSURE_ONCE: loop may consume FnOnce more than once");
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use CallableKind::*;

    #[test]
    fn live_shared_receivers_prevent_consumption_until_all_calls_finish() {
        let mut env = Environment::default();
        env.begin(Fn, Fn).unwrap();
        env.begin(Fn, Fn).unwrap();
        env.finish();
        assert!(env.begin(Fn, FnOnce).is_err());
        env.finish();
        env.begin(Fn, FnOnce).unwrap();
        assert!(!env.consumed());
        env.finish();
        assert!(env.consumed());
    }

    #[test]
    fn disjoint_fields_and_sequential_reborrows() {
        let mut env = Environment::default();
        env.borrow(Loan {
            root: 1,
            fields: vec!["left".into()],
            exclusive: true,
        })
        .unwrap();
        env.access(1, &["right".into()], true).unwrap();
        assert!(env.access(1, &[], false).is_err());
        env.begin(FnMut, FnMut).unwrap();
        assert!(env.begin(FnMut, FnMut).is_err());
        env.finish();
        env.begin(FnMut, FnMut).unwrap();
        env.finish();
        assert!(env.begin(FnMut, Fn).is_err());
        env.begin(FnMut, FnOnce).unwrap();
        env.finish();
        env.access(1, &[], true).unwrap();
        assert!(env.begin(FnMut, FnMut).is_err());
    }

    #[test]
    fn a_conditional_move_forbids_reuse_without_proving_consumption() {
        let mut env = Environment::default();
        env.move_into(Ownership::Own, false, true).unwrap();
        let before = env.clone();
        env.begin(FnOnce, FnOnce).unwrap();
        env.finish();
        assert!(!env.needs_consumption());
        assert!(env.check_back_edge(&before).is_err());
        env.join(&before);
        assert!(env.needs_consumption());
        assert!(env.begin(FnOnce, FnOnce).is_err());
    }
}
