use super::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Interval(pub i128, pub i128);

impl Interval {
    pub const TOP: Self = Self(i128::MIN, i128::MAX);

    pub fn point(n: i128) -> Self {
        Self(n, n)
    }

    pub fn exact(self) -> Option<i128> {
        (self.0 == self.1).then_some(self.0)
    }

    pub fn join(self, rhs: Self) -> Self {
        Self(self.0.min(rhs.0), self.1.max(rhs.1))
    }

    pub fn aligned(self, start: i128, step: i128) -> Option<Self> {
        let stride = step.checked_abs()?;
        let lo = self
            .0
            .checked_add(start.checked_sub(self.0)?.checked_rem_euclid(stride)?)?;
        let hi = self
            .1
            .checked_sub(self.1.checked_sub(start)?.checked_rem_euclid(stride)?)?;
        (lo <= hi).then_some(Self(lo, hi))
    }

    pub fn widen(self, rhs: Self) -> Self {
        Self(
            if rhs.0 < self.0 { i128::MIN } else { self.0 },
            if rhs.1 > self.1 { i128::MAX } else { self.1 },
        )
    }

    pub fn narrow(self, rhs: Self) -> Self {
        Self(
            if self.0 == i128::MIN { rhs.0 } else { self.0 },
            if self.1 == i128::MAX { rhs.1 } else { self.1 },
        )
    }

    pub fn add(self, rhs: Self) -> Self {
        match (self.0.checked_add(rhs.0), self.1.checked_add(rhs.1)) {
            (Some(lo), Some(hi)) => Self(lo, hi),
            _ => Self::TOP,
        }
    }

    pub fn scale(self, factor: i128) -> Self {
        match (self.0.checked_mul(factor), self.1.checked_mul(factor)) {
            (Some(a), Some(b)) => Self(a.min(b), a.max(b)),
            _ => Self::TOP,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Axis {
    Head(String),
    Join(usize),
}

pub(super) type Form = Affine<Axis>;

pub(super) fn origin(key: &str) -> Form {
    Form::var(Axis::Head(key.into()))
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Number {
    pub range: Interval,
    pub linear: Form,
    error: Interval,
    pub upper: Option<Form>,
}

impl Number {
    pub fn unknown(range: Interval) -> Self {
        if let Some(n) = range.exact() {
            return Self::constant(n);
        }
        Self {
            range,
            linear: Form::constant(0),
            upper: None,
            error: range,
        }
    }

    pub fn constant(n: i128) -> Self {
        Self {
            range: Interval::point(n),
            linear: Form::constant(n),
            upper: None,
            error: Interval::point(0),
        }
    }

    pub fn symbol(key: &str, range: Interval) -> Self {
        Self {
            range,
            linear: origin(key),
            upper: None,
            error: Interval::point(0),
        }
    }

    pub fn add(&self, rhs: &Self) -> Self {
        let range = self.range.add(rhs.range);
        let Some(linear) = self.linear.checked_add(&rhs.linear) else {
            return Self::unknown(range);
        };
        Self {
            range,
            linear,
            upper: None,
            error: self.error.add(rhs.error),
        }
    }

    pub fn scale(&self, n: i128) -> Self {
        let range = self.range.scale(n);
        let Some(linear) = self.linear.checked_mul(n) else {
            return Self::unknown(range);
        };
        Self {
            range,
            linear,
            upper: None,
            error: self.error.scale(n),
        }
    }

    pub fn join(&self, rhs: &Self, edge: usize) -> Self {
        let range = self.range.join(rhs.range);
        if let (Some(a), Some(b)) = (self.exact_form(), rhs.exact_form()) {
            if let Some(linear) = join_forms(a, &b, edge) {
                return Self {
                    range,
                    linear,
                    upper: None,
                    error: Interval::point(0),
                };
            }
        }
        if self.linear.terms() != rhs.linear.terms() {
            return Self::unknown(range);
        }
        let Some(linear) = self
            .linear
            .checked_sub(&Form::constant(self.linear.constant_term()))
        else {
            return Self::unknown(range);
        };
        Self {
            range,
            linear,
            upper: self.upper.clone().filter(|x| Some(x) == rhs.upper.as_ref()),
            error: self.offset().join(rhs.offset()),
        }
    }

    fn offset(&self) -> Interval {
        self.error.add(Interval::point(self.linear.constant_term()))
    }

    pub fn exact_form(&self) -> Option<Form> {
        self.linear
            .checked_add(&Form::constant(self.error.exact()?))
    }

    pub fn delta(&self, key: &str, head: &State) -> Interval {
        let Some(diff) = self.linear.checked_sub(&origin(key)) else {
            return Interval::TOP;
        };
        diff.terms()
            .iter()
            .fold(self.offset(), |range, (axis, &k)| {
                let bound = match axis {
                    Axis::Head(name) => head.get(name).map_or(Interval::TOP, |x| x.range),
                    Axis::Join(_) => Interval(0, 1),
                };
                range.add(bound.scale(k))
            })
    }
}

fn join_forms(mut left: Form, right: &Form, edge: usize) -> Option<Form> {
    let diff = right.checked_sub(&left)?;
    for (axis, &k) in diff.terms() {
        if !matches!(axis, Axis::Join(_)) {
            return None;
        }
        if !left.terms().contains_key(axis) {
            left = left.checked_add(&Form::var(axis.clone()).checked_mul(k)?)?;
        } else if right.terms().contains_key(axis) {
            return None;
        }
    }
    left.checked_add(&Form::var(Axis::Join(edge)).checked_mul(diff.constant_term())?)
}

pub(super) type State = BTreeMap<String, Number>;

pub(super) fn merge(slot: &mut Option<State>, incoming: State, edge: usize) -> bool {
    let Some(old) = slot else {
        *slot = Some(incoming);
        return true;
    };
    let mut changed = false;
    old.retain(|name, value| {
        let Some(other) = incoming.get(name) else {
            changed = true;
            return false;
        };
        let joined = value.join(other, edge);
        changed |= *value != joined;
        *value = joined;
        true
    });
    changed
}

#[derive(Default)]
pub(super) struct Basis(BTreeMap<Option<Axis>, (Form, Value)>);

fn pivot(form: &Form) -> Option<(Option<Axis>, i128)> {
    form.terms()
        .first_key_value()
        .map(|(axis, &k)| (Some(axis.clone()), k))
        .or_else(|| (form.constant_term() != 0).then_some((None, form.constant_term())))
}

impl Basis {
    pub fn insert(&mut self, mut motion: Form, mut relation: Value) -> Option<Value> {
        while let Some((axis, k)) = pivot(&motion) {
            let Some((base, combination)) = self.0.get(&axis) else {
                self.0.insert(axis, (motion, relation));
                return None;
            };
            let (_, scale) = pivot(base)?;
            motion = motion
                .checked_mul(scale)?
                .checked_sub(&base.checked_mul(k)?)?;
            relation = relation
                .checked_mul(scale)?
                .checked_sub(&combination.checked_mul(k)?)?;
        }
        Some(relation)
    }
}

pub(super) fn forget(state: &mut State, writes: &BTreeSet<String>) {
    for (key, n) in state.iter_mut() {
        if transfer::affected(writes, key) {
            *n = Number::unknown(Interval::TOP);
        }
    }
}
