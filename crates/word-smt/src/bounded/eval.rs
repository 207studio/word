use super::{single, Binding, Formula, LinExpr, Theory};
use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet, HashMap};

pub(super) type Instances<'a> = BTreeMap<&'a str, BTreeSet<i128>>;
type Operation = fn(i128, i128) -> Option<i128>;

pub enum Input<'a> {
    Scalar(&'a str),
    Cell(&'a str, i128),
}

enum CellValue<'a> {
    Known(i128),
    Linear(&'a LinExpr),
}

pub fn cell_name(array: &str, index: i128) -> String {
    format!("$cell:{}:{array}:{index}", array.len())
}

pub fn cell_default_name(array: &str) -> String {
    format!("$default:{array}")
}

impl Theory {
    pub fn evaluate(
        &self,
        f: &Formula,
        fuel: &mut usize,
        input: impl FnMut(Input<'_>) -> Option<i128>,
    ) -> Option<bool> {
        self.evaluate_with::<Operation>(f, Cell::from_mut(fuel), input, |_| None)
    }

    pub fn evaluate_with<'a, Op: Fn(i128, i128) -> Option<i128>>(
        &'a self,
        f: &Formula,
        fuel: &Cell<usize>,
        input: impl FnMut(Input<'_>) -> Option<i128>,
        binary: impl Fn(&str) -> Option<(&'a LinExpr, &'a LinExpr, Op)>,
    ) -> Option<bool> {
        Eval {
            instances: None,
            bindings: &HashMap::new(),
            binary,
            theory: self,
            env: BTreeMap::new(),
            fuel,
            input,
        }
        .formula(f, 0)
    }

    pub fn evaluate_linear(
        &self,
        e: &LinExpr,
        fuel: &Cell<usize>,
        input: impl FnMut(Input<'_>) -> Option<i128>,
    ) -> Option<i128> {
        Eval {
            instances: None,
            bindings: &HashMap::new(),
            binary: |_: &str| None::<(_, _, Operation)>,
            theory: self,
            env: BTreeMap::new(),
            fuel,
            input,
        }
        .lin(e, 0)
    }

    pub(super) fn evaluate_model<'a>(
        &'a self,
        f: &Formula,
        model: &BTreeMap<String, i128>,
        bindings: &HashMap<&'a str, Binding<'a>>,
        fuel: &mut usize,
        instances: Option<&mut Instances<'a>>,
    ) -> Option<bool> {
        Eval {
            theory: self,
            env: BTreeMap::new(),
            fuel: Cell::from_mut(fuel),
            instances,
            bindings,
            binary: |_: &str| None::<(_, _, Operation)>,
            input: |input: Input<'_>| {
                let value = match input {
                    Input::Scalar(n) => model.get(n),
                    Input::Cell(array, i) => model
                        .get(&cell_name(array, i))
                        .or_else(|| model.get(&cell_default_name(array))),
                };
                Some(value.copied().unwrap_or_default())
            },
        }
        .formula(f, 0)
    }

    pub fn is_atom(&self, name: &str) -> bool {
        self.quantifiers.contains_key(name) || self.reads.contains_key(name)
    }

    pub fn is_quantifier(&self, e: &LinExpr) -> bool {
        single(e).is_some_and(|n| self.quantifiers.contains_key(n))
    }

    pub fn read_index(&self, read: &LinExpr) -> Option<&LinExpr> {
        self.reads.get(single(read)?).map(|(_, index)| index)
    }

    pub fn has_element_data(&self, array: &str) -> bool {
        self.constants.contains_key(array)
            || self.vectors.contains_key(array)
            || self.writes.contains_key(array)
            || self.choices.contains_key(array)
            || self.reads.values().any(|(source, _)| source == array)
            || self.writes.values().any(|write| write.base == array)
            || self
                .choices
                .values()
                .any(|(_, yes, no)| yes == array || no == array)
    }
}

struct Eval<'a, 'b, F, B> {
    instances: Option<&'b mut Instances<'a>>,
    bindings: &'b HashMap<&'a str, Binding<'a>>,
    binary: B,
    theory: &'a Theory,
    env: BTreeMap<&'a str, i128>,
    fuel: &'b Cell<usize>,
    input: F,
}

impl<'a, F, B, Op> Eval<'a, '_, F, B>
where
    F: FnMut(Input<'_>) -> Option<i128>,
    B: Fn(&str) -> Option<(&'a LinExpr, &'a LinExpr, Op)>,
    Op: Fn(i128, i128) -> Option<i128>,
{
    fn step(&mut self, depth: usize) -> Option<()> {
        if depth > super::MAX_DEPTH {
            return None;
        }
        self.fuel.set(self.fuel.get().checked_sub(1)?);
        Some(())
    }

    fn formula(&mut self, f: &Formula, depth: usize) -> Option<bool> {
        self.step(depth)?;
        match f {
            Formula::True => Some(true),
            Formula::False => Some(false),
            Formula::Unknown(_) => None,
            Formula::Not(inner) => Some(!self.formula(inner, depth + 1)?),
            Formula::And(fs) | Formula::Or(fs) => {
                let decisive = matches!(f, Formula::Or(_));
                for child in fs {
                    if self.formula(child, depth + 1)? == decisive {
                        return Some(decisive);
                    }
                }
                Some(!decisive)
            }
            Formula::Le(e) => {
                if let Some((a, b, strict)) = self.theory.bag_comparison(e) {
                    let left = self.histogram(self.theory.bag(a)?, depth + 1)?;
                    let right = self.histogram(self.theory.bag(b)?, depth + 1)?;
                    let first = left
                        .keys()
                        .chain(right.keys())
                        .filter(|k| left.get(k) != right.get(k))
                        .min();
                    return Some(first.map_or(!strict, |k| left.get(k) < right.get(k)));
                }
                let Some(q) = single(e).and_then(|n| self.theory.quantifiers.get(n)) else {
                    return Some(self.lin(e, depth + 1)? <= 0);
                };
                let mut i = self.lin(&q.range.lower, depth + 1)?;
                let end = self.lin(&q.range.upper, depth + 1)?;
                let mut result = q.forall;
                let previous = self.env.get(q.binder.as_str()).copied();
                while i < end || q.range.inclusive && i == end {
                    self.env.insert(&q.binder, i);
                    if self.formula(&q.body, depth + 1)? != q.forall {
                        result = !q.forall;
                        let Some(instances) = &mut self.instances else {
                            break;
                        };
                        instances.entry(&q.binder).or_default().insert(i);
                    }
                    if i == end {
                        break;
                    }
                    i = i.checked_add(1)?;
                }
                self.env.remove(q.binder.as_str());
                if let Some(v) = previous {
                    self.env.insert(&q.binder, v);
                }
                Some(result)
            }
        }
    }

    fn lin(&mut self, e: &LinExpr, depth: usize) -> Option<i128> {
        self.step(depth)?;
        let mut sum = e.constant;
        let mut terms = e.coeffs.iter();
        let mut pending = Vec::<(i128, i128, _)>::new();
        loop {
            let Some((n, k)) = terms.next() else {
                let Some((base, scale, rest)) = pending.pop() else {
                    return Some(sum);
                };
                sum = base.checked_add(scale.checked_mul(sum)?)?;
                terms = rest;
                continue;
            };
            let v = if let Some(value) = self.env.get(n.as_str()) {
                *value
            } else if let Some((array, index)) = self.theory.reads.get(n) {
                let i = self.lin(index, depth + 1)?;
                match self.cell(array, i, depth + 1)? {
                    CellValue::Known(value) => value,
                    CellValue::Linear(value) => {
                        self.step(depth)?;
                        if sum != 0 || *k != 1 || terms.len() != 0 {
                            pending.push((sum, *k, terms));
                        }
                        terms = value.coeffs.iter();
                        sum = value.constant;
                        continue;
                    }
                }
            } else if self.theory.quantifiers.contains_key(n) {
                return None;
            } else if let Some(binding) = self.bindings.get(n.as_str()) {
                self.binding(binding, depth + 1)?
            } else if let Some((lhs, rhs, op)) = (self.binary)(n) {
                op(self.lin(lhs, depth + 1)?, self.lin(rhs, depth + 1)?)?
            } else {
                (self.input)(Input::Scalar(n))?
            };
            sum = sum.checked_add(k.checked_mul(v)?)?;
        }
    }

    fn binding(&mut self, binding: &Binding<'a>, depth: usize) -> Option<i128> {
        use crate::smtlib2::Arithmetic;
        match binding {
            Binding::Linear(e) => self.lin(e, depth),
            Binding::Binary(op, a, b) => {
                let a = self.lin(a, depth)?;
                let b = self.lin(b, depth)?;
                match op {
                    Arithmetic::Product => a.checked_mul(b),
                    Arithmetic::Quotient { min } | Arithmetic::Remainder { min }
                        if *min < 0 && a == *min && b == -1 =>
                    {
                        None
                    }
                    Arithmetic::Quotient { .. } => a.checked_div(b),
                    Arithmetic::Remainder { .. } => a.checked_rem(b),
                }
            }
            Binding::Branch(yes, a, no, b) => {
                match (self.formula(yes, depth)?, self.formula(no, depth)?) {
                    (true, false) => self.lin(a, depth),
                    (false, true) => self.lin(b, depth),
                    _ => None,
                }
            }
            Binding::Truth(yes, no) => {
                let value = self.formula(yes, depth)?;
                (value != self.formula(no, depth)?).then_some(i128::from(value))
            }
            Binding::Unsupported(..) => None,
        }
    }

    fn histogram(
        &mut self,
        (array, length): (&'a str, &'a LinExpr),
        depth: usize,
    ) -> Option<BTreeMap<i128, usize>> {
        let len = usize::try_from(self.lin(length, depth)?).ok()?;
        if len > self.fuel.get() {
            return None;
        }
        let mut counts = BTreeMap::new();
        for i in 0..len {
            let value = match self.cell(array, i as i128, depth + 1)? {
                CellValue::Known(value) => value,
                CellValue::Linear(value) => self.lin(value, depth + 1)?,
            };
            *counts.entry(value).or_default() += 1;
        }
        Some(counts)
    }

    fn cell(&mut self, mut array: &'a str, index: i128, depth: usize) -> Option<CellValue<'a>> {
        loop {
            self.step(depth)?;
            if let Some(w) = self.theory.writes.get(array) {
                if self.lin(&w.index, depth + 1)? == index {
                    return Some(CellValue::Linear(&w.value));
                }
                array = &w.base;
            } else if let Some((guard, yes, no)) = self.theory.choices.get(array) {
                array = if self.formula(guard, depth + 1)? {
                    yes
                } else {
                    no
                };
            } else if let Some(v) = self.theory.constants.get(array) {
                return Some(CellValue::Linear(v));
            } else if let Some(cells) = self.theory.vectors.get(array) {
                return cells
                    .get(usize::try_from(index).ok()?)
                    .map(CellValue::Linear);
            } else if array == "$empty_domain" {
                return Some(CellValue::Known(0));
            } else if array.starts_with("$bag:") {
                return None;
            } else {
                return (self.input)(Input::Cell(array, index)).map(CellValue::Known);
            }
        }
    }
}
