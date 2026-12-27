use super::{cell_name, exhausted, Checked, Formula, LinExpr, Query, Theory};
use std::collections::{BTreeMap, BTreeSet};

impl Theory {
    pub(super) fn bag(&self, name: &str) -> Option<(&str, &LinExpr)> {
        let (array, length) = self.reads.get(name)?;
        Some((array.strip_prefix("$bag:")?, length))
    }

    pub(super) fn bag_comparison<'a>(&self, e: &'a LinExpr) -> Option<(&'a str, &'a str, bool)> {
        if e.coeffs.len() != 2 || !matches!(e.constant, 0 | 1) {
            return None;
        }
        let (a, ka) = e.coeffs.first_key_value()?;
        let (b, kb) = e.coeffs.last_key_value()?;
        self.bag(a)?;
        self.bag(b)?;
        match (ka, kb) {
            (1, -1) => Some((a, b, e.constant == 1)),
            (-1, 1) => Some((b, a, e.constant == 1)),
            _ => None,
        }
    }
}

struct Prefix {
    name: String,
    length: LinExpr,
    cells: Vec<(i128, LinExpr)>,
}

impl Prefix {
    fn guard(&self) -> Formula {
        Formula::ne(
            self.length.clone(),
            LinExpr::constant(self.cells.len() as i128),
        )
    }

    fn refinement(&self, other: &Self, ids_equal: bool) -> Option<Formula> {
        let mismatch = self
            .cells
            .iter()
            .zip(&other.cells)
            .find(|(x, y)| x.0 != y.0);
        let equal_lengths = self.cells.len() == other.cells.len();
        let same = equal_lengths && mismatch.is_none();
        if same == ids_equal {
            return None;
        }
        let mut clause = vec![self.guard(), other.guard()];
        let a = LinExpr::var(&self.name);
        let b = LinExpr::var(&other.name);
        if same {
            clause.push(Formula::eq(a, b));
            for ((_, x), (_, y)) in self.cells.iter().zip(&other.cells) {
                clause.push(Formula::ne(x.clone(), y.clone()));
            }
        } else {
            if let Some((x, y)) = mismatch.filter(|_| equal_lengths) {
                let (excess, deficit, (value, pivot)) = if x.0 < y.0 {
                    (self, other, x)
                } else {
                    (other, self, y)
                };
                for (v, cell) in &deficit.cells {
                    if v != value {
                        clause.push(Formula::eq(cell.clone(), pivot.clone()));
                    }
                }
                for (v, cell) in &excess.cells {
                    if v == value && cell != pivot {
                        clause.push(Formula::ne(cell.clone(), pivot.clone()));
                    }
                }
            }
            clause.push(Formula::ne(a, b));
        }
        Some(Formula::Or(clause))
    }
}

impl Query<'_> {
    pub(super) fn complete_bags(
        &mut self,
        bags: &BTreeMap<String, i128>,
        model: &mut BTreeMap<String, i128>,
    ) {
        let mut groups = BTreeMap::new();
        for (name, id) in bags {
            let Some((array, length)) = self.lookup(name) else {
                continue;
            };
            let Some(array) = array.strip_prefix("$bag:") else {
                continue;
            };
            if self.source.writes.contains_key(array)
                || self.source.choices.contains_key(array)
                || self.source.constants.contains_key(array)
                || self.source.vectors.contains_key(array)
            {
                continue;
            }
            let Some(n) = length
                .checked_eval(model)
                .and_then(|n| usize::try_from(n).ok())
            else {
                continue;
            };
            groups
                .entry((*id, n))
                .or_insert_with(BTreeSet::new)
                .insert(array.to_owned());
        }
        for ((_, n), arrays) in groups {
            if arrays.len() < 2 || n > self.work / arrays.len() {
                continue;
            }
            self.work -= n * arrays.len();
            let mut required = BTreeMap::<i128, usize>::new();
            let mut partial = Vec::new();
            for array in arrays {
                let mut missing = Vec::new();
                let mut counts = BTreeMap::new();
                for i in 0..n {
                    let key = cell_name(&array, i as i128);
                    if let Some(&v) = model.get(&key) {
                        let count = counts.entry(v).or_insert(0);
                        *count += 1;
                        let total = required.entry(v).or_default();
                        *total = (*total).max(*count);
                    } else {
                        missing.push(key);
                    }
                }
                partial.push((missing, counts));
            }
            if required.values().sum::<usize>() > n {
                continue;
            }
            for (missing, counts) in partial {
                let values = required.iter().flat_map(|(&value, &total)| {
                    std::iter::repeat_n(
                        value,
                        total - counts.get(&value).copied().unwrap_or_default(),
                    )
                });
                model.extend(missing.into_iter().zip(values));
            }
        }
    }

    pub(super) fn refine_bags(
        &mut self,
        bags: BTreeMap<String, i128>,
        model: &BTreeMap<String, i128>,
    ) -> Checked<Option<Formula>> {
        let start = self.reads.len();
        let mut prefixes = Vec::new();
        for (name, id) in bags {
            let (array, length) = self.lookup(&name).ok_or_else(exhausted)?.clone();
            let array = array.strip_prefix("$bag:").ok_or_else(exhausted)?;
            let n = length
                .checked_eval(model)
                .and_then(|v| usize::try_from(v).ok())
                .ok_or_else(exhausted)?;
            self.work = self.work.checked_sub(n).ok_or_else(exhausted)?;
            let mut cells = Vec::with_capacity(n);
            for i in 0..n {
                let cell = self.read(array, LinExpr::constant(i as i128))?;
                cells.push((cell.checked_eval(model).ok_or_else(exhausted)?, cell));
            }
            cells.sort_by_key(|x| x.0);
            let prefix = Prefix {
                name,
                length,
                cells,
            };
            for (other_id, other) in &prefixes {
                self.charge()?;
                if let Some(lemma) = prefix.refinement(other, id == *other_id) {
                    self.frames(start)?;
                    return Ok(Some(lemma));
                }
            }
            prefixes.push((id, prefix));
        }
        if start != self.reads.len() {
            self.frames(start)?;
            return Ok(Some(Formula::True));
        }
        Ok(None)
    }
}
