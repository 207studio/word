use std::collections::BTreeMap;
use word_smt::LinExpr;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Affine<P: Ord> {
    terms: BTreeMap<P, i128>,
    constant: i128,
}

impl<P: Ord> Affine<P> {
    pub fn constant(value: i128) -> Self {
        Self {
            terms: BTreeMap::new(),
            constant: value,
        }
    }

    pub fn var(place: P) -> Self {
        Self {
            terms: BTreeMap::from([(place, 1)]),
            constant: 0,
        }
    }

    pub fn terms(&self) -> &BTreeMap<P, i128> {
        &self.terms
    }

    pub fn constant_term(&self) -> i128 {
        self.constant
    }

    pub fn checked_encode(
        &self,
        mut resolve: impl FnMut(&P) -> Option<LinExpr>,
    ) -> Option<LinExpr> {
        self.terms.iter().try_fold(
            LinExpr::constant(self.constant),
            |sum, (place, &coefficient)| {
                sum.checked_add(&resolve(place)?.checked_scale(coefficient)?)
            },
        )
    }
}

impl<P: Ord + Clone> Affine<P> {
    pub fn checked_add(&self, rhs: &Self) -> Option<Self> {
        self.combine(rhs, i128::checked_add)
    }

    pub fn checked_sub(&self, rhs: &Self) -> Option<Self> {
        self.combine(rhs, i128::checked_sub)
    }

    fn combine(&self, rhs: &Self, op: fn(i128, i128) -> Option<i128>) -> Option<Self> {
        let constant = op(self.constant, rhs.constant)?;
        let mut terms = self.terms.clone();
        for (place, &coefficient) in &rhs.terms {
            let value = op(terms.get(place).copied().unwrap_or(0), coefficient)?;
            if value == 0 {
                terms.remove(place);
            } else {
                terms.insert(place.clone(), value);
            }
        }
        Some(Self { terms, constant })
    }

    pub fn checked_mul(&self, factor: i128) -> Option<Self> {
        if factor == 0 {
            return Some(Self::constant(0));
        }
        let mut result = self.clone();
        result.constant = result.constant.checked_mul(factor)?;
        for coefficient in result.terms.values_mut() {
            *coefficient = coefficient.checked_mul(factor)?;
        }
        Some(result)
    }

    pub fn checked_neg(&self) -> Option<Self> {
        self.checked_mul(-1)
    }
}
