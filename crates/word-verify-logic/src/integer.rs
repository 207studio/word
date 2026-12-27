use crate::{facts::Facts, interval::extract_lin_bounds};
use word_ast::ast::Type;
use word_smt::{Formula, LinExpr};

pub fn product_delta(
    facts: &Facts,
    (a, b): (&LinExpr, &LinExpr),
    (x, y): (&LinExpr, &LinExpr),
) -> Option<LinExpr> {
    let offset = |lhs: &LinExpr, rhs: &LinExpr| {
        let diff = lhs.checked_sub(rhs)?;
        let (lo, hi) = extract_lin_bounds(facts, &diff)?;
        (lo == hi).then_some(lo)
    };
    let da = offset(a, x)?;
    let db = offset(b, y)?;
    b.checked_scale(da)?.checked_add(&x.checked_scale(db)?)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Sign {
    pub direction: i128,
    pub strict: bool,
}

pub struct ProductFacts {
    pub nonneg: bool,
    pub facts: Vec<Formula>,
}

pub fn product_facts(
    t: &LinExpr,
    (a, sa): (&LinExpr, Option<Sign>),
    (b, sb): (&LinExpr, Option<Sign>),
) -> ProductFacts {
    let zero = LinExpr::constant(0);
    let mut out = ProductFacts {
        nonneg: a == b,
        facts: Vec::new(),
    };
    if a.checked_scale(-1).as_ref() == Some(b) {
        out.facts.push(Formula::le(t.clone(), zero.clone()));
    }
    let (Some(sa), Some(sb)) = (sa, sb) else {
        return out;
    };
    let direction = sa.direction * sb.direction;
    let Some(signed) = t.checked_scale(direction) else {
        return out;
    };
    if direction > 0 {
        out.nonneg = true;
    } else {
        out.facts.push(Formula::ge(signed.clone(), zero));
    }
    if sa.strict && sb.strict {
        for (side, sign) in [(a, sa), (b, sb)] {
            if let Some(magnitude) = side.checked_scale(sign.direction) {
                out.facts.push(Formula::ge(signed.clone(), magnitude));
            }
        }
    }
    out
}

pub fn isqrt(n: i128) -> i128 {
    let (mut lo, mut hi) = (0i128, i128::from(u64::MAX));
    while lo < hi {
        let mid = lo + (hi - lo + 1) / 2;
        if mid.checked_mul(mid).is_some_and(|sq| sq <= n) {
            lo = mid;
        } else {
            hi = mid - 1;
        }
    }
    lo
}

pub fn bounds_of(ty: &Type) -> (i128, i128) {
    ty.int_bounds()
        .unwrap_or((i64::MIN as i128, i64::MAX as i128))
}

pub fn product_range(a: (i128, i128), b: (i128, i128)) -> Option<(i128, i128)> {
    let corners = [
        a.0.checked_mul(b.0)?,
        a.0.checked_mul(b.1)?,
        a.1.checked_mul(b.0)?,
        a.1.checked_mul(b.1)?,
    ];
    Some((*corners.iter().min()?, *corners.iter().max()?))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn product_changes_use_only_unconditional_offsets() {
        let a = LinExpr::var("a");
        let b = LinExpr::var("b");
        let x = LinExpr::var("x");
        let y = LinExpr::var("y");
        let mut facts = Facts::default();
        facts.push(Formula::eq(
            a.clone(),
            x.checked_add(&LinExpr::constant(3)).unwrap(),
        ));
        let low = y.checked_sub(&LinExpr::constant(2)).unwrap();
        let high = y.checked_add(&LinExpr::constant(2)).unwrap();
        let down = Formula::eq(b.clone(), low);
        facts.push(Formula::Or(vec![
            down.clone(),
            Formula::eq(b.clone(), high),
        ]));
        assert_eq!(product_delta(&facts, (&a, &b), (&x, &y)), None);
        facts.push(down);
        let diff = product_delta(&facts, (&a, &b), (&x, &y)).unwrap();
        for i in -8..=8 {
            for j in -8..=8 {
                let values = [("x".into(), i), ("b".into(), j - 2)].into();
                assert_eq!(diff.checked_eval(&values), Some((i + 3) * (j - 2) - i * j));
            }
        }
    }

    #[test]
    fn unrepresentable_product_difference_is_withheld() {
        let x = LinExpr::var("x");
        let y = x.checked_scale(2).unwrap();
        let a = x.checked_add(&LinExpr::constant(i128::MAX)).unwrap();
        assert_eq!(product_delta(&Facts::default(), (&a, &y), (&x, &y)), None);
    }
}
