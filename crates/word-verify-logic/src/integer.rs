use word_ast::ast::Type;
use word_smt::{Formula, LinExpr};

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
