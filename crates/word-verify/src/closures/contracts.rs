use super::{error, Effects};
use word_ast::*;

fn interval(ty: &Type, range: Option<CallableRange>, span: Span) -> Result<(i128, i128), String> {
    let Some((min, max)) = ty.int_bounds() else {
        if range.is_some() && !ty.contains_generic() {
            return Err(error(span, "E_CLOSURE_RANGE: expected an integer type"));
        }
        return Ok((i128::MIN, i128::MAX));
    };
    let Some(r) = range else {
        return Ok((min, max));
    };
    let last = r.upper.checked_sub(i128::from(!r.upper_closed));
    if r.lower < min || last.is_none_or(|n| n < r.lower || n > max) {
        return Err(error(span, "E_CLOSURE_RANGE: invalid integer interval"));
    }
    Ok((r.lower, last.unwrap()))
}

fn subset(a: (i128, i128), b: (i128, i128)) -> bool {
    b.0 <= a.0 && a.1 <= b.1
}

pub(super) fn validate(bound: &CallableBound) -> Result<(), String> {
    for input in &bound.inputs {
        interval(&input.ty, input.refinement, bound.span)?;
    }
    interval(&bound.result.ty, bound.result.refinement, bound.span)?;
    Ok(())
}

pub(super) fn excess(allowed: &[String], effects: &Effects) -> Option<String> {
    let budget = allowed.iter().cloned().collect();
    let effect = effects
        .iter()
        .find(|e| !word_cap::effect_permitted_by_budget(&budget, e))?;
    let bound = if allowed.is_empty() {
        "eff {}".into()
    } else {
        format!("eff {{ {} }}", allowed.join(", "))
    };
    Some(format!(
        "callback requires effect `{effect}`, exceeding bound `{bound}`"
    ))
}

pub(super) fn admit(allowed: &[String], effects: &Effects, span: Span) -> Result<(), String> {
    if let Some(detail) = excess(allowed, effects) {
        return Err(error(span, &format!("E_CLOSURE_EFFECT: {detail}")));
    }
    Ok(())
}

pub(super) fn compatible(
    actual: &CallableBound,
    expected: &CallableBound,
    concrete: bool,
    defer_to_mono: bool,
    span: Span,
) -> Result<(), String> {
    if actual.inputs.len() != expected.inputs.len() {
        return Err(error(
            span,
            "E_CLOSURE_ARITY: incompatible number of parameters",
        ));
    }
    for (a, e) in actual.inputs.iter().zip(&expected.inputs) {
        if a.ownership != e.ownership {
            return Err(error(
                span,
                "E_CLOSURE_MODE: incompatible parameter ownership",
            ));
        }
        if concrete && defer_to_mono {
            continue;
        }
        let given = interval(&a.ty, a.refinement, span)?;
        let required = interval(&a.ty, e.refinement, span)?;
        if !subset(required, given) || (a.ownership == Ownership::Inout && !subset(given, required))
        {
            return Err(error(
                span,
                "E_CLOSURE_RANGE: callback input does not cover the required range",
            ));
        }
    }
    let a = &actual.result;
    if (!concrete || a.refinement.is_some())
        && !subset(
            interval(&a.ty, a.refinement, span)?,
            interval(&a.ty, expected.result.refinement, span)?,
        )
    {
        return Err(error(
            span,
            "E_CLOSURE_RANGE: callback result guarantee is too weak",
        ));
    }
    Ok(())
}

pub(super) fn argument(input: &CallableParam, arg: &Expr) -> Result<(), String> {
    if input.refinement.is_none() {
        return Ok(());
    }
    let value = match &arg.kind {
        ExprKind::Int(i) => i128::from(*i),
        ExprKind::SpecInt(i) => i.0,
        ExprKind::UnOp(UnOp::Neg, inner) => match inner.kind {
            ExprKind::Int(i) => -i128::from(i),
            _ => return Ok(()),
        },
        _ => return Ok(()),
    };
    if !subset(
        (value, value),
        interval(&input.ty, input.refinement, arg.span)?,
    ) {
        return Err(error(
            arg.span,
            "E_CLOSURE_RANGE: callback argument outside its declared range",
        ));
    }
    Ok(())
}
