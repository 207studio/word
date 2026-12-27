use super::{BinOp, Expr, ExprKind, Type, UnOp};

fn promoted(ty: Type) -> Type {
    match ty {
        Type::U8 => Type::I64,
        other => other,
    }
}

fn operand_type(mut expr: &Expr, lookup: &impl Fn(&str) -> Option<Type>) -> Option<Type> {
    let mut pending = Vec::new();
    while let ExprKind::BinOp(op, lhs, rhs) = &expr.kind {
        pending.push((*op, rhs));
        expr = lhs;
    }
    let mut ty = match &expr.kind {
        ExprKind::Var(name) => lookup(name).filter(Type::is_integer),
        ExprKind::SpecInt(_) => Some(Type::U64),
        ExprKind::Cast(_, ty) if ty.is_integer() => Some(ty.clone()),
        ExprKind::UnOp(UnOp::Neg, inner) => operand_type(inner, lookup).map(promoted),
        _ => None,
    };
    for (op, rhs) in pending.into_iter().rev() {
        ty = match op {
            BinOp::Shr => ty,
            BinOp::Shl => ty.map(promoted),
            _ => match (ty, operand_type(rhs, lookup)) {
                (Some(a), Some(b)) if a.can_widen_to(&b) => Some(promoted(b)),
                (a, b) => a.or(b).map(promoted),
            },
        };
    }
    ty
}

pub fn const_shift(
    op: BinOp,
    lhs: &Expr,
    value: i128,
    amount: i128,
    owner: &Type,
    lookup: impl Fn(&str) -> Option<Type>,
) -> Result<i128, u32> {
    let ty = operand_type(lhs, &lookup).unwrap_or(match owner {
        Type::U64 | Type::Usize => Type::U64,
        _ => Type::I64,
    });
    let ty = if op == BinOp::Shl { promoted(ty) } else { ty };
    let width = ty.bit_width().unwrap_or(64);
    let k = u32::try_from(amount)
        .ok()
        .filter(|&n| n < width)
        .ok_or(width)?;
    if op == BinOp::Shr {
        return Ok(value >> k);
    }
    let sign = if ty.is_signed_int() {
        1 << (width - 1)
    } else {
        0
    };
    let bits = (value << k) & ((1 << width) - 1);
    Ok((bits ^ sign) - sign)
}
