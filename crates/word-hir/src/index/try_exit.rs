use crate::{
    DefId, HirEnum, HirExpr, HirExprKind, HirFn, HirMatchArm, HirProgram, HirStmt, HirStmtKind,
    HirTy, HirVarRef,
};

fn bound_value(f: &HirFn, arm: &HirMatchArm, ty: &HirTy, value: Option<&HirExpr>) -> bool {
    let Some((name, id, bound)) = &arm.binding else {
        return false;
    };
    bound == ty
        && f.locals.get(id.0 as usize).is_some_and(|l| l.ty == *ty)
        && value.is_none_or(|e| {
            e.ty == *ty && matches!(&e.kind, HirExprKind::Var { name: n, res: HirVarRef::Local(local) } if n == name && local == id)
        })
}

fn pattern<'a>(arm: &'a HirMatchArm, source: &HirExpr, input: &HirEnum) -> Option<&'a str> {
    let p = arm.pattern.as_ref()?;
    match &p.kind {
        HirExprKind::EnumVariant {
            def: Some(d),
            enum_name,
            variant,
            payload: None,
        } if *d == input.def && *enum_name == input.name && p.ty == source.ty => Some(variant),
        _ => None,
    }
}

pub(super) fn valid(
    hir: &HirProgram,
    owner: DefId,
    stmt: &HirStmt,
    source: &HirExpr,
    arms: &[HirMatchArm],
) -> bool {
    if !arms.first().is_some_and(|a| {
        a.binding
            .as_ref()
            .is_some_and(|(name, _, _)| name.starts_with("__try_ok_"))
            && a.pattern.as_ref().is_some_and(|p| p.span == stmt.span)
    }) {
        return true;
    }
    let (Some(f), [success, residual], HirTy::Enum(src, args)) =
        (hir.fn_by_def(owner), arms, &source.ty)
    else {
        return false;
    };
    let HirTy::Enum(dst, ret_args) = &f.ret_ty else {
        return false;
    };
    let (Some(input), Some(output)) = (hir.enum_by_def(*src), hir.enum_by_def(*dst)) else {
        return false;
    };
    let (Some(ok), Some(err)) = (
        pattern(success, source, input),
        pattern(residual, source, input),
    ) else {
        return false;
    };
    let Some(ty) = input.payload_ty(args, ok) else {
        return false;
    };
    let value = match (&stmt.kind, success.body.as_slice()) {
        (
            HirStmtKind::LetMatch {
                ty: result, local, ..
            },
            [s],
        ) if *result == ty && f.locals.get(local.0 as usize).is_some_and(|l| l.ty == ty) => {
            let HirStmtKind::Expr(e) = &s.kind else {
                return false;
            };
            Some(e)
        }
        (HirStmtKind::Match { .. }, []) => None,
        _ => return false,
    };
    if !bound_value(f, success, &ty, value) {
        return false;
    }
    let [HirStmt {
        kind: HirStmtKind::Return(ret),
        ..
    }] = residual.body.as_slice()
    else {
        return false;
    };
    let HirExprKind::EnumVariant {
        def: Some(id),
        enum_name,
        variant,
        payload,
    } = &ret.kind
    else {
        return false;
    };
    if id != dst || *enum_name != output.name || ret.ty != f.ret_ty || variant != err {
        return false;
    }
    match (
        ok,
        err,
        input.payload_ty(args, err),
        output.payload_ty(ret_args, err),
        payload,
    ) {
        ("Some", "None", None, None, None) => {
            residual.binding.is_none() && output.variants.iter().any(|v| v.name == err)
        }
        ("Ok", "Err", Some(a), Some(b), Some(e)) => a == b && bound_value(f, residual, &a, Some(e)),
        _ => false,
    }
}
