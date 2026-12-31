use std::collections::HashSet;
use word_ast::{BinOp, Ownership, Program, Type, UnOp};
use word_hir::{
    HirCallTarget, HirError, HirExprKind as E, HirMatchArm, HirProgram, HirStmtKind as S, HirTy,
};

fn scalar_patterns(ty: &HirTy, arms: &[HirMatchArm], hir: &HirProgram) -> bool {
    let boolean = *ty == HirTy::Bool;
    let bounds = ty.to_ast(&hir.defs).int_bounds();
    let mut seen = HashSet::new();
    let mut complete = false;
    for arm in arms {
        if complete || arm.inout || arm.binding.is_some() {
            return false;
        }
        let Some(pattern) = &arm.pattern else {
            complete = true;
            continue;
        };
        let n = match &pattern.kind {
            E::Bool(b) if boolean => i128::from(*b),
            E::Int(n) if !boolean => i128::from(*n),
            E::SpecInt(n) if !boolean => n.0,
            E::UnOp(UnOp::Neg, e) if !boolean => match e.kind {
                E::Int(n) => -i128::from(n),
                _ => return false,
            },
            _ => return false,
        };
        if !seen.insert(n) || !boolean && !bounds.is_some_and(|(a, b)| (a..=b).contains(&n)) {
            return false;
        }
        complete = boolean && seen.len() == 2;
    }
    complete && (boolean || bounds.is_some())
}

fn pattern_arm(arm: &HirMatchArm, hir: &HirProgram, literal: bool) -> bool {
    use word_hir::HirVarRef;
    let Some((tail, prefix)) = arm.body.split_last() else {
        return false;
    };
    if arm.inout || !matches!(&tail.kind, S::Expr(value) if value.ty == HirTy::Bool) {
        return false;
    }
    let mut sources = HashSet::new();
    if let Some((_, id, _)) = &arm.binding {
        sources.insert(HirVarRef::Local(*id));
    }
    for (i, stmt) in prefix.iter().enumerate() {
        let S::Let {
            local,
            name,
            value,
            refinement: None,
            ownership: Ownership::Copy | Ownership::View,
            ..
        } = &stmt.kind
        else {
            return false;
        };
        if literal
            && matches!(&value.kind, E::FieldAccess(parent, _) if matches!(parent.kind, E::FieldAccess(..)))
        {
            return false;
        }
        let mut base = value;
        while let E::FieldAccess(parent, field) = &base.kind {
            let HirTy::Struct(id, _) = parent.ty else {
                return false;
            };
            if !hir
                .struct_by_def(id)
                .is_some_and(|s| s.fields.iter().any(|(n, _)| n == field))
            {
                return false;
            }
            base = parent;
        }
        match &base.kind {
            E::Var { res, .. } if sources.contains(res) => {}
            E::Var {
                res: res @ (HirVarRef::Local(_) | HirVarRef::Ret),
                ..
            } if arm.binding.is_none()
                && matches!(value.kind, E::FieldAccess(..))
                && sources.is_empty() =>
            {
                sources.insert(*res);
            }
            E::StructLit { .. }
                if i == 0 && arm.binding.is_none() && name.starts_with("__pattern_subject_") => {}
            _ => return false,
        }
        if name.starts_with("__pattern_") || word_ast::unpack_arity(name).is_some() {
            sources.insert(HirVarRef::Local(*local));
        }
    }
    true
}

pub(super) fn if_values(expr: &word_hir::HirExpr) -> Option<[&word_hir::HirExpr; 2]> {
    let E::If {
        cond,
        then_body,
        else_body,
    } = &expr.kind
    else {
        return None;
    };
    if cond.ty != HirTy::Bool {
        return None;
    }
    let [left, right] = [then_body, else_body].map(|body| match body.as_slice() {
        [word_hir::HirStmt {
            kind: S::Expr(value),
            ..
        }] if value.ty == expr.ty => Some(value),
        _ => None,
    });
    Some([left?, right?])
}

fn layout_call(expr: &word_hir::HirExpr, hir: &HirProgram, layouts: &crate::TypeLayouts) -> bool {
    let E::Call { target, args } = &expr.kind else {
        return false;
    };
    let (name, types) = match target {
        HirCallTarget::Intrinsic(word_hir::IntrinsicKind::MemSizeOf, name, types)
            if name == "mem.size_of" =>
        {
            (name, types)
        }
        HirCallTarget::Unresolved(name, types) if name == "mem.align_of" => (name, types),
        _ => return false,
    };
    args.is_empty()
        && matches!(types.as_slice(), [ty] if crate::intrinsics::layout_value(layouts, name, &ty.to_ast(&hir.defs)).is_some())
}

pub(super) fn validate(
    source: &Program,
    hir: &HirProgram,
    layouts: &crate::TypeLayouts,
    error: &mut HirError,
) -> bool {
    if !matches!(error.code, "E_PROOF_TYPE" | "E_PROOF_PURITY") {
        return false;
    }
    let Some(owner) = hir.fn_by_name(&error.owner_crate, &error.function) else {
        return false;
    };
    if owner.is_ghost
        && error.code == "E_PROOF_TYPE"
        && error.message == "a proof match requires an enum"
        && owner.body.iter().any(|stmt| match &stmt.kind {
            S::Match { scrutinee, arms }
            | S::LetMatch {
                scrutinee, arms, ..
            } => scrutinee.span == error.span && scalar_patterns(&scrutinee.ty, arms, hir),
            _ => false,
        })
    {
        return true;
    }
    let mut valid = false;
    owner.visit_proof_expressions(|expr| match &expr.kind {
        E::Call { .. }
            if error.code == "E_PROOF_PURITY"
                && error.span == expr.span
                && error.message == "proof calls require a statically known pure function"
                && layout_call(expr, hir, layouts) =>
        {
            valid = true;
        }
        E::BinOp(op, left, right)
            if error.code == "E_PROOF_TYPE"
                && error.span == expr.span
                && error.message.starts_with("invalid proof operands")
                && (crate::numeric::is_comparison(*op)
                    || matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod)) =>
        {
            let layout = |e: &word_hir::HirExpr| layout_call(e, hir, layouts);
            let compatible = |e: &word_hir::HirExpr| {
                e.ty.to_ast(&hir.defs).can_widen_to(&Type::I64) || layout(e)
            };
            valid = layout(left) && compatible(right) || layout(right) && compatible(left);
        }
        E::If { .. }
            if owner.is_proof()
                && error.code == "E_PROOF_PURITY"
                && error.span == expr.span
                && error.message.starts_with("unsupported control flow") =>
        {
            valid = if_values(expr).is_some();
        }
        E::Match { scrutinee, arms }
            if error.code == "E_PROOF_TYPE" && error.span == scrutinee.span =>
        {
            valid = match error.message.as_str() {
                "a proof match requires an enum" => scalar_patterns(&scrutinee.ty, arms, hir),
                "proof match arms require one boolean expression" => {
                    let record = matches!(scrutinee.kind, E::Bool(true))
                        && matches!(arms.as_slice(), [arm] if arm.pattern.is_none() && arm.binding.is_none());
                    (record || matches!(scrutinee.ty, HirTy::Enum(..)))
                        && arms.iter().all(|arm| pattern_arm(arm, hir, matches!(scrutinee.kind, E::EnumVariant { .. })))
                }
                _ => false,
            };
        }
        E::Call {
            target: HirCallTarget::Direct(id, _),
            ..
        } if error.code == "E_PROOF_PURITY" && error.span == expr.span => {
            let Some((decl, f)) = hir
                .fns
                .iter()
                .zip(&source.functions)
                .find(|(h, _)| h.def_id == *id)
            else {
                return;
            };
            if let [word_hir::HirStmt {kind:S::Return(expr),..}] = decl.body.as_slice() {
                valid = error.message.starts_with("proof depends on impure function ")
                    && !f.is_proof() && f.ret_ty == Type::I64
                    && f.params.iter().all(|p| p.ty.is_integer() || p.ty == Type::Bool)
                    && crate::summary::pure_return(f).is_some()
                    && layout_call(expr,hir,layouts);
                return;
            }
            if f.is_proof()
                || f.is_extern_c
                || !f.effects.is_empty()
                || matches!(
                    f.body.as_slice(),
                    [word_ast::Stmt {
                        kind: word_ast::StmtKind::Return(_),
                        ..
                    }]
                )
            {
                return;
            }
            if crate::summary::pure_return(f).is_some() {
                valid = error.message.starts_with("proof requires ")
                    && hir
                        .summaries
                        .get_for_callee(&f.crate_name, &f.name)
                        .is_some_and(|s| {
                            !s.in_recursive_scc
                                && s.transitive_effects.is_empty()
                                && s.mutates_params.is_empty()
                        });
            } else {
                error.message = format!(
                    "contract helper '{}' must be a single pure return expression or ghost fn",
                    f.name
                );
            }
        }
        _ => {}
    });
    valid
}
