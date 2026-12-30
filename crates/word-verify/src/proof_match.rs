use std::collections::HashSet;
use word_ast::{unpack_arity, Program, UnOp};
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

fn tuple_arm(arm: &HirMatchArm) -> bool {
    let Some((tail, prefix)) = arm.body.split_last() else {
        return false;
    };
    if !matches!(&tail.kind, S::Expr(value) if value.ty == HirTy::Bool) {
        return false;
    }
    if prefix.is_empty() {
        return true;
    }
    let Some((name, id, HirTy::Struct(..))) = &arm.binding else {
        return false;
    };
    unpack_arity(name) == Some(prefix.len()) && prefix.iter().enumerate().all(|(i, stmt)| {
        matches!(&stmt.kind, S::Let {value, refinement: None, ownership: word_ast::Ownership::Copy, ..}
            if matches!(&value.kind, E::FieldAccess(base, field)
                if *field == i.to_string() && matches!(base.kind, E::Var {res:word_hir::HirVarRef::Local(local), ..} if local == *id)))
    })
}

pub(super) fn validate(source: &Program, hir: &HirProgram, error: &mut HirError) -> bool {
    if !matches!(error.code, "E_PROOF_TYPE" | "E_PROOF_PURITY") {
        return false;
    }
    let Some(owner) = hir.fn_by_name(&error.owner_crate, &error.function) else {
        return false;
    };
    let mut valid = false;
    owner.visit_proof_expressions(|expr| match &expr.kind {
        E::Match { scrutinee, arms }
            if error.code == "E_PROOF_TYPE" && error.span == scrutinee.span =>
        {
            valid = match error.message.as_str() {
                "a proof match requires an enum" => scalar_patterns(&scrutinee.ty, arms, hir),
                "proof match arms require one boolean expression" => {
                    matches!(scrutinee.ty, HirTy::Enum(..)) && arms.iter().all(tuple_arm)
                }
                _ => false,
            };
        }
        E::Call {
            target: HirCallTarget::Direct(id, _),
            ..
        } if error.code == "E_PROOF_PURITY" && error.span == expr.span => {
            let Some((_, f)) = hir
                .fns
                .iter()
                .zip(&source.functions)
                .find(|(h, _)| h.def_id == *id)
            else {
                return;
            };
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
