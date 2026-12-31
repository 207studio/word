use std::collections::HashSet;
use word_ast::{tuple_arity, unpack_arity, Program, UnOp};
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
    if let (Some((name, id, ty)), [alias]) = (&arm.binding, prefix) {
        if name.starts_with("__pattern_payload_")
            && matches!(&alias.kind,
            S::Let {value,refinement:None,ownership:word_ast::Ownership::Copy|word_ast::Ownership::View,..}
            if &value.ty==ty && matches!(value.kind,E::Var{res:word_hir::HirVarRef::Local(local),..} if local==*id))
        {
            return true;
        }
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

fn tuple_case(arms: &[HirMatchArm], hir: &HirProgram) -> bool {
    let [arm] = arms else { return false };
    let Some((tail, mut prefix)) = arm.body.split_last() else {
        return false;
    };
    if arm.pattern.is_some()
        || arm.binding.is_some()
        || arm.inout
        || !matches!(&tail.kind,S::Expr(e) if e.ty == HirTy::Bool)
    {
        return false;
    }
    let mut source = None;
    if let Some((first, rest)) = prefix.split_first() {
        if let S::Let {
            local,
            name,
            value,
            refinement: None,
            ownership: word_ast::Ownership::Copy,
            ..
        } = &first.kind
        {
            if name.starts_with("__pattern_subject_")
                && matches!(&value.kind,E::StructLit {name,fields,..} if tuple_arity(name)==Some(fields.len()))
            {
                source = Some(*local);
                prefix = rest;
            }
        }
    }
    !prefix.is_empty()
        && prefix.iter().all(|stmt| {
            let S::Let {
                value,
                refinement: None,
                ownership: word_ast::Ownership::Copy,
                ..
            } = &stmt.kind
            else {
                return false;
            };
            let E::FieldAccess(base, field) = &value.kind else {
                return false;
            };
            let HirTy::Struct(id, _) = base.ty else {
                return false;
            };
            let Some(arity) = tuple_arity(&hir.defs.get(id).name) else {
                return false;
            };
            let E::Var {
                res: word_hir::HirVarRef::Local(local),
                ..
            } = base.kind
            else {
                return matches!(&base.kind,E::Var{name,..} if name=="ret" && source.is_none())
                    && field.parse::<usize>().is_ok_and(|i| i < arity);
            };
            *source.get_or_insert(local) == local && field.parse::<usize>().is_ok_and(|i| i < arity)
        })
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

pub(super) fn validate(source: &Program, hir: &HirProgram, error: &mut HirError) -> bool {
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
                    matches!(scrutinee.ty, HirTy::Enum(..)) && arms.iter().all(tuple_arm)
                        || matches!(scrutinee.kind, E::Bool(true)) && tuple_case(arms, hir)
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
