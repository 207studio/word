use word_ast::ast::*;

use super::expr_has_control;

pub(super) fn stmts_have_control(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|s| match &s.kind {
        StmtKind::Let { value, .. }
        | StmtKind::Assign { value, .. }
        | StmtKind::FieldAssign { value, .. } => expr_has_control(value),
        StmtKind::IndexAssign { index, value, .. } => {
            expr_has_control(index) || expr_has_control(value)
        }
        StmtKind::LetMatch {
            scrutinee, arms, ..
        }
        | StmtKind::Match { scrutinee, arms } => {
            expr_has_control(scrutinee)
                || arms.iter().any(|a| {
                    a.pattern.as_ref().is_some_and(expr_has_control) || stmts_have_control(&a.body)
                })
        }
        StmtKind::If {
            cond,
            then_body,
            else_body,
        } => {
            expr_has_control(cond) || stmts_have_control(then_body) || stmts_have_control(else_body)
        }
        StmtKind::While { cond, body, .. } => expr_has_control(cond) || stmts_have_control(body),
        StmtKind::Return(e) | StmtKind::Expr(e) => expr_has_control(e),
        StmtKind::Break | StmtKind::Transition { .. } | StmtKind::Consume { .. } => false,
    })
}

pub(super) fn program_needs_surface_resolve(program: &Program) -> bool {
    if program.functions.iter().any(|f| f.method_of.is_some()) {
        return true;
    }
    program.consts.iter().any(|c| expr_needs_surface(&c.value))
        || program.structs.iter().any(|s| {
            s.defaults
                .iter()
                .any(|d| d.as_ref().is_some_and(expr_needs_surface))
                || s.invariants.iter().any(expr_needs_surface)
                || s.models.iter().any(|m| expr_needs_surface(&m.expr))
        })
        || program.ifaces.iter().any(|iface| {
            iface.methods.iter().any(|m| {
                m.params
                    .iter()
                    .any(|p| p.refinement.as_ref().is_some_and(expr_needs_surface))
                    || m.requires.iter().any(expr_needs_surface)
                    || m.ensures.iter().any(expr_needs_surface)
                    || m.ret_refinement.as_ref().is_some_and(expr_needs_surface)
                    || m.decreases.as_ref().is_some_and(expr_needs_surface)
            })
        })
        || program.functions.iter().any(|f| {
            f.params
                .iter()
                .any(|p| p.refinement.as_ref().is_some_and(expr_needs_surface))
                || f.requires.iter().any(expr_needs_surface)
                || f.ensures.iter().any(expr_needs_surface)
                || f.ret_refinement.as_ref().is_some_and(expr_needs_surface)
                || f.decreases.as_ref().is_some_and(expr_needs_surface)
                || stmts_need_surface(&f.body)
        })
        || program.drops.iter().any(|d| stmts_need_surface(&d.body))
}

fn stmts_need_surface(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|s| match &s.kind {
        StmtKind::Let {
            value, refinement, ..
        } => expr_needs_surface(value) || refinement.as_ref().is_some_and(expr_needs_surface),
        StmtKind::LetMatch {
            scrutinee,
            arms,
            refinement,
            ..
        } => {
            expr_needs_surface(scrutinee)
                || refinement.as_ref().is_some_and(expr_needs_surface)
                || arms.iter().any(|a| {
                    a.pattern.as_ref().is_some_and(expr_needs_surface)
                        || stmts_need_surface(&a.body)
                })
        }
        StmtKind::Assign { value, .. } | StmtKind::FieldAssign { value, .. } => {
            expr_needs_surface(value)
        }
        StmtKind::IndexAssign { index, value, .. } => {
            expr_needs_surface(index) || expr_needs_surface(value)
        }
        StmtKind::If {
            cond,
            then_body,
            else_body,
        } => {
            expr_needs_surface(cond)
                || stmts_need_surface(then_body)
                || stmts_need_surface(else_body)
        }
        StmtKind::Match { scrutinee, arms } => {
            expr_needs_surface(scrutinee)
                || arms.iter().any(|a| {
                    a.pattern.as_ref().is_some_and(expr_needs_surface)
                        || stmts_need_surface(&a.body)
                })
        }
        StmtKind::While {
            cond,
            invariants,
            decreases,
            body,
        } => {
            expr_needs_surface(cond)
                || invariants.iter().any(expr_needs_surface)
                || decreases.as_ref().is_some_and(expr_needs_surface)
                || stmts_need_surface(body)
        }
        StmtKind::Return(e) | StmtKind::Expr(e) => expr_needs_surface(e),
        StmtKind::Break | StmtKind::Transition { .. } | StmtKind::Consume { .. } => false,
    })
}

fn expr_needs_surface(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::MethodCall { .. }
        | ExprKind::Try(_)
        | ExprKind::IfExpr { .. }
        | ExprKind::MatchExpr { .. } => true,
        ExprKind::EnumVariant {
            enum_name, payload, ..
        } => enum_name.is_empty() || payload.as_deref().is_some_and(expr_needs_surface),
        ExprKind::Call { callee, args, .. } => {
            callee.contains("::") || args.iter().any(expr_needs_surface)
        }
        ExprKind::BinOp(_, _, _) => {
            let mut cur = e;
            let mut rights = Vec::new();
            while let ExprKind::BinOp(_, l, r) = &cur.kind {
                rights.push(r.as_ref());
                cur = l;
            }
            expr_needs_surface(cur) || rights.into_iter().any(expr_needs_surface)
        }
        ExprKind::Index(l, r) => expr_needs_surface(l) || expr_needs_surface(r),
        ExprKind::UnOp(_, x)
        | ExprKind::Cast(x, _)
        | ExprKind::FieldAccess(x, _)
        | ExprKind::ArrayRepeat(x, _)
        | ExprKind::ArrayRepeatConst(x, _) => expr_needs_surface(x),
        ExprKind::ArrayLit(xs) => xs.iter().any(expr_needs_surface),
        ExprKind::StructLit { fields, .. } => fields.iter().any(|(_, v)| expr_needs_surface(v)),
        ExprKind::Int(_)
        | ExprKind::SpecInt(_)
        | ExprKind::RefSubject(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Str(_)
        | ExprKind::Unit
        | ExprKind::Var(_)
        | ExprKind::NewResource { .. } => false,
    }
}
