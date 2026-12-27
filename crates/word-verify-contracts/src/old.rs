use crate::field_path;
use word_ast::ast::*;
const PREFIX: &str = "old:";

pub fn rewrite_old(e: &Expr, paths: &mut Vec<String>) -> Expr {
    let mut out = e.clone();
    replace(&mut out, paths);
    out
}

fn replace(root: &mut Expr, paths: &mut Vec<String>) {
    let mut stack: Vec<&mut Expr> = vec![root];
    while let Some(e) = stack.pop() {
        let old_path = match &e.kind {
            ExprKind::Call { callee, args, .. } if callee == "old" && args.len() == 1 => {
                field_path(&args[0])
            }
            _ => None,
        };
        if let Some(path) = old_path {
            let name = format!("{}{}", PREFIX, path);
            paths.push(path);
            e.kind = ExprKind::Var(name);
            continue;
        }
        match &mut e.kind {
            ExprKind::MatchExpr { scrutinee, arms } => {
                for arm in arms.iter_mut().rev() {
                    for stmt in arm.body.iter_mut().rev() {
                        if let StmtKind::Expr(value) = &mut stmt.kind {
                            stack.push(value);
                        }
                    }
                }
                stack.push(scrutinee);
            }
            ExprKind::Quantifier {
                lower, upper, body, ..
            } => stack.extend([body.as_mut(), upper.as_mut(), lower.as_mut()]),
            ExprKind::Call { callee, args, .. } if callee == "old" && args.len() == 1 => {}
            ExprKind::Call { args, .. } => {
                for a in args.iter_mut().rev() {
                    stack.push(a);
                }
            }
            ExprKind::BinOp(_, l, r) | ExprKind::Index(l, r) => {
                stack.push(r.as_mut());
                stack.push(l.as_mut());
            }
            ExprKind::UnOp(_, x)
            | ExprKind::Cast(x, _)
            | ExprKind::FieldAccess(x, _)
            | ExprKind::EnumVariant {
                payload: Some(x), ..
            } => stack.push(x.as_mut()),
            _ => {}
        }
    }
}

pub fn old_path(name: &str) -> Option<&str> {
    name.strip_prefix(PREFIX)
}

pub fn bind_old<T>(subst: &mut impl Extend<(String, T)>, path: &str, value: T) {
    subst.extend([(format!("{}{}", PREFIX, path), value)]);
}

pub fn find_old<'e>(root: &'e Expr, out: &mut Vec<&'e Expr>) {
    let mut stack: Vec<&'e Expr> = vec![root];
    while let Some(e) = stack.pop() {
        if matches!(&e.kind, ExprKind::Call { callee, .. } if callee == "old") {
            out.push(e);
            continue;
        }
        if matches!(e.kind, ExprKind::IfExpr { .. }) {
            continue;
        }
        let mut kids = Vec::new();
        crate::contract_child_exprs(e, &mut kids);
        stack.extend(kids.into_iter().rev());
    }
}

fn stmt_exprs<'e>(stmts: &'e [Stmt], out: &mut Vec<&'e Expr>) {
    for s in stmts {
        match &s.kind {
            StmtKind::GhostLet { value, .. } => out.push(value),
            StmtKind::Let {
                value, refinement, ..
            } => {
                out.push(value);
                out.extend(refinement);
            }
            StmtKind::LetMatch {
                scrutinee,
                arms,
                refinement,
                ..
            } => {
                out.push(scrutinee);
                out.extend(refinement);
                arms.iter().for_each(|a| stmt_exprs(&a.body, out));
            }
            StmtKind::Assign { value, .. } | StmtKind::FieldAssign { value, .. } => out.push(value),
            StmtKind::PlaceAssign { target, value }
            | StmtKind::IndexAssign {
                index: target,
                value,
                ..
            } => out.extend([target, value]),
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                out.push(cond);
                stmt_exprs(then_body, out);
                stmt_exprs(else_body, out);
            }
            StmtKind::Match { scrutinee, arms } => {
                out.push(scrutinee);
                arms.iter().for_each(|a| stmt_exprs(&a.body, out));
            }
            StmtKind::While {
                test_prefix,
                cond,
                invariants,
                decreases,
                body,
            } => {
                out.extend(invariants);
                out.extend(decreases);
                stmt_exprs(test_prefix, out);
                out.push(cond);
                stmt_exprs(body, out);
            }
            StmtKind::Return(e) | StmtKind::Expr(e) => out.push(e),
            StmtKind::Continue
            | StmtKind::Break
            | StmtKind::Transition { .. }
            | StmtKind::Consume { .. } => {}
        }
    }
}

pub fn uses(f: &FnDecl) -> (Vec<&Expr>, Vec<&Expr>) {
    let mut outside: Vec<&Expr> = Vec::new();
    outside.extend(&f.requires);
    outside.extend(&f.decreases);
    outside.extend(&f.ret_refinement);
    outside.extend(f.params.iter().filter_map(|p| p.refinement.as_ref()));
    stmt_exprs(&f.body, &mut outside);
    let mut misplaced = Vec::new();
    outside
        .into_iter()
        .for_each(|e| find_old(e, &mut misplaced));
    let mut inside = Vec::new();
    f.ensures.iter().for_each(|e| find_old(e, &mut inside));
    (misplaced, inside)
}
