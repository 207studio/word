use std::collections::HashMap;
use word_ast::ast::*;
use word_smt::LinExpr;

use crate::state::VerifyState;
use crate::summary::field_path;
use crate::Verifier;

const PREFIX: &str = "old:";

pub(crate) fn rewrite_old(e: &Expr, paths: &mut Vec<String>) -> Expr {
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
            ExprKind::UnOp(_, x) | ExprKind::Cast(x, _) | ExprKind::FieldAccess(x, _) => {
                stack.push(x.as_mut());
            }
            _ => {}
        }
    }
}

pub(crate) fn old_path(name: &str) -> Option<&str> {
    name.strip_prefix(PREFIX)
}

pub(crate) fn bind_old(subst: &mut HashMap<String, LinExpr>, path: &str, value: LinExpr) {
    subst.insert(format!("{}{}", PREFIX, path), value);
}

fn find_old<'e>(root: &'e Expr, out: &mut Vec<&'e Expr>) {
    let mut stack: Vec<&'e Expr> = vec![root];
    while let Some(e) = stack.pop() {
        if matches!(&e.kind, ExprKind::Call { callee, .. } if callee == "old") {
            out.push(e);
            continue;
        }
        let kids = crate::own::children(e);
        stack.extend(kids.into_iter().rev());
    }
}

fn stmt_exprs<'e>(stmts: &'e [Stmt], out: &mut Vec<&'e Expr>) {
    for s in stmts {
        match &s.kind {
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
            StmtKind::IndexAssign { index, value, .. } => out.extend([index, value]),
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
                cond,
                invariants,
                decreases,
                body,
            } => {
                out.push(cond);
                out.extend(invariants);
                out.extend(decreases);
                stmt_exprs(body, out);
            }
            StmtKind::Return(e) | StmtKind::Expr(e) => out.push(e),
            StmtKind::Break | StmtKind::Transition { .. } | StmtKind::Consume { .. } => {}
        }
    }
}

impl<'a> Verifier<'a> {
    fn old_position(&mut self, f: &FnDecl, span: &Span, message: String) {
        self.emit_fn_diag(
            f,
            "E_OLD_POSITION",
            span,
            message,
            None,
            "write `old(param)` or `old(param.field)` inside an `ens` clause".to_string(),
        );
    }

    pub(crate) fn check_old_uses(&mut self, f: &FnDecl, st: &VerifyState) {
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
        if !misplaced.is_empty() && self.resolve_callee_sig(f, "old").is_none() {
            for e in misplaced {
                self.old_position(
                    f,
                    &e.span,
                    format!("`{}` is only allowed in `ens`", e.to_source()),
                );
            }
        }
        let mut inside = Vec::new();
        f.ensures.iter().for_each(|e| find_old(e, &mut inside));
        for e in inside {
            let ExprKind::Call { args, .. } = &e.kind else {
                continue;
            };
            let valid = match args.as_slice() {
                [arg] => field_path(arg).is_some_and(|path| {
                    let root = path.split('.').next().unwrap_or_default();
                    let ty = self.resolve_ssa_key_type(st, &path).or_else(|| {
                        self.resolve_model_path(st, None, &path, arg.span)
                            .map(|(t, _)| t)
                    });
                    f.params.iter().any(|p| p.name == root)
                        && ty.is_some_and(|t| t.is_integer() || t == Type::Bool)
                }),
                _ => false,
            };
            if !valid {
                self.old_position(
                    f,
                    &e.span,
                    format!(
                        "`{}` needs one integer or bool path rooted in a parameter",
                        e.to_source()
                    ),
                );
            }
        }
    }
}
