use std::collections::HashMap;
use word_ast::{ClosureBody, ClosureExpr, Expr, ExprKind, MatchArm, Stmt, StmtKind};

pub(super) type Paths = HashMap<*const ClosureExpr, Vec<u32>>;

enum Item<'a> {
    Statement(&'a Stmt),
    Expression(&'a Expr),
    Leave,
}

use Item::{Expression, Leave, Statement};

fn arms<'a>(stack: &mut Vec<Item<'a>>, arms: &'a [MatchArm]) {
    for arm in arms.iter().rev() {
        stack.extend(arm.body.iter().rev().map(Statement));
        stack.extend(arm.pattern.iter().map(Expression));
    }
}

pub(super) fn paths(body: &[Stmt]) -> Paths {
    let mut paths = Paths::new();
    let mut path = Vec::new();
    let mut stack = body.iter().rev().map(Statement).collect::<Vec<_>>();
    let mut ordinal = 0;
    while let Some(item) = stack.pop() {
        match item {
            Leave => {
                ordinal = path.pop().unwrap() + 1;
            }
            Statement(s) => match &s.kind {
                StmtKind::Let {
                    value, refinement, ..
                } => {
                    stack.push(Expression(value));
                    stack.extend(refinement.iter().map(Expression));
                }
                StmtKind::GhostLet { value, .. }
                | StmtKind::Assign { value, .. }
                | StmtKind::FieldAssign { value, .. }
                | StmtKind::Expr(value)
                | StmtKind::Return(value) => stack.push(Expression(value)),
                StmtKind::LetMatch {
                    scrutinee,
                    arms: list,
                    refinement,
                    ..
                } => {
                    arms(&mut stack, list);
                    stack.push(Expression(scrutinee));
                    stack.extend(refinement.iter().map(Expression));
                }
                StmtKind::Match {
                    scrutinee,
                    arms: list,
                } => {
                    arms(&mut stack, list);
                    stack.push(Expression(scrutinee));
                }
                StmtKind::IndexAssign { index, value, .. } => {
                    stack.extend([Expression(value), Expression(index)])
                }
                StmtKind::If {
                    cond,
                    then_body,
                    else_body,
                } => {
                    stack.extend(then_body.iter().chain(else_body).rev().map(Statement));
                    stack.push(Expression(cond));
                }
                StmtKind::While {
                    test_prefix,
                    cond,
                    body,
                    invariants,
                    decreases,
                } => {
                    stack.extend(body.iter().rev().map(Statement));
                    stack.extend(decreases.iter().map(Expression));
                    stack.extend(invariants.iter().rev().map(Expression));
                    stack.push(Expression(cond));
                    stack.extend(test_prefix.iter().rev().map(Statement));
                }
                StmtKind::Break
                | StmtKind::Continue
                | StmtKind::Transition { .. }
                | StmtKind::Consume { .. } => {}
            },
            Expression(e) => match &e.kind {
                ExprKind::Quantifier {
                    lower, upper, body, ..
                } => stack.extend([Expression(body), Expression(upper), Expression(lower)]),
                ExprKind::Closure(c) => {
                    path.push(ordinal);
                    paths.insert(std::ptr::from_ref(c.as_ref()), path.clone());
                    ordinal = 0;
                    stack.push(Leave);
                    match &c.body {
                        ClosureBody::Expr(e) => stack.push(Expression(e)),
                        ClosureBody::Block(body) => stack.extend(body.iter().rev().map(Statement)),
                    }
                }
                ExprKind::BinOp(_, a, b) | ExprKind::Index(a, b) => {
                    stack.extend([Expression(b), Expression(a)])
                }
                ExprKind::UnOp(_, x)
                | ExprKind::Try(x)
                | ExprKind::Cast(x, _)
                | ExprKind::FieldAccess(x, _)
                | ExprKind::ArrayRepeat(x, _)
                | ExprKind::ArrayRepeatConst(x, _) => stack.push(Expression(x)),
                ExprKind::Call { args, .. } | ExprKind::ArrayLit(args) => {
                    stack.extend(args.iter().rev().map(Expression))
                }
                ExprKind::MethodCall { receiver, args, .. } => {
                    stack.extend(args.iter().rev().map(Expression));
                    stack.push(Expression(receiver));
                }
                ExprKind::StructLit { fields, .. } => {
                    stack.extend(fields.iter().rev().map(|(_, v)| Expression(v)))
                }
                ExprKind::EnumVariant { payload, .. } => {
                    stack.extend(payload.as_deref().map(Expression))
                }
                ExprKind::IfExpr {
                    cond,
                    then_body,
                    else_body,
                } => {
                    stack.extend(then_body.iter().chain(else_body).rev().map(Statement));
                    stack.push(Expression(cond));
                }
                ExprKind::MatchExpr {
                    scrutinee,
                    arms: list,
                } => {
                    arms(&mut stack, list);
                    stack.push(Expression(scrutinee));
                }
                ExprKind::Int(_)
                | ExprKind::SpecInt(_)
                | ExprKind::RefSubject(_)
                | ExprKind::Float(_)
                | ExprKind::Bool(_)
                | ExprKind::Str(_)
                | ExprKind::Unit
                | ExprKind::Var(_)
                | ExprKind::NewResource { .. } => {}
            },
        }
    }
    paths
}
