use std::collections::HashMap;
use word_ast::{ClosureBody, ClosureExpr, Expr, ExprKind, MatchArm, Program, Stmt, StmtKind};

macro_rules! site_walk {
    ($name:ident, $iter:ident, $deref:ident $(, $access:tt)?) => {
        mod $name {
            use super::*;
            pub(super) enum Item<'a> {
                Statement(&'a $($access)? Stmt),
                Expression(&'a $($access)? Expr),
            }

            use self::Item::{Expression, Statement};

            fn arms<'a>(stack: &mut Vec<Item<'a>>, arms: &'a $($access)? [MatchArm]) {
                for arm in arms.$iter().rev() {
                    stack.extend(arm.body.$iter().rev().map(Statement));
                    stack.extend(arm.pattern.$iter().map(Expression));
                }
            }

            pub(super) fn walk<'a>(mut stack: Vec<Item<'a>>, mut visit: impl FnMut(&'a $($access)? ClosureExpr)) {
                while let Some(item) = stack.pop() {
                    match item {
                        Statement(s) => match & $($access)? s.kind {
                            StmtKind::Let {
                                value, refinement, ..
                            } => {
                                stack.push(Expression(value));
                                stack.extend(refinement.$iter().map(Expression));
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
                                stack.extend(refinement.$iter().map(Expression));
                            }
                            StmtKind::Match {
                                scrutinee,
                                arms: list,
                            } => {
                                arms(&mut stack, list);
                                stack.push(Expression(scrutinee));
                            }
                            StmtKind::PlaceAssign {target:index,value} | StmtKind::IndexAssign { index, value, .. } => {
                                stack.extend([Expression(value), Expression(index)])
                            }
                            StmtKind::If {
                                cond,
                                then_body,
                                else_body,
                            } => {
                                stack.extend(then_body.$iter().chain(else_body).rev().map(Statement));
                                stack.push(Expression(cond));
                            }
                            StmtKind::While {
                                test_prefix,
                                cond,
                                body,
                                invariants,
                                decreases,
                            } => {
                                stack.extend(body.$iter().rev().map(Statement));
                                stack.extend(decreases.$iter().map(Expression));
                                stack.extend(invariants.$iter().rev().map(Expression));
                                stack.push(Expression(cond));
                                stack.extend(test_prefix.$iter().rev().map(Statement));
                            }
                            StmtKind::Break
                            | StmtKind::Continue
                            | StmtKind::Transition { .. }
                            | StmtKind::Consume { .. } => {}
                        },
                        Expression(e) => match & $($access)? e.kind {
                            ExprKind::Quantifier {
                                lower, upper, body, ..
                            } => stack.extend([Expression(body), Expression(upper), Expression(lower)]),
                            ExprKind::Closure(c) => visit(c),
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
                                stack.extend(args.$iter().rev().map(Expression))
                            }
                            ExprKind::MethodCall { receiver, args, .. } => {
                                stack.extend(args.$iter().rev().map(Expression));
                                stack.push(Expression(receiver));
                            }
                            ExprKind::StructLit { fields, .. } => {
                                stack.extend(fields.$iter().rev().map(|(_, v)| Expression(v)))
                            }
                            ExprKind::EnumVariant { payload, .. } => {
                                stack.extend(payload.$deref().map(Expression))
                            }
                            ExprKind::IfExpr {
                                cond,
                                then_body,
                                else_body,
                            } => {
                                stack.extend(then_body.$iter().chain(else_body).rev().map(Statement));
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
            }
        }
    };
}

site_walk!(shared, iter, as_deref);
site_walk!(unique, iter_mut, as_deref_mut, mut);

use shared::Item::{self, Expression, Statement};

pub(super) fn present(body: &[Stmt]) -> bool {
    count(body.iter().rev().map(Statement).collect()) != 0
}

pub(super) fn arguments(args: &[&Expr], mut next: u32) -> Vec<u32> {
    let mut offsets = Vec::with_capacity(args.len() + 1);
    offsets.push(next);
    for arg in args {
        next += count(vec![Expression(arg)]);
        offsets.push(next);
    }
    offsets
}

fn count(stack: Vec<Item<'_>>) -> u32 {
    let mut ordinal = 0;
    shared::walk(stack, |_| ordinal += 1);
    ordinal
}

impl crate::Elaboration {
    pub fn bind_closure_paths(&self, program: &mut Program) -> Result<(), String> {
        if self.closures.is_empty() {
            return Ok(());
        }
        let mut by_owner = HashMap::<&str, Vec<&[u32]>>::new();
        for key in self.closures.keys() {
            by_owner
                .entry(&key.owner_template)
                .or_default()
                .push(&key.lexical_path);
        }
        for function in &mut program.functions {
            let owner = crate::canonical_key(&function.crate_name, &function.name);
            let Some(paths) = by_owner.remove(owner.as_str()) else {
                continue;
            };
            let mut paths = paths.into_iter();
            let body = function
                .body
                .iter_mut()
                .rev()
                .map(unique::Item::Statement)
                .collect();
            if !bind(body, &mut Vec::new(), &mut paths) || paths.next().is_some() {
                return Err(format!(
                    "E_CLOSURE_INFER: inconsistent lexical closure paths in {owner}"
                ));
            }
        }
        if !by_owner.is_empty() {
            return Err("E_CLOSURE_INFER: missing closure owner".into());
        }
        Ok(())
    }
}

fn bind<'a>(
    stack: Vec<unique::Item<'_>>,
    parent: &mut Vec<u32>,
    paths: &mut impl Iterator<Item = &'a [u32]>,
) -> bool {
    let mut ordinal = 0;
    let mut valid = true;
    unique::walk(stack, |closure| {
        parent.push(ordinal);
        ordinal += 1;
        valid &= paths.next() == Some(parent.as_slice());
        closure.lexical_path.clone_from(parent);
        let children = match &mut closure.body {
            ClosureBody::Expr(body) => vec![unique::Item::Expression(body)],
            ClosureBody::Block(body) => {
                body.iter_mut().rev().map(unique::Item::Statement).collect()
            }
        };
        valid &= bind(children, parent, paths);
        parent.pop();
    });
    valid
}
