use std::collections::BTreeSet;

use word_ast::ast::{Span, Stmt, StmtKind};

use super::pub_vis::PubItem;
use crate::PkgError;

impl PubItem<'_> {
    pub(super) fn check_stmts(
        &self,
        stmts: &[Stmt],
        bound_locals: &mut BTreeSet<String>,
        err_span: Span,
    ) -> Result<(), PkgError> {
        for stmt in stmts {
            match &stmt.kind {
                StmtKind::GhostLet {
                    name,
                    ty,
                    value,
                    update,
                } => {
                    self.check_type(ty, err_span)?;
                    self.check_expr(value, bound_locals, err_span)?;
                    if !*update {
                        bound_locals.insert(name.clone());
                    }
                }
                StmtKind::Let {
                    name,
                    ty,
                    refinement,
                    value,
                    ..
                } => {
                    self.check_type(ty, err_span)?;
                    self.check_expr(value, bound_locals, err_span)?;
                    bound_locals.insert(name.clone());
                    if let Some(r) = refinement {
                        let mut rl = bound_locals.clone();
                        rl.insert("v".to_string());
                        self.check_expr(r, &rl, err_span)?;
                    }
                }
                StmtKind::LetMatch {
                    name,
                    ty,
                    refinement,
                    scrutinee,
                    arms,
                    ..
                } => {
                    self.check_type(ty, err_span)?;
                    self.check_expr(scrutinee, bound_locals, err_span)?;
                    for arm in arms {
                        if let Some(pat) = &arm.pattern {
                            self.check_expr(pat, bound_locals, err_span)?;
                        }
                        let mut al = bound_locals.clone();
                        if let Some(bind) = &arm.binding {
                            al.insert(bind.clone());
                        }
                        self.check_stmts(&arm.body, &mut al, err_span)?;
                    }
                    bound_locals.insert(name.clone());
                    if let Some(r) = refinement {
                        let mut rl = bound_locals.clone();
                        rl.insert("v".to_string());
                        self.check_expr(r, &rl, err_span)?;
                    }
                }
                StmtKind::Assign { value, .. }
                | StmtKind::FieldAssign { value, .. }
                | StmtKind::Return(value)
                | StmtKind::Expr(value) => {
                    self.check_expr(value, bound_locals, err_span)?;
                }
                StmtKind::PlaceAssign {
                    target: index,
                    value,
                }
                | StmtKind::IndexAssign { index, value, .. } => {
                    self.check_expr(index, bound_locals, err_span)?;
                    self.check_expr(value, bound_locals, err_span)?;
                }
                StmtKind::If {
                    cond,
                    then_body,
                    else_body,
                } => {
                    self.check_expr(cond, bound_locals, err_span)?;
                    let mut tl = bound_locals.clone();
                    self.check_stmts(then_body, &mut tl, err_span)?;
                    let mut el = bound_locals.clone();
                    self.check_stmts(else_body, &mut el, err_span)?;
                }
                StmtKind::Match { scrutinee, arms } => {
                    self.check_expr(scrutinee, bound_locals, err_span)?;
                    for arm in arms {
                        if let Some(pat) = &arm.pattern {
                            self.check_expr(pat, bound_locals, err_span)?;
                        }
                        let mut al = bound_locals.clone();
                        if let Some(bind) = &arm.binding {
                            al.insert(bind.clone());
                        }
                        self.check_stmts(&arm.body, &mut al, err_span)?;
                    }
                }
                StmtKind::While {
                    test_prefix,
                    cond,
                    invariants,
                    decreases,
                    body,
                } => {
                    for inv in invariants {
                        self.check_expr(inv, bound_locals, err_span)?;
                    }
                    if let Some(dec) = decreases {
                        self.check_expr(dec, bound_locals, err_span)?;
                    }
                    let mut test_locals = bound_locals.clone();
                    self.check_stmts(test_prefix, &mut test_locals, err_span)?;
                    self.check_expr(cond, &test_locals, err_span)?;
                    let mut bl = bound_locals.clone();
                    self.check_stmts(body, &mut bl, err_span)?;
                }
                StmtKind::Break
                | StmtKind::Continue
                | StmtKind::Transition { .. }
                | StmtKind::Consume { .. } => {}
            }
        }
        Ok(())
    }
}
