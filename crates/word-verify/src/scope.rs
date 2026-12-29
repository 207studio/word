use std::collections::BTreeSet;
use word_ast::ast::*;

use crate::own::children;
use crate::UnitCx;

/// Every name a function reads or writes must be bound where it is used.
struct Scopes<'c> {
    constants: &'c BTreeSet<&'c str>,
    bound: Vec<String>,
    missing: Vec<(String, Span, String)>,
}

impl Scopes<'_> {
    fn name(&mut self, name: &str, span: Span) {
        let root = name.split_once('.').map_or(name, |(root, _)| root);
        if !self.bound.iter().any(|b| b == name || b == root) && !self.constants.contains(name) {
            let hint = crate::names::suggest(
                format!("declare `{name}` before using it"),
                root,
                self.bound.iter().map(String::as_str),
            );
            self.missing.push((name.to_string(), span, hint));
        }
    }

    fn expr(&mut self, e: &Expr) {
        match &e.kind {
            ExprKind::MatchExpr { scrutinee, arms } => {
                self.expr(scrutinee);
                self.arms(arms);
            }
            ExprKind::Quantifier {
                binder,
                lower,
                upper,
                body,
                ..
            } => {
                self.expr(lower);
                self.expr(upper);
                self.contract(body, &[binder]);
            }
            ExprKind::Var(name) => self.name(name, e.span),
            ExprKind::Call { callee, args, .. } if callee == "thread.spawn" => {
                args.iter().skip(1).for_each(|a| self.expr(a));
            }
            _ => children(e).into_iter().for_each(|c| self.expr(c)),
        }
    }

    /// Checks `e` with the extra contract names `extra` in scope.
    fn contract(&mut self, e: &Expr, extra: &[&str]) {
        let mark = self.bound.len();
        self.bound.extend(extra.iter().map(|n| n.to_string()));
        self.expr(e);
        self.bound.truncate(mark);
    }

    fn block(&mut self, body: &[Stmt]) {
        let mark = self.bound.len();
        body.iter().for_each(|s| self.stmt(s));
        self.bound.truncate(mark);
    }

    fn arms(&mut self, arms: &[MatchArm]) {
        for arm in arms {
            if let Some(pattern) = &arm.pattern {
                self.expr(pattern);
            }
            let mark = self.bound.len();
            self.bound.extend(arm.binding.clone());
            self.block(&arm.body);
            self.bound.truncate(mark);
        }
    }

    fn stmt(&mut self, s: &Stmt) {
        match &s.kind {
            StmtKind::GhostLet {
                name,
                value,
                update,
                ..
            } => {
                self.expr(value);
                if *update {
                    self.name(name, s.span);
                } else {
                    self.bound.push(name.clone());
                }
            }
            StmtKind::Let {
                name,
                value,
                refinement,
                ..
            } => {
                self.expr(value);
                self.bound.push(name.clone());
                if let Some(r) = refinement {
                    self.contract(r, &["v"]);
                }
            }
            StmtKind::LetMatch {
                name,
                scrutinee,
                arms,
                refinement,
                ..
            } => {
                self.expr(scrutinee);
                self.arms(arms);
                self.bound.push(name.clone());
                if let Some(r) = refinement {
                    self.contract(r, &["v"]);
                }
            }
            StmtKind::Match { scrutinee, arms } => {
                self.expr(scrutinee);
                self.arms(arms);
            }
            StmtKind::Assign { name, value } => {
                self.expr(value);
                self.name(name, s.span);
            }
            StmtKind::FieldAssign { target, value, .. } => {
                self.expr(value);
                self.name(target, s.span);
            }
            StmtKind::PlaceAssign { target, value } => {
                self.expr(target);
                self.expr(value);
            }
            StmtKind::IndexAssign {
                array,
                index,
                value,
                ..
            } => {
                self.expr(index);
                self.expr(value);
                self.name(array, s.span);
            }
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                self.expr(cond);
                self.block(then_body);
                self.block(else_body);
            }
            StmtKind::While {
                test_prefix,
                cond,
                invariants,
                decreases,
                body,
            } => {
                invariants
                    .iter()
                    .chain(decreases.iter())
                    .for_each(|e| self.expr(e));
                let mark = self.bound.len();
                test_prefix.iter().for_each(|s| self.stmt(s));
                self.expr(cond);
                self.bound.truncate(mark);
                self.block(body);
            }
            StmtKind::Return(e) | StmtKind::Expr(e) => self.expr(e),
            StmtKind::Transition { var, .. } | StmtKind::Consume { var } => self.name(var, s.span),
            StmtKind::Break | StmtKind::Continue => {}
        }
    }
}

impl<'a> UnitCx<'_, 'a> {
    pub(crate) fn report_undefined_names(&mut self, f: &FnDecl) {
        let constants: BTreeSet<&str> = self
            .program
            .consts
            .iter()
            .map(|c| c.name.as_str())
            .collect();
        let mut scopes = Scopes {
            constants: &constants,
            bound: f.params.iter().map(|p| p.name.clone()).collect(),
            missing: Vec::new(),
        };
        for p in &f.params {
            if let Some(r) = &p.refinement {
                scopes.contract(r, &["v"]);
            }
        }
        f.requires.iter().for_each(|e| scopes.expr(e));
        if let Some(d) = &f.decreases {
            scopes.expr(d);
        }
        for e in f.ensures.iter().chain(f.ret_refinement.iter()) {
            scopes.contract(e, &["ret", "v"]);
        }
        scopes.block(&f.body);
        for (name, span, hint) in scopes.missing {
            self.emit_fn_diag(
                f,
                "E_UNDEFINED_VAR",
                &span,
                format!("undefined variable `{}` in `{}`", name, f.name),
                None,
                hint,
            );
        }
    }
}
