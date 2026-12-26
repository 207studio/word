use std::collections::{BTreeMap, BTreeSet};
use word_ast::ast::*;
use word_own::children;

use crate::items::{child_blocks, for_each_stmt_expr};

pub(crate) type EnumVariants = BTreeMap<String, BTreeSet<String>>;

pub(crate) fn enum_variants(program: &Program) -> EnumVariants {
    let builtins = builtin_os_result_enums();
    let mut variants = EnumVariants::new();
    for e in builtins.iter().chain(&program.enums) {
        let mut keys = vec![e.name.clone()];
        if !e.crate_name.is_empty() {
            keys.push(format!("{}::{}", e.crate_name, e.name));
        }
        for key in keys {
            variants
                .entry(key)
                .or_default()
                .extend(e.variants.iter().map(|v| v.name.clone()));
        }
    }
    variants
}

pub(crate) struct Exits<'a> {
    pub(crate) proofs: &'a word_own::ProofCalls<'a>,
    pub(crate) enums: &'a EnumVariants,
    pub(crate) fn_crate: &'a str,
}

impl Exits<'_> {
    pub(crate) fn definitely_exits(&self, stmts: &[Stmt]) -> bool {
        stmts.iter().any(|s| match &s.kind {
            StmtKind::Return(_) | StmtKind::Break | StmtKind::Continue => true,
            StmtKind::Expr(e) | StmtKind::Let { value: e, .. } => self.expr_exits(e),
            StmtKind::If {
                then_body,
                else_body,
                ..
            } => self.both_exit(then_body, else_body),
            StmtKind::Match { arms, .. } | StmtKind::LetMatch { arms, .. } => {
                self.all_arms_exit(arms)
            }
            _ => false,
        })
    }

    pub(crate) fn never_continues(&self, stmts: &[Stmt]) -> bool {
        self.definitely_exits(stmts) && !may_break(stmts, self)
    }

    pub(crate) fn is_exhaustive(&self, arms: &[MatchArm]) -> bool {
        let patterns = || {
            arms.iter()
                .filter_map(|a| a.pattern.as_ref().map(|p| &p.kind))
        };
        if arms.iter().any(|a| a.pattern.is_none()) {
            return true;
        }
        if [true, false]
            .iter()
            .all(|b| patterns().any(|p| matches!(p, ExprKind::Bool(v) if v == b)))
        {
            return true;
        }
        let covered: BTreeSet<&str> = patterns()
            .filter_map(|p| match p {
                ExprKind::EnumVariant { variant, .. } => Some(variant.as_str()),
                _ => None,
            })
            .collect();
        let declared = patterns().find_map(|p| match p {
            ExprKind::EnumVariant { enum_name, .. } => self
                .enums
                .get(&format!("{}::{}", self.fn_crate, enum_name))
                .or_else(|| self.enums.get(enum_name)),
            _ => None,
        });
        declared.is_some_and(|all| all.iter().all(|v| covered.contains(v.as_str())))
    }

    fn expr_exits(&self, e: &Expr) -> bool {
        match &e.kind {
            ExprKind::IfExpr {
                then_body,
                else_body,
                ..
            } => self.both_exit(then_body, else_body),
            ExprKind::MatchExpr { arms, .. } => self.all_arms_exit(arms),
            _ => diverges(e),
        }
    }

    fn both_exit(&self, then_body: &[Stmt], else_body: &[Stmt]) -> bool {
        self.definitely_exits(then_body) && self.definitely_exits(else_body)
    }

    fn all_arms_exit(&self, arms: &[MatchArm]) -> bool {
        self.is_exhaustive(arms) && arms.iter().all(|a| self.definitely_exits(&a.body))
    }
}

fn diverges(e: &Expr) -> bool {
    matches!(&e.kind, ExprKind::Call { callee, .. } if callee == "rt.trap" || callee == "os.exit")
}

fn may_break(stmts: &[Stmt], exits: &Exits) -> bool {
    let mut blocks = vec![stmts];
    while let Some(block) = blocks.pop() {
        for s in block {
            match &s.kind {
                StmtKind::Break | StmtKind::Continue => return true,
                StmtKind::While { .. } => continue,
                StmtKind::Expr(e) if exits.proofs.contains(exits.fn_crate, e) => continue,
                _ => {}
            }
            blocks.extend(child_blocks(s));
            let mut exprs = Vec::new();
            for_each_stmt_expr(s, &mut |e| exprs.push(e));
            while let Some(e) = exprs.pop() {
                match &e.kind {
                    ExprKind::IfExpr {
                        cond,
                        then_body,
                        else_body,
                    } => {
                        exprs.push(cond);
                        blocks.extend([then_body.as_slice(), else_body]);
                    }
                    ExprKind::MatchExpr { scrutinee, arms } => {
                        exprs.push(scrutinee);
                        blocks.extend(arms.iter().map(|a| a.body.as_slice()));
                    }
                    _ => exprs.extend(children(e)),
                }
            }
        }
    }
    false
}
