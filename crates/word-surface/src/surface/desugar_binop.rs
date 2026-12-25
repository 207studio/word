use word_ast::ast::*;

use super::{bool_if_arms, expr_has_control, needs_value_hoist, ControlDesugar};

impl<'a> ControlDesugar<'a> {
    pub(super) fn desugar_binop_chain(
        &mut self,
        op: BinOp,
        l: Expr,
        r: Expr,
        span: Span,
        out: &mut Vec<Stmt>,
    ) -> Result<Expr, String> {
        let mut steps: Vec<(BinOp, Span, Expr)> = vec![(op, span, r)];
        let mut cur = l;
        while let ExprKind::BinOp(op2, l2, r2) = cur.kind {
            steps.push((op2, cur.span, *r2));
            cur = *l2;
        }
        let mut acc = self.desugar_expr(cur, out)?;
        for (step_op, step_span, rhs) in steps.into_iter().rev() {
            let r_ctrl = expr_has_control(&rhs);
            if matches!(step_op, BinOp::And | BinOp::Or) && r_ctrl {
                let mut rhs_stmts = Vec::new();
                let r = self.desugar_expr(rhs, &mut rhs_stmts)?;
                rhs_stmts.push(Stmt {
                    kind: StmtKind::Expr(r),
                    span: step_span,
                });
                let short_val = Expr {
                    kind: ExprKind::Bool(step_op == BinOp::Or),
                    span: step_span,
                };
                let short_body = vec![Stmt {
                    kind: StmtKind::Expr(short_val),
                    span: step_span,
                }];
                let (then_body, else_body) = if step_op == BinOp::And {
                    (rhs_stmts, short_body)
                } else {
                    (short_body, rhs_stmts)
                };
                let tmp = self.fresh("sc");
                out.push(Stmt {
                    kind: StmtKind::LetMatch {
                        name: tmp.clone(),
                        ownership: Ownership::Copy,
                        ty: Type::Bool,
                        refinement: None,
                        scrutinee: acc,
                        arms: bool_if_arms(then_body, else_body, step_span),
                    },
                    span: step_span,
                });
                acc = Expr {
                    kind: ExprKind::Var(tmp),
                    span: step_span,
                };
            } else {
                if r_ctrl && needs_value_hoist(&acc) {
                    acc = self.hoist_expr(acc, out);
                }
                let rhs = self.desugar_expr(rhs, out)?;
                acc = Expr {
                    kind: ExprKind::BinOp(step_op, Box::new(acc), Box::new(rhs)),
                    span: step_span,
                };
            }
        }
        Ok(acc)
    }
}
