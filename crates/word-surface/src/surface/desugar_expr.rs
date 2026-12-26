use word_ast::ast::*;

use super::{bool_if_arms, expr_has_control, needs_value_hoist, ControlDesugar};

impl<'a> ControlDesugar<'a> {
    pub(super) fn desugar_expr(&mut self, expr: Expr, out: &mut Vec<Stmt>) -> Result<Expr, String> {
        let span = expr.span;
        match expr.kind {
            ExprKind::IfExpr {
                cond,
                then_body,
                else_body,
            } => {
                let cond = self.desugar_expr(*cond, out)?;
                let then_body = self.desugar_value_stmts(then_body)?;
                let else_body = self.desugar_value_stmts(else_body)?;
                let tmp = self.fresh("if");
                out.push(Stmt {
                    kind: StmtKind::LetMatch {
                        name: tmp.clone(),
                        ownership: Ownership::Copy,
                        ty: Type::Infer,
                        refinement: None,
                        scrutinee: cond,
                        arms: bool_if_arms(then_body, else_body, span),
                    },
                    span,
                });
                Ok(Expr {
                    kind: ExprKind::Var(tmp),
                    span,
                })
            }
            ExprKind::MatchExpr { scrutinee, arms } => {
                let (scrutinee, arms) = self.desugar_match(*scrutinee, arms, true, out)?;
                let tmp = self.fresh("match");
                out.push(Stmt {
                    kind: StmtKind::LetMatch {
                        name: tmp.clone(),
                        ownership: Ownership::Copy,
                        ty: Type::Infer,
                        refinement: None,
                        scrutinee,
                        arms,
                    },
                    span,
                });
                Ok(Expr {
                    kind: ExprKind::Var(tmp),
                    span,
                })
            }
            ExprKind::Try(inner) => {
                let scrutinee = self.desugar_expr(*inner, out)?;
                let plan = self.expansion(span)?;
                let arms = self.build_try_arms(plan, true);
                let tmp = self.fresh("try");
                super::bind_ty(&mut self.var_tys, &tmp, Some(plan.payload_ty.clone()));
                out.push(Stmt {
                    kind: StmtKind::LetMatch {
                        name: tmp.clone(),
                        ownership: plan.mode,
                        ty: plan.payload_ty.clone(),
                        refinement: None,
                        scrutinee,
                        arms,
                    },
                    span,
                });
                Ok(Expr {
                    kind: ExprKind::Var(tmp),
                    span,
                })
            }
            ExprKind::BinOp(op, l, r) => self.desugar_binop_chain(op, *l, *r, span, out),
            ExprKind::UnOp(op, e) => {
                let e = self.desugar_expr(*e, out)?;
                Ok(Expr {
                    kind: ExprKind::UnOp(op, Box::new(e)),
                    span,
                })
            }
            ExprKind::Cast(e, ty) => {
                let e = self.desugar_expr(*e, out)?;
                Ok(Expr {
                    kind: ExprKind::Cast(Box::new(e), ty),
                    span,
                })
            }
            ExprKind::Call {
                callee,
                args,
                type_args,
            } => self.desugar_call(callee, args, type_args, span, out),
            ExprKind::MethodCall {
                receiver,
                method,
                args,
                type_args,
            } => self.desugar_method_call(*receiver, method, args, type_args, span, out),
            ExprKind::ArrayLit(elems) => {
                let last_ctrl = elems.iter().rposition(expr_has_control);
                let mut new_elems = Vec::with_capacity(elems.len());
                for (i, e) in elems.into_iter().enumerate() {
                    let mut d = self.desugar_expr(e, out)?;
                    if last_ctrl.is_some_and(|lc| i < lc) && needs_value_hoist(&d) {
                        d = self.hoist_expr(d, out);
                    }
                    new_elems.push(d);
                }
                Ok(Expr {
                    kind: ExprKind::ArrayLit(new_elems),
                    span,
                })
            }
            ExprKind::ArrayRepeat(v, n) => {
                let v = self.desugar_expr(*v, out)?;
                Ok(Expr {
                    kind: ExprKind::ArrayRepeat(Box::new(v), n),
                    span,
                })
            }
            ExprKind::ArrayRepeatConst(v, c) => {
                let v = self.desugar_expr(*v, out)?;
                Ok(Expr {
                    kind: ExprKind::ArrayRepeatConst(Box::new(v), c),
                    span,
                })
            }
            ExprKind::Index(a, i) => {
                let mut a = self.desugar_expr(*a, out)?;
                if expr_has_control(&i) {
                    a = self.hoist_index_base(a, &i, out)?;
                }
                let i = self.desugar_expr(*i, out)?;
                Ok(Expr {
                    kind: ExprKind::Index(Box::new(a), Box::new(i)),
                    span,
                })
            }
            ExprKind::StructLit {
                name,
                fields,
                type_args,
            } => {
                let last_ctrl = fields.iter().rposition(|(_, v)| expr_has_control(v));
                let mut new_fields = Vec::with_capacity(fields.len());
                for (i, (k, v)) in fields.into_iter().enumerate() {
                    let mut d = self.desugar_expr(v, out)?;
                    if last_ctrl.is_some_and(|lc| i < lc) && needs_value_hoist(&d) {
                        d = self.hoist_expr(d, out);
                    }
                    new_fields.push((k, d));
                }
                Ok(Expr {
                    kind: ExprKind::StructLit {
                        name,
                        fields: new_fields,
                        type_args,
                    },
                    span,
                })
            }
            ExprKind::FieldAccess(base, field) => {
                let base = self.desugar_expr(*base, out)?;
                Ok(Expr {
                    kind: ExprKind::FieldAccess(Box::new(base), field),
                    span,
                })
            }
            ExprKind::EnumVariant {
                enum_name,
                variant,
                payload,
                type_args,
            } => {
                let payload = match payload {
                    Some(p) => Some(Box::new(self.desugar_expr(*p, out)?)),
                    None => None,
                };
                Ok(Expr {
                    kind: ExprKind::EnumVariant {
                        enum_name,
                        variant,
                        payload,
                        type_args,
                    },
                    span,
                })
            }
            leaf => Ok(Expr { kind: leaf, span }),
        }
    }
}
