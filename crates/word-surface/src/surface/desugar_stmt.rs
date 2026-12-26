use word_ast::ast::*;

use super::{bind_ty, bool_if_arms, expr_has_control, needs_value_hoist, ControlDesugar, TryKind};

impl<'a> ControlDesugar<'a> {
    pub(super) fn desugar_match(
        &mut self,
        scrutinee: Expr,
        mut arms: Vec<MatchArm>,
        yield_value: bool,
        out: &mut Vec<Stmt>,
    ) -> Result<(Expr, Vec<MatchArm>), String> {
        let scr_ty = self.infer_value_ty(&scrutinee);
        let span = scrutinee.span;
        let mut scrutinee = self.desugar_expr(scrutinee, out)?;
        let mut guards = Vec::new();
        if arms
            .iter()
            .any(|arm| arm.pattern.as_ref().is_some_and(expr_has_control))
        {
            scrutinee = self.hoist_expr(scrutinee, out);
        }
        for (index, arm) in arms.iter_mut().enumerate() {
            if let Some(pattern) = arm.pattern.take_if(|pat| expr_has_control(pat)) {
                if guards.len() >= 64 {
                    return Err(format!(
                        "line {}:{}: too many control-flow match guards",
                        span.line, span.col
                    ));
                }
                let mut prelude = Vec::new();
                arm.pattern = Some(self.desugar_expr(pattern, &mut prelude)?);
                if index == 0 {
                    out.extend(prelude);
                } else {
                    guards.push((index, prelude));
                }
            }
            let saved = self.var_tys.clone();
            self.places
                .types
                .bind_arm(&mut self.var_tys, arm, scr_ty.as_ref());
            let body = std::mem::take(&mut arm.body);
            arm.body = if yield_value {
                self.desugar_value_stmts(body)?
            } else {
                self.desugar_stmts(body)?
            };
            self.var_tys = saved;
        }
        for (index, mut body) in guards.into_iter().rev() {
            let rest = arms.split_off(index);
            if yield_value {
                let name = self.fresh("guard");
                body.push(Stmt {
                    kind: StmtKind::LetMatch {
                        name: name.clone(),
                        ownership: Ownership::Copy,
                        ty: Type::Infer,
                        refinement: None,
                        scrutinee: scrutinee.clone(),
                        arms: rest,
                    },
                    span,
                });
                body.push(Stmt {
                    kind: StmtKind::Expr(Expr {
                        kind: ExprKind::Var(name),
                        span,
                    }),
                    span,
                });
            } else {
                body.push(Stmt {
                    kind: StmtKind::Match {
                        scrutinee: scrutinee.clone(),
                        arms: rest,
                    },
                    span,
                });
            }
            arms.push(MatchArm {
                pattern: None,
                binding: None,
                body,
            });
        }
        Ok((scrutinee, arms))
    }

    pub(super) fn desugar_stmt(&mut self, stmt: Stmt, out: &mut Vec<Stmt>) -> Result<(), String> {
        let span = stmt.span;
        match stmt.kind {
            StmtKind::Let {
                name,
                ownership,
                ty,
                refinement,
                value,
            } => {
                let next_ty = if ty != Type::Infer {
                    Some(ty.clone())
                } else {
                    self.infer_value_ty(&value)
                };
                match value.kind {
                    ExprKind::IfExpr {
                        cond,
                        then_body,
                        else_body,
                    } => {
                        let cond = self.desugar_expr(*cond, out)?;
                        let then_body = self.desugar_value_stmts(then_body)?;
                        let else_body = self.desugar_value_stmts(else_body)?;
                        out.push(Stmt {
                            kind: StmtKind::LetMatch {
                                name: name.clone(),
                                ownership,
                                ty,
                                refinement,
                                scrutinee: cond,
                                arms: bool_if_arms(then_body, else_body, span),
                            },
                            span,
                        });
                    }
                    ExprKind::MatchExpr { scrutinee, arms } => {
                        let (scrutinee, arms) = self.desugar_match(*scrutinee, arms, true, out)?;
                        out.push(Stmt {
                            kind: StmtKind::LetMatch {
                                name: name.clone(),
                                ownership,
                                ty,
                                refinement,
                                scrutinee,
                                arms,
                            },
                            span,
                        });
                    }
                    ExprKind::Try(inner) => {
                        let scrutinee = self.desugar_expr(*inner, out)?;
                        let arms = self.build_try_arms(span, true)?;
                        out.push(Stmt {
                            kind: StmtKind::LetMatch {
                                name: name.clone(),
                                ownership,
                                ty,
                                refinement,
                                scrutinee,
                                arms,
                            },
                            span,
                        });
                    }
                    _ => {
                        let value = self.desugar_expr(value, out)?;
                        out.push(Stmt {
                            kind: StmtKind::Let {
                                name: name.clone(),
                                ownership,
                                ty,
                                refinement,
                                value,
                            },
                            span,
                        });
                    }
                }
                bind_ty(&mut self.var_tys, &name, next_ty);
            }
            StmtKind::LetMatch {
                name,
                ownership,
                ty,
                refinement,
                scrutinee,
                arms,
            } => {
                let scr_ty = self.infer_value_ty(&scrutinee);
                let next_ty = if ty != Type::Infer {
                    Some(ty.clone())
                } else {
                    self.places
                        .types
                        .infer_arms_ty(scr_ty.as_ref(), &arms, &self.var_tys)
                };
                let (scrutinee, arms) = self.desugar_match(scrutinee, arms, true, out)?;
                out.push(Stmt {
                    kind: StmtKind::LetMatch {
                        name: name.clone(),
                        ownership,
                        ty,
                        refinement,
                        scrutinee,
                        arms,
                    },
                    span,
                });
                bind_ty(&mut self.var_tys, &name, next_ty);
            }
            StmtKind::Assign { name, value } => {
                let value = self.desugar_expr(value, out)?;
                out.push(Stmt {
                    kind: StmtKind::Assign { name, value },
                    span,
                });
            }
            StmtKind::FieldAssign {
                target,
                fields,
                value,
            } => {
                let value = self.desugar_expr(value, out)?;
                out.push(Stmt {
                    kind: StmtKind::FieldAssign {
                        target,
                        fields,
                        value,
                    },
                    span,
                });
            }
            StmtKind::IndexAssign {
                array,
                index,
                value,
            } => {
                let array = self.hoist_index_target(array, &[&index, &value], span, out)?;
                let v_ctrl = expr_has_control(&value);
                let mut index = self.desugar_expr(index, out)?;
                if v_ctrl && needs_value_hoist(&index) {
                    index = self.hoist_expr(index, out);
                }
                let value = self.desugar_expr(value, out)?;
                out.push(Stmt {
                    kind: StmtKind::IndexAssign {
                        array,
                        index,
                        value,
                    },
                    span,
                });
            }
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                let cond = self.desugar_expr(cond, out)?;
                let saved = self.var_tys.clone();
                let then_body = self.desugar_stmts(then_body)?;
                self.var_tys = saved.clone();
                let else_body = self.desugar_stmts(else_body)?;
                self.var_tys = saved;
                out.push(Stmt {
                    kind: StmtKind::If {
                        cond,
                        then_body,
                        else_body,
                    },
                    span,
                });
            }
            StmtKind::Match { scrutinee, arms } => {
                let (scrutinee, arms) = self.desugar_match(scrutinee, arms, false, out)?;
                out.push(Stmt {
                    kind: StmtKind::Match { scrutinee, arms },
                    span,
                });
            }
            StmtKind::While {
                cond,
                invariants,
                decreases,
                body,
            } => {
                if expr_has_control(&cond) {
                    return Err(format!(
                        "line {}:{}: `if`, `match`, or `?` expression is not allowed directly inside a `while` condition",
                        cond.span.line, cond.span.col
                    ));
                }
                let saved = self.var_tys.clone();
                let body = self.desugar_stmts(body)?;
                self.var_tys = saved;
                out.push(Stmt {
                    kind: StmtKind::While {
                        cond,
                        invariants,
                        decreases,
                        body,
                    },
                    span,
                });
            }
            StmtKind::Return(expr) => {
                let expr = self.desugar_expr(expr, out)?;
                out.push(Stmt {
                    kind: StmtKind::Return(expr),
                    span,
                });
            }
            StmtKind::Expr(expr) => match expr.kind {
                ExprKind::Try(inner) => {
                    let scrutinee = self.desugar_expr(*inner, out)?;
                    let arms = self.build_try_arms(span, false)?;
                    out.push(Stmt {
                        kind: StmtKind::Match { scrutinee, arms },
                        span,
                    });
                }
                _ => {
                    let expr = self.desugar_expr(expr, out)?;
                    out.push(Stmt {
                        kind: StmtKind::Expr(expr),
                        span,
                    });
                }
            },
            other @ (StmtKind::Break | StmtKind::Transition { .. } | StmtKind::Consume { .. }) => {
                out.push(Stmt { kind: other, span });
            }
        }
        Ok(())
    }

    pub(super) fn build_try_arms(
        &mut self,
        span: Span,
        yield_value: bool,
    ) -> Result<Vec<MatchArm>, String> {
        let Some((kind, enum_name)) = self.ret_try.clone() else {
            return Err(format!(
                "line {}:{}: `?` operator requires enclosing function to return `Option` or `Result`",
                span.line, span.col
            ));
        };
        let ok_var = self.fresh("try_ok");
        let ok_body = if yield_value {
            vec![Stmt {
                kind: StmtKind::Expr(Expr {
                    kind: ExprKind::Var(ok_var.clone()),
                    span,
                }),
                span,
            }]
        } else {
            Vec::new()
        };
        match kind {
            TryKind::Option => Ok(vec![
                MatchArm {
                    pattern: Some(Expr {
                        kind: ExprKind::EnumVariant {
                            enum_name: enum_name.clone(),
                            variant: "Some".to_string(),
                            payload: None,
                            type_args: Vec::new(),
                        },
                        span,
                    }),
                    binding: Some(ok_var),
                    body: ok_body,
                },
                MatchArm {
                    pattern: Some(Expr {
                        kind: ExprKind::EnumVariant {
                            enum_name: enum_name.clone(),
                            variant: "None".to_string(),
                            payload: None,
                            type_args: Vec::new(),
                        },
                        span,
                    }),
                    binding: None,
                    body: vec![Stmt {
                        kind: StmtKind::Return(Expr {
                            kind: ExprKind::EnumVariant {
                                enum_name,
                                variant: "None".to_string(),
                                payload: None,
                                type_args: Vec::new(),
                            },
                            span,
                        }),
                        span,
                    }],
                },
            ]),
            TryKind::Result => {
                let err_var = self.fresh("try_err");
                Ok(vec![
                    MatchArm {
                        pattern: Some(Expr {
                            kind: ExprKind::EnumVariant {
                                enum_name: enum_name.clone(),
                                variant: "Ok".to_string(),
                                payload: None,
                                type_args: Vec::new(),
                            },
                            span,
                        }),
                        binding: Some(ok_var),
                        body: ok_body,
                    },
                    MatchArm {
                        pattern: Some(Expr {
                            kind: ExprKind::EnumVariant {
                                enum_name: enum_name.clone(),
                                variant: "Err".to_string(),
                                payload: None,
                                type_args: Vec::new(),
                            },
                            span,
                        }),
                        binding: Some(err_var.clone()),
                        body: vec![Stmt {
                            kind: StmtKind::Return(Expr {
                                kind: ExprKind::EnumVariant {
                                    enum_name,
                                    variant: "Err".to_string(),
                                    payload: Some(Box::new(Expr {
                                        kind: ExprKind::Var(err_var),
                                        span,
                                    })),
                                    type_args: Vec::new(),
                                },
                                span,
                            }),
                            span,
                        }],
                    },
                ])
            }
        }
    }
}
