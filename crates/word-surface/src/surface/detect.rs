use word_ast::ast::*;

use super::{expr_has_control, Expansions};

pub(super) fn stmts_have_control(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|s| match &s.kind {
        StmtKind::GhostLet { .. } => false,
        StmtKind::Let { value, .. }
        | StmtKind::Assign { value, .. }
        | StmtKind::FieldAssign { value, .. } => expr_has_control(value),
        StmtKind::PlaceAssign {
            target: index,
            value,
        }
        | StmtKind::IndexAssign { index, value, .. } => {
            expr_has_control(index) || expr_has_control(value)
        }
        StmtKind::LetMatch {
            scrutinee, arms, ..
        }
        | StmtKind::Match { scrutinee, arms } => {
            expr_has_control(scrutinee)
                || arms.iter().any(|a| {
                    a.pattern.as_ref().is_some_and(expr_has_control) || stmts_have_control(&a.body)
                })
        }
        StmtKind::If {
            cond,
            then_body,
            else_body,
        } => {
            expr_has_control(cond) || stmts_have_control(then_body) || stmts_have_control(else_body)
        }
        StmtKind::While {
            test_prefix,
            cond,
            body,
            ..
        } => stmts_have_control(test_prefix) || expr_has_control(cond) || stmts_have_control(body),
        StmtKind::Return(e) | StmtKind::Expr(e) => expr_has_control(e),
        StmtKind::Break
        | StmtKind::Continue
        | StmtKind::Transition { .. }
        | StmtKind::Consume { .. } => false,
    })
}

#[derive(Clone, Copy)]
enum Context<'a> {
    Forbidden(&'static str),
    Pending,
    Checked(Option<&'a Expansions>),
}

#[derive(Default)]
pub(super) struct Sites {
    pub(super) needs_surface: bool,
    pub(super) has_try: bool,
}

pub(super) fn checked_expansion(
    expansions: Option<&Expansions>,
    span: Span,
) -> Result<&TryExpansion, String> {
    expansions
        .and_then(|map| map.get(&span))
        .filter(|plan| plan.origin == span)
        .ok_or_else(|| {
            format!(
                "line {}:{}: E_TYPE_MISMATCH: missing checked expansion for `?` [file_id={}]",
                span.line, span.col, span.file_id
            )
        })
}

pub(super) fn scan(program: &Program, plans: Option<&[Expansions]>) -> Result<Sites, String> {
    use Context::Forbidden;
    let mut sites = Sites::default();
    for c in &program.consts {
        sites.expr(&c.value, Forbidden("a constant"))?;
    }
    for s in &program.structs {
        sites.needs_surface |= s.collection_kind().is_some()
            || tuple_arity(&s.name).is_some()
            || super::strip_qualifier(&s.name) == "String";
        for value in s.defaults.iter().flatten() {
            sites.expr(value, Forbidden("a struct default"))?;
        }
        sites.specs(&[], s.field_ranges.iter().flatten())?;
        for inv in &s.invariants {
            sites.expr(inv, Forbidden("a struct invariant"))?;
        }
        for m in &s.models {
            sites.expr(&m.expr, Forbidden("a model"))?;
        }
    }
    for alias in &program.type_aliases {
        sites.specs(&[], alias.refinement.iter())?;
    }
    for f in &program.extern_fns {
        sites.specs(&f.params, std::iter::empty())?;
    }
    for m in program.ifaces.iter().flat_map(|i| &i.methods) {
        sites.specs(
            &m.params,
            m.requires
                .iter()
                .chain(&m.ensures)
                .chain(&m.ret_refinement)
                .chain(&m.decreases),
        )?;
    }
    for (i, f) in program.functions.iter().enumerate() {
        sites.needs_surface |= f.is_proof()
            || f.method_of.is_some()
            || f.type_bounds
                .iter()
                .any(|(_, bs)| bs.iter().any(|b| b.callable().is_some()));
        sites.specs(
            &f.params,
            f.requires
                .iter()
                .chain(&f.ensures)
                .chain(&f.ret_refinement)
                .chain(&f.decreases),
        )?;
        let ctx = if f.is_proof() {
            Forbidden("a proof function")
        } else if matches!(f.ret_ownership, Ownership::View | Ownership::Inout) {
            Forbidden("a borrowed projection")
        } else if let Some(plans) = plans {
            Context::Checked(plans.get(i))
        } else {
            Context::Pending
        };
        sites.block(&f.body, ctx)?;
    }
    for d in &program.drops {
        sites.block(&d.body, Forbidden("a drop body"))?;
    }
    Ok(sites)
}

pub(super) fn check_proof_argument(arg: &Expr) -> Result<(), String> {
    Sites::default().expr(arg, Context::Forbidden("a proof argument"))
}

impl Sites {
    fn specs<'a>(
        &mut self,
        params: &'a [Param],
        specs: impl Iterator<Item = &'a Expr>,
    ) -> Result<(), String> {
        for e in params
            .iter()
            .filter_map(|p| p.refinement.as_ref())
            .chain(specs)
        {
            self.expr(e, Context::Forbidden("a contract or refinement"))?;
        }
        Ok(())
    }

    fn arms(&mut self, arms: &[MatchArm], ctx: Context<'_>) -> Result<(), String> {
        for arm in arms {
            if let Some(pattern) = &arm.pattern {
                self.expr(pattern, ctx)?;
            }
            self.block(&arm.body, ctx)?;
        }
        Ok(())
    }

    fn block(&mut self, stmts: &[Stmt], ctx: Context<'_>) -> Result<(), String> {
        for stmt in stmts {
            match &stmt.kind {
                StmtKind::GhostLet { value, ty, .. } => {
                    self.needs_surface |= matches!(ty, Type::Generic { name, .. } if name == "Seq");
                    self.expr(value, Context::Forbidden("a ghost binding"))?
                }
                StmtKind::Let {
                    value, refinement, ..
                } => {
                    self.specs(&[], refinement.iter())?;
                    self.expr(value, ctx)?;
                }
                StmtKind::LetMatch {
                    scrutinee,
                    arms,
                    refinement,
                    ..
                } => {
                    self.specs(&[], refinement.iter())?;
                    self.expr(scrutinee, ctx)?;
                    self.arms(arms, ctx)?;
                }
                StmtKind::Match { scrutinee, arms } => {
                    self.expr(scrutinee, ctx)?;
                    self.arms(arms, ctx)?;
                }
                StmtKind::Assign { value, .. }
                | StmtKind::FieldAssign { value, .. }
                | StmtKind::Return(value)
                | StmtKind::Expr(value) => self.expr(value, ctx)?,
                StmtKind::PlaceAssign {
                    target: index,
                    value,
                }
                | StmtKind::IndexAssign { index, value, .. } => {
                    self.expr(index, ctx)?;
                    self.expr(value, ctx)?;
                }
                StmtKind::If {
                    cond,
                    then_body,
                    else_body,
                } => {
                    self.expr(cond, ctx)?;
                    self.block(then_body, ctx)?;
                    self.block(else_body, ctx)?;
                }
                StmtKind::While {
                    test_prefix,
                    cond,
                    invariants,
                    decreases,
                    body,
                } => {
                    self.block(test_prefix, ctx)?;
                    self.expr(cond, ctx)?;
                    self.specs(&[], invariants.iter().chain(decreases))?;
                    self.block(body, ctx)?;
                }
                StmtKind::Break
                | StmtKind::Continue
                | StmtKind::Transition { .. }
                | StmtKind::Consume { .. } => {}
            }
        }
        Ok(())
    }

    fn expr(&mut self, expr: &Expr, ctx: Context<'_>) -> Result<(), String> {
        let mut pending = vec![expr];
        while let Some(e) = pending.pop() {
            match &e.kind {
                ExprKind::Quantifier {
                    lower, upper, body, ..
                } => {
                    for term in [lower, upper, body] {
                        self.expr(term, Context::Forbidden("a quantifier"))?;
                    }
                }
                ExprKind::Closure(_) => self.needs_surface = true,
                ExprKind::Try(inner) => {
                    match ctx {
                        Context::Forbidden(site) => return Err(format!(
                            "line {}:{}: E_TYPE_MISMATCH: `?` is not allowed in {site} [file_id={}]", e.span.line, e.span.col, e.span.file_id
                        )),
                        Context::Checked(plans) => { checked_expansion(plans, e.span)?; }
                        Context::Pending => {}
                    }
                    self.has_try = true;
                    self.needs_surface = true;
                    pending.push(inner);
                }
                ExprKind::IfExpr {
                    cond,
                    then_body,
                    else_body,
                } => {
                    self.needs_surface = true;
                    self.expr(cond, ctx)?;
                    self.block(then_body, ctx)?;
                    self.block(else_body, ctx)?;
                }
                ExprKind::MatchExpr { scrutinee, arms } => {
                    self.needs_surface = true;
                    self.expr(scrutinee, ctx)?;
                    self.arms(arms, ctx)?;
                }
                ExprKind::EnumVariant {
                    enum_name, payload, ..
                } => {
                    self.needs_surface |= enum_name.is_empty();
                    pending.extend(payload.as_deref());
                }
                ExprKind::Call { callee, args, .. } => {
                    self.needs_surface |= callee.contains("::")
                        || super::receiver_or_intrinsic(callee).is_some()
                        || matches!(callee.as_str(), "io.print" | "io.println" | "io.write");
                    pending.extend(args.iter().rev());
                }
                ExprKind::MethodCall { receiver, args, .. } => {
                    self.needs_surface = true;
                    pending.extend(args.iter().rev());
                    pending.push(receiver);
                }
                ExprKind::BinOp(_, l, r) | ExprKind::Index(l, r) => {
                    pending.push(r);
                    pending.push(l);
                }
                ExprKind::UnOp(_, x)
                | ExprKind::Cast(x, _)
                | ExprKind::FieldAccess(x, _)
                | ExprKind::ArrayRepeat(x, _)
                | ExprKind::ArrayRepeatConst(x, _) => pending.push(x),
                ExprKind::ArrayLit(xs) => pending.extend(xs.iter().rev()),
                ExprKind::StructLit { fields, .. } => {
                    pending.extend(fields.iter().rev().map(|(_, v)| v))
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
            }
        }
        Ok(())
    }
}
