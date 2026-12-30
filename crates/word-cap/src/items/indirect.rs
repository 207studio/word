use super::*;

pub(super) fn resolve(f: &FnDecl, globals: &BTreeSet<&str>) -> Option<Box<FnDecl>> {
    let candidate =
        |name: &str| globals.contains(name) || !crate::intrinsic_required_effects(name).is_empty();
    if !f.params.iter().any(|p| {
        candidate(&p.name) || crate::callable_bound(f, &p.ty).is_some() || p.ty.is_stored_fn()
    }) && !has_binding(&f.body, &candidate)
    {
        return None;
    }
    let mut resolved = Box::new(f.clone());
    let mut scope = Scope {
        names: f.params.iter().map(|p| p.name.clone()).collect(),
        changed: false,
    };
    scope.block(&mut resolved.body);
    scope.changed.then_some(resolved)
}

fn has_binding(body: &[Stmt], candidate: &impl Fn(&str) -> bool) -> bool {
    body.iter().any(|s| {
        match &s.kind {
            StmtKind::Let { name, .. } | StmtKind::LetMatch { name, .. } if candidate(name) => {
                return true
            }
            StmtKind::Match { arms, .. } | StmtKind::LetMatch { arms, .. }
                if arms
                    .iter()
                    .any(|a| a.binding.as_deref().is_some_and(candidate)) =>
            {
                return true
            }
            _ => {}
        }
        child_blocks(s)
            .into_iter()
            .any(|b| has_binding(b, candidate))
    })
}

struct Scope {
    names: Vec<String>,
    changed: bool,
}

impl Scope {
    fn block(&mut self, body: &mut [Stmt]) {
        let mark = self.names.len();
        self.statements(body);
        self.names.truncate(mark);
    }

    fn arms(&mut self, arms: &mut [MatchArm]) {
        for arm in arms {
            let mark = self.names.len();
            self.names.extend(arm.binding.iter().cloned());
            self.statements(&mut arm.body);
            self.names.truncate(mark);
        }
    }

    fn statements(&mut self, body: &mut [Stmt]) {
        for s in body {
            match &mut s.kind {
                StmtKind::Let { value, .. }
                | StmtKind::GhostLet { value, .. }
                | StmtKind::Assign { value, .. }
                | StmtKind::FieldAssign { value, .. }
                | StmtKind::Expr(value)
                | StmtKind::Return(value) => self.expr(value),
                StmtKind::PlaceAssign {
                    target: index,
                    value,
                }
                | StmtKind::IndexAssign { index, value, .. } => {
                    self.expr(index);
                    self.expr(value);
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
                    body,
                    ..
                } => {
                    let mark = self.names.len();
                    self.statements(test_prefix);
                    self.expr(cond);
                    self.statements(body);
                    self.names.truncate(mark);
                }
                StmtKind::Match { scrutinee, arms }
                | StmtKind::LetMatch {
                    scrutinee, arms, ..
                } => {
                    self.expr(scrutinee);
                    self.arms(arms);
                }
                _ => {}
            }
            if let StmtKind::Let { name, .. } | StmtKind::LetMatch { name, .. } = &s.kind {
                self.names.push(name.clone());
            }
        }
    }

    fn expr(&mut self, e: &mut Expr) {
        match &mut e.kind {
            ExprKind::Call {
                callee,
                args,
                type_args,
            } => {
                for arg in &mut *args {
                    self.expr(arg);
                }
                if self.names.contains(callee) {
                    e.kind = ExprKind::MethodCall {
                        receiver: Box::new(Expr {
                            kind: ExprKind::Var(std::mem::take(callee)),
                            span: e.span,
                        }),
                        method: INVOKE_METHOD.into(),
                        args: std::mem::take(args),
                        type_args: std::mem::take(type_args),
                    };
                    self.changed = true;
                }
            }
            ExprKind::IfExpr {
                cond,
                then_body,
                else_body,
            } => {
                self.expr(cond);
                self.block(then_body);
                self.block(else_body);
            }
            ExprKind::MatchExpr { scrutinee, arms } => {
                self.expr(scrutinee);
                self.arms(arms);
            }
            ExprKind::MethodCall { receiver, args, .. } => {
                self.expr(receiver);
                for arg in args {
                    self.expr(arg);
                }
            }
            ExprKind::BinOp(_, a, b) | ExprKind::Index(a, b) => {
                self.expr(a);
                self.expr(b);
            }
            ExprKind::UnOp(_, x)
            | ExprKind::Cast(x, _)
            | ExprKind::FieldAccess(x, _)
            | ExprKind::ArrayRepeat(x, _)
            | ExprKind::ArrayRepeatConst(x, _)
            | ExprKind::Try(x)
            | ExprKind::EnumVariant {
                payload: Some(x), ..
            } => self.expr(x),
            ExprKind::ArrayLit(xs) => xs.iter_mut().for_each(|x| self.expr(x)),
            ExprKind::StructLit { fields, .. } => fields.iter_mut().for_each(|(_, x)| self.expr(x)),
            _ => {}
        }
    }
}
