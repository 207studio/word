use word_ast::ast::{
    DropDecl, Expr, ExprKind, FnDecl, MatchArm, Param, Stmt, StmtKind, StructDecl, Type,
};

#[derive(Default)]
pub(crate) struct Refs {
    pub types: Vec<String>,
    pub fns: Vec<String>,
    pub closure: Option<word_ast::Span>,
}

impl Refs {
    pub(crate) fn ty(&mut self, ty: &Type) {
        match ty {
            Type::Struct(n) | Type::Enum(n) => self.types.push(n.clone()),
            Type::Array(e, _) | Type::NamedArray(e, _) | Type::Slice(e) => self.ty(e),
            _ => {}
        }
    }

    pub(crate) fn expr(&mut self, e: &Expr) {
        match &e.kind {
            ExprKind::Closure(c) => self.closure = Some(c.origin),
            ExprKind::Quantifier {
                lower, upper, body, ..
            } => {
                self.expr(lower);
                self.expr(upper);
                self.expr(body);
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
            ExprKind::BinOp(_, _, _) => {
                let mut stack = vec![e];
                while let Some(cur) = stack.pop() {
                    if let ExprKind::BinOp(_, l, r) = &cur.kind {
                        stack.push(r);
                        stack.push(l);
                    } else {
                        self.expr(cur);
                    }
                }
            }
            ExprKind::Index(l, r) => {
                self.expr(l);
                self.expr(r);
            }
            ExprKind::UnOp(_, x)
            | ExprKind::ArrayRepeat(x, _)
            | ExprKind::ArrayRepeatConst(x, _)
            | ExprKind::FieldAccess(x, _) => self.expr(x),
            ExprKind::Cast(x, ty) => {
                self.ty(ty);
                self.expr(x);
            }
            ExprKind::ArrayLit(elems) => elems.iter().for_each(|x| self.expr(x)),
            ExprKind::Call {
                callee,
                args,
                type_args,
            } => {
                self.fns.push(callee.clone());
                type_args.iter().for_each(|t| self.ty(t));
                args.iter().for_each(|x| self.expr(x));
            }
            ExprKind::StructLit { name, fields, .. } => {
                self.types.push(name.clone());
                fields.iter().for_each(|(_, x)| self.expr(x));
            }
            ExprKind::EnumVariant {
                enum_name, payload, ..
            } => {
                self.types.push(enum_name.clone());
                if let Some(x) = payload {
                    self.expr(x);
                }
            }
            ExprKind::MethodCall {
                receiver,
                args,
                type_args,
                ..
            } => {
                self.expr(receiver);
                type_args.iter().for_each(|t| self.ty(t));
                args.iter().for_each(|x| self.expr(x));
            }
            ExprKind::Try(x) => self.expr(x),
            ExprKind::IfExpr {
                cond,
                then_body,
                else_body,
            } => {
                self.expr(cond);
                self.stmts(then_body);
                self.stmts(else_body);
            }
            ExprKind::MatchExpr { scrutinee, arms } => {
                self.expr(scrutinee);
                self.arms(arms);
            }
        }
    }

    pub(crate) fn struct_decl(&mut self, s: &StructDecl) {
        s.fields.iter().for_each(|(_, t)| self.ty(t));
        s.defaults
            .iter()
            .chain(&s.field_ranges)
            .flatten()
            .for_each(|d| self.expr(d));
        s.models.iter().for_each(|m| {
            self.ty(&m.ty);
            self.expr(&m.expr);
        });
        s.invariants.iter().for_each(|i| self.expr(i));
    }

    pub(crate) fn params(&mut self, params: &[Param]) {
        for p in params {
            self.ty(&p.ty);
            p.refinement.iter().for_each(|r| self.expr(r));
        }
    }

    fn arms(&mut self, arms: &[MatchArm]) {
        for arm in arms {
            arm.pattern.iter().for_each(|p| self.expr(p));
            self.stmts(&arm.body);
        }
    }

    fn stmts(&mut self, stmts: &[Stmt]) {
        for s in stmts {
            match &s.kind {
                StmtKind::GhostLet { ty, value, .. } => {
                    self.ty(ty);
                    self.expr(value);
                }
                StmtKind::Let {
                    ty,
                    refinement,
                    value,
                    ..
                } => {
                    self.ty(ty);
                    refinement.iter().for_each(|r| self.expr(r));
                    self.expr(value);
                }
                StmtKind::LetMatch {
                    ty,
                    refinement,
                    scrutinee,
                    arms,
                    ..
                } => {
                    self.ty(ty);
                    refinement.iter().for_each(|r| self.expr(r));
                    self.expr(scrutinee);
                    self.arms(arms);
                }
                StmtKind::Assign { value, .. }
                | StmtKind::FieldAssign { value, .. }
                | StmtKind::Return(value)
                | StmtKind::Expr(value) => self.expr(value),
                StmtKind::IndexAssign { index, value, .. } => {
                    self.expr(index);
                    self.expr(value);
                }
                StmtKind::If {
                    cond,
                    then_body,
                    else_body,
                } => {
                    self.expr(cond);
                    self.stmts(then_body);
                    self.stmts(else_body);
                }
                StmtKind::Match { scrutinee, arms } => {
                    self.expr(scrutinee);
                    self.arms(arms);
                }
                StmtKind::While {
                    test_prefix,
                    cond,
                    invariants,
                    decreases,
                    body,
                } => {
                    self.stmts(test_prefix);
                    self.expr(cond);
                    invariants.iter().for_each(|i| self.expr(i));
                    decreases.iter().for_each(|d| self.expr(d));
                    self.stmts(body);
                }
                StmtKind::Break
                | StmtKind::Continue
                | StmtKind::Transition { .. }
                | StmtKind::Consume { .. } => {}
            }
        }
    }

    pub(crate) fn function(&mut self, f: &FnDecl) {
        self.params(&f.params);
        self.ty(&f.ret_ty);
        f.ret_refinement.iter().for_each(|r| self.expr(r));
        f.requires.iter().for_each(|r| self.expr(r));
        f.ensures.iter().for_each(|r| self.expr(r));
        f.decreases.iter().for_each(|r| self.expr(r));
        self.stmts(&f.body);
    }

    pub(crate) fn drop_decl(&mut self, d: &DropDecl) {
        self.stmts(&d.body);
    }
}
