use word_ast::ast::{
    DropDecl, Expr, ExprKind, FnDecl, MatchArm, Param, Stmt, StmtKind, StructDecl, Type,
};
use word_hir::IntrinsicKind;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum TypeUse {
    Value,
    Layout,
}

#[derive(Default)]
pub(crate) struct Refs<'a> {
    pub runtime: Option<&'a crate::mono::Mono<'a>>,
    pub constants: Vec<String>,
    pub threads: Vec<String>,
    pub literals: Vec<String>,
    pub types: Vec<(String, TypeUse)>,
    pub fns: Vec<String>,
    pub closure: Option<word_ast::Span>,
}

impl Refs<'_> {
    pub(crate) fn ty(&mut self, ty: &Type) {
        self.type_use(ty, TypeUse::Value);
    }

    pub(crate) fn type_use(&mut self, ty: &Type, usage: TypeUse) {
        match ty {
            Type::Struct(n) | Type::Enum(n) => self.types.push((n.clone(), usage)),
            Type::Generic { args, .. } if self.runtime.is_none() => {
                args.iter().for_each(|t| self.type_use(t, usage));
            }
            Type::NamedArray(e, n) => {
                self.constants.push(n.clone());
                self.type_use(e, usage);
            }
            Type::Array(e, _) | Type::Slice(e) => self.type_use(e, usage),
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
            | ExprKind::Unit
            | ExprKind::NewResource { .. } => {}
            ExprKind::Str(value) => self.literals.push(value.clone()),
            ExprKind::Var(name) => self.constants.push(name.clone()),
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
            ExprKind::UnOp(_, x) | ExprKind::ArrayRepeat(x, _) | ExprKind::FieldAccess(x, _) => {
                self.expr(x)
            }
            ExprKind::ArrayRepeatConst(x, name) => {
                self.constants.push(name.clone());
                self.expr(x);
            }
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
                if self
                    .runtime
                    .is_some_and(|mono| callee == "assert" || mono.proof_function(callee))
                {
                    return;
                }
                if callee == "thread.spawn" {
                    if let Some(ExprKind::Var(name)) = args.first().map(|x| &x.kind) {
                        self.threads.push(name.clone());
                    }
                }
                self.fns.push(callee.clone());
                for ty in type_args {
                    let usage = if self.runtime.is_some()
                        && IntrinsicKind::from_name(callee) == IntrinsicKind::MemSizeOf
                    {
                        TypeUse::Layout
                    } else {
                        TypeUse::Value
                    };
                    self.type_use(ty, usage);
                }
                args.iter().for_each(|x| self.expr(x));
            }
            ExprKind::StructLit { name, fields, .. } => {
                self.types.push((name.clone(), TypeUse::Value));
                fields.iter().for_each(|(_, x)| self.expr(x));
            }
            ExprKind::EnumVariant {
                enum_name, payload, ..
            } => {
                self.types.push((enum_name.clone(), TypeUse::Value));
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

    pub(crate) fn struct_decl(&mut self, s: &StructDecl, usage: TypeUse) {
        s.fields.iter().for_each(|(_, t)| self.type_use(t, usage));
        if usage == TypeUse::Layout {
            return;
        }
        s.defaults.iter().flatten().for_each(|d| self.expr(d));
        if self.runtime.is_some() {
            return;
        }
        s.field_ranges.iter().flatten().for_each(|d| self.expr(d));
        s.models.iter().for_each(|m| {
            self.ty(&m.ty);
            self.expr(&m.expr);
        });
        s.invariants.iter().for_each(|i| self.expr(i));
    }

    pub(crate) fn params(&mut self, params: &[Param]) {
        for p in params {
            self.ty(&p.ty);
            if self.runtime.is_none() {
                p.refinement.iter().for_each(|r| self.expr(r));
            }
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
                    if self.runtime.is_some() {
                        continue;
                    }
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
                    if self.runtime.is_none() {
                        refinement.iter().for_each(|r| self.expr(r));
                    }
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
                    if self.runtime.is_none() {
                        refinement.iter().for_each(|r| self.expr(r));
                    }
                    self.expr(scrutinee);
                    self.arms(arms);
                }
                StmtKind::Assign { value, .. }
                | StmtKind::FieldAssign { value, .. }
                | StmtKind::Return(value)
                | StmtKind::Expr(value) => self.expr(value),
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
                    if self.runtime.is_none() {
                        invariants.iter().for_each(|i| self.expr(i));
                    }
                    if self.runtime.is_none() {
                        decreases.iter().for_each(|d| self.expr(d));
                    }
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
        if self.runtime.is_none() {
            f.ret_refinement.iter().for_each(|r| self.expr(r));
            f.requires.iter().for_each(|r| self.expr(r));
            f.ensures.iter().for_each(|r| self.expr(r));
            f.decreases.iter().for_each(|r| self.expr(r));
        }
        self.stmts(&f.body);
    }

    pub(crate) fn drop_decl(&mut self, d: &DropDecl) {
        self.stmts(&d.body);
    }
}
