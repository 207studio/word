use std::collections::HashMap;

use word_ast::{ClosureBody, ClosureExpr, Expr, ExprKind, MatchArm, Ownership, Stmt, StmtKind};
use word_hir::Capture;

use super::{Local, Mono};
use crate::mono::FnRef;

#[derive(Default)]
pub(super) struct Usage {
    places: HashMap<String, Vec<(Vec<String>, Ownership)>>,
    pub callbacks: Vec<String>,
    locals: Vec<String>,
    moved: bool,
    pub invalid_call: Option<word_ast::Span>,
}

impl Usage {
    pub fn analyze(mono: &Mono, closure: &ClosureExpr) -> Self {
        let mut uses = Self::default();
        uses.closure(mono, closure);
        uses
    }

    pub fn access(&self, cap: &Capture, copy: bool) -> Option<Ownership> {
        let mut access = None;
        for (fields, mode) in self.places.get(&cap.name)? {
            if !fields.starts_with(&cap.fields) && !cap.fields.starts_with(fields) {
                continue;
            }
            if !copy && *mode == Ownership::Own && fields == &cap.fields {
                return Some(Ownership::Own);
            }
            if *mode == Ownership::Inout {
                access = Some(Ownership::Inout);
            } else if access.is_none() {
                access = Some(Ownership::View);
            }
        }
        access
    }

    fn place(&mut self, mono: &Mono, name: &str, fields: Vec<String>, mode: Ownership) {
        if self.locals.iter().rev().any(|local| local == name) {
            return;
        }
        if matches!(mono.lookup_local(name), Some(Local::Callback(_))) {
            if !self.callbacks.iter().any(|cb| cb == name) {
                self.callbacks.push(name.to_owned());
            }
        } else {
            self.places
                .entry(name.to_owned())
                .or_default()
                .push((fields, if self.moved { Ownership::Own } else { mode }));
        }
    }

    fn closure(&mut self, mono: &Mono, c: &ClosureExpr) {
        let start = self.locals.len();
        self.locals.extend(c.params.iter().map(|p| p.name.clone()));
        match &c.body {
            ClosureBody::Expr(e) => self.expr(mono, e, Ownership::Own),
            ClosureBody::Block(block) => self.block(mono, block, Ownership::Own),
        }
        self.locals.truncate(start);
    }

    fn arms(&mut self, mono: &Mono, arms: &[MatchArm], mode: Ownership) {
        for arm in arms {
            let start = self.locals.len();
            self.locals.extend(arm.binding.clone());
            self.block(mono, &arm.body, mode);
            self.locals.truncate(start);
        }
    }

    fn block(&mut self, mono: &Mono, stmts: &[Stmt], mode: Ownership) {
        let start = self.locals.len();
        for (i, s) in stmts.iter().enumerate() {
            match &s.kind {
                StmtKind::GhostLet { .. } => {}
                StmtKind::Let {
                    name,
                    ownership,
                    value,
                    ..
                } => {
                    self.expr(
                        mono,
                        value,
                        if matches!(ownership, Ownership::View | Ownership::Inout) {
                            *ownership
                        } else {
                            Ownership::Own
                        },
                    );
                    self.locals.push(name.clone());
                }
                StmtKind::LetMatch {
                    name,
                    scrutinee,
                    arms,
                    ..
                } => {
                    self.expr(
                        mono,
                        scrutinee,
                        if arms.iter().any(|a| a.inout) {
                            Ownership::Inout
                        } else {
                            Ownership::View
                        },
                    );
                    self.arms(mono, arms, Ownership::Own);
                    self.locals.push(name.clone());
                }
                StmtKind::Assign { name, value } => {
                    self.place(mono, name, Vec::new(), Ownership::Inout);
                    self.expr(mono, value, Ownership::Own);
                }
                StmtKind::FieldAssign {
                    target,
                    fields,
                    value,
                } => {
                    self.place(mono, target, fields.clone(), Ownership::Inout);
                    self.expr(mono, value, Ownership::Own);
                }
                StmtKind::PlaceAssign { target, value } => {
                    self.expr(mono, target, Ownership::Inout);
                    self.expr(mono, value, Ownership::Own);
                }
                StmtKind::IndexAssign {
                    array,
                    index,
                    value,
                    ..
                } => {
                    self.place(mono, array, Vec::new(), Ownership::Inout);
                    self.expr(mono, index, Ownership::View);
                    self.expr(mono, value, Ownership::Own);
                }
                StmtKind::If {
                    cond,
                    then_body,
                    else_body,
                } => {
                    self.expr(mono, cond, Ownership::View);
                    self.block(mono, then_body, Ownership::View);
                    self.block(mono, else_body, Ownership::View);
                }
                StmtKind::Match { scrutinee, arms } => {
                    self.expr(
                        mono,
                        scrutinee,
                        if arms.iter().any(|a| a.inout) {
                            Ownership::Inout
                        } else {
                            Ownership::View
                        },
                    );
                    self.arms(mono, arms, Ownership::View);
                }
                StmtKind::While {
                    test_prefix,
                    cond,
                    body,
                    ..
                } => {
                    self.block(mono, test_prefix, Ownership::View);
                    self.expr(mono, cond, Ownership::View);
                    self.block(mono, body, Ownership::View);
                }
                StmtKind::Return(e) => self.expr(mono, e, Ownership::Own),
                StmtKind::Expr(e) => self.expr(
                    mono,
                    e,
                    if i + 1 == stmts.len() {
                        mode
                    } else {
                        Ownership::View
                    },
                ),
                StmtKind::Transition { var, .. } => {
                    self.place(mono, var, Vec::new(), Ownership::Inout)
                }
                StmtKind::Consume { var } => self.place(mono, var, Vec::new(), Ownership::Own),
                StmtKind::Break | StmtKind::Continue => {}
            }
        }
        self.locals.truncate(start);
    }

    fn expr(&mut self, mono: &Mono, e: &Expr, mode: Ownership) {
        match &e.kind {
            ExprKind::Var(name) => self.place(mono, name, Vec::new(), mode),
            ExprKind::FieldAccess(..) => {
                let mut base = e;
                let mut fields = Vec::new();
                while let ExprKind::FieldAccess(b, field) = &base.kind {
                    fields.push(field.clone());
                    base = b;
                }
                if let ExprKind::Var(name) = &base.kind {
                    fields.reverse();
                    self.place(mono, name, fields, mode);
                } else {
                    self.expr(
                        mono,
                        base,
                        if mode == Ownership::Inout {
                            mode
                        } else {
                            Ownership::View
                        },
                    );
                }
            }
            ExprKind::Call { callee, args, .. } => {
                if !self.locals.contains(callee) && mono.proof_call(callee) {
                    return;
                }
                if !self.locals.contains(callee)
                    && mono
                        .lookup_local(callee)
                        .is_some_and(|local| !matches!(local, Local::Callback(_)))
                {
                    self.invalid_call.get_or_insert(e.span);
                }
                self.place(mono, callee, Vec::new(), Ownership::View);
                let params =
                    mono.fns
                        .find(callee, &mono.crate_name)
                        .map(|i| match mono.fns.items[i].decl {
                            FnRef::Fn(f) => &f.params,
                            FnRef::Extern(f) => &f.params,
                        });
                for (i, arg) in args.iter().enumerate() {
                    let mode = match mono.lookup_local(callee) {
                        Some(Local::Callback(b)) => b
                            .callback
                            .argument
                            .signature
                            .inputs
                            .get(i)
                            .map(|p| p.ownership),
                        _ => params.and_then(|ps| ps.get(i)).map(|p| p.ownership),
                    };
                    let mode = match mode {
                        Some(Ownership::Copy) => Ownership::Own,
                        Some(o) => o,
                        None if i == 0
                            && matches!(
                                callee.as_str(),
                                "slice.set"
                                    | "slice.store_u8"
                                    | "slice.store_i64"
                                    | "slice.from_array"
                                    | "mem.place"
                            ) =>
                        {
                            Ownership::Inout
                        }
                        None => Ownership::View,
                    };
                    self.expr(mono, arg, mode);
                }
            }
            ExprKind::Closure(c) => {
                let previous = self.moved;
                self.moved |= c.move_kw;
                self.closure(mono, c);
                self.moved = previous;
            }
            ExprKind::BinOp(..) => {
                let mut stack = vec![e];
                while let Some(x) = stack.pop() {
                    if let ExprKind::BinOp(_, a, b) = &x.kind {
                        stack.extend([b.as_ref(), a.as_ref()]);
                    } else {
                        self.expr(mono, x, Ownership::View);
                    }
                }
            }
            ExprKind::Index(a, b) => {
                self.expr(
                    mono,
                    a,
                    if mode == Ownership::Inout {
                        mode
                    } else {
                        Ownership::View
                    },
                );
                self.expr(mono, b, Ownership::View);
            }
            ExprKind::UnOp(_, v) | ExprKind::Cast(v, _) => self.expr(mono, v, Ownership::View),
            ExprKind::ArrayRepeat(v, _) | ExprKind::ArrayRepeatConst(v, _) | ExprKind::Try(v) => {
                self.expr(mono, v, Ownership::Own)
            }
            ExprKind::ArrayLit(es) => {
                for v in es {
                    self.expr(mono, v, Ownership::Own);
                }
            }
            ExprKind::StructLit { fields, .. } => {
                for (_, v) in fields {
                    self.expr(mono, v, Ownership::Own);
                }
            }
            ExprKind::EnumVariant {
                payload: Some(v), ..
            } => self.expr(mono, v, Ownership::Own),
            ExprKind::IfExpr {
                cond,
                then_body,
                else_body,
            } => {
                self.expr(mono, cond, Ownership::View);
                self.block(mono, then_body, mode);
                self.block(mono, else_body, mode);
            }
            ExprKind::MatchExpr { scrutinee, arms } => {
                self.expr(
                    mono,
                    scrutinee,
                    if arms.iter().any(|a| a.inout) {
                        Ownership::Inout
                    } else {
                        Ownership::View
                    },
                );
                self.arms(mono, arms, mode);
            }
            _ => {}
        }
    }
}
