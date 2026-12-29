use word_ast::ast::{Expr, ExprKind, MatchArm, Stmt, StmtKind, Type};

use crate::hir::{
    HirCallTarget, HirExpr, HirExprKind, HirMatchArm, HirStmt, HirStmtKind, HirVarRef,
    IntrinsicKind,
};
use crate::ids::DefKind;
use crate::ty::HirTy;
use crate::typeck;

use super::{Builder, Subject};

struct LetParts<'a> {
    name: &'a str,
    declared: &'a Type,
    refinement: Option<&'a Expr>,
}

pub fn statement_hint<'a, T>(remaining: &[Stmt], tail: Option<&'a T>, ret: &'a T) -> Option<&'a T> {
    let [current, next, rest @ ..] = remaining else {
        return tail;
    };
    let StmtKind::LetMatch {
        name,
        ty: Type::Infer,
        ..
    } = &current.kind
    else {
        return None;
    };
    if !name.starts_with("__") {
        return None;
    }
    match &next.kind {
        StmtKind::Return(Expr {
            kind: ExprKind::Var(v),
            ..
        }) if v == name => Some(ret),
        StmtKind::Expr(Expr {
            kind: ExprKind::Var(v),
            ..
        }) if rest.is_empty() && v == name => tail,
        _ => None,
    }
}

fn tail_of(body: &[HirStmt]) -> Option<&HirExpr> {
    match &body.last()?.kind {
        HirStmtKind::Expr(e) => Some(e),
        _ => None,
    }
}

fn tail_mut(body: &mut [HirStmt]) -> Option<&mut HirExpr> {
    match &mut body.last_mut()?.kind {
        HirStmtKind::Expr(e) => Some(e),
        _ => None,
    }
}

fn intrinsic_kind(e: &HirExpr) -> Option<IntrinsicKind> {
    match &e.kind {
        HirExprKind::Call {
            target: HirCallTarget::Intrinsic(kind, name, _),
            ..
        } if name != "os.exit" => Some(*kind),
        _ => None,
    }
}

fn diverges(e: &HirExpr) -> bool {
    matches!(
        &e.kind,
        HirExprKind::Call { target: HirCallTarget::Intrinsic(kind, name, _), .. }
            if *kind == IntrinsicKind::Trap || name == "os.exit"
    )
}

fn decides_first(e: &HirExpr) -> bool {
    let typed_first = matches!(
        intrinsic_kind(e),
        Some(
            IntrinsicKind::MemTake
                | IntrinsicKind::MemCopy
                | IntrinsicKind::MemPlace
                | IntrinsicKind::MemSlice
                | IntrinsicKind::MemSizeOf
                | IntrinsicKind::Atomic
                | IntrinsicKind::Thread
        )
    );
    typed_first && e.ty != HirTy::Unit
}

fn branch_type(bodies: &[&[HirStmt]], want: Option<&HirTy>) -> HirTy {
    let tails: Vec<&HirExpr> = bodies
        .iter()
        .filter_map(|b| tail_of(b))
        .filter(|e| !diverges(e))
        .collect();
    let typed = tails.iter().find(|e| decides_first(e)).or_else(|| {
        tails
            .iter()
            .find(|e| !typeck::literal_of(e).numeric && !typeck::is_unknown(&e.ty))
    });
    if let Some(e) = typed {
        return e.ty.clone();
    }
    if tails.is_empty() {
        return want.cloned().unwrap_or(HirTy::Unit);
    }
    if let Some(want) = want.filter(|w| typeck::is_numeric(w)) {
        return want.clone();
    }
    if tails.iter().all(|e| typeck::literal_of(e).numeric) {
        let float = tails.iter().any(|e| typeck::literal_of(e).float);
        return if float { HirTy::F64 } else { HirTy::I64 };
    }
    tails[0].ty.clone()
}

fn unify_tails<'a>(bodies: impl Iterator<Item = &'a mut Vec<HirStmt>>, ty: &HirTy) {
    for body in bodies {
        let Some(tail) = tail_mut(body) else {
            continue;
        };
        if typeck::literal_of(tail).numeric || typeck::is_unknown(&tail.ty) {
            typeck::adapt(tail, ty);
        }
    }
}

impl Builder<'_, '_> {
    pub(crate) fn block(&mut self, stmts: &[Stmt], tail: Option<&HirTy>) -> Vec<HirStmt> {
        let mark = self.locals.mark();
        let out = self.stmts(stmts, tail);
        self.locals.release(mark);
        out
    }

    pub(crate) fn stmts(&mut self, stmts: &[Stmt], tail: Option<&HirTy>) -> Vec<HirStmt> {
        let mut out = Vec::with_capacity(stmts.len());
        for (i, s) in stmts.iter().enumerate() {
            let want = statement_hint(&stmts[i..], tail, &self.ret_ty).cloned();
            out.push(self.stmt(s, want.as_ref()));
        }
        out
    }

    fn stmt(&mut self, s: &Stmt, tail: Option<&HirTy>) -> HirStmt {
        let kind = match &s.kind {
            StmtKind::GhostLet {
                name,
                ty,
                value,
                update,
            } => {
                let target = update.then(|| self.ghost_target(name, s.span));
                let saved = self.enter_proof();
                let (local, declared) = match target {
                    Some((local, ty)) => (Some(local), Some(ty)),
                    None => (None, (*ty != Type::Infer).then(|| self.ty(ty, s.span))),
                };
                let value = self.expr(value, declared.as_ref());
                let ty = declared.unwrap_or_else(|| value.ty.clone());
                self.check_ghost_type(&ty, s.span);
                self.site = saved;
                self.require_type(&value, &ty);
                let local = local.unwrap_or_else(|| {
                    let local = self.locals.declare(name, ty.clone(), s.span);
                    self.ghosts.insert(local);
                    self.writable.insert(local);
                    local
                });
                HirStmtKind::GhostLet {
                    update: *update,
                    local,
                    name: name.clone(),
                    ty,
                    value,
                }
            }
            StmtKind::Let {
                name,
                ownership,
                ty,
                refinement,
                value,
            } => {
                let parts = LetParts {
                    name,
                    declared: ty,
                    refinement: refinement.as_ref(),
                };
                self.let_stmt(s, parts, *ownership, value)
            }
            StmtKind::LetMatch {
                name,
                ownership,
                ty,
                refinement,
                scrutinee,
                arms,
            } => {
                let parts = LetParts {
                    name,
                    declared: ty,
                    refinement: refinement.as_ref(),
                };
                self.let_match(s, parts, *ownership, (scrutinee, arms), tail)
            }
            StmtKind::Assign { name, value } => self.assign(s, name, value),
            StmtKind::FieldAssign {
                target,
                fields,
                value,
            } => self.field_assign(s, target, fields, value),
            StmtKind::PlaceAssign { target, value } => {
                let target = self.expr(target, None);
                let value = self.expr(value, Some(&target.ty));
                HirStmtKind::PlaceAssign { target, value }
            }
            StmtKind::IndexAssign {
                array,
                fields,
                index,
                value,
            } => self.elem_store(s, array, fields, index, value),
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => HirStmtKind::If {
                cond: self.condition(cond),
                then_body: self.block(then_body, None),
                else_body: self.block(else_body, None),
            },
            StmtKind::Match { scrutinee, arms } => {
                let scrutinee = self.expr(scrutinee, None);
                let arms = self.arms(&scrutinee.ty, arms, None);
                HirStmtKind::Match { scrutinee, arms }
            }
            StmtKind::While {
                test_prefix,
                cond,
                invariants,
                decreases,
                body,
            } => {
                let saved = self.enter_contract();
                let outer = std::mem::replace(&mut self.in_loop_invariant, true);
                let invariants = invariants.iter().map(|i| self.condition(i)).collect();
                self.in_loop_invariant = outer;
                let decreases = decreases.as_ref().map(|d| self.expr(d, None));
                self.site = saved;
                let mark = self.locals.mark();
                let test_prefix = self.stmts(test_prefix, None);
                let cond = self.condition(cond);
                self.locals.release(mark);
                HirStmtKind::While {
                    test_prefix,
                    cond,
                    invariants,
                    decreases,
                    body: self.block(body, None),
                }
            }
            StmtKind::Break => HirStmtKind::Break,
            StmtKind::Continue => HirStmtKind::Continue,
            StmtKind::Return(value) => {
                let want = self.ret_ty.clone();
                HirStmtKind::Return(self.expr(value, Some(&want)))
            }
            StmtKind::Expr(value) => HirStmtKind::Expr(self.statement_expr(value, tail)),
            StmtKind::Transition { var, new_state } => HirStmtKind::Transition {
                var: var.clone(),
                root: self.place(var, s).0,
                new_state: new_state.clone(),
            },
            StmtKind::Consume { var } => HirStmtKind::Consume {
                var: var.clone(),
                root: self.place(var, s).0,
            },
        };
        self.check_statement(&kind, s.span);
        HirStmt { kind, span: s.span }
    }

    fn place(&mut self, name: &str, s: &Stmt) -> (HirVarRef, HirTy) {
        self.resolve_var(name).unwrap_or_else(|| {
            self.error("E_HIR_NAME", s.span, format!("undefined name `{}`", name));
            (HirVarRef::Unresolved, typeck::unknown(name))
        })
    }

    fn declared(&mut self, parts: &LetParts<'_>, s: &Stmt) -> Option<HirTy> {
        if *parts.declared != Type::Infer {
            return Some(self.ty(parts.declared, s.span));
        }
        if let Some(pred) = parts.refinement.filter(|e| e.has_range()) {
            self.error(
                "E_RANGE_TYPE",
                pred.span,
                "a range binding requires an explicit integer type".into(),
            );
        }
        None
    }

    fn let_stmt(
        &mut self,
        s: &Stmt,
        parts: LetParts<'_>,
        ownership: word_ast::ast::Ownership,
        value: &Expr,
    ) -> HirStmtKind {
        let declared = self.declared(&parts, s);
        let local = self.locals.reserve(parts.name, s.span);
        let value = match &value.kind {
            ExprKind::Closure(c) if self.planning.is_some() => {
                self.closure_value(c, None, Some(local)).0
            }
            _ => self.expr(value, declared.as_ref()),
        };
        let ownership = value.binding_ownership(ownership, |id| {
            self.env.sigs.get(&id)?.decl.map(|f| f.ret_ownership)
        });
        let ty = declared.unwrap_or_else(|| match ownership {
            word_ast::Ownership::View | word_ast::Ownership::Inout => value.ty.clone(),
            _ => typeck::local_type(&value),
        });
        self.locals.bind(local, ty.clone());
        let refinement = parts
            .refinement
            .map(|r| self.refined(r, Subject::Binding(local), &ty));
        HirStmtKind::Let {
            local,
            name: parts.name.to_string(),
            ownership,
            ty,
            refinement,
            value,
        }
    }

    fn let_match(
        &mut self,
        s: &Stmt,
        parts: LetParts<'_>,
        ownership: word_ast::ast::Ownership,
        (scrutinee, arms): (&Expr, &[MatchArm]),
        want: Option<&HirTy>,
    ) -> HirStmtKind {
        let declared = self.declared(&parts, s);
        let local = self.locals.reserve(parts.name, s.span);
        let scrutinee = self.expr(scrutinee, None);
        let mut arms = self.arms(&scrutinee.ty, arms, declared.as_ref().or(want));
        let ty = declared.unwrap_or_else(|| {
            let bodies: Vec<&[HirStmt]> = arms.iter().map(|a| a.body.as_slice()).collect();
            let diverging = bodies.iter().all(|b| tail_of(b).is_none_or(diverges));
            let found = branch_type(&bodies, diverging.then_some(&HirTy::I64));
            unify_tails(arms.iter_mut().map(|a| &mut a.body), &found);
            typeck::binding_type(&found)
        });
        self.locals.bind(local, ty.clone());
        let refinement = parts
            .refinement
            .map(|r| self.refined(r, Subject::Binding(local), &ty));
        HirStmtKind::LetMatch {
            local,
            name: parts.name.to_string(),
            ownership,
            ty,
            refinement,
            scrutinee,
            arms,
        }
    }

    fn assign(&mut self, s: &Stmt, name: &str, value: &Expr) -> HirStmtKind {
        let (target, ty) = self.place(name, s);
        HirStmtKind::Assign {
            name: name.to_string(),
            target,
            value: self.expr(value, Some(&ty)),
        }
    }

    fn field_assign(
        &mut self,
        s: &Stmt,
        target: &str,
        fields: &[String],
        value: &Expr,
    ) -> HirStmtKind {
        let (root, ty) = self.place(target, s);
        let ty = self.project_fields(s, ty, fields);
        HirStmtKind::FieldAssign {
            target: target.to_string(),
            root,
            fields: fields.to_vec(),
            value: self.expr(value, Some(&ty)),
            field_ty: ty,
        }
    }

    fn project_fields(&mut self, s: &Stmt, mut ty: HirTy, fields: &[String]) -> HirTy {
        for field in fields {
            self.check_model_access(&ty, field, s.span);
            ty = self.env.field_ty(&ty, field).unwrap_or_else(|| {
                if !typeck::is_unknown(&ty) {
                    self.error("E_HIR_FIELD", s.span, format!("unknown field `{}`", field));
                }
                typeck::unknown(field.as_str())
            });
        }
        ty
    }

    fn elem_store(
        &mut self,
        s: &Stmt,
        array: &str,
        fields: &[String],
        index: &Expr,
        value: &Expr,
    ) -> HirStmtKind {
        let (root, ty) = self.place(array, s);
        let elem_ty = typeck::element(&ty).cloned().unwrap_or_else(|| {
            if !typeck::is_unknown(&ty) {
                self.error(
                    "E_HIR_INDEX",
                    s.span,
                    format!("`{}` is not indexable", array),
                );
            }
            typeck::unknown(array)
        });
        let index = self.expr(index, None);
        let want = self.project_fields(s, elem_ty.clone(), fields);
        HirStmtKind::ElemStore {
            fields: fields.to_vec(),
            container: array.to_string(),
            root,
            index,
            value: self.expr(value, Some(&want)),
            elem_ty,
        }
    }

    pub(crate) fn arms(
        &mut self,
        scrutinee: &HirTy,
        arms: &[MatchArm],
        tail: Option<&HirTy>,
    ) -> Vec<HirMatchArm> {
        let mut out = Vec::with_capacity(arms.len());
        if let Some(first) = arms.first() {
            if arms.iter().any(|a| a.inout != first.inout) {
                self.error(
                    "E_HIR_PATTERN",
                    first
                        .pattern
                        .as_ref()
                        .map_or(word_ast::Span::new(0, 0), |p| p.span),
                    "inconsistent match ownership".into(),
                );
            }
        }
        for arm in arms {
            let pattern = arm.pattern.as_ref().map(|p| self.pattern(p, scrutinee));
            let mark = self.locals.mark();
            let binding = arm.binding.as_ref().map(|name| {
                let span = arm
                    .pattern
                    .as_ref()
                    .map(|p| p.span)
                    .or_else(|| arm.body.first().map(|s| s.span))
                    .unwrap_or(word_ast::ast::Span::new(0, 0));
                let ty = self.binding_ty(scrutinee, pattern.as_ref(), name, span);
                let id = self.locals.declare(name, ty.clone(), span);
                (name.clone(), id, ty)
            });
            let body = self.stmts(&arm.body, tail);
            self.locals.release(mark);
            out.push(HirMatchArm {
                inout: arm.inout,
                pattern,
                binding,
                body,
            });
        }
        out
    }

    fn binding_ty(
        &mut self,
        scrutinee: &HirTy,
        pattern: Option<&HirExpr>,
        name: &str,
        span: word_ast::ast::Span,
    ) -> HirTy {
        let found = pattern.and_then(|p| match &p.kind {
            HirExprKind::EnumVariant { variant, .. } => self
                .env
                .payload_ty(scrutinee, variant)
                .or_else(|| self.env.payload_ty(&p.ty, variant)),
            _ => None,
        });
        found.unwrap_or_else(|| {
            if !typeck::is_unknown(scrutinee) {
                let message = format!("no payload to bind to `{}`", name);
                self.error("E_HIR_PATTERN", span, message);
            }
            typeck::unknown(name)
        })
    }

    fn pattern(&mut self, p: &Expr, scrutinee: &HirTy) -> HirExpr {
        let ExprKind::EnumVariant {
            enum_name,
            variant,
            payload,
            ..
        } = &p.kind
        else {
            return self.expr(p, Some(scrutinee));
        };
        let named = self
            .env
            .defs
            .lookup(DefKind::Enum, self.crate_name, enum_name);
        let (def, ty) = match scrutinee {
            HirTy::Enum(id, _) if named.is_none_or(|n| n == *id) => (Some(*id), scrutinee.clone()),
            _ => (
                named,
                named.map_or_else(
                    || typeck::unknown(enum_name.as_str()),
                    |id| HirTy::Enum(id, Vec::new()),
                ),
            ),
        };
        if def.is_none() {
            let message = format!("unknown enum `{}` in pattern", enum_name);
            self.error("E_HIR_NAME", p.span, message);
        }
        let payload_ty = self.env.payload_ty(&ty, variant);
        let payload = payload.as_ref().map(|x| self.boxed(x, payload_ty.as_ref()));
        HirExpr {
            kind: HirExprKind::EnumVariant {
                def,
                enum_name: enum_name.clone(),
                variant: variant.clone(),
                payload,
            },
            ty,
            span: p.span,
        }
    }

    pub(crate) fn if_expr(
        &mut self,
        cond: &Expr,
        then_body: &[Stmt],
        else_body: &[Stmt],
        want: Option<&HirTy>,
    ) -> (HirExprKind, HirTy) {
        let cond = Box::new(self.condition(cond));
        let mut then_body = self.block(then_body, want);
        let mut else_body = self.block(else_body, want);
        self.check_value_tail(&then_body);
        self.check_value_tail(&else_body);
        let ty = branch_type(&[&then_body, &else_body], want);
        unify_tails([&mut then_body, &mut else_body].into_iter(), &ty);
        (
            HirExprKind::If {
                cond,
                then_body,
                else_body,
            },
            ty,
        )
    }

    pub(crate) fn match_expr(
        &mut self,
        scrutinee: &Expr,
        arms: &[MatchArm],
        want: Option<&HirTy>,
    ) -> (HirExprKind, HirTy) {
        let scrutinee = self.boxed(scrutinee, None);
        let mut arms = self.arms(&scrutinee.ty, arms, want);
        for arm in &arms {
            self.check_value_tail(&arm.body);
        }
        if self.site != super::proof::Site::Runtime {
            self.check_proof_patterns(&scrutinee, &arms);
            for arm in &arms {
                if let [HirStmt {
                    kind: HirStmtKind::Expr(value),
                    ..
                }] = arm.body.as_slice()
                {
                    self.require_type(value, &HirTy::Bool);
                } else {
                    self.error(
                        "E_PROOF_TYPE",
                        scrutinee.span,
                        "proof match arms require one boolean expression".into(),
                    );
                }
            }
            return (HirExprKind::Match { scrutinee, arms }, HirTy::Bool);
        }
        let bodies: Vec<&[HirStmt]> = arms.iter().map(|a| a.body.as_slice()).collect();
        let ty = branch_type(&bodies, want);
        unify_tails(arms.iter_mut().map(|a| &mut a.body), &ty);
        (HirExprKind::Match { scrutinee, arms }, ty)
    }

    pub(super) fn check_proof_patterns(&mut self, scrutinee: &HirExpr, arms: &[HirMatchArm]) {
        let decl = match &scrutinee.ty {
            HirTy::Enum(id, args) => self
                .env
                .enum_of(*id)
                .filter(|d| d.type_params.len() == args.len()),
            _ => None,
        };
        let Some(decl) = decl else {
            self.error(
                "E_PROOF_TYPE",
                scrutinee.span,
                "a proof match requires an enum".into(),
            );
            return;
        };
        let mut remaining: std::collections::HashSet<_> =
            decl.variants.iter().map(|v| v.name.as_str()).collect();
        for arm in arms {
            let valid = match arm.pattern.as_ref() {
                None if !remaining.is_empty() && arm.binding.is_none() => {
                    remaining.clear();
                    true
                }
                Some(HirExpr {
                    kind:
                        HirExprKind::EnumVariant {
                            def,
                            enum_name,
                            variant,
                            payload: None,
                        },
                    ty,
                    ..
                }) => {
                    *def == Some(decl.def)
                        && ty == &scrutinee.ty
                        && (enum_name.is_empty()
                            || self
                                .env
                                .defs
                                .lookup(DefKind::Enum, self.crate_name, enum_name)
                                == Some(decl.def))
                        && remaining.remove(variant.as_str())
                }
                _ => false,
            };
            if !valid || arm.inout {
                self.error(
                    "E_PROOF_TYPE",
                    scrutinee.span,
                    "invalid proof match pattern".into(),
                );
            }
        }
        if arms.is_empty() || !remaining.is_empty() {
            self.error(
                "E_PROOF_TYPE",
                scrutinee.span,
                "non-exhaustive proof match".into(),
            );
        }
    }
}
