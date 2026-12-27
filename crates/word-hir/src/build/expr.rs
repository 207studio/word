use word_ast::ast::{BinOp, Expr, ExprKind, Type, UnOp};

use crate::hir::{HirExpr, HirExprKind, HirVarRef};
use crate::ids::{DefId, DefKind};
use crate::intrinsics::{self, ResultRule};
use crate::ty::HirTy;
use crate::typeck::{self, Literal};

use super::call::Goal;
use super::Builder;

type Typed = (HirExprKind, HirTy);

struct Link<'a> {
    op: BinOp,
    rhs: &'a Expr,
    span: word_ast::ast::Span,
    want: Option<HirTy>,
}

fn is_contextual_variant(e: &Expr) -> bool {
    matches!(&e.kind, ExprKind::EnumVariant { enum_name, .. } if enum_name.is_empty())
}

impl Builder<'_, '_> {
    pub(crate) fn expr(&mut self, e: &Expr, want: Option<&HirTy>) -> HirExpr {
        let (kind, ty) = match &e.kind {
            ExprKind::Quantifier {
                forall,
                binder,
                lower,
                upper,
                inclusive,
                body,
            } => self.quantifier(e.span, *forall, binder, [lower, upper], *inclusive, body),
            ExprKind::Closure(c) if self.planning.is_some() => {
                return self.closure_value(c, None, None).0;
            }
            ExprKind::Closure(_) => (HirExprKind::Opaque, typeck::unknown("static closure")),
            ExprKind::Int(n) => (HirExprKind::Int(*n), typeck::int_literal(*n, want)),
            ExprKind::SpecInt(n) if typeck::wide_literal(n.0) => {
                (HirExprKind::SpecInt(*n), HirTy::U64)
            }
            ExprKind::SpecInt(_) | ExprKind::RefSubject(_) => {
                self.error(
                    "E_RANGE_SPEC",
                    e.span,
                    "range-only expression outside a range refinement".into(),
                );
                (HirExprKind::Opaque, typeck::unknown("range"))
            }
            ExprKind::Float(bits) => (HirExprKind::Float(*bits), typeck::float_literal(want)),
            ExprKind::Bool(b) => (HirExprKind::Bool(*b), HirTy::Bool),
            ExprKind::Str(s) => (HirExprKind::Str(s.clone()), typeck::bytes()),
            ExprKind::Unit => (HirExprKind::Unit, HirTy::Unit),
            ExprKind::Var(name) => self.var(name, e),
            ExprKind::BinOp(..) => return self.binop_chain(e, want),
            ExprKind::UnOp(op, inner) => self.unop(*op, inner, want),
            ExprKind::Cast(inner, to) => self.cast(inner, to, e),
            ExprKind::FieldAccess(base, field) => self.field_access(base, field, e),
            ExprKind::Index(base, index) => self.index(base, index, e),
            ExprKind::ArrayLit(elems) => self.array_lit(elems, want),
            ExprKind::ArrayRepeat(value, len) => self.array_repeat(value, *len, want),
            ExprKind::ArrayRepeatConst(value, name) => {
                self.array_repeat_const(value, name, want, e)
            }
            ExprKind::StructLit {
                name,
                fields,
                type_args,
            } => self.struct_lit(Goal::new(e, want, type_args), name, fields),
            ExprKind::EnumVariant {
                enum_name,
                variant,
                payload,
                type_args,
            } => self.enum_variant(
                Goal::new(e, want, type_args),
                enum_name,
                variant,
                payload.as_deref(),
            ),
            ExprKind::NewResource { name, state } => self.new_resource(name, state, e),
            ExprKind::Call {
                callee,
                args,
                type_args,
            } => self.call(Goal::new(e, want, type_args), callee, args),
            ExprKind::MethodCall {
                receiver,
                method,
                args,
                type_args,
            } => self.method_call(Goal::new(e, want, type_args), receiver, method, args),
            ExprKind::Try(inner) => self.try_expr(inner, e),
            ExprKind::IfExpr {
                cond,
                then_body,
                else_body,
            } => self.if_expr(cond, then_body, else_body, want),
            ExprKind::MatchExpr { scrutinee, arms } => self.match_expr(scrutinee, arms, want),
        };
        let expr = HirExpr {
            kind,
            ty,
            span: e.span,
        };
        self.check_position(&expr, false);
        expr
    }

    fn quantifier(
        &mut self,
        span: word_ast::Span,
        forall: bool,
        binder: &str,
        [lower, upper]: [&Expr; 2],
        inclusive: bool,
        body: &Expr,
    ) -> Typed {
        if self.site == super::proof::Site::Runtime {
            self.error(
                "E_PROOF_ESCAPE",
                span,
                "quantifiers require a specification position".into(),
            );
        }
        let saved = self.enter_proof();
        let lower = self.boxed(lower, Some(&HirTy::I64));
        let upper = self.boxed(upper, Some(&HirTy::I64));
        self.require_type(&lower, &HirTy::I64);
        self.require_type(&upper, &HirTy::I64);
        let mark = self.locals.mark();
        let local = self.locals.declare(binder, HirTy::I64, span);
        self.ghosts.insert(local);
        let subject = (binder == "v").then(|| self.subject.take());
        let body = self.boxed(body, Some(&HirTy::Bool));
        if let Some(saved) = subject {
            self.subject = saved;
        }
        self.require_type(&body, &HirTy::Bool);
        self.site = saved;
        self.locals.release(mark);
        (
            HirExprKind::Quantifier {
                forall,
                binder: binder.to_owned(),
                local,
                lower,
                upper,
                inclusive,
                body,
            },
            HirTy::Bool,
        )
    }

    pub(crate) fn boxed(&mut self, e: &Expr, want: Option<&HirTy>) -> Box<HirExpr> {
        Box::new(self.expr(e, want))
    }

    pub(crate) fn condition(&mut self, e: &Expr) -> HirExpr {
        let value = self.expr(e, Some(&HirTy::Bool));
        if self.site != super::proof::Site::Runtime {
            self.require_type(&value, &HirTy::Bool);
        }
        value
    }

    fn var(&mut self, name: &str, e: &Expr) -> Typed {
        let (res, ty) = self.resolve_var(name).unwrap_or_else(|| {
            if self.site == super::proof::Site::Runtime {
                self.error("E_HIR_NAME", e.span, format!("undefined name `{}`", name));
            }
            (HirVarRef::Unresolved, typeck::unknown(name))
        });
        (
            HirExprKind::Var {
                name: name.to_string(),
                res,
            },
            ty,
        )
    }

    pub(crate) fn resolve_var(&self, name: &str) -> Option<(HirVarRef, HirTy)> {
        if let Some(subject) = self.subject.as_ref().filter(|_| name == "v") {
            if subject.overrides || self.locals.lookup(name).is_none() {
                return Some((subject.res, subject.ty.clone()));
            }
        }
        if let Some(local) = self.locals.lookup(name) {
            return Some((HirVarRef::Local(local.id), local.ty.clone()));
        }
        if name == "ret" && self.ret_visible {
            return Some((HirVarRef::Ret, self.ret_ty.clone()));
        }
        let defs = &self.env.defs;
        if let Some(id) = defs.lookup(DefKind::Const, self.crate_name, name) {
            return Some((HirVarRef::Const(id), self.const_ty(id)));
        }
        let id = defs.lookup_fn(self.crate_name, name)?;
        Some((HirVarRef::Const(id), HirTy::I64))
    }

    fn const_ty(&self, id: DefId) -> HirTy {
        self.env.const_types.get(&id).cloned().unwrap_or(HirTy::I64)
    }

    fn binop_chain(&mut self, root: &Expr, want: Option<&HirTy>) -> HirExpr {
        let mut links = Vec::new();
        let mut cur = root;
        let mut down = want.cloned();
        while let ExprKind::BinOp(op, l, r) = &cur.kind {
            links.push(Link {
                op: *op,
                rhs: r,
                span: cur.span,
                want: down.clone(),
            });
            down = match op {
                BinOp::And | BinOp::Or => Some(HirTy::Bool),
                _ if typeck::is_boolean(*op) => None,
                _ => down,
            };
            cur = l;
        }
        let (mut acc, mut first_rhs) = self.first_operand(cur, links.last(), down.as_ref());
        let mut literal = typeck::literal_of(&acc);
        while let Some(link) = links.pop() {
            let mut rhs = match first_rhs.take() {
                Some(rhs) => rhs,
                None => {
                    let hint = match operand_hint(&link, &acc, literal) {
                        Some(_) if self.computes_in_word(link.rhs) => link.want.clone(),
                        hint => hint,
                    };
                    self.expr(link.rhs, hint.as_ref())
                }
            };
            let right = typeck::literal_of(&rhs);
            let ty = typeck::binop_type(link.op, &mut acc, literal, &mut rhs, link.want.as_ref());
            literal = Literal {
                numeric: typeck::is_arithmetic(link.op) && literal.numeric && right.numeric,
                float: literal.float || right.float,
            };
            self.check_operands(link.op, &acc, &rhs, link.span);
            acc = HirExpr {
                kind: HirExprKind::BinOp(link.op, Box::new(acc), Box::new(rhs)),
                ty,
                span: link.span,
            };
        }
        acc
    }

    pub(crate) fn computes_in_word(&self, e: &Expr) -> bool {
        match &e.kind {
            ExprKind::UnOp(UnOp::Neg, x) => self.computes_in_word(x),
            ExprKind::BinOp(BinOp::Shl | BinOp::Shr, l, r) => {
                self.computes_in_word(l) || typeck::needs_context(l) && !typeck::needs_context(r)
            }
            ExprKind::BinOp(op, l, r) => {
                typeck::is_arithmetic(*op) && (self.computes_in_word(l) || self.computes_in_word(r))
            }
            ExprKind::Call { callee, args, .. } => {
                self.env.defs.lookup_fn(self.crate_name, callee).is_none()
                    && intrinsics::lookup(callee).is_some_and(|i| i.result == ResultRule::Numeric)
                    && (args.iter().all(typeck::needs_context)
                        || args.iter().any(|a| self.computes_in_word(a)))
            }
            _ => false,
        }
    }

    fn first_operand(
        &mut self,
        leaf: &Expr,
        link: Option<&Link<'_>>,
        want: Option<&HirTy>,
    ) -> (HirExpr, Option<HirExpr>) {
        match link {
            Some(link)
                if self.site != super::proof::Site::Runtime
                    && matches!(link.op, BinOp::Eq | BinOp::Ne)
                    && super::collections::open_empty(leaf) =>
            {
                let rhs = self.expr(link.rhs, None);
                (self.expr(leaf, Some(&rhs.ty)), Some(rhs))
            }
            Some(link) if is_contextual_variant(leaf) && !is_contextual_variant(link.rhs) => {
                let rhs = self.expr(link.rhs, None);
                (self.expr(leaf, Some(&rhs.ty)), Some(rhs))
            }
            _ => (self.expr(leaf, want), None),
        }
    }

    fn unop(&mut self, op: UnOp, inner: &Expr, want: Option<&HirTy>) -> Typed {
        match op {
            UnOp::Neg => {
                let x = self.boxed(inner, want);
                let ty = typeck::widen(x.ty.clone());
                (HirExprKind::UnOp(op, x), ty)
            }
            UnOp::Not => {
                let x = self.boxed(inner, Some(&HirTy::Bool));
                (HirExprKind::UnOp(op, x), HirTy::Bool)
            }
        }
    }

    fn cast(&mut self, inner: &Expr, to: &Type, e: &Expr) -> Typed {
        let target = self.ty(to, e.span);
        let value = self.boxed(inner, Some(&target));
        (HirExprKind::Cast(value, target.clone()), target)
    }

    fn field_access(&mut self, base: &Expr, field: &str, e: &Expr) -> Typed {
        let value = self.boxed(base, None);
        self.check_model_access(&value.ty, field, e.span);
        let ty = self
            .env
            .field_ty(&value.ty, field)
            .or_else(|| {
                let mut fields = self.instances.iter().map(|subst| {
                    self.env
                        .field_ty(&typeck::substitute(&value.ty, subst), field)
                });
                let first = fields.next()??;
                fields
                    .all(|ty| ty.as_ref() == Some(&first))
                    .then_some(first)
            })
            .unwrap_or_else(|| {
                if !typeck::is_unknown(&value.ty) {
                    self.error("E_HIR_FIELD", e.span, format!("unknown field `{}`", field));
                }
                typeck::unknown(field)
            });
        (HirExprKind::FieldAccess(value, field.to_string()), ty)
    }

    fn index(&mut self, base: &Expr, index: &Expr, e: &Expr) -> Typed {
        let container = self.boxed(base, None);
        let index = self.boxed(index, None);
        let ty = typeck::element(&container.ty).cloned().unwrap_or_else(|| {
            if !typeck::is_unknown(&container.ty) {
                self.error("E_HIR_INDEX", e.span, "value is not indexable".to_string());
            }
            typeck::unknown("index")
        });
        (HirExprKind::ElemLoad { container, index }, ty)
    }

    fn array_lit(&mut self, elems: &[Expr], want: Option<&HirTy>) -> Typed {
        let elem_want = want.and_then(typeck::element);
        let mut values: Vec<HirExpr> = elems.iter().map(|x| self.expr(x, elem_want)).collect();
        if values.is_empty() {
            let ty = match want {
                Some(t @ (HirTy::Slice(_) | HirTy::Array(_, 0))) => t.clone(),
                _ => HirTy::Array(Box::new(elem_want.cloned().unwrap_or(HirTy::I64)), 0),
            };
            return (HirExprKind::ArrayLit(values), ty);
        }
        let expected = elem_want
            .filter(|w| values.iter().all(|v| typeck::flows_into(v, w)))
            .cloned();
        let elem = expected
            .or_else(|| typeck::join_elements(&values))
            .unwrap_or_else(|| typeck::unknown("array element"));
        for v in &mut values {
            if typeck::is_untyped_literal(v) && typeck::flows_into(v, &elem) {
                typeck::adapt(v, &elem);
            }
        }
        let len = values.len();
        (
            HirExprKind::ArrayLit(values),
            HirTy::Array(Box::new(elem), len),
        )
    }

    fn repeated(&mut self, value: &Expr, want: Option<&HirTy>) -> (Box<HirExpr>, HirTy) {
        let elem_want = want.and_then(typeck::element);
        let value = self.boxed(value, elem_want);
        let elem = elem_want
            .filter(|w| typeck::flows_into(&value, w))
            .cloned()
            .unwrap_or_else(|| value.ty.clone());
        (value, elem)
    }

    fn array_repeat(&mut self, value: &Expr, len: usize, want: Option<&HirTy>) -> Typed {
        let (value, elem) = self.repeated(value, want);
        (
            HirExprKind::ArrayRepeat(value, len),
            HirTy::Array(Box::new(elem), len),
        )
    }

    fn array_repeat_const(
        &mut self,
        value: &Expr,
        name: &str,
        want: Option<&HirTy>,
        e: &Expr,
    ) -> Typed {
        let (value, elem) = self.repeated(value, want);
        let len = self.env.consts.get_usize(self.crate_name, name);
        let ty = match len {
            Some(n) => HirTy::Array(Box::new(elem), n),
            None => {
                let message = format!("unresolved array length constant `{}`", name);
                self.error("E_HIR_CONST", e.span, message);
                typeck::unknown(name)
            }
        };
        (
            HirExprKind::ArrayRepeatConst {
                value,
                len: len.unwrap_or(0),
                const_name: name.to_string(),
            },
            ty,
        )
    }

    fn new_resource(&mut self, name: &str, state: &str, e: &Expr) -> Typed {
        let def = self
            .env
            .defs
            .lookup(DefKind::Resource, self.crate_name, name);
        if def.is_none() {
            self.error("E_HIR_NAME", e.span, format!("unknown resource `{}`", name));
        }
        (
            HirExprKind::NewResource {
                def,
                name: name.to_string(),
                state: state.to_string(),
            },
            self.env.resource_named(self.crate_name, name, state),
        )
    }

    fn try_expr(&mut self, inner: &Expr, e: &Expr) -> Typed {
        let value = self.boxed(inner, None);
        let ty = match self.plan_try(&value.ty, e.span) {
            Ok(plan) => {
                let ty = plan.payload_ty.clone();
                self.try_plans.push(plan);
                ty
            }
            Err(message) => {
                self.error("E_HIR_TRY", e.span, message.into());
                typeck::unknown("?")
            }
        };
        (HirExprKind::Try(value), ty)
    }
}

fn operand_hint(link: &Link<'_>, acc: &HirExpr, literal: Literal) -> Option<HirTy> {
    match link.op {
        BinOp::And | BinOp::Or => Some(HirTy::Bool),
        BinOp::Shl | BinOp::Shr => None,
        _ if !literal.numeric => Some(acc.ty.clone()),
        op if typeck::is_boolean(op) => None,
        _ => link.want.clone(),
    }
}
