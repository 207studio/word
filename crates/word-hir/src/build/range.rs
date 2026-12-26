use word_ast::{BinOp, Expr, ExprKind, RangeSpec, Span};

use super::{Builder, Env, Owner, PredicateSubject};
use crate::hir::{HirError, HirExpr, HirExprKind, HirVarRef, Subject};
use crate::refinement::conjuncts;
use crate::{canonical_key, typeck, ConstVal, DefKind, HirTy};

fn binary(op: BinOp, left: HirExpr, right: HirExpr, span: Span) -> HirExpr {
    HirExpr {
        kind: HirExprKind::BinOp(op, Box::new(left), Box::new(right)),
        ty: HirTy::Bool,
        span,
    }
}

fn fixed(ty: &HirTy) -> bool {
    typeck::is_integer(ty) && *ty != HirTy::Usize
}

impl Env<'_> {
    pub(super) fn lower_alias_ranges(&self, errors: &mut Vec<HirError>) {
        for (alias, def) in self
            .program
            .type_aliases
            .iter()
            .zip(self.defs.ids_of_kind(DefKind::TypeAlias))
        {
            let Some(pred) = &alias.refinement else {
                continue;
            };
            let mut b = Builder::new(
                self,
                Owner {
                    def,
                    crate_name: &alias.crate_name,
                    function: &alias.name,
                    type_params: &[],
                    bounds: &[],
                },
            );
            self.refinements
                .borrow_mut()
                .record(def, Subject::AliasParam, alias.span, pred);
            for (expr, _) in conjuncts(pred) {
                if let Some(spec) = expr.range_spec() {
                    let ty = b.ty(&alias.base, alias.span);
                    b.range(spec, Subject::AliasParam, &ty, expr.span);
                }
            }
            errors.append(&mut b.errors);
        }
    }
}

impl Builder<'_, '_> {
    pub(super) fn refined(&mut self, pred: &Expr, subject: Subject, ty: &HirTy) -> HirExpr {
        self.env.refinements.borrow_mut().record(
            self.def,
            subject,
            self.env.defs.get(self.def).span,
            pred,
        );
        let res = match subject {
            Subject::Param(id) | Subject::Binding(id) => HirVarRef::Local(id),
            Subject::Return(_) => HirVarRef::Ret,
            Subject::AliasParam => HirVarRef::Unresolved,
        };
        let site = self.enter_contract();
        let previous = self.subject.replace(PredicateSubject {
            res,
            ty: ty.clone(),
            overrides: res != HirVarRef::Ret || pred.has_range(),
        });
        let mut terms = conjuncts(pred).map(|(expr, span)| {
            let term = match expr.range_spec() {
                Some(spec) => self.range(spec, subject, ty, expr.span),
                None => self.condition(expr),
            };
            (term, span)
        });
        let (first, _) = terms.next().expect("nonempty refinement");
        let out = terms.fold(first, |left, (right, span)| {
            binary(BinOp::And, left, right, span)
        });
        self.subject = previous;
        self.site = site;
        out
    }

    fn range(
        &mut self,
        spec: RangeSpec<&Expr>,
        subject: Subject,
        ty: &HirTy,
        span: Span,
    ) -> HirExpr {
        let closed =
            spec.subject == word_ast::Subject::AliasParam || subject == Subject::AliasParam;
        let (lo, lower) = self.bound(spec.lower, subject, ty, closed);
        let (hi, upper) = self.bound(spec.upper, subject, ty, closed);
        if subject != Subject::AliasParam {
            self.env
                .refinements
                .borrow_mut()
                .bind(self.def, subject, spec.origin, [&lo, &hi]);
        }
        if !fixed(ty) {
            self.error(
                "E_RANGE_TYPE",
                span,
                "range refinements require a fixed-width integer".into(),
            );
        } else if let Some((min, max)) = ty.to_ast(&self.env.defs).int_bounds() {
            for (bound, value) in [(&lo, lower), (&hi, upper)] {
                if value.is_some_and(|v| !(min..=max).contains(&v)) {
                    self.error(
                        "E_RANGE_BOUND",
                        bound.span,
                        format!("range bound is outside {min}..={max}"),
                    );
                }
            }
            let start = lower.unwrap_or(min);
            if upper.is_some_and(|end| start > end || (start == end && !spec.upper_closed)) {
                self.error("E_RANGE_EMPTY", span, "empty integer range".into());
            }
        }
        let value = HirExpr {
            kind: HirExprKind::RefSubject(subject),
            ty: ty.clone(),
            span,
        };
        binary(
            BinOp::And,
            binary(BinOp::Le, lo, value.clone(), span),
            binary(
                if spec.upper_closed {
                    BinOp::Le
                } else {
                    BinOp::Lt
                },
                value,
                hi,
                span,
            ),
            span,
        )
    }

    fn bound(
        &mut self,
        expr: &Expr,
        subject: Subject,
        ty: &HirTy,
        closed: bool,
    ) -> (HirExpr, Option<i128>) {
        let literal = |kind, value| {
            (
                HirExpr {
                    kind,
                    ty: ty.clone(),
                    span: expr.span,
                },
                Some(value),
            )
        };
        match &expr.kind {
            ExprKind::Int(n) => return literal(HirExprKind::Int(*n), i128::from(*n)),
            ExprKind::SpecInt(n) => return literal(HirExprKind::SpecInt(*n), n.0),
            _ => {}
        }
        if let Some(path) = self
            .bound_path(expr, subject, closed, true)
            .filter(|e| fixed(&e.ty))
        {
            if let HirExprKind::Var {
                res: HirVarRef::Const(id),
                ..
            } = &path.kind
            {
                let entry = self.env.defs.get(*id);
                let key = canonical_key(&entry.crate_name, &entry.name);
                if let Some(&ConstVal::Int(n)) = self.env.consts.values.get(&key) {
                    return (path, Some(n));
                }
            } else {
                return (path, None);
            }
        }
        self.error(
            "E_RANGE_BOUND",
            expr.span,
            "expected an earlier integer, integer constant, Slice.len or public integer model"
                .into(),
        );
        (
            HirExpr {
                kind: HirExprKind::Opaque,
                ty: typeck::unknown("range bound"),
                span: expr.span,
            },
            None,
        )
    }

    fn bound_const(&self, name: &str) -> Option<(HirExprKind, HirTy)> {
        let id = self
            .env
            .defs
            .lookup(DefKind::Const, self.crate_name, name)?;
        let entry = self.env.defs.get(id);
        if entry.crate_name != self.crate_name && !entry.vis.is_pub() {
            return None;
        }
        Some((
            HirExprKind::Var {
                name: name.into(),
                res: HirVarRef::Const(id),
            },
            self.env.const_types.get(&id)?.clone(),
        ))
    }

    fn bound_path(
        &self,
        expr: &Expr,
        subject: Subject,
        closed: bool,
        last: bool,
    ) -> Option<HirExpr> {
        let (kind, ty) = match &expr.kind {
            ExprKind::EnumVariant {
                enum_name,
                variant,
                payload: None,
                type_args,
            } if last && type_args.is_empty() => {
                self.bound_const(&format!("{enum_name}::{variant}"))?
            }
            ExprKind::Var(name) => {
                let local = if closed {
                    None
                } else {
                    match subject {
                        Subject::Binding(id) => self.locals.lookup_before(name, id),
                        Subject::Param(id) => {
                            let local = self.locals.lookup(name);
                            if local.is_some_and(|l| l.id >= id) {
                                return None;
                            }
                            local
                        }
                        _ => self.locals.lookup(name),
                    }
                };
                if let Some(local) = local {
                    (
                        HirExprKind::Var {
                            name: name.clone(),
                            res: HirVarRef::Local(local.id),
                        },
                        local.ty.clone(),
                    )
                } else if last {
                    self.bound_const(name)?
                } else {
                    return None;
                }
            }
            ExprKind::FieldAccess(base, field) if !closed => {
                let value = self.bound_path(base, subject, false, false)?;
                match &value.ty {
                    HirTy::Slice(_) if last && field == "len" => {}
                    HirTy::Struct(id, _) => {
                        let decl = self.env.struct_of(*id)?;
                        let entry = self.env.defs.get(*id);
                        if entry.crate_name != self.crate_name && !entry.vis.is_pub() {
                            return None;
                        }
                        if !decl.models.iter().any(|model| model.name == *field)
                            && (last
                                || self.env.program.structs.iter().any(|s| {
                                    s.is_opaque
                                        && s.crate_name == decl.crate_name
                                        && s.name == decl.name
                                }))
                        {
                            return None;
                        }
                    }
                    _ => return None,
                }
                let ty = self.env.field_ty(&value.ty, field)?;
                (HirExprKind::FieldAccess(Box::new(value), field.clone()), ty)
            }
            _ => return None,
        };
        Some(HirExpr {
            kind,
            ty,
            span: expr.span,
        })
    }
}
