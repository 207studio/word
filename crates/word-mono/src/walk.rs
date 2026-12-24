use std::collections::HashMap;

use word_ast::ast::{BinOp, Expr, ExprKind, MatchArm, Span, Stmt, StmtKind, Type, UnOp};

use crate::infer::Goal;
use crate::mono::{FnRef, Mono, TypeDecl};
use crate::subst::{mentions_params, zip_subst, Subst};

pub(crate) struct Typed {
    pub expr: Expr,
    pub ty: Option<Type>,
    pub weak: bool,
}

struct Walked {
    kind: ExprKind,
    ty: Option<Type>,
    weak: bool,
}

fn strong(kind: ExprKind, ty: Option<Type>) -> Walked {
    Walked {
        kind,
        ty,
        weak: false,
    }
}

fn bytes() -> Type {
    Type::Slice(Box::new(Type::U8))
}

fn element(ty: Option<&Type>) -> Option<Type> {
    match ty {
        Some(Type::Array(e, _) | Type::NamedArray(e, _) | Type::Slice(e)) => Some((**e).clone()),
        _ => None,
    }
}

fn legacy_let(ty: Option<Type>) -> Option<Type> {
    ty.map(|t| if t == Type::U8 { Type::I64 } else { t })
}

fn contains_non_default_numeric(ty: &Type) -> bool {
    match ty {
        Type::U8
        | Type::I8
        | Type::I16
        | Type::I32
        | Type::U16
        | Type::U32
        | Type::U64
        | Type::Usize
        | Type::F32 => true,
        Type::Array(e, _) | Type::Slice(e) => contains_non_default_numeric(e),
        _ => false,
    }
}

fn is_concrete_emittable(ty: &Type) -> bool {
    match ty {
        Type::Infer | Type::TypeParam(_) | Type::NamedArray(..) => false,
        Type::Array(e, _) | Type::Slice(e) => is_concrete_emittable(e),
        Type::Generic { args, .. } => args.iter().all(is_concrete_emittable),
        _ => true,
    }
}

fn arithmetic(l: &Typed, r: &Typed) -> Option<Type> {
    let (Some(a), Some(b)) = (&l.ty, &r.ty) else {
        return l.ty.clone().or_else(|| r.ty.clone());
    };
    let picked = if l.weak && r.weak {
        if b.is_float() {
            b
        } else {
            a
        }
    } else if l.weak {
        b
    } else if r.weak {
        a
    } else if a.can_widen_to(b) {
        b
    } else {
        a
    };
    let small = |t: &Typed| t.weak || t.ty == Some(Type::U8);
    if *picked == Type::U8 && small(l) && small(r) {
        Some(Type::I64)
    } else {
        Some(picked.clone())
    }
}

impl Mono<'_> {
    pub(crate) fn declare(&mut self, name: &str, ty: Option<Type>) {
        if let Some(scope) = self.scopes.last_mut() {
            scope.insert(name.to_string(), ty);
        }
    }

    fn lookup(&self, name: &str) -> Option<Type> {
        for scope in self.scopes.iter().rev() {
            if let Some(ty) = scope.get(name) {
                return ty.clone();
            }
        }
        self.consts.get(name).cloned()
    }

    pub(crate) fn rewrite(&mut self, e: &Expr, expected: Option<&Type>) -> Result<Expr, String> {
        Ok(self.expr(e, expected)?.expr)
    }

    pub(crate) fn contract(&mut self, e: &Expr) -> Result<Expr, String> {
        self.rewrite(e, Some(&Type::Bool))
    }

    pub(crate) fn expr(&mut self, e: &Expr, expected: Option<&Type>) -> Result<Typed, String> {
        self.span = e.span;
        let w = self.expr_kind(e, expected)?;
        Ok(Typed {
            expr: Expr {
                kind: w.kind,
                span: e.span,
            },
            ty: w.ty,
            weak: w.weak,
        })
    }

    fn boxed(&mut self, e: &Expr, expected: Option<&Type>) -> Result<(Box<Expr>, Typed), String> {
        let t = self.expr(e, expected)?;
        Ok((Box::new(t.expr.clone()), t))
    }

    fn expr_kind(&mut self, e: &Expr, expected: Option<&Type>) -> Result<Walked, String> {
        Ok(match &e.kind {
            ExprKind::Int(_) => Walked {
                kind: e.kind.clone(),
                ty: Some(
                    expected
                        .filter(|t| t.is_integer())
                        .cloned()
                        .unwrap_or(Type::I64),
                ),
                weak: true,
            },
            ExprKind::Float(_) => Walked {
                kind: e.kind.clone(),
                ty: Some(
                    expected
                        .filter(|t| t.is_float())
                        .cloned()
                        .unwrap_or(Type::F64),
                ),
                weak: true,
            },
            ExprKind::Bool(_) => strong(e.kind.clone(), Some(Type::Bool)),
            ExprKind::Str(_) => strong(e.kind.clone(), Some(bytes())),
            ExprKind::Unit => strong(ExprKind::Unit, Some(Type::Unit)),
            ExprKind::Var(name) => strong(ExprKind::Var(name.clone()), self.lookup(name)),
            ExprKind::BinOp(_, _, _) => self.binop_chain(e, expected)?,
            ExprKind::UnOp(UnOp::Not, inner) => {
                let (inner, _) = self.boxed(inner, Some(&Type::Bool))?;
                strong(ExprKind::UnOp(UnOp::Not, inner), Some(Type::Bool))
            }
            ExprKind::UnOp(UnOp::Neg, inner) => {
                let (inner, t) = self.boxed(inner, expected)?;
                Walked {
                    kind: ExprKind::UnOp(UnOp::Neg, inner),
                    ty: legacy_let(t.ty),
                    weak: t.weak,
                }
            }
            ExprKind::Cast(inner, ty) => {
                let (inner, _) = self.boxed(inner, None)?;
                let target = self.concrete_here(ty)?;
                strong(ExprKind::Cast(inner, target.clone()), Some(target))
            }
            ExprKind::ArrayLit(elems) => {
                let mut elem = element(expected);
                let has_explicit_elem = elem.is_some();
                let mut fallback: Option<Type> = None;
                let mut weak = true;
                let mut out = Vec::with_capacity(elems.len());
                let mut weak_indices = Vec::new();
                for (idx, x) in elems.iter().enumerate() {
                    let t = self.expr(x, elem.as_ref())?;
                    weak &= t.weak;
                    if t.weak {
                        weak_indices.push((idx, t.ty.clone()));
                    } else if elem.is_none() {
                        let keep_first_numeric = !has_explicit_elem
                            && fallback.as_ref().is_some_and(Type::is_numeric)
                            && t.ty.as_ref().is_some_and(Type::is_numeric);
                        if !keep_first_numeric {
                            elem = t.ty.clone();
                        }
                    }
                    fallback = fallback.or(t.ty);
                    out.push(t.expr);
                }
                if !weak {
                    if let Some(ref strong_elem) = elem {
                        for (idx, prev_ty) in weak_indices {
                            if prev_ty.as_ref() != Some(strong_elem) {
                                out[idx] = self.rewrite(&elems[idx], Some(strong_elem))?;
                            }
                        }
                    }
                }
                let len = out.len();
                let elem = elem.or(fallback);
                Walked {
                    kind: ExprKind::ArrayLit(out),
                    ty: elem.map(|t| Type::Array(Box::new(t), len)),
                    weak,
                }
            }
            ExprKind::ArrayRepeat(value, n) => {
                let (value, t) = self.boxed(value, element(expected).as_ref())?;
                Walked {
                    kind: ExprKind::ArrayRepeat(value, *n),
                    ty: t.ty.map(|t| Type::Array(Box::new(t), *n)),
                    weak: t.weak,
                }
            }
            ExprKind::ArrayRepeatConst(value, len) => {
                let (value, t) = self.boxed(value, element(expected).as_ref())?;
                let folded_ty = t.ty.map(|elem| {
                    if let Some(n) = self.const_table.get_usize(&self.crate_name, len) {
                        Type::Array(Box::new(elem), n)
                    } else {
                        Type::NamedArray(Box::new(elem), len.clone())
                    }
                });
                Walked {
                    kind: ExprKind::ArrayRepeatConst(value, len.clone()),
                    ty: folded_ty,
                    weak: t.weak,
                }
            }
            ExprKind::Index(base, index) => {
                let (base, b) = self.boxed(base, None)?;
                let (index, _) = self.boxed(index, Some(&Type::I64))?;
                strong(ExprKind::Index(base, index), element(b.ty.as_ref()))
            }
            ExprKind::FieldAccess(base, field) => {
                let (base, b) = self.boxed(base, None)?;
                self.span = e.span;
                let ty = match &b.ty {
                    Some(t) => self.field_type(t, field)?,
                    None => None,
                };
                strong(ExprKind::FieldAccess(base, field.clone()), ty)
            }
            ExprKind::StructLit {
                name,
                fields,
                type_args,
            } => self.struct_lit(name, fields, type_args, expected, e.span)?,
            ExprKind::EnumVariant {
                enum_name,
                variant,
                payload,
                type_args,
            } => self.variant(
                enum_name,
                variant,
                payload.as_deref(),
                type_args,
                expected,
                e.span,
            )?,
            ExprKind::Call {
                callee,
                args,
                type_args,
            } => self.call(callee, args, type_args, expected, e.span)?,
            ExprKind::NewResource { name, state } => strong(
                ExprKind::NewResource {
                    name: name.clone(),
                    state: state.clone(),
                },
                Some(Type::Resource {
                    name: name.clone(),
                    state: state.clone(),
                }),
            ),
            ExprKind::MethodCall { .. }
            | ExprKind::Try(_)
            | ExprKind::IfExpr { .. }
            | ExprKind::MatchExpr { .. } => {
                return Err(format!(
                    "line {}:{}: unresolved surface expression reached monomorphization",
                    e.span.line, e.span.col
                ));
            }
        })
    }

    fn binop_chain(&mut self, root: &Expr, expected: Option<&Type>) -> Result<Walked, String> {
        let ExprKind::BinOp(top_op, l, r) = &root.kind else {
            unreachable!()
        };
        let is_logic = |op: BinOp| matches!(op, BinOp::And | BinOp::Or);
        let is_shift = |op: BinOp| matches!(op, BinOp::Shl | BinOp::Shr);
        let is_arith = |op: BinOp| {
            matches!(
                op,
                BinOp::Add
                    | BinOp::Sub
                    | BinOp::Mul
                    | BinOp::Div
                    | BinOp::Mod
                    | BinOp::BitAnd
                    | BinOp::BitOr
                    | BinOp::BitXor
            )
        };
        if is_shift(*top_op) {
            let mut steps: Vec<(BinOp, &Expr, Span)> = Vec::new();
            let mut cur = root;
            while let ExprKind::BinOp(op, left, right) = &cur.kind {
                if !is_shift(*op) {
                    break;
                }
                steps.push((*op, right.as_ref(), cur.span));
                cur = left.as_ref();
            }
            let hint = expected.filter(|t| t.is_numeric());
            let mut acc = self.expr(cur, hint)?;
            for (op, rhs, span) in steps.into_iter().rev() {
                let b = self.expr(rhs, None)?;
                let ty = legacy_let(acc.ty.clone());
                let weak = acc.weak;
                acc = Typed {
                    expr: Expr {
                        kind: ExprKind::BinOp(op, Box::new(acc.expr), Box::new(b.expr)),
                        span,
                    },
                    ty,
                    weak,
                };
            }
            return Ok(Walked {
                kind: acc.expr.kind,
                ty: acc.ty,
                weak: acc.weak,
            });
        }
        if is_logic(*top_op) {
            let mut steps: Vec<(BinOp, &Expr, Span)> = Vec::new();
            let mut cur = root;
            while let ExprKind::BinOp(op, left, right) = &cur.kind {
                if !is_logic(*op) {
                    break;
                }
                steps.push((*op, right.as_ref(), cur.span));
                cur = left.as_ref();
            }
            if steps.len() == 1 {
                return self.binop(*top_op, l, r, expected);
            }
            let mut acc = self.expr(cur, Some(&Type::Bool))?;
            for (op, rhs, span) in steps.into_iter().rev() {
                let b = self.expr(rhs, Some(&Type::Bool))?;
                acc = Typed {
                    expr: Expr {
                        kind: ExprKind::BinOp(op, Box::new(acc.expr), Box::new(b.expr)),
                        span,
                    },
                    ty: Some(Type::Bool),
                    weak: false,
                };
            }
            return Ok(Walked {
                kind: acc.expr.kind,
                ty: acc.ty,
                weak: acc.weak,
            });
        }
        if is_arith(*top_op) {
            let mut steps: Vec<(BinOp, &Expr, Span)> = Vec::new();
            let mut cur = root;
            while let ExprKind::BinOp(op, left, right) = &cur.kind {
                if !is_arith(*op) {
                    break;
                }
                steps.push((*op, right.as_ref(), cur.span));
                cur = left.as_ref();
            }
            if steps.len() == 1 {
                return self.binop(*top_op, l, r, expected);
            }
            let mut hint = expected.filter(|t| t.is_numeric()).cloned();
            let ordered: Vec<(BinOp, &Expr, Span)> = steps.into_iter().rev().collect();
            let mut acc = match self.expr(cur, hint.as_ref()) {
                Ok(t) => t,
                Err(err) if hint.is_none() && err.contains("E_MONO_INFER") => {
                    let mut found = None;
                    for &(_, rhs, _) in &ordered {
                        if !self.needs_context(rhs) {
                            if let Ok(probe) = self.expr(rhs, None) {
                                if !probe.weak
                                    && probe.ty.as_ref().is_some_and(Type::is_numeric)
                                {
                                    found = probe.ty;
                                    break;
                                }
                            }
                        }
                    }
                    if let Some(nh) = found {
                        hint = Some(nh);
                        self.expr(cur, hint.as_ref())?
                    } else {
                        return Err(err);
                    }
                }
                Err(err) => return Err(err),
            };
            let mut upgraded = false;
            for (idx, &(op, rhs, span)) in ordered.iter().enumerate() {
                let next = if acc.weak {
                    hint.clone()
                } else {
                    acc.ty.clone().or_else(|| hint.clone())
                };
                let b = self.expr(rhs, next.as_ref())?;
                if acc.weak
                    && !b.weak
                    && !upgraded
                    && b.ty != acc.ty
                    && b.ty.as_ref().is_some_and(Type::is_numeric)
                {
                    let nh = b.ty.clone();
                    hint = nh.clone();
                    upgraded = true;
                    let mut re_acc = self.expr(cur, nh.as_ref())?;
                    for &(prev_op, prev_rhs, prev_span) in &ordered[..idx] {
                        let prev_b = self.expr(prev_rhs, nh.as_ref())?;
                        let ty = arithmetic(&re_acc, &prev_b);
                        let weak = re_acc.weak && prev_b.weak;
                        re_acc = Typed {
                            expr: Expr {
                                kind: ExprKind::BinOp(
                                    prev_op,
                                    Box::new(re_acc.expr),
                                    Box::new(prev_b.expr),
                                ),
                                span: prev_span,
                            },
                            ty,
                            weak,
                        };
                    }
                    acc = re_acc;
                }
                let ty = arithmetic(&acc, &b);
                let weak = acc.weak && b.weak;
                acc = Typed {
                    expr: Expr {
                        kind: ExprKind::BinOp(op, Box::new(acc.expr), Box::new(b.expr)),
                        span,
                    },
                    ty,
                    weak,
                };
            }
            return Ok(Walked {
                kind: acc.expr.kind,
                ty: acc.ty,
                weak: acc.weak,
            });
        }
        self.binop(*top_op, l, r, expected)
    }

    fn binop(
        &mut self,
        op: BinOp,
        l: &Expr,
        r: &Expr,
        expected: Option<&Type>,
    ) -> Result<Walked, String> {
        let logic = matches!(op, BinOp::And | BinOp::Or);
        let shift = matches!(op, BinOp::Shl | BinOp::Shr);
        let compare = matches!(
            op,
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
        );
        let hint = if logic {
            Some(Type::Bool)
        } else if compare {
            None
        } else {
            expected.filter(|t| t.is_numeric()).cloned()
        };
        if shift {
            let a = self.expr(l, hint.as_ref())?;
            let b = self.expr(r, None)?;
            return Ok(Walked {
                kind: ExprKind::BinOp(op, Box::new(a.expr), Box::new(b.expr)),
                ty: legacy_let(a.ty),
                weak: a.weak,
            });
        }
        let swap = self.needs_context(l) && !self.needs_context(r);
        let (first, second) = if swap { (r, l) } else { (l, r) };
        let mut a = self.expr(first, hint.as_ref())?;
        let next = if a.weak {
            hint.clone()
        } else {
            a.ty.clone().or(hint.clone())
        };
        let b = self.expr(second, next.as_ref())?;
        if a.weak && !b.weak {
            a = self.expr(first, b.ty.as_ref())?;
        }
        let (a, b) = if swap { (b, a) } else { (a, b) };
        let (ty, weak) = if logic || compare {
            (Some(Type::Bool), false)
        } else if matches!(op, BinOp::Shl | BinOp::Shr) {
            (legacy_let(a.ty.clone()), a.weak)
        } else {
            (arithmetic(&a, &b), a.weak && b.weak)
        };
        Ok(Walked {
            kind: ExprKind::BinOp(op, Box::new(a.expr), Box::new(b.expr)),
            ty,
            weak,
        })
    }

    fn decl_member(&mut self, index: usize, args: &[Type], member: &Type) -> Result<Type, String> {
        let subst = zip_subst(self.type_params(index), args);
        let crate_name = self.types.items[index].crate_name.clone();
        self.concretize(member, &subst, &crate_name)
    }

    fn resolve_nominal(&self, ty: &Type) -> Option<(usize, Vec<Type>)> {
        let (Type::Struct(name) | Type::Enum(name)) = ty else {
            return None;
        };
        if let Some(inst) = self.instances.get(name) {
            return Some((inst.template, inst.args.clone()));
        }
        let i = self.find_type(name, &self.crate_name)?;
        self.type_params(i).is_empty().then(|| (i, Vec::new()))
    }

    fn field_type(&mut self, ty: &Type, field: &str) -> Result<Option<Type>, String> {
        if matches!(ty, Type::Array(..) | Type::NamedArray(..) | Type::Slice(_)) {
            return Ok((field == "len").then_some(Type::I64));
        }
        let Some((i, args)) = self.resolve_nominal(ty) else {
            return Ok(None);
        };
        let TypeDecl::Struct(s) = self.types.items[i].decl else {
            return Ok(None);
        };
        match s.fields.iter().find(|(n, _)| n == field) {
            Some((_, t)) => self.decl_member(i, &args, t).map(Some),
            None => Ok(None),
        }
    }

    fn written_name(&self, i: usize, written: &str) -> String {
        let canonical = self.types.canonical(i);
        if canonical == self.types.items[i].name {
            written.to_string()
        } else {
            canonical
        }
    }

    fn template_pattern(&self, i: usize) -> Type {
        Type::Generic {
            name: self.types.canonical(i),
            args: self
                .type_params(i)
                .iter()
                .map(|p| Type::TypeParam(p.clone()))
                .collect(),
        }
    }

    fn reject_type_args(&self, what: &str, known: bool, type_args: &[Type]) -> Result<(), String> {
        if type_args.is_empty() {
            return Ok(());
        }
        let (code, msg) = if known {
            (
                "E_MONO_ARITY",
                format!(
                    "'{}' expects 0 type arguments, got {}",
                    what,
                    type_args.len()
                ),
            )
        } else {
            ("E_MONO_UNKNOWN", format!("unknown generic '{}'", what))
        };
        Err(Self::error(self.span, code, &msg))
    }

    fn struct_lit(
        &mut self,
        name: &str,
        fields: &[(String, Expr)],
        type_args: &[Type],
        expected: Option<&Type>,
        span: Span,
    ) -> Result<Walked, String> {
        let found =
            self.find_type(name, &self.crate_name)
                .and_then(|i| match self.types.items[i].decl {
                    TypeDecl::Struct(s) => Some((i, s)),
                    TypeDecl::Enum(_) => None,
                });
        let member = |f: &str| {
            found.and_then(|(_, s)| s.fields.iter().find(|(n, _)| n == f).map(|(_, t)| t))
        };
        if let Some((i, s)) = found.filter(|(_, s)| !s.type_params.is_empty()) {
            let mut args = Vec::with_capacity(fields.len());
            for (f, value) in fields {
                let Some(pattern) = member(f) else {
                    return Err(Self::error(
                        value.span,
                        "E_MONO_UNKNOWN",
                        &format!("struct '{}' has no field '{}'", name, f),
                    ));
                };
                args.push((pattern.clone(), value));
            }
            let goal = Goal {
                what: format!("struct '{}'", name),
                params: s.type_params.clone(),
                ret: self.template_pattern(i),
                crate_name: s.crate_name.clone(),
                args,
                explicit: type_args,
                span,
            };
            let solved = self.solve(&goal, expected)?;
            self.span = span;
            let instance = self.type_instance(i, solved.type_args)?;
            let fields = fields
                .iter()
                .map(|(f, _)| f.clone())
                .zip(solved.values)
                .collect();
            return Ok(strong(
                ExprKind::StructLit {
                    name: instance.clone(),
                    fields,
                    type_args: Vec::new(),
                },
                Some(Type::Struct(instance)),
            ));
        }
        self.reject_type_args(name, found.is_some(), type_args)?;
        let mut out = Vec::with_capacity(fields.len());
        for (f, value) in fields {
            let want = match (found, member(f)) {
                (Some((i, _)), Some(t)) => Some(self.decl_member(i, &[], t)?),
                _ => None,
            };
            out.push((f.clone(), self.rewrite(value, want.as_ref())?));
        }
        let name = found.map_or_else(|| name.to_string(), |(i, _)| self.written_name(i, name));
        Ok(strong(
            ExprKind::StructLit {
                name: name.clone(),
                fields: out,
                type_args: Vec::new(),
            },
            Some(Type::Struct(name)),
        ))
    }

    fn variant(
        &mut self,
        enum_name: &str,
        variant: &str,
        payload: Option<&Expr>,
        type_args: &[Type],
        expected: Option<&Type>,
        span: Span,
    ) -> Result<Walked, String> {
        let found = self.find_type(enum_name, &self.crate_name).and_then(|i| {
            match self.types.items[i].decl {
                TypeDecl::Enum(d) => Some((i, d)),
                TypeDecl::Struct(_) => None,
            }
        });
        let decl = found.and_then(|(_, d)| d.variants.iter().find(|v| v.name == variant));
        let build = |enum_name: String, payload: Option<Expr>| ExprKind::EnumVariant {
            enum_name,
            variant: variant.to_string(),
            payload: payload.map(Box::new),
            type_args: Vec::new(),
        };
        if let Some((i, d)) = found.filter(|(_, d)| !d.type_params.is_empty()) {
            let Some(v) = decl else {
                return Err(Self::error(
                    span,
                    "E_MONO_UNKNOWN",
                    &format!("enum '{}' has no variant '{}'", enum_name, variant),
                ));
            };
            let args = match (&v.payload, payload) {
                (Some(p), Some(value)) => vec![(p.clone(), value)],
                (None, None) => Vec::new(),
                _ => {
                    return Err(Self::error(
                        span,
                        "E_MONO_ARITY",
                        &format!("wrong payload count for '{}::{}'", enum_name, variant),
                    ))
                }
            };
            let goal = Goal {
                what: format!("variant '{}::{}'", enum_name, variant),
                params: d.type_params.clone(),
                ret: self.template_pattern(i),
                crate_name: d.crate_name.clone(),
                args,
                explicit: type_args,
                span,
            };
            let mut solved = self.solve(&goal, expected)?;
            self.span = span;
            let instance = self.type_instance(i, solved.type_args)?;
            return Ok(strong(
                build(instance.clone(), solved.values.pop()),
                Some(Type::Enum(instance)),
            ));
        }
        self.reject_type_args(enum_name, found.is_some(), type_args)?;
        let want = match (found, decl.and_then(|v| v.payload.as_ref())) {
            (Some((i, _)), Some(t)) => Some(self.decl_member(i, &[], t)?),
            _ => None,
        };
        let value = match payload {
            Some(p) => Some(self.rewrite(p, want.as_ref())?),
            None => None,
        };
        let name = found.map_or_else(
            || enum_name.to_string(),
            |(i, _)| self.written_name(i, enum_name),
        );
        let ty = found.map(|_| Type::Enum(name.clone()));
        Ok(strong(build(name, value), ty))
    }

    fn call(
        &mut self,
        callee: &str,
        args: &[Expr],
        type_args: &[Type],
        expected: Option<&Type>,
        span: Span,
    ) -> Result<Walked, String> {
        if let Some(rest) = callee.strip_prefix("__iface::") {
            if let Some((iface_name, method_name)) = rest.rsplit_once("::") {
                let Some(self_ty_raw) = type_args.first() else {
                    return Err(Self::error(
                        span,
                        "E_IFACE_NOT_IMPLEMENTED",
                        &format!("interface dispatch `{}` missing Self type argument", callee),
                    ));
                };
                self.span = span;
                let concrete_self = self.concrete_here(self_ty_raw)?;
                let mut concrete_iface_args = Vec::with_capacity(type_args.len().saturating_sub(1));
                for a in type_args.iter().skip(1) {
                    concrete_iface_args.push(self.concrete_here(a)?);
                }
                let ctx_crate = self.crate_name.clone();
                let (imp, imp_subst) = self
                    .find_iface_impl(iface_name, &concrete_iface_args, &concrete_self, &ctx_crate)
                    .ok_or_else(|| {
                        Self::error(
                            span,
                            "E_IFACE_NOT_IMPLEMENTED",
                            &format!(
                                "type `{}` does not implement interface `{}`",
                                concrete_self.display(),
                                iface_name
                            ),
                        )
                    })?;
                let impl_fn = imp
                    .method_fns
                    .iter()
                    .find(|(m, _)| m == method_name)
                    .map(|(_, fname)| fname.clone())
                    .ok_or_else(|| {
                        Self::error(
                            span,
                            "E_IFACE_MISSING_METHOD",
                            &format!(
                                "impl `{}` for `{}` is missing method `{}`",
                                iface_name,
                                concrete_self.display(),
                                method_name
                            ),
                        )
                    })?;
                let imp_bounds = imp.type_bounds.clone();
                let imp_crate = imp.crate_name.clone();
                let imp_tps = imp.type_params.clone();
                self.check_type_bounds_depth(&imp_bounds, &imp_subst, &imp_crate, span, 0)?;
                let mut explicit_targs = Vec::new();
                if !imp_tps.is_empty() {
                    if let Some(fi) = self.fns.find(&impl_fn, &imp_crate) {
                        if let FnRef::Fn(fdecl) = self.fns.items[fi].decl {
                            if fdecl.type_params == imp_tps {
                                for tp in &imp_tps {
                                    if let Some(ct) = imp_subst.get(tp) {
                                        explicit_targs.push(ct.clone());
                                    }
                                }
                            }
                        }
                    }
                }
                return self.call_with_lookup_crate(
                    &impl_fn,
                    Some(&imp_crate),
                    args,
                    &explicit_targs,
                    expected,
                    span,
                );
            }
        }
        self.call_with_lookup_crate(callee, None, args, type_args, expected, span)
    }

    fn call_with_lookup_crate(
        &mut self,
        callee: &str,
        lookup_crate: Option<&str>,
        args: &[Expr],
        type_args: &[Type],
        expected: Option<&Type>,
        span: Span,
    ) -> Result<Walked, String> {
        let build = |callee: String, args: Vec<Expr>| ExprKind::Call {
            callee,
            args,
            type_args: Vec::new(),
        };
        let found = self
            .fns
            .find(callee, lookup_crate.unwrap_or(&self.crate_name));
        if found.is_none() && callee.contains('.') {
            let type_args = self.intrinsic_type_args(callee, type_args)?;
            let (values, ty) = self.intrinsic(callee, args, type_args.first())?;
            let kind = ExprKind::Call {
                callee: callee.to_string(),
                args: values,
                type_args,
            };
            return Ok(strong(kind, ty));
        }
        let Some(i) = found else {
            self.reject_type_args(callee, false, type_args)?;
            let mut values = Vec::with_capacity(args.len());
            for a in args {
                values.push(self.rewrite(a, None)?);
            }
            return Ok(strong(build(callee.to_string(), values), None));
        };
        let (crate_name, params, ret, type_params) = match self.fns.items[i].decl {
            FnRef::Fn(f) => (
                &f.crate_name,
                &f.params,
                &f.ret_ty,
                f.type_params.as_slice(),
            ),
            FnRef::Extern(f) => (&f.crate_name, &f.params, &f.ret_ty, [].as_slice()),
        };
        if type_params.is_empty() {
            self.reject_type_args(callee, true, type_args)?;
            let mut values = Vec::with_capacity(args.len());
            for (j, a) in args.iter().enumerate() {
                let want = match params.get(j) {
                    Some(p) => Some(self.concretize(&p.ty, &Subst::new(), crate_name)?),
                    None => None,
                };
                values.push(self.rewrite(a, want.as_ref())?);
            }
            self.span = span;
            let ret = self.concretize(ret, &Subst::new(), crate_name)?;
            return Ok(strong(build(callee.to_string(), values), Some(ret)));
        }
        if args.len() != params.len() {
            return Err(Self::error(
                span,
                "E_MONO_ARITY",
                &format!(
                    "function '{}' expects {} argument(s), got {}",
                    callee,
                    params.len(),
                    args.len()
                ),
            ));
        }
        let goal = Goal {
            what: format!("function '{}'", callee),
            params: type_params.to_vec(),
            ret: ret.clone(),
            crate_name: crate_name.clone(),
            args: params.iter().map(|p| p.ty.clone()).zip(args).collect(),
            explicit: type_args,
            span,
        };
        let solved = self.solve(&goal, expected)?;
        self.span = span;
        let subst = zip_subst(type_params, &solved.type_args);
        let instance = self.fn_instance(i, solved.type_args)?;
        let weak = solved.flexible && mentions_params(ret);
        let ret = self.concretize(ret, &subst, crate_name)?;
        Ok(Walked {
            kind: build(instance, solved.values),
            ty: Some(ret),
            weak: weak && matches!(goal.ret, Type::TypeParam(_)),
        })
    }

    fn intrinsic_type_args(
        &mut self,
        callee: &str,
        type_args: &[Type],
    ) -> Result<Vec<Type>, String> {
        let generic = matches!(
            callee,
            "mem.size_of" | "mem.take" | "mem.copy" | "mem.put" | "mem.place" | "mem.slice"
        );
        if !generic {
            self.reject_type_args(callee, true, type_args)?;
            return Ok(Vec::new());
        }
        if type_args.len() != 1 {
            return self.fail(
                "E_MONO_ARITY",
                &format!(
                    "'{}' expects 1 type argument(s), got {}",
                    callee,
                    type_args.len()
                ),
            );
        }
        type_args.iter().map(|t| self.concrete_here(t)).collect()
    }

    fn spawn_argument(&mut self, target: &Expr) -> Result<Option<Type>, String> {
        let ExprKind::Var(name) = &target.kind else {
            return Ok(None);
        };
        let Some(i) = self.fns.find(name, &self.crate_name) else {
            return Ok(None);
        };
        let FnRef::Fn(f) = self.fns.items[i].decl else {
            return Ok(None);
        };
        if !f.type_params.is_empty() {
            return Err(Self::error(
                target.span,
                "E_MONO_INFER",
                &format!(
                    "cannot spawn generic function '{}': its type arguments cannot be inferred",
                    name
                ),
            ));
        }
        match f.params.first() {
            Some(p) => self
                .concretize(&p.ty, &Subst::new(), &f.crate_name)
                .map(Some),
            None => Ok(None),
        }
    }

    fn intrinsic(
        &mut self,
        callee: &str,
        args: &[Expr],
        type_arg: Option<&Type>,
    ) -> Result<(Vec<Expr>, Option<Type>), String> {
        let spawned = match args.first() {
            Some(target) if callee == "thread.spawn" => self.spawn_argument(target)?,
            _ => None,
        };
        let mut values = Vec::with_capacity(args.len());
        let mut first = None;
        for (j, a) in args.iter().enumerate() {
            let want = match (callee, j) {
                ("slice.store_u8" | "mem.store_u8", 2) => Some(Type::U8),
                ("slice.set", 2) => element(first.as_ref()),
                ("mem.put", 2) => type_arg.cloned(),
                ("thread.spawn", 1) => spawned.clone(),
                _ => None,
            };
            let t = self.expr(a, want.as_ref())?;
            if j == 0 {
                first = t.ty.clone();
            }
            values.push(t.expr);
        }
        let ty = match callee {
            "slice.from_buf" | "slice.from_str" | "os.argv" => Some(bytes()),
            "slice.from_array" => element(first.as_ref()).map(|e| Type::Slice(Box::new(e))),
            "slice.sub" | "slice.subslice" => first,
            "slice.get" => element(first.as_ref()),
            "slice.load_u8" | "mem.load_u8" => Some(Type::U8),
            "mem.take" | "mem.copy" | "mem.place" => type_arg.cloned(),
            "mem.slice" => type_arg.map(|t| Type::Slice(Box::new(t.clone()))),
            "os.env" => Some(bytes()),
            "thread.spawn" => Some(Type::Resource {
                name: "Thread".to_string(),
                state: "Running".to_string(),
            }),
            "fs.open" => Some(Type::Enum("FileResult".to_string())),
            "net.tcp_listen" => Some(Type::Enum("TcpListenerResult".to_string())),
            "net.tcp_accept" | "net.tcp_connect" => Some(Type::Enum("TcpStreamResult".to_string())),
            "slice.store_u8" | "slice.store_i64" | "slice.set" | "mem.store_u8"
            | "mem.store_i64" | "mem.store_u64" | "mem.free" | "mem.put" | "mem.move_bytes"
            | "rt.trap" | "atomic.store" | "os.exit" | "hw.out" | "hw.mmio_write64" => {
                Some(Type::Unit)
            }
            _ => Some(Type::I64),
        };
        Ok((values, ty))
    }

    fn is_bare_template(&self, ty: &Type) -> bool {
        matches!(ty, Type::Struct(n) | Type::Enum(n)
            if self.find_type(n, &self.crate_name)
                .is_some_and(|i| !self.type_params(i).is_empty()))
    }

    fn annotation(&mut self, ty: &Type) -> Result<Option<Type>, String> {
        if *ty == Type::Infer || self.is_bare_template(ty) {
            return Ok(None);
        }
        self.concrete_here(ty).map(Some)
    }

    fn let_types(
        &self,
        written: &Type,
        declared: Option<Type>,
        value: Option<Type>,
    ) -> Result<(Type, Option<Type>), String> {
        if let Some(t) = declared {
            return Ok((t.clone(), Some(t)));
        }
        if *written == Type::Infer {
            if self.subst.is_empty() {
                let var = legacy_let(value);
                let emitted = match &var {
                    Some(t) if is_concrete_emittable(t) && contains_non_default_numeric(t) => {
                        t.clone()
                    }
                    _ => Type::Infer,
                };
                return Ok((emitted, var));
            }
            let emitted = match &value {
                Some(t) if is_concrete_emittable(t) && contains_non_default_numeric(t) => t.clone(),
                _ => Type::Infer,
            };
            return Ok((emitted, value));
        }
        let want_name = match written {
            Type::Struct(n) | Type::Enum(n) => Some(n.as_str()),
            _ => None,
        };
        let want_tmpl = want_name.and_then(|n| self.find_type(n, &self.crate_name));
        match value {
            Some(t) => {
                if let Some(expected_i) = want_tmpl {
                    let got_tmpl = match &t {
                        Type::Struct(n) | Type::Enum(n) => {
                            self.instances.get(n).map(|inst| inst.template)
                        }
                        _ => None,
                    };
                    if got_tmpl != Some(expected_i) {
                        return Err(Self::error(
                            self.span,
                            "E_TYPE_MISMATCH",
                            &format!(
                                "expected instance of generic type '{}', found '{}'",
                                written.display(),
                                t.display()
                            ),
                        ));
                    }
                }
                Ok((t.clone(), Some(t)))
            }
            None => Err(Self::error(
                self.span,
                "E_MONO_INFER",
                &format!("cannot infer type arguments of '{}'", written.display()),
            )),
        }
    }

    pub(crate) fn block(
        &mut self,
        stmts: &[Stmt],
        tail: Option<&Type>,
    ) -> Result<Vec<Stmt>, String> {
        self.scopes.push(HashMap::new());
        let mut out = Vec::with_capacity(stmts.len());
        for (i, s) in stmts.iter().enumerate() {
            let tail = tail.filter(|_| i + 1 == stmts.len());
            out.push(self.stmt(s, tail)?);
        }
        self.scopes.pop();
        Ok(out)
    }

    fn stmt(&mut self, s: &Stmt, tail: Option<&Type>) -> Result<Stmt, String> {
        self.span = s.span;
        let kind = match &s.kind {
            StmtKind::Let {
                name,
                ownership,
                ty,
                refinement,
                value,
            } => {
                let declared = self.annotation(ty)?;
                let value = self.expr(value, declared.as_ref())?;
                self.span = s.span;
                let (ty, var) = self.let_types(ty, declared, value.ty)?;
                self.declare(name, var.clone());
                let refinement = match refinement {
                    Some(r) => {
                        self.scopes.push(HashMap::new());
                        self.declare("v", var);
                        let rewritten = self.contract(r);
                        self.scopes.pop();
                        Some(rewritten?)
                    }
                    None => None,
                };
                StmtKind::Let {
                    name: name.clone(),
                    ownership: *ownership,
                    ty,
                    refinement,
                    value: value.expr,
                }
            }
            StmtKind::LetMatch {
                name,
                ownership,
                ty,
                refinement,
                scrutinee,
                arms,
            } => {
                let declared = self.annotation(ty)?;
                let scrutinee = self.expr(scrutinee, None)?;
                let (arms, inferred) =
                    self.rewrite_let_match_arms(arms, scrutinee.ty.as_ref(), declared.as_ref())?;
                self.span = s.span;
                let (ty, var) = self.let_types(ty, declared, inferred)?;
                self.declare(name, var.clone());
                let refinement = match refinement {
                    Some(r) => {
                        self.scopes.push(HashMap::new());
                        self.declare("v", var);
                        let rewritten = self.contract(r);
                        self.scopes.pop();
                        Some(rewritten?)
                    }
                    None => None,
                };
                StmtKind::LetMatch {
                    name: name.clone(),
                    ownership: *ownership,
                    ty,
                    refinement,
                    scrutinee: scrutinee.expr,
                    arms,
                }
            }
            StmtKind::Assign { name, value } => {
                let want = self.lookup(name);
                StmtKind::Assign {
                    name: name.clone(),
                    value: self.rewrite(value, want.as_ref())?,
                }
            }
            StmtKind::FieldAssign {
                target,
                fields,
                value,
            } => {
                let mut want = self.lookup(target);
                for f in fields {
                    want = match &want {
                        Some(t) => self.field_type(t, f)?,
                        None => None,
                    };
                }
                StmtKind::FieldAssign {
                    target: target.clone(),
                    fields: fields.clone(),
                    value: self.rewrite(value, want.as_ref())?,
                }
            }
            StmtKind::IndexAssign {
                array,
                index,
                value,
            } => {
                let want = element(self.lookup(array).as_ref());
                StmtKind::IndexAssign {
                    array: array.clone(),
                    index: self.rewrite(index, Some(&Type::I64))?,
                    value: self.rewrite(value, want.as_ref())?,
                }
            }
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                let cond = self.contract(cond)?;
                let saved = self.scopes.clone();
                let then_body = self.block(then_body, None)?;
                let then_scopes = self.scopes.clone();
                let then_term = stmts_terminate(&then_body);
                self.scopes = saved.clone();
                let else_body = self.block(else_body, None)?;
                let else_scopes = self.scopes.clone();
                let else_term = stmts_terminate(&else_body);
                self.scopes = match (then_term, else_term) {
                    (false, true) => then_scopes,
                    (true, false) => else_scopes,
                    (false, false) => then_scopes,
                    (true, true) => saved,
                };
                StmtKind::If {
                    cond,
                    then_body,
                    else_body,
                }
            }
            StmtKind::Match { scrutinee, arms } => {
                let scrutinee = self.expr(scrutinee, None)?;
                StmtKind::Match {
                    arms: self.arms(arms, scrutinee.ty.as_ref(), None)?,
                    scrutinee: scrutinee.expr,
                }
            }
            StmtKind::While {
                cond,
                invariants,
                decreases,
                body,
            } => {
                let cond = self.contract(cond)?;
                let mut invs = Vec::with_capacity(invariants.len());
                for i in invariants {
                    invs.push(self.contract(i)?);
                }
                let decreases = match decreases {
                    Some(d) => Some(self.rewrite(d, None)?),
                    None => None,
                };
                let saved = self.scopes.clone();
                let body = self.block(body, None)?;
                self.scopes = saved;
                StmtKind::While {
                    cond,
                    invariants: invs,
                    decreases,
                    body,
                }
            }
            StmtKind::Return(value) => {
                let want = self.ret_ty.clone();
                StmtKind::Return(self.rewrite(value, Some(&want))?)
            }
            StmtKind::Expr(value) => StmtKind::Expr(self.rewrite(value, tail)?),
            StmtKind::Transition { var, new_state } => {
                self.transition(var, new_state);
                s.kind.clone()
            }
            StmtKind::Break | StmtKind::Consume { .. } => s.kind.clone(),
        };
        Ok(Stmt { kind, span: s.span })
    }

    fn transition(&mut self, var: &str, new_state: &str) {
        if let Some(Some(Type::Resource { state, .. })) =
            self.scopes.iter_mut().rev().find_map(|s| s.get_mut(var))
        {
            *state = new_state.to_string();
        }
    }

    fn arms(
        &mut self,
        arms: &[MatchArm],
        scrutinee: Option<&Type>,
        tail: Option<&Type>,
    ) -> Result<Vec<MatchArm>, String> {
        let saved = self.scopes.clone();
        let mut out = Vec::with_capacity(arms.len());
        let mut surviving: Option<Vec<HashMap<String, Option<Type>>>> = None;
        for arm in arms {
            self.scopes = saved.clone();
            let rewritten = self.arm(arm, scrutinee, tail)?.0;
            if !stmts_terminate(&rewritten.body) && surviving.is_none() {
                surviving = Some(self.scopes.clone());
            }
            out.push(rewritten);
        }
        self.scopes = surviving.unwrap_or(saved);
        Ok(out)
    }

    fn rewrite_let_match_arms(
        &mut self,
        arms: &[MatchArm],
        scrutinee: Option<&Type>,
        declared: Option<&Type>,
    ) -> Result<(Vec<MatchArm>, Option<Type>), String> {
        if let Some(exp) = declared {
            let out = self.arms(arms, scrutinee, Some(exp))?;
            return Ok((out, Some(exp.clone())));
        }
        let saved = self.scopes.clone();
        let mut strong_ty: Option<Type> = None;
        let mut fallback: Option<Type> = None;
        struct ArmPass {
            pattern: Option<Expr>,
            binding: Option<String>,
            prefix: Vec<Stmt>,
            after_prefix_scopes: Vec<HashMap<String, Option<Type>>>,
            tail_done: Option<(Stmt, Option<Typed>, Vec<HashMap<String, Option<Type>>>)>,
        }
        let mut passes: Vec<ArmPass> = Vec::with_capacity(arms.len());
        for arm in arms {
            self.scopes = saved.clone();
            self.scopes.push(HashMap::new());
            let pattern = match &arm.pattern {
                Some(p) => Some(self.pattern(p, arm.binding.as_deref(), scrutinee)?),
                None => None,
            };
            let prefix_len = match arm.body.last().map(|s| &s.kind) {
                Some(StmtKind::Expr(_)) => arm.body.len() - 1,
                _ => arm.body.len(),
            };
            let mut prefix = Vec::with_capacity(prefix_len);
            for s in &arm.body[..prefix_len] {
                prefix.push(self.stmt(s, None)?);
            }
            let after_prefix_scopes = self.scopes.clone();
            let tail_done = if prefix_len < arm.body.len() {
                let last = &arm.body[prefix_len];
                if let StmtKind::Expr(value) = &last.kind {
                    let hint = strong_ty.as_ref();
                    match self.expr(value, hint) {
                        Ok(t) => {
                            if strong_ty.is_none() && !t.weak && t.ty.is_some() {
                                let keep_first_numeric = fallback.as_ref().is_some_and(Type::is_numeric)
                                    && t.ty.as_ref().is_some_and(Type::is_numeric);
                                if !keep_first_numeric {
                                    strong_ty = t.ty.clone();
                                }
                            } else if fallback.is_none() && t.ty.is_some() {
                                fallback = t.ty.clone();
                            }
                            let tail_stmt = Stmt {
                                kind: StmtKind::Expr(t.expr.clone()),
                                span: last.span,
                            };
                            self.scopes.pop();
                            Some((tail_stmt, Some(t), self.scopes.clone()))
                        }
                        Err(e) if e.contains("E_MONO_INFER") => {
                            self.scopes.pop();
                            None
                        }
                        Err(e) => {
                            self.scopes = saved;
                            return Err(e);
                        }
                    }
                } else {
                    self.scopes.pop();
                    None
                }
            } else {
                self.scopes.pop();
                Some((
                    Stmt {
                        kind: StmtKind::Break,
                        span: Span::new(0, 0),
                    },
                    None,
                    self.scopes.clone(),
                ))
            };
            passes.push(ArmPass {
                pattern,
                binding: arm.binding.clone(),
                prefix,
                after_prefix_scopes,
                tail_done,
            });
        }
        let expected = strong_ty.or(fallback);
        let mut out = Vec::with_capacity(arms.len());
        let mut surviving: Option<Vec<HashMap<String, Option<Type>>>> = None;
        for (arm, pass) in arms.iter().zip(passes) {
            let has_tail_expr = matches!(arm.body.last().map(|s| &s.kind), Some(StmtKind::Expr(_)));
            if !has_tail_expr {
                let end_scopes = pass.tail_done.map(|(_, _, sc)| sc).unwrap_or_else(|| saved.clone());
                if !stmts_terminate(&pass.prefix) && surviving.is_none() {
                    surviving = Some(end_scopes);
                }
                out.push(MatchArm {
                    pattern: pass.pattern,
                    binding: pass.binding,
                    body: pass.prefix,
                });
                continue;
            }
            let need_retry = match &pass.tail_done {
                Some((_, Some(t), _)) if !t.weak => false,
                Some((_, Some(t), _)) if expected.is_none() || t.ty == expected => false,
                _ => true,
            };
            if !need_retry {
                let (tail_stmt, _, end_scopes) = pass.tail_done.unwrap();
                let mut body = pass.prefix;
                body.push(tail_stmt);
                if !stmts_terminate(&body) && surviving.is_none() {
                    surviving = Some(end_scopes);
                }
                out.push(MatchArm {
                    pattern: pass.pattern,
                    binding: pass.binding,
                    body,
                });
            } else {
                let last = arm.body.last().unwrap();
                let value = match &last.kind {
                    StmtKind::Expr(v) => v,
                    _ => unreachable!(),
                };
                self.scopes = pass.after_prefix_scopes;
                let t = self.expr(value, expected.as_ref())?;
                self.scopes.pop();
                let mut body = pass.prefix;
                body.push(Stmt {
                    kind: StmtKind::Expr(t.expr),
                    span: last.span,
                });
                if !stmts_terminate(&body) && surviving.is_none() {
                    surviving = Some(self.scopes.clone());
                }
                out.push(MatchArm {
                    pattern: pass.pattern,
                    binding: pass.binding,
                    body,
                });
            }
        }
        self.scopes = surviving.unwrap_or(saved);
        Ok((out, expected))
    }

    fn arm(
        &mut self,
        arm: &MatchArm,
        scrutinee: Option<&Type>,
        tail: Option<&Type>,
    ) -> Result<(MatchArm, Option<Typed>), String> {
        self.scopes.push(HashMap::new());
        let pattern = match &arm.pattern {
            Some(p) => Some(self.pattern(p, arm.binding.as_deref(), scrutinee)?),
            None => None,
        };
        let mut body = Vec::with_capacity(arm.body.len());
        let mut result = None;
        for (i, s) in arm.body.iter().enumerate() {
            match &s.kind {
                StmtKind::Expr(value) if i + 1 == arm.body.len() => {
                    let t = self.expr(value, tail)?;
                    body.push(Stmt {
                        kind: StmtKind::Expr(t.expr.clone()),
                        span: s.span,
                    });
                    result = Some(t);
                }
                _ => body.push(self.stmt(s, None)?),
            }
        }
        self.scopes.pop();
        Ok((
            MatchArm {
                pattern,
                binding: arm.binding.clone(),
                body,
            },
            result,
        ))
    }

    fn pattern(
        &mut self,
        pattern: &Expr,
        binding: Option<&str>,
        scrutinee: Option<&Type>,
    ) -> Result<Expr, String> {
        self.span = pattern.span;
        let ExprKind::EnumVariant {
            enum_name,
            variant,
            payload,
            type_args,
        } = &pattern.kind
        else {
            return self.rewrite(pattern, scrutinee);
        };
        let found = self.find_type(enum_name, &self.crate_name);
        let template = found.filter(|&i| !self.type_params(i).is_empty());
        let name = match (found, template) {
            (_, Some(i)) => {
                let explicit = if type_args.is_empty() {
                    None
                } else {
                    Some(self.concrete_here(&Type::Generic {
                        name: enum_name.clone(),
                        args: type_args.clone(),
                    })?)
                };
                let from_scrutinee = match scrutinee {
                    Some(Type::Enum(n) | Type::Struct(n))
                        if self.instances.get(n).is_some_and(|x| x.template == i) =>
                    {
                        Some(n.clone())
                    }
                    _ => None,
                };
                match (explicit, from_scrutinee) {
                    (Some(Type::Enum(a)), Some(b)) if a != b => {
                        return Err(Self::error(
                            pattern.span,
                            "E_MONO_INFER",
                            &format!("pattern type '{}' does not match scrutinee '{}'", a, b),
                        ))
                    }
                    (_, Some(b)) => b,
                    (Some(Type::Enum(a)), None) => a,
                    _ => {
                        return Err(Self::error(
                            pattern.span,
                            "E_MONO_INFER",
                            &format!("cannot infer type arguments of pattern '{}'", enum_name),
                        ))
                    }
                }
            }
            (found, None) => {
                self.reject_type_args(enum_name, found.is_some(), type_args)?;
                found.map_or_else(|| enum_name.clone(), |i| self.written_name(i, enum_name))
            }
        };
        if let Some(bound) = binding {
            let ty = match self.resolve_nominal(&Type::Enum(name.clone())) {
                Some((i, args)) => match self.types.items[i].decl {
                    TypeDecl::Enum(d) => {
                        match d
                            .variants
                            .iter()
                            .find(|v| v.name == *variant)
                            .and_then(|v| v.payload.as_ref())
                        {
                            Some(t) => Some(self.decl_member(i, &args, t)?),
                            None => None,
                        }
                    }
                    TypeDecl::Struct(_) => None,
                },
                None => None,
            };
            self.declare(bound, ty);
        }
        Ok(Expr {
            kind: ExprKind::EnumVariant {
                enum_name: name,
                variant: variant.clone(),
                payload: payload.clone(),
                type_args: Vec::new(),
            },
            span: pattern.span,
        })
    }
}

fn stmts_terminate(stmts: &[Stmt]) -> bool {
    for s in stmts {
        match &s.kind {
            StmtKind::Return(_) | StmtKind::Break => return true,
            StmtKind::Expr(e) => {
                if matches!(&e.kind, ExprKind::Call { callee, .. } if callee == "rt.trap" || callee == "os.exit") {
                    return true;
                }
            }
            StmtKind::If {
                then_body,
                else_body,
                ..
            } if !else_body.is_empty() => {
                if stmts_terminate(then_body) && stmts_terminate(else_body) {
                    return true;
                }
            }
            StmtKind::Match { arms, .. } | StmtKind::LetMatch { arms, .. } if !arms.is_empty() => {
                if arms.iter().all(|a| stmts_terminate(&a.body)) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}
