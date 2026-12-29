use std::collections::HashMap;

use word_ast::ast::{
    BinOp, Expr, ExprKind, MatchArm, Ownership, RefinementKind, Span, SpecRead, Stmt, StmtKind,
    Type, UnOp,
};

use word_surface::proof;

use crate::closure::{self, Local};
use crate::infer::{is_literal, Goal};
use crate::mono::{FnRef, Instance, Mono, TypeDecl};
use crate::subst::{mentions_params, parametric, zip_subst, Subst};

#[derive(Clone)]
pub(crate) struct Typed<T = Expr> {
    pub expr: T,
    pub ty: Option<Type>,
    pub template: Option<Type>,
    pub weak: bool,
}

#[derive(Clone, Default)]
pub(crate) struct Slot {
    pub local: Local,
    pub ty: Option<Type>,
    pub template: Option<Type>,
}

impl Slot {
    pub(crate) fn concrete(ty: &Type) -> Self {
        Self {
            local: Local::Plain,
            ty: Some(ty.clone()),
            template: None,
        }
    }

    fn widened(self) -> Self {
        if matches!(self.template, Some(Type::TypeParam(_))) {
            return self;
        }
        Self {
            local: self.local,
            ty: legacy_let(self.ty),
            template: self.template,
        }
    }
}

impl<T> Typed<T> {
    fn slot(&self) -> Slot {
        Slot {
            local: Local::Plain,
            ty: self.ty.clone(),
            template: self.template.clone(),
        }
    }

    fn templated(self, template: Option<Type>) -> Self {
        Self { template, ..self }
    }

    fn map<U>(self, f: impl FnOnce(T) -> U) -> Typed<U> {
        Typed {
            expr: f(self.expr),
            ty: self.ty,
            template: self.template,
            weak: self.weak,
        }
    }
}

pub(crate) type Info = Typed<()>;
pub(crate) type Walked = Typed<Option<ExprKind>>;

#[derive(Default)]
pub(crate) struct Probes {
    pub active: bool,
    pub types: HashMap<String, Instance>,
    cache: HashMap<(*const Expr, Option<Type>), Result<Info, String>>,
}

fn strong(kind: ExprKind, ty: Option<Type>) -> Walked {
    Walked {
        expr: Some(kind),
        ty,
        template: None,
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

fn arithmetic(l: &Info, r: &Info) -> Option<Type> {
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
    } else if a.is_integer() && b.is_integer() && !b.can_widen_to(a) {
        &Type::I64
    } else {
        a
    };
    let small = |t: &Info| t.weak || t.ty == Some(Type::U8);
    if *picked == Type::U8 && small(l) && small(r) {
        Some(Type::I64)
    } else {
        Some(picked.clone())
    }
}

fn bare_param(template: Option<&Type>) -> Option<Type> {
    template
        .filter(|t| matches!(t, Type::TypeParam(_)))
        .cloned()
}

fn joined_template(l: &Info, r: &Info) -> Option<Type> {
    let (a, b) = (
        bare_param(l.template.as_ref()),
        bare_param(r.template.as_ref()),
    );
    let absorbed = |t: &Info, p: &Option<Type>| t.weak || p.is_some() || t.ty == Some(Type::U8);
    if absorbed(l, &a) && absorbed(r, &b) {
        a.or(b)
    } else {
        None
    }
}

fn joins_operands(callee: &str) -> bool {
    matches!(
        callee,
        "min" | "max" | "sat_sub" | "wrapping_add" | "wrapping_sub" | "wrapping_mul"
    )
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Family {
    Arithmetic,
    Shift,
    Compare,
    Logic,
}

impl Family {
    fn of(op: BinOp) -> Self {
        match op {
            BinOp::And | BinOp::Or => Self::Logic,
            BinOp::Shl | BinOp::Shr => Self::Shift,
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => Self::Compare,
            BinOp::Add
            | BinOp::Sub
            | BinOp::Mul
            | BinOp::Div
            | BinOp::Mod
            | BinOp::BitAnd
            | BinOp::BitOr
            | BinOp::BitXor => Self::Arithmetic,
        }
    }

    fn hint(self, expected: Option<&Type>) -> Option<Type> {
        match self {
            Self::Logic => Some(Type::Bool),
            Self::Compare => None,
            Self::Shift | Self::Arithmetic => expected.filter(|t| t.is_numeric()).cloned(),
        }
    }

    fn result(self, left: Info, right: Info, link: &Link<'_>) -> Info {
        let weak = left.weak && right.weak;
        let (ty, template, weak) = match self {
            Self::Compare | Self::Logic => (Some(Type::Bool), None, false),
            Self::Shift if link.literal_left && !weak => (Some(Type::I64), None, false),
            Self::Shift => {
                let ty = if link.op == BinOp::Shr {
                    left.ty
                } else {
                    legacy_let(left.ty)
                };
                (ty, bare_param(left.template.as_ref()), weak)
            }
            Self::Arithmetic => (
                arithmetic(&left, &right),
                joined_template(&left, &right),
                weak,
            ),
        };
        Info {
            expr: (),
            ty,
            template,
            weak,
        }
    }
}

struct Link<'a> {
    op: BinOp,
    rhs: &'a Expr,
    span: Span,
    hint: Option<Type>,
    literal_left: bool,
}

fn next_hint(first: &Info, fallback: &Option<Type>) -> Option<Type> {
    if first.weak {
        fallback.clone()
    } else {
        first.ty.clone().or_else(|| fallback.clone())
    }
}

impl Mono<'_> {
    pub(crate) fn declare(&mut self, name: &str, ty: Option<Type>) {
        self.bind(
            name,
            Slot {
                ty,
                template: None,
                local: Local::Plain,
            },
        );
    }

    pub(crate) fn bind(&mut self, name: &str, slot: Slot) {
        if let Some(scope) = self.scopes.last_mut() {
            scope.insert(name.to_string(), slot);
        }
    }

    fn slot(&self, name: &str) -> Slot {
        for scope in self.scopes.iter().rev() {
            if let Some(slot) = scope.get(name) {
                return slot.clone();
            }
        }
        Slot {
            local: Local::Plain,
            ty: self.consts.get(name).cloned(),
            template: None,
        }
    }

    fn lookup(&self, name: &str) -> Option<Type> {
        self.slot(name).ty
    }

    pub(crate) fn template(&self, ty: &Type, subst: &Subst, context: &str) -> Type {
        match ty {
            Type::TypeParam(p) => subst.get(p).unwrap_or(ty).clone(),
            Type::Array(e, n) => Type::Array(Box::new(self.template(e, subst, context)), *n),
            Type::NamedArray(e, n) => {
                Type::NamedArray(Box::new(self.template(e, subst, context)), n.clone())
            }
            Type::Slice(e) => Type::Slice(Box::new(self.template(e, subst, context))),
            Type::Generic { name, args } => Type::Generic {
                name: self
                    .find_type(name, context)
                    .map_or_else(|| name.clone(), |i| self.types.canonical(i)),
                args: args
                    .iter()
                    .map(|a| self.template(a, subst, context))
                    .collect(),
            },
            _ => ty.clone(),
        }
    }

    pub(crate) fn template_here(&self, ty: &Type) -> Option<Type> {
        parametric(self.template(ty, &Subst::new(), &self.crate_name))
    }

    fn member_template(&self, owner: Option<&Type>, member: &Type) -> Option<Type> {
        let Some(Type::Generic { name, args }) = owner else {
            return None;
        };
        let i = self.find_type(name, &self.crate_name)?;
        let subst = zip_subst(self.type_params(i), args);
        parametric(self.template(member, &subst, &self.types.items[i].crate_name))
    }

    fn field_template(&self, owner: Option<&Type>, field: &str) -> Option<Type> {
        let Some(Type::Generic { name, .. }) = owner else {
            return None;
        };
        let i = self.find_type(name, &self.crate_name)?;
        let TypeDecl::Struct(s) = self.types.items[i].decl else {
            return None;
        };
        let member = self.member(s, field)?;
        self.member_template(owner, member)
    }

    fn payload_template(&self, owner: Option<&Type>, variant: &str) -> Option<Type> {
        let Some(Type::Generic { name, .. }) = owner else {
            return None;
        };
        let i = self.find_type(name, &self.crate_name)?;
        let TypeDecl::Enum(d) = self.types.items[i].decl else {
            return None;
        };
        let member = d.variants.iter().find(|v| v.name == variant)?;
        self.member_template(owner, member.payload.as_ref()?)
    }

    pub(crate) fn rewrite(&mut self, e: &Expr, expected: Option<&Type>) -> Result<Expr, String> {
        Ok(self.expr(e, expected)?.expr)
    }

    pub(crate) fn proof_call(&self, name: &str) -> bool {
        self.lookup_local(name).is_none() && (name == "assert" || self.proof_function(name))
    }

    pub(crate) fn proof_expr(
        &mut self,
        e: &Expr,
        expected: Option<&Type>,
    ) -> Result<Typed, String> {
        let saved = std::mem::replace(&mut self.in_proof, true);
        let value = self.expr(e, expected);
        self.in_proof = saved;
        value
    }

    pub(crate) fn contract(&mut self, e: &Expr) -> Result<Expr, String> {
        Ok(self.proof_expr(e, Some(&Type::Bool))?.expr)
    }

    pub(crate) fn refinement(&mut self, expr: &mut Expr, var: Slot) -> Result<(), String> {
        word_surface::surface::visit_refinement_mut(expr, |term, kind| {
            if kind == RefinementKind::Predicate {
                self.scopes.push(HashMap::from([("v".into(), var.clone())]));
                let rewritten = self.contract(term);
                self.scopes.pop();
                *term = rewritten?;
            }
            Ok(())
        })
    }

    fn expr(&mut self, e: &Expr, expected: Option<&Type>) -> Result<Typed, String> {
        if self.probes.active {
            return Ok(self.probe(e, expected)?.map(|_| e.clone()));
        }
        let result = self.emit(e, expected);
        self.probes.cache.clear();
        self.probes.types.clear();
        result
    }

    pub(crate) fn probe(&mut self, e: &Expr, expected: Option<&Type>) -> Result<Info, String> {
        self.span = e.span;
        let key = (std::ptr::from_ref(e), expected.cloned());
        if let Some(result) = self.probes.cache.get(&key) {
            return result.clone();
        }
        let active = self.probes.active;
        self.probes.active = true;
        let result = self.expr_kind(e, expected).map(|t| t.map(|_| ()));
        self.probes.active = active;
        self.probes.cache.insert(key, result.clone());
        result
    }

    pub(crate) fn scan(
        &mut self,
        e: &Expr,
        expected: Option<&Type>,
    ) -> Result<Typed<Option<Expr>>, String> {
        if self.probes.active {
            return Ok(self.probe(e, expected)?.map(|_| None));
        }
        Ok(self.emit(e, expected)?.map(Some))
    }

    fn emit(&mut self, e: &Expr, expected: Option<&Type>) -> Result<Typed, String> {
        self.span = e.span;
        Ok(self.expr_kind(e, expected)?.map(|kind| Expr {
            kind: kind.expect("emitted expression"),
            span: e.span,
        }))
    }

    fn quantifier(
        &mut self,
        forall: bool,
        binder: &str,
        lower: &Expr,
        upper: &Expr,
        inclusive: bool,
        body: &Expr,
    ) -> Result<Walked, String> {
        let lower = self.scan(lower, Some(&Type::I64))?;
        let upper = self.scan(upper, Some(&Type::I64))?;
        self.scopes.push(HashMap::new());
        self.declare(binder, Some(Type::I64));
        let body = self.scan(body, Some(&Type::Bool));
        self.scopes.pop();
        Ok(Walked {
            expr: lower
                .expr
                .zip(upper.expr)
                .zip(body?.expr)
                .map(|((lower, upper), body)| ExprKind::Quantifier {
                    forall,
                    binder: binder.to_owned(),
                    lower: Box::new(lower),
                    upper: Box::new(upper),
                    inclusive,
                    body: Box::new(body),
                }),
            ty: Some(Type::Bool),
            template: None,
            weak: false,
        })
    }

    fn expr_kind(&mut self, e: &Expr, expected: Option<&Type>) -> Result<Walked, String> {
        Ok(match &e.kind {
            ExprKind::Closure(c) => return Self::escape(c.origin),
            ExprKind::Quantifier {
                forall,
                binder,
                lower,
                upper,
                inclusive,
                body,
            } => return self.quantifier(*forall, binder, lower, upper, *inclusive, body),
            ExprKind::SpecInt(n) if n.0 > i128::from(i64::MAX) && u64::try_from(n.0).is_ok() => {
                strong(e.kind.clone(), Some(Type::U64))
            }
            ExprKind::SpecInt(_) | ExprKind::RefSubject(_) => {
                return self.fail("E_MONO_UNKNOWN", "range operand outside a range refinement");
            }
            ExprKind::Int(_) => Walked {
                expr: Some(e.kind.clone()),
                ty: Some(
                    expected
                        .filter(|t| t.is_integer())
                        .cloned()
                        .unwrap_or(Type::I64),
                ),
                template: None,
                weak: true,
            },
            ExprKind::Float(_) => Walked {
                expr: Some(e.kind.clone()),
                ty: Some(
                    expected
                        .filter(|t| t.is_float())
                        .cloned()
                        .unwrap_or(Type::F64),
                ),
                template: None,
                weak: true,
            },
            ExprKind::Bool(_) => strong(e.kind.clone(), Some(Type::Bool)),
            ExprKind::Str(_) => strong(e.kind.clone(), Some(bytes())),
            ExprKind::Unit => strong(ExprKind::Unit, Some(Type::Unit)),
            ExprKind::Var(name) => {
                if matches!(self.lookup_local(name), Some(Local::Callback(_))) {
                    return Self::escape(e.span);
                }
                let (alias, _) = self.projected(name, &[]);
                let slot = self.slot(if self.lookup_local(name).is_some() {
                    name
                } else {
                    alias
                });
                strong(ExprKind::Var(alias.to_owned()), slot.ty).templated(slot.template)
            }
            ExprKind::BinOp(_, _, _) => self.binop_chain(e, expected)?,
            ExprKind::UnOp(op, inner) => {
                let not = *op == UnOp::Not;
                let hint = if not { Some(&Type::Bool) } else { expected };
                let t = self.scan(inner, hint)?;
                let template = if not {
                    None
                } else {
                    bare_param(t.template.as_ref())
                };
                Walked {
                    expr: t.expr.map(|x| ExprKind::UnOp(*op, Box::new(x))),
                    ty: if not {
                        Some(Type::Bool)
                    } else {
                        legacy_let(t.ty)
                    },
                    template,
                    weak: !not && t.weak,
                }
            }
            ExprKind::Cast(inner, ty) => {
                let inner = self.scan(inner, None)?;
                let template = self.template_here(ty);
                let target = self.concrete_here(ty)?;
                Walked {
                    expr: inner
                        .expr
                        .map(|x| ExprKind::Cast(Box::new(x), target.clone())),
                    ty: Some(target),
                    template,
                    weak: false,
                }
            }
            ExprKind::ArrayLit(elems) => return self.array_literal(elems, expected),
            ExprKind::ArrayRepeat(value, n) => {
                let t = self.scan(value, element(expected).as_ref())?;
                Walked {
                    expr: t.expr.map(|x| ExprKind::ArrayRepeat(Box::new(x), *n)),
                    ty: t.ty.map(|t| Type::Array(Box::new(t), *n)),
                    template: t.template.map(|t| Type::Array(Box::new(t), *n)),
                    weak: t.weak,
                }
            }
            ExprKind::ArrayRepeatConst(value, len) => {
                let t = self.scan(value, element(expected).as_ref())?;
                let folded_ty = t.ty.map(|elem| {
                    if let Some(n) = self.const_table.get_usize(&self.crate_name, len) {
                        Type::Array(Box::new(elem), n)
                    } else {
                        Type::NamedArray(Box::new(elem), len.clone())
                    }
                });
                Walked {
                    expr: t
                        .expr
                        .map(|x| ExprKind::ArrayRepeatConst(Box::new(x), len.clone())),
                    ty: folded_ty,
                    template: t
                        .template
                        .map(|elem| Type::NamedArray(Box::new(elem), len.clone())),
                    weak: t.weak,
                }
            }
            ExprKind::Index(base, index) => {
                let b = self.scan(base, None)?;
                let i = self.scan(index, Some(&Type::I64))?;
                Walked {
                    expr: b
                        .expr
                        .zip(i.expr)
                        .map(|(x, y)| ExprKind::Index(Box::new(x), Box::new(y))),
                    ty: element(b.ty.as_ref()),
                    template: element(b.template.as_ref()),
                    weak: false,
                }
            }
            ExprKind::FieldAccess(base, field) => {
                if let Some(alias) = self.captured_field(e) {
                    return Ok(strong(ExprKind::Var(alias.to_owned()), self.lookup(alias)));
                }
                let b = self.scan(base, None)?;
                self.span = e.span;
                let ty = match &b.ty {
                    Some(t) => self.field_type(t, field)?,
                    None => None,
                };
                Walked {
                    expr: b
                        .expr
                        .map(|x| ExprKind::FieldAccess(Box::new(x), field.clone())),
                    ty,
                    template: self.field_template(b.template.as_ref(), field),
                    weak: false,
                }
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
            } => return self.call(callee, args, type_args, expected, e.span),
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
            ExprKind::Try(_) | ExprKind::IfExpr { .. } | ExprKind::MatchExpr { .. } => {
                return self.control_expr(e, expected);
            }
            ExprKind::MethodCall { .. } => {
                return Err(format!(
                    "line {}:{}: unresolved surface expression reached monomorphization",
                    e.span.line, e.span.col
                ));
            }
        })
    }

    fn try_operand_hint(
        &mut self,
        inner: &Expr,
        expected: Option<&Type>,
    ) -> Result<Option<Type>, String> {
        let (
            Some(payload),
            ExprKind::EnumVariant {
                enum_name,
                variant,
                payload: None,
                type_args,
            },
        ) = (expected.filter(|ty| is_concrete_emittable(ty)), &inner.kind)
        else {
            return Ok(None);
        };
        if variant != "None" || !type_args.is_empty() {
            return Ok(None);
        }
        let Some((index, args)) = self.resolve_nominal(&self.ret_ty) else {
            return Ok(None);
        };
        let entry = &self.types.items[index];
        if args.len() != 1
            || self.find_type(enum_name, &self.crate_name) != Some(index)
            || !matches!(
                (entry.crate_name.as_str(), entry.name.as_str()),
                ("", "Option") | ("std-core", "Option" | "std_core__Option")
            )
        {
            return Ok(None);
        }
        Ok(Some(Type::Enum(
            self.type_instance(index, vec![payload.clone()])?,
        )))
    }

    fn control_expr(&mut self, e: &Expr, expected: Option<&Type>) -> Result<Walked, String> {
        Ok(match &e.kind {
            ExprKind::Try(inner) => {
                let hint = self.try_operand_hint(inner, expected)?;
                let operand = self.scan(inner, hint.as_ref())?;
                let ty = operand
                    .ty
                    .as_ref()
                    .and_then(|t| self.resolve_nominal(t))
                    .and_then(|(_, args)| args.into_iter().next());
                let template = match operand.template {
                    Some(Type::Generic { args, .. }) => {
                        args.into_iter().next().and_then(parametric)
                    }
                    _ => None,
                };
                Walked {
                    expr: operand.expr.map(|x| ExprKind::Try(Box::new(x))),
                    ty,
                    template,
                    weak: false,
                }
            }
            ExprKind::IfExpr {
                cond,
                then_body,
                else_body,
            } => {
                let cond = self.scan(cond, Some(&Type::Bool))?;
                let branches = [then_body, else_body].map(|body| MatchArm {
                    origin: Default::default(),
                    inout: false,
                    pattern: None,
                    binding: None,
                    body: body.clone(),
                });
                let cache = std::mem::take(&mut self.probes.cache);
                let result = self.rewrite_let_match_arms(&branches, &cond.slot(), expected);
                self.probes.cache = cache;
                let (mut arms, slot) = result?;
                let else_body = arms.remove(1).body;
                let then_body = arms.remove(0).body;
                Walked {
                    expr: cond.expr.map(|cond| ExprKind::IfExpr {
                        cond: Box::new(cond),
                        then_body,
                        else_body,
                    }),
                    ty: slot.ty,
                    template: slot.template,
                    weak: false,
                }
            }
            ExprKind::MatchExpr { scrutinee, arms } => {
                let value = self.scan(scrutinee, None)?;
                let (arms, slot) = self.rewrite_let_match_arms(arms, &value.slot(), expected)?;
                Walked {
                    expr: value.expr.map(|v| ExprKind::MatchExpr {
                        scrutinee: Box::new(v),
                        arms,
                    }),
                    ty: slot.ty,
                    template: slot.template,
                    weak: false,
                }
            }
            _ => unreachable!(),
        })
    }

    fn array_literal(&mut self, elems: &[Expr], expected: Option<&Type>) -> Result<Walked, String> {
        let mut elem = element(expected);
        let has_explicit_elem = elem.is_some();
        let mut fallback: Option<Type> = None;
        let mut weak = true;
        let mut template = None;
        let mut hints = Vec::with_capacity(elems.len());
        for x in elems {
            let t = self.probe(x, elem.as_ref())?;
            hints.push((elem.clone(), t.weak, t.ty.clone()));
            if weak && !t.weak {
                template = t.template.clone();
            }
            weak &= t.weak;
            if !t.weak && elem.is_none() {
                let keep_first_numeric = !has_explicit_elem
                    && fallback.as_ref().is_some_and(Type::is_numeric)
                    && t.ty.as_ref().is_some_and(Type::is_numeric);
                if !keep_first_numeric {
                    elem = t.ty.clone();
                }
            }
            fallback = fallback.or(t.ty);
        }
        let mut out = Vec::with_capacity(elems.len());
        for (x, (hint, flexible, ty)) in elems.iter().zip(hints) {
            let want = if flexible && !weak && elem.is_some() && ty != elem {
                elem.as_ref()
            } else {
                hint.as_ref()
            };
            out.extend(self.scan(x, want)?.expr);
        }
        Ok(Walked {
            expr: Some(ExprKind::ArrayLit(out)),
            ty: elem
                .or(fallback)
                .map(|t| Type::Array(Box::new(t), elems.len())),
            template: template.map(|t| Type::Array(Box::new(t), elems.len())),
            weak,
        })
    }

    fn binop_chain(&mut self, root: &Expr, expected: Option<&Type>) -> Result<Walked, String> {
        let mut links = Vec::new();
        let mut base = root;
        let mut hint = expected.cloned();
        while let ExprKind::BinOp(op, left, right) = &base.kind {
            hint = Family::of(*op).hint(hint.as_ref());
            links.push(Link {
                op: *op,
                rhs: right,
                span: base.span,
                hint: hint.clone(),
                literal_left: false,
            });
            base = left;
        }
        links.reverse();
        let mut literal = is_literal(base);
        for link in &mut links {
            link.literal_left = literal;
            literal = literal && is_literal(link.rhs);
        }
        let mut start = 0;
        let first = Family::of(links[0].op);
        let grouped = links.get(1).is_some_and(|l| Family::of(l.op) == first);
        let swap = first != Family::Shift
            && (!grouped || first == Family::Compare)
            && self.needs_context(base)
            && !self.needs_context(links[0].rhs);
        let mut acc = if swap {
            start = 1;
            let link = &mut links[0];
            let mut right = self.probe(link.rhs, hint.as_ref())?;
            hint = next_hint(&right, &hint);
            let left = self.probe(base, hint.as_ref())?;
            if right.weak && !left.weak {
                link.hint = left.ty.clone();
                right = self.probe(link.rhs, link.hint.as_ref())?;
            }
            Ok(first.result(left, right, link))
        } else {
            self.probe(base, hint.as_ref())
        };
        while start < links.len() {
            let family = Family::of(links[start].op);
            let mut end = start + 1;
            while end < links.len() && Family::of(links[end].op) == family {
                end += 1;
            }
            acc = self.infer_links(base, &mut hint, &mut links[..end], start, acc);
            start = end;
        }
        let info = acc?;
        if self.probes.active {
            return Ok(info.map(|_| None));
        }
        let mut expr = self.emit(base, hint.as_ref())?.expr;
        for link in links {
            let rhs = self.emit(link.rhs, link.hint.as_ref())?.expr;
            expr = Expr {
                kind: ExprKind::BinOp(link.op, Box::new(expr), Box::new(rhs)),
                span: link.span,
            };
        }
        Ok(info.map(|_| Some(expr.kind)))
    }

    fn infer_links(
        &mut self,
        base: &Expr,
        hint: &mut Option<Type>,
        links: &mut [Link<'_>],
        start: usize,
        acc: Result<Info, String>,
    ) -> Result<Info, String> {
        let family = Family::of(links[start].op);
        let multi = links.len() > start + 1;
        let arith_chain = multi && family == Family::Arithmetic;
        let logic_chain = multi && family == Family::Logic;
        let mut context = links[start].hint.clone();
        let mut left = match acc {
            Ok(t) => t,
            Err(err) if arith_chain && context.is_none() && err.contains("E_MONO_INFER") => {
                let strong = links[start..]
                    .iter()
                    .find_map(|link| {
                        if self.needs_context(link.rhs) {
                            return None;
                        }
                        let t = self.probe(link.rhs, None).ok()?;
                        t.ty.filter(|ty| !t.weak && ty.is_numeric())
                    })
                    .ok_or(err)?;
                context = Some(strong);
                *hint = context.clone();
                self.refine_prefix(base, hint, &mut links[..start], start)?
            }
            Err(err) => return Err(err),
        };
        for i in start..links.len() {
            let link = &mut links[i];
            link.hint = match family {
                Family::Shift => None,
                Family::Logic if logic_chain => Some(Type::Bool),
                _ => next_hint(&left, &context),
            };
            let right = self.probe(link.rhs, link.hint.as_ref())?;
            let refine = match family {
                Family::Shift => false,
                Family::Logic => !logic_chain,
                Family::Compare => true,
                Family::Arithmetic => {
                    !arith_chain
                        || (right.ty != left.ty && right.ty.as_ref().is_some_and(Type::is_numeric))
                }
            };
            if refine && left.weak && !right.weak {
                if arith_chain {
                    context = right.ty.clone();
                }
                *hint = if i == 0 {
                    right.ty.clone()
                } else {
                    right.ty.clone().filter(Type::is_numeric)
                };
                left = self.refine_prefix(base, hint, &mut links[..i], start)?;
            }
            left = family.result(left, right, &links[i]);
        }
        Ok(left)
    }

    fn refine_prefix(
        &mut self,
        base: &Expr,
        hint: &Option<Type>,
        prefix: &mut [Link<'_>],
        group_start: usize,
    ) -> Result<Info, String> {
        let mut left = self.probe(base, hint.as_ref())?;
        for (i, link) in prefix.iter_mut().enumerate() {
            let family = Family::of(link.op);
            link.hint = match family {
                Family::Shift => None,
                _ if i >= group_start => hint.clone(),
                _ => next_hint(&left, hint),
            };
            let right = self.probe(link.rhs, link.hint.as_ref())?;
            left = family.result(left, right, link);
        }
        Ok(left)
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
        if let Some(inst) = self.instance(name) {
            return Some((inst.template, inst.args.clone()));
        }
        let i = self.find_type(name, &self.crate_name)?;
        self.type_params(i).is_empty().then(|| (i, Vec::new()))
    }

    fn member<'a>(&self, decl: &'a word_ast::StructDecl, field: &str) -> Option<&'a Type> {
        decl.fields
            .iter()
            .find(|(n, _)| n == field)
            .map(|(_, t)| t)
            .or_else(|| {
                decl.models
                    .iter()
                    .find(|m| self.in_proof && m.name == field)
                    .map(|m| &m.ty)
            })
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
        match self.member(s, field) {
            Some(t) => self.decl_member(i, &args, t).map(Some),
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

    pub(crate) fn template_pattern(&self, i: usize) -> Type {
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
            )
            .templated(solved.template));
        }
        self.reject_type_args(name, found.is_some(), type_args)?;
        let mut out = Vec::with_capacity(fields.len());
        for (f, value) in fields {
            let want = match (found, member(f)) {
                (Some((i, _)), Some(t)) => Some(self.decl_member(i, &[], t)?),
                _ => None,
            };
            if let Some(v) = self.scan(value, want.as_ref())?.expr {
                out.push((f.clone(), v));
            }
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
            )
            .templated(solved.template));
        }
        self.reject_type_args(enum_name, found.is_some(), type_args)?;
        let want = match (found, decl.and_then(|v| v.payload.as_ref())) {
            (Some((i, _)), Some(t)) => Some(self.decl_member(i, &[], t)?),
            _ => None,
        };
        let value = match payload {
            Some(p) => self.scan(p, want.as_ref())?.expr,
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
        if self.lookup_local(callee).is_some() {
            if self.in_proof && SpecRead::parse(callee).is_some() {
                return self.fail("E_PROOF_PURITY", "shadowed proof operation");
            }
            return self.invoke_callback(callee, args, type_args, span);
        }
        if callee == word_ast::ast::INVOKE_METHOD {
            if let [signature] = type_args {
                let target = self.concrete_here(signature)?;
                for f in &self.program.functions {
                    if self.program.dispatch_tables.contains_key(&f.name)
                        && self.concretize(&f.params[0].ty, &Subst::new(), &f.crate_name)? == target
                    {
                        return self.call_with_lookup_crate(
                            &f.name,
                            Some(&f.crate_name),
                            args,
                            &[],
                            expected,
                            span,
                        );
                    }
                }
                if let Some(mut sig) = signature
                    .stored_signature()
                    .filter(|s| s.inputs.len() + 1 == args.len())
                {
                    for p in &mut sig.inputs {
                        p.ty = self.concrete_here(&p.ty)?;
                    }
                    sig.result.ty = self.concrete_here(&sig.result.ty)?;
                    let mut values = Vec::with_capacity(args.len());
                    let types = std::iter::once(&target).chain(sig.inputs.iter().map(|p| &p.ty));
                    for (arg, want) in args.iter().zip(types) {
                        values.extend(self.scan(arg, Some(want))?.expr);
                    }
                    self.span = span;
                    let ret = sig.result.ty.clone();
                    let callee = self.defer_dispatch(target, sig, span)?;
                    return Ok(strong(
                        ExprKind::Call {
                            callee,
                            args: values,
                            type_args: Vec::new(),
                        },
                        Some(ret),
                    ));
                }
            }
            return self.fail("E_TYPE_MISMATCH", "no target for stored function signature");
        }
        if let Some(rest) = callee.strip_prefix("__iface::") {
            if let Some((iface_name, method_name)) = rest.rsplit_once("::") {
                let Some(self_ty_raw) = type_args.first() else {
                    return Err(self.missing_bound(
                        span,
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
                        self.missing_bound(
                            span,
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
                self.check_type_bounds(&imp_bounds, &imp_subst, &imp_crate, span, None)?;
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
                let template = self.dispatch_template(iface_name, method_name, type_args);
                let called = self.call_with_lookup_crate(
                    &impl_fn,
                    Some(&imp_crate),
                    args,
                    &explicit_targs,
                    expected,
                    span,
                )?;
                return Ok(match template {
                    Some(template) => called.templated(Some(template)),
                    None => called,
                });
            }
        }
        self.call_with_lookup_crate(callee, None, args, type_args, expected, span)
    }

    fn dispatch_template(&self, iface: &str, method: &str, type_args: &[Type]) -> Option<Type> {
        let name = self.canonical_iface_name(iface, &self.crate_name);
        let decl = self.program.ifaces.iter().find(|i| i.name == name)?;
        let ret = &decl.methods.iter().find(|m| m.name == method)?.ret_ty;
        let subst = std::iter::once("Self")
            .chain(decl.type_params.iter().map(String::as_str))
            .map(String::from)
            .zip(
                type_args
                    .iter()
                    .map(|a| self.template(a, &Subst::new(), &self.crate_name)),
            )
            .collect();
        parametric(self.template(ret, &subst, &decl.crate_name))
    }

    fn runtime_accessor(&self, index: usize, name: &str) -> bool {
        let FnRef::Fn(f) = self.fns.items[index].decl else {
            return false;
        };
        let [base, key] = f.params.as_slice() else {
            return false;
        };
        if f.is_proof() || base.ownership != Ownership::View {
            return false;
        }
        let (owner, args) = match &base.ty {
            Type::Generic { name, args } => (name, args.as_slice()),
            Type::Struct(name) => (name, &[][..]),
            _ => return false,
        };
        let Some(i) = self.find_type(owner, &f.crate_name) else {
            return false;
        };
        let TypeDecl::Struct(decl) = self.types.items[i].decl else {
            return false;
        };
        let Some(read) = SpecRead::runtime_alias(name) else {
            return false;
        };
        let Some(model) = proof::model(decl, read.collection_kind()) else {
            return false;
        };
        let subst = zip_subst(&decl.type_params, args);
        let Type::Generic { args, .. } = self.template(&model.ty, &subst, &decl.crate_name) else {
            return false;
        };
        match args.as_slice() {
            [item] => {
                key.ty == Type::I64 && f.ret_ownership == Ownership::View && f.ret_ty == *item
            }
            [k, _] => key.ty == *k,
            _ => false,
        }
    }

    fn proof_builtin(
        &mut self,
        callee: &str,
        args: &[Expr],
        expected: Option<&Type>,
    ) -> Result<Walked, String> {
        let mut source = proof::hint(callee, expected);
        let mut template = None;
        let mut values = Vec::with_capacity(args.len());
        let mut operands = Vec::with_capacity(args.len());
        for (i, arg) in args.iter().enumerate() {
            let want = proof::argument(callee, i, source.as_ref());
            let t = self.scan(arg, want)?;
            if i == 0 {
                source = t.ty.clone().or(source);
                template = t.template;
                if let Some(kind) = proof::projection(callee) {
                    if let Some((index, args)) =
                        source.as_ref().and_then(|ty| self.resolve_nominal(ty))
                    {
                        let TypeDecl::Struct(decl) = self.types.items[index].decl else {
                            return self.fail("E_PROOF_TYPE", "expected a collection model");
                        };
                        let Some(model) = proof::model(decl, kind) else {
                            return self.fail("E_PROOF_TYPE", "expected a unique collection model");
                        };
                        source = Some(self.decl_member(index, &args, &model.ty)?);
                        template = self.member_template(template.as_ref(), &model.ty);
                    }
                }
            }
            values.extend(t.expr);
            operands.push(t.ty);
        }
        if source.is_none() {
            source = match (callee, operands.as_slice()) {
                ("seq_push" | "seq_set", [None, .., Some(t)]) => Some(Type::Generic {
                    name: "Seq".into(),
                    args: vec![t.clone()],
                }),
                ("map_put" | "map_put_if_absent" | "map_update_at", [None, Some(k), Some(v)]) => {
                    Some(Type::Generic {
                        name: "Map".into(),
                        args: vec![k.clone(), v.clone()],
                    })
                }
                _ => None,
            };
        }
        let ty = proof::result(callee, source, expected);
        let template = proof::result(callee, template, None).and_then(parametric);
        Ok(strong(
            ExprKind::Call {
                callee: callee.into(),
                args: values,
                type_args: vec![],
            },
            ty,
        )
        .templated(template))
    }

    fn builtin_call(
        &mut self,
        callee: &str,
        args: &[Expr],
        type_args: &[Type],
    ) -> Result<Walked, String> {
        if callee.contains('.') {
            let type_template = type_args.first().and_then(|t| self.template_here(t));
            let type_args = self.intrinsic_type_args(callee, type_args)?;
            let (values, slot) =
                self.intrinsic(callee, args, type_args.first(), type_template.as_ref())?;
            let kind = ExprKind::Call {
                callee: callee.to_string(),
                args: values,
                type_args,
            };
            return Ok(strong(kind, slot.ty).templated(slot.template));
        }
        self.reject_type_args(callee, false, type_args)?;
        let mut values = Vec::with_capacity(args.len());
        let mut operands = Vec::with_capacity(args.len());
        for a in args {
            let t = self.scan(a, None)?;
            operands.push(Info {
                expr: (),
                ty: t.ty,
                template: t.template,
                weak: t.weak && is_literal(a),
            });
            values.extend(t.expr);
        }
        let (ty, template) = match operands.as_slice() {
            [_] if callee == "bits_i64_to_u64" => (Some(Type::U64), None),
            [_] if callee == "bits_u64_to_i64" => (Some(Type::I64), None),
            [l, r] if joins_operands(callee) => (arithmetic(l, r), joined_template(l, r)),
            _ => (None, None),
        };
        Ok(strong(
            ExprKind::Call {
                callee: callee.to_owned(),
                args: values,
                type_args: Vec::new(),
            },
            ty,
        )
        .templated(template))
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
        let spec = word_ast::is_proof_collection_call(callee);
        if !self.in_proof && spec && found.is_none() {
            return self.fail(
                "E_PROOF_ESCAPE",
                "collection operations require a specification position",
            );
        }
        if self.in_proof && proof::builtin(callee) {
            if found.is_some_and(|i| !self.runtime_accessor(i, callee)) {
                return self.fail("E_PROOF_PURITY", "shadowed proof operation");
            }
            self.reject_type_args(callee, false, type_args)?;
            return self.proof_builtin(callee, args, expected);
        }
        let Some(i) = found else {
            return self.builtin_call(callee, args, type_args);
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
                values.extend(self.scan(a, want.as_ref())?.expr);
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
        if matches!(self.fns.items[i].decl, FnRef::Fn(f) if closure::has_callbacks(f)) {
            return self.static_call(i, args, type_args, expected, span);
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
        let expr = if self.probes.active {
            None
        } else {
            Some(build(
                self.fn_instance(i, solved.type_args, Vec::new())?,
                solved.values,
            ))
        };
        let weak = solved.flexible && mentions_params(ret);
        let ret = self.concretize(ret, &subst, crate_name)?;
        Ok(Walked {
            expr,
            ty: Some(ret),
            template: solved.template,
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
        let ty = self.concrete_here(&type_args[0])?;
        if callee == "mem.copy"
            && self.instantiation_site.is_some()
            && mentions_params(&type_args[0])
            && !self.probes.active
            && !self.is_concrete_copy(&ty)
        {
            return Err(self.missing_bound(
                self.span,
                &format!(
                    "type `{}` does not satisfy `Copy` bound required by `mem.copy`",
                    ty.display()
                ),
            ));
        }
        Ok(vec![ty])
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
        type_template: Option<&Type>,
    ) -> Result<(Vec<Expr>, Slot), String> {
        let spawned = match args.first() {
            Some(target) if callee == "thread.spawn" => self.spawn_argument(target)?,
            _ => None,
        };
        let mut values = Vec::with_capacity(args.len());
        let mut first = None;
        let mut first_template = None;
        for (j, a) in args.iter().enumerate() {
            let want = match (callee, j) {
                ("mem.realloc", _) | ("fmt.float_byte", 1) => Some(Type::I64),
                ("slice.store_u8" | "mem.store_u8", 2) => Some(Type::U8),
                ("slice.set", 2) => element(first.as_ref()),
                ("mem.put", 2) => type_arg.cloned(),
                ("thread.spawn", 1) => spawned.clone(),
                _ => None,
            };
            let t = self.scan(a, want.as_ref())?;
            if j == 0 {
                first = t.ty.clone();
                first_template = t.template.clone();
            }
            values.extend(t.expr);
        }
        let template = match callee {
            "slice.from_array" => {
                element(first_template.as_ref()).map(|e| Type::Slice(Box::new(e)))
            }
            "slice.sub" | "slice.subslice" => first_template,
            "slice.get" => element(first_template.as_ref()),
            "mem.take" | "mem.copy" | "mem.place" => type_template.cloned(),
            "mem.slice" => type_template.map(|t| Type::Slice(Box::new(t.clone()))),
            _ => None,
        };
        let ty = match callee {
            "math.sqrt_f64" => Some(Type::F64),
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
            | "rt.trap" | "atomic.store" | "sync.wait" | "sync.wake_one" | "os.exit" | "hw.out"
            | "hw.mmio_write64" => Some(Type::Unit),
            _ => Some(Type::I64),
        };
        Ok((
            values,
            Slot {
                ty,
                template,
                local: Local::Plain,
            },
        ))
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

    fn binding_ownership(&self, value: &Expr, written: Ownership) -> Ownership {
        if written != Ownership::Copy {
            return written;
        }
        let ExprKind::Call { callee, .. } = &value.kind else {
            return written;
        };
        let Some(i) = self.fns.find(callee, &self.crate_name) else {
            return written;
        };
        match self.fns.items[i].decl {
            FnRef::Fn(f) if matches!(f.ret_ownership, Ownership::View | Ownership::Inout) => {
                f.ret_ownership
            }
            _ => written,
        }
    }

    fn let_types(
        &self,
        written: &Type,
        declared: Option<Type>,
        value: Slot,
    ) -> Result<(Type, Slot), String> {
        if let Some(t) = declared {
            let template = self.template_here(written);
            return Ok((
                t.clone(),
                Slot {
                    local: Local::Plain,
                    ty: Some(t),
                    template,
                },
            ));
        }
        if *written == Type::Infer {
            let var = value.widened();
            let emitted = match &var.ty {
                Some(t) if is_concrete_emittable(t) && contains_non_default_numeric(t) => t.clone(),
                _ => Type::Infer,
            };
            return Ok((emitted, var));
        }
        let want_name = match written {
            Type::Struct(n) | Type::Enum(n) => Some(n.as_str()),
            _ => None,
        };
        let want_tmpl = want_name.and_then(|n| self.find_type(n, &self.crate_name));
        match value.ty.clone() {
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
                Ok((t, value))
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
            let checkpoint = (self.scopes.len(), self.loop_entry.len(), out.len());
            if let Err(issue) = self.emit_statement(&stmts[i..], tail, &mut out) {
                let Some(issues) = self.issues.as_mut() else {
                    return Err(issue);
                };
                if issues.is_empty() && !self.closures.active() {
                    return Err(issue);
                }
                issues.push(issue);
                if matches!(s.kind, StmtKind::Return(_)) {
                    let owner = if self.current.is_empty() {
                        self.closures.context.owner.as_str()
                    } else {
                        self.current.as_str()
                    };
                    let name = owner.rsplit_once("::").map_or(owner, |(_, n)| n);
                    if !name.is_empty() {
                        if let Some(dropped) = self.dropped_returns.as_mut() {
                            dropped.insert(name.to_string());
                        }
                    }
                }
                self.scopes.truncate(checkpoint.0);
                self.loop_entry.truncate(checkpoint.1);
                out.truncate(checkpoint.2);
            }
        }
        self.scopes.pop();
        Ok(out)
    }

    fn emit_statement(
        &mut self,
        remaining: &[Stmt],
        tail: Option<&Type>,
        out: &mut Vec<Stmt>,
    ) -> Result<(), String> {
        let s = &remaining[0];
        if !self.bind_closure(s, out)? {
            let hint = word_hir::statement_hint(remaining, tail, &self.ret_ty).cloned();
            out.push(self.stmt(s, hint.as_ref())?);
        }
        Ok(())
    }

    fn assignment_target(
        &mut self,
        target: &str,
        fields: &[String],
    ) -> Result<(String, Vec<String>, Option<Type>), String> {
        let (alias, fields) = self.projected(target, fields);
        let mut want = self.lookup(target).or_else(|| self.lookup(alias));
        let target = alias.to_owned();
        let fields = fields.to_vec();
        for f in &fields {
            want = match &want {
                Some(t) => self.field_type(t, f)?,
                None => None,
            };
        }
        Ok((target, fields, want))
    }

    fn stmt(&mut self, s: &Stmt, tail: Option<&Type>) -> Result<Stmt, String> {
        self.span = s.span;
        let kind = match &s.kind {
            StmtKind::GhostLet {
                name,
                ty,
                value,
                update,
            } => {
                let saved = std::mem::replace(&mut self.in_proof, true);
                let (name, ty, value) = if *update {
                    let mut parts = name.split('.');
                    let root = parts.next().unwrap();
                    let fields: Vec<_> = parts.map(String::from).collect();
                    let (mut target, path, want) = self.assignment_target(root, &fields)?;
                    for field in path {
                        target.push('.');
                        target.push_str(&field);
                    }
                    (target, Type::Infer, self.rewrite(value, want.as_ref())?)
                } else {
                    let declared = self.annotation(ty)?;
                    let value = self.expr(value, declared.as_ref())?;
                    self.span = s.span;
                    let declared = if *ty == Type::Infer {
                        value.ty.clone()
                    } else {
                        declared
                    };
                    let (ty, slot) = self.let_types(ty, declared, value.slot())?;
                    (self.bind_value(name, slot), ty, value.expr)
                };
                self.in_proof = saved;
                StmtKind::GhostLet {
                    name,
                    ty,
                    value,
                    update: *update,
                }
            }
            StmtKind::Let {
                name,
                ownership,
                ty,
                refinement,
                value,
            } => {
                let mode = self.binding_ownership(value, *ownership);
                let declared = self.annotation(ty)?;
                let value = self.expr(value, declared.as_ref())?;
                self.span = s.span;
                let (ty, mut var) =
                    if *ty == Type::Infer && matches!(mode, Ownership::View | Ownership::Inout) {
                        (Type::Infer, value.slot())
                    } else {
                        self.let_types(ty, declared, value.slot())?
                    };
                var.local = Local::parameter(mode);
                let name = self.bind_value(name, var.clone());
                let mut refinement = refinement.clone();
                if let Some(r) = &mut refinement {
                    self.refinement(r, var)?;
                }
                StmtKind::Let {
                    name,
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
                let (arms, inferred) = self.rewrite_let_match_arms(
                    arms,
                    &scrutinee.slot(),
                    declared.as_ref().or(tail),
                )?;
                self.span = s.span;
                let (ty, mut var) = self.let_types(ty, declared, inferred)?;
                var.local = Local::parameter(*ownership);
                let name = self.bind_value(name, var.clone());
                let mut refinement = refinement.clone();
                if let Some(r) = &mut refinement {
                    self.refinement(r, var)?;
                }
                StmtKind::LetMatch {
                    name,
                    ownership: *ownership,
                    ty,
                    refinement,
                    scrutinee: scrutinee.expr,
                    arms,
                }
            }
            StmtKind::Assign { name, value } => {
                if matches!(self.lookup_local(name), Some(Local::Callback(_))) {
                    return Self::escape(s.span);
                }
                let alias = self.projected(name, &[]).0.to_owned();
                let want = self.lookup(name).or_else(|| self.lookup(&alias));
                StmtKind::Assign {
                    name: alias,
                    value: self.rewrite(value, want.as_ref())?,
                }
            }
            StmtKind::FieldAssign {
                target,
                fields,
                value,
            } => {
                let (target, fields, want) = self.assignment_target(target, fields)?;
                let value = self.rewrite(value, want.as_ref())?;
                if fields.is_empty() {
                    StmtKind::Assign {
                        name: target,
                        value,
                    }
                } else {
                    StmtKind::FieldAssign {
                        target,
                        fields,
                        value,
                    }
                }
            }
            StmtKind::PlaceAssign { target, value } => {
                let target = self.expr(target, None)?;
                StmtKind::PlaceAssign {
                    target: target.expr,
                    value: self.rewrite(value, target.ty.as_ref())?,
                }
            }
            StmtKind::IndexAssign {
                array,
                fields,
                index,
                value,
            } => {
                let alias = self.projected(array, &[]).0.to_owned();
                let mut want = element(self.lookup(array).or_else(|| self.lookup(&alias)).as_ref());
                for field in fields {
                    let Some(ty) = want else { break };
                    want = self.field_type(&ty, field)?;
                }
                StmtKind::IndexAssign {
                    array: alias,
                    fields: fields.clone(),
                    index: self.rewrite(index, Some(&Type::I64))?,
                    value: self.rewrite(value, want.as_ref())?,
                }
            }
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                let cond = self.rewrite(cond, Some(&Type::Bool))?;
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
                    (false, false) => {
                        let mut scopes = then_scopes;
                        closure::merge_spent(&mut scopes, &else_scopes);
                        scopes
                    }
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
                    arms: self.arms(arms, &scrutinee.slot(), None)?,
                    scrutinee: scrutinee.expr,
                }
            }
            StmtKind::While {
                test_prefix,
                cond,
                invariants,
                decreases,
                body,
            } => {
                let entry = self.scopes.clone();
                self.scopes.push(HashMap::new());
                let mut prefix = Vec::new();
                for i in 0..test_prefix.len() {
                    self.emit_statement(&test_prefix[i..], None, &mut prefix)?;
                }
                let test_prefix = prefix;
                let cond = self.rewrite(cond, Some(&Type::Bool))?;
                self.scopes.pop();
                let mut invs = Vec::with_capacity(invariants.len());
                for i in invariants {
                    invs.push(self.contract(i)?);
                }
                let decreases = match decreases {
                    Some(d) => Some(self.proof_expr(d, None)?.expr),
                    None => None,
                };
                let saved = self.scopes.clone();
                let outer = std::mem::replace(&mut self.loop_entry, entry);
                let body = self.block(body, None);
                let entry = std::mem::replace(&mut self.loop_entry, outer);
                let body = body?;
                closure::check_loop(&entry, &self.scopes, s.span)?;
                self.scopes = saved;
                StmtKind::While {
                    test_prefix,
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
            StmtKind::Expr(value) if matches!(&value.kind, ExprKind::Call { callee, .. } if self.proof_call(callee)) => {
                StmtKind::Expr(self.proof_expr(value, tail)?.expr)
            }
            StmtKind::Expr(value) => StmtKind::Expr(self.rewrite(value, tail)?),
            StmtKind::Transition { var, new_state } => {
                let alias = self.projected(var, &[]).0.to_owned();
                self.transition(
                    if self.lookup_local(var).is_some() {
                        var
                    } else {
                        &alias
                    },
                    new_state,
                );
                StmtKind::Transition {
                    var: alias,
                    new_state: new_state.clone(),
                }
            }
            StmtKind::Consume { var } => {
                if matches!(self.lookup_local(var), Some(Local::Callback(_))) {
                    return Self::escape(s.span);
                }
                StmtKind::Consume {
                    var: self.projected(var, &[]).0.to_owned(),
                }
            }
            StmtKind::Continue => {
                closure::check_loop(&self.loop_entry, &self.scopes, s.span)?;
                StmtKind::Continue
            }
            StmtKind::Break => StmtKind::Break,
        };
        Ok(Stmt { kind, span: s.span })
    }

    fn transition(&mut self, var: &str, new_state: &str) {
        if let Some(Slot {
            ty: Some(Type::Resource { state, .. }),
            ..
        }) = self.scopes.iter_mut().rev().find_map(|s| s.get_mut(var))
        {
            *state = new_state.to_string();
        }
    }

    fn arms(
        &mut self,
        arms: &[MatchArm],
        scrutinee: &Slot,
        tail: Option<&Type>,
    ) -> Result<Vec<MatchArm>, String> {
        let saved = self.scopes.clone();
        let mut out = Vec::with_capacity(arms.len());
        let mut surviving: Option<Vec<HashMap<String, Slot>>> = None;
        for arm in arms {
            self.scopes = saved.clone();
            let rewritten = self.arm(arm, scrutinee, tail)?;
            if !stmts_terminate(&rewritten.body) {
                closure::merge_spent(
                    surviving.get_or_insert_with(|| self.scopes.clone()),
                    &self.scopes,
                );
            }
            out.push(rewritten);
        }
        self.scopes = surviving.unwrap_or(saved);
        Ok(out)
    }

    fn rewrite_let_match_arms(
        &mut self,
        arms: &[MatchArm],
        scrutinee: &Slot,
        declared: Option<&Type>,
    ) -> Result<(Vec<MatchArm>, Slot), String> {
        if let Some(exp) = declared {
            let out = self.arms(arms, scrutinee, Some(exp))?;
            return Ok((
                out,
                Slot {
                    local: Local::Plain,
                    ty: Some(exp.clone()),
                    template: None,
                },
            ));
        }
        let saved = self.scopes.clone();
        let mut strong_slot = Slot::default();
        let mut fallback = Slot::default();
        type TailDone = (Stmt, Option<Info>, Vec<HashMap<String, Slot>>);
        struct ArmPass {
            pattern: Option<Expr>,
            binding: Option<String>,
            prefix: Vec<Stmt>,
            after_prefix_scopes: Vec<HashMap<String, Slot>>,
            tail_done: Option<TailDone>,
        }
        let mut passes: Vec<ArmPass> = Vec::with_capacity(arms.len());
        for arm in arms {
            self.scopes = saved.clone();
            self.scopes.push(HashMap::new());
            let pattern = match &arm.pattern {
                Some(p) => Some(self.pattern(p, arm.binding.as_deref(), scrutinee, arm.inout)?),
                None => None,
            };
            let prefix_len = match arm.body.last().map(|s| &s.kind) {
                Some(StmtKind::Expr(_)) => arm.body.len() - 1,
                _ => arm.body.len(),
            };
            let binding = arm
                .binding
                .as_ref()
                .map(|n| self.projected(n, &[]).0.to_owned());
            let mut prefix = Vec::with_capacity(prefix_len);
            for i in 0..prefix_len {
                self.emit_statement(&arm.body[i..], None, &mut prefix)?;
            }
            let after_prefix_scopes = self.scopes.clone();
            let tail_done = if prefix_len < arm.body.len() {
                let last = &arm.body[prefix_len];
                if let StmtKind::Expr(value) = &last.kind {
                    let hint = strong_slot.ty.as_ref();
                    match self.expr(value, hint) {
                        Ok(t) => {
                            if strong_slot.ty.is_none() && !t.weak && t.ty.is_some() {
                                let keep_first_numeric =
                                    fallback.ty.as_ref().is_some_and(Type::is_numeric)
                                        && t.ty.as_ref().is_some_and(Type::is_numeric);
                                if !keep_first_numeric {
                                    strong_slot = t.slot();
                                }
                            } else if fallback.ty.is_none() && t.ty.is_some() {
                                fallback = t.slot();
                            }
                            let info = Info {
                                expr: (),
                                ty: t.ty,
                                template: t.template,
                                weak: t.weak,
                            };
                            let tail_stmt = Stmt {
                                kind: StmtKind::Expr(t.expr),
                                span: last.span,
                            };
                            self.scopes.pop();
                            Some((tail_stmt, Some(info), self.scopes.clone()))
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
                binding,
                prefix,
                after_prefix_scopes,
                tail_done,
            });
        }
        let expected = if strong_slot.ty.is_some() {
            strong_slot
        } else {
            fallback
        };
        let mut out = Vec::with_capacity(arms.len());
        let mut surviving: Option<Vec<HashMap<String, Slot>>> = None;
        for (arm, pass) in arms.iter().zip(passes) {
            let has_tail_expr = matches!(arm.body.last().map(|s| &s.kind), Some(StmtKind::Expr(_)));
            if !has_tail_expr {
                let end_scopes = pass
                    .tail_done
                    .map(|(_, _, sc)| sc)
                    .unwrap_or_else(|| saved.clone());
                if !stmts_terminate(&pass.prefix) {
                    closure::merge_spent(
                        surviving.get_or_insert_with(|| end_scopes.clone()),
                        &end_scopes,
                    );
                }
                out.push(MatchArm {
                    origin: arm.origin,
                    inout: arm.inout,
                    pattern: pass.pattern,
                    binding: pass.binding,
                    body: pass.prefix,
                });
                continue;
            }
            let need_retry = match &pass.tail_done {
                Some((_, Some(t), _)) if !t.weak => false,
                Some((_, Some(t), _)) if expected.ty.is_none() || t.ty == expected.ty => false,
                _ => true,
            };
            if !need_retry {
                let (tail_stmt, _, end_scopes) = pass.tail_done.unwrap();
                let mut body = pass.prefix;
                body.push(tail_stmt);
                if !stmts_terminate(&body) {
                    closure::merge_spent(
                        surviving.get_or_insert_with(|| end_scopes.clone()),
                        &end_scopes,
                    );
                }
                out.push(MatchArm {
                    origin: arm.origin,
                    inout: arm.inout,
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
                let t = self.expr(value, expected.ty.as_ref())?;
                self.scopes.pop();
                let mut body = pass.prefix;
                body.push(Stmt {
                    kind: StmtKind::Expr(t.expr),
                    span: last.span,
                });
                if !stmts_terminate(&body) {
                    closure::merge_spent(
                        surviving.get_or_insert_with(|| self.scopes.clone()),
                        &self.scopes,
                    );
                }
                out.push(MatchArm {
                    origin: arm.origin,
                    inout: arm.inout,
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
        scrutinee: &Slot,
        tail: Option<&Type>,
    ) -> Result<MatchArm, String> {
        self.scopes.push(HashMap::new());
        let pattern = match &arm.pattern {
            Some(p) => Some(self.pattern(p, arm.binding.as_deref(), scrutinee, arm.inout)?),
            None => None,
        };
        let binding = arm
            .binding
            .as_ref()
            .map(|n| self.projected(n, &[]).0.to_owned());
        let mut body = Vec::with_capacity(arm.body.len());
        for i in 0..arm.body.len() {
            self.emit_statement(&arm.body[i..], tail, &mut body)?;
        }
        self.scopes.pop();
        Ok(MatchArm {
            origin: arm.origin,
            inout: arm.inout,
            pattern,
            binding,
            body,
        })
    }

    fn pattern(
        &mut self,
        pattern: &Expr,
        binding: Option<&str>,
        scrutinee: &Slot,
        inout: bool,
    ) -> Result<Expr, String> {
        self.span = pattern.span;
        let ExprKind::EnumVariant {
            enum_name,
            variant,
            payload,
            type_args,
        } = &pattern.kind
        else {
            return self.rewrite(pattern, scrutinee.ty.as_ref());
        };
        let owner = self
            .template_here(&Type::Generic {
                name: enum_name.clone(),
                args: type_args.clone(),
            })
            .or_else(|| scrutinee.template.clone());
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
                let from_scrutinee = match &scrutinee.ty {
                    Some(Type::Enum(n) | Type::Struct(n))
                        if self.instance(n).is_some_and(|x| x.template == i) =>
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
            let template = self.payload_template(owner.as_ref(), variant);
            self.bind_value(
                bound,
                Slot {
                    ty,
                    template,
                    local: if inout {
                        Local::parameter(word_ast::Ownership::Inout)
                    } else {
                        Local::Plain
                    },
                },
            );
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
            StmtKind::Return(_) | StmtKind::Break | StmtKind::Continue => return true,
            StmtKind::Expr(e) => {
                if matches!(&e.kind, ExprKind::Call { callee, .. } if callee == "rt.trap" || callee == "os.exit")
                {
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
            StmtKind::Match { arms, .. } | StmtKind::LetMatch { arms, .. }
                if !arms.is_empty() && arms.iter().all(|a| stmts_terminate(&a.body)) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}
