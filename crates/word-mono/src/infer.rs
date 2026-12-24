use std::collections::HashMap;

use word_ast::ast::{Expr, ExprKind, Span, Type};

use crate::mono::{Mono, TypeDecl};
use crate::subst::{all_bound, mentions_params, Subst};
use crate::walk::Info;

#[derive(Debug, Clone, Default)]
pub(crate) struct Bindings {
    map: HashMap<String, (Type, bool)>,
}

impl Bindings {
    fn is_bound(&self, name: &str) -> bool {
        self.map.contains_key(name)
    }

    fn lock(&mut self, name: &str, ty: Type) {
        self.map.insert(name.to_string(), (ty, true));
    }

    fn lock_all(&mut self) {
        for slot in self.map.values_mut() {
            slot.1 = true;
        }
    }

    fn bind(&mut self, name: &str, ty: &Type, top: bool) -> Result<(), (Type, Type)> {
        let Some((old, locked)) = self.map.get(name) else {
            self.map.insert(name.to_string(), (ty.clone(), false));
            return Ok(());
        };
        if *locked || old == ty {
            return Ok(());
        }
        let numeric = top && old.is_numeric() && ty.is_numeric();
        if numeric && ty.can_widen_to(old) {
            return Ok(());
        }
        if numeric && old.can_widen_to(ty) {
            self.map.insert(name.to_string(), (ty.clone(), false));
            return Ok(());
        }
        Err((old.clone(), ty.clone()))
    }

    fn subst(&self) -> Subst {
        self.map
            .iter()
            .map(|(k, (t, _))| (k.clone(), t.clone()))
            .collect()
    }
}

pub(crate) struct Solved {
    pub type_args: Vec<Type>,
    pub values: Vec<Expr>,
    pub flexible: bool,
}

pub(crate) struct Goal<'e> {
    pub what: String,
    pub params: Vec<String>,
    pub ret: Type,
    pub crate_name: String,
    pub args: Vec<(Type, &'e Expr)>,
    pub explicit: &'e [Type],
    pub span: Span,
}

fn is_literal(e: &Expr) -> bool {
    let mut stack = vec![e];
    while let Some(cur) = stack.pop() {
        match &cur.kind {
            ExprKind::Int(_) | ExprKind::Float(_) => {}
            ExprKind::UnOp(_, inner) => stack.push(inner),
            ExprKind::BinOp(_, l, r) => {
                stack.push(r);
                stack.push(l);
            }
            _ => return false,
        }
    }
    true
}

impl Mono<'_> {
    fn unify(
        &self,
        pattern: &Type,
        actual: &Type,
        crate_name: &str,
        b: &mut Bindings,
        top: bool,
    ) -> Result<(), (Type, Type)> {
        match (pattern, actual) {
            (Type::TypeParam(p), _) => b.bind(p, actual, top),
            (Type::Array(p, _) | Type::NamedArray(p, _), Type::Array(a, _))
            | (Type::Array(p, _) | Type::NamedArray(p, _), Type::NamedArray(a, _))
            | (Type::Slice(p), Type::Slice(a)) => self.unify(p, a, crate_name, b, false),
            (Type::Generic { name, args }, Type::Struct(n) | Type::Enum(n)) => {
                let Some(inst) = self.instance(n) else {
                    return Ok(());
                };
                if self.find_type(name, crate_name) != Some(inst.template) {
                    return Ok(());
                }
                for (p, a) in args.iter().zip(inst.args.clone().iter()) {
                    self.unify(p, a, crate_name, b, false)?;
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }

    fn unify_expected(&self, goal: &Goal, expected: Option<&Type>, b: &mut Bindings) -> bool {
        let Some(expected) = expected else {
            return false;
        };
        let mut trial = b.clone();
        if self
            .unify(&goal.ret, expected, &goal.crate_name, &mut trial, true)
            .is_ok()
        {
            trial.lock_all();
            let learned = !trial.map.is_empty();
            *b = trial;
            return learned;
        }
        false
    }

    fn unify_arg(
        &self,
        goal: &Goal,
        pattern: &Type,
        actual: &Type,
        span: Span,
        b: &mut Bindings,
    ) -> Result<(), String> {
        self.unify(pattern, actual, &goal.crate_name, b, true)
            .map_err(|(old, new)| {
                Self::error(
                    span,
                    "E_MONO_INFER",
                    &format!(
                        "conflicting type arguments for {}: '{}' vs '{}'",
                        goal.what,
                        old.display(),
                        new.display()
                    ),
                )
            })
    }

    fn known_expectation(
        &mut self,
        goal: &Goal,
        pattern: &Type,
        b: &Bindings,
    ) -> Result<Option<Type>, String> {
        if !all_bound(pattern, &|p| b.is_bound(p)) {
            return Ok(None);
        }
        self.concretize(pattern, &b.subst(), &goal.crate_name)
            .map(Some)
    }

    pub(crate) fn solve(&mut self, goal: &Goal, expected: Option<&Type>) -> Result<Solved, String> {
        let mut firm = !goal.explicit.is_empty() || goal.args.is_empty();
        let mut b = Bindings::default();
        if !goal.explicit.is_empty() {
            if goal.explicit.len() != goal.params.len() {
                return Err(Self::error(
                    goal.span,
                    "E_MONO_ARITY",
                    &format!(
                        "{} expects {} type argument(s), got {}",
                        goal.what,
                        goal.params.len(),
                        goal.explicit.len()
                    ),
                ));
            }
            for (p, t) in goal.params.iter().zip(goal.explicit) {
                let t = self.concrete_here(t)?;
                b.lock(p, t);
            }
        }
        let nominal = matches!(goal.ret, Type::Generic { .. });
        if nominal {
            firm |= self.unify_expected(goal, expected, &mut b);
        }

        let mut probes: Vec<Option<(Info, Option<Type>)>> = vec![None; goal.args.len()];
        let mut deferred: Vec<Option<String>> = goal.args.iter().map(|_| None).collect();
        for (i, (pattern, arg)) in goal.args.iter().enumerate() {
            if !mentions_params(pattern) || is_literal(arg) {
                continue;
            }
            let want = self.known_expectation(goal, pattern, &b)?;
            match self.probe(arg, want.as_ref()) {
                Ok(typed) => {
                    if !typed.weak {
                        if let Some(ty) = &typed.ty {
                            self.unify_arg(goal, pattern, ty, arg.span, &mut b)?;
                            firm = true;
                        }
                    }
                    probes[i] = Some((typed, want));
                }
                Err(e) if want.is_none() && e.contains("E_MONO_INFER") => deferred[i] = Some(e),
                Err(e) => return Err(e),
            }
        }

        if !nominal && goal.params.iter().any(|p| !b.is_bound(p)) {
            firm |= self.unify_expected(goal, expected, &mut b);
        }

        for (i, (pattern, arg)) in goal.args.iter().enumerate() {
            if !mentions_params(pattern) {
                continue;
            }
            if all_bound(pattern, &|p| b.is_bound(p)) {
                continue;
            }
            if let Some(e) = deferred[i].take() {
                return Err(e);
            }
            let (typed, hint) = match probes[i].take() {
                Some(t) => t,
                None => (self.probe(arg, None)?, None),
            };
            if let Some(ty) = &typed.ty {
                self.unify_arg(goal, pattern, ty, arg.span, &mut b)?;
                firm |= !typed.weak;
            }
            probes[i] = Some((typed, hint));
        }

        let mut args = Vec::with_capacity(goal.params.len());
        for p in &goal.params {
            let Some((t, _)) = b.map.get(p) else {
                return Err(Self::error(
                    goal.span,
                    "E_MONO_INFER",
                    &format!(
                        "cannot infer type argument '{}' of {}; add explicit type arguments",
                        p, goal.what
                    ),
                ));
            };
            args.push(t.clone());
        }

        let subst = b.subst();
        let mut exprs = Vec::with_capacity(goal.args.len());
        for (i, (pattern, arg)) in goal.args.iter().enumerate() {
            let want = self.concretize(pattern, &subst, &goal.crate_name)?;
            let want = Some(want).filter(|t| *t != Type::Infer);
            let hint = match &probes[i] {
                Some((t, hint)) if t.ty == want || (!t.weak && !self.needs_context(arg)) => {
                    hint.as_ref()
                }
                _ => want.as_ref(),
            };
            let typed = self.scan(arg, hint)?;
            let float_literal = typed.weak && typed.ty.as_ref().is_some_and(Type::is_float);
            if let Some(w) = want.filter(|w| float_literal && !w.is_float()) {
                if mentions_params(pattern) {
                    return Err(Self::error(
                        arg.span,
                        "E_MONO_INFER",
                        &format!(
                            "float literal conflicts with type argument '{}' of {}",
                            w.display(),
                            goal.what
                        ),
                    ));
                }
            }
            exprs.extend(typed.expr);
        }
        Ok(Solved {
            type_args: args,
            values: exprs,
            flexible: !firm,
        })
    }

    pub(crate) fn needs_context(&self, e: &Expr) -> bool {
        match &e.kind {
            ExprKind::EnumVariant {
                enum_name,
                payload: None,
                type_args,
                ..
            } => {
                type_args.is_empty()
                    && self.find_type(enum_name, &self.crate_name).is_some_and(|i| {
                        matches!(self.types.items[i].decl, TypeDecl::Enum(d) if !d.type_params.is_empty())
                    })
            }
            ExprKind::Call {
                callee,
                args,
                type_args,
            } => {
                args.is_empty()
                    && type_args.is_empty()
                    && self.is_generic_fn(callee, &self.crate_name)
            }
            _ => false,
        }
    }
}
