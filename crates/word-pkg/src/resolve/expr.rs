use std::collections::BTreeSet;

use word_ast::ast::{Expr, ExprKind, Span, Type};

use super::errors::span_error;
use super::stmt::spawn_target_name;
use super::symbols::{mangle, RawSymKind};
use super::types::ResolveCtx;
use crate::{PkgError, PkgErrorCode};

#[derive(Clone, Copy)]
struct ExprEnv<'e> {
    bound_locals: &'e BTreeSet<String>,
    allow_expanded_mangled: bool,
    span: Span,
}

impl<'a> ResolveCtx<'a> {
    pub(super) fn resolve_expr_inner(
        &self,
        expr: &mut Expr,
        bound_locals: &BTreeSet<String>,
        allow_expanded_mangled: bool,
    ) -> Result<(), PkgError> {
        let span = expr.span;
        match &mut expr.kind {
            ExprKind::Int(_)
            | ExprKind::SpecInt(_)
            | ExprKind::RefSubject(_)
            | ExprKind::Float(_)
            | ExprKind::Bool(_)
            | ExprKind::Str(_)
            | ExprKind::Unit => Ok(()),
            ExprKind::Cast(x, ty) => {
                self.resolve_type(ty, span)?;
                self.resolve_expr_inner(x, bound_locals, allow_expanded_mangled)
            }
            ExprKind::Var(name) => {
                self.resolve_var(name, bound_locals, allow_expanded_mangled, span)?;
                if !bound_locals.contains(name)
                    && (self.local.fns.contains_key(name)
                        || self
                            .scope
                            .explicit
                            .get(name)
                            .into_iter()
                            .chain(self.scope.wildcard.get(name))
                            .flatten()
                            .any(|(_, _, kind)| *kind == RawSymKind::Fn))
                {
                    self.resolve_callee(name, span, allow_expanded_mangled)?;
                }
                Ok(())
            }
            ExprKind::BinOp(_, _, _) => {
                let mut stack: Vec<&mut Expr> = vec![expr];
                while let Some(cur) = stack.pop() {
                    if matches!(&cur.kind, ExprKind::BinOp(_, _, _)) {
                        if let ExprKind::BinOp(_, l, r) = &mut cur.kind {
                            stack.push(r.as_mut());
                            stack.push(l.as_mut());
                        }
                    } else {
                        self.resolve_expr_inner(cur, bound_locals, allow_expanded_mangled)?;
                    }
                }
                Ok(())
            }
            ExprKind::UnOp(_, x) | ExprKind::FieldAccess(x, _) => {
                self.resolve_expr_inner(x, bound_locals, allow_expanded_mangled)
            }
            ExprKind::Call {
                callee,
                args,
                type_args,
            } => {
                let env = ExprEnv {
                    bound_locals,
                    allow_expanded_mangled,
                    span,
                };
                self.resolve_call(callee, args, type_args, env)
            }
            ExprKind::ArrayLit(elems) => {
                for e in elems {
                    self.resolve_expr_inner(e, bound_locals, allow_expanded_mangled)?;
                }
                Ok(())
            }
            ExprKind::ArrayRepeat(val, _) => {
                self.resolve_expr_inner(val, bound_locals, allow_expanded_mangled)
            }
            ExprKind::ArrayRepeatConst(val, const_name) => {
                self.resolve_expr_inner(val, bound_locals, allow_expanded_mangled)?;
                let mangled_const = self.resolve_const_name(const_name, span)?;
                let len = self.eval_const_len(&mangled_const, const_name, span)?;
                let resolved_val = val.clone();
                expr.kind = ExprKind::ArrayRepeat(resolved_val, len);
                Ok(())
            }
            ExprKind::Index(arr, idx) => {
                self.resolve_expr_inner(arr, bound_locals, allow_expanded_mangled)?;
                self.resolve_expr_inner(idx, bound_locals, allow_expanded_mangled)
            }
            ExprKind::StructLit {
                name,
                fields,
                type_args,
            } => {
                let env = ExprEnv {
                    bound_locals,
                    allow_expanded_mangled,
                    span,
                };
                self.resolve_struct_lit(name, fields, type_args, env)
            }
            ExprKind::EnumVariant {
                enum_name,
                variant,
                payload,
                type_args,
            } => {
                for t in type_args.iter_mut() {
                    self.resolve_type(t, span)?;
                }
                if let Some(p) = payload {
                    self.resolve_expr_inner(p, bound_locals, allow_expanded_mangled)?;
                }
                let is_bare = payload.is_none() && type_args.is_empty();
                if let Some(kind) = self.resolve_enum_path(
                    enum_name,
                    variant,
                    is_bare,
                    allow_expanded_mangled,
                    span,
                )? {
                    expr.kind = kind;
                }
                Ok(())
            }
            ExprKind::NewResource { name, state } => self.resolve_new_resource(name, state, span),
            ExprKind::MethodCall {
                receiver,
                args,
                type_args,
                ..
            } => {
                self.resolve_expr_inner(receiver, bound_locals, allow_expanded_mangled)?;
                for t in type_args {
                    self.resolve_type(t, span)?;
                }
                for a in args {
                    self.resolve_expr_inner(a, bound_locals, allow_expanded_mangled)?;
                }
                Ok(())
            }
            ExprKind::Quantifier {
                lower,
                upper,
                binder,
                body,
                ..
            } => {
                self.resolve_expr_inner(lower, bound_locals, allow_expanded_mangled)?;
                self.resolve_expr_inner(upper, bound_locals, allow_expanded_mangled)?;
                let mut inner = bound_locals.clone();
                inner.insert(binder.clone());
                self.resolve_expr_inner(body, &inner, allow_expanded_mangled)
            }
            ExprKind::Closure(c) => {
                let mut locals = bound_locals.clone();
                for p in &mut c.params {
                    if let Some(ty) = &mut p.ty {
                        self.resolve_type(ty, p.origin)?;
                    }
                    locals.insert(p.name.clone());
                }
                if let Some(result) = &mut c.result_hint {
                    self.resolve_type(&mut result.ty, c.origin)?;
                }
                match &mut c.body {
                    word_ast::ClosureBody::Expr(e) => {
                        self.resolve_expr_inner(e, &locals, allow_expanded_mangled)
                    }
                    word_ast::ClosureBody::Block(body) => self.resolve_stmts(body, &mut locals),
                }
            }
            ExprKind::Try(x) => self.resolve_expr_inner(x, bound_locals, allow_expanded_mangled),
            ExprKind::IfExpr {
                cond,
                then_body,
                else_body,
            } => {
                self.resolve_expr_inner(cond, bound_locals, allow_expanded_mangled)?;
                let mut then_locals = bound_locals.clone();
                self.resolve_stmts(then_body, &mut then_locals)?;
                let mut else_locals = bound_locals.clone();
                self.resolve_stmts(else_body, &mut else_locals)
            }
            ExprKind::MatchExpr { scrutinee, arms } => {
                self.resolve_expr_inner(scrutinee, bound_locals, allow_expanded_mangled)?;
                for arm in arms {
                    self.resolve_arm(arm, bound_locals, allow_expanded_mangled)?;
                }
                Ok(())
            }
        }
    }

    pub(super) fn resolve_arm(
        &self,
        arm: &mut word_ast::MatchArm,
        locals: &BTreeSet<String>,
        expanded: bool,
    ) -> Result<(), PkgError> {
        let mut inner = locals.clone();
        if let Some(pat) = &mut arm.pattern {
            inner.extend(
                pat.pattern_bindings()
                    .into_iter()
                    .map(|(s, _)| s.to_owned()),
            );
            self.resolve_expr_inner(pat, &inner, expanded)?;
        }
        inner.extend(arm.binding.iter().cloned());
        self.resolve_stmts(&mut arm.body, &mut inner)
    }

    fn resolve_var(
        &self,
        name: &mut String,
        bound_locals: &BTreeSet<String>,
        allow_expanded_mangled: bool,
        span: Span,
    ) -> Result<(), PkgError> {
        if bound_locals.contains(name.as_str()) {
            return Ok(());
        }
        if self.local.consts.contains_key(name.as_str()) {
            *name = mangle(&self.spec.ident, name);
            return Ok(());
        }
        if let Some(entries) = self.scope.explicit.get(name.as_str()) {
            if let Some((dep_crate, orig_sym, _)) =
                entries.iter().find(|(_, _, k)| *k == RawSymKind::Const)
            {
                *name = if dep_crate == &self.spec.name {
                    mangle(&self.spec.ident, orig_sym)
                } else {
                    self.exports[dep_crate].pub_consts[orig_sym].clone()
                };
                return Ok(());
            }
        }
        if let Some(cands) = self.scope.wildcard.get(name.as_str()) {
            let const_cands: Vec<_> = cands
                .iter()
                .filter(|(_, _, k)| *k == RawSymKind::Const)
                .collect();
            if const_cands.len() == 1 {
                let (dep_crate, orig_sym, _) = const_cands[0];
                *name = self.exports[dep_crate].pub_consts[orig_sym].clone();
                return Ok(());
            }
            if const_cands.len() > 1 {
                return Err(span_error(
                    PkgErrorCode::DuplicateSymbol,
                    format!("ambiguous wildcard-imported constant '{}'", name),
                    &self.spec.name,
                    span,
                    self.source_map,
                    "qualify the constant as `crate_name::CONST_NAME`",
                ));
            }
        }
        if let Some(dep_crate) =
            self.find_private_in_wildcards(name, |cat| cat.consts.get(name.as_str()).copied())
        {
            return Err(self.vis_denied(&dep_crate, name, span));
        }
        // Anti-spoofing & crate isolation: NEVER allow accessing a mangled constant from
        // another crate that is private or not in `spec.deps` (and reject direct mangled
        // spoofing outside expanded `pub type` refinements).
        if let Some((owner_crate, orig_name, is_pub)) = self.const_vis.get(name.as_str()) {
            if owner_crate != &self.spec.name {
                self.verify_mangled_crate_access(owner_crate, orig_name, *is_pub, span)?;
                if !allow_expanded_mangled {
                    return Err(span_error(
                        PkgErrorCode::VisibilityDenied,
                        format!(
                            "cannot reference internal mangled constant '{}' directly",
                            name
                        ),
                        &self.spec.name,
                        span,
                        self.source_map,
                        &format!(
                            "use '{}::{}' or `use {}::{};` instead",
                            self.graph.crates[owner_crate].ident,
                            orig_name,
                            self.graph.crates[owner_crate].ident,
                            orig_name
                        ),
                    ));
                }
            }
        }
        Ok(())
    }

    fn resolve_call(
        &self,
        callee: &mut String,
        args: &mut [Expr],
        type_args: &mut [Type],
        env: ExprEnv<'_>,
    ) -> Result<(), PkgError> {
        let ExprEnv {
            bound_locals,
            allow_expanded_mangled,
            span,
        } = env;
        for t in type_args {
            self.resolve_type(t, span)?;
        }
        let mut skip = 0;
        if callee == "thread.spawn" {
            if let Some(first) = args.first_mut() {
                if let Some(mut name) =
                    spawn_target_name(first).filter(|n| !bound_locals.contains(n))
                {
                    self.resolve_callee(&mut name, first.span, allow_expanded_mangled)?;
                    first.kind = ExprKind::Var(name);
                    skip = 1;
                }
            }
        }
        let local = bound_locals.contains(callee.as_str())
            || callee
                .split_once('.')
                .is_some_and(|(receiver, _)| bound_locals.contains(receiver));
        if !local
            && !word_hash::is_builtin_callee(callee)
            && !(self.proof && word_ast::SpecRead::runtime_alias(callee).is_some())
        {
            self.resolve_callee(callee, span, allow_expanded_mangled)?;
        }
        let ctx = if !local && (callee == "assert" || self.lemmas.contains(callee)) {
            self.in_proof()
        } else {
            *self
        };
        for a in args.iter_mut().skip(skip) {
            ctx.resolve_expr_inner(a, bound_locals, allow_expanded_mangled)?;
        }
        Ok(())
    }

    fn resolve_struct_lit(
        &self,
        name: &mut String,
        fields: &mut [(String, Expr)],
        type_args: &mut [Type],
        env: ExprEnv<'_>,
    ) -> Result<(), PkgError> {
        let ExprEnv {
            bound_locals,
            allow_expanded_mangled,
            span,
        } = env;
        for t in type_args {
            self.resolve_type(t, span)?;
        }
        for (_, v) in fields {
            self.resolve_expr_inner(v, bound_locals, allow_expanded_mangled)?;
        }
        if allow_expanded_mangled && !self.local.has_type_name(name.as_str()) {
            if let Some((owner_crate, orig_name, is_pub, RawSymKind::Struct)) =
                self.type_vis.get(name.as_str())
            {
                self.verify_mangled_crate_access(owner_crate, orig_name, *is_pub, span)?;
                return Ok(());
            }
        }
        let resolved_ty = self.resolve_type_name(name, span)?;
        match resolved_ty {
            Type::Struct(mangled) => {
                if let Some((owner_crate, orig_name, is_pub, _)) = self.type_vis.get(&mangled) {
                    self.verify_mangled_crate_access(owner_crate, orig_name, *is_pub, span)?;
                }
                *name = mangled;
                Ok(())
            }
            _ => Err(span_error(
                PkgErrorCode::UnresolvedSymbol,
                format!("'{}' is not a struct", name),
                &self.spec.name,
                span,
                self.source_map,
                "struct literal must refer to a struct type",
            )),
        }
    }

    fn resolve_new_resource(
        &self,
        name: &mut String,
        state: &str,
        span: Span,
    ) -> Result<(), PkgError> {
        let (mangled, states) = self.resolve_resource_name(name, span)?;
        if !states.contains(state) {
            return Err(span_error(
                PkgErrorCode::UnresolvedSymbol,
                format!("unknown state '{}' for resource '{}'", state, name),
                &self.spec.name,
                span,
                self.source_map,
                &format!(
                    "valid states: {}",
                    states.iter().cloned().collect::<Vec<_>>().join(", ")
                ),
            ));
        }
        *name = mangled;
        Ok(())
    }
}
