use std::collections::BTreeSet;

use word_ast::ast::{Expr, ExprKind, Span, Type};

use super::errors::span_error;
use super::pub_vis::PubItem;
use crate::manifest::CrateKind;
use crate::{PkgError, PkgErrorCode};

impl PubItem<'_> {
    pub(super) fn check_expr(
        &self,
        expr: &Expr,
        bound_locals: &BTreeSet<String>,
        span: Span,
    ) -> Result<(), PkgError> {
        let err_span = if expr.span.line > 0 { expr.span } else { span };
        let type_refs: Vec<&Type> = match &expr.kind {
            ExprKind::Cast(_, ty) => vec![ty],
            ExprKind::Call { type_args, .. }
            | ExprKind::MethodCall { type_args, .. }
            | ExprKind::StructLit { type_args, .. }
            | ExprKind::EnumVariant { type_args, .. } => type_args.iter().collect(),
            _ => Vec::new(),
        };
        for ty in type_refs {
            self.check_type(ty, err_span)?;
        }
        match &expr.kind {
            ExprKind::Cast(x, _) => self.check_expr(x, bound_locals, err_span),
            ExprKind::Int(_)
            | ExprKind::SpecInt(_)
            | ExprKind::RefSubject(_)
            | ExprKind::Float(_)
            | ExprKind::Bool(_)
            | ExprKind::Str(_)
            | ExprKind::Unit => Ok(()),
            ExprKind::Var(name) => self.check_var(name, bound_locals, err_span),
            ExprKind::BinOp(_, _, _) => {
                let mut stack = vec![expr];
                while let Some(cur) = stack.pop() {
                    if let ExprKind::BinOp(_, l, r) = &cur.kind {
                        stack.push(r);
                        stack.push(l);
                    } else {
                        self.check_expr(cur, bound_locals, err_span)?;
                    }
                }
                Ok(())
            }
            ExprKind::UnOp(_, x) | ExprKind::FieldAccess(x, _) => {
                self.check_expr(x, bound_locals, err_span)
            }
            ExprKind::Call { callee, args, .. } => {
                self.check_call(callee, args, bound_locals, err_span)
            }
            ExprKind::ArrayLit(elems) => {
                for e in elems {
                    self.check_expr(e, bound_locals, err_span)?;
                }
                Ok(())
            }
            ExprKind::ArrayRepeat(val, _) => self.check_expr(val, bound_locals, err_span),
            ExprKind::ArrayRepeatConst(val, const_name) => {
                self.check_expr(val, bound_locals, err_span)?;
                self.check_repeat_const(const_name, err_span)
            }
            ExprKind::Index(arr, idx) => {
                self.check_expr(arr, bound_locals, err_span)?;
                self.check_expr(idx, bound_locals, err_span)
            }
            ExprKind::StructLit { name, fields, .. } => {
                self.check_struct_lit(name, fields, bound_locals, err_span)
            }
            ExprKind::EnumVariant {
                enum_name, payload, ..
            } => self.check_enum_variant(enum_name, payload.as_deref(), bound_locals, err_span),
            ExprKind::NewResource { name, .. } => self.check_new_resource(name, err_span),
            ExprKind::MethodCall {
                receiver,
                method: _,
                args,
                ..
            } => {
                self.check_expr(receiver, bound_locals, err_span)?;
                for a in args {
                    self.check_expr(a, bound_locals, err_span)?;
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
                self.check_expr(lower, bound_locals, err_span)?;
                self.check_expr(upper, bound_locals, err_span)?;
                let mut inner = bound_locals.clone();
                inner.insert(binder.clone());
                self.check_expr(body, &inner, err_span)
            }
            ExprKind::Closure(c) => {
                let mut locals = bound_locals.clone();
                for p in &c.params {
                    if let Some(ty) = &p.ty {
                        self.check_type(ty, p.origin)?;
                    }
                    locals.insert(p.name.clone());
                }
                if let Some(result) = &c.result_hint {
                    self.check_type(&result.ty, c.origin)?;
                }
                match &c.body {
                    word_ast::ClosureBody::Expr(e) => self.check_expr(e, &locals, err_span),
                    word_ast::ClosureBody::Block(body) => {
                        self.check_stmts(body, &mut locals, err_span)
                    }
                }
            }
            ExprKind::Try(x) => self.check_expr(x, bound_locals, err_span),
            ExprKind::IfExpr {
                cond,
                then_body,
                else_body,
            } => {
                self.check_expr(cond, bound_locals, err_span)?;
                let mut tl = bound_locals.clone();
                self.check_stmts(then_body, &mut tl, err_span)?;
                let mut el = bound_locals.clone();
                self.check_stmts(else_body, &mut el, err_span)
            }
            ExprKind::MatchExpr { scrutinee, arms } => {
                self.check_expr(scrutinee, bound_locals, err_span)?;
                for arm in arms {
                    if let Some(pat) = &arm.pattern {
                        self.check_expr(pat, bound_locals, err_span)?;
                    }
                    let mut al = bound_locals.clone();
                    if let Some(bind) = &arm.binding {
                        al.insert(bind.clone());
                    }
                    self.check_stmts(&arm.body, &mut al, err_span)?;
                }
                Ok(())
            }
        }
    }

    fn check_var(
        &self,
        name: &str,
        bound_locals: &BTreeSet<String>,
        err_span: Span,
    ) -> Result<(), PkgError> {
        let PubItem {
            name: pub_item_name,
            kind: pub_item_kind,
            spec,
            const_vis,
            source_map,
            ..
        } = *self;
        if bound_locals.contains(name) {
            return Ok(());
        }
        if let Some((owner_crate, orig_name, is_pub)) = const_vis.get(name) {
            if !is_pub {
                return Err(span_error(
                    PkgErrorCode::PrivateInPublic,
                    format!(
                        "public {} '{}' references private const '{}' from crate '{}'",
                        pub_item_kind, pub_item_name, orig_name, owner_crate
                    ),
                    &spec.name,
                    err_span,
                    source_map,
                    &format!(
                        "mark const '{}' as `pub` in crate '{}' or make '{}' private",
                        orig_name, owner_crate, pub_item_name
                    ),
                ));
            }
        }
        Ok(())
    }

    fn check_call(
        &self,
        callee: &str,
        args: &[Expr],
        bound_locals: &BTreeSet<String>,
        err_span: Span,
    ) -> Result<(), PkgError> {
        let PubItem {
            name: pub_item_name,
            kind: pub_item_kind,
            spec,
            local,
            fn_vis,
            source_map,
            ..
        } = *self;
        for a in args {
            self.check_expr(a, bound_locals, err_span)?;
        }
        if bound_locals.contains(callee) {
            return Ok(());
        }
        if local.raw_fns.contains(callee) && local.fns.get(callee) == Some(&false) {
            return Err(span_error(
                PkgErrorCode::PrivateInPublic,
                format!(
                    "public {} '{}' references private fn '{}' from crate '{}'",
                    pub_item_kind, pub_item_name, callee, spec.name
                ),
                &spec.name,
                err_span,
                source_map,
                &format!(
                    "mark fn '{}' as `pub` or make '{}' private",
                    callee, pub_item_name
                ),
            ));
        }
        if !word_hash::is_builtin_callee(callee) {
            if callee == "main" && spec.kind == CrateKind::Bin {
                if let Some(&is_pub) = local.fns.get("main") {
                    if !is_pub {
                        return Err(span_error(
                            PkgErrorCode::PrivateInPublic,
                            format!(
                                "public {} '{}' references private fn 'main' from crate '{}'",
                                pub_item_kind, pub_item_name, spec.name
                            ),
                            &spec.name,
                            err_span,
                            source_map,
                            &format!(
                                "mark fn 'main' as `pub` in crate '{}' or make '{}' private",
                                spec.name, pub_item_name
                            ),
                        ));
                    }
                }
            } else if let Some((owner_crate, orig_name, is_pub)) = fn_vis.get(callee) {
                if !is_pub {
                    return Err(span_error(
                        PkgErrorCode::PrivateInPublic,
                        format!(
                            "public {} '{}' references private fn '{}' from crate '{}'",
                            pub_item_kind, pub_item_name, orig_name, owner_crate
                        ),
                        &spec.name,
                        err_span,
                        source_map,
                        &format!(
                            "mark fn '{}' as `pub` in crate '{}' or make '{}' private",
                            orig_name, owner_crate, pub_item_name
                        ),
                    ));
                }
            }
        }
        Ok(())
    }

    fn check_struct_lit(
        &self,
        name: &str,
        fields: &[(String, Expr)],
        bound_locals: &BTreeSet<String>,
        err_span: Span,
    ) -> Result<(), PkgError> {
        let PubItem {
            name: pub_item_name,
            kind: pub_item_kind,
            spec,
            type_vis,
            source_map,
            ..
        } = *self;
        if let Some((owner_crate, orig_name, is_pub, _)) = type_vis.get(name) {
            if !is_pub {
                return Err(span_error(
                    PkgErrorCode::PrivateInPublic,
                    format!(
                        "public {} '{}' references private struct '{}' from crate '{}'",
                        pub_item_kind, pub_item_name, orig_name, owner_crate
                    ),
                    &spec.name,
                    err_span,
                    source_map,
                    &format!(
                        "mark struct '{}' as `pub` in crate '{}' or make '{}' private",
                        orig_name, owner_crate, pub_item_name
                    ),
                ));
            }
        }
        for (_, v) in fields {
            self.check_expr(v, bound_locals, err_span)?;
        }
        Ok(())
    }

    fn check_enum_variant(
        &self,
        enum_name: &str,
        payload: Option<&Expr>,
        bound_locals: &BTreeSet<String>,
        err_span: Span,
    ) -> Result<(), PkgError> {
        let PubItem {
            name: pub_item_name,
            kind: pub_item_kind,
            spec,
            type_vis,
            source_map,
            ..
        } = *self;
        if let Some((owner_crate, orig_name, is_pub, _)) = type_vis.get(enum_name) {
            if !is_pub {
                return Err(span_error(
                    PkgErrorCode::PrivateInPublic,
                    format!(
                        "public {} '{}' references private enum '{}' from crate '{}'",
                        pub_item_kind, pub_item_name, orig_name, owner_crate
                    ),
                    &spec.name,
                    err_span,
                    source_map,
                    &format!(
                        "mark enum '{}' as `pub` in crate '{}' or make '{}' private",
                        orig_name, owner_crate, pub_item_name
                    ),
                ));
            }
        }
        if let Some(p) = payload {
            self.check_expr(p, bound_locals, err_span)?;
        }
        Ok(())
    }

    fn check_new_resource(&self, name: &str, err_span: Span) -> Result<(), PkgError> {
        let PubItem {
            name: pub_item_name,
            kind: pub_item_kind,
            spec,
            type_vis,
            source_map,
            ..
        } = *self;
        if let Some((owner_crate, orig_name, is_pub, _)) = type_vis.get(name) {
            if !is_pub {
                return Err(span_error(
                    PkgErrorCode::PrivateInPublic,
                    format!(
                        "public {} '{}' references private resource '{}' from crate '{}'",
                        pub_item_kind, pub_item_name, orig_name, owner_crate
                    ),
                    &spec.name,
                    err_span,
                    source_map,
                    &format!(
                        "mark resource '{}' as `pub` in crate '{}' or make '{}' private",
                        orig_name, owner_crate, pub_item_name
                    ),
                ));
            }
        }
        Ok(())
    }

    fn check_repeat_const(&self, const_name: &str, err_span: Span) -> Result<(), PkgError> {
        let PubItem {
            name: pub_item_name,
            kind: pub_item_kind,
            spec,
            const_vis,
            source_map,
            ..
        } = *self;
        if let Some((owner_crate, orig_name, is_pub)) = const_vis.get(const_name) {
            if !is_pub {
                return Err(span_error(
                    PkgErrorCode::PrivateInPublic,
                    format!(
                        "public {} '{}' references private const '{}' from crate '{}'",
                        pub_item_kind, pub_item_name, orig_name, owner_crate
                    ),
                    &spec.name,
                    err_span,
                    source_map,
                    &format!(
                        "mark const '{}' as `pub` in crate '{}' or make '{}' private",
                        orig_name, owner_crate, pub_item_name
                    ),
                ));
            }
        }
        Ok(())
    }
}
