use std::collections::BTreeSet;
use word_ast::ast::*;
use word_smt::LinExpr;

use crate::state::{ExprInfo, ResourceStatus, VerifyState};
use crate::summary::{field_path, field_root};
use crate::UnitCx;

pub(crate) const THREAD: &str = "Thread";
const DEPTH_LIMIT: usize = 24;

fn running() -> Type {
    Type::Resource {
        name: THREAD.to_string(),
        state: "Running".to_string(),
    }
}

impl<'a> UnitCx<'_, 'a> {
    fn thread_error(
        &mut self,
        f: &FnDecl,
        code: &'static str,
        span: &Span,
        message: String,
        hint: &str,
    ) {
        self.emit_fn_diag(f, code, span, message, None, hint.to_string());
    }

    fn may_borrow(&self, crate_name: &str, ty: &Type, depth: usize) -> bool {
        if depth > DEPTH_LIMIT || matches!(ty, Type::Slice(_)) {
            return true;
        }
        if let Type::Struct(n) | Type::Enum(n) = ty {
            let instance_of_slice = n.contains("__slice_")
                && (self
                    .types
                    .struct_decl(crate_name, n)
                    .is_some_and(|s| s.mono_origin.is_some())
                    || self
                        .types
                        .enum_decl(crate_name, n)
                        .is_some_and(|e| e.mono_origin.is_some()));
            if instance_of_slice {
                return true;
            }
        }
        self.types
            .members(crate_name, ty)
            .iter()
            .any(|m| self.may_borrow(crate_name, m, depth + 1))
    }

    pub(crate) fn verify_spawn(
        &mut self,
        f: &FnDecl,
        expr: &Expr,
        args: &[Expr],
        st: &mut VerifyState,
    ) -> ExprInfo {
        let result = ExprInfo::with_ty(running());
        self.check_target(f, "thread.spawn", &expr.span);
        for eff in ["thread", "mem"] {
            self.require_effect(f, eff, "thread.spawn", &expr.span);
        }
        let [target, arg] = args else {
            let message = "`thread.spawn` expects a function name and one argument".to_string();
            self.thread_error(
                f,
                "E_ARITY_MISMATCH",
                &expr.span,
                message,
                "write `thread.spawn(worker, job)`",
            );
            return result;
        };
        let name = match &target.kind {
            ExprKind::Var(n) if !st.var_types.contains_key(n) => n.clone(),
            _ => {
                let message = "`thread.spawn` needs the bare name of a function".to_string();
                self.thread_error(
                    f,
                    "E_THREAD_TARGET",
                    &target.span,
                    message,
                    "pass a top-level function",
                );
                return result;
            }
        };
        let Some(sig) = self.resolve_callee_sig(f, &name) else {
            let message = format!("`thread.spawn`: unknown function `{}`", name);
            self.thread_error(
                f,
                "E_THREAD_TARGET",
                &target.span,
                message,
                "pass a top-level function",
            );
            return result;
        };
        let external =
            sig.is_extern_c || self.program.extern_fns.iter().any(|e| e.name == sig.name);
        let shape = match sig.params.as_slice() {
            [p] => {
                p.ownership == Ownership::Own
                    || p.ownership == Ownership::Copy && (p.ty.is_numeric() || p.ty == Type::Bool)
            }
            _ => false,
        };
        if external
            || !shape
            || sig.mono_origin.is_some()
            || !sig.type_params.is_empty()
            || sig.ret_ownership != Ownership::Copy
            || sig.ret_ty != Type::I64
        {
            let message = format!(
                "`thread.spawn`: `{}` must be a plain function with one `own` or scalar parameter returning i64",
                name
            );
            self.thread_error(
                f,
                "E_THREAD_TARGET",
                &target.span,
                message,
                "wrap the work in such a function",
            );
            return result;
        }
        if sig.effects.iter().any(|e| e == "diverge") && !f.effects.iter().any(|e| e == "diverge") {
            self.require_effect(f, "diverge", "thread.spawn", &expr.span);
            return result;
        }

        let mut mutated = BTreeSet::new();
        self.collect_expr_mutated_structs(
            f,
            arg,
            crate::hir_view::child(self.facts.expr, 1),
            &mut mutated,
        );
        if !mutated.is_empty() {
            let message = format!(
                "`thread.spawn` argument `{}` mutates its operands",
                arg.to_source()
            );
            self.thread_error(
                f,
                "E_ALIAS_CONFLICT",
                &arg.span,
                message,
                "bind the value with `let` first",
            );
        }

        let param_ty = self.resolve_type(
            &sig.params[0].ty,
            &sig.name,
            &sig.crate_name,
            &sig.params[0].span,
        );
        let root = field_root(arg);
        let borrowed_root = root.is_some_and(|r| {
            let borrowed = st.var_ownership.get(r) == Some(&Ownership::View)
                || f.params
                    .iter()
                    .any(|p| p.name == r && p.ownership == Ownership::Inout);
            let scalar_field = !matches!(arg.kind, ExprKind::Var(_))
                && (param_ty.is_numeric() || param_ty == Type::Bool);
            borrowed && !scalar_field
        });
        let projected = self.projection_kind(f, arg).is_some();
        if borrowed_root || projected || self.may_borrow(&f.crate_name, &param_ty, 0) {
            let message = format!(
                "`thread.spawn`: `{}` would carry a borrow into another thread",
                arg.to_source()
            );
            self.thread_error(
                f,
                "E_THREAD_BORROW",
                &arg.span,
                message,
                "move an owned value into the thread",
            );
        }

        let mut probe = st.clone();
        let info = self.with_child(1, |cx| cx.verify_value(f, arg, &param_ty, &mut probe));
        let target = self.callee_of(f, None, &name);
        self.judge_user_call(
            &crate::call::CallCx {
                f,
                expr,
                callee: &name,
                args: std::slice::from_ref(arg),
                type_args: &[],
                arg_infos: std::slice::from_ref(&info),
                arg_lins: std::slice::from_ref(&info.lin),
                target: &target,
            },
            &mut probe,
        );
        st.linear_state = probe.linear_state;
        st.freed_bufs = probe.freed_bufs;
        st.freed_slices = probe.freed_slices;
        st.buf_caps = probe.buf_caps;
        st.ssa_counter = probe.ssa_counter;
        st.proven_obligations = probe.proven_obligations;
        st.eliminated_bounds_checks = probe.eliminated_bounds_checks;
        st.eliminated_div_checks = probe.eliminated_div_checks;
        self.consume_stored_linear(f, st, &param_ty, arg);
        result
    }

    pub(crate) fn verify_join(
        &mut self,
        f: &FnDecl,
        expr: &Expr,
        callee: &str,
        args: &[Expr],
        st: &mut VerifyState,
    ) -> ExprInfo {
        self.check_target(f, callee, &expr.span);
        self.require_effect(f, "thread", callee, &expr.span);
        let value = st.fresh("join");
        st.assume_i64_range(&value);
        let result = ExprInfo::with_lin(LinExpr::var(value), Type::I64);
        let [handle] = args else {
            let message = format!("`{callee}` expects one `Thread`");
            self.thread_error(
                f,
                "E_ARITY_MISMATCH",
                &expr.span,
                message,
                &format!("write `{callee}(t)`"),
            );
            return result;
        };
        if callee == "thread.wait" {
            if field_path(handle).is_none() {
                self.thread_error(
                    f,
                    "E_RESOURCE_LEAK",
                    &handle.span,
                    "`thread.wait` requires a named handle or field".to_string(),
                    "bind the thread and consume it later with `thread.join`",
                );
            }
        } else if matches!(handle.kind, ExprKind::FieldAccess(..) | ExprKind::Index(..))
            && field_path(handle).is_none_or(|p| !st.linear_state.contains_key(&p))
        {
            let message = format!(
                "`thread.join` cannot move `{}` out of its owner",
                handle.to_source()
            );
            self.thread_error(
                f,
                "E_PARTIAL_MOVE",
                &handle.span,
                message,
                "join it inside the owner's `drop`",
            );
        }
        let info = self.with_child(0, |cx| cx.verify_expr_info(f, handle, st));
        if info.ty != Some(running()) {
            let message = format!(
                "`{callee}` expects a `Thread@Running`, got `{}`",
                handle.to_source()
            );
            self.thread_error(
                f,
                "E_TYPE_MISMATCH",
                &handle.span,
                message,
                "pass the value returned by `thread.spawn`",
            );
            return result;
        }
        if callee == "thread.wait" {
            return result;
        }
        if let ExprKind::Var(name) = &handle.kind {
            match st.linear_state.get(name).cloned() {
                Some((rname, Ownership::Own, ResourceStatus::Live(_))) => {
                    st.linear_state.insert(
                        name.clone(),
                        (
                            rname,
                            Ownership::Own,
                            ResourceStatus::Consumed(handle.span.line),
                        ),
                    );
                }
                Some((_, Ownership::Own, _)) => {}
                _ => {
                    let message = format!(
                        "`thread.join`: `{}` is borrowed and cannot be joined here",
                        name
                    );
                    self.thread_error(
                        f,
                        "E_VIEW_MOVE",
                        &handle.span,
                        message,
                        "take the thread as `own`",
                    );
                }
            }
        }
        result
    }
}
