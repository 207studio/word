use crate::call::CallCx;
use crate::confirm::Term;
use crate::smt_bridge::Obligation;
use crate::state::{ExprInfo, VerifyState};
use crate::{UnitCx, MAX_SLICE_LEN};
use word_ast::ast::*;
use word_smt::{Formula, LinExpr};

impl<'a> UnitCx<'_, 'a> {
    pub(crate) fn judge_mem_call(&mut self, cx: &CallCx<'_>, st: &mut VerifyState) -> ExprInfo {
        let CallCx {
            f,
            expr,
            callee,
            args,
            arg_lins,
            ..
        } = *cx;
        if callee.starts_with("mem.store") || callee == "mem.free" {
            self.invalidate_cells(st);
        }
        if callee == "mem.alloc" && args.len() == 1 {
            self.mem_alloc(cx, st);
        } else if callee == "mem.free" {
            self.mem_free(cx, st);
        } else if matches!(
            callee,
            "mem.load_u8"
                | "mem.store_u8"
                | "mem.load_i64"
                | "mem.store_i64"
                | "mem.load_u64"
                | "mem.store_u64"
        ) {
            self.mem_access(cx, st);
        } else {
            self.require_effect(f, "mem", callee, &expr.span);
        }
        let r = st.fresh("mem");
        st.assume_i64_range(&r);
        if callee == "mem.alloc" && args.len() == 1 {
            st.define(&r, Term::Input);
            st.path_conds
                .push(Formula::ge(LinExpr::var(&r), LinExpr::constant(1)));
            let mut info = ExprInfo::with_lin(LinExpr::var(r), Type::I64);
            info.alloc_bytes = arg_lins[0].clone();
            return info;
        }
        if callee == "mem.load_u8" {
            st.assume_u8_range(&r);
            return ExprInfo::with_lin(LinExpr::var(r), Type::U8);
        }
        ExprInfo::with_lin(LinExpr::var(r), Type::I64)
    }

    fn mem_alloc(&mut self, cx: &CallCx<'_>, st: &mut VerifyState) {
        let CallCx {
            f,
            expr,
            callee,
            args,
            arg_lins,
            ..
        } = *cx;
        self.require_effect(f, "mem", callee, &expr.span);
        if let Some(ref cap) = arg_lins[0] {
            let cap_goal = Formula::And(vec![
                Formula::gt(cap.clone(), LinExpr::constant(0)),
                Formula::le(cap.clone(), LinExpr::constant(MAX_SLICE_LEN)),
            ]);
            self.check_obligation(
                f,
                st,
                &cap_goal,
                Obligation {
                    code: "E_MEM_BOUNDS_UNPROVEN",
                    msg: &format!(
                        "`mem.alloc({})` capacity must be proven in (0, 268435456]",
                        args[0].to_source()
                    ),
                    violated: Some(format!("0 < {} <= 268435456", args[0].to_source())),
                    span: &expr.span,
                    hint: "pass a statically bounded positive allocation size",
                },
            );
        } else {
            self.emit_fn_diag(
                f,
                "E_MEM_BOUNDS_UNPROVEN",
                &expr.span,
                format!(
                    "non-linear `mem.alloc({})` capacity cannot be proven positive/bounded",
                    args[0].to_source()
                ),
                Some(format!("0 < {} <= 268435456", args[0].to_source())),
                "pass a linear statically bounded allocation size".to_string(),
            );
        }
    }

    fn mem_free(&mut self, cx: &CallCx<'_>, st: &mut VerifyState) {
        let CallCx {
            f,
            expr,
            callee,
            args,
            arg_lins,
            ..
        } = *cx;
        self.require_effect(f, "mem", callee, &expr.span);
        if !self.frees_owned_buffer(args, arg_lins, &expr.span, st) {
            self.require_effect(
                f,
                "raw_mem",
                "mem.free of an untracked pointer or size",
                &expr.span,
            );
        }
        if args.len() != 2 {
            self.emit_fn_diag(
                f,
                "E_ARITY_MISMATCH",
                &expr.span,
                format!("`mem.free` expects 2 args (ptr, size), got {}", args.len()),
                None,
                "call `mem.free(ptr, size)` with size > 0".to_string(),
            );
        } else {
            if let Some(ref sz) = arg_lins[1] {
                let goal = Formula::gt(sz.clone(), LinExpr::constant(0));
                self.check_obligation(
                    f,
                    st,
                    &goal,
                    Obligation {
                        code: "E_MEM_BOUNDS_UNPROVEN",
                        msg: &format!(
                            "`mem.free` size `{}` must be proven > 0",
                            args[1].to_source()
                        ),
                        violated: Some(format!("{} > 0", args[1].to_source())),
                        span: &expr.span,
                        hint: &format!(
                            "prove `{} > 0` before calling `mem.free`",
                            args[1].to_source()
                        ),
                    },
                );
            } else {
                self.emit_fn_diag(
                    f,
                    "E_MEM_BOUNDS_UNPROVEN",
                    &expr.span,
                    format!(
                        "non-linear `mem.free` size `{}` cannot be proven > 0",
                        args[1].to_source()
                    ),
                    Some(format!("{} > 0", args[1].to_source())),
                    "pass a proven positive linear size to `mem.free`".to_string(),
                );
            }
            if let ExprKind::Var(ptr_var) = &args[0].kind {
                if st.freed_bufs.contains(ptr_var) {
                    self.emit_fn_diag(
                        f,
                        "E_USE_AFTER_FREE",
                        &expr.span,
                        format!(
                            "double-free / use-after-free: buffer `{}` was already freed (or possibly freed in an earlier branch/iteration)",
                            ptr_var
                        ),
                        Some(format!("`{}` live before mem.free", ptr_var)),
                        format!("free `{}` at most once and outside repeating loops", ptr_var),
                    );
                }
                st.release_buffer(ptr_var);
            }
        }
    }

    fn mem_access(&mut self, cx: &CallCx<'_>, st: &mut VerifyState) {
        let CallCx {
            f,
            expr,
            callee,
            args,
            arg_infos,
            arg_lins,
            ..
        } = *cx;
        let expected_arity = if callee.starts_with("mem.store_") {
            3
        } else {
            2
        };
        if args.len() != expected_arity {
            self.emit_fn_diag(
                f,
                "E_ARITY_MISMATCH",
                &expr.span,
                format!(
                    "`{}` expects {} arguments, got {}",
                    callee,
                    expected_arity,
                    args.len()
                ),
                None,
                format!("pass {} arguments to `{}`", expected_arity, callee),
            );
        }
        if args.len() >= 2 {
            let width: i128 = if callee.ends_with("64") { 8 } else { 1 };
            if let ExprKind::Var(bname) = &args[0].kind {
                if st.freed_bufs.contains(bname) {
                    self.emit_fn_diag(
                        f,
                        "E_USE_AFTER_FREE",
                        &expr.span,
                        format!(
                            "use-after-free: buffer `{}` was freed (or possibly freed along a branch/loop) before `{}`",
                            bname, callee
                        ),
                        Some(format!("`{}` live before {}", bname, callee)),
                        format!("access `{}` before calling `mem.free({}, ...)`", bname, bname),
                    );
                }
            }
            let tracked_cap = if let ExprKind::Var(bname) = &args[0].kind {
                st.buf_caps
                    .get(bname)
                    .cloned()
                    .filter(|_| !self.untracked.contains(&expr.span))
            } else {
                None
            };
            if tracked_cap.is_some() {
                self.require_effect(f, "mem", callee, &expr.span);
            } else {
                self.require_effect(f, "raw_mem", callee, &expr.span);
            }
            if let Some(ref off) = arg_lins[1] {
                let (goal, cap_desc) = if let Some(cap) = tracked_cap {
                    if let Some(end_off) = off.checked_add(&LinExpr::constant(width)) {
                        (
                            Formula::And(vec![
                                Formula::ge(off.clone(), LinExpr::constant(0)),
                                Formula::le(end_off, cap),
                            ]),
                            format!(
                                "0 <= {} && {} + {} <= cap({})",
                                args[1].to_source(),
                                args[1].to_source(),
                                width,
                                args[0].to_source()
                            ),
                        )
                    } else {
                        (
                            Formula::Unknown("i128 overflow in memory offset".to_string()),
                            format!("0 <= {}", args[1].to_source()),
                        )
                    }
                } else {
                    (
                        Formula::ge(off.clone(), LinExpr::constant(0)),
                        format!("{} >= 0", args[1].to_source()),
                    )
                };
                if self.check_obligation(
                    f,
                    st,
                    &goal,
                    Obligation {
                        code: "E_MEM_BOUNDS_UNPROVEN",
                        msg: &format!("memory access `{}` offset `{}` out of bounds", callee, args[1].to_source()),
                        violated: Some(cap_desc),
                        span: &expr.span,
                        hint: "prove `0 <= offset` (and `< capacity` for allocated buffers) via `req`/`inv`/`if`",
                    },
                ) {
                    st.eliminated_bounds_checks += 1;
                }
            } else {
                self.emit_fn_diag(
                    f,
                    "E_MEM_BOUNDS_UNPROVEN",
                    &expr.span,
                    format!("non-linear memory offset `{}` in `{}` cannot be proven non-negative/in-bounds", args[1].to_source(), callee),
                    Some(format!("{} >= 0", args[1].to_source())),
                    "guard memory offset with linear bounds".to_string(),
                );
            }
        } else {
            self.require_effect(f, "raw_mem", callee, &expr.span);
        }
        let stored = match callee {
            "mem.store_i64" => Some(Type::I64),
            "mem.store_u64" => Some(Type::U64),
            _ => None,
        };
        if let (Some(ty), Some(info), Some(a)) = (stored, arg_infos.get(2), args.get(2)) {
            if info
                .ty
                .as_ref()
                .is_some_and(|t| t.is_float() || (ty == Type::I64 && *t != Type::I64))
            {
                self.check_flow(f, st, &ty, info, a, &a.span);
            }
        }
        if callee == "mem.store_u8" && args.len() >= 3 {
            self.check_u8_narrowing(f, st, &arg_infos[2], &args[2], &args[2].span);
        }
    }

    fn frees_owned_buffer(
        &self,
        args: &[Expr],
        lins: &[Option<LinExpr>],
        span: &Span,
        st: &VerifyState,
    ) -> bool {
        let (
            Some(Expr {
                kind: ExprKind::Var(name),
                ..
            }),
            Some(Some(size)),
        ) = (args.first(), lins.get(1))
        else {
            return false;
        };
        let Some(cap) = st.buf_caps.get(name) else {
            return false;
        };
        !self.untracked.contains(span)
            && self
                .prove(&st.path_conds, &Formula::eq(size.clone(), cap.clone()))
                .is_ok()
    }
}
