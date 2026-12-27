use crate::call::CallCx;
use crate::smt_bridge::Obligation;
use crate::state::{ExprInfo, VerifyState};
use crate::UnitCx;
use word_ast::ast::*;
use word_smt::{Formula, LinExpr};

#[derive(Clone, Copy)]
enum OutputArg {
    Printable,
    Integer,
    Bytes,
    Raw,
}

impl<'a> UnitCx<'_, 'a> {
    pub(crate) fn judge_io_call(&mut self, cx: &CallCx<'_>, st: &mut VerifyState) -> ExprInfo {
        let CallCx {
            f,
            expr,
            callee,
            args,
            arg_infos,
            ..
        } = *cx;
        self.require_effect(f, "io", callee, &expr.span);
        use OutputArg::*;
        let signature: Option<&[OutputArg]> = match (callee, args.len()) {
            ("io.println", 0) => Some(&[]),
            ("io.print" | "io.println" | "io.write", 1) => Some(&[Printable]),
            ("io.print_i64", 1) => Some(&[Integer]),
            ("io.write_str" | "io.write_slice", 1) => Some(&[Bytes]),
            ("io.write_slice", 2) => Some(&[Raw, Bytes]),
            ("io.write" | "io.write_str", 2) => Some(&[Raw, Raw]),
            ("io.write", 3) => Some(&[Raw, Raw, Raw]),
            _ => None,
        };
        let wasm_float_output = self.target == "wasm32"
            && matches!(signature, Some([Printable]))
            && matches!(arg_infos, [info] if info.ty.as_ref().is_some_and(Type::is_float));
        if !wasm_float_output {
            self.check_target(f, callee, &expr.span);
        }
        if let Some(signature) = signature.filter(|_| cx.type_args.is_empty()) {
            for ((arg, info), kind) in args.iter().zip(arg_infos).zip(signature) {
                if info.is_freed_slice && matches!(kind, Printable | Bytes) {
                    self.emit_fn_diag(
                        f,
                        "E_USE_AFTER_FREE",
                        &arg.span,
                        format!(
                            "slice `{}` passed to `{callee}` derives from a freed buffer",
                            arg.to_source()
                        ),
                        Some(format!("backing buffer of `{}` live", arg.to_source())),
                        format!("call `{callee}` before freeing the backing buffer"),
                    );
                }
                let Some(ty) = self.known_type(f, info, arg) else {
                    continue;
                };
                let bytes = matches!(&ty, Type::Slice(elem) if **elem == Type::U8);
                let integer = ty.is_integer()
                    || ty == Type::Bool
                    || matches!(&ty, Type::Enum(name) if self.enums.get(name).is_some_and(|variants| variants.values().all(|v| v.payload.is_none())));
                let accepted = match kind {
                    Printable => integer || ty.is_float() || bytes,
                    Integer => integer,
                    Bytes => bytes,
                    Raw => ty.is_integer(),
                };
                if !accepted {
                    self.type_mismatch(
                        f,
                        &arg.span,
                        format!(
                            "`{callee}` cannot print a value of type `{}` here",
                            ty.display()
                        ),
                    );
                }
            }
        } else {
            self.emit_fn_diag(
                f,
                "E_ARITY_MISMATCH",
                &expr.span,
                format!("invalid arguments to `{callee}`"),
                None,
                "check the output intrinsic's argument count and omit type arguments".into(),
            );
        }
        let r = st.fresh_input("io");
        st.assume_i64_range(&r);
        ExprInfo::with_lin(LinExpr::var(r), Type::I64)
    }

    pub(crate) fn judge_clock_call(&mut self, cx: &CallCx<'_>, st: &mut VerifyState) -> ExprInfo {
        let CallCx {
            f, expr, callee, ..
        } = *cx;
        self.require_effect(f, "clock", callee, &expr.span);
        let r = st.fresh_input("ns");
        st.assume_i64_range(&r);
        st.path_conds
            .push(Formula::ge(LinExpr::var(&r), LinExpr::constant(0)));
        ExprInfo::with_lin(LinExpr::var(r), Type::I64)
    }

    pub(crate) fn judge_os_call(&mut self, cx: &CallCx<'_>, st: &mut VerifyState) -> ExprInfo {
        let CallCx {
            f,
            expr,
            callee,
            args,
            ..
        } = *cx;
        self.require_effect(f, "os", callee, &expr.span);
        if callee == "os.exec_sh" {
            return self.os_exec_sh(cx, st);
        }
        if callee == "os.argv" && args.len() == 1 {
            self.os_argv_bounds(cx, st);
        }
        if callee == "os.argv" {
            let len = st.fresh("argv.len");
            st.assume_slice_len_range(&len);
            return ExprInfo {
                ty: Some(Type::Slice(Box::new(Type::U8))),
                slice_len: Some(LinExpr::var(len)),
                is_view: true,
                ..ExprInfo::none()
            };
        }
        let r = st.fresh_input("os");
        st.assume_i64_range(&r);
        if callee == "os.argc" {
            st.path_conds
                .push(Formula::ge(LinExpr::var(&r), LinExpr::constant(0)));
        }
        ExprInfo::with_lin(LinExpr::var(r), Type::I64)
    }

    fn os_exec_sh(&mut self, cx: &CallCx<'_>, st: &mut VerifyState) -> ExprInfo {
        let CallCx {
            f,
            expr,
            args,
            arg_infos,
            ..
        } = *cx;
        if args.len() != 1 {
            self.emit_fn_diag(
                f,
                "E_ARITY_MISMATCH",
                &expr.span,
                format!("`os.exec_sh` expects 1 arg (cmd), got {}", args.len()),
                None,
                "call `os.exec_sh(cmd)` with a `Slice<u8>` command (len <= 4096)".to_string(),
            );
        } else {
            if arg_infos[0].is_freed_slice {
                self.emit_fn_diag(
                    f,
                    "E_USE_AFTER_FREE",
                    &args[0].span,
                    format!("use-after-free: command slice `{}` passed to `os.exec_sh` derives from a freed buffer", args[0].to_source()),
                    Some(format!("backing buffer of `{}` live", args[0].to_source())),
                    "call `os.exec_sh` before freeing the backing buffer".to_string(),
                );
            }
            let cmd_len = if let ExprKind::Str(lit) = &args[0].kind {
                Some(LinExpr::constant(lit.len() as i128))
            } else if matches!(&arg_infos[0].ty, Some(Type::Slice(elem)) if **elem == Type::U8) {
                arg_infos[0].slice_len.clone()
            } else {
                self.emit_fn_diag(
                    f,
                    "E_TYPE_MISMATCH",
                    &args[0].span,
                    "`os.exec_sh` argument `cmd` must be a `Slice<u8>` or string literal".to_string(),
                    None,
                    "pass a `Slice<u8>` command (e.g. `slice.from_str(\"echo hi\")`) to `os.exec_sh`".to_string(),
                );
                None
            };
            if let Some(clen) = cmd_len {
                let len_goal = Formula::le(clen, LinExpr::constant(4096));
                self.check_obligation(
                    f,
                    st,
                    &len_goal,
                    Obligation {
                        code: "E_SLICE_BOUNDS",
                        msg: &format!("`os.exec_sh({})` command length must be proven <= 4096", args[0].to_source()),
                        violated: Some(format!("{}.len <= 4096", args[0].to_source())),
                        span: &args[0].span,
                        hint: &format!("guard `if {}.len <= 4096` or add `req {}.len <= 4096` before `os.exec_sh`", args[0].to_source(), args[0].to_source()),
                    },
                );
            } else if matches!(&arg_infos[0].ty, Some(Type::Slice(elem)) if **elem == Type::U8) {
                self.emit_fn_diag(
                    f,
                    "E_SLICE_BOUNDS",
                    &args[0].span,
                    format!(
                        "cannot prove `{}.len <= 4096` for `os.exec_sh`",
                        args[0].to_source()
                    ),
                    Some(format!("{}.len <= 4096", args[0].to_source())),
                    "pass a `Slice<u8>` with statically bounded length <= 4096".to_string(),
                );
            }
        }
        let r = st.fresh_input("os_exec");
        st.assume_i64_range(&r);
        ExprInfo::with_lin(LinExpr::var(r), Type::I64)
    }

    fn os_argv_bounds(&mut self, cx: &CallCx<'_>, st: &mut VerifyState) {
        let CallCx {
            f,
            expr,
            args,
            arg_lins,
            ..
        } = *cx;
        if let (Some(ref idx), Some(ref argc_v)) = (&arg_lins[0], &st.argc_ssa) {
            let goal = Formula::And(vec![
                Formula::ge(idx.clone(), LinExpr::constant(0)),
                Formula::lt(idx.clone(), LinExpr::var(argc_v)),
            ]);
            if self.check_obligation(
                f,
                st,
                &goal,
                Obligation {
                    code: "E_ARGV_BOUNDS",
                    msg: &format!(
                        "`os.argv({})` index out of bounds (must prove `0 <= idx < os.argc()`)",
                        args[0].to_source()
                    ),
                    violated: Some(format!("0 <= {} < argc", args[0].to_source())),
                    span: &expr.span,
                    hint: "guard `if idx >= 0 && idx < argc` before `os.argv(idx)`",
                },
            ) {
                st.eliminated_bounds_checks += 1;
            }
        } else {
            self.emit_fn_diag(
                f,
                "E_ARGV_BOUNDS",
                &expr.span,
                format!("`os.argv({})` requires binding `let argc = os.argc()` and proving `0 <= idx < argc`", args[0].to_source()),
                Some(format!("0 <= {} < os.argc()", args[0].to_source())),
                "bind `let argc = os.argc()` and guard `if idx >= 0 && idx < argc` before calling `os.argv(idx)`".to_string(),
            );
        }
    }

    pub(crate) fn judge_hw_call(&mut self, cx: &CallCx<'_>, st: &mut VerifyState) -> ExprInfo {
        let CallCx {
            f, expr, callee, ..
        } = *cx;
        if !matches!(
            self.target.as_str(),
            "baremetal-x64" | "linux-x64" | "linux-arm64" | "android-arm64"
        ) {
            self.emit_fn_diag(
                f,
                "E_TARGET_UNSUPPORTED",
                &expr.span,
                format!(
                    "bare-metal hardware intrinsic `{}` is forbidden on target `{}`",
                    callee, self.target
                ),
                Some(format!("target {} forbids hw.*", self.target)),
                "restrict `hw.*` calls to baremetal-x64/linux-x64/linux-arm64 targets".to_string(),
            );
        }
        self.require_effect(f, "hw", callee, &expr.span);
        let r = st.fresh_input("hw");
        st.assume_i64_range(&r);
        ExprInfo::with_lin(LinExpr::var(r), Type::I64)
    }
}
