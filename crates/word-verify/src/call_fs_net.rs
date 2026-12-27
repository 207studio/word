use crate::call::CallCx;
use crate::smt_bridge::Obligation;
use crate::state::{ExprInfo, ResourceStatus, VerifyState};
use crate::UnitCx;
use word_ast::ast::*;
use word_smt::{Formula, LinExpr};

pub(crate) struct HandleUse<'a> {
    pub(crate) expected: &'a [BuiltinResource],
    pub(crate) consume: bool,
    pub(crate) callee: &'a str,
}

impl<'a> UnitCx<'_, 'a> {
    fn os_result(&self, st: &mut VerifyState, input: &str, kind: BuiltinResource) -> ExprInfo {
        let r = st.fresh_input(input);
        let name = kind.result_name();
        self.assume_enum_range(st, &r, name);
        ExprInfo::with_lin(LinExpr::var(r), Type::Enum(name.into()))
    }

    pub(crate) fn judge_fs_call(&mut self, cx: &CallCx<'_>, st: &mut VerifyState) -> ExprInfo {
        let CallCx {
            f,
            expr,
            callee,
            args,
            arg_infos,
            ..
        } = *cx;
        self.require_effect(f, "fs", callee, &expr.span);
        match callee {
            "fs.open" => {
                if args.len() != 3 {
                    self.emit_fn_diag(
                        f,
                        "E_ARITY_MISMATCH",
                        &expr.span,
                        format!(
                            "`fs.open` expects 3 args (path, flags, mode), got {}",
                            args.len()
                        ),
                        None,
                        "call `fs.open(path, flags, mode)` with a `Slice<u8>` path".to_string(),
                    );
                } else {
                    if arg_infos[0].is_freed_slice {
                        self.emit_fn_diag(
                            f,
                            "E_USE_AFTER_FREE",
                            &args[0].span,
                            format!("use-after-free: path slice `{}` passed to `fs.open` derives from a freed buffer", args[0].to_source()),
                            Some(format!("backing buffer of `{}` live", args[0].to_source())),
                            "call `fs.open` before freeing the backing buffer".to_string(),
                        );
                    }
                    let is_u8_slice = matches!(&arg_infos[0].ty, Some(Type::Slice(elem)) if **elem == Type::U8)
                        || matches!(args[0].kind, ExprKind::Str(_));
                    if !is_u8_slice {
                        self.emit_fn_diag(
                            f,
                            "E_TYPE_MISMATCH",
                            &args[0].span,
                            "`fs.open` first argument `path` must be a `Slice<u8>` or string literal".to_string(),
                            None,
                            "pass a `Slice<u8>` (e.g. `slice.from_str(\"/tmp/a\")`) to `fs.open`".to_string(),
                        );
                    }
                }
                self.os_result(st, "fs_open", BuiltinResource::File)
            }
            "fs.write" => {
                let mut data_len: Option<LinExpr> = None;
                if args.len() != 2 {
                    self.emit_fn_diag(
                        f,
                        "E_ARITY_MISMATCH",
                        &expr.span,
                        format!("`fs.write` expects 2 args (file, data), got {}", args.len()),
                        None,
                        format!(
                            "call `fs.write(file, data)` with a live `{}` and a `Slice<u8>`",
                            BuiltinResource::File.ty().display()
                        ),
                    );
                } else {
                    self.check_os_handle_arg(
                        f,
                        st,
                        &args[0],
                        &arg_infos[0],
                        HandleUse {
                            expected: &[BuiltinResource::File],
                            consume: false,
                            callee,
                        },
                    );
                    if arg_infos[1].is_freed_slice {
                        self.emit_fn_diag(
                            f,
                            "E_USE_AFTER_FREE",
                            &args[1].span,
                            format!("use-after-free: data slice `{}` passed to `fs.write` derives from a freed buffer", args[1].to_source()),
                            Some(format!("backing buffer of `{}` live", args[1].to_source())),
                            "call `fs.write` before freeing the backing buffer".to_string(),
                        );
                    }
                    if let ExprKind::Str(lit) = &args[1].kind {
                        data_len = Some(LinExpr::constant(lit.len() as i128));
                    } else if matches!(&arg_infos[1].ty, Some(Type::Slice(elem)) if **elem == Type::U8)
                    {
                        data_len = arg_infos[1].slice_len.clone();
                    } else {
                        self.emit_fn_diag(
                            f,
                            "E_TYPE_MISMATCH",
                            &args[1].span,
                            "`fs.write` second argument `data` must be a `Slice<u8>` or string literal".to_string(),
                            None,
                            "pass a `Slice<u8>` (e.g. `slice.from_str(...)` or `slice.from_buf(...)`) to `fs.write`".to_string(),
                        );
                    }
                }
                let r = st.fresh_input("fs_write");
                st.assume_i64_range(&r);
                st.path_conds
                    .push(Formula::ge(LinExpr::var(&r), LinExpr::constant(-4095)));
                if let Some(dlen) = data_len {
                    st.path_conds.push(Formula::le(LinExpr::var(&r), dlen));
                }
                ExprInfo::with_lin(LinExpr::var(r), Type::I64)
            }
            "fs.close" => {
                if args.len() != 1 {
                    self.emit_fn_diag(
                        f,
                        "E_ARITY_MISMATCH",
                        &expr.span,
                        format!("`fs.close` expects 1 arg (file), got {}", args.len()),
                        None,
                        format!(
                            "call `fs.close(file)` with an owned `{}` handle",
                            BuiltinResource::File.ty().display()
                        ),
                    );
                } else {
                    self.check_os_handle_arg(
                        f,
                        st,
                        &args[0],
                        &arg_infos[0],
                        HandleUse {
                            expected: &[BuiltinResource::File],
                            consume: true,
                            callee,
                        },
                    );
                }
                let r = st.fresh_input("fs_close");
                st.assume_i64_range(&r);
                ExprInfo::with_lin(LinExpr::var(r), Type::I64)
            }
            _ => {
                self.emit_fn_diag(
                    f,
                    "E_UNKNOWN_FN",
                    &expr.span,
                    format!("unknown filesystem intrinsic `{}`", callee),
                    None,
                    "use `fs.open`, `fs.read`, `fs.write`, or `fs.close`".to_string(),
                );
                ExprInfo::none()
            }
        }
    }

    pub(crate) fn judge_net_call(&mut self, cx: &CallCx<'_>, st: &mut VerifyState) -> ExprInfo {
        let CallCx {
            f,
            expr,
            callee,
            args,
            arg_infos,
            arg_lins,
            ..
        } = *cx;
        self.require_effect(f, "net", callee, &expr.span);
        match callee {
            "net.tcp_listen" => {
                if args.len() != 1 {
                    self.emit_fn_diag(
                        f,
                        "E_ARITY_MISMATCH",
                        &expr.span,
                        format!("`net.tcp_listen` expects 1 arg (port), got {}", args.len()),
                        None,
                        "call `net.tcp_listen(port)` with `0 <= port && port <= 65535`".to_string(),
                    );
                } else if let Some(ref port_lin) = arg_lins[0] {
                    let port_goal = Formula::And(vec![
                        Formula::ge(port_lin.clone(), LinExpr::constant(0)),
                        Formula::le(port_lin.clone(), LinExpr::constant(65535)),
                    ]);
                    self.check_obligation(
                        f,
                        st,
                        &port_goal,
                        Obligation {
                            code: "E_PORT_RANGE",
                            msg: &format!("`net.tcp_listen({})` port out of valid range [0, 65535]", args[0].to_source()),
                            violated: Some(format!("0 <= {} && {} <= 65535", args[0].to_source(), args[0].to_source())),
                            span: &args[0].span,
                            hint: &format!("prove `0 <= {0} && {0} <= 65535` via `req` or `if` before calling `net.tcp_listen`", args[0].to_source()),
                        },
                    );
                } else {
                    self.emit_fn_diag(
                        f,
                        "E_PORT_RANGE",
                        &args[0].span,
                        format!(
                            "cannot prove non-linear port `{}` in [0, 65535] for `net.tcp_listen`",
                            args[0].to_source()
                        ),
                        Some(format!(
                            "0 <= {} && {} <= 65535",
                            args[0].to_source(),
                            args[0].to_source()
                        )),
                        "pass a statically bounded port in [0, 65535]".to_string(),
                    );
                }
                self.os_result(st, "net_listen", BuiltinResource::TcpListener)
            }
            "net.tcp_accept" => {
                if args.len() != 1 {
                    self.emit_fn_diag(
                        f,
                        "E_ARITY_MISMATCH",
                        &expr.span,
                        format!(
                            "`net.tcp_accept` expects 1 arg (listener), got {}",
                            args.len()
                        ),
                        None,
                        format!(
                            "call `net.tcp_accept(listener)` with a live `{}`",
                            BuiltinResource::TcpListener.ty().display()
                        ),
                    );
                } else {
                    self.check_os_handle_arg(
                        f,
                        st,
                        &args[0],
                        &arg_infos[0],
                        HandleUse {
                            expected: &[BuiltinResource::TcpListener],
                            consume: false,
                            callee,
                        },
                    );
                }
                self.os_result(st, "net_accept", BuiltinResource::TcpStream)
            }
            "net.tcp_connect" => {
                if args.len() != 2 {
                    self.emit_fn_diag(
                        f,
                        "E_ARITY_MISMATCH",
                        &expr.span,
                        format!(
                            "`net.tcp_connect` expects 2 args (ip_packed, port), got {}",
                            args.len()
                        ),
                        None,
                        "call `net.tcp_connect(ip_packed, port)` with `1 <= port && port <= 65535`"
                            .to_string(),
                    );
                } else if let Some(ref port_lin) = arg_lins[1] {
                    let port_goal = Formula::And(vec![
                        Formula::ge(port_lin.clone(), LinExpr::constant(1)),
                        Formula::le(port_lin.clone(), LinExpr::constant(65535)),
                    ]);
                    self.check_obligation(
                        f,
                        st,
                        &port_goal,
                        Obligation {
                            code: "E_PORT_RANGE",
                            msg: &format!("`net.tcp_connect(..., {})` port out of valid range [1, 65535]", args[1].to_source()),
                            violated: Some(format!("1 <= {} && {} <= 65535", args[1].to_source(), args[1].to_source())),
                            span: &args[1].span,
                            hint: &format!("prove `1 <= {0} && {0} <= 65535` via `req` or `if` before calling `net.tcp_connect`", args[1].to_source()),
                        },
                    );
                } else {
                    self.emit_fn_diag(
                        f,
                        "E_PORT_RANGE",
                        &args[1].span,
                        format!(
                            "cannot prove non-linear port `{}` in [1, 65535] for `net.tcp_connect`",
                            args[1].to_source()
                        ),
                        Some(format!(
                            "1 <= {} && {} <= 65535",
                            args[1].to_source(),
                            args[1].to_source()
                        )),
                        "pass a statically bounded port in [1, 65535]".to_string(),
                    );
                }
                self.os_result(st, "net_connect", BuiltinResource::TcpStream)
            }
            "net.send" => {
                let mut data_len: Option<LinExpr> = None;
                if args.len() != 2 {
                    self.emit_fn_diag(
                        f,
                        "E_ARITY_MISMATCH",
                        &expr.span,
                        format!(
                            "`net.send` expects 2 args (stream, data), got {}",
                            args.len()
                        ),
                        None,
                        format!(
                            "call `net.send(stream, data)` with a live `{}` and `Slice<u8>`",
                            BuiltinResource::TcpStream.ty().display()
                        ),
                    );
                } else {
                    self.check_os_handle_arg(
                        f,
                        st,
                        &args[0],
                        &arg_infos[0],
                        HandleUse {
                            expected: &[BuiltinResource::TcpStream],
                            consume: false,
                            callee,
                        },
                    );
                    if arg_infos[1].is_freed_slice {
                        self.emit_fn_diag(
                            f,
                            "E_USE_AFTER_FREE",
                            &args[1].span,
                            format!("use-after-free: data slice `{}` passed to `net.send` derives from a freed buffer", args[1].to_source()),
                            Some(format!("backing buffer of `{}` live", args[1].to_source())),
                            "call `net.send` before freeing the backing buffer".to_string(),
                        );
                    }
                    if let ExprKind::Str(lit) = &args[1].kind {
                        data_len = Some(LinExpr::constant(lit.len() as i128));
                    } else if matches!(&arg_infos[1].ty, Some(Type::Slice(elem)) if **elem == Type::U8)
                    {
                        data_len = arg_infos[1].slice_len.clone();
                    } else {
                        self.emit_fn_diag(
                            f,
                            "E_TYPE_MISMATCH",
                            &args[1].span,
                            "`net.send` second argument `data` must be a `Slice<u8>` or string literal".to_string(),
                            None,
                            "pass a `Slice<u8>` to `net.send`".to_string(),
                        );
                    }
                }
                let r = st.fresh_input("net_send");
                st.assume_i64_range(&r);
                st.path_conds
                    .push(Formula::ge(LinExpr::var(&r), LinExpr::constant(-4095)));
                if let Some(dlen) = data_len {
                    st.path_conds.push(Formula::le(LinExpr::var(&r), dlen));
                }
                ExprInfo::with_lin(LinExpr::var(r), Type::I64)
            }
            "net.close" => {
                if args.len() != 1 {
                    self.emit_fn_diag(
                        f,
                        "E_ARITY_MISMATCH",
                        &expr.span,
                        format!("`net.close` expects 1 arg (handle), got {}", args.len()),
                        None,
                        format!(
                            "call `net.close(handle)` with an owned `{}` or `{}`",
                            BuiltinResource::TcpStream.ty().display(),
                            BuiltinResource::TcpListener.ty().display()
                        ),
                    );
                } else {
                    self.check_os_handle_arg(
                        f,
                        st,
                        &args[0],
                        &arg_infos[0],
                        HandleUse {
                            expected: &[BuiltinResource::TcpStream, BuiltinResource::TcpListener],
                            consume: true,
                            callee,
                        },
                    );
                }
                let r = st.fresh_input("net_close");
                st.assume_i64_range(&r);
                ExprInfo::with_lin(LinExpr::var(r), Type::I64)
            }
            _ => {
                self.emit_fn_diag(
                    f,
                    "E_UNKNOWN_FN",
                    &expr.span,
                    format!("unknown network intrinsic `{}`", callee),
                    None,
                    "use `net.tcp_listen`, `net.tcp_accept`, `net.tcp_connect`, `net.send`, `net.recv`, or `net.close`".to_string(),
                );
                ExprInfo::none()
            }
        }
    }

    pub(crate) fn check_os_handle_arg(
        &mut self,
        f: &FnDecl,
        st: &mut VerifyState,
        arg: &Expr,
        arg_info: &ExprInfo,
        usage: HandleUse<'_>,
    ) {
        let HandleUse {
            expected: expected_resources,
            consume,
            callee,
        } = usage;
        let ty = arg_info.ty.as_ref();
        let Some(ty) = ty.filter(|ty| {
            BuiltinResource::from_type(ty).is_some_and(|kind| expected_resources.contains(&kind))
        }) else {
            let expected = expected_resources
                .iter()
                .map(|kind| kind.ty().display())
                .collect::<Vec<_>>()
                .join(" or ");
            let got = ty.map(Type::display).unwrap_or_else(|| "unknown".into());
            let (message, hint) = if matches!(ty, Some(Type::Resource { .. })) {
                (
                    format!("`{callee}` expects {expected}, got `{got}`"),
                    format!("pass a live {expected} handle to `{callee}`"),
                )
            } else {
                (
                    format!("`{callee}` expects a linear OS handle ({expected}), got `{got}`"),
                    format!("pass a live {expected} handle obtained by matching the Result enum"),
                )
            };
            self.emit_fn_diag(
                f,
                "E_TYPE_MISMATCH",
                &arg.span,
                message,
                Some(format!("handle: {expected}")),
                hint,
            );
            return;
        };
        if !consume {
            self.check_linear_borrow(f, callee, arg, ty);
            return;
        }
        if let ExprKind::Var(vname) = &arg.kind {
            if let Some((rname, own, status)) = st.linear_state.get(vname).cloned() {
                if own != Ownership::Own {
                    self.emit_fn_diag(
                        f,
                        "E_VIEW_MOVE",
                        &arg.span,
                        format!("cannot close borrowed handle '{}' via `{}`", vname, callee),
                        Some(format!("own {}", ty.display())),
                        format!("pass an `own {}` handle to `{}`", ty.display(), callee),
                    );
                } else if let ResourceStatus::Live(_) = status {
                    st.linear_state.insert(
                        vname.clone(),
                        (rname, own, ResourceStatus::Consumed(arg.span.line)),
                    );
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::{Diagnostic, Verifier};
    use word_parse::{lexer::tokenize, parser::Parser};

    fn diagnostics(source: &str, target: &str) -> Vec<Diagnostic> {
        let program = Parser::new(tokenize(source).unwrap())
            .parse_program()
            .unwrap();
        Verifier::new_for_target(&program, target)
            .verify_uncached()
            .diagnostics
    }

    #[test]
    fn handles_keep_their_kind_across_calls() {
        let source = r#"
            fn pass(own s: TcpStream@Open) -> TcpStream@Open { ret s; }
            fn send(view s: TcpStream@Open) -> i64 eff { net } {
                let ready = net.poll_readable(s, 0);
                ret net.send(s, "abc");
            }
            fn finish(own s: TcpStream@Open, own f: File@Open) -> i64 eff { net, fs } {
                let live = pass(s);
                let sent = send(live);
                let closed = net.close(live);
                let pos = fs.seek(f, 0, 0);
                let wrote = fs.write(f, "abc");
                ret fs.close(f);
            }
        "#;
        for target in [
            "linux-x64",
            "linux-arm64",
            "android-arm64",
            "macos-arm64",
            "ios-arm64",
            "windows-x64",
        ] {
            let errors = diagnostics(source, target);
            assert!(errors.is_empty(), "{target}: {errors:#?}");
        }
        for target in ["wasm32", "baremetal-x64"] {
            let errors = diagnostics(source, target);
            for call in ["fs.seek", "net.poll_readable", "fs.close", "net.close"] {
                assert!(
                    errors
                        .iter()
                        .any(|d| d.code == "E_TARGET_UNSUPPORTED" && d.message.contains(call)),
                    "{target}: {errors:#?}"
                );
            }
        }
    }

    #[test]
    fn wrong_handle_kinds_are_rejected() {
        for (ty, call, result) in [
            ("TcpStream@Open", "fs.seek(h, 0, 0)", "i64"),
            ("TcpListener@Open", "net.send(h, \"abc\")", "i64"),
            ("File@Open", "net.poll_readable(h, 0)", "i64"),
            ("TcpStream@Open", "net.tcp_accept(h)", "TcpStreamResult"),
        ] {
            let source =
                format!("fn bad(view h: {ty}) -> {result} eff {{ fs, net }} {{ ret {call}; }}");
            let errors = diagnostics(&source, "linux-x64");
            assert!(
                errors
                    .iter()
                    .any(|d| d.code == "E_TYPE_MISMATCH" && d.message.contains(ty)),
                "{source}: {errors:#?}"
            );
        }
    }

    #[test]
    fn wrong_close_preserves_ownership_for_the_matching_close() {
        for (ty, wrong, correct) in [
            ("File@Open", "net.close", "fs.close"),
            ("TcpListener@Open", "fs.close", "net.close"),
        ] {
            let source = format!(
                "fn bad(own h: {ty}) -> i64 eff {{ fs, net }} {{
                    let bad = {wrong}(h);
                    ret {correct}(h);
                }}"
            );
            let errors = diagnostics(&source, "linux-x64");
            assert_eq!(errors.len(), 1, "{source}: {errors:#?}");
            assert_eq!(errors[0].code, "E_TYPE_MISMATCH");
            assert!(errors[0].message.contains(wrong));
        }
    }
}
