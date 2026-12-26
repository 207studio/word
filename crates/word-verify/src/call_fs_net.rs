use crate::call::CallCx;
use crate::smt_bridge::Obligation;
use crate::state::{ExprInfo, ResourceStatus, VerifyState};
use crate::UnitCx;
use word_ast::ast::*;
use word_smt::{Formula, LinExpr};

pub(crate) struct HandleUse<'a> {
    pub(crate) expected: &'a [&'a str],
    pub(crate) consume: bool,
    pub(crate) callee: &'a str,
}

impl<'a> UnitCx<'_, 'a> {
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
                let r = st.fresh_input("fs_open");
                self.assume_enum_range(st, &r, "FileResult");
                ExprInfo::with_lin(LinExpr::var(r), Type::Enum("FileResult".to_string()))
            }
            "fs.read" => {
                self.require_effect(f, "mem", callee, &expr.span);
                let mut out_len: Option<LinExpr> = None;
                if args.len() != 2 {
                    self.emit_fn_diag(
                        f,
                        "E_ARITY_MISMATCH",
                        &expr.span,
                        format!("`fs.read` expects 2 args (file, out), got {}", args.len()),
                        None,
                        "call `fs.read(file, out)` with a live `File@Open` and mutable `Slice<u8>`"
                            .to_string(),
                    );
                } else {
                    self.check_os_handle_arg(
                        f,
                        st,
                        &args[0],
                        &arg_infos[0],
                        HandleUse {
                            expected: &["File"],
                            consume: false,
                            callee,
                        },
                    );
                    if arg_infos[1].is_freed_slice {
                        self.emit_fn_diag(
                            f,
                            "E_USE_AFTER_FREE",
                            &args[1].span,
                            format!("use-after-free: output slice `{}` passed to `fs.read` derives from a freed buffer", args[1].to_source()),
                            Some(format!("backing buffer of `{}` live", args[1].to_source())),
                            "call `fs.read` before freeing the backing buffer".to_string(),
                        );
                    }
                    if arg_infos[1].is_view || matches!(args[1].kind, ExprKind::Str(_)) {
                        self.emit_fn_diag(
                            f,
                            "E_VIEW_MUTATE",
                            &args[1].span,
                            format!("cannot read into read-only `view` slice `{}` via `fs.read`", args[1].to_source()),
                            Some(format!("mutable Slice<u8> for {}", args[1].to_source())),
                            "pass a mutable `Slice<u8>` buffer (e.g. from `slice.from_buf` or `slice.from_array`) to `fs.read`".to_string(),
                        );
                    }
                    let is_u8_slice =
                        matches!(&arg_infos[1].ty, Some(Type::Slice(elem)) if **elem == Type::U8);
                    if !is_u8_slice && !matches!(args[1].kind, ExprKind::Str(_)) {
                        self.emit_fn_diag(
                            f,
                            "E_TYPE_MISMATCH",
                            &args[1].span,
                            "`fs.read` second argument `out` must be a mutable `Slice<u8>`"
                                .to_string(),
                            None,
                            "pass a mutable `Slice<u8>` buffer to `fs.read`".to_string(),
                        );
                    }
                    out_len = arg_infos[1].slice_len.clone();
                }
                let r = st.fresh_input("fs_read");
                st.assume_i64_range(&r);
                st.path_conds
                    .push(Formula::ge(LinExpr::var(&r), LinExpr::constant(-4095)));
                if let Some(olen) = out_len {
                    st.path_conds.push(Formula::le(LinExpr::var(&r), olen));
                }
                ExprInfo::with_lin(LinExpr::var(r), Type::I64)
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
                        "call `fs.write(file, data)` with a live `File@Open` and a `Slice<u8>`"
                            .to_string(),
                    );
                } else {
                    self.check_os_handle_arg(
                        f,
                        st,
                        &args[0],
                        &arg_infos[0],
                        HandleUse {
                            expected: &["File"],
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
                        "call `fs.close(file)` with an owned `File@Open` handle".to_string(),
                    );
                } else {
                    self.check_os_handle_arg(
                        f,
                        st,
                        &args[0],
                        &arg_infos[0],
                        HandleUse {
                            expected: &["File"],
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
                let r = st.fresh_input("net_listen");
                self.assume_enum_range(st, &r, "TcpListenerResult");
                ExprInfo::with_lin(LinExpr::var(r), Type::Enum("TcpListenerResult".to_string()))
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
                        "call `net.tcp_accept(listener)` with a live `TcpListener@Open`"
                            .to_string(),
                    );
                } else {
                    self.check_os_handle_arg(
                        f,
                        st,
                        &args[0],
                        &arg_infos[0],
                        HandleUse {
                            expected: &["TcpListener"],
                            consume: false,
                            callee,
                        },
                    );
                }
                let r = st.fresh_input("net_accept");
                self.assume_enum_range(st, &r, "TcpStreamResult");
                ExprInfo::with_lin(LinExpr::var(r), Type::Enum("TcpStreamResult".to_string()))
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
                let r = st.fresh_input("net_connect");
                self.assume_enum_range(st, &r, "TcpStreamResult");
                ExprInfo::with_lin(LinExpr::var(r), Type::Enum("TcpStreamResult".to_string()))
            }
            "net.send" => {
                let mut data_len: Option<LinExpr> = None;
                if args.len() != 2 {
                    self.emit_fn_diag(
                        f,
                        "E_ARITY_MISMATCH",
                        &expr.span,
                        format!("`net.send` expects 2 args (stream, data), got {}", args.len()),
                        None,
                        "call `net.send(stream, data)` with a live `TcpStream@Open` and `Slice<u8>`".to_string(),
                    );
                } else {
                    self.check_os_handle_arg(
                        f,
                        st,
                        &args[0],
                        &arg_infos[0],
                        HandleUse {
                            expected: &["TcpStream"],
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
            "net.recv" => {
                self.require_effect(f, "mem", callee, &expr.span);
                let mut out_len: Option<LinExpr> = None;
                if args.len() != 2 {
                    self.emit_fn_diag(
                        f,
                        "E_ARITY_MISMATCH",
                        &expr.span,
                        format!("`net.recv` expects 2 args (stream, out), got {}", args.len()),
                        None,
                        "call `net.recv(stream, out)` with a live `TcpStream@Open` and mutable `Slice<u8>`".to_string(),
                    );
                } else {
                    self.check_os_handle_arg(
                        f,
                        st,
                        &args[0],
                        &arg_infos[0],
                        HandleUse {
                            expected: &["TcpStream"],
                            consume: false,
                            callee,
                        },
                    );
                    if arg_infos[1].is_freed_slice {
                        self.emit_fn_diag(
                            f,
                            "E_USE_AFTER_FREE",
                            &args[1].span,
                            format!("use-after-free: output slice `{}` passed to `net.recv` derives from a freed buffer", args[1].to_source()),
                            Some(format!("backing buffer of `{}` live", args[1].to_source())),
                            "call `net.recv` before freeing the backing buffer".to_string(),
                        );
                    }
                    if arg_infos[1].is_view || matches!(args[1].kind, ExprKind::Str(_)) {
                        self.emit_fn_diag(
                            f,
                            "E_VIEW_MUTATE",
                            &args[1].span,
                            format!(
                                "cannot receive into read-only `view` slice `{}` via `net.recv`",
                                args[1].to_source()
                            ),
                            Some(format!("mutable Slice<u8> for {}", args[1].to_source())),
                            "pass a mutable `Slice<u8>` buffer to `net.recv`".to_string(),
                        );
                    }
                    let is_u8_slice =
                        matches!(&arg_infos[1].ty, Some(Type::Slice(elem)) if **elem == Type::U8);
                    if !is_u8_slice && !matches!(args[1].kind, ExprKind::Str(_)) {
                        self.emit_fn_diag(
                            f,
                            "E_TYPE_MISMATCH",
                            &args[1].span,
                            "`net.recv` second argument `out` must be a mutable `Slice<u8>`"
                                .to_string(),
                            None,
                            "pass a mutable `Slice<u8>` buffer to `net.recv`".to_string(),
                        );
                    }
                    out_len = arg_infos[1].slice_len.clone();
                }
                let r = st.fresh_input("net_recv");
                st.assume_i64_range(&r);
                st.path_conds
                    .push(Formula::ge(LinExpr::var(&r), LinExpr::constant(-4095)));
                if let Some(olen) = out_len {
                    st.path_conds.push(Formula::le(LinExpr::var(&r), olen));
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
                        "call `net.close(handle)` with an owned `TcpStream@Open` or `TcpListener@Open`".to_string(),
                    );
                } else {
                    self.check_os_handle_arg(
                        f,
                        st,
                        &args[0],
                        &arg_infos[0],
                        HandleUse {
                            expected: &["TcpStream", "TcpListener"],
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
        let expected_display = expected_resources
            .iter()
            .map(|r| format!("{}@Open", r))
            .collect::<Vec<_>>()
            .join(" or ");
        let Some(Type::Resource {
            ref name,
            ref state,
        }) = arg_info.ty
        else {
            let got = arg_info
                .ty
                .as_ref()
                .map(|t| t.display())
                .unwrap_or_else(|| "unknown".to_string());
            self.emit_fn_diag(
                f,
                "E_TYPE_MISMATCH",
                &arg.span,
                format!(
                    "`{}` expects a linear OS handle ({}), got `{}`",
                    callee, expected_display, got
                ),
                Some(format!("handle: {}", expected_display)),
                format!(
                    "pass a live {} handle obtained by matching the Result enum",
                    expected_display
                ),
            );
            return;
        };
        if !expected_resources.contains(&name.as_str()) || state != "Open" {
            self.emit_fn_diag(
                f,
                "E_TYPE_MISMATCH",
                &arg.span,
                format!(
                    "`{}` expects {}, got `{}@{}`",
                    callee, expected_display, name, state
                ),
                Some(format!("handle: {}", expected_display)),
                format!("pass a live {} handle to `{}`", expected_display, callee),
            );
            return;
        }
        if let ExprKind::Var(vname) = &arg.kind {
            if let Some((rname, own, status)) = st.linear_state.get(vname).cloned() {
                if consume && own == Ownership::View {
                    self.emit_fn_diag(
                        f,
                        "E_VIEW_MOVE",
                        &arg.span,
                        format!(
                            "cannot close borrowed `view` handle '{}' via `{}`",
                            vname, callee
                        ),
                        Some(format!("own {}@Open", rname)),
                        format!("pass an `own {}@Open` handle to `{}`", rname, callee),
                    );
                }
                if let ResourceStatus::Live(_) = status {
                    if consume {
                        st.linear_state.insert(
                            vname.clone(),
                            (rname, own, ResourceStatus::Consumed(arg.span.line)),
                        );
                    }
                }
            }
        }
    }
}
