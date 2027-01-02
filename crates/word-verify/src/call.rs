use crate::hir_view::Callee;
use crate::intrinsics::CallArgs;
use crate::state::{ExprInfo, VerifyState};
use crate::UnitCx;
use word_ast::ast::*;
use word_smt::LinExpr;

#[derive(Clone, Copy)]
pub(crate) struct CallCx<'a> {
    pub(crate) f: &'a FnDecl,
    pub(crate) expr: &'a Expr,
    pub(crate) callee: &'a str,
    pub(crate) args: &'a [Expr],
    pub(crate) type_args: &'a [Type],
    pub(crate) arg_infos: &'a [ExprInfo],
    pub(crate) arg_lins: &'a [Option<LinExpr>],
    pub(crate) target: &'a Callee,
}

impl<'a> UnitCx<'_, 'a> {
    #[inline(never)]
    pub(crate) fn verify_call(
        &mut self,
        f: &FnDecl,
        expr: &Expr,
        st: &mut VerifyState,
        callee: &str,
        args: &[Expr],
        type_args: &[Type],
    ) -> ExprInfo {
        match callee {
            "thread.spawn" => return self.verify_spawn(f, expr, args, st),
            "thread.join" | "thread.wait" => return self.verify_join(f, expr, callee, args, st),
            _ => {}
        }
        let target = if st.var_types.contains_key(callee) {
            Callee::Static
        } else {
            self.callee_of(f, self.facts.expr, callee)
        };
        let signature = self.target_sig(f, &target, callee, type_args);
        let mut expected: Vec<Type> = match &signature {
            Some(sig) => sig
                .params
                .iter()
                .map(|p| self.resolve_type(&p.ty, &sig.name, &sig.crate_name, &p.span))
                .collect(),
            None => Vec::new(),
        };
        if callee == "mem.put" && type_args.len() == 1 {
            let ty = self.resolve_type(&type_args[0], &f.name, &f.crate_name, &expr.span);
            expected = vec![Type::I64, Type::I64, ty];
        }
        let mut arg_infos = Vec::with_capacity(args.len());
        for (i, a) in args.iter().enumerate() {
            let element = match arg_infos.first() {
                Some(ExprInfo {
                    ty: Some(Type::Slice(elem)),
                    ..
                }) if callee.starts_with("slice.") => Some((**elem).clone()),
                _ => None,
            };
            let nested = matches!(target, Callee::Direct(_))
                && matches!(a.kind, ExprKind::Call { .. })
                && signature.as_ref().is_some_and(|sig| {
                    sig.params
                        .get(i)
                        .is_some_and(|p| p.ownership == Ownership::Inout)
                });
            let previous = std::mem::replace(&mut self.facts.inout_argument, nested);
            arg_infos.push(
                self.with_child(i, |cx| match expected.get(i).or(element.as_ref()) {
                    Some(ty) => cx.verify_value(f, a, ty, st),
                    None => cx.verify_expr_info(f, a, st),
                }),
            );
            self.facts.inout_argument = previous;
        }
        let arg_lins: Vec<Option<LinExpr>> = arg_infos.iter().map(|i| i.lin.clone()).collect();
        let cx = CallCx {
            f,
            expr,
            callee,
            args,
            type_args,
            arg_infos: &arg_infos,
            arg_lins: &arg_lins,
            target: &target,
        };
        let outer = if signature.as_ref().is_some_and(|sig| {
            sig.ret_ownership == Ownership::View
                && !sig.is_extern_c
                && sig
                    .params
                    .iter()
                    .all(|p| matches!(p.ownership, Ownership::View | Ownership::Copy))
        }) {
            st.scope_index_read(args, &arg_lins)
        } else {
            None
        };
        let start = st.path_conds.len();
        let sequences = st.sequences.len();
        let result = self.judge_call(&cx, st);
        if st.sequences.len() > sequences {
            st.pin_sequence_extents(start);
        }
        if let Some(mut facts) = outer {
            facts.extend(st.path_conds.iter().skip(start).cloned());
            st.path_conds = facts;
        }
        result
    }

    #[inline(never)]
    fn judge_call(&mut self, cx: &CallCx<'_>, st: &mut VerifyState) -> ExprInfo {
        let CallCx {
            f,
            expr,
            callee,
            args,
            type_args,
            arg_infos,
            arg_lins,
            target,
        } = *cx;

        let output = matches!(
            callee,
            "io.print"
                | "io.println"
                | "io.write"
                | "io.print_i64"
                | "io.write_str"
                | "io.write_slice"
        );
        if callee.contains('.')
            && !output
            && !callee.starts_with("slice.")
            && !matches!(
                callee,
                "mem.put"
                    | "fmt.float_byte"
                    | "math.sqrt_f64"
                    | "bits.popcount"
                    | "bits.clz"
                    | "bits.ctz"
            )
        {
            for (info, a) in arg_infos.iter().zip(args) {
                if info.ty.as_ref().is_some_and(Type::is_float) {
                    self.type_mismatch(
                        f,
                        &a.span,
                        format!("`{}` does not accept the float `{}`", callee, a.to_source()),
                    );
                }
            }
        }

        match target {
            Callee::Direct(_) | Callee::Iface | Callee::Static => {
                return self.judge_user_call(cx, st)
            }
            Callee::Builtin | Callee::Unresolved => {}
        }

        if IntegerTransform::from_name(callee) == Some(IntegerTransform::Binary) && args.len() == 2
        {
            return self.judge_numeric_call(cx, st);
        }
        if callee == "str.ptr" || callee == "str.len" {
            return self.judge_str_call(cx, st);
        }

        // =========================================================================
        // WORD v2.0 First-Class Verified Zero-Copy Slice Intrinsics (ZERO raw_mem!)
        // =========================================================================
        if callee.starts_with("slice.") {
            return self.verify_slice_intrinsic(
                f,
                CallArgs {
                    callee,
                    args,
                    infos: arg_infos,
                    lins: arg_lins,
                },
                &expr.span,
                st,
            );
        }

        if output {
            return self.judge_io_call(cx, st);
        }
        if callee.contains('.') || matches!(callee, "bits_i64_to_u64" | "bits_u64_to_i64") {
            self.check_target(f, callee, &expr.span);
            if let Some(result) = self.judge_runtime_call(cx, st) {
                return result;
            }
            if let Some(info) = self.verify_sys_intrinsic(
                f,
                expr,
                type_args,
                CallArgs {
                    callee,
                    args,
                    infos: arg_infos,
                    lins: arg_lins,
                },
                st,
            ) {
                return info;
            }
        }

        if callee == "clock.now_ns" {
            return self.judge_clock_call(cx, st);
        }
        if callee.starts_with("mem.") {
            return self.judge_mem_call(cx, st);
        }
        // =========================================================================
        // WORD v2.1 Verified POSIX `fs.*` and `net.*` Intrinsics (ZERO raw_mem!)
        // =========================================================================
        if callee.starts_with("fs.") {
            return self.judge_fs_call(cx, st);
        }
        if callee.starts_with("net.") {
            return self.judge_net_call(cx, st);
        }
        if callee.starts_with("os.") {
            return self.judge_os_call(cx, st);
        }
        if callee.starts_with("hw.") {
            return self.judge_hw_call(cx, st);
        }

        self.judge_user_call(cx, st)
    }

    fn judge_str_call(&mut self, cx: &CallCx<'_>, st: &mut VerifyState) -> ExprInfo {
        let CallCx {
            callee,
            args,
            arg_infos,
            f,
            expr,
            ..
        } = *cx;
        let ([arg], [info]) = (args, arg_infos) else {
            self.emit_fn_diag(
                f,
                "E_ARITY_MISMATCH",
                &expr.span,
                format!("`{callee}` expects one argument"),
                None,
                "pass a string or a slice".into(),
            );
            return ExprInfo::none();
        };
        let ty = self.known_type(f, info, arg);
        if !matches!(ty, Some(Type::Slice(_)))
            && !(callee == "str.ptr" && ty.as_ref().is_some_and(Type::is_integer))
        {
            self.type_mismatch(
                f,
                &arg.span,
                format!(
                    "`{callee}` expected a string or slice, got `{}`",
                    arg.to_source()
                ),
            );
            return ExprInfo::none();
        }
        if callee == "str.len" {
            if let ExprKind::Str(s) = &arg.kind {
                return ExprInfo::with_lin(LinExpr::constant(s.len() as i128), Type::I64);
            }
            if let Some(len) = &info.slice_len {
                return ExprInfo::with_lin(len.clone(), Type::I64);
            }
        }
        let r = st.fresh("str");
        st.assume_i64_range(&r);
        ExprInfo::with_lin(LinExpr::var(r), Type::I64)
    }
}
