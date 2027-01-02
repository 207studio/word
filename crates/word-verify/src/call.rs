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

fn append_arguments<'a>(
    path: &[u32],
    cx: &'a CallCx<'_>,
    sig: &'a FnDecl,
    st: &VerifyState,
) -> Option<(crate::state::AppendInput<'a>, &'a Type)> {
    let ([at], [base, item], [receiver, value]) = (path, cx.args, sig.params.as_slice()) else {
        return None;
    };
    let ExprKind::Var(root) = &base.kind else {
        return None;
    };
    if receiver.ownership != Ownership::Inout
        || value.ownership != Ownership::Own
        || sig.ret_ty != Type::Unit
        || !matches!(cx.target, Callee::Direct(_))
    {
        return None;
    }
    let stmt = cx.f.body.get(*at as usize)?;
    let prior = cx.f.body.get(at.checked_sub(1)? as usize)?;
    let name = word_verify_borrow::temporary_input(prior, item)?;
    if !matches!(&stmt.kind, StmtKind::Expr(e) if e.span==cx.expr.span) || root == name {
        return None;
    }
    if st.linear_state.contains_key(name) {
        return None;
    }
    Some((
        st.append_input(*at, root, name, format_temporary(prior)),
        &value.ty,
    ))
}

fn format_temporary(stmt: &Stmt) -> Option<(&str, &str)> {
    let StmtKind::LetMatch { arms, .. } = &stmt.kind else {
        return None;
    };
    let body = &arms.first()?.body;
    let StmtKind::Let { name, value, .. } = &body.first()?.kind else {
        return None;
    };
    let ExprKind::Call { callee, .. } = &value.kind else {
        return None;
    };
    let StmtKind::Expr(result) = &body.last()?.kind else {
        return None;
    };
    (name.starts_with("__format_") && matches!(&result.kind, ExprKind::Var(v) if v == name))
        .then_some((name, callee))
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
        let append = signature
            .as_ref()
            .filter(|_| outer.is_none())
            .and_then(|sig| append_arguments(self.facts.path.ordinals(), &cx, sig, st));
        let result = self.judge_call(&cx, st);
        if st.sequences.len() > sequences {
            st.pin_sequence_extents(start);
            if let Some((input, _)) = append.filter(|(_, ty)| self.drop_info.needs_drop(ty)) {
                st.compact_append(input);
            }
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

#[cfg(test)]
pub(crate) mod tests_m2_straight_line {
    use std::time::Instant;
    use word_ast::{ExprKind, StmtKind};

    fn check(n: usize, tail: &str) -> Vec<crate::Diagnostic> {
        let pushes: String = (0..n).map(|i| format!("v.push(f\"item{i}\");\n")).collect();
        let src = format!("fn straight() -> i64 eff {{ mem }} {{ let v: Vec<String> = vec_new();\n{pushes}{tail} }}");
        check_source(n, &src)
    }

    pub(crate) fn check_source(n: usize, src: &str) -> Vec<crate::Diagnostic> {
        let start = Instant::now();
        let mut program = crate::tests_p3::workspace(&[
            (
                "std-core",
                include_str!("../../../std/word-std/crates/std-core/src/lib.word"),
            ),
            (
                "storage",
                include_str!("../../../std/word-std/crates/std-alloc/src/lib.word"),
            ),
            (
                "std-collections",
                include_str!("../../../std/word-std/crates/std-collections/src/lib.word"),
            ),
            ("client", src),
        ]);
        for stmt in &mut program.functions.last_mut().unwrap().body {
            let StmtKind::Expr(e) = &mut stmt.kind else {
                continue;
            };
            let ExprKind::MethodCall { args, .. } = &mut e.kind else {
                continue;
            };
            for arg in args {
                let ExprKind::MatchExpr { arms, .. } = &mut arg.kind else {
                    continue;
                };
                let StmtKind::Let { value, .. } = &mut arms[0].body[0].kind else {
                    continue;
                };
                let ExprKind::Call { callee, .. } = &mut value.kind else {
                    continue;
                };
                assert_eq!(callee, "std_collections::string_new");
                *callee = "string_new".into();
            }
        }
        let mut policy = crate::CrateCapPolicy::unrestricted();
        policy
            .sealed
            .insert("storage".into(), ["raw_mem".into()].into());
        policy
            .model_sources
            .insert("std-collections".into(), ["storage".into()].into());
        let p = word_mono::elaborate_program_with(&program, |resolved| {
            crate::checked_closure_plan_with_policy(resolved, &policy)
        })
        .unwrap();
        let mono = Instant::now();
        let hir = word_hir::build_hir(&p);
        let built = Instant::now();
        let mut v = crate::Verifier::new_with_hir(&p, &hir, "linux-x64").with_cap_policy(policy);
        let init = Instant::now();
        v.prepare();
        let prep = Instant::now();
        let mut d = v.preparation_diags.clone();
        let i = p
            .functions
            .iter()
            .position(|f| f.name == "straight")
            .unwrap();
        let mut cx = crate::UnitCx::new(&v.frozen);
        let counts = cx.verify_fn(crate::unit::UnitId::Function(i));
        d.extend(cx.diagnostics);
        let end = Instant::now();
        let ms = |a: Instant, b: Instant| (b - a).as_secs_f64() * 1000.;
        eprintln!(
            "n={n} parse_mono={:.3}ms hir={:.3}ms init={:.3}ms prepare={:.3}ms verify={:.3}ms total={:.3}ms checks={counts:?} errors={}",
            ms(start, mono),
            ms(mono, built),
            ms(built, init),
            ms(init, prep),
            ms(prep, end),
            ms(start, end),
            d.len()
        );
        d
    }

    #[test]
    fn adjacent_pushes_preserve_interpolation_mutations() {
        let src = r#"fn bump(inout y:i64) -> i64 req y < 100 ens y == old(y) + 1 {
            y = y + 1;
            ret y;
        }
        fn straight() -> i64 ens ret == 2 eff { mem } {
            let v: Vec<String> = vec_new();
            let y: i64 = 0;
            v.push(f"a{bump(y)}");
            v.push(f"b{bump(y)}");
            assert(y == 2);
            ret y;
        }"#;
        let good = check_source(2, src);
        assert!(good.is_empty(), "{good:?}");
        let bad = check_source(2, &src.replace("assert(y == 2)", "assert(y == 3)"));
        assert_eq!(bad.len(), 1, "{bad:?}");
        assert_eq!(bad[0].code, "E_ASSERT_FAIL", "{bad:?}");
    }

    #[test]
    fn repeated_pushes_preserve_read_only_interpolation() {
        let pushes = "v.push(f\"item{i}\");\n".repeat(300);
        let src = format!(
            "fn straight(i:i64) -> i64 ens ret == 300 eff {{ mem }} {{
                let v: Vec<String> = vec_new();
                {pushes}
                ret v.len();
            }}"
        );
        let good = check_source(300, &src);
        assert!(good.is_empty(), "{good:?}");
    }

    #[test]
    fn pushed_string_bounds() {
        for n in [100, 200, 300] {
            let good = check(
                n,
                &format!(
                    "let last = v.at({}); let _n = last.len(); ret v.len() - {n};",
                    n - 1
                ),
            );
            assert!(good.is_empty(), "{good:?}");
        }
        let bad = check(300, "let s = v.at(300); ret 0;");
        assert_eq!(bad.len(), 1, "{bad:?}");
        assert_eq!(bad[0].code, "E_PRECOND_FAIL", "{bad:?}");
        let model = bad[0].counterexample.as_ref().unwrap();
        assert_eq!((model["i"], model["v.len"]), (300, 300));
    }

    #[test]
    fn pushed_string_ownership() {
        for (tail, code) in [
            (
                "let t = string_new(); v.push(t); ret t.len();",
                "E_USE_AFTER_MOVE",
            ),
            (
                "let s = v.at(1); v.push(string_new()); ret s.len();",
                "E_ALIAS_CONFLICT",
            ),
        ] {
            let d = check(4, tail);
            assert!(d.iter().any(|diag| diag.code == code), "{d:?}");
        }
    }
}
