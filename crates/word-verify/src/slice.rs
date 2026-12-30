use crate::intrinsics::CallArgs;
use crate::smt_bridge::Obligation;
use crate::state::{ExprInfo, VerifyState};
use crate::UnitCx;
use std::collections::BTreeSet;
use word_ast::ast::*;
use word_smt::{Formula, LinExpr};

impl<'a> UnitCx<'_, 'a> {
    pub(crate) fn verify_slice_intrinsic(
        &mut self,
        f: &FnDecl,
        call: CallArgs<'_>,
        span: &Span,
        st: &mut VerifyState,
    ) -> ExprInfo {
        let callee = call.callee;
        match callee {
            "slice.len" => self.slice_len_op(f, call, span, st),
            "slice.from_str" => self.slice_from_str(f, call, span),
            "slice.from_buf" => self.slice_from_buf(f, call, span, st),
            "slice.from_array" => self.slice_from_array(f, call, span, st),
            "slice.sub" | "slice.subslice" => self.slice_sub(f, call, span, st),
            "slice.load_u8" | "slice.load_i64" | "slice.get" => self.slice_load(f, call, span, st),
            "slice.store_u8" | "slice.store_i64" | "slice.set" => {
                self.slice_store(f, call, span, st)
            }
            _ => {
                self.emit_fn_diag(
                    f,
                    "E_UNKNOWN_FN",
                    span,
                    format!("unknown slice intrinsic `{}`", callee),
                    None,
                    "use `slice.len`, `slice.from_buf`, `slice.from_array`, `slice.from_str`, `slice.sub`, `slice.load_u8`, `slice.load_i64`, `slice.store_u8`, or `slice.store_i64`".to_string(),
                );
                ExprInfo::none()
            }
        }
    }

    fn slice_len_op(
        &mut self,
        f: &FnDecl,
        call: CallArgs<'_>,
        span: &Span,
        st: &mut VerifyState,
    ) -> ExprInfo {
        let CallArgs {
            args,
            infos: arg_infos,
            ..
        } = call;
        if args.len() != 1 {
            self.emit_fn_diag(
                f,
                "E_ARITY_MISMATCH",
                span,
                format!("`slice.len` expects 1 arg, got {}", args.len()),
                None,
                "call `slice.len(s)` with a single `Slice<T>`".to_string(),
            );
            return ExprInfo::none();
        }
        if let Some(ref slen) = arg_infos[0].slice_len {
            ExprInfo::with_lin(slen.clone(), Type::I64)
        } else if let ExprKind::Str(lit) = &args[0].kind {
            ExprInfo::with_lin(LinExpr::constant(lit.len() as i128), Type::I64)
        } else {
            self.emit_fn_diag(
                f,
                "E_TYPE_MISMATCH",
                &args[0].span,
                format!(
                    "`slice.len` requires a `Slice<T>` argument, got `{}`",
                    args[0].to_source()
                ),
                None,
                "pass a `Slice<T>` value to `slice.len`".to_string(),
            );
            let r = st.fresh("slice_len");
            st.assume_slice_len_range(&r);
            ExprInfo::with_lin(LinExpr::var(r), Type::I64)
        }
    }

    fn slice_from_str(&mut self, f: &FnDecl, call: CallArgs<'_>, span: &Span) -> ExprInfo {
        let CallArgs { args, .. } = call;
        if args.len() != 1 {
            self.emit_fn_diag(
                f,
                "E_ARITY_MISMATCH",
                span,
                format!(
                    "`slice.from_str` expects 1 string literal arg, got {}",
                    args.len()
                ),
                None,
                "call `slice.from_str(\"...\")`".to_string(),
            );
            return ExprInfo::none();
        }
        if let ExprKind::Str(lit) = &args[0].kind {
            ExprInfo {
                lin: None,
                ty: Some(Type::Slice(Box::new(Type::U8))),
                slice_len: Some(LinExpr::constant(lit.len() as i128)),
                is_view: true,
                ..ExprInfo::none()
            }
        } else {
            self.emit_fn_diag(
                f,
                "E_TYPE_MISMATCH",
                &args[0].span,
                "`slice.from_str` requires a string literal".to_string(),
                None,
                "pass a string literal like `slice.from_str(\"hello\")`".to_string(),
            );
            ExprInfo::none()
        }
    }

    fn slice_from_buf(
        &mut self,
        f: &FnDecl,
        call: CallArgs<'_>,
        span: &Span,
        st: &mut VerifyState,
    ) -> ExprInfo {
        let CallArgs {
            callee,
            args,
            lins: arg_lins,
            ..
        } = call;
        // ONLY needs `eff { mem }`, NOT `raw_mem`!
        self.require_effect(f, "mem", callee, span);
        if args.len() != 3 {
            self.emit_fn_diag(
                f,
                "E_ARITY_MISMATCH",
                span,
                format!(
                    "`slice.from_buf` expects 3 args (buf, off, len), got {}",
                    args.len()
                ),
                None,
                "call `slice.from_buf(buf, off, len)`".to_string(),
            );
            return ExprInfo::none();
        }
        let mut buf_origins = BTreeSet::new();
        let mut is_freed_slice = false;
        let tracked_cap = if let ExprKind::Var(bname) = &args[0].kind {
            buf_origins.insert(bname.clone());
            if st.freed_bufs.contains(bname) {
                is_freed_slice = true;
                self.emit_fn_diag(
                    f,
                    "E_USE_AFTER_FREE",
                    span,
                    format!(
                        "use-after-free: buffer `{}` was freed before `slice.from_buf`",
                        bname
                    ),
                    Some(format!("`{}` live before slice.from_buf", bname)),
                    format!(
                        "create slice from `{}` before calling `mem.free({}, ...)`",
                        bname, bname
                    ),
                );
            }
            st.buf_caps
                .get(bname)
                .cloned()
                .filter(|_| !self.untracked.contains(span))
        } else {
            None
        };
        if let Some(cap) = tracked_cap {
            if let (Some(ref off), Some(ref len)) = (&arg_lins[1], &arg_lins[2]) {
                if let Some(end) = off.checked_add(len) {
                    let goal = Formula::And(vec![
                        Formula::ge(off.clone(), LinExpr::constant(0)),
                        Formula::ge(len.clone(), LinExpr::constant(0)),
                        Formula::le(end, cap),
                    ]);
                    if self.check_obligation(
                        f,
                        st,
                        &goal,
                        Obligation {
                            code: "E_SLICE_BOUNDS",
                            msg: &format!(
                                "`slice.from_buf({}, {}, {})` exceeds tracked buffer capacity",
                                args[0].to_source(),
                                args[1].to_source(),
                                args[2].to_source()
                            ),
                            violated: Some(format!(
                                "0 <= {1} && 0 <= {2} && {1} + {2} <= cap({0})",
                                args[0].to_source(),
                                args[1].to_source(),
                                args[2].to_source()
                            )),
                            span,
                            hint: &format!(
                                "prove `0 <= {0} && 0 <= {1} && {0} + {1} <= cap` via `req`/`if`",
                                args[1].to_source(),
                                args[2].to_source()
                            ),
                        },
                    ) {
                        st.eliminated_bounds_checks += 1;
                    }
                } else {
                    self.emit_fn_diag(
                        f,
                        "E_SLICE_BOUNDS",
                        span,
                        "`slice.from_buf` offset + len overflow".to_string(),
                        None,
                        "constrain `off` and `len` within buffer capacity".to_string(),
                    );
                }
            } else {
                self.emit_fn_diag(
                    f,
                    "E_SLICE_BOUNDS",
                    span,
                    "`slice.from_buf` requires linear `off` and `len` expressions".to_string(),
                    None,
                    "bind `off` and `len` with linear bounds <= buffer capacity".to_string(),
                );
            }
        } else {
            self.emit_fn_diag(
                f,
                "E_SLICE_BOUNDS",
                span,
                format!("`slice.from_buf` buffer `{}` has no statically proven capacity", args[0].to_source()),
                Some(format!("buf_cap({}) known", args[0].to_source())),
                format!("allocate `{}` via `let {} = mem.alloc(cap)` in the same scope before calling `slice.from_buf`", args[0].to_source(), args[0].to_source()),
            );
        }
        let res_len = arg_lins[2].clone().unwrap_or_else(|| {
            let l = st.fresh("buf_slice_len");
            st.assume_slice_len_range(&l);
            LinExpr::var(l)
        });
        ExprInfo {
            lin: None,
            ty: Some(Type::Slice(Box::new(Type::U8))),
            slice_len: Some(res_len),
            is_view: false,
            buf_origins,
            is_freed_slice,
            ..ExprInfo::none()
        }
    }

    fn slice_from_array(
        &mut self,
        f: &FnDecl,
        call: CallArgs<'_>,
        span: &Span,
        st: &mut VerifyState,
    ) -> ExprInfo {
        let CallArgs {
            args,
            infos: arg_infos,
            lins: arg_lins,
            ..
        } = call;
        // PURE — needs NO effects!
        if args.len() != 3 {
            self.emit_fn_diag(
                f,
                "E_ARITY_MISMATCH",
                span,
                format!(
                    "`slice.from_array` expects 3 args (arr, off, len), got {}",
                    args.len()
                ),
                None,
                "call `slice.from_array(arr, off, len)`".to_string(),
            );
            return ExprInfo::none();
        }
        let (elem_ty, arr_n) = match &arg_infos[0].ty {
            Some(Type::Array(et, n)) => ((**et).clone(), *n),
            _ => {
                self.emit_fn_diag(
                    f,
                    "E_TYPE_MISMATCH",
                    &args[0].span,
                    format!(
                        "`slice.from_array` first argument `{}` must be a fixed array `[T; N]`",
                        args[0].to_source()
                    ),
                    None,
                    "pass a `[T; N]` array variable to `slice.from_array`".to_string(),
                );
                return ExprInfo::none();
            }
        };
        if let (Some(ref off), Some(ref len)) = (&arg_lins[1], &arg_lins[2]) {
            if let Some(end) = off.checked_add(len) {
                let goal = Formula::And(vec![
                    Formula::ge(off.clone(), LinExpr::constant(0)),
                    Formula::ge(len.clone(), LinExpr::constant(0)),
                    Formula::le(end, LinExpr::constant(arr_n as i128)),
                ]);
                if self.check_executable(
                    crate::hir_view::CheckAt::SliceRange,
                    f,
                    st,
                    &goal,
                    Obligation {
                        code: "E_SLICE_BOUNDS",
                        msg: &format!(
                            "`slice.from_array({}, {}, {})` out of array bounds (len = {})",
                            args[0].to_source(),
                            args[1].to_source(),
                            args[2].to_source(),
                            arr_n
                        ),
                        violated: Some(format!(
                            "0 <= {0} && 0 <= {1} && {0} + {1} <= {2}",
                            args[1].to_source(),
                            args[2].to_source(),
                            arr_n
                        )),
                        span,
                        hint: &format!(
                            "prove `0 <= {0} && 0 <= {1} && {0} + {1} <= {2}` via `req`/`if`",
                            args[1].to_source(),
                            args[2].to_source(),
                            arr_n
                        ),
                    },
                ) {
                    st.eliminated_bounds_checks += 1;
                }
            } else {
                self.emit_fn_diag(
                    f,
                    "E_SLICE_BOUNDS",
                    span,
                    "`slice.from_array` offset + len overflow".to_string(),
                    None,
                    format!("constrain `off` and `len` within [0, {}]", arr_n),
                );
            }
        } else {
            self.emit_fn_diag(
                f,
                "E_SLICE_BOUNDS",
                span,
                "`slice.from_array` requires linear `off` and `len` expressions".to_string(),
                None,
                format!("guard `0 <= off && 0 <= len && off + len <= {}`", arr_n),
            );
        }
        let res_len = arg_lins[2].clone().unwrap_or_else(|| {
            let l = st.fresh("arr_slice_len");
            st.assume_slice_len_range(&l);
            LinExpr::var(l)
        });
        let mut view = ExprInfo {
            lin: None,
            ty: Some(Type::Slice(Box::new(elem_ty))),
            slice_len: Some(res_len),
            is_view: arg_infos[0].is_view || self.invariant_owner(st, &args[0]).is_some(),
            buf_origins: arg_infos[0].buf_origins.clone(),
            is_freed_slice: arg_infos[0].is_freed_slice,
            is_stack_slice: true,
            ..ExprInfo::none()
        };
        if let Some(off) = &arg_lins[1] {
            let id = crate::summary::field_path(&args[0])
                .and_then(|name| st.ssa_map.get(&crate::quantified::cells(&name)).cloned())
                .or_else(|| self.literal_cells(&arg_infos[0]));
            if let Some(id) = id {
                let cells = if off.as_const() == Some(0) {
                    id
                } else {
                    let key = self.theory.borrow_mut().scalar();
                    self.slice_offsets.insert(key.clone(), (id, off.clone()));
                    key
                };
                view.struct_field_ssas.insert("$cells".into(), cells);
            }
        }
        view
    }

    fn slice_sub(
        &mut self,
        f: &FnDecl,
        call: CallArgs<'_>,
        span: &Span,
        st: &mut VerifyState,
    ) -> ExprInfo {
        let CallArgs {
            callee,
            args,
            infos: arg_infos,
            lins: arg_lins,
        } = call;
        // PURE / zero-copy!
        if args.len() != 3 {
            self.emit_fn_diag(
                f,
                "E_ARITY_MISMATCH",
                span,
                format!(
                    "`{}` expects 3 args (s, lo, hi), got {}",
                    callee,
                    args.len()
                ),
                None,
                format!("call `{}(s, lo, hi)`", callee),
            );
            return ExprInfo::none();
        }
        if arg_infos[0].is_freed_slice {
            self.emit_fn_diag(
                f,
                "E_USE_AFTER_FREE",
                span,
                format!(
                    "use-after-free: slice `{}` passed to `{}` derives from a freed buffer",
                    args[0].to_source(),
                    callee
                ),
                Some(format!("backing buffer of `{}` live", args[0].to_source())),
                format!(
                    "do not subslice `{}` after freeing its backing buffer",
                    args[0].to_source()
                ),
            );
        }
        let elem_ty = match &arg_infos[0].ty {
            Some(Type::Slice(et)) => (**et).clone(),
            _ => {
                self.emit_fn_diag(
                    f,
                    "E_TYPE_MISMATCH",
                    &args[0].span,
                    format!(
                        "`{}` first argument `{}` must be a `Slice<T>`",
                        callee,
                        args[0].to_source()
                    ),
                    None,
                    "pass a `Slice<T>` value to `slice.sub`".to_string(),
                );
                return ExprInfo::none();
            }
        };
        let mut res_len = None;
        if let (Some(ref slen), Some(ref lo), Some(ref hi)) =
            (&arg_infos[0].slice_len, &arg_lins[1], &arg_lins[2])
        {
            let goal = Formula::And(vec![
                Formula::ge(lo.clone(), LinExpr::constant(0)),
                Formula::le(lo.clone(), hi.clone()),
                Formula::le(hi.clone(), slen.clone()),
            ]);
            if self.check_executable(
                crate::hir_view::CheckAt::SliceRange,
                f,
                st,
                &goal,
                Obligation {
                    code: "E_SLICE_BOUNDS",
                    msg: &format!("`{}({}, {}, {})` subslice bounds unproven (must prove `0 <= lo <= hi <= s.len`)", callee, args[0].to_source(), args[1].to_source(), args[2].to_source()),
                    violated: Some(format!("0 <= {1} && {1} <= {2} && {2} <= {0}.len", args[0].to_source(), args[1].to_source(), args[2].to_source())),
                    span,
                    hint: &format!("guard `0 <= {1} && {1} <= {2} && {2} <= {0}.len` via `req` or `if`", args[0].to_source(), args[1].to_source(), args[2].to_source()),
                },
            ) {
                st.eliminated_bounds_checks += 1;
            }
            res_len = hi.checked_sub(lo);
        } else {
            self.emit_fn_diag(
                f,
                "E_SLICE_BOUNDS",
                span,
                format!("`{}` requires linear `lo` and `hi` bounds", callee),
                Some(format!(
                    "0 <= lo && lo <= hi && hi <= {}.len",
                    args[0].to_source()
                )),
                format!(
                    "guard `0 <= lo && lo <= hi && hi <= {}.len`",
                    args[0].to_source()
                ),
            );
        }
        let final_len = res_len.unwrap_or_else(|| {
            let l = st.fresh("sub_len");
            st.assume_slice_len_range(&l);
            LinExpr::var(l)
        });
        ExprInfo {
            lin: None,
            ty: Some(Type::Slice(Box::new(elem_ty))),
            slice_len: Some(final_len),
            is_view: arg_infos[0].is_view,
            buf_origins: arg_infos[0].buf_origins.clone(),
            is_freed_slice: arg_infos[0].is_freed_slice,
            is_stack_slice: arg_infos[0].is_stack_slice,
            ..ExprInfo::none()
        }
    }

    fn slice_load(
        &mut self,
        f: &FnDecl,
        call: CallArgs<'_>,
        span: &Span,
        st: &mut VerifyState,
    ) -> ExprInfo {
        let CallArgs {
            callee,
            args,
            infos: arg_infos,
            lins: arg_lins,
        } = call;
        // PURE — ZERO raw_mem!
        if args.len() != 2 {
            self.emit_fn_diag(
                f,
                "E_ARITY_MISMATCH",
                span,
                format!("`{}` expects 2 args (s, idx), got {}", callee, args.len()),
                None,
                format!("call `{}(s, idx)`", callee),
            );
            return ExprInfo::none();
        }
        if arg_infos[0].is_freed_slice {
            self.emit_fn_diag(
                f,
                "E_USE_AFTER_FREE",
                span,
                format!(
                    "use-after-free: slice `{}` read via `{}` derives from a freed buffer",
                    args[0].to_source(),
                    callee
                ),
                Some(format!("backing buffer of `{}` live", args[0].to_source())),
                format!(
                    "read from `{}` before calling `mem.free` on its backing buffer",
                    args[0].to_source()
                ),
            );
        }
        let elem_ty = match &arg_infos[0].ty {
            Some(Type::Slice(et)) => (**et).clone(),
            _ => {
                self.emit_fn_diag(
                    f,
                    "E_TYPE_MISMATCH",
                    &args[0].span,
                    format!(
                        "`{}` first argument `{}` must be a `Slice<T>`",
                        callee,
                        args[0].to_source()
                    ),
                    None,
                    format!("pass a `Slice<T>` to `{}`", callee),
                );
                return ExprInfo::none();
            }
        };
        if callee == "slice.load_u8" && elem_ty != Type::U8 {
            self.emit_fn_diag(
                f,
                "E_TYPE_MISMATCH",
                &args[0].span,
                format!(
                    "`slice.load_u8` expects `Slice<u8>`, got `Slice<{}>`",
                    elem_ty.display()
                ),
                None,
                "use `slice.load_i64` for `Slice<i64>` or pass a `Slice<u8>`".to_string(),
            );
        } else if callee == "slice.load_i64" && elem_ty != Type::I64 {
            self.emit_fn_diag(
                f,
                "E_TYPE_MISMATCH",
                &args[0].span,
                format!(
                    "`slice.load_i64` expects `Slice<i64>`, got `Slice<{}>`",
                    elem_ty.display()
                ),
                None,
                "use `slice.load_u8` for `Slice<u8>` or pass a `Slice<i64>`".to_string(),
            );
        }
        if let (Some(ref slen), Some(ref idx)) = (&arg_infos[0].slice_len, &arg_lins[1]) {
            let goal = Formula::And(vec![
                Formula::ge(idx.clone(), LinExpr::constant(0)),
                Formula::lt(idx.clone(), slen.clone()),
            ]);
            if self.check_executable(
                crate::hir_view::CheckAt::Index,
                f,
                st,
                &goal,
                Obligation {
                    code: "E_SLICE_BOUNDS",
                    msg: &format!("`{}({}, {})` out of bounds (must prove `0 <= idx && idx < {}.len`)", callee, args[0].to_source(), args[1].to_source(), args[0].to_source()),
                    violated: Some(format!("0 <= {1} && {1} < {0}.len", args[0].to_source(), args[1].to_source())),
                    span,
                    hint: &if matches!(&args[1].kind, ExprKind::Var(_)) {
                        format!("guard `if {1} >= 0 && {1} < {0}.len` or iterate with `for {1} in 0..{0}.len`", args[0].to_source(), args[1].to_source())
                    } else {
                        format!("guard `if {1} >= 0 && {1} < {0}.len`", args[0].to_source(), args[1].to_source())
                    },
                },
            ) {
                st.eliminated_bounds_checks += 1;
            }
        } else {
            self.emit_fn_diag(
                f,
                "E_SLICE_BOUNDS",
                span,
                format!(
                    "non-linear slice index `{}` in `{}` cannot be proven in [0, {}.len)",
                    args[1].to_source(),
                    callee,
                    args[0].to_source()
                ),
                Some(format!(
                    "0 <= {1} && {1} < {0}.len",
                    args[0].to_source(),
                    args[1].to_source()
                )),
                format!(
                    "guard index with `0 <= idx && idx < {}.len`",
                    args[0].to_source()
                ),
            );
        }
        let ret_ty = match callee {
            "slice.load_u8" => Type::U8,
            "slice.load_i64" => Type::I64,
            _ => elem_ty,
        };
        let loaded = self.load_element_info(&arg_infos[0], ret_ty, st, "slice_load");
        self.link_read(st, &args[0], arg_lins[1].as_ref(), &loaded);
        loaded
    }

    fn slice_store(
        &mut self,
        f: &FnDecl,
        call: CallArgs<'_>,
        span: &Span,
        st: &mut VerifyState,
    ) -> ExprInfo {
        let CallArgs {
            callee,
            args,
            infos: arg_infos,
            lins: arg_lins,
        } = call;
        // Requires `eff { mem }` (NOT `raw_mem`!) and mutable (non-view) slice!
        self.require_effect(f, "mem", callee, span);
        if args.len() != 3 {
            self.emit_fn_diag(
                f,
                "E_ARITY_MISMATCH",
                span,
                format!(
                    "`{}` expects 3 args (s, idx, val), got {}",
                    callee,
                    args.len()
                ),
                None,
                format!("call `{}(s, idx, val)`", callee),
            );
            return ExprInfo::none();
        }
        if arg_infos[0].is_freed_slice {
            self.emit_fn_diag(
                f,
                "E_USE_AFTER_FREE",
                span,
                format!(
                    "use-after-free: slice `{}` written via `{}` derives from a freed buffer",
                    args[0].to_source(),
                    callee
                ),
                Some(format!("backing buffer of `{}` live", args[0].to_source())),
                format!(
                    "write to `{}` before calling `mem.free` on its backing buffer",
                    args[0].to_source()
                ),
            );
        }
        if arg_infos[0].is_view {
            self.emit_fn_diag(
                f,
                "E_VIEW_MUTATE",
                span,
                format!(
                    "cannot mutate read-only `view` slice `{}` via `{}`",
                    args[0].to_source(),
                    callee
                ),
                Some(format!("view {}", args[0].to_source())),
                format!(
                    "remove `view` from `{}` to allow slice writes",
                    args[0].to_source()
                ),
            );
        }
        let elem_ty = match &arg_infos[0].ty {
            Some(Type::Slice(et)) => (**et).clone(),
            _ => {
                self.emit_fn_diag(
                    f,
                    "E_TYPE_MISMATCH",
                    &args[0].span,
                    format!(
                        "`{}` first argument `{}` must be a `Slice<T>`",
                        callee,
                        args[0].to_source()
                    ),
                    None,
                    format!("pass a mutable `Slice<T>` to `{}`", callee),
                );
                return ExprInfo::none();
            }
        };
        if callee == "slice.store_u8" && elem_ty != Type::U8 {
            self.emit_fn_diag(
                f,
                "E_TYPE_MISMATCH",
                &args[0].span,
                format!(
                    "`slice.store_u8` expects `Slice<u8>`, got `Slice<{}>`",
                    elem_ty.display()
                ),
                None,
                "use `slice.store_i64` for `Slice<i64>` or pass a `Slice<u8>`".to_string(),
            );
        } else if callee == "slice.store_i64" && elem_ty != Type::I64 {
            self.emit_fn_diag(
                f,
                "E_TYPE_MISMATCH",
                &args[0].span,
                format!(
                    "`slice.store_i64` expects `Slice<i64>`, got `Slice<{}>`",
                    elem_ty.display()
                ),
                None,
                "use `slice.store_u8` for `Slice<u8>` or pass a `Slice<i64>`".to_string(),
            );
        }
        if let (Some(ref slen), Some(ref idx)) = (&arg_infos[0].slice_len, &arg_lins[1]) {
            let goal = Formula::And(vec![
                Formula::ge(idx.clone(), LinExpr::constant(0)),
                Formula::lt(idx.clone(), slen.clone()),
            ]);
            if self.check_executable(
                crate::hir_view::CheckAt::Index,
                f,
                st,
                &goal,
                Obligation {
                    code: "E_SLICE_BOUNDS",
                    msg: &format!("`{}({}, {}, ...)` out of bounds (must prove `0 <= idx && idx < {}.len`)", callee, args[0].to_source(), args[1].to_source(), args[0].to_source()),
                    violated: Some(format!("0 <= {1} && {1} < {0}.len", args[0].to_source(), args[1].to_source())),
                    span,
                    hint: &if matches!(&args[1].kind, ExprKind::Var(_)) {
                        format!("guard `if {1} >= 0 && {1} < {0}.len` or iterate with `for {1} in 0..{0}.len`", args[0].to_source(), args[1].to_source())
                    } else {
                        format!("guard `if {1} >= 0 && {1} < {0}.len`", args[0].to_source(), args[1].to_source())
                    },
                },
            ) {
                st.eliminated_bounds_checks += 1;
            }
        } else {
            self.emit_fn_diag(
                f,
                "E_SLICE_BOUNDS",
                span,
                format!(
                    "non-linear slice write index `{}` in `{}` cannot be proven in [0, {}.len)",
                    args[1].to_source(),
                    callee,
                    args[0].to_source()
                ),
                Some(format!(
                    "0 <= {1} && {1} < {0}.len",
                    args[0].to_source(),
                    args[1].to_source()
                )),
                format!(
                    "guard index with `0 <= idx && idx < {}.len`",
                    args[0].to_source()
                ),
            );
        }
        self.check_flow(f, st, &elem_ty, &arg_infos[2], &args[2], &args[2].span);
        self.check_slice_element_store(f, &args[0].to_source(), &elem_ty, &arg_infos[2], span);
        let name = match &args[0].kind {
            ExprKind::Var(n) => Some(n.as_str()),
            _ => None,
        };
        self.write_cells(st, name, arg_lins[1].as_ref(), &arg_infos[2]);
        ExprInfo::with_lin(LinExpr::constant(0), Type::Unit)
    }
}
