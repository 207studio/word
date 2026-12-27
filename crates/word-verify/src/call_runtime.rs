use crate::call::CallCx;
use crate::call_fs_net::HandleUse;
use crate::smt_bridge::Obligation;
use crate::state::{ExprInfo, VerifyState};
use crate::UnitCx;
use word_ast::{BuiltinResource, ExprKind, Type};
use word_smt::{Formula, LinExpr};

#[derive(Clone, Copy)]
enum Argument {
    Path,
    Output,
    Metadata,
    Handle(BuiltinResource),
    Word,
    Bounded(i64),
}

impl UnitCx<'_, '_> {
    pub(crate) fn judge_runtime_call(
        &mut self,
        cx: &CallCx<'_>,
        st: &mut VerifyState,
    ) -> Option<ExprInfo> {
        use Argument::*;
        const MILLIS: Argument = Bounded(i32::MAX as i64);
        let CallCx {
            f,
            expr,
            callee,
            args,
            type_args,
            arg_infos,
            ..
        } = *cx;
        let signature: &[Argument] = match callee {
            "io.stdin" => &[],
            "io.read" | "io.read_line" if args.len() == 2 => &[Bounded(0), Output],
            "io.read" | "io.read_line" | "os.cwd" => &[Output],
            "time.sleep_ms" => &[MILLIS],
            "fs.read" => &[Handle(BuiltinResource::File), Output],
            "fs.seek" => &[Handle(BuiltinResource::File), Word, Bounded(2)],
            "fs.remove_file" => &[Path],
            "fs.stat" => &[Path, Metadata],
            "fs.read_dir" => &[Path, Output],
            "net.recv" => &[Handle(BuiltinResource::TcpStream), Output],
            "net.set_read_timeout" | "net.set_write_timeout" | "net.poll_readable" => {
                &[Handle(BuiltinResource::TcpStream), MILLIS]
            }
            _ => return None,
        };
        for effect in crate::cap::intrinsic_required_effects(callee) {
            self.require_effect(f, effect, callee, &expr.span);
        }
        if args.len() != signature.len() || !type_args.is_empty() {
            self.emit_fn_diag(
                f,
                "E_ARITY_MISMATCH",
                &expr.span,
                format!(
                    "{callee} expects {} arguments and no type arguments",
                    signature.len()
                ),
                None,
                "check the intrinsic signature".into(),
            );
            return Some(ExprInfo::none());
        }
        if callee == "io.stdin" {
            return Some(ExprInfo::with_lin(LinExpr::constant(0), Type::I64));
        }
        let mut limit = None;
        for ((arg, info), &kind) in args.iter().zip(arg_infos).zip(signature) {
            match kind {
                Handle(resource) => self.check_os_handle_arg(
                    f,
                    st,
                    arg,
                    info,
                    HandleUse {
                        expected: &[resource],
                        consume: false,
                        callee,
                    },
                ),
                Word | Bounded(_) => {
                    if info.ty != Some(Type::I64) {
                        self.type_mismatch(f, &arg.span, format!("{callee} expects i64"));
                    } else if let Bounded(max) = kind {
                        let goal = info.lin.as_ref().map_or_else(
                            || Formula::Unknown("argument not bounded".into()),
                            |n| {
                                Formula::And(vec![
                                    Formula::ge(n.clone(), LinExpr::constant(0)),
                                    Formula::le(n.clone(), LinExpr::constant(max.into())),
                                ])
                            },
                        );
                        self.check_obligation(
                            f,
                            st,
                            &goal,
                            Obligation {
                                code: "E_RANGE_VIOLATION",
                                msg: &format!("{callee} requires an argument in 0..={max}"),
                                violated: Some(format!("0 <= {} <= {max}", arg.to_source())),
                                span: &arg.span,
                                hint: if max == 0 {
                                    "use io.stdin() as the input handle"
                                } else {
                                    "guard the value before the call"
                                },
                            },
                        );
                    }
                }
                Path | Output | Metadata => {
                    let writes = !matches!(kind, Path);
                    let elem = if matches!(kind, Metadata) {
                        Type::I64
                    } else {
                        Type::U8
                    };
                    let literal = matches!(arg.kind, ExprKind::Str(_));
                    if !matches!(&info.ty, Some(Type::Slice(t)) if **t == elem) && !literal {
                        self.type_mismatch(
                            f,
                            &arg.span,
                            format!("{callee} expects Slice<{}>", elem.display()),
                        );
                    }
                    if info.is_freed_slice {
                        self.emit_fn_diag(
                            f,
                            "E_USE_AFTER_FREE",
                            &arg.span,
                            format!("{callee} uses a slice of freed storage"),
                            None,
                            "keep the backing allocation live".into(),
                        );
                    }
                    if writes {
                        if info.is_view || literal {
                            self.emit_fn_diag(
                                f,
                                "E_VIEW_MUTATE",
                                &arg.span,
                                format!("{callee} cannot write to a read-only slice"),
                                None,
                                "pass a mutable output buffer".into(),
                            );
                        }
                        self.invalidate_cells(st);
                        if let Some(root) = crate::summary::buffer_root(arg) {
                            self.havoc_array(st, root);
                            self.havoc_aliases(st, root);
                            st.terms.borrow_mut().disturb(root);
                        }
                        if matches!(kind, Output) {
                            limit = info.slice_len.clone();
                        }
                    }
                }
            }
        }
        let result = st.fresh_input(callee);
        st.assume_i64_range(&result);
        let value = LinExpr::var(result);
        if matches!(callee, "fs.read" | "net.recv" | "io.read" | "io.read_line")
            && self.target != "windows-x64"
        {
            st.path_conds
                .push(Formula::ge(value.clone(), LinExpr::constant(-4095)));
        }
        if let Some(length) = limit {
            st.path_conds.push(Formula::le(value.clone(), length));
        }
        Some(ExprInfo::with_lin(value, Type::I64))
    }
}
