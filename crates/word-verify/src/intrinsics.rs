use crate::smt_bridge::Obligation;
use crate::struct_ssa::RetFields;
use std::collections::{BTreeMap, HashMap, HashSet};
use word_ast::ast::*;
use word_smt::{Formula, LinExpr};

use crate::state::{ExprInfo, VerifyState};
use crate::{UnitCx, MAX_SLICE_LEN};

const LINUX: [&str; 3] = ["linux-x64", "linux-arm64", "android-arm64"];
const APPLE: [&str; 2] = ["macos-arm64", "ios-arm64"];

pub(crate) fn layout_value(layouts: &crate::TypeLayouts, callee: &str, ty: &Type) -> Option<i128> {
    fn concrete(ty: &Type) -> bool {
        match ty {
            Type::TypeParam(_) | Type::Infer => false,
            Type::Generic { name, args } => {
                tuple_arity(name) == Some(args.len()) && args.iter().all(concrete)
            }
            Type::Array(inner, _) | Type::NamedArray(inner, _) | Type::Slice(inner) => {
                concrete(inner)
            }
            _ => true,
        }
    }
    if !concrete(ty) {
        return None;
    }
    match callee {
        "mem.size_of" => layouts.size_of_type(ty).ok().map(i128::from),
        "mem.align_of" => Some(i128::from(layouts.type_size_align(ty).ok()?.1)),
        _ => None,
    }
}

pub(crate) fn target_supports(callee: &str, target: &str) -> bool {
    let linux = LINUX.contains(&target);
    let apple = APPLE.contains(&target);
    let windows = target == "windows-x64";
    let hosted = linux || apple || windows;
    let module = callee.split('.').next().unwrap_or_default();
    match callee {
        "mem.alloc" | "mem.try_alloc" | "mem.realloc" | "mem.free" | "sync.wait"
        | "sync.wake_one" => hosted || target == "wasm32",
        "os.argc" | "os.argv" | "os.cwd" | "os.env" | "os.env_len" | "os.exit" => hosted,
        "os.exec_sh" => linux || target == "macos-arm64",
        "os.syscall6" => linux,
        "clock.now_ns" | "time.sleep_ms" => hosted,
        "thread.spawn" | "thread.join" | "thread.wait" => hosted,
        _ => !matches!(module, "io" | "fs" | "net") || hosted,
    }
}

fn arity_of(callee: &str) -> Option<(usize, usize)> {
    Some(match callee {
        "bits_i64_to_u64" | "bits_u64_to_i64" => (1, 0),
        "math.sqrt_f64" | "bits.popcount" | "bits.clz" | "bits.ctz" => (1, 0),
        "fmt.float_byte" => (2, 0),
        "mem.size_of" => (0, 1),
        "mem.try_alloc" => (1, 0),
        "mem.realloc" => (3, 0),
        "mem.take" | "mem.copy" | "mem.place" => (2, 1),
        "mem.put" => (3, 1),
        "mem.slice" => (3, 1),
        "mem.move_bytes" => (5, 0),
        "rt.trap" => (0, 0),
        "atomic.load" | "sync.wake_one" => (2, 0),
        "atomic.store" | "atomic.fetch_add" | "sync.wait" => (3, 0),
        "atomic.cas" => (4, 0),
        "os.exit" | "os.env" | "os.env_len" => (1, 0),
        "os.syscall6" => (7, 0),
        _ => return None,
    })
}

fn is_known_elsewhere(callee: &str) -> bool {
    matches!(
        callee,
        "mem.alloc"
            | "mem.free"
            | "mem.load_u8"
            | "mem.store_u8"
            | "mem.load_i64"
            | "mem.store_i64"
            | "mem.load_u64"
            | "mem.store_u64"
            | "os.argc"
            | "os.argv"
            | "os.exec_sh"
    )
}

pub(crate) struct CallArgs<'a> {
    pub(crate) callee: &'a str,
    pub(crate) args: &'a [Expr],
    pub(crate) infos: &'a [ExprInfo],
    pub(crate) lins: &'a [Option<LinExpr>],
}

struct ArgRule<'a> {
    bounds: (i128, Option<i128>),
    code: &'static str,
    callee: &'a str,
}

impl<'a> UnitCx<'_, 'a> {
    pub(crate) fn check_target(&mut self, f: &FnDecl, callee: &str, span: &Span) {
        if !target_supports(callee, &self.target) {
            self.emit_fn_diag(
                f,
                "E_TARGET_UNSUPPORTED",
                span,
                format!("`{}` is not supported on target `{}`", callee, self.target),
                Some(format!("target {} provides {}", self.target, callee)),
                format!(
                    "restrict `{}` to a target that provides it, or pass the data in as arguments",
                    callee
                ),
            );
        }
    }

    fn intrinsic_error(&mut self, f: &FnDecl, code: &'static str, span: &Span, message: String) {
        self.emit_fn_diag(
            f,
            code,
            span,
            message,
            None,
            "see the intrinsic reference".to_string(),
        );
    }

    fn linear_exposed(&self, ty: &Type, seen: &mut HashSet<String>) -> bool {
        if ty.is_linear() {
            return true;
        }
        match ty {
            Type::Array(e, _) | Type::NamedArray(e, _) => self.linear_exposed(e, seen),
            Type::Struct(n) | Type::Enum(n) => {
                if self.types.info.decl(n).is_some() || !seen.insert(n.clone()) {
                    return false;
                }
                self.types
                    .members("", ty)
                    .iter()
                    .any(|m| self.linear_exposed(m, seen))
            }
            _ => false,
        }
    }

    fn mem_type_arg(&mut self, f: &FnDecl, callee: &str, type_args: &[Type], span: &Span) -> Type {
        let ty = self.resolve_type(&type_args[0], &f.name, &f.crate_name, span);
        if callee == "mem.size_of" {
            return ty;
        }
        if self.types.contains_slice(&f.crate_name, &ty, 0) {
            self.intrinsic_error(
                f,
                "E_STACK_ESCAPE",
                span,
                format!(
                    "`{}::<{}>` would hide a borrowed slice in raw memory",
                    callee,
                    ty.display()
                ),
            );
        }
        if self.linear_exposed(&ty, &mut HashSet::new()) {
            self.intrinsic_error(
                f,
                "E_RESOURCE_LEAK",
                span,
                format!(
                    "`{}::<{}>` would lose track of a linear resource; wrap it in a struct with a `drop`",
                    callee,
                    ty.display()
                ),
            );
        }
        ty
    }

    fn prove_arg(
        &mut self,
        f: &FnDecl,
        st: &mut VerifyState,
        arg: &Expr,
        lin: &Option<LinExpr>,
        rule: ArgRule<'_>,
    ) {
        let ArgRule {
            bounds,
            code,
            callee,
        } = rule;
        let (lo, hi) = bounds;
        let want = match hi {
            Some(hi) => format!("{} <= {} <= {}", lo, arg.to_source(), hi),
            None => format!("{} >= {}", arg.to_source(), lo),
        };
        let message = format!("`{}`: cannot prove `{}`", callee, want);
        let Some(lin) = lin else {
            self.emit_fn_diag(
                f,
                code,
                &arg.span,
                message,
                Some(want),
                "bound the value with linear arithmetic".to_string(),
            );
            return;
        };
        let mut goal = vec![Formula::ge(lin.clone(), LinExpr::constant(lo))];
        if let Some(hi) = hi {
            goal.push(Formula::le(lin.clone(), LinExpr::constant(hi)));
        }
        let goal = Formula::And(goal);
        if self.check_obligation(
            f,
            st,
            &goal,
            Obligation {
                code,
                msg: &message,
                violated: Some(want),
                span: &arg.span,
                hint: "add a `req` or guard with `if`",
            },
        ) {
            st.eliminated_bounds_checks += 1;
        }
    }

    fn check_live_ptr(&mut self, f: &FnDecl, st: &VerifyState, arg: &Expr, callee: &str) {
        if let ExprKind::Var(name) = &arg.kind {
            if st.freed_bufs.contains(name) {
                self.intrinsic_error(
                    f,
                    "E_USE_AFTER_FREE",
                    &arg.span,
                    format!(
                        "use-after-free: buffer `{}` was freed before `{}`",
                        name, callee
                    ),
                );
            }
        }
    }

    fn check_sync_word(
        &mut self,
        f: &FnDecl,
        st: &mut VerifyState,
        call: &CallArgs<'_>,
        span: &Span,
    ) {
        let Some(offset) = &call.lins[1] else {
            return;
        };
        let offset = self.resolve_operand(st, offset);
        let base = call.lins[0]
            .as_ref()
            .and_then(|ptr| self.resolve_operand(st, ptr).as_const());
        if base.is_some_and(|p| p <= 0 || p % 8 != 0)
            || offset.constant % 8 != 0
            || offset.coeffs.values().any(|c| c % 8 != 0)
        {
            self.intrinsic_error(
                f,
                "E_MEM_BOUNDS_UNPROVEN",
                span,
                format!(
                    "`{}` requires an aligned atomic word and an offset divisible by 8",
                    call.callee
                ),
            );
            return;
        }
        if let ExprKind::Var(name) = &call.args[0].kind {
            if let Some(cap) = st.buf_caps.get(name) {
                let goal = offset.checked_add(&LinExpr::constant(8)).map_or_else(
                    || Formula::Unknown("atomic word offset overflow".into()),
                    |end| Formula::le(end, cap.clone()),
                );
                self.check_obligation(
                    f,
                    st,
                    &goal,
                    Obligation {
                        code: "E_MEM_BOUNDS_UNPROVEN",
                        msg: "the synchronization word must fit inside its allocation",
                        violated: Some(format!("{} + 8 <= cap({name})", call.args[1].to_source())),
                        span,
                        hint: "reserve an entire aligned atomic word",
                    },
                );
            }
        }
    }

    fn value_of_type(&mut self, st: &mut VerifyState, ty: &Type, stem: &str) -> ExprInfo {
        let name = st.fresh(stem);
        self.assume_range_for_type(st, ty, &name);
        let mut info = ExprInfo::with_lin(LinExpr::var(&name), ty.clone());
        match ty {
            Type::Enum(e) => self.assume_enum_range(st, &name, e),
            Type::Struct(sname) => {
                let mut subst = HashMap::new();
                let mut fields = BTreeMap::new();
                self.create_ret_struct_field_ssas(
                    st,
                    RetFields {
                        ret_var: &name,
                        ens_subst: &mut subst,
                        out_field_ssas: &mut fields,
                    },
                    "",
                    sname,
                );
                self.assume_invariants_of(st, sname, &fields);
                info.struct_field_ssas = fields;
            }
            _ => {}
        }
        info
    }

    pub(crate) fn layout_witness(
        &self,
        f: &FnDecl,
        predicate: &Expr,
        values: &mut crate::confirm::Model,
    ) {
        let Some(layouts) = &self.layouts else { return };
        let mut pending = vec![predicate];
        while let Some(expr) = pending.pop() {
            pending.extend(crate::own::children(expr));
            let ExprKind::Call {
                callee,
                args,
                type_args,
            } = &expr.kind
            else {
                continue;
            };
            let ([], [ty]) = (args.as_slice(), type_args.as_slice()) else {
                continue;
            };
            if self.view.sig_named(&f.crate_name, callee).is_some() {
                continue;
            }
            if let Some(value) = layout_value(layouts, callee, ty) {
                let key = callee.trim_start_matches("mem.");
                values.entry(key.to_owned()).or_insert(value);
            }
        }
    }

    fn size_of_lin(&self, st: &mut VerifyState, ty: &Type) -> LinExpr {
        if let Some(size) = self.layouts.as_ref().and_then(|l| l.size_of_type(ty).ok()) {
            return LinExpr::constant(i128::from(size));
        }
        let name = format!("sizeof${}", ty.display());
        let value = LinExpr::var(&name);
        st.path_conds
            .push(Formula::ge(value.clone(), LinExpr::constant(1)));
        st.path_conds.push(Formula::le(
            value.clone(),
            LinExpr::constant(i64::MAX as i128),
        ));
        value
    }

    pub(crate) fn verify_sys_intrinsic(
        &mut self,
        f: &FnDecl,
        expr: &Expr,
        type_args: &[Type],
        call: CallArgs<'_>,
        st: &mut VerifyState,
    ) -> Option<ExprInfo> {
        let CallArgs {
            callee,
            args,
            infos,
            lins,
        } = call;
        let span = &expr.span;
        let Some((arity, type_arity)) = arity_of(callee) else {
            let module = callee.split('.').next().unwrap_or_default();
            if matches!(module, "mem" | "os" | "rt" | "atomic" | "thread" | "sync")
                && !is_known_elsewhere(callee)
            {
                self.intrinsic_error(
                    f,
                    "E_UNKNOWN_FN",
                    span,
                    format!("unknown or unsupported intrinsic `{}`", callee),
                );
                return Some(ExprInfo::none());
            }
            return None;
        };
        for eff in crate::cap::intrinsic_required_effects(callee) {
            self.require_effect(f, eff, callee, span);
        }
        if args.len() != arity || type_args.len() != type_arity {
            self.intrinsic_error(
                f,
                "E_ARITY_MISMATCH",
                span,
                format!(
                    "`{}` expects {} argument(s) and {} type argument(s), got {} and {}",
                    callee,
                    arity,
                    type_arity,
                    args.len(),
                    type_args.len()
                ),
            );
            return Some(ExprInfo::none());
        }
        if matches!(callee, "bits_i64_to_u64" | "bits_u64_to_i64") {
            let unsigned = callee == "bits_i64_to_u64";
            let (src, dst) = if unsigned {
                (Type::I64, Type::U64)
            } else {
                (Type::U64, Type::I64)
            };
            if infos[0].ty.as_ref() != Some(&src) {
                self.type_mismatch(
                    f,
                    &args[0].span,
                    format!("`{callee}` expects `{}`", src.display()),
                );
                return Some(ExprInfo::none());
            }
            if let Some(n) = lins[0].as_ref().and_then(LinExpr::as_const) {
                let value = if unsigned {
                    (n as u64) as i128
                } else {
                    (n as i64) as i128
                };
                return Some(ExprInfo::with_lin(LinExpr::constant(value), dst));
            }
            let fresh = st.fresh("bits");
            self.assume_range_for_type(st, &dst, &fresh);
            let result = LinExpr::var(fresh);
            if let Some(input) = &lins[0] {
                let offset = if unsigned {
                    1i128 << 64
                } else {
                    -(1i128 << 64)
                };
                if let Some(wrapped) = input.checked_add(&LinExpr::constant(offset)) {
                    st.path_conds.push(Formula::Or(vec![
                        Formula::eq(result.clone(), input.clone()),
                        Formula::eq(result.clone(), wrapped),
                    ]));
                }
            }
            return Some(ExprInfo::with_lin(result, dst));
        }
        if callee == "math.sqrt_f64" {
            if infos[0].ty != Some(Type::F64) {
                self.type_mismatch(f, &args[0].span, "math.sqrt_f64 expects f64".into());
                return Some(ExprInfo::none());
            }
            return Some(ExprInfo::with_ty(Type::F64));
        }
        if matches!(callee, "bits.popcount" | "bits.clz" | "bits.ctz") {
            if !matches!(infos[0].ty, Some(Type::I64 | Type::U64)) {
                self.type_mismatch(f, &args[0].span, format!("{callee} expects i64 or u64"));
                return Some(ExprInfo::none());
            }
            let count = LinExpr::var(st.fresh("bit_count"));
            st.path_conds
                .push(Formula::ge(count.clone(), LinExpr::constant(0)));
            st.path_conds
                .push(Formula::le(count.clone(), LinExpr::constant(64)));
            return Some(ExprInfo::with_lin(count, Type::I64));
        }
        if callee == "fmt.float_byte" {
            if !infos[0].ty.as_ref().is_some_and(Type::is_float) {
                self.type_mismatch(f, &args[0].span, "fmt.float_byte expects f32 or f64".into());
            }
            if infos[1].ty != Some(Type::I64) {
                self.type_mismatch(f, &args[1].span, "fmt.float_byte index must be i64".into());
            }
            let byte = LinExpr::var(st.fresh("float_byte"));
            st.path_conds
                .push(Formula::ge(byte.clone(), LinExpr::constant(-1)));
            st.path_conds
                .push(Formula::le(byte.clone(), LinExpr::constant(127)));
            return Some(ExprInfo::with_lin(byte, Type::I64));
        }
        let ty = (type_arity == 1).then(|| self.mem_type_arg(f, callee, type_args, span));

        for (i, (info, arg)) in infos.iter().zip(args).enumerate() {
            // A byte slice passed to a raw syscall is its address.
            let address =
                callee == "os.syscall6" && info.ty == Some(Type::Slice(Box::new(Type::U8)));
            let is_value = address
                || (callee == "mem.put" && i == 2)
                || matches!(callee, "os.env" | "os.env_len");
            if matches!(
                callee,
                "mem.try_alloc" | "mem.realloc" | "sync.wait" | "sync.wake_one"
            ) && info.ty.as_ref() != Some(&Type::I64)
            {
                self.type_mismatch(
                    f,
                    &arg.span,
                    format!("`{}` argument `{}` must be i64", callee, arg.to_source()),
                );
            } else if !is_value && info.ty.as_ref().is_some_and(|t| !t.is_integer()) {
                self.type_mismatch(
                    f,
                    &arg.span,
                    format!(
                        "`{}` argument `{}` must be an integer",
                        callee,
                        arg.to_source()
                    ),
                );
            }
        }
        let max = MAX_SLICE_LEN;
        let offset = |i: usize| (i, (0, None));
        let offsets: Vec<(usize, (i128, Option<i128>))> = match callee {
            "mem.try_alloc" => vec![(0, (1, Some(max)))],
            "mem.realloc" => vec![(1, (1, Some(max))), (2, (1, Some(max)))],
            "mem.take" | "mem.copy" | "mem.place" | "mem.put" => vec![offset(1)],
            "mem.slice" => vec![offset(1), (2, (0, Some(max)))],
            "mem.move_bytes" => vec![offset(1), offset(3), offset(4)],
            c if c.starts_with("atomic.") || c.starts_with("sync.") => vec![offset(1)],
            _ => Vec::new(),
        };
        for (i, bounds) in offsets {
            self.prove_arg(
                f,
                st,
                &args[i],
                &lins[i],
                ArgRule {
                    bounds,
                    code: "E_MEM_BOUNDS_UNPROVEN",
                    callee,
                },
            );
        }
        if callee.starts_with("mem.") && arity > 0 && callee != "mem.try_alloc" {
            self.check_live_ptr(f, st, &args[0], callee);
            if callee == "mem.move_bytes" {
                self.check_live_ptr(f, st, &args[2], callee);
            }
        } else if callee.starts_with("atomic.") || callee.starts_with("sync.") {
            self.check_live_ptr(f, st, &args[0], callee);
        }
        if callee.starts_with("sync.") {
            self.check_sync_word(f, st, &call, span);
        }

        let unit = ExprInfo::with_ty(Type::Unit);
        Some(match callee {
            "mem.try_alloc" => self.value_of_type(st, &Type::I64, callee),
            "mem.realloc" => {
                if let ExprKind::Var(name) = &args[0].kind {
                    if let (Some(cap), Some(old)) =
                        (st.buf_caps.get(name).cloned(), lins[1].clone())
                    {
                        self.check_obligation(
                            f,
                            st,
                            &Formula::eq(old, cap),
                            Obligation {
                                code: "E_MEM_BOUNDS_UNPROVEN",
                                msg: "mem.realloc requires the exact previous allocation size",
                                violated: Some(format!("{} == cap({name})", args[1].to_source())),
                                span,
                                hint:
                                    "pass the allocation capacity in bytes, including unused space",
                            },
                        );
                    }
                    st.release_buffer(name);
                }
                let mut result = self.value_of_type(st, &Type::I64, "realloc");
                if let Some(ptr) = &result.lin {
                    st.path_conds
                        .push(Formula::ge(ptr.clone(), LinExpr::constant(1)));
                }
                result.alloc_bytes = lins[2].clone();
                result
            }
            "mem.size_of" => {
                let ty = ty.unwrap_or(Type::I64);
                ExprInfo::with_lin(self.size_of_lin(st, &ty), Type::I64)
            }
            "mem.place" => self.value_of_type(st, &ty.unwrap_or(Type::I64), "place"),
            "mem.take" | "mem.copy" => {
                let ty = ty.unwrap_or(Type::I64);
                if callee == "mem.copy" && self.types.info.is_move_only(&ty) {
                    self.intrinsic_error(
                        f,
                        "E_COPY_MOVE_ONLY",
                        span,
                        format!(
                            "`mem.copy` cannot duplicate the move-only type `{}`; use `mem.take`",
                            ty.display()
                        ),
                    );
                }
                self.value_of_type(st, &ty, "load")
            }
            "mem.put" => {
                let ty = ty.unwrap_or(Type::I64);
                self.check_flow(f, st, &ty, &infos[2], &args[2], &args[2].span);
                unit
            }
            "mem.slice" => {
                let ty = ty.unwrap_or(Type::U8);
                let len = lins[2].clone().unwrap_or_else(|| {
                    let l = st.fresh("mem_slice_len");
                    st.assume_slice_len_range(&l);
                    LinExpr::var(l)
                });
                ExprInfo {
                    ty: Some(Type::Slice(Box::new(ty))),
                    slice_len: Some(len),
                    ..ExprInfo::none()
                }
            }
            "mem.move_bytes" | "atomic.store" | "sync.wait" | "sync.wake_one" | "rt.trap"
            | "os.exit" => unit,
            "atomic.load" | "atomic.cas" | "atomic.fetch_add" | "os.syscall6" => {
                self.value_of_type(st, &Type::I64, "sys")
            }
            "os.env" | "os.env_len" => {
                let bytes = Type::Slice(Box::new(Type::U8));
                let key_len = match &args[0].kind {
                    ExprKind::Str(lit) => Some(LinExpr::constant(lit.len() as i128)),
                    _ => {
                        if infos[0].ty.as_ref() != Some(&bytes) {
                            self.type_mismatch(
                                f,
                                &args[0].span,
                                format!("`{}` key must be a `Slice<u8>`", callee),
                            );
                        }
                        if infos[0].is_freed_slice {
                            self.intrinsic_error(
                                f,
                                "E_USE_AFTER_FREE",
                                &args[0].span,
                                format!(
                                    "use-after-free: `{}` passed to `{}`",
                                    args[0].to_source(),
                                    callee
                                ),
                            );
                        }
                        infos[0].slice_len.clone()
                    }
                };
                self.prove_arg(
                    f,
                    st,
                    &args[0],
                    &key_len,
                    ArgRule {
                        bounds: (1, Some(255)),
                        code: "E_SLICE_BOUNDS",
                        callee,
                    },
                );
                if callee == "os.env_len" {
                    let info = self.value_of_type(st, &Type::I64, "env_len");
                    if let Some(l) = &info.lin {
                        st.path_conds
                            .push(Formula::ge(l.clone(), LinExpr::constant(-1)));
                    }
                    info
                } else {
                    let len = st.fresh("env.len");
                    st.assume_slice_len_range(&len);
                    ExprInfo {
                        ty: Some(bytes),
                        slice_len: Some(LinExpr::var(len)),
                        is_view: true,
                        ..ExprInfo::none()
                    }
                }
            }
            _ => ExprInfo::none(),
        })
    }
}
