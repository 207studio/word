use crate::confirm::Term;
use crate::construct::VariantExpr;
use crate::smt_bridge::Obligation;
use crate::state::{single_var, ConstVal, ExprInfo, ResourceStatus, VerifyState};
use crate::summary::{field_path, field_root};
use crate::UnitCx;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use word_ast::ast::*;
use word_smt::{Formula, LinExpr};

fn record_element(
    f: &FnDecl,
    st: &VerifyState,
    array: &Expr,
    index: Option<LinExpr>,
    len: LinExpr,
    loaded: &ExprInfo,
) {
    let ExprKind::Var(base) = &array.kind else {
        return;
    };
    let unwritable = |p: &Param| match p.ty {
        Type::Array(..) | Type::NamedArray(..) => p.ownership != Ownership::Inout,
        Type::Slice(_) => p.ownership == Ownership::View,
        _ => false,
    };
    let scalar = loaded
        .ty
        .as_ref()
        .is_some_and(|t| t.is_integer() || matches!(t, Type::Bool | Type::Enum(_)));
    if !scalar
        || st.current_ssa(base) != *base
        || !f.params.iter().any(|p| p.name == *base && unwritable(p))
    {
        return;
    }
    if let (Some(index), Some(elem)) = (index, loaded.lin.as_ref().and_then(single_var)) {
        st.define(
            elem,
            Term::Element {
                base: base.clone(),
                index,
                len,
            },
        );
    }
}

impl<'a> UnitCx<'_, 'a> {
    /// Evaluates a boolean expression: (holds when it is true, holds when it is false).
    pub(crate) fn eval_condition(
        &mut self,
        f: &FnDecl,
        cond: &Expr,
        st: &mut VerifyState,
    ) -> Option<(Formula, Formula)> {
        if let ExprKind::UnOp(UnOp::Not, inner) = &cond.kind {
            return self
                .with_child(0, |cx| cx.eval_condition(f, inner, st))
                .map(|(yes, no)| (no, yes));
        }
        let info = self.verify_expr_info(f, cond, st);
        self.require_bool(f, &info, cond);
        let meaning = match info.lin {
            Some(lin) if info.ty == Some(Type::Bool) => Some(st.bool_meaning(&lin)),
            _ => self.bool_meaning_of(cond, st, &HashMap::new()),
        };
        self.unmodeled_assumption |= meaning.is_none();
        meaning
    }

    pub(crate) fn verify_expr_info(
        &mut self,
        f: &FnDecl,
        expr: &Expr,
        st: &mut VerifyState,
    ) -> ExprInfo {
        if !self.work.charge(expr.span, "expression verification", 1) {
            return ExprInfo::none();
        }
        let mut info = self.verify_expr_kind(f, expr, st);
        info.hir_id = self.facts.expr_id(expr.span);
        info.hir_ty = self.facts.expr.map(|e| e.ty.clone());
        if info.ty.as_ref().is_some_and(Type::is_float) {
            info.lin = None;
            if info.float_value.is_none()
                && !matches!(expr.kind, ExprKind::BinOp(..) | ExprKind::UnOp(..))
            {
                info.float_value = self.float_value(expr, st, &HashMap::new());
            }
        }
        if let ExprKind::Var(name) = &expr.kind {
            if let Some(value) = &info.float_value {
                self.assume_joined_float(st, value);
            }
            info.elements = st.array_elements(name);
        }
        // Every `bool` value is a named 0/1 variable, so contracts can tell it from an integer.
        if info.ty == Some(Type::Bool) && info.lin.as_ref().is_none_or(|l| l.as_const().is_some()) {
            let value = info.lin.as_ref().and_then(LinExpr::as_const);
            let meaning = value.map(|c| st.bool_meaning(&LinExpr::constant(c)));
            let lin = self.fresh_bool(st, meaning);
            if let Some(c) = value {
                st.path_conds
                    .push(Formula::eq(lin.clone(), LinExpr::constant(c)));
            }
            info.lin = Some(lin);
        }
        info
    }

    fn verify_expr_kind(&mut self, f: &FnDecl, expr: &Expr, st: &mut VerifyState) -> ExprInfo {
        match &expr.kind {
            ExprKind::SpecInt(BoundLit(n)) if *n > i64::MAX as i128 && *n <= u64::MAX as i128 => {
                ExprInfo::with_lin(LinExpr::constant(*n), Type::U64)
            }
            ExprKind::SpecInt(_) | ExprKind::RefSubject(_) => {
                self.type_mismatch(
                    f,
                    &expr.span,
                    "a range contract cannot be evaluated at runtime".into(),
                );
                ExprInfo::none()
            }
            ExprKind::Quantifier { .. } => self.proof_bool(f, st, expr),
            ExprKind::Float(_) => ExprInfo::with_ty(Type::F64),
            ExprKind::Cast(inner, to) => self.verify_cast(f, st, inner, to, expr),
            ExprKind::Int(n) => ExprInfo::with_lin(LinExpr::constant(*n as i128), Type::I64),
            ExprKind::Bool(b) => {
                ExprInfo::with_lin(LinExpr::constant(if *b { 1 } else { 0 }), Type::Bool)
            }
            ExprKind::Str(_) => ExprInfo {
                is_view: true,
                ..ExprInfo::none()
            },
            ExprKind::Unit => ExprInfo::with_ty(Type::Unit),
            ExprKind::NewResource { name, state } => {
                if is_builtin_os_resource(name) || name == crate::thread::THREAD {
                    self.emit_fn_diag(
                        f,
                        "E_HANDLE_FORGERY",
                        &expr.span,
                        format!(
                            "cannot forge built-in OS handle `{}@{}` with `new`",
                            name, state
                        ),
                        Some(format!("{} acquired from OS intrinsic", name)),
                        "acquire OS handles via `fs.open`, `net.tcp_listen`, `net.tcp_accept`, or `net.tcp_connect`".to_string(),
                    );
                }
                ExprInfo::with_ty(Type::Resource {
                    name: name.clone(),
                    state: state.clone(),
                })
            }
            ExprKind::EnumVariant {
                enum_name,
                variant,
                payload,
                type_args,
            } => self.enum_variant(
                f,
                expr,
                st,
                VariantExpr {
                    enum_name,
                    variant,
                    payload: payload.as_deref(),
                    type_args,
                },
            ),
            ExprKind::StructLit {
                name: sname,
                fields,
                type_args,
            } => self.struct_lit(f, expr, st, sname, fields, type_args),
            ExprKind::FieldAccess(base, field) => self.field_access(f, expr, st, base, field),
            ExprKind::Var(name) => self.var_read(f, expr, st, name),
            ExprKind::UnOp(UnOp::Neg, inner) => {
                let info = self.with_child(0, |cx| cx.verify_expr_info(f, inner, st));
                if info.ty.as_ref().is_some_and(Type::is_float) {
                    let float_value = info
                        .float_value
                        .as_ref()
                        .and_then(|v| self.float_negation(st, v));
                    return ExprInfo {
                        lin: None,
                        float_value,
                        ..info
                    };
                }
                self.require_numeric(f, &info, inner);
                let ty = info.ty.filter(Type::is_integer).unwrap_or(Type::I64);
                let Some(inner_e) = info.lin else {
                    return ExprInfo::none();
                };
                let neg = inner_e.checked_scale(-1);
                let checked = self.check_int_overflow(f, st, &ty, neg, expr);
                ExprInfo {
                    lin: checked,
                    ty: Some(ty),
                    ..ExprInfo::none()
                }
            }
            ExprKind::UnOp(UnOp::Not, inner) => {
                let meaning = self
                    .with_child(0, |cx| cx.eval_condition(f, inner, st))
                    .map(|(yes, no)| (no, yes));
                let lin = self.fresh_bool(st, meaning);
                ExprInfo::with_lin(lin, Type::Bool)
            }
            ExprKind::BinOp(BinOp::And, _, _) | ExprKind::BinOp(BinOp::Or, _, _) => {
                self.logical_chain(f, expr, st)
            }
            ExprKind::BinOp(op, l, r) => self.verify_binop_chain(f, st, *op, expr, l, r),
            ExprKind::ArrayLit(elems) => self.array_lit(f, st, elems, &expr.span),
            ExprKind::ArrayRepeat(val, n) => self.array_repeat(f, st, val, *n),
            ExprKind::ArrayRepeatConst(val, const_name) => {
                self.array_repeat_const(f, expr, st, val, const_name)
            }
            ExprKind::Index(arr_expr, idx_expr) => self.index_read(f, expr, st, arr_expr, idx_expr),
            ExprKind::Call {
                callee,
                args,
                type_args,
            } => {
                if matches!(
                    self.callee_of(f, self.facts.expr, callee),
                    crate::hir_view::Callee::Builtin
                ) {
                    let subst = HashMap::new();
                    if is_spec_collection_call(callee) || crate::content::access(expr).is_some() {
                        if self.checked_proof_arguments(expr, st, &subst).is_none() {
                            self.push_undecidable(f, expr);
                            return ExprInfo::none();
                        }
                        if matches!(callee.as_str(), "perm" | "same_value" | "same_key")
                            || crate::content::is_membership(expr)
                            || self.boolean_content(expr, st, &subst)
                        {
                            return self.proof_bool(f, st, expr);
                        }
                        if let (Some(read), Some(ty)) = (
                            self.content_lin(expr, st, &subst),
                            self.backend_type(&f.crate_name, None, self.facts.expr.map(|e| &e.ty)),
                        ) {
                            return ExprInfo::with_lin(read, ty);
                        }
                        self.push_undecidable(f, expr);
                        return ExprInfo::none();
                    }
                }
                if callee != "slice.len" {
                    for base in args.iter().filter_map(field_path) {
                        st.terms.borrow_mut().disturb(&base);
                    }
                }
                self.verify_call(f, expr, st, callee, args, type_args)
            }
            ExprKind::MethodCall {
                method, receiver, ..
            } => {
                let ty = self.place_type(st, receiver);
                let hint = self.suggest_method(f, ty.as_ref(), method);
                self.emit_fn_diag(
                    f,
                    "E_UNKNOWN_FN",
                    &expr.span,
                    format!("no method `{method}` found for `{}`", receiver.to_source()),
                    None,
                    hint,
                );
                ExprInfo::none()
            }
            ExprKind::Closure(_) => {
                self.emit_fn_diag(
                    f,
                    "E_CLOSURE_ESCAPE",
                    &expr.span,
                    "unlowered closure reached executable verification".into(),
                    None,
                    "monomorphize static closures before verification".into(),
                );
                ExprInfo::none()
            }
            ExprKind::IfExpr {
                cond,
                then_body,
                else_body,
            } if f.is_proof() => self
                .proof_if(f, st, cond, [then_body, else_body])
                .unwrap_or_else(|| {
                    self.push_undecidable(f, expr);
                    ExprInfo::none()
                }),
            ExprKind::Try(_) | ExprKind::IfExpr { .. } | ExprKind::MatchExpr { .. } => {
                self.emit_fn_diag(
                    f,
                    "E_TYPE_MISMATCH",
                    &expr.span,
                    "unresolved control expression reached verifier".to_string(),
                    None,
                    "run `word_surface::desugar_control_exprs` before verification".to_string(),
                );
                ExprInfo::none()
            }
        }
    }

    #[inline(never)]
    fn proof_if(
        &mut self,
        f: &FnDecl,
        st: &mut VerifyState,
        cond: &Expr,
        branches: [&[Stmt]; 2],
    ) -> Option<ExprInfo> {
        let typed = self.facts.expr?;
        let [left, right] = crate::proof_match::if_values(typed)?;
        let ty = typed.ty.to_ast_in(&self.view.program.defs, &f.crate_name);
        let (yes, no) = self.with_child(0, |cx| cx.eval_condition(f, cond, st))?;
        let mut paths = Vec::new();
        let mut branch = |body: &[Stmt], node, guard: &Formula| {
            let [Stmt {
                kind: StmtKind::Expr(value),
                ..
            }] = body
            else {
                return None;
            };
            let mut arm = st.clone();
            arm.assume_guard(guard.clone());
            let start = arm.path_conds.len();
            let info = self.with_expr(Some(node), |cx| cx.verify_value(f, value, &ty, &mut arm));
            self.check_flow(f, &mut arm, &ty, &info, value, &value.span);
            st.ssa_counter = arm.ssa_counter;
            st.proven_obligations = arm.proven_obligations;
            st.eliminated_bounds_checks = arm.eliminated_bounds_checks;
            st.eliminated_div_checks = arm.eliminated_div_checks;
            if arm.path_conds.len() > start {
                let facts = arm.path_conds.iter().skip(start).cloned().collect();
                paths.push(Formula::Or(vec![
                    Formula::negation(guard.clone()),
                    Formula::And(facts),
                ]));
            }
            let value = info.lin?;
            Some(if ty == Type::Bool {
                self.choose_value(
                    arm.bool_meaning(&value).0,
                    LinExpr::constant(1),
                    LinExpr::constant(0),
                )
            } else {
                value
            })
        };
        let a = branch(branches[0], left, &yes);
        let b = branch(branches[1], right, &no);
        st.path_conds.extend(paths);
        let value = self.choose_value(yes, a?, b?);
        Some(ExprInfo::with_lin(value, ty))
    }

    #[inline(never)]
    fn field_access(
        &mut self,
        f: &FnDecl,
        expr: &Expr,
        st: &mut VerifyState,
        base: &Expr,
        field: &str,
    ) -> ExprInfo {
        // Fast & exact path for variable/nested field chains: `s.len`, `a.b.c`, `pkt.buf.len`
        if let Some(full_path) = field_path(expr) {
            if let Some(root) = field_root(expr) {
                if let Some((_, _, ResourceStatus::Consumed(line))) = st.linear_state.get(root) {
                    self.emit_fn_diag(
                        f,
                        "E_USE_AFTER_CONSUME",
                        &expr.span,
                        format!(
                            "use-after-consume: resource '{}' was already consumed at line {}",
                            root, line
                        ),
                        Some(format!("{} live", root)),
                        format!("do not reference '{}' after consuming/moving it", root),
                    );
                }
            }
            if field == "len" {
                if let Some(Type::Array(_, n)) = self.place_type(st, base) {
                    return ExprInfo::with_lin(LinExpr::constant(n as i128), Type::I64);
                }
            }
            let root_is_view = field_root(expr)
                .and_then(|r| st.var_ownership.get(r))
                .map(|o| *o == Ownership::View)
                .unwrap_or(false)
                || st.view_fields.contains(&full_path)
                || matches!(self.place_type(st,base),Some(Type::Struct(n) | Type::Generic{name:n,..}) if self.types.struct_decl(&f.crate_name,&n).is_some_and(|d| d.view_fields.iter().any(|k| k == field)));
            let fty = self.resolve_ssa_key_type(st, &full_path);
            if let Some(range) = self.range_at_path(st, &full_path) {
                let value = LinExpr::var(st.current_ssa(&full_path));
                st.path_conds.push(range.contains(&value));
            }
            match fty {
                Some(Type::Slice(elem)) => {
                    let len_key = format!("{}.len", full_path);
                    let buf_origins = st
                        .slice_buf_origin
                        .get(&full_path)
                        .cloned()
                        .unwrap_or_default();
                    let is_freed_slice = st.is_slice_freed(&full_path);
                    return ExprInfo {
                        lin: None,
                        ty: Some(Type::Slice(elem)),
                        slice_len: Some(LinExpr::var(st.current_ssa(&len_key))),
                        is_view: root_is_view,
                        buf_origins,
                        is_freed_slice,
                        is_stack_slice: st.stack_slices.contains(&full_path),
                        ..ExprInfo::none()
                    };
                }
                Some(Type::Struct(sname)) => {
                    let mut ro_struct_fields = st.collect_struct_ro_fields(&full_path);
                    if root_is_view {
                        self.collect_all_struct_slice_fields_generic(
                            &sname,
                            &[],
                            "",
                            &mut ro_struct_fields,
                        );
                    }
                    let (buf_origins, is_freed_slice) = st.collect_struct_buf_origins(&full_path);
                    let stack_struct_fields = st.collect_struct_stack_fields(&full_path);
                    return ExprInfo {
                        lin: Some(LinExpr::var(st.current_ssa(&full_path))),
                        ty: Some(Type::Struct(sname)),
                        is_view: root_is_view,
                        ro_struct_fields,
                        buf_origins,
                        is_freed_slice,
                        stack_struct_fields,
                        ..ExprInfo::none()
                    };
                }
                Some(Type::Generic { name: sname, args }) if self.structs.contains_key(&sname) => {
                    let mut ro_struct_fields = st.collect_struct_ro_fields(&full_path);
                    if root_is_view {
                        self.collect_all_struct_slice_fields_generic(
                            &sname,
                            &args,
                            "",
                            &mut ro_struct_fields,
                        );
                    }
                    let (buf_origins, is_freed_slice) = st.collect_struct_buf_origins(&full_path);
                    let stack_struct_fields = st.collect_struct_stack_fields(&full_path);
                    return ExprInfo {
                        lin: Some(LinExpr::var(st.current_ssa(&full_path))),
                        ty: Some(Type::Generic { name: sname, args }),
                        is_view: root_is_view,
                        ro_struct_fields,
                        buf_origins,
                        is_freed_slice,
                        stack_struct_fields,
                        ..ExprInfo::none()
                    };
                }
                Some(
                    ty @ (Type::Enum(_)
                    | Type::Generic { .. }
                    | Type::Array(_, _)
                    | Type::NamedArray(_, _)
                    | Type::TypeParam(_)),
                ) => {
                    let buf_origins = st
                        .slice_buf_origin
                        .get(&full_path)
                        .cloned()
                        .unwrap_or_default();
                    let is_freed_slice = st.is_slice_freed(&full_path);
                    return ExprInfo {
                        lin: Some(LinExpr::var(st.current_ssa(&full_path))),
                        ty: Some(ty),
                        is_view: root_is_view,
                        buf_origins,
                        is_freed_slice,
                        is_stack_slice: st.stack_slices.contains(&full_path),
                        ..ExprInfo::none()
                    };
                }
                Some(ty) => {
                    return ExprInfo {
                        lin: Some(LinExpr::var(st.current_ssa(&full_path))),
                        ty: Some(ty),
                        is_view: root_is_view,
                        ..ExprInfo::none()
                    };
                }
                None => {
                    self.unknown_field(f, expr, field, self.place_type(st, base).as_ref());
                    return ExprInfo {
                        lin: Some(LinExpr::var(st.current_ssa(&full_path))),
                        ty: Some(Type::I64),
                        is_view: root_is_view,
                        ..ExprInfo::none()
                    };
                }
            }
        }
        let base_info = self.with_child(0, |cx| cx.verify_expr_info(f, base, st));
        if field == "len" {
            if let Some(Type::Slice(_)) = base_info.ty {
                if let Some(slen) = base_info.slice_len {
                    return ExprInfo::with_lin(slen, Type::I64);
                }
                let tmp = st.fresh("slice_len");
                st.assume_slice_len_range(&tmp);
                return ExprInfo::with_lin(LinExpr::var(tmp), Type::I64);
            }
        }
        let base_struct = match &base_info.ty {
            Some(Type::Struct(sname)) => Some((sname.as_str(), &[][..])),
            Some(Type::Generic { name: sname, args }) if self.structs.contains_key(sname) => {
                Some((sname.as_str(), args.as_slice()))
            }
            _ => None,
        };
        if let Some((sname, sargs)) = base_struct {
            if let Some(decl_fields) = self.struct_fields_substituted(sname, sargs) {
                if let Some((_, fty, _)) = decl_fields.iter().find(|(n, _, _)| n == field) {
                    if let Type::Slice(_) = fty {
                        let len_rel = format!("{}.len", field);
                        let slen = if let Some(lssa) = base_info.struct_field_ssas.get(&len_rel) {
                            LinExpr::var(lssa)
                        } else {
                            let ltmp = st.fresh("field_slice_len");
                            st.assume_slice_len_range(&ltmp);
                            LinExpr::var(ltmp)
                        };
                        return ExprInfo {
                            lin: None,
                            ty: Some(fty.clone()),
                            slice_len: Some(slen),
                            is_view: base_info.is_view
                                || base_info.ro_struct_fields.contains(field),
                            buf_origins: base_info.buf_origins,
                            is_freed_slice: base_info.is_freed_slice,
                            is_stack_slice: base_info.is_stack_slice
                                || base_info.stack_struct_fields.contains(field),
                            ..ExprInfo::none()
                        };
                    }
                    let sub_struct = match fty {
                        Type::Struct(sub) => Some((sub.as_str(), &[][..])),
                        Type::Generic {
                            name: sub,
                            args: sub_args,
                        } if self.structs.contains_key(sub) => {
                            Some((sub.as_str(), sub_args.as_slice()))
                        }
                        _ => None,
                    };
                    if let Some((sub_sname, sub_args)) = sub_struct {
                        let dot = format!("{}.", field);
                        let mut sub_ro = BTreeSet::new();
                        for r in &base_info.ro_struct_fields {
                            if let Some(rest) = r.strip_prefix(&dot) {
                                sub_ro.insert(rest.to_string());
                            }
                        }
                        let mut sub_stack = BTreeSet::new();
                        for r in &base_info.stack_struct_fields {
                            if let Some(rest) = r.strip_prefix(&dot) {
                                sub_stack.insert(rest.to_string());
                            }
                        }
                        if base_info.is_view {
                            self.collect_all_struct_slice_fields_generic(
                                sub_sname,
                                sub_args,
                                "",
                                &mut sub_ro,
                            );
                        }
                        if base_info.is_stack_slice {
                            self.collect_all_struct_slice_fields_generic(
                                sub_sname,
                                sub_args,
                                "",
                                &mut sub_stack,
                            );
                        }
                        let mut sub_ssas = BTreeMap::new();
                        for (k, v) in &base_info.struct_field_ssas {
                            if let Some(rest) = k.strip_prefix(&dot) {
                                sub_ssas.insert(rest.to_string(), v.clone());
                            }
                        }
                        return ExprInfo {
                            ty: Some(fty.clone()),
                            is_view: base_info.is_view,
                            ro_struct_fields: sub_ro,
                            struct_field_ssas: sub_ssas,
                            buf_origins: base_info.buf_origins,
                            is_freed_slice: base_info.is_freed_slice,
                            stack_struct_fields: sub_stack,
                            ..ExprInfo::none()
                        };
                    }
                    let field_is_view =
                        base_info.is_view || base_info.ro_struct_fields.contains(field);
                    let field_is_stack =
                        base_info.is_stack_slice || base_info.stack_struct_fields.contains(field);
                    let carries_taint = matches!(
                        fty,
                        Type::Enum(_)
                            | Type::Generic { .. }
                            | Type::Array(_, _)
                            | Type::NamedArray(_, _)
                            | Type::TypeParam(_)
                    );
                    let tmp = base_info
                        .struct_field_ssas
                        .get(field)
                        .cloned()
                        .unwrap_or_else(|| {
                            let tmp = st.fresh("field");
                            self.assume_range_for_type(st, fty, &tmp);
                            tmp
                        });
                    if let Some(range) = self.field_range(&f.crate_name, sname, field) {
                        st.path_conds.push(range.contains(&LinExpr::var(&tmp)));
                    }
                    return ExprInfo {
                        lin: Some(LinExpr::var(tmp)),
                        ty: Some(fty.clone()),
                        is_view: field_is_view && carries_taint,
                        buf_origins: if carries_taint {
                            base_info.buf_origins
                        } else {
                            BTreeSet::new()
                        },
                        is_freed_slice: carries_taint && base_info.is_freed_slice,
                        is_stack_slice: field_is_stack && carries_taint,
                        ..ExprInfo::none()
                    };
                }
            }
        }
        self.unknown_field(f, expr, field, base_info.ty.as_ref());
        let tmp = st.fresh("field");
        st.assume_i64_range(&tmp);
        ExprInfo::with_lin(LinExpr::var(tmp), Type::I64)
    }

    #[inline(never)]
    fn var_read(&mut self, f: &FnDecl, expr: &Expr, st: &mut VerifyState, name: &str) -> ExprInfo {
        if let Some((_, _, ResourceStatus::Consumed(line))) = st.linear_state.get(name) {
            self.emit_fn_diag(
                f,
                "E_USE_AFTER_CONSUME",
                &expr.span,
                format!(
                    "use-after-consume: resource '{}' was already consumed at line {}",
                    name, line
                ),
                Some(format!("{} live", name)),
                format!("do not reference '{}' after consuming/moving it", name),
            );
        }
        if let Some(vty) = st.var_types.get(name).cloned() {
            let is_view = st.var_ownership.get(name) == Some(&Ownership::View);
            if let Type::Slice(_) = vty {
                let len_key = format!("{}.len", name);
                let buf_origins = st.slice_buf_origin.get(name).cloned().unwrap_or_default();
                let is_freed_slice = st.is_slice_freed(name);
                return ExprInfo {
                    lin: Some(LinExpr::var(st.current_ssa(name))),
                    ty: Some(vty),
                    slice_len: Some(LinExpr::var(st.current_ssa(&len_key))),
                    is_view,
                    buf_origins,
                    is_freed_slice,
                    is_stack_slice: st.stack_slices.contains(name),
                    ..ExprInfo::none()
                };
            }
            if let Type::Struct(ref sname) = vty {
                let mut ro_struct_fields = st.collect_struct_ro_fields(name);
                if is_view {
                    self.collect_all_struct_slice_fields_generic(
                        sname,
                        &[],
                        "",
                        &mut ro_struct_fields,
                    );
                }
                let (buf_origins, is_freed_slice) = st.collect_struct_buf_origins(name);
                let stack_struct_fields = st.collect_struct_stack_fields(name);
                return ExprInfo {
                    lin: Some(LinExpr::var(st.current_ssa(name))),
                    ty: Some(vty),
                    is_view,
                    ro_struct_fields,
                    buf_origins,
                    is_freed_slice,
                    stack_struct_fields,
                    ..ExprInfo::none()
                };
            }
            if let Type::Generic {
                name: ref sname,
                args: ref sargs,
            } = vty
            {
                if self.structs.contains_key(sname) {
                    let mut ro_struct_fields = st.collect_struct_ro_fields(name);
                    if is_view {
                        self.collect_all_struct_slice_fields_generic(
                            sname,
                            sargs,
                            "",
                            &mut ro_struct_fields,
                        );
                    }
                    let (buf_origins, is_freed_slice) = st.collect_struct_buf_origins(name);
                    let stack_struct_fields = st.collect_struct_stack_fields(name);
                    return ExprInfo {
                        lin: Some(LinExpr::var(st.current_ssa(name))),
                        ty: Some(vty),
                        is_view,
                        ro_struct_fields,
                        buf_origins,
                        is_freed_slice,
                        stack_struct_fields,
                        ..ExprInfo::none()
                    };
                }
            }
            if matches!(
                vty,
                Type::Enum(_)
                    | Type::Generic { .. }
                    | Type::Array(_, _)
                    | Type::NamedArray(_, _)
                    | Type::TypeParam(_)
            ) {
                let buf_origins = st.slice_buf_origin.get(name).cloned().unwrap_or_default();
                let is_freed_slice = st.is_slice_freed(name);
                return ExprInfo {
                    lin: Some(LinExpr::var(st.current_ssa(name))),
                    ty: Some(vty),
                    is_view: is_view || st.ro_enum_vars.contains(name),
                    buf_origins,
                    is_freed_slice,
                    is_stack_slice: st.stack_slices.contains(name),
                    ..ExprInfo::none()
                };
            }
            return ExprInfo {
                lin: Some(LinExpr::var(st.current_ssa(name))),
                ty: Some(vty),
                is_view,
                ..ExprInfo::none()
            };
        }
        // Check evaluated top-level constants!
        let slot = self.const_slot(&st.crate_name, name);
        if let Some(ty @ Type::Array(..)) = self.const_types.get(&slot) {
            return ExprInfo {
                is_view: true,
                ..ExprInfo::with_ty(ty.clone())
            };
        }
        if let Some(&cval) = self.const_env.get(&slot) {
            let cty = self.const_types.get(&slot).cloned().unwrap_or(Type::I64);
            let n = match cval {
                ConstVal::Int(v) => v,
                ConstVal::Bool(b) => {
                    if b {
                        1
                    } else {
                        0
                    }
                }
                ConstVal::Float(_) => return ExprInfo::with_ty(cty),
            };
            return ExprInfo::with_lin(LinExpr::constant(n), cty);
        }
        ExprInfo::with_lin(LinExpr::var(st.current_ssa(name)), Type::I64)
    }

    #[inline(never)]
    fn logical_chain(&mut self, f: &FnDecl, expr: &Expr, st: &mut VerifyState) -> ExprInfo {
        let mut cur = expr;
        let mut steps = Vec::new();
        let mut node = self.facts.expr;
        while let ExprKind::BinOp(op @ (BinOp::And | BinOp::Or), l, r) = &cur.kind {
            steps.push((
                *op == BinOp::And,
                cur.span,
                r.as_ref(),
                crate::hir_view::child(node, 1),
            ));
            node = crate::hir_view::child(node, 0);
            cur = l;
        }
        let mut left = self.with_expr(node, |cx| cx.eval_condition(f, cur, st));
        for (is_and, step_span, r, rhs) in steps.into_iter().rev() {
            let mut rhs_st = st.clone();
            if let Some((yes, no)) = &left {
                rhs_st.assume_guard(if is_and { yes.clone() } else { no.clone() });
            }
            let mark = rhs_st.path_conds.len();
            let right = self.with_expr(rhs, |cx| cx.eval_condition(f, r, &mut rhs_st));
            if let (Some((ly, ln)), true) = (
                &left,
                crate::stmt::has_call(r) || !self.theory.borrow().is_empty(),
            ) {
                let skipped = if is_and { ln.clone() } else { ly.clone() };
                let facts = Formula::And(rhs_st.path_conds.iter().skip(mark).cloned().collect());
                st.path_conds.push(Formula::Or(vec![skipped, facts]));
            }
            left = left.zip(right).map(|((ly, ln), (ry, rn))| {
                if crate::prove::same_formula(&ly, &ry) && crate::prove::same_formula(&ln, &rn) {
                    (ly, ln)
                } else if is_and {
                    let failed = Formula::And(vec![ly.clone(), rn]);
                    (Formula::And(vec![ly, ry]), Formula::Or(vec![ln, failed]))
                } else {
                    let passed = Formula::And(vec![ln.clone(), ry]);
                    (Formula::Or(vec![ly, passed]), Formula::And(vec![ln, rn]))
                }
            });
            for (k, (_, _, pre_s)) in &st.linear_state {
                if let Some((_, _, post_s)) = rhs_st.linear_state.get(k) {
                    if !pre_s.same_state(post_s) {
                        self.emit_fn_diag(
                            f,
                            "E_LINEAR_BRANCH_DIVERGE",
                            &step_span,
                            format!("linear resource '{}' conditionally mutated/consumed on RHS of short-circuit boolean operator", k),
                            Some(format!("linear state agreement for {}", k)),
                            format!("avoid consuming/transitioning '{}' inside `&&`/`||` RHS", k),
                        );
                    }
                }
            }
            let mut mutated_keys = Vec::new();
            for (k, v) in &rhs_st.ssa_map {
                if st.ssa_map.get(k) != Some(v) {
                    mutated_keys.push(k.clone());
                }
            }
            mutated_keys.sort();
            st.ssa_counter = st.ssa_counter.max(rhs_st.ssa_counter);
            let skipped = mutated_keys
                .iter()
                .any(|key| st.persistent.contains_key(key))
                .then(|| st.clone());
            for k in mutated_keys {
                let hv = st.fresh(&k);
                st.bind_ssa(k.clone(), hv.clone());
                self.assume_range_for_ssa_key(st, &k, &hv);
                if let Some(prev) = &skipped {
                    self.join_range(st, &k, &[prev, &rhs_st]);
                }
            }
            for fb in &rhs_st.freed_bufs {
                if st.var_types.contains_key(fb) || st.buf_caps.contains_key(fb) {
                    st.mark_buf_freed(fb);
                }
            }
            st.proven_obligations += rhs_st.proven_obligations - st.proven_obligations;
            st.eliminated_bounds_checks +=
                rhs_st.eliminated_bounds_checks - st.eliminated_bounds_checks;
            st.eliminated_div_checks += rhs_st.eliminated_div_checks - st.eliminated_div_checks;
            st.observations = rhs_st.observations;
        }
        let lin = self.fresh_bool(st, left);
        ExprInfo::with_lin(lin, Type::Bool)
    }

    #[inline(never)]
    fn index_read(
        &mut self,
        f: &FnDecl,
        expr: &Expr,
        st: &mut VerifyState,
        arr_expr: &Expr,
        idx_expr: &Expr,
    ) -> ExprInfo {
        let arr_info = self.with_child(0, |cx| cx.verify_expr_info(f, arr_expr, st));
        let idx_info = self.with_child(1, |cx| cx.verify_expr_info(f, idx_expr, st));
        self.require_numeric(f, &idx_info, idx_expr);
        match arr_info.ty.clone() {
            Some(Type::Array(elem_ty, n)) => {
                let index = idx_info.lin.clone();
                let mut in_bounds = false;
                if let Some(idx_e) = idx_info.lin {
                    let bounds_goal = Formula::And(vec![
                        Formula::ge(idx_e.clone(), LinExpr::constant(0)),
                        Formula::lt(idx_e.clone(), LinExpr::constant(n as i128)),
                    ]);
                    if self.check_with_fallback(
                        f,
                        st,
                        &bounds_goal,
                        Obligation {
                            code: "E_BOUNDS_UNPROVEN",
                            msg: &format!(
                                "array index `{}[{}]` out-of-bounds (len = {})",
                                arr_expr.to_source(),
                                idx_expr.to_source(),
                                n
                            ),
                            violated: Some(format!("0 <= {} < {}", idx_expr.to_source(), n)),
                            span: &expr.span,
                            hint: "use an index from zero up to, but excluding, the array length",
                        },
                        Some(crate::hir_view::CheckAt::Index),
                        idx_e
                            .as_const()
                            .map(|v| crate::smt_bridge::WitnessBinding::Index(v, n)),
                    ) {
                        st.eliminated_bounds_checks += 1;
                        in_bounds = true;
                    }
                } else {
                    self.emit_fn_diag(
                        f,
                        "E_BOUNDS_UNPROVEN",
                        &expr.span,
                        format!(
                            "non-linear array index `{}` cannot be proven in [0, {})",
                            idx_expr.to_source(),
                            n
                        ),
                        Some(format!("0 <= {} < {}", idx_expr.to_source(), n)),
                        "mask or guard index with a decidable linear bound".to_string(),
                    );
                }
                let tracked = match (&arr_expr.kind, &index) {
                    (ExprKind::Var(name), Some(at)) if in_bounds && st.tracked(name).is_some() => {
                        Some((name, at))
                    }
                    _ => None,
                };
                if let Some(held) = tracked.and_then(|(name, at)| self.read_element(st, name, at)) {
                    let loaded = ExprInfo::with_lin(held, *elem_ty);
                    if tracked.is_some_and(|(n, _)| self.symbolic_write(st, n)) {
                        self.link_read(st, arr_expr, index.as_ref(), &loaded);
                    }
                    return ExprInfo {
                        index_value: index,
                        ..loaded
                    };
                }
                if let (ExprKind::Var(name), Some(at)) = (
                    &arr_expr.kind,
                    index
                        .as_ref()
                        .and_then(LinExpr::as_const)
                        .and_then(|v| usize::try_from(v).ok()),
                ) {
                    if !st.var_types.contains_key(name) {
                        let slot = self.const_slot(&st.crate_name, name);
                        match self.const_arrays.get(&slot).and_then(|xs| xs.get(at)) {
                            Some(ConstVal::Int(n)) => {
                                return ExprInfo::with_lin(LinExpr::constant(*n), *elem_ty)
                            }
                            Some(ConstVal::Bool(v)) => {
                                return ExprInfo::with_lin(
                                    LinExpr::constant(i128::from(*v)),
                                    *elem_ty,
                                )
                            }
                            _ => {}
                        }
                    }
                }
                let loaded = self.load_element_info(&arr_info, *elem_ty, st, "elem");
                if in_bounds {
                    self.link_read(st, arr_expr, index.as_ref(), &loaded);
                }
                if let (Some((name, _)), Some(lin)) = (tracked, &loaded.lin) {
                    self.bound_by_elements(st, name, lin);
                }
                record_element(
                    f,
                    st,
                    arr_expr,
                    index.clone(),
                    LinExpr::constant(n as i128),
                    &loaded,
                );
                ExprInfo {
                    index_value: index,
                    ..loaded
                }
            }
            Some(Type::Slice(elem_ty)) => {
                if arr_info.is_freed_slice {
                    self.emit_fn_diag(
                        f,
                        "E_USE_AFTER_FREE",
                        &expr.span,
                        format!(
                            "use-after-free: slice `{}` derives from a buffer freed via `mem.free`",
                            arr_expr.to_source()
                        ),
                        Some(format!("backing buffer of `{}` live", arr_expr.to_source())),
                        format!(
                            "do not index `{}` after freeing its backing buffer",
                            arr_expr.to_source()
                        ),
                    );
                }
                let index = idx_info.lin.clone();
                if let (Some(idx_e), Some(slen)) = (idx_info.lin, arr_info.slice_len.clone()) {
                    let bounds_goal = Formula::And(vec![
                        Formula::ge(idx_e.clone(), LinExpr::constant(0)),
                        Formula::lt(idx_e.clone(), slen.clone()),
                    ]);
                    let index_witness = idx_e.as_const().and_then(|index| {
                        let len = usize::try_from(crate::numeric::fixed_int(st, &slen)?).ok()?;
                        Some(crate::smt_bridge::WitnessBinding::Index(index, len))
                    });
                    if self.check_with_fallback(
                        f,
                        st,
                        &bounds_goal,
                        Obligation {
                            code: "E_SLICE_BOUNDS",
                            msg: &format!("slice index `{}[{}]` out of bounds (must prove `0 <= idx && idx < {}.len`)", arr_expr.to_source(), idx_expr.to_source(), arr_expr.to_source()),
                            violated: Some(format!("0 <= {} && {} < {}.len", idx_expr.to_source(), idx_expr.to_source(), arr_expr.to_source())),
                            span: &expr.span,
                            hint: &if matches!(&idx_expr.kind, ExprKind::Var(_)) {
                                format!("guard `if {0} >= 0 && {0} < {1}.len` or iterate with `for {0} in 0..{1}.len`", idx_expr.to_source(), arr_expr.to_source())
                            } else {
                                format!("guard `if {0} >= 0 && {0} < {1}.len`", idx_expr.to_source(), arr_expr.to_source())
                            },
                        },
                        Some(crate::hir_view::CheckAt::Index),
                        index_witness.or(Some(crate::smt_bridge::WitnessBinding::Operand(&idx_expr.to_source(), &idx_e))),
                    ) {
                        st.eliminated_bounds_checks += 1;
                    }
                } else {
                    self.emit_fn_diag(
                        f,
                        "E_SLICE_BOUNDS",
                        &expr.span,
                        format!(
                            "non-linear slice index `{}` cannot be proven in [0, {}.len)",
                            idx_expr.to_source(),
                            arr_expr.to_source()
                        ),
                        Some(format!(
                            "0 <= {} && {} < {}.len",
                            idx_expr.to_source(),
                            idx_expr.to_source(),
                            arr_expr.to_source()
                        )),
                        format!(
                            "guard index with `0 <= idx && idx < {}.len`",
                            arr_expr.to_source()
                        ),
                    );
                }
                let loaded = self.load_element_info(&arr_info, *elem_ty, st, "slice_elem");
                self.link_read(st, arr_expr, index.as_ref(), &loaded);
                if let (ExprKind::Var(_), Some(len)) = (&arr_expr.kind, arr_info.slice_len.clone())
                {
                    record_element(f, st, arr_expr, index, len, &loaded);
                }
                loaded
            }
            _ => {
                self.type_mismatch(
                    f,
                    &expr.span,
                    format!("`{}` cannot be indexed", arr_expr.to_source()),
                );
                let elem = st.fresh("elem");
                st.assume_i64_range(&elem);
                ExprInfo::with_lin(LinExpr::var(elem), Type::I64)
            }
        }
    }

    fn refine_division_hint(
        &mut self,
        start: usize,
        st: &VerifyState,
        node: &Expr,
        ty: Option<&Type>,
    ) {
        if self.diagnostics.len() == start {
            return;
        }
        let ExprKind::BinOp(op, lhs, rhs) = &node.kind else {
            return;
        };
        let divisor = self
            .expr_to_lin(rhs, st, &HashMap::new())
            .and_then(|x| crate::numeric::fixed_int(st, &x));
        let overflow = ty.filter(|ty| divisor == Some(-1) && ty.is_signed_int());
        for diag in &mut self.diagnostics[start..] {
            if diag.code != "E_DIV_BY_ZERO" || diag.span != node.span {
                continue;
            }
            if let Some(ty) = overflow {
                let name = ty.display();
                diag.code = "E_INT_OVERFLOW";
                diag.message = format!("{name} overflow in `{name}::MIN {} -1`", op.sym());
                diag.violated_contract = Some(format!("{} != {name}::MIN", lhs.to_source()));
                diag.missing.clone_from(&diag.violated_contract);
                diag.repair_hint = format!(
                    "avoid `{name}::MIN {} -1` overflow with a precondition or guard excluding the minimum value",
                    op.sym()
                );
            } else if divisor == Some(0) {
                diag.repair_hint =
                    "divisor is constant 0; division by zero is always invalid".into();
            } else {
                continue;
            }
            diag.fix_hint = Some(diag.repair_hint.clone());
        }
    }

    fn verify_binop_chain(
        &mut self,
        f: &FnDecl,
        st: &mut VerifyState,
        top_op: BinOp,
        top_expr: &Expr,
        top_l: &Expr,
        top_r: &Expr,
    ) -> ExprInfo {
        let mut steps = Vec::new();
        let mut typed = crate::hir_view::child(self.facts.expr, 0);
        steps.push((top_op, top_expr, top_l, top_r, self.facts.expr));
        let mut cur = top_l;
        while let ExprKind::BinOp(op, l, r) = &cur.kind {
            if matches!(op, BinOp::And | BinOp::Or) {
                break;
            }
            steps.push((*op, cur, l, r, typed));
            typed = crate::hir_view::child(typed, 0);
            cur = l;
        }
        if steps.len() == 1 && !matches!(top_op, BinOp::Div | BinOp::Mod) {
            return self.verify_binop(f, st, top_op, top_expr, top_l, top_r);
        }
        let mut acc = self.with_expr(typed, |cx| cx.verify_expr_info(f, cur, st));
        for (op, node, l_expr, r_expr, parent) in steps.into_iter().rev() {
            let start = self.diagnostics.len();
            acc = self.with_expr(parent, |cx| {
                cx.verify_binop_rhs(f, st, op, node, (acc, l_expr), r_expr)
            });
            if matches!(op, BinOp::Div | BinOp::Mod) {
                self.refine_division_hint(start, st, node, acc.ty.as_ref());
            }
            acc.hir_ty = parent.map(|e| e.ty.clone());
        }
        acc
    }
}
