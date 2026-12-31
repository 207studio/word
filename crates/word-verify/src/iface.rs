use crate::state::VerifyState;
use crate::{Owner, UnitCx};
use std::collections::HashMap;
use word_ast::ast::*;
use word_smt::LinExpr;
use word_verify_contracts::iface::impl_bindings;

mod dependency;
mod liskov;

pub(crate) use dependency::key_dependency;

#[test]
fn copy_bound_excludes_move_only_targets() {
    use word_parse::{lexer::tokenize, parser::Parser};

    let blanket = "impl<T: Copy> Kind for T { fn kind(view self) -> i64 { ret 1; } }";
    for (item, explicit, probe) in [
        ("Item", "impl Kind for Item", "Item"),
        ("Item<T>", "impl<T> Kind for Item<T>", "Item<i64>"),
    ] {
        let explicit = format!("{explicit} {{ fn kind(view self) -> i64 {{ ret 2; }} }}");
        for (a, b) in [(blanket, explicit.as_str()), (explicit.as_str(), blanket)] {
            for (drop_decl, overlaps) in [("drop Inner(self) {}", false), ("", true)] {
                let src = format!(
                    "struct Inner {{ n: i64 }}
                     struct {item} {{ value: Inner }}
                     {drop_decl}
                     iface Kind {{ fn kind(view self) -> i64; }}
                     {a} {b}
                     fn which<T: Kind>(view x: T) -> i64 {{ ret x.kind(); }}
                     fn probe(view x: {probe}) -> i64 {{ ret which(x); }}"
                );
                let parsed = Parser::new(tokenize(&src).unwrap())
                    .parse_program()
                    .unwrap();
                let program = word_mono::elaborate_program(&parsed).unwrap();
                let report = crate::Verifier::new(&program).verify_uncached();
                let codes: Vec<_> = report.diagnostics.iter().map(|d| d.code).collect();
                let expected: &[_] = if overlaps {
                    &["E_IFACE_DUPLICATE_IMPL"]
                } else {
                    &[]
                };
                assert_eq!(codes, expected, "{src}");
            }
        }
    }
}

impl<'a> UnitCx<'_, 'a> {
    pub(crate) fn verify_iface_decls_and_bounds(&mut self, crate_filter: &str) {
        let ifaces = self.frozen.program.ifaces.iter().filter(|i| {
            crate_filter.is_empty() || i.crate_name.is_empty() || i.crate_name == crate_filter
        });
        for iface in ifaces {
            for m in &iface.methods {
                let synth_fn = FnDecl {
                    is_lemma: false,
                    is_ghost: false,
                    is_pub: iface.is_pub,
                    crate_name: iface.crate_name.clone(),
                    name: format!("{}::{}", iface.name, m.name),
                    params: m.params.clone(),
                    ret_ty: m.ret_ty.clone(),
                    ret_ownership: m.ret_ownership,
                    ret_refinement: m.ret_refinement.clone(),
                    effects: m.effects.clone(),
                    requires: m.requires.clone(),
                    ensures: m.ensures.clone(),
                    decreases: m.decreases.clone(),
                    body: Vec::new(),
                    type_params: iface.type_params.clone(),
                    type_bounds: Vec::new(),
                    mono_origin: None,
                    method_of: None,
                    method_name: None,
                    is_extern_c: false,
                    span: m.span,
                };
                self.unmodeled_assumption = false;
                let mut st = VerifyState::new();
                st.crate_name = iface.crate_name.clone();
                for p in &m.params {
                    let p_ty = self.resolve_type(&p.ty, &synth_fn.name, &iface.crate_name, &p.span);
                    st.var_types.insert(p.name.clone(), p_ty);
                }
                let ret_ty =
                    self.resolve_type(&m.ret_ty, &synth_fn.name, &iface.crate_name, &m.span);
                self.verify_iface_ranges(&synth_fn, &ret_ty);
                for p in &m.params {
                    if let Some(ref r) = p.refinement {
                        let p_ty = st.var_types.get(&p.name).cloned();
                        self.check_contract_opaque_privacy_with_v(
                            &synth_fn,
                            &st,
                            &ret_ty,
                            p_ty.as_ref(),
                            r,
                        );
                    }
                }
                if let Some(ref rr) = m.ret_refinement {
                    self.check_contract_opaque_privacy_with_v(
                        &synth_fn,
                        &st,
                        &ret_ty,
                        Some(&ret_ty),
                        rr,
                    );
                }
                for req in &m.requires {
                    self.check_contract_opaque_privacy(&synth_fn, &st, &ret_ty, req);
                }
                for ens in &m.ensures {
                    self.check_contract_opaque_privacy(&synth_fn, &st, &ret_ty, ens);
                }
                if let Some(ref dec) = m.decreases {
                    self.check_contract_opaque_privacy(&synth_fn, &st, &ret_ty, dec);
                }
            }
        }
        let fn_bounds = self.frozen.program.functions.iter().filter(|f| {
            !f.type_bounds.is_empty()
                && (crate_filter.is_empty()
                    || f.crate_name.is_empty()
                    || f.crate_name == crate_filter)
        });
        for f in fn_bounds {
            for (tp, bs) in &f.type_bounds {
                for b in bs.iter().filter_map(Bound::interface) {
                    if b.iface != "Copy" && self.contracts().find_iface_decl(&b.iface).is_none() {
                        self.emit_diag(
                            "E_IFACE_UNKNOWN",
                            Owner {
                                function: &f.name,
                                crate_hint: &f.crate_name,
                            },
                            &b.span,
                            format!(
                                "unknown interface `{}` in bound on type parameter `{}`",
                                b.iface, tp
                            ),
                            None,
                            format!(
                                "declare `iface {}` or import it before using it as a bound",
                                b.iface
                            ),
                        );
                    }
                }
            }
        }
    }

    fn excludes_by_copy(&self, imp: &IfaceImplDecl, other: &IfaceImplDecl) -> bool {
        let Type::TypeParam(target) = &imp.target_ty else {
            return false;
        };
        imp.type_bounds.iter().any(|(tp, bounds)| {
            tp == target
                && bounds
                    .iter()
                    .filter_map(Bound::interface)
                    .any(|b| b.iface == "Copy")
        }) && (other.target_move_only || self.drop_info.is_move_only(&other.target_ty))
    }

    pub(crate) fn verify_iface_impls_inner(&mut self, only_crate: &str, pre_mono: bool) {
        if !pre_mono {
            self.check_key_dependencies(only_crate);
        }
        let mut seen_impls: Vec<(String, &IfaceImplDecl)> = Vec::new();
        let impls = &self.frozen.program.iface_impls;

        for imp in impls {
            let is_local =
                only_crate.is_empty() || imp.crate_name.is_empty() || imp.crate_name == only_crate;
            let Some(iface) = self.contracts().find_iface_decl(&imp.iface_name) else {
                if is_local {
                    self.emit_diag(
                        "E_IFACE_UNKNOWN",
                        Owner {
                            function: &imp.target_base,
                            crate_hint: &imp.crate_name,
                        },
                        &imp.span,
                        format!("unknown interface `{}` in `impl`", imp.iface_name),
                        None,
                        format!(
                            "declare `iface {}` or import it before implementing",
                            imp.iface_name
                        ),
                    );
                }
                continue;
            };

            let iface_key = if iface.crate_name.is_empty() {
                iface.name.clone()
            } else {
                format!("{}::{}", iface.crate_name, iface.name)
            };

            let overlaps = seen_impls.iter().any(|(prev_iface, prev_imp)| {
                prev_iface == &iface_key
                    && self.contracts().impls_overlap(prev_imp, imp)
                    && !self.excludes_by_copy(prev_imp, imp)
                    && !self.excludes_by_copy(imp, prev_imp)
            });
            if overlaps {
                let diag_crate = if is_local || only_crate.is_empty() {
                    imp.crate_name.as_str()
                } else {
                    only_crate
                };
                self.emit_diag(
                    "E_IFACE_DUPLICATE_IMPL",
                    Owner {
                        function: &imp.target_base,
                        crate_hint: diag_crate,
                    },
                    &imp.span,
                    format!(
                        "overlapping or duplicate implementation of interface `{}` for `{}`",
                        imp.iface_name,
                        imp.target_ty.display()
                    ),
                    None,
                    format!(
                        "keep at most one non-overlapping `impl {} for {}` block across crates",
                        imp.iface_name,
                        imp.target_ty.display()
                    ),
                );
                continue;
            }
            seen_impls.push((iface_key, imp));

            if !is_local {
                continue;
            }

            let ty_subst = impl_bindings(iface, imp);

            let impl_map: HashMap<&str, &str> = imp
                .method_fns
                .iter()
                .map(|(m, f)| (m.as_str(), f.as_str()))
                .collect();

            for im in &iface.methods {
                let Some(&impl_fn_name) = impl_map.get(im.name.as_str()) else {
                    self.emit_diag(
                        "E_IFACE_MISSING_METHOD",
                        Owner {
                            function: &imp.target_base,
                            crate_hint: &imp.crate_name,
                        },
                        &imp.span,
                        format!(
                            "`impl {} for {}` is missing required method `{}`",
                            iface.name, imp.target_base, im.name
                        ),
                        Some(format!("fn {} in iface {}", im.name, iface.name)),
                        format!(
                            "implement `fn {}` inside `impl {} for {}`",
                            im.name, iface.name, imp.target_base
                        ),
                    );
                    continue;
                };

                let found_fn = self.contracts().function(&imp.crate_name, impl_fn_name);
                let Some(impl_fn) = found_fn else {
                    if !pre_mono && !imp.type_params.is_empty() {
                        continue;
                    }
                    self.emit_diag(
                        "E_IFACE_MISSING_METHOD",
                        Owner {
                            function: &imp.target_base,
                            crate_hint: &imp.crate_name,
                        },
                        &imp.span,
                        format!(
                            "`impl {} for {}` references missing method function `{}`",
                            iface.name, imp.target_base, impl_fn_name
                        ),
                        None,
                        format!(
                            "ensure `fn {}` is defined in `impl {} for {}`",
                            im.name, iface.name, imp.target_base
                        ),
                    );
                    continue;
                };

                let mut cx = UnitCx::new(self.frozen);
                cx.fresh_queries = self.fresh_queries.clone();
                cx.work_span = impl_fn.span;
                cx.verify_liskov_method(iface, im, imp, impl_fn, &ty_subst);
                if let Some(stop) = cx.work.exhausted() {
                    cx.report_limit(impl_fn, stop);
                }
                self.diagnostics.extend(cx.diagnostics);
            }
        }
    }

    fn resolve_pre_old_lin(
        &self,
        st: &VerifyState,
        ret_ty: &Type,
        pre_subst: &HashMap<String, LinExpr>,
        path: &str,
        span: Span,
    ) -> Option<LinExpr> {
        if let Some(lin) = pre_subst.get(path) {
            return Some(lin.clone());
        }
        let (_, expanded) = self.resolve_model_path(st, Some(ret_ty), path, span)?;
        self.expr_to_lin(&expanded, st, pre_subst)
    }

    pub(crate) fn can_verify_generic_modular(&self, f: &FnDecl) -> bool {
        if f.type_params.is_empty() {
            return false;
        }
        let has_unresolved_container = f
            .params
            .iter()
            .any(|p| contains_unresolved_generic_container(&p.ty))
            || contains_unresolved_generic_container(&f.ret_ty);
        if has_unresolved_container {
            return false;
        }
        !stmts_call_other_generic_or_container(&f.body, self)
    }
}

fn contains_unresolved_generic_container(ty: &Type) -> bool {
    match ty {
        Type::Generic { .. } => true,
        Type::Slice(e) | Type::Array(e, _) | Type::NamedArray(e, _) => {
            contains_unresolved_generic_container(e)
        }
        _ => false,
    }
}

fn stmts_call_other_generic_or_container(stmts: &[Stmt], v: &UnitCx<'_, '_>) -> bool {
    stmts.iter().any(|s| match &s.kind {
        StmtKind::GhostLet { ty, value, .. } | StmtKind::Let { ty, value, .. } => {
            contains_unresolved_generic_container(ty) || expr_calls_generic_or_container(value, v)
        }
        StmtKind::LetMatch {
            ty,
            scrutinee,
            arms,
            ..
        } => {
            contains_unresolved_generic_container(ty)
                || expr_calls_generic_or_container(scrutinee, v)
                || arms
                    .iter()
                    .any(|a| stmts_call_other_generic_or_container(&a.body, v))
        }
        StmtKind::Assign { value, .. } | StmtKind::FieldAssign { value, .. } => {
            expr_calls_generic_or_container(value, v)
        }
        StmtKind::PlaceAssign {
            target: index,
            value,
        }
        | StmtKind::IndexAssign { index, value, .. } => {
            expr_calls_generic_or_container(index, v) || expr_calls_generic_or_container(value, v)
        }
        StmtKind::If {
            cond,
            then_body,
            else_body,
        } => {
            expr_calls_generic_or_container(cond, v)
                || stmts_call_other_generic_or_container(then_body, v)
                || stmts_call_other_generic_or_container(else_body, v)
        }
        StmtKind::Match { scrutinee, arms } => {
            expr_calls_generic_or_container(scrutinee, v)
                || arms
                    .iter()
                    .any(|a| stmts_call_other_generic_or_container(&a.body, v))
        }
        StmtKind::While {
            test_prefix,
            cond,
            body,
            ..
        } => {
            stmts_call_other_generic_or_container(test_prefix, v)
                || expr_calls_generic_or_container(cond, v)
                || stmts_call_other_generic_or_container(body, v)
        }
        StmtKind::Return(e) | StmtKind::Expr(e) => expr_calls_generic_or_container(e, v),
        StmtKind::Continue
        | StmtKind::Break
        | StmtKind::Transition { .. }
        | StmtKind::Consume { .. } => false,
    })
}

fn expr_calls_generic_or_container(e: &Expr, v: &UnitCx<'_, '_>) -> bool {
    match &e.kind {
        ExprKind::Closure(_) | ExprKind::Try(_) => true,
        ExprKind::IfExpr {
            cond,
            then_body,
            else_body,
        } => {
            expr_calls_generic_or_container(cond, v)
                || stmts_call_other_generic_or_container(then_body, v)
                || stmts_call_other_generic_or_container(else_body, v)
        }
        ExprKind::MatchExpr { scrutinee, arms } => {
            expr_calls_generic_or_container(scrutinee, v)
                || arms
                    .iter()
                    .any(|a| stmts_call_other_generic_or_container(&a.body, v))
        }
        ExprKind::Call {
            callee,
            args,
            type_args,
        } => {
            if !callee.starts_with("__iface::") && !callee.starts_with("mem.") {
                if !type_args.is_empty() {
                    return true;
                }
                if v.program
                    .functions
                    .iter()
                    .any(|f| f.name == *callee && !f.type_params.is_empty())
                {
                    return true;
                }
            }
            args.iter().any(|a| expr_calls_generic_or_container(a, v))
        }
        ExprKind::StructLit {
            name,
            fields,
            type_args,
        } => {
            !type_args.is_empty()
                || v.program
                    .structs
                    .iter()
                    .any(|s| s.name == *name && !s.type_params.is_empty())
                || fields
                    .iter()
                    .any(|(_, val)| expr_calls_generic_or_container(val, v))
        }
        ExprKind::EnumVariant {
            enum_name,
            payload,
            type_args,
            ..
        } => {
            !type_args.is_empty()
                || v.program
                    .enums
                    .iter()
                    .any(|en| en.name == *enum_name && !en.type_params.is_empty())
                || payload
                    .as_deref()
                    .is_some_and(|p| expr_calls_generic_or_container(p, v))
        }
        ExprKind::BinOp(_, l, r) | ExprKind::Index(l, r) => {
            expr_calls_generic_or_container(l, v) || expr_calls_generic_or_container(r, v)
        }
        ExprKind::UnOp(_, x)
        | ExprKind::Cast(x, _)
        | ExprKind::FieldAccess(x, _)
        | ExprKind::ArrayRepeat(x, _)
        | ExprKind::ArrayRepeatConst(x, _) => expr_calls_generic_or_container(x, v),
        ExprKind::ArrayLit(xs) => xs.iter().any(|x| expr_calls_generic_or_container(x, v)),
        _ => false,
    }
}
