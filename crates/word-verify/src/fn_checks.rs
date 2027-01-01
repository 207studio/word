use crate::borrow;
use crate::cap::fn_canonical_key;
use crate::old::{bind_old, rewrite_old};
use crate::prov;
use crate::smt_bridge::Obligation;
use crate::state::{ExprInfo, ResourceStatus, VerifyState};
use crate::summary::field_path;
use crate::UnitCx;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use word_ast::ast::*;
use word_smt::LinExpr;

impl<'a> UnitCx<'_, 'a> {
    pub(crate) fn check_no_leaks(
        &mut self,
        f: &FnDecl,
        st: &VerifyState,
        returned_var: Option<&str>,
        span: &Span,
    ) {
        let mut leaked: Vec<(String, String, String)> = Vec::new();
        for (var, (rname, own, status)) in &st.linear_state {
            if Some(var.as_str()) == returned_var {
                continue;
            }
            if *own == Ownership::Own {
                if let ResourceStatus::Live(cur_s) = status {
                    leaked.push((var.clone(), rname.clone(), cur_s.clone()));
                }
            }
        }
        leaked.sort();
        for (var, rname, cur_s) in leaked {
            self.emit_fn_diag(
                f,
                "E_RESOURCE_LEAK",
                span,
                format!(
                    "linear resource leak: `{}: {}@{}` was never consumed or returned",
                    var, rname, cur_s
                ),
                Some(format!("linear resource {} consumed exactly once", var)),
                format!(
                    "call a closing/consuming function on `{}` or `consume {}` before returning",
                    var, var
                ),
            );
        }
    }

    pub(crate) fn check_scoped_leaks(
        &mut self,
        f: &FnDecl,
        st: &VerifyState,
        outer_keys: &HashSet<String>,
        span: &Span,
    ) {
        let mut leaked: Vec<(String, String, String)> = Vec::new();
        for (var, (rname, own, status)) in &st.linear_state {
            if outer_keys.contains(var) {
                continue;
            }
            if *own == Ownership::Own {
                if let ResourceStatus::Live(cur_s) = status {
                    leaked.push((var.clone(), rname.clone(), cur_s.clone()));
                }
            }
        }
        leaked.sort();
        for (var, rname, cur_s) in leaked {
            self.emit_fn_diag(
                f,
                "E_RESOURCE_LEAK",
                span,
                format!(
                    "scoped linear resource leak: `{}: {}@{}` went out of scope unconsumed",
                    var, rname, cur_s
                ),
                Some(format!(
                    "linear resource {} consumed before scope exit",
                    var
                )),
                format!("consume `{}` before leaving this block/branch/loop", var),
            );
        }
    }

    pub(crate) fn report_generic(&mut self, f: &FnDecl) -> bool {
        if self.can_verify_generic_modular(f) {
            return false;
        }
        let generic = f.has_generics();
        if generic {
            self.emit_fn_diag(
                f,
                "E_TYPE_MISMATCH",
                &f.span,
                format!(
                    "`{}` still has generic types; monomorphise before verification",
                    f.name
                ),
                None,
                "run `monomorphize_program` and verify the instantiated program".to_string(),
            );
        }
        generic
    }

    pub(crate) fn report_ownership(&mut self, f: &FnDecl, needs_measure: bool) {
        let key = fn_canonical_key(f);
        let Some(report) = self.items.own.get(&key) else {
            return;
        };
        let diags: Vec<_> = report
            .diags
            .iter()
            .map(|d| (d.code, d.span, d.message.clone(), d.hint.clone()))
            .collect();
        let drops = report.effect_drops();
        for (code, span, message, hint) in diags {
            self.emit_fn_diag(f, code, &span, message, None, hint);
        }
        let mut seen = BTreeSet::new();
        for (type_key, span) in drops {
            if !seen.insert(type_key.clone()) {
                continue;
            }
            if self.items.generics.is_type_argument(&key, &type_key) {
                continue;
            }
            let effects = self
                .items
                .units
                .iter()
                .find(|u| u.key == type_key)
                .and_then(|u| self.required_from(f, &fn_canonical_key(&u.function)))
                .unwrap_or_default();
            let label = format!("drop of `{}`", type_key);
            for effect in effects {
                self.require_effect(f, &effect, &label, &span);
                self.check_crate_cap_budget(f, &effect, Some(&label), &span);
            }
        }
        let through_drop = needs_measure
            && self.items.units.iter().any(|u| {
                let node = fn_canonical_key(&u.function);
                node != key
                    && self.call_graph.in_same_recursive_scc(&key, &node)
                    && !u.function.effects.iter().any(|e| e == "diverge")
            });
        if through_drop {
            self.emit_fn_diag(
                f,
                "E_RECURSION_NON_TOTAL",
                &f.span,
                format!(
                    "`{}` recurses through an implicit drop, which has no termination measure",
                    f.name
                ),
                None,
                "move the value out of the cycle or declare `eff { diverge }`".to_string(),
            );
        }
    }

    pub(crate) fn report_seal_purity(&mut self, f: &FnDecl) {
        if !f.is_pub {
            return;
        }
        let owner = self.owning_crate_for(f).to_string();
        let Some(sealed) = self.cap_policy.sealed.get(&owner) else {
            return;
        };
        let key = fn_canonical_key(f);
        let sources = self.fn_effects.get(&key);
        let hidden = f
            .effects
            .iter()
            .chain(
                sources
                    .into_iter()
                    .flatten()
                    .filter(|(s, _)| s.origin == owner && !self.items.generics.inherited(&key, s))
                    .map(|(s, _)| &s.effect),
            )
            .find(|e| sealed.contains(*e))
            .cloned();
        // Dependents see only the signature of a non-generic item, so foreign effects under a
        // sealed name would be hidden along with the crate's own.
        let foreign = if (self.instance_drop.is_some() || f.mono_origin.is_some())
            || self.items.generics.instances.contains_key(&key)
        {
            None
        } else {
            sources
                .into_iter()
                .flatten()
                .map(|(s, _)| s)
                .find(|s| s.origin != owner && sealed.contains(&s.effect))
                .cloned()
        };
        let pure = hidden.is_some() && f.effects.iter().all(|e| sealed.contains(e));
        if let Some(source) = foreign {
            self.emit_fn_diag(
                f,
                "E_SEAL_FOREIGN",
                &f.span,
                format!(
                    "`{}` reaches effect `{}` of crate `{}`, which the seal of crate `{}` must not hide",
                    f.name, source.effect, source.origin, owner
                ),
                Some("a seal hides only the sealing crate's own effects".to_string()),
                format!("remove the use of `{}` from `{}`, make it generic over the type, or stop sealing `{}`", source.origin, f.name, source.effect),
            );
        }
        if let (true, Some(hidden)) = (pure, hidden) {
            self.emit_fn_diag(
                f,
                "E_SEAL_PURE",
                &f.span,
                format!("`{}` has the sealed effect `{}` but declares no visible effect, so callers would see it as pure", f.name, hidden),
                Some("a sealed public function declares a non-sealed effect".to_string()),
                format!("declare a non-sealed effect such as `mem` on `{}`, or make it private", f.name),
            );
        }
    }

    pub(crate) fn open_dispatch(&self, f: &FnDecl) -> bool {
        f.body.is_empty()
            && f.params.first().is_some_and(|p| p.ty.is_stored_fn())
            && self
                .program
                .dispatch_tables
                .get(&f.name)
                .is_some_and(Vec::is_empty)
    }

    pub(crate) fn place_bodies(&self) -> borrow::Placed {
        let root = self.cap_policy.crate_name.as_str();
        let stub = |f: &FnDecl| {
            f.is_extern_c
                || self.open_dispatch(f)
                || f.body.is_empty()
                    && !root.is_empty()
                    && !f.crate_name.is_empty()
                    && f.crate_name != root
        };
        let mut bodies = BTreeMap::new();
        for f in self.program.functions.iter().filter(|f| !stub(f)) {
            bodies.insert(fn_canonical_key(f), (f, false));
        }
        let mut drops = BTreeMap::new();
        let mut element_sweeps = BTreeSet::new();
        for u in &self.items.units {
            let key = fn_canonical_key(&u.function);
            if !u.function.body.is_empty() && self.has_structural_drop(&u.function, &key) {
                element_sweeps.insert(u.key.clone());
            }
            drops.insert(u.key.clone(), key.clone());
            bodies.insert(key, (&u.function, true));
        }
        let summaries = &self.view.program.summaries;
        let mut derefs = BTreeMap::new();
        for (key, summary) in &summaries.by_key {
            let mut accesses = BTreeSet::new();
            for &index in &summary.derefs_params {
                if let Some(Some(fields)) = summary.derefs_param_fields.get(&index) {
                    for field in fields {
                        accesses.insert((index, format!(".{field}")));
                    }
                } else {
                    accesses.insert((index, String::new()));
                }
            }
            if !accesses.is_empty() {
                derefs.insert(key.clone(), accesses);
            }
        }
        borrow::place_all(
            borrow::Context {
                table: &self.types,
                callee_keys: &summaries.name_to_key,
                derefs: &derefs,
                frees: &self.fn_frees_params,
                returns: &self.fn_returns_params,
                explicit: &self.fn_fallback_frees,
                placements: &prov::Placements::new(),
                drops: &drops,
                element_sweeps: &element_sweeps,
                track: bodies
                    .values()
                    .any(|(f, _)| f.effects.iter().any(|e| e == "raw_mem")),
                track_fresh_cells: bodies.values().any(|(f, _)| {
                    let in_scope = if root.is_empty() {
                        !self
                            .cap_policy
                            .sealed
                            .get(&f.crate_name)
                            .is_some_and(|s| s.contains("raw_mem"))
                    } else {
                        f.crate_name == root
                    };
                    in_scope && f.effects.iter().any(|e| e == "raw_mem")
                }),
            },
            &bodies,
        )
    }

    pub(crate) fn report_borrows(&mut self, f: &FnDecl) {
        let key = fn_canonical_key(f);
        let known = self.placed.reports.get(&key).cloned();
        let report = known.unwrap_or_default();
        self.untracked = report.untracked;
        for mut diag in report.diags {
            if diag.kind == crate::borrow::BorrowKind::MemoryLeak && diag.span.line != 0 {
                if let Some(prefix) = diag.message.strip_suffix("on line 0") {
                    diag.message = format!("{prefix}on line {}", diag.span.line);
                }
            }
            let (code, obligation, hint) = match diag.kind {
                crate::borrow::BorrowKind::MemoryLeak => (
                    "E_MEMORY_LEAK",
                    "allocation freed",
                    "free the allocation with `mem.free` before returning (or use an owned std type like Vec/String)",
                ),
                crate::borrow::BorrowKind::UseAfterFree => (
                    "E_USE_AFTER_FREE",
                    "backing buffer live",
                    "keep each allocation live until its last access and pass distinct allocations when a parameter may be released",
                ),
            };
            self.emit_fn_diag(
                f,
                code,
                &diag.span,
                diag.message,
                Some(obligation.into()),
                hint.into(),
            );
        }
    }

    pub(crate) fn seed_drop_fields(&mut self, f: &FnDecl, st: &mut VerifyState) {
        let key = fn_canonical_key(f);
        let Some(unit) = self
            .items
            .units
            .iter()
            .find(|u| fn_canonical_key(&u.function) == key)
        else {
            return;
        };
        let Some(self_name) = unit.function.params.first().map(|p| p.name.clone()) else {
            return;
        };
        for (field, ty) in unit.linear_fields.clone() {
            let name = format!("{}.{}", self_name, field);
            st.var_types.insert(name.clone(), ty.clone());
            st.var_ownership.insert(name.clone(), Ownership::Own);
            st.bind_ssa(name.clone(), name.clone());
            let entry = match &ty {
                Type::Resource { name: r, state } => {
                    (r.clone(), ResourceStatus::Live(state.clone()))
                }
                Type::Enum(e) => {
                    self.assume_enum_range(st, &name, e);
                    (e.clone(), ResourceStatus::Live("Pending".to_string()))
                }
                _ => continue,
            };
            st.linear_state
                .insert(name, (entry.0, Ownership::Own, entry.1));
        }
    }

    pub(crate) fn check_function_exit(
        &mut self,
        f: &FnDecl,
        st: &mut VerifyState,
        returned: Option<(&Stmt, &ExprInfo)>,
    ) {
        let Some(index) = self.facts.exits.as_ref() else {
            return;
        };
        let (edge, kind, span) = match returned {
            Some((stmt, _)) => (
                index.at(&self.facts.path),
                word_own::ExitKind::Return,
                stmt.span,
            ),
            None => (index.root(), word_own::ExitKind::Fallthrough, f.span),
        };
        let Some(plan) = self
            .frozen
            .items
            .own
            .get(&fn_canonical_key(f))
            .and_then(|report| report.exits.get(&(edge, kind)))
        else {
            self.emit_fn_diag(
                f,
                "E_EXIT_PLAN",
                &span,
                "missing ownership plan for function exit".into(),
                None,
                "verify the elaborated function body".into(),
            );
            return;
        };
        if returned.is_some_and(|(_, info)| info.is_freed_slice) {
            self.emit_fn_diag(
                f,
                "E_USE_AFTER_FREE",
                &span,
                "returned value references a released buffer".into(),
                None,
                "keep the backing buffer live through the return".into(),
            );
        }
        for name in &plan.writebacks {
            self.check_stored_range(f, st, name, &span);
            if let Some(Type::Struct(sname) | Type::Generic { name: sname, .. }) =
                st.var_types.get(name).cloned()
            {
                let value = |st: &VerifyState, rel: &str| {
                    Some(LinExpr::var(st.current_ssa(&format!("{name}.{rel}"))))
                };
                self.prove_invariants(f, st, &sname, &value, "inout writeback", &span);
            }
        }
    }

    pub(crate) fn check_postconditions(
        &mut self,
        f: &FnDecl,
        st: &mut VerifyState,
        fn_ret_ty: &Type,
        ret_info: &ExprInfo,
        expr: &Expr,
        span: &Span,
    ) {
        if let Some(range) = st.result_range.clone() {
            self.check_range_value(
                f,
                st,
                &range,
                ret_info.lin.as_ref(),
                span,
                "E_POSTCOND_FAIL",
            );
        }
        let mut subst = HashMap::new();
        if fn_ret_ty.is_float() {
            let bound = ret_info
                .float_value
                .as_ref()
                .and_then(|v| st.float_input("ret", fn_ret_ty, v))
                .unwrap_or_else(|| {
                    let name = st.fresh("ret");
                    st.declare_float(&name, fn_ret_ty);
                    LinExpr::var(name)
                });
            subst.insert("ret".to_string(), bound.clone());
            subst.insert("v".to_string(), bound);
        } else if let Some(ref ret_e) = ret_info.lin {
            subst.insert("ret".to_string(), ret_e.clone());
            subst.insert("v".to_string(), ret_e.clone());
        }
        if let Some(ref rlen) = ret_info.slice_len {
            subst.insert("ret.len".to_string(), rlen.clone());
            subst.insert("v.len".to_string(), rlen.clone());
        }
        if let Some(path) = field_path(expr) {
            match self.resolve_ssa_key_type(st, &path) {
                Some(Type::Array(..)) => {
                    if let Some(array) = self.array_snapshot(st, &path) {
                        for name in ["ret", "v"] {
                            subst.insert(crate::quantified::cells(name), LinExpr::var(&array));
                        }
                    }
                }
                Some(Type::Struct(sname)) => {
                    self.bind_struct_arg_subst(st, &path, "ret", &sname, &mut subst);
                    self.bind_struct_arg_subst(st, &path, "v", &sname, &mut subst);
                }
                Some(Type::Generic { name: sname, args }) if self.structs.contains_key(&sname) => {
                    self.bind_struct_arg_subst_generic(st, &path, "ret", &sname, &args, &mut subst);
                    self.bind_struct_arg_subst_generic(st, &path, "v", &sname, &args, &mut subst);
                }
                _ => {}
            }
        } else if let ExprKind::StructLit {
            name,
            fields,
            type_args,
        } = &expr.kind
        {
            if ret_info.struct_field_ssas.is_empty() {
                let targs = if !type_args.is_empty() {
                    type_args.as_slice()
                } else if let Type::Generic { args, .. } = fn_ret_ty {
                    args.as_slice()
                } else {
                    &[]
                };
                self.bind_struct_lit_subst_generic(st, "ret", name, targs, fields, &mut subst);
                self.bind_struct_lit_subst_generic(st, "v", name, targs, fields, &mut subst);
            } else {
                for (rel_key, fssa) in &ret_info.struct_field_ssas {
                    subst.insert(format!("ret.{}", rel_key), LinExpr::var(fssa));
                    subst.insert(format!("v.{}", rel_key), LinExpr::var(fssa));
                }
            }
        } else if !ret_info.struct_field_ssas.is_empty() {
            for (rel_key, fssa) in &ret_info.struct_field_ssas {
                subst.insert(format!("ret.{}", rel_key), LinExpr::var(fssa));
                subst.insert(format!("v.{}", rel_key), LinExpr::var(fssa));
            }
        }

        if !f.params.iter().any(|p| p.name == "v") {
            st.arrays.remove("v");
        }
        let has_verifiable_ret = !subst.is_empty() || *fn_ret_ty == Type::Unit;
        for p in &f.params {
            if p.ownership != Ownership::Inout
                && !matches!(
                    p.ty,
                    Type::Struct(_) | Type::Generic { .. } | Type::TypeParam(_)
                )
            {
                let len_key = format!("{}.len", p.name);
                subst
                    .entry(p.name.clone())
                    .or_insert_with(|| LinExpr::var(&p.name));
                st.entry_elements(&p.name, &self.entry_ssa, &mut subst);
                if matches!(p.ty, Type::Slice(_)) {
                    subst
                        .entry(len_key.clone())
                        .or_insert_with(|| LinExpr::var(len_key));
                }
            }
        }
        if has_verifiable_ret {
            let mut post_roots: HashSet<String> = f.params.iter().map(|p| p.name.clone()).collect();
            post_roots.insert("ret".to_string());
            post_roots.insert("v".to_string());
            let mut post_st = st.scoped_for_contract(&post_roots);
            let copies: HashSet<_> = f
                .params
                .iter()
                .filter(|p| self.copies_aggregate(p.ownership, &p.ty))
                .map(|p| p.name.as_str())
                .collect();
            if !copies.is_empty() {
                for (key, ssa) in post_st.ssa_map.iter_mut() {
                    if copies.contains(key.split('.').next().unwrap_or(key)) {
                        ssa.clone_from(self.entry_ssa.get(key).unwrap_or(key));
                    }
                }
            }
            post_st
                .var_types
                .insert("ret".to_string(), fn_ret_ty.clone());

            for ref_expr in f
                .ret_refinement
                .iter()
                .flat_map(word_verify_contracts::free_predicates)
            {
                match self.contract_formula_in(ref_expr, st, &mut post_st, &subst) {
                    Some(goal) => {
                        self.check_obligation(
                                    f,
                                    st,
                                    &goal,
                                    Obligation {
                                        code: "E_POSTCOND_FAIL",
                                        msg: &format!("return refinement `{}` violated", ref_expr.to_source()),
                                        violated: Some(ref_expr.to_source()),
                                        span,
                                        hint: "ensure returned expression satisfies return type refinement or strengthen `req`",
                                    },
                                );
                    }
                    None => self.push_undecidable(f, ref_expr),
                }
            }

            st.var_types.insert("ret".to_string(), fn_ret_ty.clone());
            let has_v_param = f.params.iter().any(|p| p.name == "v");
            let entry_subst: HashMap<String, LinExpr> = self
                .entry_ssa
                .iter()
                .map(|(k, v)| (k.clone(), LinExpr::var(v)))
                .collect();
            for ens in &f.ensures {
                if crate::content::trusted_clause(ens).is_some()
                    || crate::iface::key_dependency(ens)
                {
                    continue;
                }
                let mut old_paths = Vec::new();
                let rewritten = rewrite_old(ens, &mut old_paths);
                let mut ens_subst = subst.clone();
                if has_v_param {
                    ens_subst.remove("v");
                    ens_subst.remove("v.len");
                    ens_subst.retain(|k, _| !k.starts_with("v."));
                    if let Some(vp) = f.params.iter().find(|p| p.name == "v") {
                        if vp.ownership != Ownership::Inout
                            && !matches!(
                                vp.ty,
                                Type::Struct(_) | Type::Generic { .. } | Type::TypeParam(_)
                            )
                        {
                            ens_subst.insert("v".to_string(), LinExpr::var("v"));
                            if matches!(vp.ty, Type::Slice(_)) {
                                ens_subst.insert("v.len".to_string(), LinExpr::var("v.len"));
                            }
                        }
                    }
                }
                crate::old::bind_entry(ens, &entry_subst, &mut ens_subst);
                for path in &old_paths {
                    let val = if let Some((_, expanded)) =
                        self.resolve_model_path(&post_st, Some(fn_ret_ty), path, *span)
                    {
                        self.expr_to_lin(&expanded, &post_st, &entry_subst)
                            .unwrap_or_else(|| {
                                LinExpr::var(self.entry_ssa.get(path).unwrap_or(path))
                            })
                    } else {
                        LinExpr::var(self.entry_ssa.get(path).unwrap_or(path))
                    };
                    bind_old(&mut ens_subst, path, val);
                }
                match self.contract_formula_in(&rewritten, st, &mut post_st, &ens_subst) {
                    Some(goal) => {
                        self.check_with_fallback(
                            f,
                            st,
                            &goal,
                            Obligation {
                                code: "E_POSTCOND_FAIL",
                                msg: &format!("postcondition `ens {}` violated", ens.to_source()),
                                violated: Some(format!("ens {}", ens.to_source())),
                                span: if matches!(ens.kind, ExprKind::Quantifier { .. }) {
                                    &ens.span
                                } else {
                                    span
                                },
                                hint: "fix implementation logic or add missing precondition `req`",
                            },
                            None,
                            Some(crate::smt_bridge::WitnessBinding::Postcondition(
                                ens,
                                ret_info.lin.as_ref().filter(|_| fn_ret_ty.is_integer()),
                            )),
                        );
                    }
                    None => self.push_undecidable(f, ens),
                }
            }
        } else if !f.ensures.is_empty() || f.ret_refinement.is_some() {
            self.emit_fn_diag(
                f,
                "E_POSTCOND_UNPROVEN",
                span,
                "return value is non-linear/opaque and cannot prove declared postconditions"
                    .to_string(),
                f.ensures.first().map(|e| e.to_source()),
                "return a verifiable expression or bind intermediate variable with contract"
                    .to_string(),
            );
        }
    }
}
