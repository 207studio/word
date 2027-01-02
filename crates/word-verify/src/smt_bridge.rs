use crate::array_ssa::{source_name, written_marker};
use crate::cap::fn_canonical_key;
use crate::confirm::{replay_with_theory, Candidate, Model, WitnessClass};
use crate::content::ENTRY_ONLY;
use crate::facts::Facts;
use crate::state::{single_var, ConstVal, VerifyState};
use crate::summary::{
    field_path, scan_stmts_loop_stack_taint, scan_stmts_loop_uaf_escape, RoSummaryCtx,
};
use crate::{Owner, Report, UnitCx};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use word_ast::ast::*;
use word_smt::{Formula, LinExpr, ProveErr};
pub(crate) use word_verify_logic::prove::{bool_equality, comparison, formula_size};

fn collect_formula_vars<'a>(f: &'a Formula, out: &mut std::collections::BTreeSet<&'a str>) {
    match f {
        Formula::True | Formula::False | Formula::Unknown(_) => {}
        Formula::Le(lin) => out.extend(lin.coeffs.keys().map(String::as_str)),
        Formula::Not(inner) => collect_formula_vars(inner, out),
        Formula::And(parts) | Formula::Or(parts) => {
            for p in parts {
                collect_formula_vars(p, out);
            }
        }
    }
}

impl UnitCx<'_, '_> {
    pub(crate) fn nonlinear_goal(&self, st: &VerifyState, goal: &Formula) -> bool {
        let terms = st.terms.borrow();
        let mut roots = BTreeSet::new();
        collect_formula_vars(goal, &mut roots);
        let mut pending: Vec<_> = roots.into_iter().map(str::to_owned).collect();
        let mut seen = BTreeSet::new();
        while let Some(name) = pending.pop() {
            if !seen.insert(name.clone()) {
                continue;
            }
            if self.nonlinear_quantifiers.borrow().contains(&name) {
                return true;
            }
            if let Some((op, lhs, rhs, _)) = terms.binary_of(&name) {
                if matches!(op, BinOp::Div | BinOp::Mod)
                    || op == BinOp::Mul && lhs.as_const().is_none() && rhs.as_const().is_none()
                {
                    return true;
                }
                pending.extend(lhs.coeffs.into_keys());
                pending.extend(rhs.coeffs.into_keys());
            } else if let Some(alias) = terms.alias_of(&name) {
                pending.extend(alias.coeffs.into_keys());
            } else if let Some(pair) = st.bool_defs.get(&name) {
                let mut names = BTreeSet::new();
                collect_formula_vars(&pair.0, &mut names);
                pending.extend(names.into_iter().map(str::to_owned));
            }
        }
        false
    }
}

fn loop_fact_holds(st: &VerifyState, goal: &Formula) -> bool {
    let known = |f: &Formula| {
        st.path_conds
            .iter()
            .any(|fact| crate::prove::same_formula(fact, f))
    };
    if known(goal) {
        return true;
    }
    let [.., first, second] = st.witness_guards.as_slice() else {
        return false;
    };
    let opposite = |a: &Formula, b: &Formula| matches!(a, Formula::Not(inner) if crate::prove::same_formula(inner,b));
    (opposite(first, second) || opposite(second, first)) && known(first) && known(second)
}

fn exact_range_witness(st: &VerifyState, goal: &Formula) -> bool {
    if st.active_loop_invs.is_empty() {
        return false;
    }
    let mut exact_ssas = std::collections::BTreeSet::new();
    for frame in st.active_loop_invs.iter() {
        let Some(counter) = frame.exact_counter.as_deref() else {
            return false;
        };
        if let Some(ssa) = frame.header.get(counter) {
            exact_ssas.insert(ssa.as_str());
        } else {
            return false;
        }
    }
    let mut vars = std::collections::BTreeSet::new();
    collect_formula_vars(goal, &mut vars);
    if vars.is_empty() || !vars.iter().any(|v| exact_ssas.contains(*v)) {
        return false;
    }
    let terms = st.terms.borrow();
    vars.iter()
        .all(|v| exact_ssas.contains(*v) || !terms.is_loop_slot(v))
}

fn summarize_known_bounds(f: &FnDecl, st: &VerifyState) -> Vec<String> {
    let mut out = Vec::new();
    let binding = |name: &str| {
        st.active_loop_invs
            .last()
            .and_then(|frame| frame.header.get(name))
            .cloned()
            .unwrap_or_else(|| st.current_ssa(name))
    };
    for p in &f.params {
        if out.len() >= 8 {
            break;
        }
        let ssa = binding(&p.name);
        if let Some((lo, hi)) =
            crate::interval::extract_lin_bounds(&st.path_conds, &LinExpr::var(&ssa))
        {
            if lo > i64::MIN as i128 || hi < i64::MAX as i128 {
                out.push(format!("{} <= {} && {} <= {}", lo, p.name, p.name, hi));
            }
        }
        if matches!(p.ty, Type::Slice(_)) {
            let len_key = format!("{}.len", p.name);
            let len_ssa = binding(&len_key);
            if let Some((lo, hi)) =
                crate::interval::extract_lin_bounds(&st.path_conds, &LinExpr::var(&len_ssa))
            {
                out.push(format!("{} <= {} && {} <= {}", lo, len_key, len_key, hi));
            }
        }
    }
    out
}

pub(crate) struct Obligation<'a> {
    pub(crate) code: &'static str,
    pub(crate) msg: &'a str,
    pub(crate) violated: Option<String>,
    pub(crate) span: &'a Span,
    pub(crate) hint: &'a str,
}

const UNCONFIRMED_REASON: &str =
    "the proposed inputs could not be confirmed as a violation when replayed";

const UNCONFIRMED_HINT: &str =
    "unproven, not refuted: the condition may be valid, so check it before changing code; \
state the missing fact as a `req`, an invariant, or a helper function's `ens`";

#[derive(Clone, Copy)]
pub(crate) enum WitnessBinding<'a> {
    Arguments(&'a crate::call_user::UserCall<'a>),
    SequenceIndex(
        &'a crate::call_user::UserCall<'a>,
        &'a LinExpr,
        &'a LinExpr,
        &'a Expr,
    ),
    Precondition(&'a crate::call_user::UserCall<'a>, &'a Expr),
    Predicate(&'a Expr),
    Postcondition(&'a Expr, Option<&'a LinExpr>),
    Operand(&'a str, &'a LinExpr),
    Bounded(&'a str, &'a LinExpr, i128, i128),
    Index(i128, usize),
}

impl WitnessBinding<'_> {
    fn project(&self, model: &Model, clean: &mut Model) {
        let value = |lin: &LinExpr| {
            if lin.coeffs.keys().all(|key| model.contains_key(key)) {
                lin.checked_eval(model)
            } else {
                None
            }
        };
        match self {
            Self::Predicate(_) | Self::Postcondition(_, None) => {}
            Self::Postcondition(_, Some(result)) => {
                Self::Operand("ret", result).project(model, clean);
            }
            Self::Index(index, len) => {
                for (name, value) in crate::concrete::array_bounds(*index, *len) {
                    clean.entry(name).or_insert(value);
                }
            }
            Self::Arguments(call) | Self::SequenceIndex(call, ..) | Self::Precondition(call, _) => {
                for (i, param) in call.sig.params.iter().enumerate() {
                    let (name, v) = if matches!(param.ty, Type::Slice(_)) {
                        let len = match &call.cx.args[i].kind {
                            ExprKind::Str(text) => Some(text.len() as i128),
                            _ => call.cx.arg_infos[i].slice_len.as_ref().and_then(value),
                        };
                        (format!("{}.len", param.name), len)
                    } else {
                        (
                            param.name.clone(),
                            call.cx.arg_lins[i].as_ref().and_then(value),
                        )
                    };
                    let Some(v) = v else {
                        continue;
                    };
                    let key = if clean.get(&name).is_some_and(|old| *old != v) {
                        format!("{}::{name}", call.cx.callee)
                    } else {
                        name
                    };
                    clean.insert(key, v);
                }
            }
            Self::Operand(name, lin) | Self::Bounded(name, lin, ..) => {
                if let Some(v) = value(lin) {
                    clean.entry((*name).to_owned()).or_insert(v);
                    if let Self::Bounded(_, _, lower, upper) = self {
                        clean.entry("lower_bound".into()).or_insert(*lower);
                        clean.entry("upper_bound".into()).or_insert(*upper);
                    }
                }
            }
        }
    }
}

fn constant_violation(
    call: &crate::call_user::UserCall<'_>,
    req: &Expr,
    st: &VerifyState,
) -> Option<Model> {
    let mut values = Model::new();
    let mut pending = vec![req];
    while let Some(expr) = pending.pop() {
        if let ExprKind::Var(name) = &expr.kind {
            let pos = call.sig.params.iter().position(|p| p.name == *name)?;
            let arg = call.cx.arg_lins.get(pos)?.as_ref()?;
            let value = crate::numeric::fixed_int(st, arg)?;
            values.insert(name.clone(), value);
        } else {
            pending.extend(crate::own::children(expr));
        }
    }
    (!values.is_empty() && crate::concrete::eval(req, &values)? == 0).then_some(values)
}

fn source_model(
    f: &FnDecl,
    st: &VerifyState,
    model: Model,
    binding: Option<WitnessBinding<'_>>,
    show_updates: bool,
    entry_copy: impl Fn(&Param) -> bool,
) -> Model {
    let mut clean = Model::new();
    for p in &f.params {
        if matches!(p.ty, Type::Array(..) | Type::Slice(_)) {
            let prefix = format!("{}.[", p.name);
            for (name, &v) in model
                .iter()
                .filter(|(name, _)| name.starts_with(&prefix) && name.ends_with(']'))
            {
                clean.insert(source_name(name), v);
            }
        }
        for name in [p.name.clone(), format!("{}.len", p.name)] {
            if let Some(&v) = model.get(&name) {
                clean.insert(name, v);
            }
        }
    }
    let bindings = st
        .active_loop_invs
        .last()
        .map_or(&st.ssa_map, |frame| &frame.header);
    for (src_name, ssa_name) in bindings {
        let root = src_name.split('.').next().unwrap_or(src_name);
        let entry = f.params.iter().any(|p| {
            p.name == root
                && (model.contains_key(src_name)
                    || entry_copy(p)
                    || p.ownership == Ownership::Inout && crate::array_ssa::is_element(src_name))
        });
        if !show_updates
            && !entry
            && (!st.active_loop_invs.is_empty() || !st.loop_entries.is_empty())
            && !st.active_loop_invs.iter().any(|frame| {
                frame.exact_counter.as_ref() == Some(src_name)
                    || frame
                        .return_step
                        .as_ref()
                        .is_some_and(|(counter, _)| counter == src_name)
            })
        {
            continue;
        }
        if show_updates && entry && src_name != ssa_name {
            let name = source_name(src_name);
            clean.remove(&name);
            if let Some(&initial) = model.get(src_name) {
                clean.insert(format!("old({name})"), initial);
            }
        }
        let source = if entry && !show_updates {
            src_name
        } else {
            ssa_name
        };
        if let Some(&v) = model.get(source) {
            clean.insert(source_name(src_name), v);
        }
    }
    if let Some(binding) = binding {
        binding.project(&model, &mut clean);
    }
    if clean.is_empty() && st.active_loop_invs.is_empty() && st.loop_entries.is_empty() {
        model
    } else {
        clean
    }
}

impl<'a> UnitCx<'_, 'a> {
    fn has_pure_call(&self, f: &FnDecl, expr: &Expr) -> bool {
        let mut pending = vec![expr];
        while let Some(e) = pending.pop() {
            if let ExprKind::Call { callee, .. } = &e.kind {
                if self
                    .view
                    .sig_named(&f.crate_name, callee)
                    .is_some_and(|sig| sig.effects.is_empty())
                {
                    return true;
                }
            }
            pending.extend(crate::own::children(e));
        }
        false
    }

    fn clean_witness(&self, f: &FnDecl, st: &VerifyState, values: &mut Model) {
        let mut lengths = Model::new();
        values.retain(|name, v| {
            if name.parse::<i128>().is_ok() || name.starts_with("lit#") {
                return false;
            }
            let Some((root, path)) = name.split_once('.') else {
                return true;
            };
            let public = format!("{root}.len");
            if path.contains('.')
                && self
                    .resolve_model_path(st, Some(&f.ret_ty), &public, f.span)
                    .and_then(|(_, e)| field_path(&e))
                    .as_ref()
                    == Some(name)
            {
                lengths.insert(public, *v);
                return false;
            }
            true
        });
        for (name, v) in lengths {
            values.entry(name).or_insert(v);
        }
    }

    pub(crate) fn suggest_effect(&mut self, f: &FnDecl, effect: &str) {
        if self.discovery.in_trial() {
            return;
        }
        if let Some(edit) = self
            .sourcemap
            .as_ref()
            .and_then(|map| crate::edits::Written::effect(map, f, effect))
        {
            if let Some(diagnostic) = self.diagnostics.last_mut() {
                diagnostic.edits.push(edit);
            }
        }
    }

    pub(crate) fn require_effect(&mut self, f: &FnDecl, eff: &str, callee: &str, span: &Span) {
        let declared = f
            .effects
            .iter()
            .any(|e| e == eff || (eff == "io" && e == "io.out"));
        if !declared {
            self.emit_fn_diag(
                f,
                "E_EFFECT_DENIED",
                span,
                format!(
                    "undeclared capability effect: '{}' requires `eff {{ {} }}`, but '{}' only declares `eff {{ {} }}`",
                    callee, eff, f.name, f.effects.join(", ")
                ),
                Some(format!("eff {{ {} }}", eff)),
                format!("add `eff {{ {} }}` to `{}` signature or keep function pure", eff, f.name),
            );
            self.suggest_effect(f, eff);
            // Also check crate capability budget if undeclared effect would exceed crate policy
            self.check_crate_cap_budget(f, eff, Some(callee), span);
        }
    }

    fn replay_fixed_width(&self, st: &VerifyState, candidate: Candidate<'_>) -> WitnessClass {
        let ops: Vec<_> = st
            .op_terms
            .iter()
            .filter(|t| matches!(t.op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Shl))
            .collect();
        let theory = self.theory.borrow();
        if ops.is_empty() {
            return replay_with_theory(candidate, &theory);
        }
        let attempt = |mut model: Model| {
            let mut terms = candidate.terms.clone();
            let mut guards = candidate.guards.to_vec();
            for term in &ops {
                let ([a, b], Some(name)) = (term.operands.as_slice(), single_var(&term.value))
                else {
                    return None;
                };
                let x = a.checked_eval(&model)?;
                let y = b.checked_eval(&model)?;
                let result = crate::numeric::fixed_width(term.op, x, y, &term.ty)?;
                guards.push(Formula::eq(a.clone(), LinExpr::constant(x)));
                guards.push(Formula::eq(b.clone(), LinExpr::constant(y)));
                terms.define(
                    name,
                    crate::confirm::Term::Linear(LinExpr::constant(result)),
                );
                model.insert(name.into(), result);
            }
            Some(replay_with_theory(
                Candidate {
                    terms: &terms,
                    guards: &guards,
                    model: &model,
                    ..candidate
                },
                &theory,
            ))
        };
        let first = attempt(candidate.model.clone()).unwrap_or(WitnessClass::Unconfirmed);
        if first != WitnessClass::Unconfirmed {
            return first;
        }
        for p in candidate.params.iter().filter(|p| {
            ops.iter()
                .any(|t| t.operands.iter().any(|v| v.coeffs.contains_key(&p.name)))
        }) {
            let Some((lo, hi)) = p.ty.int_bounds() else {
                continue;
            };
            for value in [hi, lo, 0, 1] {
                let mut model = candidate.model.clone();
                model.insert(p.name.clone(), value);
                if let Some(real @ WitnessClass::Real(_)) = attempt(model) {
                    return real;
                }
            }
        }
        first
    }

    pub(crate) fn product_overflow_witness(
        &self,
        f: &FnDecl,
        st: &VerifyState,
        ty: &Type,
        a: &LinExpr,
        b: &LinExpr,
    ) -> Option<Model> {
        let (min, max) = ty.int_bounds()?;
        let endpoints =
            |v| crate::interval::extract_lin_bounds(&st.path_conds, v).unwrap_or((min, max));
        let (al, ah) = endpoints(a);
        let (bl, bh) = endpoints(b);
        for (x, y) in [(ah, bh), (al, bl), (ah, bl), (al, bh)] {
            if !(min..=max).contains(&x)
                || !(min..=max).contains(&y)
                || x.checked_mul(y).is_some_and(|p| (min..=max).contains(&p))
            {
                continue;
            }
            let goal = Formula::Or(vec![
                Formula::ne(a.clone(), LinExpr::constant(x)),
                Formula::ne(b.clone(), LinExpr::constant(y)),
            ]);
            if let Err(ProveErr::Counterexample(model)) = self.prove(&st.path_conds, &goal) {
                if let (crate::DiagCause::RealCounterexample, Some(witness)) =
                    self.classify_model(f, st, &goal, &model)
                {
                    return Some(source_model(f, st, witness, None, false, |_| false));
                }
            }
        }
        None
    }

    pub(crate) fn confirm_entry(
        &self,
        f: &FnDecl,
        st: &VerifyState,
        goal: &Formula,
        model: &Model,
    ) -> Option<Model> {
        let (crate::DiagCause::RealCounterexample, Some(confirmed)) =
            self.classify_model(f, st, goal, model)
        else {
            return None;
        };
        Some(
            f.params
                .iter()
                .map(|p| (p.name.clone(), confirmed.get(&p.name).copied().unwrap_or(0)))
                .collect(),
        )
    }

    fn capture_index_witness(
        &self,
        f: &FnDecl,
        binding: WitnessBinding<'_>,
        model: &Model,
    ) -> Option<Model> {
        let WitnessBinding::SequenceIndex(call, index, len, _) = binding else {
            return None;
        };
        let name = field_path(call.cx.args.first()?)?;
        let key = self.vector_capture(f, &name)?;
        if single_var(len)? != key {
            return None;
        }
        let n = *model.get(&key)?;
        let mut witness = crate::concrete::array_bounds(index.as_const()?, n.try_into().ok()?);
        let sources = crate::names::capture_names(self.program, &f.crate_name, &f.name);
        if let Some(source) = sources.get(&name) {
            witness.insert(format!("{source}.len"), n);
        }
        Some(witness)
    }

    fn classify_model(
        &self,
        f: &FnDecl,
        st: &VerifyState,
        goal: &Formula,
        model: &Model,
    ) -> (crate::DiagCause, Option<Model>) {
        let restricted = is_closure_body_name(&f.name)
            && f.params.iter().any(|p| {
                p.name.contains("$slice")
                    || p.name.starts_with("__capture_")
                        && !(crate::closures::lengths::scalar_capture(f, p)
                            && crate::closures::lengths::free_capture(
                                self.program,
                                f,
                                p,
                                &self.entry_facts,
                            ))
            });
        if is_static_instance_name(&f.name) && f.params.iter().any(|p| p.name.starts_with("__env_"))
        {
            return (crate::DiagCause::UnconfirmedCounterexample, None);
        }
        let terms = st.terms.borrow();
        let candidate = Candidate {
            terms: &terms,
            params: &f.params,
            model,
            facts: &st.path_conds,
            ranges: &st.ranges,
            guards: &st.witness_guards,
            goal,
        };
        if restricted {
            if !self.unmodeled_assumption
                && st.active_loop_invs.is_empty()
                && st.loop_entries.is_empty()
                && st.witness_guards.is_empty()
                && !f.params.iter().any(|p| p.name.contains("$slice"))
                && (self
                    .capture_facts(&fn_canonical_key(f), &self.aliases)
                    .is_some()
                    || f.params
                        .iter()
                        .any(|p| self.vector_capture(f, &p.name).is_some()))
            {
                if let WitnessClass::Real(confirmed) = self.replay_fixed_width(st, candidate) {
                    if self.reaches_capture(f, goal, &confirmed) {
                        return (crate::DiagCause::RealCounterexample, Some(confirmed));
                    }
                }
            }
            return (crate::DiagCause::UnconfirmedCounterexample, None);
        }
        if !self.unmodeled_assumption
            && !st.active_loop_invs.is_empty()
            && goal.vars().is_empty()
            && goal.eval(&Model::new()) == Some(false)
        {
            let mut initial = terms.clone();
            let mut guards = candidate.guards.to_vec();
            for frame in st.active_loop_invs.iter() {
                for (key, header) in frame.header.iter() {
                    if let Some(entry) = frame.entry.get(key).filter(|entry| *entry != header) {
                        let mut value = LinExpr::var(entry);
                        if let Some((_, at)) =
                            frame.return_step.as_ref().filter(|(name, _)| name == key)
                        {
                            guards.push(Formula::le(value, LinExpr::constant(*at)));
                            value = LinExpr::constant(*at);
                        }
                        initial.define(header, crate::confirm::Term::Linear(value));
                    }
                }
            }
            if let WitnessClass::Real(model) = self.replay_fixed_width(
                st,
                Candidate {
                    terms: &initial,
                    guards: &guards,
                    ..candidate
                },
            ) {
                return (crate::DiagCause::RealCounterexample, Some(model));
            }
        }
        let witness = if self.unmodeled_assumption {
            WitnessClass::Unconfirmed
        } else {
            self.replay_fixed_width(st, candidate)
        };
        match witness {
            WitnessClass::Loop(model) => {
                if st.active_loop_invs.is_empty() && !st.loop_entries.is_empty() {
                    let mut initial = terms.clone();
                    let mut facts = st.path_conds.clone();
                    for (header, entry) in st.loop_entries.iter() {
                        initial.define(header, crate::confirm::Term::Linear(LinExpr::var(entry)));
                        facts.push(Formula::eq(LinExpr::var(header), LinExpr::var(entry)));
                    }
                    if let Err(ProveErr::Counterexample(input)) = self.prove(&facts, goal) {
                        if let WitnessClass::Real(confirmed) = self.replay_fixed_width(
                            st,
                            Candidate {
                                terms: &initial,
                                facts: &facts,
                                model: &input,
                                ..candidate
                            },
                        ) {
                            return (crate::DiagCause::RealCounterexample, Some(confirmed));
                        }
                    }
                }
                if exact_range_witness(st, goal) {
                    (crate::DiagCause::RealCounterexample, Some(model))
                } else {
                    (crate::DiagCause::InsufficientInvariant, Some(model))
                }
            }
            WitnessClass::Real(model) | WitnessClass::Contract(model)
                if !st.active_loop_invs.is_empty() =>
            {
                if exact_range_witness(st, goal) {
                    (crate::DiagCause::RealCounterexample, Some(model))
                } else {
                    (crate::DiagCause::InsufficientInvariant, Some(model))
                }
            }
            WitnessClass::Unconfirmed if !st.active_loop_invs.is_empty() => {
                (crate::DiagCause::InsufficientInvariant, None)
            }
            WitnessClass::Real(model) => (crate::DiagCause::RealCounterexample, Some(model)),
            WitnessClass::Contract(model) => {
                (crate::DiagCause::ContractCounterexample, Some(model))
            }
            WitnessClass::Unconfirmed => (crate::DiagCause::UnconfirmedCounterexample, None),
        }
    }

    pub(crate) fn inconsistent_entry(&self, f: &FnDecl, st: &VerifyState) -> bool {
        if st.mul_terms.iter().any(|(a, b, product)| {
            a == b
                && crate::numeric::fixed_int(st, &LinExpr::var(product))
                    .is_some_and(|n| n < 0 || n.isqrt().pow(2) != n)
        }) {
            return true;
        }
        let goal = Formula::False;
        match self.prove(&st.path_conds, &goal) {
            Ok(()) => true,
            Err(ProveErr::Counterexample(model)) if self.options.z3_enabled() => {
                self.classify_model(f, st, &goal, &model).1.is_none()
                    && self
                        .fallback(&st.path_conds, &goal, UNCONFIRMED_REASON.into())
                        .is_ok()
            }
            _ => false,
        }
    }

    pub(crate) fn check_obligation(
        &mut self,
        f: &FnDecl,
        st: &mut VerifyState,
        goal: &Formula,
        obligation: Obligation<'_>,
    ) -> bool {
        self.check_with_fallback(f, st, goal, obligation, None, None)
    }

    pub(crate) fn check_executable(
        &mut self,
        site: crate::hir_view::CheckAt,
        f: &FnDecl,
        st: &mut VerifyState,
        goal: &Formula,
        obligation: Obligation<'_>,
    ) -> bool {
        self.check_with_fallback(f, st, goal, obligation, Some(site), None)
    }

    pub(crate) fn suggest_nonlinear_solver(&mut self, st: &VerifyState, goal: &Formula) {
        if self.options.z3_enabled()
            || self
                .diagnostics
                .last()
                .is_none_or(|d| d.classification() != "solver_incomplete")
            || !(self.nonlinear_goal(st, goal)
                || st
                    .path_conds
                    .cone(goal, &self.definitions)
                    .facts
                    .iter()
                    .any(|fact| self.nonlinear_goal(st, fact)))
        {
            return;
        }
        let diagnostic = self.diagnostics.last_mut().unwrap();
        let hint = diagnostic
            .fix_hint
            .get_or_insert_with(|| diagnostic.repair_hint.clone());
        hint.push_str("; retry with `--solver=z3` for nonlinear arithmetic");
    }

    pub(crate) fn check_with_fallback(
        &mut self,
        f: &FnDecl,
        target: &mut VerifyState,
        goal: &Formula,
        obligation: Obligation<'_>,
        site: Option<crate::hir_view::CheckAt>,
        binding: Option<WitnessBinding<'_>>,
    ) -> bool {
        let scoped = match (obligation.code, binding) {
            ("E_ASSERT_FAIL", Some(WitnessBinding::Predicate(e)))
            | ("E_POSTCOND_FAIL", Some(WitnessBinding::Postcondition(e, _))) => {
                if self
                    .check_float_obligation(f, target, goal, &obligation, e)
                    .is_some()
                {
                    return false;
                }
                let implication = matches!(&e.kind, ExprKind::BinOp(BinOp::Or, left, _)
                    if matches!(left.kind, ExprKind::UnOp(UnOp::Not, _)));
                self.nonlinear_scope(target, goal, implication)
            }
            _ => None,
        };
        let Obligation {
            code,
            msg,
            violated,
            span,
            hint,
        } = obligation;
        let st = scoped.as_ref().unwrap_or(target);
        let projection = binding;
        let binding = match binding {
            Some(WitnessBinding::Postcondition(ens, _)) => Some(WitnessBinding::Predicate(ens)),
            other => other,
        };
        let replay = |candidate: &Model| {
            matches!(
                self.classify_model(f, st, goal, candidate),
                (
                    crate::DiagCause::RealCounterexample | crate::DiagCause::ContractCounterexample,
                    Some(_)
                )
            )
        };
        let solve = |reason| self.external_proof(&st.path_conds, goal, reason, Some(&replay));
        let proof = if code.starts_with("E_LOOP_") && crate::loop_replay::force_unknown() {
            Err(ProveErr::Unknown(
                "forced loop solver budget exhaustion".into(),
            ))
        } else if !st.join_bounds.is_empty() && st.proved_by_join_bounds(goal)
            || code == "E_LOOP_INV_BREAK" && loop_fact_holds(st, goal)
        {
            Ok(())
        } else {
            match self.prove_at(&st.path_conds, goal, *span, code) {
                Err(ProveErr::Unknown(reason)) => solve(reason),
                other => other,
            }
        };
        if self.work.exhausted().is_some() {
            return false;
        }
        let outcome = match proof {
            Err(ProveErr::Counterexample(_)) if self.mentions_float_atom(&st.path_conds, goal) => {
                self.fallback(
                    &st.path_conds,
                    goal,
                    "counterexamples over floats cannot be confirmed by exact evaluation".into(),
                )
            }
            other => other,
        };
        let concrete = match (&outcome, &binding) {
            _ if is_closure_body_name(&f.name) => None,
            (
                Err(ProveErr::Counterexample(model)),
                Some(binding @ WitnessBinding::Predicate(expr)),
            ) if code == "E_ASSERT_FAIL"
                && !self.discovery.in_trial()
                && matches!(&expr.kind, ExprKind::BinOp(BinOp::Eq | BinOp::Ne, a, b)
                        if self.payload_enum_ctor(a).is_some() || self.payload_enum_ctor(b).is_some()) =>
            {
                crate::concrete::inputs(f, &self.entry_facts, model)
                    .into_iter()
                    .find_map(|candidate| {
                        crate::concrete::check_call(&self.view, f, span, binding, &candidate)?.ok()
                    })
            }
            (Err(_), Some(WitnessBinding::SequenceIndex(call, index, len, bound)))
                if st.active_loop_invs.is_empty()
                    && st.loop_entries.is_empty()
                    && st.witness_guards.is_empty() =>
            {
                let fixed = |v| crate::numeric::fixed_int(st, v);
                fixed(index).zip(fixed(len)).and_then(|(i, n)| {
                    let path = field_path(call.cx.args.first()?)?;
                    if n < 0 || (0..n).contains(&i) {
                        return None;
                    }
                    let mut witness = crate::concrete::array_bounds(i, usize::try_from(n).ok()?);
                    let key = field_path(bound)?;
                    let (_, suffix) = key.split_once('.')?;
                    witness.insert(format!("{path}.{suffix}"), n);
                    witness.insert(call.sig.params[1].name.clone(), i);
                    Some(witness)
                })
            }
            (Err(error), Some(WitnessBinding::Precondition(call, req)))
                if st.active_loop_invs.is_empty() =>
            {
                constant_violation(call, req, st).filter(|_| {
                    goal.vars().is_empty()
                        || !matches!(error, ProveErr::Counterexample(model)
                        if matches!(self.classify_model(f, st, goal, model),
                            (crate::DiagCause::RealCounterexample, Some(_))))
                })
            }
            (Err(error), binding)
                if !self.discovery.in_trial()
                    && (!st.loop_entries.is_empty()
                        || !st.active_loop_invs.is_empty()
                        || code == "E_POSTCOND_FAIL"
                            && !self.unmodeled_assumption
                            && matches!(f.ret_ty, Type::Enum(_)))
                    && (matches!(binding, Some(WitnessBinding::Predicate(_)))
                        || matches!(site, Some(crate::hir_view::CheckAt::Store))
                        || matches!(site, Some(crate::hir_view::CheckAt::Index))
                            && !exact_range_witness(st, goal)) =>
            {
                let empty = Model::new();
                let proposal = match error {
                    ProveErr::Counterexample(model) => model,
                    ProveErr::Unknown(_) => &empty,
                };
                let predicate = match binding {
                    Some(WitnessBinding::Predicate(e)) => Some(*e),
                    _ => None,
                };
                crate::concrete::replay(
                    f,
                    &self.entry_facts,
                    proposal,
                    span,
                    code,
                    predicate,
                    &|name| self.view.sig_named(&f.crate_name, name).is_none(),
                )
            }
            _ => None,
        };
        let outcome = if concrete.is_some()
            && code == "E_PRECOND_FAIL"
            && self.prove(&st.path_conds, &Formula::False).is_ok()
        {
            Ok(())
        } else if concrete.is_some() {
            Err(ProveErr::Counterexample(Model::new()))
        } else {
            outcome
        };
        match outcome {
            Ok(()) => {
                target.proven_obligations += 1;
                true
            }
            Err(ProveErr::Counterexample(raw_model)) => {
                let (mut cause, mut model) = if concrete.is_some() {
                    (crate::DiagCause::RealCounterexample, Some(Model::new()))
                } else {
                    self.classify_model(f, st, goal, &raw_model)
                };
                let mut concrete = concrete;
                if cause == crate::DiagCause::UnconfirmedCounterexample
                    && !self.unmodeled_assumption
                    && st.loop_entries.is_empty()
                    && st.active_loop_invs.is_empty()
                    && code == "E_POSTCOND_FAIL"
                    && !self.discovery.in_trial()
                    && !is_closure_body_name(&f.name)
                {
                    if let Some(WitnessBinding::Predicate(predicate)) = binding {
                        let expanded = self
                            .inline_tuple_match(f)
                            .or_else(|| self.inline_return_call(f));
                        concrete = crate::concrete::replay(
                            expanded.as_ref().unwrap_or(f),
                            &self.entry_facts,
                            &raw_model,
                            span,
                            code,
                            Some(predicate),
                            &|name| self.view.sig_named(&f.crate_name, name).is_none(),
                        );
                        if concrete.is_some() {
                            cause = crate::DiagCause::RealCounterexample;
                            model = Some(Model::new());
                        }
                    }
                }
                if code == "E_PRECOND_FAIL"
                    && model.is_none()
                    && matches!(binding, Some(WitnessBinding::Precondition(..)))
                    && !self.unmodeled_assumption
                    && st.active_loop_invs.is_empty()
                    && st.witness_guards.is_empty()
                    && st.loop_entries.is_empty()
                {
                    let mut entry = st.clone();
                    entry.path_conds = self.entry_facts.clone();
                    if let (crate::DiagCause::RealCounterexample, Some(real)) =
                        self.classify_model(f, &entry, goal, &raw_model)
                    {
                        cause = crate::DiagCause::RealCounterexample;
                        model = Some(real);
                    }
                }
                if model.is_none() && self.options.z3_enabled() {
                    match solve(UNCONFIRMED_REASON.into()) {
                        Ok(()) => {
                            target.proven_obligations += 1;
                            return true;
                        }
                        Err(ProveErr::Counterexample(witness)) => {
                            (cause, model) = self.classify_model(f, st, goal, &witness);
                        }
                        Err(ProveErr::Unknown(_)) => {}
                    }
                }
                if site.is_some_and(|at| self.defer_check(at, span)) {
                    return false;
                }
                let mut clean_ce = concrete.or_else(|| {
                    model.map(|m| {
                        let capture = binding.and_then(|b| self.capture_index_witness(f, b, &m));
                        let mut visible = source_model(
                            f,
                            st,
                            m,
                            projection,
                            cause == crate::DiagCause::InsufficientInvariant
                                || code == "E_TYPE_INV",
                            |p| {
                                code == "E_POSTCOND_FAIL"
                                    && self.copies_aggregate(p.ownership, &p.ty)
                            },
                        );
                        if let Some(witness) = capture {
                            visible.extend(witness);
                        }
                        visible
                    })
                });
                if code == "E_IFACE_LISKOV_ENS" {
                    let replay_result = |candidate: &Model| {
                        let result = crate::concrete::return_value(f, candidate)?;
                        let mut inputs = candidate.clone();
                        inputs.insert("ret".into(), result);
                        let (_, confirmed) = self.classify_model(f, st, goal, &inputs);
                        let checked = confirmed?;
                        (checked.get("ret") == Some(&result))
                            .then(|| source_model(f, st, checked, binding, false, |_| false))
                    };
                    let witness = clean_ce.as_ref().and_then(replay_result).or_else(|| {
                        let [Stmt {
                            kind: StmtKind::Return(expr),
                            ..
                        }] = f.body.as_slice()
                        else {
                            return None;
                        };
                        let path = field_path(expr)?;
                        let (root, _) = path.split_once('.')?;
                        if !f
                            .params
                            .iter()
                            .any(|p| p.name == root && p.ownership == Ownership::View)
                            || st.current_ssa(&path) != path
                        {
                            return None;
                        }
                        let mut facts = st.path_conds.clone();
                        facts.push(Formula::eq(LinExpr::var("ret"), LinExpr::var(path)));
                        let Err(ProveErr::Counterexample(candidate)) = self.prove(&facts, goal)
                        else {
                            return None;
                        };
                        replay_result(&candidate)
                    });
                    if let Some(witness) = witness {
                        cause = crate::DiagCause::RealCounterexample;
                        clean_ce = Some(witness);
                    } else if !matches!((cause, binding, &clean_ce),
                        (crate::DiagCause::ContractCounterexample, Some(WitnessBinding::Predicate(required)), Some(candidate))
                        if crate::concrete::violates_return_bound(f, required, candidate))
                    {
                        cause = crate::DiagCause::UnconfirmedCounterexample;
                        clean_ce = None;
                    }
                }
                let pure_predicate = match binding {
                    Some(WitnessBinding::Predicate(e)) if self.has_pure_call(f, e) => Some(e),
                    _ => None,
                };
                if code == "E_POSTCOND_FAIL" && cause == crate::DiagCause::RealCounterexample {
                    if let Some(predicate) = pure_predicate {
                        let expanded = self
                            .inline_tuple_match(f)
                            .or_else(|| self.inline_return_call(f));
                        clean_ce = self.replay_expression(f, predicate).and_then(|condition| {
                            crate::concrete::replay(
                                expanded.as_ref().unwrap_or(f),
                                &self.entry_facts,
                                &raw_model,
                                span,
                                code,
                                Some(&condition),
                                &|name| self.view.sig_named(&f.crate_name, name).is_none(),
                            )
                        });
                        if clean_ce.is_none() {
                            cause = crate::DiagCause::UnconfirmedCounterexample;
                        }
                    }
                }
                if matches!(code, "E_ASSERT_FAIL" | "E_PRECOND_FAIL")
                    && matches!(
                        cause,
                        crate::DiagCause::RealCounterexample
                            | crate::DiagCause::ContractCounterexample
                    )
                    && st.loop_entries.is_empty()
                    && st.active_loop_invs.is_empty()
                {
                    if let (Some(binding), Some(candidate)) = (&binding, &clean_ce) {
                        let checked =
                            crate::concrete::check_call(&self.view, f, span, binding, candidate)
                                .or_else(|| {
                                    let expanded = self.replay_expression(f, pure_predicate?)?;
                                    crate::concrete::check_call(
                                        &self.view,
                                        f,
                                        span,
                                        &WitnessBinding::Predicate(&expanded),
                                        candidate,
                                    )
                                });
                        match checked {
                            Some(Ok(witness)) => {
                                cause = crate::DiagCause::RealCounterexample;
                                clean_ce = Some(witness);
                            }
                            None if !crate::concrete::calls_closure(f)
                                && (pure_predicate.is_none()
                                    || cause == crate::DiagCause::ContractCounterexample) => {}
                            Some(Err(())) | None => {
                                cause = crate::DiagCause::UnconfirmedCounterexample;
                                clean_ce = None;
                            }
                        }
                    }
                }
                if let (Some(WitnessBinding::Predicate(predicate)), Some(values)) =
                    (binding, &mut clean_ce)
                {
                    self.layout_witness(f, predicate, values);
                }
                if let Some(values) = &mut clean_ce {
                    self.clean_witness(f, st, values);
                }
                let (message, hint) = match cause {
                    crate::DiagCause::InsufficientInvariant if clean_ce.is_none() => (
                        format!("unconfirmed: {msg} ({UNCONFIRMED_REASON})"),
                        hint.to_string(),
                    ),
                    crate::DiagCause::InsufficientInvariant if st.active_loop_invs.is_empty() => (
                        format!("{msg} (loop-exit model, reachability unconfirmed)"),
                        "strengthen the loop invariant to establish the required fact after the loop".to_string(),
                    ),
                    crate::DiagCause::InsufficientInvariant => (
                        format!("{msg} (loop-head model, reachability unconfirmed)"),
                        hint.to_string(),
                    ),
                    crate::DiagCause::UnconfirmedCounterexample => (
                        format!("unconfirmed: {} ({})", msg, UNCONFIRMED_REASON),
                        UNCONFIRMED_HINT.to_string(),
                    ),
                    crate::DiagCause::ContractCounterexample if code == "E_IFACE_LISKOV_ENS" => (
                        format!("the implementation contract permits this result: {msg}"),
                        hint.to_string(),
                    ),
                    crate::DiagCause::ContractCounterexample => (
                        format!("a callee contract permits this violation: {msg}"),
                        "check the callee's `ens` and the caller's assumptions before changing the implementation".to_string(),
                    ),
                    _ => (msg.to_string(), hint.to_string()),
                };
                let known = summarize_known_bounds(f, st);
                let missing = violated.clone();
                self.emit_diag_structured(Report {
                    code,
                    cause,
                    owner: Owner {
                        function: &f.name,
                        crate_hint: &f.crate_name,
                    },
                    span,
                    message,
                    violated_contract: violated,
                    counterexample: clean_ce,
                    known,
                    missing,
                    hint,
                });
                self.suggest_nonlinear_solver(st, goal);
                if matches!(
                    code,
                    "E_BOUNDS_UNPROVEN" | "E_INT_OVERFLOW" | "E_POSTCOND_FAIL"
                ) {
                    if let Some(edit) = self.replay_invariant(f, st, span) {
                        self.diagnostics.last_mut().unwrap().edits.push(edit);
                    }
                }
                false
            }
            Err(ProveErr::Unknown(_)) if site.is_some_and(|at| self.defer_check(at, span)) => false,
            Err(ProveErr::Unknown(reason)) => {
                if code == "E_POSTCOND_FAIL"
                    && self.nonlinear_goal(st, goal)
                    && self.diagnostics.iter().any(|d| {
                        d.code == "E_PROOF_UNKNOWN"
                            && d.span == *span
                            && d.violated_contract == violated
                    })
                {
                    return false;
                }
                let reason = if reason.contains("dead-branch limit") {
                    "this branch has too many facts to track. Split the function or add an explicit invariant".to_owned()
                } else {
                    reason
                };
                let cause = if reason.contains("budget") {
                    crate::DiagCause::SolverBudgetExceeded
                } else {
                    crate::DiagCause::UnsupportedTheory
                };
                let known = summarize_known_bounds(f, st);
                let missing = violated.clone();
                self.emit_diag_structured(Report {
                    code: if code == "E_RANGE_WRITE" {
                        code
                    } else {
                        "E_PROOF_UNKNOWN"
                    },
                    cause,
                    owner: Owner {
                        function: &f.name,
                        crate_hint: &f.crate_name,
                    },
                    span,
                    message: format!("{msg} ({reason})"),
                    violated_contract: violated,
                    counterexample: None,
                    known,
                    missing,
                    hint: "simplify constraint or split into smaller verified helper functions"
                        .to_string(),
                });
                self.suggest_nonlinear_solver(st, goal);
                if code != "E_RANGE_WRITE" && !self.options.z3_enabled() {
                    if let Some(hint) = self
                        .diagnostics
                        .last_mut()
                        .and_then(|d| d.fix_hint.as_mut())
                    {
                        if !hint.contains("--solver=z3") {
                            hint.push_str(". Retry with `--solver=z3`.");
                        }
                    }
                }
                false
            }
        }
    }

    pub(crate) fn expr_to_lin(
        &self,
        e: &Expr,
        st: &VerifyState,
        subst: &HashMap<String, LinExpr>,
    ) -> Option<LinExpr> {
        self.expr_to_lin_depth(e, st, subst, 0)
    }

    fn expr_to_lin_depth(
        &self,
        e: &Expr,
        st: &VerifyState,
        subst: &HashMap<String, LinExpr>,
        depth: usize,
    ) -> Option<LinExpr> {
        if depth > 32 {
            return None;
        }
        match &e.kind {
            ExprKind::MatchExpr { .. } => self.match_value(e, st, subst),
            ExprKind::SpecInt(BoundLit(n)) => Some(LinExpr::constant(*n)),
            ExprKind::Int(n) => Some(LinExpr::constant(*n as i128)),
            ExprKind::Bool(b) => Some(LinExpr::constant(if *b { 1 } else { 0 })),
            ExprKind::EnumVariant {
                enum_name, variant, ..
            } => {
                let tag = self.enums.get(enum_name)?.get(variant)?.discriminant;
                Some(LinExpr::constant(tag as i128))
            }
            ExprKind::FieldAccess(base, fld) => {
                if fld == "len" {
                    if let Some(Type::Array(_, len)) =
                        field_path(base).and_then(|path| self.resolve_ssa_key_type(st, &path))
                    {
                        return Some(LinExpr::constant(len as i128));
                    }
                }
                if let Some(key) = field_path(e) {
                    if self.is_float_expr(e, st, subst) {
                        return None;
                    }
                    if let Some(s) = subst.get(&key) {
                        return Some(s.clone());
                    }
                    if crate::shapes::hidden_by_truncation(subst, &key) {
                        return None;
                    }
                    if let Some((_, expanded)) =
                        self.resolve_model_path(st, st.var_types.get("ret"), &key, e.span)
                    {
                        if field_path(&expanded).as_ref() != Some(&key) {
                            return self.expr_to_lin_depth(&expanded, st, subst, depth + 1);
                        }
                    }
                    return (!subst.contains_key(ENTRY_ONLY))
                        .then(|| LinExpr::var(st.current_ssa(&key)));
                }
                self.record_field(e, st, subst).map(|(_, v)| v)
            }
            ExprKind::Cast(x, to) => {
                if !to.is_integer() {
                    return None;
                }
                if let Some(c) = self
                    .expr_to_lin_depth(x, st, subst, depth + 1)
                    .and_then(|l| l.as_const())
                {
                    let (lo, hi) = to.int_bounds()?;
                    return (c >= lo && c <= hi).then(|| LinExpr::constant(c));
                }
                let from = match &x.kind {
                    ExprKind::Var(_) | ExprKind::FieldAccess(..) => {
                        let key = field_path(x)?;
                        if subst.contains_key(&key) {
                            return None;
                        }
                        self.resolve_ssa_key_type(st, &key)?
                    }
                    ExprKind::Cast(_, t) => t.clone(),
                    ExprKind::Index(base, _) => {
                        match self.resolve_ssa_key_type(st, &field_path(base)?)? {
                            Type::Array(t, _) | Type::Slice(t) => *t,
                            _ => return None,
                        }
                    }
                    _ => return None,
                };
                if from.can_widen_to(to) {
                    self.expr_to_lin_depth(x, st, subst, depth + 1)
                } else {
                    None
                }
            }
            ExprKind::Call {
                callee,
                args,
                type_args,
            } if matches!(callee.as_str(), "mem.size_of" | "mem.align_of")
                && args.is_empty()
                && self.view.sig_named(&st.crate_name, callee).is_none() =>
            {
                let [ty] = type_args.as_slice() else {
                    return None;
                };
                crate::intrinsics::layout_value(self.layouts.as_ref()?, callee, ty)
                    .map(LinExpr::constant)
            }
            ExprKind::Call { callee, args, .. } => {
                if let ("min" | "max", [l, r]) = (callee.as_str(), args.as_slice()) {
                    if self.view.sig_named(&st.crate_name, callee).is_none() {
                        self.joined_integer_ty((l, r), st, subst)?;
                        let a = self.expr_to_lin_depth(l, st, subst, depth + 1)?;
                        let b = self.expr_to_lin_depth(r, st, subst, depth + 1)?;
                        let cmp = if callee == "min" {
                            Formula::le
                        } else {
                            Formula::ge
                        };
                        return Some(self.choose_value(cmp(a.clone(), b.clone()), a, b));
                    }
                }
                if word_hir::IntrinsicKind::from_name(callee) == word_hir::IntrinsicKind::Wrapping
                    && self.view.sig_named(&st.crate_name, callee).is_none()
                {
                    let [l, r] = args.as_slice() else { return None };
                    let ty = self.contract_integer_ty(e, st, subst)?;
                    let op = crate::numeric::wrapping_op(callee)?;
                    let a = self.expr_to_lin_depth(l, st, subst, depth + 1)?;
                    let b = self.expr_to_lin_depth(r, st, subst, depth + 1)?;
                    let value = self.wrapping_value(st, op, &ty, &a, &b);
                    if value.is_none() {
                        self.want(crate::nonlinear::Wanted {
                            wrapping: true,
                            op,
                            ty,
                            a,
                            b,
                        });
                    }
                    return value;
                }
                if callee == "old" {
                    if let [Expr {
                        kind: ExprKind::Index(base, index),
                        ..
                    }] = args.as_slice()
                    {
                        let entry = crate::content::entry_bindings(subst)?;
                        let at = self.expr_to_lin_depth(index, st, &entry, depth + 1)?;
                        self.proof_arithmetic(index, st, &entry)?;
                        return self.contract_read(base, at, st, &entry);
                    }
                }
                if let Some(value) = self.content_lin(e, st, subst) {
                    return Some(value);
                }
                if callee == "slice.len" && args.len() == 1 {
                    if let Some(path) = field_path(&args[0]) {
                        let key = format!("{}.len", path);
                        if let Some(s) = subst.get(&key) {
                            return Some(s.clone());
                        }
                        if crate::shapes::hidden_by_truncation(subst, &key) {
                            return None;
                        }
                        return (!subst.contains_key(ENTRY_ONLY))
                            .then(|| LinExpr::var(st.current_ssa(&key)));
                    }
                    if let ExprKind::Str(s) = &args[0].kind {
                        return Some(LinExpr::constant(s.len() as i128));
                    }
                } else if callee == "str.len" && args.len() == 1 {
                    if let ExprKind::Str(s) = &args[0].kind {
                        return Some(LinExpr::constant(s.len() as i128));
                    }
                } else if let Some(definition) = self.definition_of(st, subst, callee, args, 0) {
                    return self.expr_to_lin_depth(&definition, st, subst, depth + 1);
                }
                None
            }
            ExprKind::Index(base, index) => {
                let at = self.expr_to_lin_depth(index, st, subst, depth + 1)?;
                if let ExprKind::Var(name) = &base.kind {
                    if subst.is_empty() && at.as_const().is_some() {
                        if let Some(value) = self.read_element(st, name, &at) {
                            return Some(value);
                        }
                    }
                }
                self.contract_read(base, at, st, subst)
            }
            ExprKind::Var(name) => {
                if self.is_float_expr(e, st, subst) {
                    return None;
                }
                if let Some(s) = subst.get(name) {
                    Some(s.clone())
                } else if subst.contains_key(ENTRY_ONLY) {
                    None
                } else if st.var_types.contains_key(name) || st.ssa_map.contains_key(name) {
                    Some(LinExpr::var(st.current_ssa(name)))
                } else if let Some(cval) = self.const_value(&st.crate_name, name) {
                    match cval {
                        ConstVal::Int(v) => Some(LinExpr::constant(v)),
                        ConstVal::Bool(b) => Some(LinExpr::constant(if b { 1 } else { 0 })),
                        ConstVal::Float(_) => None,
                    }
                } else {
                    Some(LinExpr::var(st.current_ssa(name)))
                }
            }
            ExprKind::UnOp(UnOp::Neg, inner) => self
                .expr_to_lin_depth(inner, st, subst, depth + 1)?
                .checked_scale(-1),
            ExprKind::BinOp(BinOp::Add | BinOp::Sub, _, _) => {
                let mut cur = e;
                let mut steps = Vec::new();
                while let ExprKind::BinOp(op @ (BinOp::Add | BinOp::Sub), l, r) = &cur.kind {
                    steps.push((*op, r.as_ref()));
                    cur = l;
                }
                let mut acc = self.expr_to_lin_depth(cur, st, subst, depth + 1)?;
                for (op, r) in steps.into_iter().rev() {
                    let rv = self.expr_to_lin_depth(r, st, subst, depth + 1)?;
                    acc = if op == BinOp::Add {
                        acc.checked_add(&rv)?
                    } else {
                        acc.checked_sub(&rv)?
                    };
                }
                Some(acc)
            }
            ExprKind::BinOp(BinOp::Mul, l, r) => {
                let a = self.expr_to_lin_depth(l, st, subst, depth + 1)?;
                let b = self.expr_to_lin_depth(r, st, subst, depth + 1)?;
                if word_ir::layout::is_numeric_literal(l) {
                    b.checked_scale(a.as_const()?)
                } else if word_ir::layout::is_numeric_literal(r) {
                    a.checked_scale(b.as_const()?)
                } else {
                    self.contract_mul_lin((l, r), st, subst, (a, b))
                }
            }
            ExprKind::BinOp(
                op @ (BinOp::BitAnd
                | BinOp::BitOr
                | BinOp::BitXor
                | BinOp::Shl
                | BinOp::Shr
                | BinOp::Div
                | BinOp::Mod),
                l,
                r,
            ) => {
                let a = self.expr_to_lin_depth(l, st, subst, depth + 1)?;
                let b = self.expr_to_lin_depth(r, st, subst, depth + 1)?;
                self.contract_bit_lin(*op, (l, r), st, subst, (a, b))
            }
            _ => None,
        }
    }

    /// True when `e` is syntactically or by type a boolean expression.
    pub(crate) fn is_bool_expr(
        &self,
        e: &Expr,
        st: &VerifyState,
        subst: &HashMap<String, LinExpr>,
    ) -> bool {
        match &e.kind {
            ExprKind::Quantifier { .. }
            | ExprKind::Bool(_)
            | ExprKind::UnOp(UnOp::Not, _)
            | ExprKind::MatchExpr { .. } => true,
            ExprKind::BinOp(op, ..) => {
                matches!(
                    op,
                    BinOp::And
                        | BinOp::Or
                        | BinOp::Eq
                        | BinOp::Ne
                        | BinOp::Lt
                        | BinOp::Le
                        | BinOp::Gt
                        | BinOp::Ge
                )
            }
            ExprKind::Call { callee, .. }
                if matches!(callee.as_str(), "perm" | "same_value" | "same_key") =>
            {
                true
            }
            ExprKind::FieldAccess(..) if field_path(e).is_none() => self
                .record_field(e, st, subst)
                .is_some_and(|(t, _)| t == Type::Bool),
            ExprKind::FieldAccess(..)
                if field_path(e).is_some_and(|key| {
                    self.resolve_ssa_key_type(st, &key) == Some(Type::Bool)
                        || self
                            .resolve_model_path(st, st.var_types.get("ret"), &key, e.span)
                            .is_some_and(|(ty, _)| ty == Type::Bool)
                }) =>
            {
                true
            }
            ExprKind::Call { callee, .. }
                if self
                    .view
                    .sig_named(&st.crate_name, callee)
                    .is_some_and(|sig| {
                        crate::invariant::has_definition(&sig) && sig.ret_ty == Type::Bool
                    }) =>
            {
                true
            }
            ExprKind::Call { .. }
                if crate::content::is_membership(e) || self.boolean_content(e, st, subst) =>
            {
                true
            }
            ExprKind::Var(name)
                if !subst.contains_key(name) && !st.var_types.contains_key(name) =>
            {
                matches!(
                    self.const_value(&st.crate_name, name),
                    Some(ConstVal::Bool(_))
                ) || st.bool_ssas.contains(&st.current_ssa(name))
            }
            ExprKind::Var(name) if st.var_types.get(name) == Some(&Type::Bool) => true,
            ExprKind::Index(base, _) if matches!(field_path(base).and_then(|n| self.resolve_ssa_key_type(st, &n)), Some(Type::Slice(t) | Type::Array(t,_)) if *t==Type::Bool) => {
                true
            }
            ExprKind::Var(_)
            | ExprKind::FieldAccess(..)
            | ExprKind::Index(..)
            | ExprKind::Call { .. } => self
                .expr_to_lin(e, st, subst)
                .is_some_and(|l| single_var(&l).is_some_and(|v| st.bool_ssas.contains(v))),
            _ => false,
        }
    }

    /// (holds when `e` is true, holds when `e` is false).
    pub(crate) fn bool_meaning_of(
        &self,
        e: &Expr,
        st: &VerifyState,
        subst: &HashMap<String, LinExpr>,
    ) -> Option<(Formula, Formula)> {
        let negated = |f: Formula| (f.clone(), Formula::negation(f));
        if let Some((x, _)) = crate::invariant::nonzero_guard(e) {
            if self.contract_integer_ty(x, st, subst).is_some() {
                let v = self.expr_to_lin(x, st, subst)?;
                return Some((
                    Formula::ne(v.clone(), LinExpr::constant(0)),
                    Formula::eq(v, LinExpr::constant(0)),
                ));
            }
        }
        if let ExprKind::BinOp(op @ (BinOp::Eq | BinOp::Ne), l, r) = &e.kind {
            if let Some(pair) = self.spec_congruence(e, st, subst) {
                return Some(pair);
            }
            if let Some(result) = self.model_equality(*op, l, r, st, subst) {
                return result;
            }
            if let Some(result) = self.record_equality(*op, l, r, st, subst) {
                return result;
            }
            if let Some(result) = self.struct_comparison_meaning(*op, l, r, st, subst) {
                return result;
            }
        }
        match &e.kind {
            ExprKind::MatchExpr { .. } => self.payload_predicate(e, st, subst),
            ExprKind::Call { callee, .. }
                if self
                    .view
                    .sig_named(&st.crate_name, callee)
                    .is_some_and(|sig| {
                        crate::invariant::has_definition(&sig) && sig.ret_ty == Type::Bool
                    }) =>
            {
                self.spec_call_bool(e, st, subst)
            }
            ExprKind::Call { callee, args, .. } if callee == "same_key" => {
                let [a, b] = args.as_slice() else { return None };
                self.same_key(a, b, st, subst).map(negated)
            }
            ExprKind::Call { callee, args, .. } if callee == "same_value" => {
                let [a, b] = args.as_slice() else { return None };
                self.same_value(a, b, st, subst).map(negated)
            }
            ExprKind::Call { callee, args, .. } if callee == "perm" => {
                let [a, b] = args.as_slice() else { return None };
                self.permutation_formula(a, b, st, subst).map(negated)
            }
            ExprKind::Call { .. }
                if crate::content::is_membership(e) || self.boolean_content(e, st, subst) =>
            {
                self.content_lin(e, st, subst)
                    .map(|value| negated(Formula::eq(value, LinExpr::constant(1))))
            }
            ExprKind::Quantifier { .. } => self.quantified(e, st, subst).map(negated),
            ExprKind::Bool(true) => Some((Formula::True, Formula::False)),
            ExprKind::Bool(false) => Some((Formula::False, Formula::True)),
            ExprKind::Var(_)
            | ExprKind::FieldAccess(..)
            | ExprKind::Index(..)
            | ExprKind::Call { .. } => {
                if !self.is_bool_expr(e, st, subst) {
                    return None;
                }
                self.expr_to_lin(e, st, subst).map(|l| st.bool_meaning(&l))
            }
            ExprKind::UnOp(UnOp::Not, inner) => {
                let (yes, no) = self.bool_meaning_of(inner, st, subst)?;
                Some((no, yes))
            }
            ExprKind::BinOp(BinOp::And | BinOp::Or, _, _) => {
                let mut cur = e;
                let mut steps = Vec::new();
                while let ExprKind::BinOp(op @ (BinOp::And | BinOp::Or), l, r) = &cur.kind {
                    if !steps.is_empty() && crate::invariant::nonzero_guard(cur).is_some() {
                        break;
                    }
                    steps.push((*op, r.as_ref()));
                    cur = l;
                }
                let (mut yes, mut no) = self.bool_meaning_of(cur, st, subst)?;
                for (op, r) in steps.into_iter().rev() {
                    let mut guarded = st.clone();
                    guarded.path_conds.push(if op == BinOp::And {
                        yes.clone()
                    } else {
                        no.clone()
                    });
                    let (ry, rn) = self.bool_meaning_of(r, &guarded, subst)?;
                    if crate::prove::same_formula(&ry, &yes) && crate::prove::same_formula(&rn, &no)
                    {
                        continue;
                    }
                    if op == BinOp::And {
                        yes = Formula::And(vec![yes, ry]);
                        no = Formula::Or(vec![no, rn]);
                    } else {
                        yes = Formula::Or(vec![yes, ry]);
                        no = Formula::And(vec![no, rn]);
                    }
                }
                Some((yes, no))
            }
            ExprKind::BinOp(op, l, r)
                if self.enum_comparison_meaning(*op, l, r, st, subst).is_some() =>
            {
                self.enum_comparison_meaning(*op, l, r, st, subst).flatten()
            }
            ExprKind::BinOp(op, l, r)
                if self.float_operand(l, st, subst) || self.float_operand(r, st, subst) =>
            {
                self.float_atom(*op, l, r, st, subst).map(negated)
            }
            ExprKind::BinOp(op @ (BinOp::Eq | BinOp::Ne), l, r)
                if self.is_bool_expr(l, st, subst) || self.is_bool_expr(r, st, subst) =>
            {
                let mut cur = e;
                let mut steps = Vec::new();
                while let ExprKind::BinOp(cop @ (BinOp::Eq | BinOp::Ne), nl, nr) = &cur.kind {
                    if !(self.is_bool_expr(nl, st, subst) || self.is_bool_expr(nr, st, subst)) {
                        break;
                    }
                    steps.push((*cop, nr.as_ref()));
                    cur = nl.as_ref();
                }
                let mut acc = self.bool_meaning_of(cur, st, subst)?;
                for (cop, nr) in steps.into_iter().rev() {
                    let b = self.bool_meaning_of(nr, st, subst)?;
                    if formula_size(&acc.0) + formula_size(&b.0) > 64 {
                        return None;
                    }
                    acc = bool_equality(cop, acc, b);
                }
                let _ = (op, l, r);
                Some(acc)
            }
            ExprKind::BinOp(op, l, r) => {
                let a = self.comparison_operand(*op, l, st, subst)?;
                let b = self.comparison_operand(*op, r, st, subst)?;
                comparison(*op, a, b).map(negated)
            }
            _ => None,
        }
    }

    pub(crate) fn expr_to_formula(
        &self,
        e: &Expr,
        st: &VerifyState,
        subst: &HashMap<String, LinExpr>,
    ) -> Option<Formula> {
        self.bool_meaning_of(e, st, subst).map(|(yes, _)| yes)
    }

    pub(crate) fn extract_then_conjuncts(&self, e: &Expr, st: &VerifyState, out: &mut Facts) {
        let mut stack = vec![e];
        while let Some(cur) = stack.pop() {
            if let ExprKind::BinOp(BinOp::And, l, r) = &cur.kind {
                stack.push(r);
                stack.push(l);
            } else if let Some(f) = self.expr_to_formula(cur, st, &HashMap::new()) {
                out.push(f);
            }
        }
    }

    pub(crate) fn collect_assigned_vars_deep(
        &self,
        f: &FnDecl,
        stmts: &[Stmt],
        parent: Option<&word_own::HirPath>,
        out: &mut BTreeSet<String>,
    ) {
        for (i, s) in stmts.iter().enumerate() {
            self.collect_stmt_mutations(f, s, parent.map(|p| p.child(i)).as_ref(), out);
        }
    }

    pub(crate) fn collect_stmt_mutations(
        &self,
        f: &FnDecl,
        s: &Stmt,
        path: Option<&word_own::HirPath>,
        out: &mut BTreeSet<String>,
    ) {
        let node = path.and_then(|p| self.facts.root_expr(p));
        let branch = |i| path.map(|p| p.child(i));
        let source = match &s.kind {
            StmtKind::Let {
                ownership: Ownership::Inout,
                value,
                ..
            } => Some(value),
            StmtKind::Match { scrutinee, arms }
            | StmtKind::LetMatch {
                scrutinee, arms, ..
            } if arms.iter().any(|a| a.inout) => Some(scrutinee),
            _ => None,
        };
        if let Some(source) = source {
            if let Some(root) = crate::summary::place_root_var(source) {
                out.insert(written_marker(root));
                out.insert(field_path(source).unwrap_or_else(|| root.into()));
            }
        }
        match &s.kind {
            StmtKind::Let { value, .. } => {
                self.collect_expr_mutated_structs(f, value, node, out);
            }
            StmtKind::LetMatch {
                scrutinee, arms, ..
            } => {
                self.collect_expr_mutated_structs(f, scrutinee, node, out);
                for (i, a) in arms.iter().enumerate() {
                    self.collect_assigned_vars_deep(f, &a.body, branch(i).as_ref(), out);
                }
            }
            StmtKind::GhostLet {
                update: true, name, ..
            } => {
                out.insert(name.clone());
            }
            StmtKind::Assign { name, value } => {
                out.insert(name.clone());
                self.collect_expr_mutated_structs(f, value, node, out);
            }
            StmtKind::FieldAssign {
                target,
                fields,
                value,
            } => {
                let key = if fields.is_empty() {
                    target.clone()
                } else {
                    format!("{}.{}", target, fields.join("."))
                };
                out.insert(key);
                self.collect_expr_mutated_structs(f, value, node, out);
            }
            StmtKind::PlaceAssign { target, value } => {
                if let Some(root) = crate::summary::place_root_var(target) {
                    out.insert(written_marker(root));
                    out.insert(root.to_owned());
                }
                let typed = match path.and_then(|p| self.facts.stmt(p)) {
                    Some(word_hir::HirStmtKind::PlaceAssign { target, .. }) => Some(target),
                    _ => None,
                };
                self.collect_expr_mutated_structs(f, target, typed, out);
                self.collect_expr_mutated_structs(f, value, node, out);
            }
            StmtKind::IndexAssign {
                array,
                index,
                value,
                ..
            } => {
                out.insert(written_marker(array));
                let typed_index = match path.and_then(|p| self.facts.stmt(p)) {
                    Some(word_hir::HirStmtKind::ElemStore { index, .. }) => Some(index),
                    _ => None,
                };
                self.collect_expr_mutated_structs(f, index, typed_index, out);
                self.collect_expr_mutated_structs(f, value, node, out);
            }
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                self.collect_expr_mutated_structs(f, cond, node, out);
                self.collect_assigned_vars_deep(f, then_body, branch(0).as_ref(), out);
                self.collect_assigned_vars_deep(f, else_body, branch(1).as_ref(), out);
            }
            StmtKind::Match { scrutinee, arms } => {
                self.collect_expr_mutated_structs(f, scrutinee, node, out);
                for (i, a) in arms.iter().enumerate() {
                    self.collect_assigned_vars_deep(f, &a.body, branch(i).as_ref(), out);
                }
            }
            StmtKind::While {
                test_prefix,
                cond,
                body,
                ..
            } => {
                self.collect_assigned_vars_deep(f, test_prefix, branch(0).as_ref(), out);
                self.collect_expr_mutated_structs(f, cond, node, out);
                self.collect_assigned_vars_deep(f, body, branch(1).as_ref(), out);
            }
            StmtKind::Return(e) | StmtKind::Expr(e) => {
                self.collect_expr_mutated_structs(f, e, node, out);
            }
            _ => {}
        }
    }

    pub(crate) fn collect_expr_mutated_structs(
        &self,
        f: &FnDecl,
        e: &Expr,
        node: Option<&word_hir::HirExpr>,
        out: &mut BTreeSet<String>,
    ) {
        let child = |i| crate::hir_view::child(node, i);
        match &e.kind {
            ExprKind::Try(x) => self.collect_expr_mutated_structs(f, x, child(0), out),
            ExprKind::IfExpr {
                cond,
                then_body,
                else_body,
            } => {
                self.collect_expr_mutated_structs(f, cond, child(0), out);
                self.collect_assigned_vars_deep(f, then_body, None, out);
                self.collect_assigned_vars_deep(f, else_body, None, out);
            }
            ExprKind::MatchExpr { scrutinee, arms } => {
                self.collect_expr_mutated_structs(f, scrutinee, child(0), out);
                for arm in arms {
                    self.collect_assigned_vars_deep(f, &arm.body, None, out);
                }
            }
            ExprKind::MethodCall { receiver, args, .. } => {
                for (at, arg) in std::iter::once(receiver.as_ref()).chain(args).enumerate() {
                    self.collect_expr_mutated_structs(f, arg, child(at), out);
                    if let Some(key) = field_path(arg) {
                        out.insert(key);
                    }
                }
            }
            ExprKind::BinOp(_, l, r) => {
                self.collect_expr_mutated_structs(f, l, child(0), out);
                self.collect_expr_mutated_structs(f, r, child(1), out);
            }
            ExprKind::UnOp(_, x)
            | ExprKind::Cast(x, _)
            | ExprKind::FieldAccess(x, _)
            | ExprKind::ArrayRepeat(x, _)
            | ExprKind::ArrayRepeatConst(x, _) => {
                self.collect_expr_mutated_structs(f, x, child(0), out);
            }
            ExprKind::Index(a, i) => {
                self.collect_expr_mutated_structs(f, a, child(0), out);
                self.collect_expr_mutated_structs(f, i, child(1), out);
            }
            ExprKind::ArrayLit(es) => {
                for (at, el) in es.iter().enumerate() {
                    self.collect_expr_mutated_structs(f, el, child(at), out);
                }
            }
            ExprKind::StructLit { fields, .. } => {
                for (at, (_, fe)) in fields.iter().enumerate() {
                    self.collect_expr_mutated_structs(f, fe, child(at), out);
                }
            }
            ExprKind::Call {
                args, type_args, ..
            } => {
                for (at, a) in args.iter().enumerate() {
                    self.collect_expr_mutated_structs(f, a, child(at), out);
                }
                if matches!(&e.kind, ExprKind::Call { callee, .. } if writes_output_slice(callee)) {
                    out.insert(written_marker("$memory"));
                    if let Some(root) = args.last().and_then(crate::summary::buffer_root) {
                        out.insert(written_marker(root));
                    }
                }
                if matches!(&e.kind, ExprKind::Call { callee, .. } if matches!(callee.as_str(), "slice.store_u8" | "slice.store_i64" | "slice.set" | "mem.put"))
                {
                    out.insert(written_marker("$memory"));
                }
                let sig = self.signature_at(f, e, node);
                if let (Some(sig), ExprKind::Call { callee, .. }) = (&sig, &e.kind) {
                    self.mark_written_arrays(&self.callee_of(f, node, callee), sig, args, out);
                }
                if let Some(sig) = sig {
                    let tp_map: HashMap<String, Type> = sig
                        .type_params
                        .iter()
                        .cloned()
                        .zip(type_args.iter().cloned())
                        .collect();
                    out.extend(
                        self.reassigned_enum_params(&sig, type_args)
                            .into_iter()
                            .filter_map(|i| args.get(i).and_then(field_path)),
                    );
                    for (param, arg) in sig.params.iter().zip(args.iter()) {
                        let eff_ty = if tp_map.is_empty() {
                            param.ty.clone()
                        } else {
                            subst_bridge_ty(&param.ty, &tp_map)
                        };
                        if param.ownership == Ownership::Inout {
                            if !sig.is_extern_c
                                && matches!(eff_ty, Type::Slice(_))
                                && matches!(arg.kind, ExprKind::Var(_))
                            {
                                continue;
                            }
                            if let Some(arg_path) = field_path(arg) {
                                out.insert(arg_path);
                            }
                        }
                        if param.ownership == Ownership::View
                            || self.copies_aggregate(param.ownership, &eff_ty)
                        {
                            continue;
                        }
                        match &eff_ty {
                            Type::Struct(sname) => {
                                if let Some(arg_path) = field_path(arg) {
                                    self.collect_struct_field_keys_generic(
                                        &arg_path,
                                        sname,
                                        &[],
                                        out,
                                        0,
                                    );
                                }
                            }
                            Type::Generic {
                                name: sname,
                                args: targs,
                            } => {
                                if let Some(arg_path) = field_path(arg) {
                                    self.collect_struct_field_keys_generic(
                                        &arg_path, sname, targs, out, 0,
                                    );
                                }
                            }
                            Type::TypeParam(_) => {
                                if let Some(arg_path) = field_path(arg) {
                                    out.insert(arg_path);
                                }
                            }
                            _ => {}
                        }
                    }
                }
            }
            ExprKind::EnumVariant {
                payload: Some(p), ..
            } => {
                self.collect_expr_mutated_structs(f, p, child(0), out);
            }
            _ => {}
        }
    }

    /// Pre-scans a `while` loop body before single-pass verification to propagate:
    /// 1. 2nd-iteration `view`/`.rodata` slice/struct/enum taint into outer variables (`body_st`),
    /// 2. loop-local freed buffer slices that escape into outer variables/fields (`body_st.freed_slices`).
    pub(crate) fn prescan_while_body_taint(
        &self,
        f: &FnDecl,
        blocks: [&[Stmt]; 2],
        outer_st: &VerifyState,
        freed_in_loop: &BTreeSet<String>,
        body_st: &mut VerifyState,
    ) {
        // Pass 1: RO / `view` taint fixed-point over `body`
        let mut ro_vars: BTreeSet<String> = BTreeSet::new();
        let mut ro_struct_fields: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        for (k, own) in &outer_st.var_ownership {
            if *own == Ownership::View {
                ro_vars.insert(k.clone());
            }
        }
        for v in &outer_st.ro_enum_vars {
            ro_vars.insert(v.clone());
        }
        for vf in &outer_st.view_fields {
            if let Some((root, rel)) = vf.split_once('.') {
                ro_struct_fields
                    .entry(root.to_string())
                    .or_default()
                    .insert(rel.to_string());
            }
        }
        let ctx = RoSummaryCtx {
            caller_crate: &f.crate_name,
            structs: &self.structs,
            enums: &self.enums,
            var_types: &outer_st.var_types,
            defs: &self.view.program.defs,
            hir_summaries: &self.view.program.summaries,
            fn_returns_ro_slice: &self.fn_returns_ro_slice,
            fn_returns_ro_struct_fields: &self.fn_returns_ro_struct_fields,
            fn_returns_ro_enum: &self.fn_returns_ro_enum,
        };
        let mut dummy_s = false;
        let mut dummy_f = BTreeSet::new();
        let mut dummy_e = false;
        loop {
            let prev_v = ro_vars.len();
            let prev_sf: usize = ro_struct_fields.values().map(|s| s.len()).sum();
            for body in blocks {
                ctx.scan_stmts(
                    body,
                    &Type::Unit,
                    &mut ro_vars,
                    &mut ro_struct_fields,
                    &mut dummy_s,
                    &mut dummy_f,
                    &mut dummy_e,
                );
            }
            let cur_sf: usize = ro_struct_fields.values().map(|s| s.len()).sum();
            if ro_vars.len() == prev_v && cur_sf == prev_sf {
                break;
            }
        }
        for v in &ro_vars {
            if let Some(vty) = outer_st.var_types.get(v) {
                match vty {
                    Type::Slice(_) | Type::Struct(_) => {
                        body_st.var_ownership.insert(v.clone(), Ownership::View);
                        body_st.propagate_alias_taint(v, true, false, &BTreeSet::new(), false);
                    }
                    Type::Enum(_)
                    | Type::Array(_, _)
                    | Type::NamedArray(_, _)
                    | Type::Generic { .. }
                    | Type::TypeParam(_) => {
                        body_st.ro_enum_vars.insert(v.clone());
                        body_st.propagate_alias_taint(v, true, false, &BTreeSet::new(), false);
                    }
                    _ => {}
                }
            }
        }
        for (root, rels) in &ro_struct_fields {
            if outer_st.var_types.contains_key(root) {
                for rel in rels {
                    let full = format!("{}.{}", root, rel);
                    body_st.view_fields.insert(full.clone());
                    body_st.propagate_alias_taint(&full, true, false, &BTreeSet::new(), false);
                }
            }
        }

        // Pass 2: Loop-local UAF escape (slice derived from any `freed_in_loop` buffer escaping to an outer var/field)
        if !freed_in_loop.is_empty() {
            let mut origins: BTreeMap<String, BTreeSet<String>> =
                outer_st.slice_buf_origin.clone().into_inner();
            let mut tainted: BTreeSet<String> = outer_st.freed_slices.clone().into_inner();
            for (k, origs) in &origins {
                if origs.iter().any(|b| freed_in_loop.contains(b)) {
                    tainted.insert(k.clone());
                }
            }
            loop {
                let prev_t = tainted.len();
                let prev_o: usize = origins.values().map(|s| s.len()).sum();
                for body in blocks {
                    scan_stmts_loop_uaf_escape(body, freed_in_loop, &mut origins, &mut tainted);
                }
                let cur_o: usize = origins.values().map(|s| s.len()).sum();
                if tainted.len() == prev_t && cur_o == prev_o {
                    break;
                }
            }
            for tk in &tainted {
                let root = tk.split('.').next().unwrap_or(tk);
                if outer_st.var_types.contains_key(root) {
                    body_st.freed_slices.insert(tk.clone());
                    body_st.propagate_alias_taint(tk, false, false, &BTreeSet::new(), true);
                }
            }
        }

        // Pass 3: Loop-carried stack-slice taint for all outer variables and fields
        let mut stack_vars: BTreeSet<String> = BTreeSet::new();
        let mut stack_fields: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        for sk in &outer_st.stack_slices {
            if let Some((root, rel)) = sk.split_once('.') {
                stack_fields
                    .entry(root.to_string())
                    .or_default()
                    .insert(rel.to_string());
            } else {
                stack_vars.insert(sk.clone());
            }
        }
        loop {
            let prev_v = stack_vars.len();
            let prev_f: usize = stack_fields.values().map(|s| s.len()).sum();
            for body in blocks {
                scan_stmts_loop_stack_taint(body, &mut stack_vars, &mut stack_fields);
            }
            let cur_f: usize = stack_fields.values().map(|s| s.len()).sum();
            if stack_vars.len() == prev_v && cur_f == prev_f {
                break;
            }
        }
        for v in &stack_vars {
            if outer_st.var_types.contains_key(v) {
                body_st.stack_slices.insert(v.clone());
                body_st.propagate_alias_taint(v, false, true, &BTreeSet::new(), false);
            }
        }
        for (root, rels) in &stack_fields {
            if outer_st.var_types.contains_key(root) {
                for rel in rels {
                    let full = format!("{}.{}", root, rel);
                    body_st.stack_slices.insert(full.clone());
                    body_st.propagate_alias_taint(&full, false, true, &BTreeSet::new(), false);
                }
            }
        }
    }

    pub(crate) fn collect_freed_bufs_deep(
        &self,
        f: &FnDecl,
        stmts: &[Stmt],
        out: &mut BTreeSet<String>,
        resized: &mut BTreeSet<String>,
    ) {
        for s in stmts {
            match &s.kind {
                StmtKind::Let { value, .. } => {
                    self.collect_expr_freed_bufs(f, value, out);
                }
                StmtKind::LetMatch {
                    scrutinee, arms, ..
                } => {
                    self.collect_expr_freed_bufs(f, scrutinee, out);
                    for a in arms {
                        self.collect_freed_bufs_deep(f, &a.body, out, resized);
                    }
                }
                StmtKind::Assign { name, value } => {
                    self.collect_result_frees(f, value, out, Some((name, resized)));
                }
                StmtKind::FieldAssign { value, .. } => {
                    self.collect_expr_freed_bufs(f, value, out);
                }
                StmtKind::PlaceAssign {
                    target: index,
                    value,
                }
                | StmtKind::IndexAssign { index, value, .. } => {
                    self.collect_expr_freed_bufs(f, index, out);
                    self.collect_expr_freed_bufs(f, value, out);
                }
                StmtKind::If {
                    cond,
                    then_body,
                    else_body,
                } => {
                    self.collect_expr_freed_bufs(f, cond, out);
                    self.collect_freed_bufs_deep(f, then_body, out, resized);
                    self.collect_freed_bufs_deep(f, else_body, out, resized);
                }
                StmtKind::Match { scrutinee, arms } => {
                    self.collect_expr_freed_bufs(f, scrutinee, out);
                    for a in arms {
                        self.collect_freed_bufs_deep(f, &a.body, out, resized);
                    }
                }
                StmtKind::While {
                    test_prefix,
                    cond,
                    body,
                    ..
                } => {
                    self.collect_freed_bufs_deep(f, test_prefix, out, resized);
                    self.collect_expr_freed_bufs(f, cond, out);
                    self.collect_freed_bufs_deep(f, body, out, resized);
                }
                StmtKind::Return(e) | StmtKind::Expr(e) => {
                    self.collect_expr_freed_bufs(f, e, out);
                }
                _ => {}
            }
        }
    }

    pub(crate) fn collect_expr_freed_bufs(&self, f: &FnDecl, e: &Expr, out: &mut BTreeSet<String>) {
        self.collect_result_frees(f, e, out, None);
    }

    fn collect_result_frees(
        &self,
        f: &FnDecl,
        e: &Expr,
        out: &mut BTreeSet<String>,
        mut assignment: Option<(&str, &mut BTreeSet<String>)>,
    ) {
        match &e.kind {
            ExprKind::Try(x) => self.collect_expr_freed_bufs(f, x, out),
            ExprKind::IfExpr {
                cond,
                then_body,
                else_body,
            } => {
                self.collect_expr_freed_bufs(f, cond, out);
                self.collect_freed_bufs_deep(f, then_body, out, &mut BTreeSet::new());
                self.collect_freed_bufs_deep(f, else_body, out, &mut BTreeSet::new());
            }
            ExprKind::MatchExpr { scrutinee, arms } => {
                self.collect_expr_freed_bufs(f, scrutinee, out);
                for arm in arms {
                    self.collect_freed_bufs_deep(f, &arm.body, out, &mut BTreeSet::new());
                }
            }
            ExprKind::MethodCall { receiver, args, .. } => {
                for arg in std::iter::once(receiver.as_ref()).chain(args) {
                    self.collect_expr_freed_bufs(f, arg, out);
                    if let Some(key) = field_path(arg) {
                        out.insert(key);
                    }
                }
            }
            ExprKind::BinOp(_, l, r) => {
                self.collect_expr_freed_bufs(f, l, out);
                self.collect_expr_freed_bufs(f, r, out);
            }
            ExprKind::UnOp(_, x)
            | ExprKind::Cast(x, _)
            | ExprKind::FieldAccess(x, _)
            | ExprKind::ArrayRepeat(x, _)
            | ExprKind::ArrayRepeatConst(x, _) => {
                self.collect_expr_freed_bufs(f, x, out);
            }
            ExprKind::Index(a, i) => {
                self.collect_expr_freed_bufs(f, a, out);
                self.collect_expr_freed_bufs(f, i, out);
            }
            ExprKind::ArrayLit(es) => {
                for el in es {
                    self.collect_expr_freed_bufs(f, el, out);
                }
            }
            ExprKind::StructLit { fields, .. } => {
                for (_, fe) in fields {
                    self.collect_expr_freed_bufs(f, fe, out);
                }
            }
            ExprKind::Call { callee, args, .. } => {
                for a in args {
                    self.collect_expr_freed_bufs(f, a, out);
                }
                let mut release = |name: &String, replaced: bool| {
                    if let Some((target, resized)) = &mut assignment {
                        if replaced && *target == name {
                            resized.insert(name.clone());
                            return;
                        }
                    }
                    out.insert(name.clone());
                };
                if matches!(callee.as_str(), "mem.free" | "mem.realloc") {
                    if let Some(Expr {
                        kind: ExprKind::Var(bname),
                        ..
                    }) = args.first()
                    {
                        release(bname, callee == "mem.realloc");
                    }
                } else if let Some(sig) = self.resolve_call_sig(f, e) {
                    let ckey = fn_canonical_key(&sig);
                    if let Some(freed_idxs) = self.fn_frees_params.get(&ckey) {
                        let replaces = self.fn_replaces_params.get(&ckey);
                        for &idx in freed_idxs {
                            if replaces.is_some_and(|r| r.contains(&idx)) {
                                continue;
                            }
                            if let Some(Expr {
                                kind: ExprKind::Var(bname),
                                ..
                            }) = args.get(idx)
                            {
                                release(bname, self.returns_owned_param_type(&sig, idx));
                            }
                        }
                    }
                }
            }
            ExprKind::EnumVariant {
                payload: Some(p), ..
            } => {
                self.collect_expr_freed_bufs(f, p, out);
            }
            _ => {}
        }
    }
}

fn subst_bridge_ty(ty: &Type, map: &HashMap<String, Type>) -> Type {
    match ty {
        Type::TypeParam(p) => map.get(p).cloned().unwrap_or_else(|| ty.clone()),
        Type::Slice(e) => Type::Slice(Box::new(subst_bridge_ty(e, map))),
        Type::Array(e, n) => Type::Array(Box::new(subst_bridge_ty(e, map)), *n),
        Type::NamedArray(e, n) => Type::NamedArray(Box::new(subst_bridge_ty(e, map)), n.clone()),
        Type::Generic { name, args } => Type::Generic {
            name: name.clone(),
            args: args.iter().map(|a| subst_bridge_ty(a, map)).collect(),
        },
        other => other.clone(),
    }
}
