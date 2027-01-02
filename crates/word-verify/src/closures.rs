mod contracts;
mod flow;
pub(crate) mod lengths;
mod proof;
mod updates;
pub(crate) use proof::parameter_signature;

use std::collections::{BTreeMap, BTreeSet, HashMap};
use word_ast::*;
use word_cap::{callable_bound, fn_canonical_key, intrinsic_required_effects};
use word_hir::{canonical_key, CaptureMode, ClosurePlan};
use word_own::{Environment, Loan, TypeTable};

use flow::{Flow, Local};

type Effects = BTreeSet<String>;
type Parameter = (String, usize);

fn visible_effects(
    policy: &word_cap::CrateCapPolicy,
    caller: &str,
    effects: &word_cap::FnEffects,
) -> Effects {
    effects
        .keys()
        .filter(|source| !policy.hides(caller, &source.origin, &source.effect))
        .map(|source| source.effect.clone())
        .collect()
}

fn error(span: Span, message: &str) -> String {
    format!(
        "line {}:{}: {message} [file_id={}]",
        span.line, span.col, span.file_id
    )
}

fn escape(span: Span) -> String {
    error(span, "E_CLOSURE_ESCAPE: a closure must be called locally or passed to a static callable parameter")
}

#[derive(Clone)]
struct Callback {
    sig: CallableBound,
    env: Environment,
    effects: Effects,
    planned_effects: Vec<String>,
    parameter: Option<Parameter>,
}

#[derive(Default)]
struct Obligations {
    linear: Vec<(Parameter, Span)>,
    forwarded: BTreeMap<Parameter, Vec<Parameter>>,
    unused: BTreeSet<Parameter>,
}

impl Obligations {
    fn check(self) -> Result<(), String> {
        for (root, span) in self.linear {
            let mut pending = vec![&root];
            let mut seen = BTreeSet::new();
            while let Some(p) = pending.pop() {
                if !seen.insert(p) {
                    continue;
                }
                if self.unused.contains(p) {
                    return Err(error(
                        span,
                        "E_RESOURCE_LEAK: linear environment can be dropped without being called",
                    ));
                }
                pending.extend(self.forwarded.get(p).into_iter().flatten());
            }
        }
        Ok(())
    }
}

struct Context<'a> {
    policy: &'a word_cap::CrateCapPolicy,
    defs: word_hir::DefTable,
    functions: HashMap<String, &'a FnDecl>,
    table: TypeTable<'a>,
    effects: BTreeMap<String, word_cap::FnEffects>,
    drop_keys: BTreeMap<String, String>,
    obligations: Obligations,
    proofs: proof::Proofs,
}

struct Check<'s, 'a> {
    cx: &'s mut Context<'a>,
    owner: &'a FnDecl,
    plans: std::vec::IntoIter<&'s ClosurePlan>,
    effects: Effects,
    exits: Vec<Flow>,
    breaks: Vec<Flow>,
    continues: Vec<Flow>,
    nesting: usize,
    defer_to_mono: bool,
    receivers: BTreeMap<usize, CallableKind>,
    snapshots: Vec<(&'a ClosureExpr, lengths::Snapshot)>,
}

impl crate::UnitCx<'_, '_> {
    pub(crate) fn check_callback_effects(&mut self, filter: &str) {
        let plans = word_hir::collect_closure_plans(
            self.program,
            &|caller, decl| {
                self.fn_effects
                    .get(&fn_canonical_key(decl))
                    .map(|sources| visible_effects(&self.cap_policy, caller, sources))
            },
            &mut Vec::new(),
        );
        for plan in plans.closures.values() {
            let Some(detail) = contracts::excess(
                &plan.signature.allowed_effects,
                &plan.effects.iter().cloned().collect(),
            ) else {
                continue;
            };
            if let Some(f) = self.frozen.program.functions.iter().find(|f| {
                fn_canonical_key(f) == plan.key.owner_template
                    && (filter.is_empty() || f.crate_name.is_empty() || f.crate_name == filter)
            }) {
                self.emit_fn_diag(
                    f,
                    "E_CLOSURE_EFFECT",
                    &plan.origin,
                    detail,
                    None,
                    "use a callback within the declared effect bound".into(),
                );
            }
        }
    }
}

pub fn check_closures(program: &Program) -> Result<(), String> {
    checked_closure_plan(program).map(drop)
}

pub fn checked_closure_plan(program: &Program) -> Result<word_hir::Elaboration, String> {
    checked_closure_plan_with_policy(program, &word_cap::CrateCapPolicy::unrestricted())
}

pub fn checked_closure_plan_with_policy(
    program: &Program,
    policy: &word_cap::CrateCapPolicy,
) -> Result<word_hir::Elaboration, String> {
    checked_closure_plan_with_options(program, policy, &crate::ProofOptions::default())
}

pub fn checked_closure_plan_with_options(
    program: &Program,
    policy: &word_cap::CrateCapPolicy,
    options: &crate::ProofOptions,
) -> Result<word_hir::Elaboration, String> {
    let mut issues = Vec::new();
    let plan = collect(program, policy, options, &mut issues, false);
    issues.into_iter().next().map_or(Ok(plan), Err)
}

pub fn collect_closure_plan(
    program: &Program,
    policy: &word_cap::CrateCapPolicy,
    options: &crate::ProofOptions,
    issues: &mut Vec<String>,
) -> word_hir::Elaboration {
    collect(program, policy, options, issues, true)
}

fn collect(
    program: &Program,
    policy: &word_cap::CrateCapPolicy,
    options: &crate::ProofOptions,
    issues: &mut Vec<String>,
    diagnosing_mono: bool,
) -> word_hir::Elaboration {
    for c in &program.consts {
        if let Some(span) = flow::closure_site(&[], Some(&c.value)) {
            issues.push(escape(span));
        }
    }
    let targets = program
        .functions
        .iter()
        .filter(|f| {
            f.type_bounds
                .iter()
                .any(|(_, bounds)| bounds.iter().any(|b| b.callable().is_some()))
                || f.has_generics() && flow::closure_site(&f.body, None).is_some()
        })
        .collect::<Vec<_>>();
    if targets.is_empty() {
        return word_hir::Elaboration {
            sealed_effects: policy.sealed.clone(),
            ..word_hir::Elaboration::default()
        };
    }
    let (items, _) = word_cap::items::build(program);
    let effects = items.analyze_effects(policy).transitive;
    let mut elaboration = word_hir::collect_closure_plans(
        program,
        &|caller, decl| {
            effects
                .get(&fn_canonical_key(decl))
                .map(|sources| visible_effects(policy, caller, sources))
        },
        issues,
    );
    elaboration.sealed_effects = policy.sealed.clone();
    let mut plans = HashMap::<&str, Vec<&ClosurePlan>>::new();
    for plan in elaboration.closures.values() {
        plans
            .entry(&plan.key.owner_template)
            .or_default()
            .push(plan);
    }
    let mut cx = Context {
        policy,
        defs: word_hir::DefTable::from_program(program),
        functions: program
            .functions
            .iter()
            .map(|f| (fn_canonical_key(f), f))
            .collect(),
        table: TypeTable::new(program),
        drop_keys: items
            .units
            .iter()
            .map(|u| (u.key.clone(), fn_canonical_key(&u.function)))
            .collect(),
        effects,
        obligations: Obligations::default(),
        proofs: proof::Proofs::default(),
    };
    for f in targets {
        let mut snapshots = Vec::new();
        lengths::walk_sites(
            program,
            &cx.table,
            f,
            |_, _, _| {},
            |e, state| {
                if let ExprKind::Closure(c) = &e.kind {
                    snapshots.push((c.as_ref(), state.clone()));
                }
            },
        );
        let mut check = Check {
            snapshots,
            cx: &mut cx,
            owner: f,
            plans: plans
                .remove(fn_canonical_key(f).as_str())
                .unwrap_or_default()
                .into_iter(),
            effects: Effects::new(),
            exits: Vec::new(),
            breaks: Vec::new(),
            continues: Vec::new(),
            nesting: 0,
            defer_to_mono: diagnosing_mono && f.type_params.is_empty(),
            receivers: BTreeMap::new(),
        };
        if let Err(issue) = check.function() {
            issues.push(issue);
        }
    }
    if let Err(issue) = cx.obligations.check() {
        issues.push(issue);
    }
    cx.proofs.verify(program, policy, options, issues);
    elaboration
}

impl Check<'_, '_> {
    fn function(&mut self) -> Result<(), String> {
        let mut state = Flow::default();
        let f = self.owner;
        for (_, bounds) in &f.type_bounds {
            let mut callbacks = bounds.iter().filter_map(Bound::callable);
            if let Some(bound) = callbacks.next() {
                contracts::validate(bound)?;
                if callbacks.next().is_some() {
                    return Err(error(
                        bound.span,
                        "E_CLOSURE_INFER: ambiguous callable bounds",
                    ));
                }
            }
        }
        for (i, p) in f.params.iter().enumerate() {
            let mut local = Local::new(&p.name, p.ownership, &p.ty);
            if let Some(sig) = callable_bound(f, &p.ty) {
                local.callback = Some(Callback {
                    sig: sig.clone(),
                    env: Environment::default(),
                    effects: sig.allowed_effects.iter().cloned().collect(),
                    planned_effects: Vec::new(),
                    parameter: Some((fn_canonical_key(f), i)),
                });
            }
            state.locals.push(local);
        }
        if self.block(&mut state, &f.body)? {
            self.exits.push(state);
        }
        for exit in &self.exits {
            for cb in exit.callbacks() {
                if let Some(p) = &cb.parameter {
                    if !cb.env.consumed() {
                        self.cx.obligations.unused.insert(p.clone());
                    }
                }
            }
        }
        self.cx.proofs.template(f);
        Ok(())
    }

    fn charge(&mut self, effects: &Effects, span: Span) -> Result<(), String> {
        if self.nesting == 0 {
            contracts::admit(&self.owner.effects, effects, span)?;
        }
        self.effects.extend(effects.iter().cloned());
        Ok(())
    }

    fn function_key(&self, name: &str) -> String {
        let Some(id) = self.cx.defs.lookup_fn(&self.owner.crate_name, name) else {
            return canonical_key(&self.owner.crate_name, name);
        };
        let entry = self.cx.defs.get(id);
        canonical_key(&entry.crate_name, &entry.name)
    }

    fn callee_effects(&self, name: &str) -> Effects {
        let key = self.function_key(name);
        if let Some(effects) = self
            .cx
            .effects
            .get(&key)
            .or_else(|| self.cx.effects.get(name))
        {
            return visible_effects(self.cx.policy, &self.owner.crate_name, effects);
        }
        intrinsic_required_effects(name)
            .iter()
            .map(|s| (*s).to_string())
            .collect()
    }

    fn drop_effects(&self, ty: &Type) -> Effects {
        let caller = &self.owner.crate_name;
        let mut effects = self
            .cx
            .table
            .info
            .visible_effects(ty, caller, &self.cx.policy.sealed);
        let mut pending = vec![ty];
        while let Some(current) = pending.pop() {
            let name = match current {
                Type::Array(elem, _) | Type::NamedArray(elem, _) => {
                    pending.push(elem);
                    continue;
                }
                Type::Struct(name) | Type::Enum(name) => name,
                Type::Generic { name, args } => {
                    pending.extend(args);
                    name
                }
                _ => continue,
            };
            let key = self.cx.table.type_key(caller, name);
            if let Some(sources) = self
                .cx
                .drop_keys
                .get(&key)
                .and_then(|k| self.cx.effects.get(k))
            {
                effects.extend(visible_effects(self.cx.policy, caller, sources));
            }
        }
        effects
    }

    fn closure(&mut self, state: &mut Flow, closure: &ClosureExpr) -> Result<Callback, String> {
        let Some(plan) = self.plans.next() else {
            return Err(error(
                closure.origin,
                "E_CLOSURE_INFER: missing typed closure plan",
            ));
        };
        let mut sig = plan.signature.clone();
        sig.kind = plan.call_kind;
        contracts::validate(&sig)?;
        let mut env = Environment::default();
        let mut drops = Effects::new();
        let mut body = state.clone();
        body.arguments.clear();
        for local in &mut body.locals {
            if let Some(cb) = &mut local.callback {
                cb.env.defer_consumption();
            }
        }
        let mut borrows = Vec::new();
        for capture in &plan.captures {
            let span = capture.first_use;
            let Some(root) = state.find(&capture.name) else {
                return Err(error(span, "E_CLOSURE_ESCAPE: capture out of scope"));
            };
            let local = &state.locals[root];
            let moved = capture.mode == CaptureMode::Move;
            let unique = capture.mode == CaptureMode::Unique;
            let move_only = self.cx.table.info.is_move_only(&capture.ty);
            if moved {
                state.access(root, &capture.fields, move_only, span)?;
            } else {
                borrows.push((root, &capture.fields, unique, span));
            }
            let ownership = local.ownership;
            if moved && !closure.move_kw {
                return Err(error(
                    span,
                    "E_CLOSURE_MOVE: consuming a capture requires move",
                ));
            }
            if closure.move_kw && matches!(ownership, Ownership::View | Ownership::Inout) {
                return Err(error(
                    span,
                    "E_STACK_ESCAPE: cannot move a borrowed capture",
                ));
            }
            if unique && ownership == Ownership::View {
                return Err(error(span, "E_CLOSURE_ALIAS: cannot mutate a view capture"));
            }
            let access = match capture.mode {
                CaptureMode::Shared | CaptureMode::Unique => {
                    env.borrow(Loan {
                        root,
                        fields: capture.fields.clone(),
                        exclusive: unique,
                    })
                    .map_err(|msg| error(span, msg))?;
                    if unique {
                        sig.kind = sig.kind.max(CallableKind::FnMut);
                        Ownership::Inout
                    } else {
                        Ownership::View
                    }
                }
                CaptureMode::Move => {
                    if move_only {
                        let linear = !self.cx.table.info.needs_drop(&capture.ty);
                        env.move_into(ownership, !capture.fields.is_empty(), linear)
                            .map_err(|msg| error(span, msg))?;
                        state.locals[root].moved = true;
                        drops.extend(self.drop_effects(&capture.ty));
                    }
                    Ownership::Own
                }
                CaptureMode::Copy => Ownership::Copy,
            };
            body.locals[root].ownership = access;
            if capture.fields.is_empty() {
                body.locals[root].ty.clone_from(&capture.ty);
            }
        }
        self.charge(&drops, closure.origin)?;
        for (p, input) in closure.params.iter().zip(&sig.inputs) {
            body.locals
                .push(Local::new(&p.name, input.ownership, &input.ty));
        }
        let outer = std::mem::take(&mut self.effects);
        let exits = std::mem::take(&mut self.exits);
        let breaks = std::mem::take(&mut self.breaks);
        let continues = std::mem::take(&mut self.continues);
        let receivers = std::mem::take(&mut self.receivers);
        self.nesting += 1;
        match &closure.body {
            ClosureBody::Expr(e) => {
                self.expr(&mut body, e)?;
                self.exits.push(body);
            }
            ClosureBody::Block(stmts) => {
                if self.block(&mut body, stmts)? {
                    self.exits.push(body);
                }
            }
        }
        self.nesting -= 1;
        let captured = std::mem::replace(&mut self.receivers, receivers);
        for (root, fields, unique, span) in borrows {
            state.check_loans(root, fields, unique, span, &captured, &state.arguments)?;
        }
        for (i, kind) in captured {
            if i >= state.locals.len() {
                continue;
            }
            self.reserve(state, i, kind, closure.origin)?;
            let Some(cb) = state.locals[i].callback.as_mut() else {
                continue;
            };
            sig.kind = sig.kind.max(kind);
            if kind == CallableKind::FnOnce && cb.env.needs_consumption() {
                if self.exits.iter().any(|exit| {
                    !exit.locals[i]
                        .callback
                        .as_ref()
                        .is_some_and(|c| c.env.consumed())
                }) {
                    return Err(error(
                        closure.origin,
                        "E_RESOURCE_LEAK: nested callback may leave a linear capture unused",
                    ));
                }
                env.move_into(Ownership::Own, false, true)
                    .map_err(|msg| error(closure.origin, msg))?;
            }
            cb.env.finish();
            if kind != CallableKind::FnOnce {
                env.borrow(Loan {
                    root: i,
                    fields: Vec::new(),
                    exclusive: kind == CallableKind::FnMut,
                })
                .map_err(|msg| error(closure.origin, msg))?;
            }
        }
        self.exits = exits;
        self.breaks = breaks;
        self.continues = continues;
        let mut effects = std::mem::replace(&mut self.effects, outer);
        effects.extend(plan.effects.iter().cloned());
        effects.extend(drops);
        let snapshot = self
            .snapshots
            .iter()
            .find_map(|(c, s)| std::ptr::eq(*c, closure).then_some(s));
        if !self.defer_to_mono {
            self.cx
                .proofs
                .body(self.owner, plan, closure, &effects, snapshot);
        }
        Ok(Callback {
            sig,
            env,
            effects,
            planned_effects: plan.effects.clone(),
            parameter: None,
        })
    }
}

impl Check<'_, '_> {
    fn expr(&mut self, state: &mut Flow, e: &Expr) -> Result<(), String> {
        self.argument_expr(state, e, 0)
    }

    fn argument_expr(
        &mut self,
        state: &mut Flow,
        e: &Expr,
        first_loan: usize,
    ) -> Result<(), String> {
        match &e.kind {
            ExprKind::Closure(_) => Err(escape(e.span)),
            ExprKind::Call { callee, args, .. } => self.call(state, callee, args, e.span),
            ExprKind::Var(_) | ExprKind::FieldAccess(..) | ExprKind::Index(..) => {
                if let Some(path) = word_own::place_path(e) {
                    state.read_place(&path[0], &path[1..], first_loan, e.span)?;
                    let mut base = e;
                    let mut indices = Vec::new();
                    loop {
                        match &base.kind {
                            ExprKind::Index(b, index) => {
                                indices.push(index);
                                base = b;
                            }
                            ExprKind::FieldAccess(b, _) => base = b,
                            _ => break,
                        }
                    }
                    for index in indices.into_iter().rev() {
                        self.expr(state, index)?;
                    }
                    return Ok(());
                }
                for child in word_own::children(e) {
                    self.expr(state, child)?;
                }
                Ok(())
            }
            ExprKind::IfExpr {
                cond,
                then_body,
                else_body,
            } => {
                self.expr(state, cond)?;
                self.branches(
                    state,
                    [(None, then_body.as_slice()), (None, else_body.as_slice())],
                )?;
                Ok(())
            }
            ExprKind::MatchExpr { scrutinee, arms } => {
                self.expr(state, scrutinee)?;
                self.branches(
                    state,
                    arms.iter()
                        .map(|a| (a.binding.as_deref(), a.body.as_slice())),
                )?;
                Ok(())
            }
            ExprKind::Try(value) => {
                self.expr(state, value)?;
                state.check_linear(0, e.span)?;
                self.exits.push(state.clone());
                Ok(())
            }
            ExprKind::BinOp(BinOp::And | BinOp::Or, a, b) => {
                self.expr(state, a)?;
                let skipped = state.clone();
                self.expr(state, b)?;
                state.join(&skipped);
                Ok(())
            }
            _ => {
                for child in word_own::children(e) {
                    self.expr(state, child)?;
                }
                Ok(())
            }
        }
    }

    fn reserve(
        &mut self,
        state: &mut Flow,
        i: usize,
        kind: CallableKind,
        span: Span,
    ) -> Result<(), String> {
        for cb in state.callbacks() {
            cb.env
                .access(i, &[], kind != CallableKind::Fn)
                .map_err(|msg| error(span, msg))?;
        }
        if self.nesting != 0 {
            self.receivers
                .entry(i)
                .and_modify(|k| *k = (*k).max(kind))
                .or_insert(kind);
        }
        let cb = state.locals[i]
            .callback
            .as_mut()
            .ok_or_else(|| escape(span))?;
        cb.env
            .begin(cb.sig.kind, kind)
            .map_err(|msg| error(span, msg))
    }

    fn forward(
        &mut self,
        state: &mut Flow,
        arg: &Expr,
        expected: &CallableBound,
        target: Parameter,
    ) -> Result<usize, String> {
        let index = match &arg.kind {
            ExprKind::Var(name) => state.find(name).ok_or_else(|| escape(arg.span))?,
            ExprKind::Closure(c) => {
                let cb = self.closure(state, c)?;
                state.push_callback("", cb)
            }
            _ => return Err(escape(arg.span)),
        };
        let cb = state.locals[index]
            .callback
            .as_mut()
            .ok_or_else(|| escape(arg.span))?;
        contracts::compatible(
            &cb.sig,
            expected,
            cb.parameter.is_none(),
            self.defer_to_mono,
            arg.span,
        )?;
        if self.defer_to_mono
            && cb
                .planned_effects
                .iter()
                .any(|e| !expected.permits_effect(e))
        {
            self.reserve(state, index, expected.kind, arg.span)?;
            return Ok(index);
        }
        contracts::admit(&expected.allowed_effects, &cb.effects, arg.span)?;
        if cb.env.needs_consumption() {
            if expected.kind != CallableKind::FnOnce {
                return Err(error(
                    arg.span,
                    "E_RESOURCE_LEAK: a linear capture requires FnOnce",
                ));
            }
            self.cx.obligations.linear.push((target.clone(), arg.span));
        }
        if let Some(param) = &cb.parameter {
            self.cx
                .obligations
                .forwarded
                .entry(param.clone())
                .or_default()
                .push(target);
        }
        self.charge(&cb.effects, arg.span)?;
        self.reserve(state, index, expected.kind, arg.span)?;
        Ok(index)
    }

    fn call(
        &mut self,
        state: &mut Flow,
        name: &str,
        args: &[Expr],
        span: Span,
    ) -> Result<(), String> {
        let mark = state.locals.len();
        let mut receivers = Vec::new();
        let mut budget = None;
        let receiver = state.find(name);
        let sig = if let Some(i) = receiver {
            let Some(cb) = state.locals[i].callback.as_mut() else {
                return Err(error(span, "E_CLOSURE_INFER: local is not callable"));
            };
            self.charge(&cb.effects, span)?;
            if cb.parameter.is_some() {
                budget = Some(cb.sig.allowed_effects.clone());
            }
            let sig = cb.sig.clone();
            self.reserve(state, i, sig.kind, span)?;
            receivers.push(i);
            Some(sig)
        } else {
            None
        };
        let key = self.function_key(name);
        let decl = if sig.is_none() {
            self.cx
                .functions
                .get(&key)
                .or_else(|| self.cx.functions.get(name))
                .copied()
        } else {
            None
        };
        let mut outer = std::mem::take(&mut self.effects);
        let loan_mark = state.arguments.len();
        let format_receiver = flow::format_receiver(args);
        let result = match (&sig, decl) {
            (Some(bound), _) => Some((&self.owner.crate_name, &bound.result.ty)),
            (_, Some(f)) if f.ret_ownership == Ownership::Copy => Some((&f.crate_name, &f.ret_ty)),
            _ => None,
        };
        let returns_value = loan_mark > 0
            && result.is_some_and(|(owner, ty)| {
                *ty != Type::Infer && !self.cx.table.contains_slice(owner, ty, 0)
            });
        for (i, arg) in args.iter().enumerate() {
            let param = decl.and_then(|f| f.params.get(i).map(|p| (f, p)));
            if let Some((f, bound)) =
                param.and_then(|(f, p)| callable_bound(f, &p.ty).map(|b| (f, b)))
            {
                let saved = std::mem::take(&mut self.effects);
                receivers.push(self.forward(state, arg, bound, (fn_canonical_key(f), i))?);
                outer.extend(std::mem::replace(&mut self.effects, saved));
                continue;
            }
            let input = sig.as_ref().and_then(|s| s.inputs.get(i));
            if let Some(p) = input {
                contracts::argument(p, arg)?;
            }
            let mode = input
                .map(|p| p.ownership)
                .or_else(|| param.map(|(_, p)| p.ownership))
                .or_else(|| {
                    self.cx
                        .table
                        .sig(&self.owner.crate_name, name)?
                        .params
                        .get(i)
                        .map(|p| p.ownership)
                })
                .unwrap_or(Ownership::Copy);
            let transient = returns_value && mode == Ownership::View;
            self.argument_expr(state, arg, if transient { loan_mark } else { 0 })?;
            if let Some(path) = word_own::place_path(arg) {
                let Some(root) = state.find(&path[0]) else {
                    continue;
                };
                let move_only = self.cx.table.info.is_move_only(&state.locals[root].ty);
                let writes = mode == Ownership::Inout
                    || (i + 1 == args.len() && word_ast::writes_output_slice(name))
                    || (mode != Ownership::View && move_only)
                    || (i == 0
                        && matches!(
                            name,
                            "mem.free"
                                | "mem.realloc"
                                | "slice.set"
                                | "slice.store_i64"
                                | "slice.store_u8"
                        ));
                if writes {
                    state.access(root, &path[1..], true, arg.span)?;
                }
                if matches!(mode, Ownership::View | Ownership::Inout)
                    && !(i == 0 && mode == Ownership::Inout && format_receiver)
                {
                    state.arguments.push(Loan {
                        root,
                        fields: path[1..].to_vec(),
                        exclusive: writes,
                    });
                }
            }
        }
        state.arguments.truncate(loan_mark);
        let arguments = std::mem::replace(&mut self.effects, outer);
        if let Some(budget) = budget {
            contracts::admit(&budget, &arguments, span)?;
        }
        self.effects.extend(arguments);
        if sig.as_ref().is_some_and(|s| s.inputs.len() != args.len()) {
            return Err(error(
                span,
                "E_CLOSURE_ARITY: wrong number of callback arguments",
            ));
        }
        if sig.is_none() {
            let effects = self.callee_effects(name);
            if !receivers.is_empty() {
                self.charge(&effects, span)?;
            } else {
                self.effects.extend(effects);
            }
        }
        for i in receivers {
            if let Some(cb) = state.locals[i].callback.as_mut() {
                cb.env.finish();
            }
        }
        state.truncate(mark, span)?;
        Ok(())
    }
}

#[cfg(test)]
mod tests;
