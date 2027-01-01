mod usage;

use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};
use std::rc::Rc;

use word_ast::{
    BinOp, Bound, CallableBound, CallableKind, CallableRange, ClosureBody, ClosureExpr, Expr,
    ExprKind, FnDecl, Ownership, Param, Span, Stmt, StmtKind, Subject, Type,
};
use word_hir::{Capture, CaptureMode, ClosurePlan, Elaboration, StaticArg};

use crate::infer::Goal;
use crate::mangle::mangle_body;
use crate::mono::{FnRef, Mono};
use crate::subst::{mentions_params, zip_subst, Subst};
use crate::walk::{Slot, Typed, Walked};

#[derive(Default)]
pub(crate) struct Closures {
    plans: HashMap<String, HashMap<Vec<u32>, ClosurePlan>>,
    bodies: HashMap<String, (StaticArg, Rc<Body>)>,
    pub instances: HashMap<String, Specialization>,
    pub owners: BTreeMap<String, (String, Vec<usize>)>,
    pub pending: VecDeque<Rc<Body>>,
    pub context: Context,
    sealed_effects: BTreeMap<String, BTreeSet<String>>,
}

impl Closures {
    pub fn active(&self) -> bool {
        !self.context.forwarded.is_empty() || self.plans.contains_key(&self.context.owner)
    }

    fn mutates_capture(&self, expr: &Expr) -> bool {
        match &expr.kind {
            ExprKind::Call { callee, args, .. } => {
                self.bodies.get(callee).is_some_and(|(arg, _)| {
                    arg.captures
                        .iter()
                        .any(|(mode, _)| *mode == CaptureMode::Unique)
                }) || args.iter().any(|arg| self.mutates_capture(arg))
            }
            ExprKind::MethodCall { receiver, args, .. } => {
                self.mutates_capture(receiver) || args.iter().any(|arg| self.mutates_capture(arg))
            }
            ExprKind::BinOp(_, a, b) | ExprKind::Index(a, b) => {
                self.mutates_capture(a) || self.mutates_capture(b)
            }
            ExprKind::UnOp(_, value)
            | ExprKind::Cast(value, _)
            | ExprKind::Try(value)
            | ExprKind::FieldAccess(value, _)
            | ExprKind::ArrayRepeat(value, _)
            | ExprKind::ArrayRepeatConst(value, _) => self.mutates_capture(value),
            ExprKind::ArrayLit(values) => values.iter().any(|e| self.mutates_capture(e)),
            ExprKind::StructLit { fields, .. } => {
                fields.iter().any(|(_, e)| self.mutates_capture(e))
            }
            ExprKind::EnumVariant { payload, .. } => {
                payload.as_deref().is_some_and(|e| self.mutates_capture(e))
            }
            ExprKind::IfExpr {
                cond,
                then_body,
                else_body,
            } => {
                self.mutates_capture(cond)
                    || self.block_mutates_capture(then_body)
                    || self.block_mutates_capture(else_body)
            }
            ExprKind::MatchExpr { scrutinee, arms } => {
                self.mutates_capture(scrutinee) || self.arms_mutate_capture(arms)
            }
            ExprKind::Quantifier {
                lower, upper, body, ..
            } => {
                self.mutates_capture(lower)
                    || self.mutates_capture(upper)
                    || self.mutates_capture(body)
            }
            ExprKind::Closure(c) => match &c.body {
                ClosureBody::Expr(e) => self.mutates_capture(e),
                ClosureBody::Block(body) => self.block_mutates_capture(body),
            },
            ExprKind::Int(_)
            | ExprKind::SpecInt(_)
            | ExprKind::RefSubject(_)
            | ExprKind::Bool(_)
            | ExprKind::Str(_)
            | ExprKind::Float(_)
            | ExprKind::Unit
            | ExprKind::Var(_)
            | ExprKind::NewResource { .. } => false,
        }
    }

    fn arms_mutate_capture(&self, arms: &[word_ast::MatchArm]) -> bool {
        arms.iter().any(|arm| {
            arm.pattern
                .as_ref()
                .is_some_and(|e| self.mutates_capture(e))
                || self.block_mutates_capture(&arm.body)
        })
    }

    fn block_mutates_capture(&self, body: &[Stmt]) -> bool {
        body.iter().any(|stmt| match &stmt.kind {
            StmtKind::GhostLet { value, .. }
            | StmtKind::Let { value, .. }
            | StmtKind::Assign { value, .. }
            | StmtKind::FieldAssign { value, .. }
            | StmtKind::Return(value)
            | StmtKind::Expr(value) => self.mutates_capture(value),
            StmtKind::PlaceAssign { target, value }
            | StmtKind::IndexAssign {
                index: target,
                value,
                ..
            } => self.mutates_capture(target) || self.mutates_capture(value),
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                self.mutates_capture(cond)
                    || self.block_mutates_capture(then_body)
                    || self.block_mutates_capture(else_body)
            }
            StmtKind::LetMatch {
                scrutinee, arms, ..
            }
            | StmtKind::Match { scrutinee, arms } => {
                self.mutates_capture(scrutinee) || self.arms_mutate_capture(arms)
            }
            StmtKind::While {
                test_prefix,
                cond,
                body,
                ..
            } => {
                self.block_mutates_capture(test_prefix)
                    || self.mutates_capture(cond)
                    || self.block_mutates_capture(body)
            }
            StmtKind::Break
            | StmtKind::Continue
            | StmtKind::Transition { .. }
            | StmtKind::Consume { .. } => false,
        })
    }

    fn sequence_condition(&self, expr: &mut Expr) -> bool {
        let ExprKind::BinOp(op @ (BinOp::And | BinOp::Or), lhs, rhs) = &mut expr.kind else {
            return self.mutates_capture(expr);
        };
        let left = self.sequence_condition(lhs);
        let right = self.sequence_condition(rhs);
        if !left && !right {
            return false;
        }
        let short = *op == BinOp::Or;
        let span = expr.span;
        let literal = Expr {
            kind: ExprKind::Bool(short),
            span,
        };
        let value = |e: Expr| {
            vec![Stmt {
                span: e.span,
                kind: StmtKind::Expr(e),
            }]
        };
        let ExprKind::BinOp(_, cond, rhs) = std::mem::replace(&mut expr.kind, ExprKind::Unit)
        else {
            unreachable!()
        };
        let (then_body, else_body) = if short {
            (value(literal), value(*rhs))
        } else {
            (value(*rhs), value(literal))
        };
        expr.kind = ExprKind::IfExpr {
            cond,
            then_body,
            else_body,
        };
        true
    }

    fn bind_condition(prefix: &mut Vec<Stmt>, cond: &mut Expr) {
        let span = cond.span;
        let name = format!("$closure_test_{}_{}", span.line, span.col);
        let value = std::mem::replace(cond, var(&name, span));
        prefix.push(Stmt {
            span,
            kind: StmtKind::Let {
                name,
                ownership: Ownership::Copy,
                ty: Type::Bool,
                refinement: None,
                value,
            },
        });
    }

    fn sequence_block(&self, body: &mut Vec<Stmt>) {
        let statements = std::mem::take(body);
        body.reserve(statements.len());
        for mut stmt in statements {
            match &mut stmt.kind {
                StmtKind::If {
                    cond,
                    then_body,
                    else_body,
                } => {
                    if let ExprKind::BinOp(BinOp::And | BinOp::Or, lhs, rhs) = &mut cond.kind {
                        if self.mutates_capture(rhs) {
                            self.sequence_condition(cond);
                            Self::bind_condition(body, cond);
                        } else if self.sequence_condition(lhs) {
                            Self::bind_condition(body, lhs);
                        }
                    }
                    self.sequence_block(then_body);
                    self.sequence_block(else_body);
                }
                StmtKind::While {
                    test_prefix,
                    cond,
                    body,
                    ..
                } => {
                    self.sequence_block(test_prefix);
                    if self.sequence_condition(cond) {
                        Self::bind_condition(test_prefix, cond);
                    }
                    self.sequence_block(body);
                }
                StmtKind::Match { scrutinee, arms }
                | StmtKind::LetMatch {
                    scrutinee, arms, ..
                } => {
                    self.sequence_condition(scrutinee);
                    for arm in arms {
                        self.sequence_block(&mut arm.body);
                    }
                }
                StmtKind::Let { value, .. }
                | StmtKind::Assign { value, .. }
                | StmtKind::FieldAssign { value, .. }
                | StmtKind::PlaceAssign { value, .. }
                | StmtKind::IndexAssign { value, .. }
                | StmtKind::Return(value)
                | StmtKind::Expr(value) => {
                    self.sequence_condition(value);
                }
                _ => {}
            }
            body.push(stmt);
        }
    }

    pub fn new(plans: Elaboration) -> Self {
        let mut result = Self {
            sealed_effects: plans.sealed_effects,
            ..Self::default()
        };
        for (key, plan) in plans.closures {
            result
                .plans
                .entry(key.owner_template)
                .or_default()
                .insert(key.lexical_path, plan);
        }
        result
    }
}

#[derive(Clone, Default)]
pub(crate) struct Context {
    pub forwarded: Vec<(String, Binding)>,
    pub owner: String,
    pub outer: Vec<Type>,
    projections: Vec<(String, Vec<String>, String)>,
}

#[derive(Clone)]
pub(crate) struct Body {
    local_mut: bool,
    pub decl: FnDecl,
    pub context: Context,
    pub subst: Subst,
    pub depth: usize,
    pub ancestors: Vec<(bool, usize)>,
}

struct Field {
    param: Param,
    value: Expr,
    mode: CaptureMode,
    materialize: bool,
}

impl Field {
    fn ghost_value(&self) -> Option<(Type, Expr)> {
        match &self.param.ty {
            Type::Slice(_) => Some((
                Type::I64,
                Expr {
                    span: self.value.span,
                    kind: ExprKind::Call {
                        callee: "slice.len".into(),
                        args: vec![self.value.clone()],
                        type_args: Vec::new(),
                    },
                },
            )),
            ty if self.param.ownership != Ownership::Inout
                && (ty.is_integer() || *ty == Type::Bool) =>
            {
                Some((ty.clone(), self.value.clone()))
            }
            _ => None,
        }
    }
}

#[derive(Clone, PartialEq, Eq, Hash)]
pub(crate) struct Callback {
    pub argument: StaticArg,
    target: String,
    definition: u64,
    kind: CallableKind,
    invocation: Vec<Ownership>,
    storage: Vec<Ownership>,
    effects: Vec<String>,
}

pub(crate) type Specialization = Vec<(usize, Callback)>;

#[derive(Clone)]
pub(crate) struct Binding {
    callback: Callback,
    values: Vec<Expr>,
    spent: bool,
    active: bool,
}

fn bound<'a>(f: &'a FnDecl, name: &str) -> Option<&'a CallableBound> {
    f.type_bounds
        .iter()
        .find(|(p, _)| p == name)?
        .1
        .iter()
        .find_map(Bound::callable)
}

pub(crate) fn ordinary_params(f: &FnDecl) -> Vec<String> {
    f.type_params
        .iter()
        .filter(|p| bound(f, p).is_none())
        .cloned()
        .collect()
}

pub(crate) fn has_callbacks(f: &FnDecl) -> bool {
    f.type_bounds
        .iter()
        .any(|(_, bs)| bs.iter().any(|b| b.callable().is_some()))
}

fn var(name: &str, span: Span) -> Expr {
    Expr {
        kind: ExprKind::Var(name.to_string()),
        span,
    }
}

fn capture_postcondition(f: &FnDecl, captures: usize) -> Option<Expr> {
    let (first, tail) = f.body.split_first()?;
    let StmtKind::Assign { name, value } = &first.kind else {
        return None;
    };
    let target = f.params[..captures].iter().find(|p| p.name == *name)?;
    if target.ownership != Ownership::Inout || target.ty != Type::I64 {
        return None;
    }
    let span = first.span;
    let expr = |kind| Expr { kind, span };
    let bin = |op, a, b| expr(ExprKind::BinOp(op, Box::new(a), Box::new(b)));
    let current = var(name, span);
    let eq = |rhs| bin(BinOp::Eq, current.clone(), rhs);
    match tail {
        [] => {}
        [Stmt {
            kind: StmtKind::Return(result),
            ..
        }] => match &result.kind {
            ExprKind::Var(_) | ExprKind::Int(_) | ExprKind::Unit | ExprKind::Bool(_) => {}
            ExprKind::BinOp(BinOp::Gt | BinOp::Ge | BinOp::Lt | BinOp::Le, left, right)
                if matches!(&left.kind, ExprKind::Var(v) if v == name)
                    && matches!(right.kind, ExprKind::Int(_)) =>
            {
                return Some(bin(
                    BinOp::Or,
                    expr(ExprKind::UnOp(
                        word_ast::UnOp::Not,
                        Box::new(var("ret", span)),
                    )),
                    result.clone(),
                ));
            }
            _ => return None,
        },
        _ => return None,
    }
    match &value.kind {
        ExprKind::Int(_) => Some(eq(value.clone())),
        ExprKind::Var(v)
            if f.params
                .iter()
                .any(|p| p.name == *v && p.ty == Type::I64 && p.ownership == Ownership::Copy) =>
        {
            Some(eq(value.clone()))
        }
        ExprKind::Call { callee, args, .. } if callee == "wrapping_add" => {
            let [lhs, rhs] = args.as_slice() else {
                return None;
            };
            let (ExprKind::Var(v), ExprKind::Int(step)) = (&lhs.kind, &rhs.kind) else {
                return None;
            };
            if v != name || *step <= 0 {
                return None;
            }
            let old = expr(ExprKind::Call {
                callee: "old".into(),
                args: vec![current.clone()],
                type_args: vec![],
            });
            let overflow = bin(BinOp::Gt, old.clone(), expr(ExprKind::Int(i64::MAX - step)));
            Some(bin(
                BinOp::Or,
                overflow,
                eq(bin(BinOp::Add, old, rhs.clone())),
            ))
        }
        _ => None,
    }
}

fn same_place(a: &Expr, b: &Expr) -> bool {
    match (&a.kind, &b.kind) {
        (ExprKind::Var(a), ExprKind::Var(b)) => a == b,
        (ExprKind::FieldAccess(a, fa), ExprKind::FieldAccess(b, fb)) => {
            fa == fb && same_place(a, b)
        }
        _ => false,
    }
}

fn projection(root: &str, fields: &[String], span: Span) -> Expr {
    fields.iter().fold(var(root, span), |v, field| Expr {
        kind: ExprKind::FieldAccess(Box::new(v), field.clone()),
        span,
    })
}

fn contains(ty: &Type, outer: Option<CallableRange>, inner: Option<CallableRange>) -> bool {
    let interval = |range: Option<CallableRange>| {
        range.map_or_else(
            || ty.int_bounds().unwrap_or((i128::MIN, i128::MAX)),
            |r| (r.lower, r.upper.saturating_sub(i128::from(!r.upper_closed))),
        )
    };
    let (lo, hi) = interval(outer);
    let (a, b) = interval(inner);
    lo <= a && b <= hi
}

pub(crate) fn validate_signature(
    actual: &Callback,
    expected: &CallableBound,
    span: Span,
) -> Result<(), String> {
    let sig = &actual.argument.signature;
    if actual.kind > expected.kind {
        return Err(Mono::error(
            span,
            "E_CLOSURE_KIND",
            "callback requires stronger access than its bound permits",
        ));
    }
    if sig.inputs.len() != expected.inputs.len()
        || sig.result.ty != expected.result.ty
        || sig
            .inputs
            .iter()
            .zip(&expected.inputs)
            .any(|(a, e)| a.ty != e.ty || a.ownership != e.ownership)
    {
        return Err(Mono::error(
            span,
            "E_CLOSURE_INFER",
            "callback signature does not match its bound",
        ));
    }
    if sig.inputs.iter().zip(&expected.inputs).any(|(a, e)| {
        !contains(&a.ty, a.refinement, e.refinement)
            || (a.ownership == Ownership::Inout && !contains(&a.ty, e.refinement, a.refinement))
    }) || !contains(
        &sig.result.ty,
        expected.result.refinement,
        sig.result.refinement,
    ) {
        return Err(Mono::error(
            span,
            "E_CLOSURE_RANGE",
            "callback has a narrower input or weaker result range",
        ));
    }
    if actual.effects.iter().any(|e| !expected.permits_effect(e)) {
        return Err(Mono::error(
            span,
            "E_CLOSURE_EFFECT",
            "callback exceeds its effect bound",
        ));
    }
    Ok(())
}

fn ordered_captures(mut captures: Vec<Capture>) -> Vec<Capture> {
    captures.sort_by(|a, b| a.source.cmp(&b.source));
    let mut out: Vec<Capture> = Vec::new();
    for c in captures {
        if let Some(prev) = out.last_mut().filter(|p| {
            p.source.root == c.source.root && c.source.fields.starts_with(&p.source.fields)
        }) {
            prev.mode = prev.mode.max(c.mode);
            if (c.first_use.line, c.first_use.col) < (prev.first_use.line, prev.first_use.col) {
                prev.first_use = c.first_use;
            }
        } else {
            out.push(c);
        }
    }
    out
}

impl Mono<'_> {
    pub(crate) fn escape<T>(span: Span) -> Result<T, String> {
        Err(Self::error(
            span,
            "E_CLOSURE_ESCAPE",
            "a static callback can only be called or passed to a callable parameter",
        ))
    }

    fn plan(&self, c: &ClosureExpr) -> Result<ClosurePlan, String> {
        self.closures
            .plans
            .get(&self.closures.context.owner)
            .and_then(|plans| plans.get(&c.lexical_path))
            .cloned()
            .ok_or_else(|| Self::error(c.origin, "E_CLOSURE_INFER", "missing typed closure plan"))
    }

    pub(crate) fn concrete_signature(
        &mut self,
        signature: &CallableBound,
        subst: &Subst,
        owner: &str,
    ) -> Result<CallableBound, String> {
        let mut sig = signature.clone();
        for input in &mut sig.inputs {
            input.ty = self.concretize(&input.ty, subst, owner)?;
        }
        sig.result.ty = self.concretize(&sig.result.ty, subst, owner)?;
        if sig.inputs.iter().any(|p| p.ty == Type::Infer) || sig.result.ty == Type::Infer {
            return Err(Self::error(
                sig.span,
                "E_CLOSURE_INFER",
                "unresolved callback signature",
            ));
        }
        Ok(sig)
    }

    fn enqueue_body(&mut self, argument: &StaticArg, body: Body) -> Result<(), String> {
        let decl = &body.decl;
        if self.probes.active {
            return Ok(());
        }
        if let Some((previous, _)) = self.closures.bodies.get(&decl.name) {
            if previous != argument {
                return self.collision(&decl.name);
            }
            return Ok(());
        }
        if self.fns.declares(&decl.name) {
            return self.collision(&decl.name);
        }
        let body = Rc::new(body);
        self.closures
            .bodies
            .insert(body.decl.name.clone(), (argument.clone(), body.clone()));
        self.closures.pending.push_back(body);
        Ok(())
    }

    fn make_closure(
        &mut self,
        c: &ClosureExpr,
        expected: Option<&CallableBound>,
        mut local: Option<&mut Vec<Stmt>>,
    ) -> Result<Binding, String> {
        let mut plan = self.plan(c)?;
        let mut signature = self.concrete_signature(
            &plan.signature,
            &self.subst.clone(),
            &self.crate_name.clone(),
        )?;
        if c.params.len() != signature.inputs.len() {
            return Err(Self::error(
                c.origin,
                "E_CLOSURE_INFER",
                "inconsistent closure arity",
            ));
        }
        if let Some(expected) = expected {
            for (input, required) in signature.inputs.iter_mut().zip(&expected.inputs) {
                if input.refinement.is_none() {
                    input.refinement = required.refinement;
                }
            }
            if signature.result.refinement.is_none() {
                signature.result.refinement = expected.result.refinement;
            }
        }
        plan.key
            .outer_substitution
            .clone_from(&self.closures.context.outer);
        let usage = usage::Usage::analyze(self, c);
        if let Some(span) = usage.invalid_call {
            return Err(Self::error(
                span,
                "E_CLOSURE_INFER",
                "captured local binding is not callable",
            ));
        }
        let mut captures = ordered_captures(plan.captures);
        if !usage.callbacks.is_empty() {
            captures.retain(|cap| usage.access(cap, false).is_some());
        }
        let mut environment = Vec::new();
        let mut context = Context {
            owner: self.closures.context.owner.clone(),
            outer: self.closures.context.outer.clone(),
            ..Context::default()
        };
        let mut kind = plan.call_kind;
        let mut effects = plan.effects;
        let mut drops = Vec::new();
        for capture in &mut captures {
            let raw_ty = capture.ty.clone();
            capture.ty = self.concrete_here(&capture.ty)?;
            let copy = self.is_concrete_copy(&capture.ty);
            let usage = usage.access(capture, copy);
            let writes = capture.mode == CaptureMode::Unique || usage == Some(Ownership::Inout);
            let consumes = !copy && usage == Some(Ownership::Own);
            if (consumes || !copy && capture.mode == CaptureMode::Move) && !c.move_kw {
                return Err(Self::error(
                    capture.first_use,
                    "E_CLOSURE_MOVE",
                    "consuming a capture requires move",
                ));
            }
            let (root, _) = self.projected(&capture.name, &capture.fields);
            let borrowed = self
                .lookup_local(&capture.name)
                .or_else(|| self.lookup_local(root))
                .and_then(Local::borrowed);
            if let Some(ownership) = borrowed {
                if c.move_kw || (writes && ownership == Ownership::View) {
                    return Err(Self::error(
                        capture.first_use,
                        "E_STACK_ESCAPE",
                        "a borrowed capture cannot be moved or gain write access",
                    ));
                }
            }
            let snapshot = copy
                && !(borrowed == Some(Ownership::View) && matches!(capture.ty, Type::Slice(_)));
            capture.mode = if c.move_kw {
                CaptureMode::Move
            } else if writes {
                CaptureMode::Unique
            } else if snapshot {
                CaptureMode::Copy
            } else {
                CaptureMode::Shared
            };
            let access = if consumes {
                kind = CallableKind::FnOnce;
                Ownership::Own
            } else if writes {
                kind = kind.max(CallableKind::FnMut);
                Ownership::Inout
            } else if snapshot {
                Ownership::Copy
            } else {
                Ownership::View
            };
            if capture.mode == CaptureMode::Move && !copy {
                let info = self.drop_info();
                let caller = &self.crate_name;
                let sealed = &self.closures.sealed_effects;
                let needed = info
                    .visible_effects(&raw_ty, caller, sealed)
                    .into_iter()
                    .chain(info.visible_effects(&capture.ty, caller, sealed));
                if access == Ownership::Own {
                    effects.extend(needed);
                } else {
                    drops.extend(needed);
                }
            }
            let name = if matches!(capture.ty, Type::Slice(_)) {
                std::iter::once(&capture.name)
                    .chain(&capture.fields)
                    .map(String::as_str)
                    .collect::<Vec<_>>()
                    .join("$")
            } else {
                format!("__capture_{}", environment.len())
            };
            context
                .projections
                .push((capture.name.clone(), capture.fields.clone(), name.clone()));
            environment.push(Field {
                param: Param {
                    name,
                    ownership: access,
                    ty: capture.ty.clone(),
                    refinement: None,
                    span: capture.first_use,
                },
                value: self.place(&capture.name, &capture.fields, capture.first_use),
                mode: capture.mode,
                materialize: matches!(capture.mode, CaptureMode::Move | CaptureMode::Copy),
            });
        }
        let mut dependencies = Vec::new();
        for name in usage.callbacks {
            let mut b = self.acquire(&name, None, c.origin)?;
            self.release(&name, c.origin)?;
            kind = kind.max(b.callback.kind);
            effects.extend(b.callback.effects.iter().cloned());
            dependencies.push((name.clone(), b.callback.target.clone()));
            for (j, value) in b.values.iter_mut().enumerate() {
                let (_, ty) = &b.callback.argument.captures[j];
                let access = if b.callback.kind == CallableKind::FnOnce
                    && b.callback.storage[j] == Ownership::Own
                {
                    Ownership::Own
                } else {
                    b.callback.invocation[j]
                };
                let mode = match access {
                    Ownership::Copy => CaptureMode::Copy,
                    Ownership::View => CaptureMode::Shared,
                    Ownership::Inout => CaptureMode::Unique,
                    Ownership::Own => CaptureMode::Move,
                };
                if matches!(access, Ownership::View | Ownership::Inout) {
                    if let Some(field) = environment.iter_mut().find(|field| {
                        matches!(field.mode, CaptureMode::Shared | CaptureMode::Unique)
                            && same_place(&field.value, value)
                    }) {
                        if access == Ownership::Inout {
                            field.param.ownership = Ownership::Inout;
                            field.mode = CaptureMode::Unique;
                        }
                        *value = var(&field.param.name, c.origin);
                        b.callback.storage[j] = access;
                        continue;
                    }
                }
                let alias = if matches!(ty, Type::Slice(_)) {
                    format!("{name}$slice{j}")
                } else {
                    format!("__capture_{}", environment.len())
                };
                b.callback.storage[j] = access;
                environment.push(Field {
                    param: Param {
                        name: alias.clone(),
                        ty: ty.clone(),
                        ownership: access,
                        span: c.origin,
                        refinement: None,
                    },
                    value: std::mem::replace(value, var(&alias, c.origin)),
                    mode,
                    materialize: mode == CaptureMode::Move,
                });
            }
            context.forwarded.push((name, b));
        }
        let argument = StaticArg {
            key: plan.key,
            signature,
            captures: environment
                .iter()
                .map(|field| (field.mode, field.param.ty.clone()))
                .collect(),
        };
        effects.sort();
        effects.dedup();
        let mut budget = effects.clone();
        budget.extend(drops);
        budget.sort();
        budget.dedup();
        let definition = crate::mangle::fingerprint(&(
            &plan.body_definition,
            dependencies,
            crate::mangle::closure_source(c),
        ));
        let target = mangle_body(&argument, definition);
        let callback = Callback {
            definition,
            target: target.clone(),
            argument,
            kind,
            invocation: environment
                .iter()
                .map(|field| field.param.ownership)
                .collect(),
            storage: environment
                .iter()
                .map(|field| {
                    if field.mode == CaptureMode::Move {
                        Ownership::Own
                    } else {
                        field.param.ownership
                    }
                })
                .collect(),
            effects: budget,
        };
        if let Some(expected) = expected {
            validate_signature(&callback, expected, c.origin)?;
        }
        let mut params = Vec::with_capacity(environment.len() + c.params.len());
        let mut values = Vec::with_capacity(environment.len());
        for (i, field) in environment.into_iter().enumerate() {
            let value = if let Some(out) = local.as_deref_mut().filter(|_| field.materialize) {
                let slot = format!("{target}_slot_{i}");
                out.push(Stmt {
                    span: c.origin,
                    kind: StmtKind::Let {
                        name: slot.clone(),
                        ownership: if field.mode == CaptureMode::Copy {
                            Ownership::Copy
                        } else {
                            Ownership::Own
                        },
                        ty: field.param.ty.clone(),
                        refinement: None,
                        value: field.value,
                    },
                });
                var(&slot, c.origin)
            } else {
                if let Some(out) = local.as_deref_mut() {
                    if let Some((ty, value)) = field.ghost_value() {
                        out.push(Stmt {
                            span: c.origin,
                            kind: StmtKind::GhostLet {
                                name: format!("{target}_slot_{i}"),
                                ty,
                                value,
                                update: false,
                            },
                        });
                    }
                }
                field.value
            };
            values.push(value);
            params.push(field.param);
        }
        let decl = self.closure_decl(c, &callback, params, effects);
        self.enqueue_body(
            &callback.argument,
            Body {
                local_mut: local.is_some() && kind == CallableKind::FnMut,
                decl,
                context,
                subst: self.subst.clone(),
                depth: self.rec_depth,
                ancestors: self.ancestors.clone(),
            },
        )?;
        Ok(Binding {
            callback,
            values,
            spent: false,
            active: false,
        })
    }

    fn scalar_expression(&self, e: &Expr) -> bool {
        match &e.kind {
            ExprKind::Var(_) | ExprKind::Int(_) | ExprKind::Bool(_) => true,
            ExprKind::BinOp(_, a, b) => self.scalar_expression(a) && self.scalar_expression(b),
            ExprKind::UnOp(_, v) => self.scalar_expression(v),
            ExprKind::Call { callee, args, .. } => {
                word_ast::IntegerTransform::from_name(callee).is_some()
                    && self.lookup_local(callee).is_none()
                    && self.fns.find(callee, &self.crate_name).is_none()
                    && args.iter().all(|arg| self.scalar_expression(arg))
            }
            _ => false,
        }
    }

    fn result_interval(
        &self,
        expr: &Expr,
        known: &HashMap<&str, (i128, i128)>,
    ) -> Option<(i128, i128)> {
        match &expr.kind {
            ExprKind::Int(n) => Some((*n as i128, *n as i128)),
            ExprKind::Var(name) => known.get(name.as_str()).copied(),
            ExprKind::BinOp(op @ (BinOp::Add | BinOp::Sub), lhs, rhs) => {
                if !self.scalar_expression(expr) {
                    return None;
                }
                let (a, b) = self.result_interval(lhs, known)?;
                let (c, d) = self.result_interval(rhs, known)?;
                if *op == BinOp::Add {
                    Some((a.checked_add(c)?, b.checked_add(d)?))
                } else {
                    Some((a.checked_sub(d)?, b.checked_sub(c)?))
                }
            }
            ExprKind::Call { callee, args, .. } if self.lookup_local(callee).is_none() => {
                let index = self.fns.find(callee, &self.crate_name)?;
                let FnRef::Fn(f) = self.fns.items[index].decl else {
                    return None;
                };
                let endpoint = |e: &Expr| match &e.kind {
                    ExprKind::Int(n) => Some((*n as i128, *n as i128)),
                    ExprKind::Var(name) => {
                        let i = f
                            .params
                            .iter()
                            .position(|p| p.name == *name && p.ownership == Ownership::Copy)?;
                        self.result_interval(args.get(i)?, known)
                    }
                    _ => None,
                };
                if let Some(r) = f.ret_refinement.as_ref().and_then(Expr::range_spec) {
                    return Some((
                        endpoint(r.lower)?.0,
                        endpoint(r.upper)?
                            .1
                            .checked_sub(i128::from(!r.upper_closed))?,
                    ));
                }
                let mut lower = None;
                let mut upper = None;
                let mut pending = f.ensures.iter().collect::<Vec<_>>();
                while let Some(e) = pending.pop() {
                    let ExprKind::BinOp(op, lhs, rhs) = &e.kind else {
                        continue;
                    };
                    let ret = |v: &Expr| matches!(&v.kind, ExprKind::Var(n) if n == "ret");
                    match op {
                        BinOp::And => pending.extend([lhs.as_ref(), rhs.as_ref()]),
                        BinOp::Le if ret(rhs) => lower = endpoint(lhs).map(|r| r.0),
                        BinOp::Le if ret(lhs) => upper = endpoint(rhs).map(|r| r.1),
                        BinOp::Ge if ret(lhs) => lower = endpoint(rhs).map(|r| r.0),
                        BinOp::Ge if ret(rhs) => upper = endpoint(lhs).map(|r| r.1),
                        BinOp::Eq if ret(lhs) => return endpoint(rhs),
                        _ => {}
                    }
                }
                Some((lower?, upper?))
            }
            _ => None,
        }
    }

    fn inferred_result<'b>(
        &self,
        body: &'b [Stmt],
        mut known: HashMap<&'b str, (i128, i128)>,
    ) -> Option<CallableRange> {
        let mut lower = i128::MAX;
        let mut upper = i128::MIN;
        for stmt in body {
            match &stmt.kind {
                StmtKind::Let { name, value, .. } | StmtKind::Assign { name, value } => {
                    let interval = self.result_interval(value, &known);
                    if !self.scalar_expression(value) {
                        known.clear();
                    }
                    known.remove(name.as_str());
                    if let Some(r) = interval {
                        known.insert(name, r);
                    }
                }
                StmtKind::Return(expr) => {
                    let (lo, hi) = self.result_interval(expr, &known)?;
                    lower = lower.min(lo);
                    upper = upper.max(hi);
                }
                StmtKind::If {
                    cond,
                    then_body,
                    else_body,
                } if self.scalar_expression(cond) => {
                    for branch in [then_body, else_body] {
                        if !branch.is_empty() {
                            let r = self.inferred_result(branch, known.clone())?;
                            lower = lower.min(r.lower);
                            upper = upper.max(r.upper);
                        }
                    }
                    if [then_body, else_body].iter().any(|branch| {
                        !branch.is_empty()
                            && !matches!(branch.last().map(|s| &s.kind), Some(StmtKind::Return(_)))
                    }) {
                        known.clear();
                    }
                }
                _ => return None,
            }
        }
        (lower <= upper && i64::try_from(lower).is_ok() && i64::try_from(upper).is_ok()).then_some(
            CallableRange {
                lower,
                upper,
                upper_closed: true,
            },
        )
    }

    fn closure_decl(
        &self,
        c: &ClosureExpr,
        callback: &Callback,
        mut params: Vec<Param>,
        effects: Vec<String>,
    ) -> FnDecl {
        let sig = &callback.argument.signature;
        for (p, input) in c.params.iter().zip(&sig.inputs) {
            params.push(Param {
                name: p.name.clone(),
                ownership: input.ownership,
                ty: input.ty.clone(),
                refinement: input
                    .refinement
                    .map(|r| r.predicate(Subject::Param(()), p.origin)),
                span: p.origin,
            });
        }
        let body = match &c.body {
            ClosureBody::Expr(e) => vec![Stmt {
                span: e.span,
                kind: StmtKind::Return(e.clone()),
            }],
            ClosureBody::Block(stmts) => {
                let mut body = stmts.clone();
                if sig.result.ty != Type::Unit {
                    if let Some(Stmt { kind, .. }) = body.last_mut() {
                        if let StmtKind::Expr(e) = kind {
                            *kind = StmtKind::Return(e.clone());
                        }
                    }
                }
                body
            }
        };
        let result = sig.result.refinement.or_else(|| {
            if callback.kind != CallableKind::FnMut || sig.result.ty != Type::I64 {
                return None;
            }
            let known = c
                .params
                .iter()
                .zip(&sig.inputs)
                .filter_map(|(p, input)| {
                    let range = input.refinement?;
                    Some((
                        p.name.as_str(),
                        (
                            range.lower,
                            range.upper.checked_sub(i128::from(!range.upper_closed))?,
                        ),
                    ))
                })
                .collect();
            self.inferred_result(&body, known)
        });
        FnDecl {
            is_pub: false,
            crate_name: self.crate_name.clone(),
            name: callback.target.clone(),
            params,
            ret_ty: sig.result.ty.clone(),
            ret_ownership: Ownership::Copy,
            ret_refinement: result.map(|r| r.predicate(Subject::Return(()), c.origin)),
            effects,
            requires: Vec::new(),
            ensures: Vec::new(),
            decreases: None,
            body,
            type_params: Vec::new(),
            type_bounds: Vec::new(),
            mono_origin: Some(callback.target.clone()),
            method_of: None,
            method_name: None,
            is_lemma: false,
            is_ghost: false,
            is_extern_c: false,
            span: c.origin,
        }
    }

    pub(crate) fn lookup_local(&self, name: &str) -> Option<&Local> {
        self.scopes
            .iter()
            .rev()
            .find_map(|s| s.get(name))
            .map(|s| &s.local)
    }

    fn callback_mut(&mut self, name: &str, span: Span) -> Result<&mut Binding, String> {
        match self
            .scopes
            .iter_mut()
            .rev()
            .find_map(|s| s.get_mut(name))
            .map(|s| &mut s.local)
        {
            Some(Local::Callback(binding)) => Ok(binding),
            _ => Err(Self::error(
                span,
                "E_CLOSURE_INFER",
                "local binding is not callable",
            )),
        }
    }

    fn acquire(
        &mut self,
        name: &str,
        required: Option<CallableKind>,
        span: Span,
    ) -> Result<Binding, String> {
        let probe = self.probes.active;
        let b = self.callback_mut(name, span)?;
        if b.spent {
            return Err(Self::error(
                span,
                "E_CLOSURE_ONCE",
                "FnOnce callback has already been consumed",
            ));
        }
        if b.active {
            return Err(Self::error(
                span,
                "E_CLOSURE_ALIAS",
                "cannot re-enter a mutable callback",
            ));
        }
        let result = b.clone();
        if !probe {
            match required.unwrap_or(b.callback.kind) {
                CallableKind::Fn => {}
                CallableKind::FnMut => b.active = true,
                CallableKind::FnOnce => b.spent = true,
            }
        }
        Ok(result)
    }

    fn release(&mut self, name: &str, span: Span) -> Result<(), String> {
        if !self.probes.active {
            self.callback_mut(name, span)?.active = false;
        }
        Ok(())
    }

    pub(crate) fn bind_closure(&mut self, s: &Stmt, out: &mut Vec<Stmt>) -> Result<bool, String> {
        let StmtKind::Let {
            name,
            ty,
            refinement,
            value,
            ownership,
        } = &s.kind
        else {
            return Ok(false);
        };
        let ExprKind::Closure(c) = &value.kind else {
            return Ok(false);
        };
        if refinement.is_some()
            || *ty != Type::Infer
            || matches!(ownership, Ownership::View | Ownership::Inout)
        {
            return Self::escape(s.span);
        }
        let b = self.make_closure(c, None, Some(out))?;
        self.bind(name, Slot::callback(b));
        Ok(true)
    }

    pub(crate) fn bind_value(&mut self, name: &str, mut slot: Slot) -> String {
        let mut output = name.to_owned();
        if !self.closures.plans.is_empty() && self.lookup_local(name).is_some() {
            output = format!(
                "__shadow_{}_{}_{}_{}",
                self.scopes.len(),
                self.span.line,
                self.span.col,
                name
            );
            slot.local = Local::Shadow(output.clone(), slot.local.borrowed());
        }
        self.bind(name, slot);
        output
    }

    pub(crate) fn projected<'a>(
        &'a self,
        name: &'a str,
        fields: &'a [String],
    ) -> (&'a str, &'a [String]) {
        match self.lookup_local(name) {
            Some(Local::Shadow(alias, _)) => (alias, fields),
            Some(_) => (name, fields),
            None => self
                .closures
                .context
                .projections
                .iter()
                .find(|(root, path, _)| root == name && fields.starts_with(path))
                .map_or((name, fields), |(_, path, alias)| {
                    (alias, &fields[path.len()..])
                }),
        }
    }

    fn place(&self, name: &str, fields: &[String], span: Span) -> Expr {
        let (root, fields) = self.projected(name, fields);
        projection(root, fields, span)
    }

    pub(crate) fn captured_field<'a>(&'a self, e: &Expr) -> Option<&'a str> {
        if self.closures.context.projections.is_empty() {
            return None;
        }
        let mut cur = e;
        let mut path = Vec::new();
        while let ExprKind::FieldAccess(inner, field) = &cur.kind {
            path.push(field);
            cur = inner;
        }
        let ExprKind::Var(name) = &cur.kind else {
            return None;
        };
        if self.lookup_local(name).is_some() {
            return None;
        }
        self.closures
            .context
            .projections
            .iter()
            .find(|(root, fields, _)| root == name && path.iter().rev().copied().eq(fields))
            .map(|(_, _, alias)| alias.as_str())
    }

    pub(crate) fn invoke_callback(
        &mut self,
        name: &str,
        args: &[Expr],
        type_args: &[Type],
        span: Span,
    ) -> Result<Walked, String> {
        let b = self.acquire(name, None, span)?;
        let sig = &b.callback.argument.signature;
        if !type_args.is_empty() || sig.inputs.len() != args.len() {
            return Err(Self::error(
                span,
                "E_MONO_ARITY",
                "invalid static callback argument count",
            ));
        }
        let mut values = b.values;
        for (arg, param) in args.iter().zip(&sig.inputs) {
            values.extend(self.scan(arg, Some(&param.ty))?.expr);
        }
        self.release(name, span)?;
        Ok(Typed {
            expr: Some(ExprKind::Call {
                callee: b.callback.target,
                args: values,
                type_args: Vec::new(),
            }),
            ty: Some(sig.result.ty.clone()),
            template: None,
            weak: false,
        })
    }

    pub(crate) fn emit_owners(&self, functions: &mut Vec<FnDecl>) {
        if !self.closures.bodies.is_empty() {
            for f in functions.iter_mut() {
                if let Some((arg, body)) = self.closures.bodies.get(&f.name) {
                    if body.local_mut {
                        if let Some(post) = capture_postcondition(f, arg.captures.len()) {
                            f.ensures.push(post);
                        }
                    }
                }
                self.closures.sequence_block(&mut f.body);
            }
        }
        for (owner, (target, slots)) in &self.closures.owners {
            let Some(mut f) = functions.iter().find(|f| f.name == *target).cloned() else {
                continue;
            };
            f.name.clone_from(owner);
            f.mono_origin = Some(owner.clone());
            for &i in slots {
                f.params[i].ownership = Ownership::Own;
            }
            let args = f.params.iter().map(|p| var(&p.name, p.span)).collect();
            let call = Expr {
                span: f.span,
                kind: ExprKind::Call {
                    callee: target.clone(),
                    args,
                    type_args: Vec::new(),
                },
            };
            f.body = vec![Stmt {
                span: f.span,
                kind: StmtKind::Return(call),
            }];
            functions.push(f);
        }
    }

    pub(crate) fn specialize_callbacks(
        &mut self,
        f: &FnDecl,
        callbacks: Specialization,
    ) -> Result<FnDecl, String> {
        let mut out = f.clone();
        out.is_pub = false;
        out.params.clear();
        let mut iter = callbacks.into_iter().peekable();
        for (i, p) in f.params.iter().enumerate() {
            if !iter.peek().is_some_and(|(index, _)| *index == i) {
                out.params.push(p.clone());
                continue;
            }
            let (_, callback) = iter.next().unwrap();
            let mut values = Vec::new();
            for (j, (_, ty)) in callback.argument.captures.iter().enumerate() {
                let name = if matches!(ty, Type::Slice(_)) {
                    format!("{}$slice{j}", p.name)
                } else {
                    format!("__env_{i}_{j}")
                };
                values.push(var(&name, p.span));
                out.params.push(Param {
                    name,
                    ownership: callback.storage[j],
                    ty: ty.clone(),
                    refinement: None,
                    span: p.span,
                });
            }
            self.bind(
                &p.name,
                Slot::callback(Binding {
                    callback,
                    values,
                    spent: false,
                    active: false,
                }),
            );
        }
        Ok(out)
    }

    fn adapt_ranges(
        &mut self,
        callback: &mut Callback,
        required: &CallableBound,
        span: Span,
    ) -> Result<(), String> {
        let sig = &mut callback.argument.signature;
        if sig.result.refinement.is_none() {
            sig.result.refinement = required.result.refinement;
        }
        validate_signature(callback, required, span)?;
        for (input, expected) in callback
            .argument
            .signature
            .inputs
            .iter_mut()
            .zip(&required.inputs)
        {
            input.refinement = expected.refinement;
        }
        if self.probes.active {
            return Ok(());
        }
        let (original, body) =
            self.closures.bodies.get(&callback.target).ok_or_else(|| {
                Self::error(span, "E_CLOSURE_INFER", "missing callback definition")
            })?;
        if *original == callback.argument {
            return Ok(());
        }
        let mut specialized = body.as_ref().clone();
        callback.target = mangle_body(&callback.argument, callback.definition);
        let f = &mut specialized.decl;
        f.name.clone_from(&callback.target);
        f.mono_origin = Some(callback.target.clone());
        let sig = &callback.argument.signature;
        for (param, input) in f.params[callback.argument.captures.len()..]
            .iter_mut()
            .zip(&sig.inputs)
        {
            param.refinement = input
                .refinement
                .map(|r| r.predicate(Subject::Param(()), param.span));
        }
        f.ret_refinement = sig
            .result
            .refinement
            .map(|r| r.predicate(Subject::Return(()), f.span));
        self.enqueue_body(&callback.argument, specialized)
    }

    fn signature_of(&mut self, e: &Expr) -> Result<CallableBound, String> {
        match &e.kind {
            ExprKind::Closure(c) => {
                let plan = self.plan(c)?;
                self.concrete_signature(
                    &plan.signature,
                    &self.subst.clone(),
                    &self.crate_name.clone(),
                )
            }
            ExprKind::Var(name) => Ok(self
                .callback_mut(name, e.span)?
                .callback
                .argument
                .signature
                .clone()),
            _ => Self::escape(e.span),
        }
    }

    pub(crate) fn static_call(
        &mut self,
        index: usize,
        args: &[Expr],
        explicit: &[Type],
        expected: Option<&Type>,
        span: Span,
    ) -> Result<Walked, String> {
        let FnRef::Fn(f) = self.fns.items[index].decl else {
            return Self::escape(span);
        };
        if f.crate_name != self.crate_name && !f.is_pub {
            return Err(Self::error(
                span,
                "E_PRIVATE_ACCESS",
                "cannot specialize a private callback template from another crate",
            ));
        }
        let mut goal = Goal {
            what: format!("function '{}'", f.name),
            params: ordinary_params(f),
            ret: f.ret_ty.clone(),
            crate_name: f.crate_name.clone(),
            args: Vec::new(),
            explicit,
            span,
        };
        let mut constraints = Vec::new();
        let mut sites = Vec::new();
        for (i, (p, arg)) in f.params.iter().zip(args).enumerate() {
            let Some(required) = (match &p.ty {
                Type::TypeParam(name) => bound(f, name),
                _ => None,
            }) else {
                goal.args.push((p.ty.clone(), arg));
                continue;
            };
            let actual = self.signature_of(arg)?;
            for (input, actual) in required.inputs.iter().zip(actual.inputs) {
                constraints.push((input.ty.clone(), actual.ty));
            }
            constraints.push((required.result.ty.clone(), actual.result.ty));
            sites.push((i, required));
        }
        if sites.is_empty() || !crate::subst::all_bound(&f.ret_ty, &|p| bound(f, p).is_none()) {
            return Self::escape(span);
        }
        let solved = self.solve_with_callbacks(&goal, expected, &constraints)?;
        let subst = zip_subst(&goal.params, &solved.type_args);
        let ret = self.concretize(&f.ret_ty, &subst, &f.crate_name)?;
        let mut callbacks = Vec::new();
        let mut ordinary = solved.values.into_iter();
        let mut values = Vec::new();
        let mut sites = sites.into_iter().peekable();
        let mut borrowed = Vec::new();
        let mut owned = Vec::new();
        for (i, arg) in args.iter().enumerate() {
            if !sites.peek().is_some_and(|(pos, _)| *pos == i) {
                values.extend(ordinary.next());
                continue;
            }
            let (_, required) = sites.next().unwrap();
            let required = self.concrete_signature(required, &subst, &f.crate_name)?;
            let mut b = match &arg.kind {
                ExprKind::Closure(c) => self.make_closure(c, Some(&required), None)?,
                ExprKind::Var(name) => {
                    let mut b = self.acquire(name, Some(required.kind), arg.span)?;
                    borrowed.push(name);
                    for (j, (mode, _)) in b.callback.argument.captures.iter().enumerate() {
                        if *mode == CaptureMode::Move
                            && required.kind == CallableKind::FnOnce
                            && b.callback.storage[j] != Ownership::View
                            && b.callback.storage[j] != Ownership::Inout
                        {
                            b.callback.storage[j] = Ownership::Own;
                        } else {
                            b.callback.storage[j] = b.callback.invocation[j];
                        }
                    }
                    b
                }
                _ => return Self::escape(arg.span),
            };
            self.adapt_ranges(&mut b.callback, &required, arg.span)?;
            b.callback.kind = required.kind;
            if required.kind != CallableKind::FnOnce {
                for (j, access) in b.callback.storage.iter_mut().enumerate() {
                    if *access == Ownership::Own && b.callback.invocation[j] != Ownership::Own {
                        owned.push(values.len() + j);
                        *access = b.callback.invocation[j];
                    }
                }
            }
            values.extend(b.values);
            callbacks.push((i, b.callback));
        }
        for name in borrowed {
            self.release(name, span)?;
        }
        self.span = span;
        let expr = if self.probes.active {
            None
        } else {
            let name = self.fn_instance(index, solved.type_args, callbacks)?;
            let callee = if owned.is_empty() {
                name
            } else {
                let owner = format!(
                    "__owner__g_{:016x}",
                    crate::mangle::fingerprint(&(&name, &owned))
                );
                self.closures.owners.insert(owner.clone(), (name, owned));
                owner
            };
            Some(ExprKind::Call {
                callee,
                args: values,
                type_args: Vec::new(),
            })
        };
        Ok(Typed {
            expr,
            ty: Some(ret),
            template: solved.template,
            weak: solved.flexible && mentions_params(&goal.ret),
        })
    }
}

#[derive(Clone, Default)]
pub(crate) enum Local {
    #[default]
    Plain,
    Borrowed(Ownership),
    Shadow(String, Option<Ownership>),
    Callback(Box<Binding>),
}

impl Local {
    fn borrowed(&self) -> Option<Ownership> {
        match self {
            Self::Borrowed(ownership) => Some(*ownership),
            Self::Shadow(_, borrowed) => *borrowed,
            _ => None,
        }
    }

    pub(crate) fn parameter(ownership: Ownership) -> Self {
        match ownership {
            Ownership::View | Ownership::Inout => Self::Borrowed(ownership),
            _ => Self::Plain,
        }
    }
}

impl Slot {
    pub(crate) fn callback(binding: Binding) -> Self {
        Self {
            local: Local::Callback(Box::new(binding)),
            ..Self::default()
        }
    }
}

pub(crate) fn merge_spent(target: &mut [HashMap<String, Slot>], branch: &[HashMap<String, Slot>]) {
    for (to, from) in target.iter_mut().zip(branch) {
        for (name, slot) in to {
            if let (Local::Callback(a), Some(Local::Callback(b))) =
                (&mut slot.local, from.get(name).map(|s| &s.local))
            {
                a.spent |= b.spent;
            }
        }
    }
}

pub(crate) fn check_loop(
    entry: &[HashMap<String, Slot>],
    exit: &[HashMap<String, Slot>],
    span: Span,
) -> Result<(), String> {
    for (before, after) in entry.iter().zip(exit) {
        for (name, slot) in before {
            if let (Local::Callback(a), Some(Local::Callback(b))) =
                (&slot.local, after.get(name).map(|s| &s.local))
            {
                if !a.spent && b.spent {
                    return Err(Mono::error(
                        span,
                        "E_CLOSURE_ONCE",
                        "loop may consume FnOnce more than once",
                    ));
                }
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use word_ast::{BinOp, ExprKind, StmtKind};
    use word_parse::{lexer::tokenize, parser::Parser};

    #[test]
    fn mutable_capture_short_circuit_keeps_the_rhs_conditional() {
        for (op, expected) in [("||", BinOp::Or), ("&&", BinOp::And)] {
            let src = format!("fn main()->i64 {{let n = 5; let add = |d:i64| {{n = n +% d; ret n;}}; if add(4) == 9 {op} n == 9 {{ret 1;}} ret 0;}}");
            let program = Parser::new(tokenize(&src).unwrap())
                .parse_program_raw()
                .unwrap();
            let program = crate::elaborate_program(&program).unwrap();
            let main = program.functions.iter().find(|f| f.name == "main").unwrap();
            let (binding, cond) = main
                .body
                .windows(2)
                .find_map(|pair| match (&pair[0].kind, &pair[1].kind) {
                    (StmtKind::Let { name, value, .. }, StmtKind::If { cond, .. })
                        if matches!(&value.kind, ExprKind::BinOp(BinOp::Eq, lhs, _) if matches!(lhs.kind, ExprKind::Call { .. })) =>
                    {
                        Some((name, cond))
                    }
                    _ => None,
                })
                .unwrap();
            let ExprKind::BinOp(actual, lhs, rhs) = &cond.kind else {
                panic!()
            };
            assert_eq!(*actual, expected);
            assert!(matches!(&lhs.kind, ExprKind::Var(name) if name == binding));
            assert!(
                matches!(&rhs.kind, ExprKind::BinOp(BinOp::Eq, lhs, _) if matches!(&lhs.kind, ExprKind::Var(name) if name == "n"))
            );
        }
    }
}
