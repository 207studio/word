use crate::{confirm::Model, facts::Facts};
use std::collections::BTreeMap;
use word_ast::*;
use word_smt::LinExpr;

pub(crate) fn inputs(f: &FnDecl, facts: &Facts, proposal: &Model) -> Vec<Model> {
    let mut values = vec![Model::new(); 6];
    for param in &f.params {
        let key = &param.name;
        let (lo, hi) = crate::interval::extract_lin_bounds(facts, &LinExpr::var(key))
            .or_else(|| param.ty.int_bounds())
            .unwrap_or((0, 1));
        if lo > hi {
            return Vec::new();
        }
        for (model, n) in values
            .iter_mut()
            .zip([0, 1, 2, *proposal.get(key).unwrap_or(&0), lo, hi])
        {
            model.insert(key.clone(), n.clamp(lo, hi));
        }
    }
    values.dedup();
    values
}

pub(crate) fn eval(e: &Expr, vars: &Model) -> Option<i128> {
    eval_with(e, vars, &BTreeMap::new(), &|_| false, &mut |_, _, _| None)
}

pub(crate) fn return_value(f: &FnDecl, model: &Model) -> Option<i128> {
    let [Stmt {
        kind: StmtKind::Return(value),
        ..
    }] = f.body.as_slice()
    else {
        return None;
    };
    if f.params.iter().any(|p| p.ownership == Ownership::Inout) {
        return None;
    }
    let mut inputs = model.clone();
    inputs.remove("ret");
    eval(value, &inputs).filter(|v| fits(*v, &f.ret_ty))
}

pub(crate) fn violates_return_bound(f: &FnDecl, required: &Expr, model: &Model) -> bool {
    fn bound(expr: &Expr) -> Option<BinOp> {
        let ExprKind::BinOp(op, left, right) = &expr.kind else {
            return None;
        };
        if !matches!(&left.kind, ExprKind::Var(name) if name == "ret") {
            return None;
        }
        right.pattern_integer()?;
        matches!(op, BinOp::Le | BinOp::Lt | BinOp::Ge | BinOp::Gt).then_some(*op)
    }
    bound(required).is_some_and(|op| {
        f.ret_ty.is_integer()
            && eval(required, model) == Some(0)
            && f.ensures
                .iter()
                .any(|e| bound(e) == Some(op) && eval(e, model) == Some(1))
    })
}

fn replay_type(e: &Expr, types: &BTreeMap<String, Type>) -> Option<Type> {
    let ty = |x| replay_type(x, types);
    match &e.kind {
        ExprKind::Var(name) => types.get(name).cloned(),
        ExprKind::Index(base, _) => match ty(base)? {
            Type::Array(elem, _) | Type::Slice(elem) => Some(*elem),
            _ => None,
        },
        ExprKind::Call { callee, args, .. } => {
            if !matches!(callee.as_str(), "min" | "max") {
                crate::numeric::wrapping_op(callee)?;
            }
            let [a, b] = args.as_slice() else { return None };
            crate::numeric::wrapping_type((a, ty(a)?), (b, ty(b)?))
        }
        ExprKind::Int(_) => Some(Type::I64),
        ExprKind::Bool(_) | ExprKind::UnOp(UnOp::Not, _) => Some(Type::Bool),
        ExprKind::UnOp(UnOp::Neg, x) => ty(x),
        ExprKind::BinOp(op, _, _) if crate::numeric::is_comparison(*op) => Some(Type::Bool),
        ExprKind::BinOp(BinOp::Shr | BinOp::Shl, x, _) => ty(x),
        ExprKind::BinOp(_, a, b) => crate::numeric::wrapping_type((a, ty(a)?), (b, ty(b)?)),
        _ => None,
    }
}

fn fits(value: i128, ty: &Type) -> bool {
    ty.int_bounds()
        .is_some_and(|(lo, hi)| (lo..=hi).contains(&value))
        || *ty == Type::Bool && matches!(value, 0 | 1)
}

fn eval_with(
    e: &Expr,
    vars: &Model,
    types: &BTreeMap<String, Type>,
    builtin: &dyn Fn(&str) -> bool,
    read: &mut impl FnMut(&Expr, &str, i128) -> Option<i128>,
) -> Option<i128> {
    let mut get = |x| eval_with(x, vars, types, builtin, read);
    let value = match &e.kind {
        ExprKind::Var(v) => *vars.get(v)?,
        ExprKind::FieldAccess(..) if types.is_empty() => {
            *vars.get(&crate::summary::field_path(e)?)?
        }
        ExprKind::Index(base, at) => {
            let ExprKind::Var(name) = &base.kind else {
                return None;
            };
            let index = get(at)?;
            read(e, name, index)?
        }
        ExprKind::Call { callee, args, .. } if builtin(callee) => {
            let [a, b] = args.as_slice() else { return None };
            let ty = replay_type(e, types)?;
            if let Some(op) = crate::numeric::wrapping_op(callee) {
                crate::numeric::fixed_width(op, get(a)?, get(b)?, &ty)?
            } else {
                crate::numeric::fold_builtin(callee, get(a)?, get(b)?, &ty)?
            }
        }
        ExprKind::Int(n) => i128::from(*n),
        ExprKind::Bool(b) => i128::from(*b),
        ExprKind::UnOp(UnOp::Neg, x) => get(x)?.checked_neg()?,
        ExprKind::UnOp(UnOp::Not, x) => i128::from(get(x)? == 0),
        ExprKind::BinOp(op, l, r) => {
            let a = get(l)?;
            match op {
                BinOp::And => i128::from(a != 0 && get(r)? != 0),
                BinOp::Or => i128::from(a != 0 || get(r)? != 0),
                BinOp::Add => a.checked_add(get(r)?)?,
                BinOp::Sub => a.checked_sub(get(r)?)?,
                BinOp::Eq => i128::from(a == get(r)?),
                BinOp::Ne => i128::from(a != get(r)?),
                BinOp::Gt => i128::from(a > get(r)?),
                BinOp::Lt => i128::from(a < get(r)?),
                BinOp::Ge => i128::from(a >= get(r)?),
                BinOp::Le => i128::from(a <= get(r)?),
                _ => {
                    let ty = if types.is_empty() {
                        Type::I64
                    } else {
                        replay_type(e, types)?
                    };
                    crate::confirm::apply(*op, a, get(r)?, &ty)?
                }
            }
        }
        _ => return None,
    };
    if types.is_empty() {
        i64::try_from(value).ok().map(i128::from)
    } else {
        fits(value, &replay_type(e, types)?).then_some(value)
    }
}

enum Flow {
    Next,
    Break,
    Return(Span, i128),
    ReturnEnum(Span, (String, Model)),
    Failed(Model),
    AtCall,
}

struct Replay<'a> {
    vars: Model,
    types: BTreeMap<String, Type>,
    remaining: usize,
    target: &'a Span,
    steps: usize,
    sequences: BTreeMap<String, Vec<i128>>,
    enums: BTreeMap<String, (String, Model)>,
    failed_access: Option<Model>,
    has_views: bool,
    builtin: &'a dyn Fn(&str) -> bool,
    calls: Option<&'a crate::hir_view::HirView<'a>>,
    owner: &'a str,
}

pub(crate) fn array_bounds(index: i128, len: usize) -> Model {
    Model::from([
        (stringify!(index).into(), index),
        (stringify!(len).into(), len as i128),
    ])
}

fn index_witness(expr: &Expr, index: i128, len: usize, vars: &Model) -> Model {
    match &expr.kind {
        ExprKind::Var(key) => Model::from([(key.clone(), index)]),
        _ if expr.pattern_integer().is_some() => array_bounds(index, len),
        _ => vars.clone(),
    }
}

impl Replay<'_> {
    fn invoke(&mut self, callee: &str, args: &[Expr]) -> Option<()> {
        let sig = self.calls?.sig_named(self.owner, callee)?;
        if !is_closure_body_name(&sig.name) || sig.ret_ty != Type::Unit {
            return None;
        }
        let mut nested = self.call_frame(&sig, args)?;
        if !matches!(nested.block(&sig.body)?, Flow::Next) {
            return None;
        }
        self.steps = nested.steps;
        self.remaining = nested.remaining;
        for (p, arg) in sig.params.iter().zip(args) {
            if p.ownership == Ownership::Inout {
                let ExprKind::Var(name) = &arg.kind else {
                    return None;
                };
                *self.vars.get_mut(name)? = *nested.vars.get(&p.name)?;
            }
        }
        Some(())
    }

    fn call_frame(&mut self, sig: &FnDecl, args: &[Expr]) -> Option<Self> {
        if !sig.effects.is_empty() || !sig.requires.is_empty() || sig.params.len() != args.len() {
            return None;
        }
        let mut inputs = Model::new();
        let mut types = BTreeMap::new();
        for (p, arg) in sig.params.iter().zip(args) {
            let n = self.value(arg)?;
            if !fits(n, &p.ty) {
                return None;
            }
            if let Some(r) = &p.refinement {
                let (lo, hi) = crate::summary::fixed_range(Some(r))?;
                if !(lo..=hi).contains(&n) {
                    return None;
                }
            }
            inputs.insert(p.name.clone(), n);
            types.insert(p.name.clone(), p.ty.clone());
        }
        Some(Self {
            vars: inputs,
            types,
            remaining: self.remaining,
            target: self.target,
            steps: self.steps,
            sequences: BTreeMap::new(),
            enums: BTreeMap::new(),
            failed_access: None,
            has_views: false,
            builtin: self.builtin,
            calls: None,
            owner: self.owner,
        })
    }

    fn value(&mut self, expr: &Expr) -> Option<i128> {
        eval_with(
            expr,
            &self.vars,
            &self.types,
            self.builtin,
            &mut |at, name, index| {
                let seq = self.sequences.get(name)?;
                let value = usize::try_from(index).ok().and_then(|i| seq.get(i));
                if value.is_none() && at.span == *self.target {
                    let ExprKind::Index(_, idx) = &at.kind else {
                        return None;
                    };
                    self.failed_access = Some(index_witness(idx, index, seq.len(), &self.vars));
                }
                value.copied()
            },
        )
    }

    fn constructor(&mut self, expr: &Expr) -> Option<(String, Model)> {
        if let ExprKind::Var(name) = &expr.kind {
            return self.enums.get(name).cloned();
        }
        if let ExprKind::Call { callee, args, .. } = &expr.kind {
            let sig = self.calls?.sig_named(self.owner, callee)?;
            let [Stmt {
                kind: StmtKind::Return(value),
                ..
            }] = sig.body.as_slice()
            else {
                return None;
            };
            if sig.crate_name != self.owner
                || !matches!(value.kind, ExprKind::EnumVariant { .. })
                || sig.params.iter().any(|p| p.ownership == Ownership::Inout)
            {
                return None;
            }
            return self.call_frame(&sig, args)?.constructor(value);
        }
        let ExprKind::EnumVariant {
            enum_name,
            variant,
            payload,
            ..
        } = &expr.kind
        else {
            return None;
        };
        let mut values = Model::new();
        if let Some(arg) = payload {
            match &arg.kind {
                ExprKind::StructLit { name, fields, .. }
                    if tuple_arity(name) == Some(fields.len()) =>
                {
                    for (field, value) in fields {
                        values.insert(field.clone(), self.value(value)?);
                    }
                }
                ExprKind::Unit => {}
                _ => {
                    values.insert("0".into(), self.value(arg)?);
                }
            }
        }
        Some((format!("{enum_name}::{variant}"), values))
    }

    fn enum_comparison(&mut self, predicate: &Expr) -> Option<bool> {
        let ExprKind::BinOp(op @ (BinOp::Eq | BinOp::Ne), a, b) = &predicate.kind else {
            return None;
        };
        let same = self.constructor(a)? == self.constructor(b)?;
        Some(same == (*op == BinOp::Eq))
    }

    fn bind_enum(&mut self, name: &str, value: (String, Model)) {
        for (key, n) in &value.1 {
            self.vars.insert(format!("{name}.{key}"), *n);
        }
        self.enums.insert(name.to_owned(), value);
    }

    fn sequence(&self, expr: &Expr) -> Option<Vec<i128>> {
        match &expr.kind {
            ExprKind::ArrayLit(items) if items.len() <= 512 => {
                items.iter().map(|e| eval(e, &self.vars)).collect()
            }
            ExprKind::ArrayRepeat(item, n) if *n <= 512 => Some(vec![eval(item, &self.vars)?; *n]),
            ExprKind::Call { callee, args, .. } if (self.builtin)(callee) => {
                let [base, start, end] = args.as_slice() else {
                    return None;
                };
                let ExprKind::Var(name) = &base.kind else {
                    return None;
                };
                let lo = usize::try_from(eval(start, &self.vars)?).ok()?;
                let bound = usize::try_from(eval(end, &self.vars)?).ok()?;
                let hi = match callee.as_str() {
                    "slice.from_array" => lo.checked_add(bound)?,
                    "slice.sub" | "slice.subslice" => bound,
                    _ => return None,
                };
                Some(self.sequences.get(name)?.get(lo..hi)?.to_vec())
            }
            _ => None,
        }
    }

    fn block(&mut self, stmts: &[Stmt]) -> Option<Flow> {
        let mut locals = Vec::new();
        for stmt in stmts {
            self.steps = self.steps.checked_sub(1)?;
            if self.calls.is_some() {
                if let StmtKind::Expr(e) | StmtKind::Return(e) | StmtKind::Let { value: e, .. } =
                    &stmt.kind
                {
                    if let ExprKind::Call { callee, args, .. } = &e.kind {
                        if e.span == *self.target {
                            return Some(Flow::AtCall);
                        }
                        if callee == "assert" && (self.builtin)(callee) {
                            let [condition] = args.as_slice() else {
                                return None;
                            };
                            if self.value(condition)? != 1 {
                                return None;
                            }
                            continue;
                        }
                        if matches!(stmt.kind, StmtKind::Expr(_)) && is_closure_body_name(callee) {
                            self.invoke(callee, args)?;
                            continue;
                        }
                    }
                }
            }
            match &stmt.kind {
                StmtKind::Let {
                    name,
                    value,
                    ty,
                    refinement: None,
                    ..
                } if !self.vars.contains_key(name)
                    && !self.sequences.contains_key(name)
                    && !self.enums.contains_key(name) =>
                {
                    if let Some(ctor) = self.constructor(value) {
                        self.bind_enum(name, ctor);
                    } else if let Some(seq) = self.sequence(value) {
                        match ty {
                            Type::Infer => {}
                            Type::Array(elem, _) | Type::Slice(elem) if **elem == Type::I64 => {}
                            _ => return None,
                        }
                        self.has_views |= matches!(value.kind, ExprKind::Call { .. });
                        let elem = if let Type::Infer = ty {
                            match &value.kind {
                                ExprKind::ArrayLit(items) => {
                                    replay_type(items.first()?, &self.types)?
                                }
                                ExprKind::ArrayRepeat(item, _) => replay_type(item, &self.types)?,
                                ExprKind::Call { args, .. } => {
                                    match replay_type(args.first()?, &self.types)? {
                                        Type::Array(elem, _) | Type::Slice(elem) => *elem,
                                        _ => return None,
                                    }
                                }
                                _ => return None,
                            }
                        } else {
                            Type::I64
                        };
                        self.types
                            .insert(name.clone(), Type::Array(Box::new(elem), seq.len()));
                        self.sequences.insert(name.clone(), seq);
                    } else if ty.is_integer() || matches!(ty, Type::Bool | Type::Infer) {
                        let n = self.value(value)?;
                        let ty = if *ty == Type::Infer {
                            replay_type(value, &self.types)?
                        } else {
                            ty.clone()
                        };
                        if !fits(n, &ty) {
                            return None;
                        }
                        self.types.insert(name.clone(), ty);
                        self.vars.insert(name.clone(), n);
                    } else {
                        return None;
                    }
                    locals.push(name);
                }
                StmtKind::Expr(e) => {
                    self.value(e)?;
                }
                StmtKind::Assign { name, value } => {
                    let n = self.value(value)?;
                    if !fits(n, self.types.get(name)?) {
                        return None;
                    }
                    *self.vars.get_mut(name)? = n;
                }
                StmtKind::IndexAssign {
                    array,
                    index,
                    value,
                    fields,
                } if fields.is_empty() && !self.has_views => {
                    let at = self.value(index)?;
                    let rhs = self.value(value)?;
                    let seq = self.sequences.get_mut(array)?;
                    let len = seq.len();
                    let Some(slot) = usize::try_from(at).ok().and_then(|i| seq.get_mut(i)) else {
                        if stmt.span == *self.target {
                            self.failed_access = Some(index_witness(index, at, len, &self.vars));
                        }
                        return None;
                    };
                    let Type::Array(elem, _) = self.types.get(array)? else {
                        return None;
                    };
                    if !fits(rhs, elem) {
                        return None;
                    }
                    *slot = rhs;
                }
                StmtKind::If {
                    cond,
                    then_body,
                    else_body,
                } => {
                    let branch = if self.value(cond)? != 0 {
                        then_body
                    } else {
                        else_body
                    };
                    match self.block(branch)? {
                        Flow::Next => {}
                        exit => return Some(exit),
                    }
                }
                StmtKind::Break => return Some(Flow::Break),
                StmtKind::While {
                    test_prefix,
                    cond,
                    body,
                    invariants,
                    ..
                } if test_prefix.is_empty() => {
                    while self.value(cond)? != 0 {
                        self.remaining = self.remaining.checked_sub(1)?;
                        let inv = invariants.iter().find(|inv| inv.span == *self.target);
                        let before = inv.map(|_| self.vars.clone());
                        match self.block(body)? {
                            Flow::Break => break,
                            Flow::Next => {}
                            exit => return Some(exit),
                        }
                        if let Some(inv) = inv {
                            if self.value(inv)? == 0 {
                                return Some(Flow::Failed(before?));
                            }
                        }
                    }
                }
                StmtKind::Return(e) => {
                    if let Some(value) = self.constructor(e) {
                        return Some(Flow::ReturnEnum(stmt.span, value));
                    }
                    return Some(Flow::Return(stmt.span, self.value(e)?));
                }
                _ => return None,
            }
        }
        for name in locals {
            self.vars.remove(name);
            self.types.remove(name);
            self.sequences.remove(name);
            if let Some((_, fields)) = self.enums.remove(name) {
                for key in fields.keys() {
                    self.vars.remove(&format!("{name}.{key}"));
                }
            }
        }
        Some(Flow::Next)
    }
}

pub(crate) fn calls_closure(f: &FnDecl) -> bool {
    let mut blocks = vec![f.body.as_slice()];
    let mut pending = Vec::new();
    while let Some(block) = blocks.pop() {
        for stmt in block {
            blocks.extend(word_cap::items::child_blocks(stmt));
            word_cap::items::for_each_stmt_expr(stmt, &mut |e| pending.push(e));
            while let Some(e) = pending.pop() {
                if matches!(&e.kind, ExprKind::Call { callee, .. } if is_closure_body_name(callee))
                {
                    return true;
                }
                pending.extend(crate::own::children(e));
            }
        }
    }
    false
}

pub(crate) fn check_call(
    view: &crate::hir_view::HirView<'_>,
    f: &FnDecl,
    span: &Span,
    binding: &crate::smt_bridge::WitnessBinding<'_>,
    candidate: &Model,
) -> Option<Result<Model, ()>> {
    use crate::smt_bridge::WitnessBinding;
    let target = match binding {
        WitnessBinding::Predicate(_) => span,
        WitnessBinding::Precondition(call, _) | WitnessBinding::Arguments(call) => {
            &call.cx.expr.span
        }
        _ => return None,
    };
    let mut run = Replay {
        vars: Model::new(),
        types: BTreeMap::new(),
        remaining: 8,
        target,
        steps: 512,
        sequences: BTreeMap::new(),
        enums: BTreeMap::new(),
        failed_access: None,
        has_views: false,
        builtin: &|name| view.sig_named(&f.crate_name, name).is_none(),
        calls: Some(view),
        owner: &f.crate_name,
    };
    for p in &f.params {
        let n = *candidate.get(&p.name)?;
        if let Some(range) = &p.refinement {
            let (lo, hi) = crate::summary::fixed_range(Some(range))?;
            if !(lo..=hi).contains(&n) {
                return Some(Err(()));
            }
        }
        if !fits(n, &p.ty) || p.ownership == Ownership::Inout {
            return None;
        }
        run.vars.insert(p.name.clone(), n);
        run.types.insert(p.name.clone(), p.ty.clone());
    }
    for req in &f.requires {
        if run.value(req)? == 0 {
            return Some(Err(()));
        }
    }
    if !matches!(run.block(&f.body)?, Flow::AtCall) {
        return Some(Err(()));
    }
    let failed = match binding {
        WitnessBinding::Predicate(assertion) => match run.enum_comparison(assertion) {
            Some(holds) => !holds,
            None => run.value(assertion)? == 0,
        },
        WitnessBinding::Precondition(call, _) | WitnessBinding::Arguments(call) => {
            let mut args = Model::new();
            for (p, e) in call.sig.params.iter().zip(call.cx.args) {
                if let (Type::Slice(elem), ExprKind::Str(text)) = (&p.ty, &e.kind) {
                    if **elem == Type::U8 {
                        args.insert(format!("{}.len", p.name), text.len() as i128);
                        continue;
                    }
                }
                args.insert(p.name.clone(), run.value(e)?);
            }
            let failed = if let WitnessBinding::Precondition(_, req) = binding {
                eval(req, &args)? == 0
            } else {
                let index = call.cx.args.iter().position(|e| e.span == *span)?;
                let param = &call.sig.params[index];
                let (lo, hi) = crate::summary::fixed_range(param.refinement.as_ref())?;
                !(lo..=hi).contains(args.get(&param.name)?)
            };
            for (name, value) in args {
                let key = if run.vars.get(&name).is_some_and(|old| *old != value) {
                    format!("{}::{name}", call.cx.callee)
                } else {
                    name
                };
                run.vars.insert(key, value);
            }
            failed
        }
        _ => return None,
    };
    Some(if failed { Ok(run.vars) } else { Err(()) })
}

pub(crate) fn replay(
    f: &FnDecl,
    facts: &Facts,
    model: &Model,
    span: &Span,
    code: &str,
    predicate: Option<&Expr>,
    builtin: &dyn Fn(&str) -> bool,
) -> Option<Model> {
    let bounds = matches!(code, "E_BOUNDS_UNPROVEN" | "E_SLICE_BOUNDS");
    if !bounds && !matches!(code, "E_POSTCOND_FAIL" | "E_LOOP_INV_PRESERVE")
        || f.params.iter().any(|p| {
            p.refinement.as_ref().is_some_and(|r| !p.ty.is_integer() || crate::summary::fixed_range(Some(r)).is_none())
                || !(bounds && matches!(&p.ty, Type::Array(elem, n) if *n <= 512 && (elem.is_integer() || **elem == Type::Bool))
                    || p.ownership != Ownership::Inout && (p.ty.is_integer() || p.ty == Type::Bool))
        })
    {
        return None;
    }
    let mut candidates = inputs(f, facts, model);
    if code == "E_POSTCOND_FAIL" && matches!(f.ret_ty, Type::Enum(_)) {
        candidates.push(
            f.params
                .iter()
                .enumerate()
                .map(|(i, p)| (p.name.clone(), i as i128))
                .collect(),
        );
    }
    candidates.into_iter().find_map(|mut entry| {
        let mut sequences = BTreeMap::new();
        for p in &f.params {
            if !matches!(p.ty, Type::Array(..)) && !fits(*entry.get(&p.name)?, &p.ty) {
                return None;
            }
            if let Some(range) = &p.refinement {
                let (lo, hi) = crate::summary::fixed_range(Some(range))?;
                if !(lo..=hi).contains(entry.get(&p.name)?) {
                    return None;
                }
            }
            if let Type::Array(_, n) = p.ty {
                entry.remove(&p.name);
                sequences.insert(p.name.clone(), vec![0; n]);
            }
        }
        let mut run = Replay {
            vars: entry.clone(),
            types: f
                .params
                .iter()
                .map(|p| (p.name.clone(), p.ty.clone()))
                .collect(),
            remaining: if bounds { 16 } else { 8 },
            sequences,
            has_views: false,
            enums: BTreeMap::new(),
            failed_access: None,
            builtin,
            calls: None,
            owner: &f.crate_name,
            target: span,
            steps: 512,
        };
        if !f.requires.iter().all(|req| run.value(req) == Some(1)) {
            return None;
        }
        let mut values = match run.block(&f.body) {
            None if bounds => {
                let mut witness = run.failed_access?;
                for (key, n) in &entry {
                    witness.entry(key.clone()).or_insert(*n);
                }
                witness
            }
            Some(Flow::ReturnEnum(at, actual)) if at == *span && code == "E_POSTCOND_FAIL" => {
                run.vars = entry.clone();
                run.bind_enum("ret", actual);
                if run.enum_comparison(predicate?)? {
                    return None;
                }
                run.vars
            }
            Some(Flow::Return(at, v)) if at == *span && code == "E_POSTCOND_FAIL" => {
                let mut scope = entry.clone();
                scope.insert("ret".into(), v);
                run.types.insert("ret".into(), f.ret_ty.clone());
                if eval_with(predicate?, &scope, &run.types, builtin, &mut |_, _, _| None)? != 0 {
                    return None;
                }
                run.vars.insert("ret".into(), v);
                run.vars
            }
            Some(Flow::Failed(before)) if code == "E_LOOP_INV_PRESERVE" => before,
            _ => return None,
        };
        for (key, n) in entry {
            if values.get(&key) != Some(&n) {
                values.insert(format!("old({key})"), n);
            }
        }
        Some(values)
    })
}

#[test]
fn replay_wraps_inferred_byte_locals() {
    let source = "fn bump(a: u8) -> u8 ens ret != 0 { let x = a; ret wrapping_add(x, 1); }";
    let program = word_parse::Parser::new(word_parse::lexer::tokenize(source).unwrap())
        .parse_program_syntax()
        .unwrap();
    let f = &program.functions[0];
    let witness = replay(
        f,
        &Facts::default(),
        &Model::new(),
        &f.body.last().unwrap().span,
        "E_POSTCOND_FAIL",
        f.ensures.first(),
        &|name| name == "wrapping_add",
    )
    .unwrap();
    assert_eq!(witness["a"], 255);
    assert_eq!(witness["ret"], 0);
}
