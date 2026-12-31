use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use word_ast::ast::*;

use super::{expr_has_control, patterns::needs_pattern_compilation, Expansions};

pub(super) fn stmts_have_control(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|s| match &s.kind {
        StmtKind::GhostLet { .. } => false,
        StmtKind::Let { value, .. }
        | StmtKind::Assign { value, .. }
        | StmtKind::FieldAssign { value, .. } => expr_has_control(value),
        StmtKind::PlaceAssign {
            target: index,
            value,
        }
        | StmtKind::IndexAssign { index, value, .. } => {
            expr_has_control(index) || expr_has_control(value)
        }
        StmtKind::LetMatch {
            scrutinee, arms, ..
        }
        | StmtKind::Match { scrutinee, arms } => {
            expr_has_control(scrutinee)
                || arms.iter().any(|a| {
                    needs_pattern_compilation(a)
                        || a.pattern.as_ref().is_some_and(expr_has_control)
                        || stmts_have_control(&a.body)
                })
        }
        StmtKind::If {
            cond,
            then_body,
            else_body,
        } => {
            expr_has_control(cond) || stmts_have_control(then_body) || stmts_have_control(else_body)
        }
        StmtKind::While {
            test_prefix,
            cond,
            body,
            ..
        } => stmts_have_control(test_prefix) || expr_has_control(cond) || stmts_have_control(body),
        StmtKind::Return(e) | StmtKind::Expr(e) => expr_has_control(e),
        StmtKind::Break
        | StmtKind::Continue
        | StmtKind::Transition { .. }
        | StmtKind::Consume { .. } => false,
    })
}

#[derive(Clone, Copy)]
enum Context<'a> {
    Forbidden(&'static str),
    Pending,
    Checked(Option<&'a Expansions>),
}

pub(super) type Parameter = (String, String);

#[derive(Default)]
pub(super) struct Sites {
    pub(super) needs_surface: bool,
    pub(super) has_try: bool,
    items: HashSet<String>,
    families: BTreeMap<String, (usize, Span)>,
    shorthand: HashMap<String, Parameter>,
    callbacks: HashMap<String, HashMap<usize, Parameter>>,
    forwarded: HashMap<Parameter, Vec<Parameter>>,
    pub(super) storage: BTreeSet<Parameter>,
}

pub(super) fn checked_expansion(
    expansions: Option<&Expansions>,
    span: Span,
) -> Result<&TryExpansion, String> {
    expansions
        .and_then(|map| map.get(&span))
        .filter(|plan| plan.origin == span)
        .ok_or_else(|| {
            format!(
                "line {}:{}: E_TYPE_MISMATCH: missing checked expansion for `?` [file_id={}]",
                span.line, span.col, span.file_id
            )
        })
}

pub(super) fn scan(program: &Program, plans: Option<&[Expansions]>) -> Result<Sites, String> {
    use Context::Forbidden;
    let mut sites = Sites {
        items: program.functions.iter().map(|f| f.name.clone()).collect(),
        ..Sites::default()
    };
    for f in program
        .functions
        .iter()
        .filter(|f| !f.type_bounds.is_empty())
    {
        for (i, param) in f.params.iter().enumerate() {
            let Type::TypeParam(tp) = &param.ty else {
                continue;
            };
            if f.type_bounds
                .iter()
                .any(|(name, bounds)| name == tp && bounds.iter().any(|b| b.callable().is_some()))
            {
                let parameter = (f.name.clone(), tp.clone());
                sites
                    .callbacks
                    .entry(f.name.clone())
                    .or_default()
                    .insert(i, parameter.clone());
                if let Some(method) = &f.method_name {
                    sites
                        .callbacks
                        .entry(method.clone())
                        .or_default()
                        .insert(i, parameter);
                }
            }
        }
    }
    for e in &program.enums {
        for ty in e.variants.iter().filter_map(|v| v.payload.as_ref()) {
            sites.ty(ty, e.span);
        }
    }
    for c in &program.consts {
        sites.ty(&c.ty, c.span);
        sites.expr(&c.value, Forbidden("a constant"))?;
    }
    for s in &program.structs {
        for (_, ty) in &s.fields {
            sites.ty(ty, s.span);
        }
        sites.needs_surface |= s.collection_kind().is_some()
            || tuple_arity(&s.name).is_some()
            || super::strip_qualifier(&s.name) == "String";
        for value in s.defaults.iter().flatten() {
            sites.expr(value, Forbidden("a struct default"))?;
        }
        sites.specs(&[], s.field_ranges.iter().flatten())?;
        for inv in &s.invariants {
            sites.expr(inv, Forbidden("a struct invariant"))?;
        }
        for m in &s.models {
            sites.expr(&m.expr, Forbidden("a model"))?;
        }
    }
    for alias in &program.type_aliases {
        sites.ty(&alias.base, alias.span);
        sites.specs(&[], alias.refinement.iter())?;
    }
    for f in &program.extern_fns {
        sites.specs(&f.params, f.requires.iter().chain(&f.ensures))?;
    }
    for m in program.ifaces.iter().flat_map(|i| &i.methods) {
        sites.specs(
            &m.params,
            m.requires
                .iter()
                .chain(&m.ensures)
                .chain(&m.ret_refinement)
                .chain(&m.decreases),
        )?;
    }
    for (i, f) in program.functions.iter().enumerate() {
        sites.ty(&f.ret_ty, f.span);
        sites.needs_surface |= f.is_proof()
            || f.method_of.is_some()
            || f.type_bounds
                .iter()
                .any(|(_, bs)| bs.iter().any(|b| b.callable().is_some()));
        sites.specs(
            &f.params,
            f.requires
                .iter()
                .chain(&f.ensures)
                .chain(&f.ret_refinement)
                .chain(&f.decreases),
        )?;
        let ctx = if f.is_proof() {
            Forbidden("a proof function")
        } else if matches!(f.ret_ownership, Ownership::View | Ownership::Inout) {
            Forbidden("a borrowed projection")
        } else if let Some(plans) = plans {
            Context::Checked(plans.get(i))
        } else {
            Context::Pending
        };
        for param in &f.params {
            if let Type::TypeParam(tp) = &param.ty {
                if tp.starts_with("$callback") {
                    sites
                        .shorthand
                        .insert(param.name.clone(), (f.name.clone(), tp.clone()));
                }
            }
        }
        sites.block(&f.body, ctx)?;
        sites.shorthand.clear();
    }
    for d in &program.drops {
        sites.block(&d.body, Forbidden("a drop body"))?;
    }
    let mut pending = sites.storage.iter().cloned().collect::<Vec<_>>();
    while let Some(key) = pending.pop() {
        for source in sites.forwarded.remove(&key).unwrap_or_default() {
            if sites.storage.insert(source.clone()) {
                pending.push(source);
            }
        }
    }
    Ok(sites)
}

pub(super) fn check_proof_argument(arg: &Expr) -> Result<(), String> {
    Sites::default().expr(arg, Context::Forbidden("a proof argument"))
}

impl Sites {
    fn ty(&mut self, ty: &Type, span: Span) {
        match ty {
            Type::Generic { name, args } => {
                if ty.is_stored_fn() {
                    self.needs_surface = true;
                    self.families
                        .entry(name.clone())
                        .or_insert((args.len(), span));
                }
                for arg in args {
                    self.ty(arg, span);
                }
            }
            Type::Array(elem, _) | Type::NamedArray(elem, _) | Type::Slice(elem) => {
                self.ty(elem, span)
            }
            _ => {}
        }
    }

    pub(super) fn declare(&self, program: &mut Program) {
        for (name, &(arity, span)) in &self.families {
            if !program.enums.iter().any(|e| e.name == *name) {
                program
                    .enums
                    .push(super::stored::family(name, arity, "", span));
            }
        }
    }

    fn specs<'a>(
        &mut self,
        params: &'a [Param],
        specs: impl Iterator<Item = &'a Expr>,
    ) -> Result<(), String> {
        for param in params {
            self.ty(&param.ty, param.span);
        }
        for e in params
            .iter()
            .filter_map(|p| p.refinement.as_ref())
            .chain(specs)
        {
            self.expr(e, Context::Forbidden("a contract or refinement"))?;
        }
        Ok(())
    }

    fn arms(&mut self, arms: &[MatchArm], ctx: Context<'_>) -> Result<(), String> {
        for arm in arms {
            self.needs_surface |= needs_pattern_compilation(arm);
            if let Some(pattern) = &arm.pattern {
                self.expr(pattern, ctx)?;
            }
            self.block(&arm.body, ctx)?;
        }
        Ok(())
    }

    fn block(&mut self, stmts: &[Stmt], ctx: Context<'_>) -> Result<(), String> {
        for stmt in stmts {
            match &stmt.kind {
                StmtKind::GhostLet { value, ty, .. } => {
                    self.needs_surface |= matches!(ty, Type::Generic { name, .. } if name == "Seq");
                    self.expr(value, Context::Forbidden("a ghost binding"))?
                }
                StmtKind::Let {
                    value,
                    refinement,
                    ty,
                    ..
                } => {
                    self.ty(ty, stmt.span);
                    self.specs(&[], refinement.iter())?;
                    self.expr(value, ctx)?;
                }
                StmtKind::LetMatch {
                    scrutinee,
                    arms,
                    refinement,
                    ty,
                    ..
                } => {
                    self.ty(ty, stmt.span);
                    self.specs(&[], refinement.iter())?;
                    self.expr(scrutinee, ctx)?;
                    self.arms(arms, ctx)?;
                }
                StmtKind::Match { scrutinee, arms } => {
                    self.expr(scrutinee, ctx)?;
                    self.arms(arms, ctx)?;
                }
                StmtKind::Assign { value, .. }
                | StmtKind::FieldAssign { value, .. }
                | StmtKind::Return(value)
                | StmtKind::Expr(value) => self.expr(value, ctx)?,
                StmtKind::PlaceAssign {
                    target: index,
                    value,
                }
                | StmtKind::IndexAssign { index, value, .. } => {
                    self.expr(index, ctx)?;
                    self.expr(value, ctx)?;
                }
                StmtKind::If {
                    cond,
                    then_body,
                    else_body,
                } => {
                    self.expr(cond, ctx)?;
                    self.block(then_body, ctx)?;
                    self.block(else_body, ctx)?;
                }
                StmtKind::While {
                    test_prefix,
                    cond,
                    invariants,
                    decreases,
                    body,
                } => {
                    self.block(test_prefix, ctx)?;
                    self.expr(cond, ctx)?;
                    self.specs(&[], invariants.iter().chain(decreases))?;
                    self.block(body, ctx)?;
                }
                StmtKind::Break
                | StmtKind::Continue
                | StmtKind::Transition { .. }
                | StmtKind::Consume { .. } => {}
            }
        }
        Ok(())
    }

    fn arguments<'a>(
        &mut self,
        pending: &mut Vec<&'a Expr>,
        callee: &str,
        args: &'a [Expr],
        offset: usize,
    ) {
        if self.shorthand.is_empty() {
            pending.extend(args.iter().rev());
            return;
        }
        let params = self.callbacks.get(callee);
        for (i, arg) in args.iter().enumerate().rev() {
            if let ExprKind::Var(name) = &arg.kind {
                if let (Some(source), Some(dest)) = (
                    self.shorthand.get(name),
                    params.and_then(|p| p.get(&(i + offset))),
                ) {
                    self.forwarded
                        .entry(dest.clone())
                        .or_default()
                        .push(source.clone());
                    continue;
                }
            }
            pending.push(arg);
        }
    }

    fn expr(&mut self, expr: &Expr, ctx: Context<'_>) -> Result<(), String> {
        let mut pending = vec![expr];
        while let Some(e) = pending.pop() {
            match &e.kind {
                ExprKind::Quantifier {
                    lower, upper, body, ..
                } => {
                    for term in [lower, upper, body] {
                        self.expr(term, Context::Forbidden("a quantifier"))?;
                    }
                }
                ExprKind::Closure(_) => self.needs_surface = true,
                ExprKind::Try(inner) => {
                    match ctx {
                        Context::Forbidden(site) => return Err(format!(
                            "line {}:{}: E_TYPE_MISMATCH: `?` is not allowed in {site} [file_id={}]", e.span.line, e.span.col, e.span.file_id
                        )),
                        Context::Checked(plans) => { checked_expansion(plans, e.span)?; }
                        Context::Pending => {}
                    }
                    self.has_try = true;
                    self.needs_surface = true;
                    pending.push(inner);
                }
                ExprKind::IfExpr {
                    cond,
                    then_body,
                    else_body,
                } => {
                    self.needs_surface = true;
                    self.expr(cond, ctx)?;
                    self.block(then_body, ctx)?;
                    self.block(else_body, ctx)?;
                }
                ExprKind::MatchExpr { scrutinee, arms } => {
                    self.needs_surface = true;
                    self.expr(scrutinee, ctx)?;
                    self.arms(arms, ctx)?;
                }
                ExprKind::EnumVariant {
                    enum_name, payload, ..
                } => {
                    self.needs_surface |= enum_name.is_empty();
                    pending.extend(payload.as_deref());
                }
                ExprKind::Call { callee, args, .. } => {
                    self.needs_surface |= callee.contains("::")
                        || super::receiver_or_intrinsic(callee).is_some()
                        || matches!(callee.as_str(), "io.print" | "io.println" | "io.write");
                    self.arguments(&mut pending, callee, args, 0);
                }
                ExprKind::MethodCall {
                    receiver,
                    method,
                    args,
                    ..
                } => {
                    self.needs_surface = true;
                    self.arguments(&mut pending, method, args, 1);
                    pending.push(receiver);
                }
                ExprKind::BinOp(_, l, r) | ExprKind::Index(l, r) => {
                    pending.push(r);
                    pending.push(l);
                }
                ExprKind::UnOp(_, x)
                | ExprKind::Cast(x, _)
                | ExprKind::FieldAccess(x, _)
                | ExprKind::ArrayRepeat(x, _)
                | ExprKind::ArrayRepeatConst(x, _) => pending.push(x),
                ExprKind::ArrayLit(xs) => pending.extend(xs.iter().rev()),
                ExprKind::StructLit { fields, .. } => {
                    pending.extend(fields.iter().rev().map(|(_, v)| v))
                }
                ExprKind::Int(_)
                | ExprKind::SpecInt(_)
                | ExprKind::RefSubject(_)
                | ExprKind::Float(_)
                | ExprKind::Bool(_)
                | ExprKind::Str(_)
                | ExprKind::Unit
                | ExprKind::NewResource { .. } => {}
                ExprKind::Var(name) => {
                    self.needs_surface |= self.items.contains(name);
                    if let Some(key) = self.shorthand.get(name) {
                        self.storage.insert(key.clone());
                    }
                }
            }
        }
        Ok(())
    }
}
